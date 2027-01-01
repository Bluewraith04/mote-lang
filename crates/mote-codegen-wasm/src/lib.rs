//! The direct Wasm back end: machine-ready IR becomes one finished module for
//! `wasm32-wasi`.
//!
//! The module imports `fd_write` and `proc_exit` from
//! `wasi_snapshot_preview1`, with `random_get` and the two `environ` functions
//! where it takes a seed, and exports its memory and `_start`. Linear memory
//! holds the stack of the program first, then a scratch area, the string
//! literals and the fault records.

mod error;
mod func;
mod runtime;
mod wide;

use std::collections::BTreeMap;

use mote_ir::fault::{FaultSite, fault_record};
use mote_ir::{Address, Callee, Level, Loc, Module, Op, Type};
use wasm_encoder::{
    CodeSection, ConstExpr, DataSection, ElementSection, Elements, ExportKind, ExportSection,
    FunctionSection, GlobalSection, GlobalType, ImportSection, MemorySection, MemoryType,
    Module as WasmModule, NameMap, NameSection, RefType, TableSection, TableType, TypeSection,
    ValType,
};

pub use error::WasmError;

use crate::func::{Env, emit, val_types};
use crate::wide::HELPERS;

/// The size of the stack of the program, which starts the memory.
const STACK_SIZE: u32 = 1 << 20;

/// The scratch area: an iovec, the count written, and digits.
pub(crate) const SCRATCH: u32 = STACK_SIZE;
const SCRATCH_SIZE: u32 = 64;
/// The static the heap lives in, which starts as zeroes.
pub(crate) const HEAP_STATE: u32 = SCRATCH + SCRATCH_SIZE;
const HEAP_STATE_SIZE: u32 = 4096;
const PAGE: u32 = 65536;

/// The index of the stack pointer, the one global.
pub(crate) const STACK_POINTER: u32 = 0;

// The indices of the imports; the last three are of a module that takes a seed.
pub(crate) const FD_WRITE: u32 = 0;
pub(crate) const PROC_EXIT: u32 = 1;
pub(crate) const RANDOM_GET: u32 = 2;
pub(crate) const ENVIRON_SIZES_GET: u32 = 3;
pub(crate) const ENVIRON_GET: u32 = 4;

/// The indices of the runtime functions, which follow the imports.
#[derive(Clone, Copy)]
pub(crate) struct Runtime {
    /// Whether the module takes a seed, and so has what reads one.
    pub seeded: bool,
}

impl Runtime {
    pub fn sys_write(self) -> u32 {
        if self.seeded { 5 } else { 2 }
    }

    pub fn sys_exit(self) -> u32 {
        self.sys_write() + 1
    }

    pub fn fault(self) -> u32 {
        self.sys_write() + 2
    }

    pub fn entropy(self) -> u32 {
        self.sys_write() + 3
    }

    pub fn seed_variable(self) -> u32 {
        self.sys_write() + 4
    }

    fn first_user(self) -> u32 {
        self.sys_write() + if self.seeded { 5 } else { 3 }
    }
}

/// The parameters and results of a function type.
type FuncType = (Vec<ValType>, Vec<ValType>);

#[derive(Default)]
struct Types {
    list: Vec<FuncType>,
}

impl Types {
    fn index(&mut self, params: Vec<ValType>, results: Vec<ValType>) -> u32 {
        let key = (params, results);
        if let Some(at) = self.list.iter().position(|t| *t == key) {
            return at as u32;
        }
        self.list.push(key);
        self.list.len() as u32 - 1
    }
}

fn align_up(value: u32, align: u32) -> u32 {
    value.div_ceil(align.max(1)) * align.max(1)
}

/// What is wrong with the module before any code is made.
fn check(module: &Module) -> Vec<WasmError> {
    let mut errors = Vec::new();
    for function in module.functions() {
        if function.level != Level::L2 {
            errors.push(WasmError::Invalid(mote_ir::pass::PassError::WrongLevel {
                pass: "code generation",
                function: function.name.clone(),
                expected: Level::L2,
                found: function.level,
            }));
        }
        if function.pointer_bits != 32 {
            errors.push(WasmError::Target {
                function: function.name.clone(),
                pointer_bits: function.pointer_bits,
            });
        }
        errors.extend(func::unsupported(function));
    }
    if !errors.is_empty() {
        return errors;
    }
    let invalid = module.verify();
    if !invalid.is_empty() {
        errors.push(WasmError::Invalid(mote_ir::pass::PassError::Invalid {
            after: "legalization",
            errors: invalid,
        }));
    }
    errors
}

/// Compiles every function of a module at level L2 into a `wasm32-wasi`
/// module whose `_start` runs `entry`.
///
/// `locate` renders the source place of a fault.
pub fn compile(
    module: &Module,
    entry: &str,
    locate: &dyn Fn(Loc) -> String,
) -> Result<Vec<u8>, Vec<WasmError>> {
    let errors = check(module);
    if !errors.is_empty() {
        return Err(errors);
    }
    let functions = module.functions();
    let Some(entry_index) = functions.iter().position(|f| f.name == entry) else {
        return Err(vec![WasmError::NoEntry {
            name: entry.to_string(),
        }]);
    };
    let seeded = functions.iter().any(|f| {
        f.insts.iter().any(|inst| {
            matches!(
                inst.op,
                Op::Call {
                    callee: Callee::Intrinsic(
                        mote_ir::Intrinsic::Entropy | mote_ir::Intrinsic::SeedVariable,
                    ),
                    ..
                }
            )
        })
    });
    let runtime = Runtime { seeded };
    let indices: BTreeMap<String, u32> = functions
        .iter()
        .enumerate()
        .map(|(at, f)| (f.name.clone(), runtime.first_user() + at as u32))
        .collect();

    // Data: string literals by symbol, then one record per fault instruction.
    let mut data = Vec::new();
    let mut at = HEAP_STATE + HEAP_STATE_SIZE;
    let mut globals: BTreeMap<String, u32> = BTreeMap::new();
    let mut symbols = BTreeMap::new();
    for function in &functions {
        for global in &function.globals {
            let known = symbols.insert(global.symbol.as_str(), global);
            if known.is_some_and(|known| known != global) {
                return Err(vec![WasmError::GlobalClash {
                    symbol: global.symbol.clone(),
                }]);
            }
        }
    }
    // The words to fill once every global and function has its number.
    let mut relocs = Vec::new();
    for (symbol, global) in symbols {
        at = align_up(at, global.align as u32);
        globals.insert(symbol.to_string(), at);
        relocs.extend(global.relocs.iter().map(|r| (data.len(), r)));
        data.push((at, global.bytes.clone()));
        at += global.bytes.len() as u32;
    }
    let mut faults: BTreeMap<(String, u32), u32> = BTreeMap::new();
    let mut records: BTreeMap<Vec<u8>, u32> = BTreeMap::new();
    for function in &functions {
        for (id, inst) in function.insts.iter().enumerate() {
            let Op::Fault { kind, .. } = &inst.op else {
                continue;
            };
            let site = FaultSite {
                function: function.name.clone(),
                kind: *kind,
                location: inst.loc.map(|l| locate(function.locs[l.index()])),
            };
            let record = fault_record(&site);
            let address = *records.entry(record.clone()).or_insert_with(|| {
                at = align_up(at, 8);
                let address = at;
                data.push((address, record.clone()));
                at += record.len() as u32;
                address
            });
            faults.insert((function.name.clone(), id as u32), address);
        }
    }
    let pages = align_up(at, PAGE) / PAGE;

    // Indirect calls go through one table, whose first place holds nothing.
    let mut table: BTreeMap<String, u32> = BTreeMap::new();
    let mut types = Types::default();
    let mut indirect: BTreeMap<(String, u32), u32> = BTreeMap::new();
    for function in &functions {
        for (id, inst) in function.insts.iter().enumerate() {
            match &inst.op {
                Op::FuncAddr(target) => {
                    let next = table.len() as u32 + 1;
                    table.entry(target.name.clone()).or_insert(next);
                }
                Op::Call {
                    callee: Callee::Indirect(sig),
                    ..
                } => {
                    let params = sig
                        .params
                        .iter()
                        .flat_map(|&t| val_types(t).iter().copied())
                        .collect();
                    let results = sig
                        .rets
                        .iter()
                        .flat_map(|&t| val_types(t).iter().copied())
                        .collect();
                    let ty = types.index(params, results);
                    indirect.insert((function.name.clone(), id as u32), ty);
                }
                _ => {}
            }
        }
    }
    for (place, reloc) in relocs {
        let value = match &reloc.target {
            Address::Function(target) => {
                let next = table.len() as u32 + 1;
                *table.entry(target.name.clone()).or_insert(next)
            }
            Address::Global(symbol) => globals[symbol],
        };
        let offset = reloc.offset as usize;
        data[place].1[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }
    // The functions of 128 bit integers follow `_start`.
    let start_index = runtime.first_user() + functions.len() as u32;
    let wide = functions.iter().any(|f| f.values.contains(&Type::I128));
    let helpers = if wide { &HELPERS[..] } else { &[] };
    let env = Env {
        helpers: start_index + 1,
        functions: &indices,
        table: &table,
        indirect: &indirect,
        globals: &globals,
        faults: &faults,
        runtime,
    };
    let mut errors = Vec::new();
    let mut bodies = Vec::new();
    for function in &functions {
        match emit(function, &env) {
            Ok(body) => bodies.push(body),
            Err(error) => errors.push(error),
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }

    // Types: the runtime's, then the program's.
    let fd_write = types.index(vec![ValType::I32; 4], vec![ValType::I32]);
    let proc_exit = types.index(vec![ValType::I32], vec![]);
    let sys_write = types.index(
        vec![ValType::I64, ValType::I64, ValType::I32],
        vec![ValType::I64],
    );
    let sys_exit = types.index(vec![ValType::I64], vec![]);
    let fault = types.index(vec![ValType::I32, ValType::I64], vec![]);
    let start = types.index(vec![], vec![]);
    let two_words = types.index(vec![ValType::I32; 2], vec![ValType::I32]);
    let entropy = types.index(vec![], vec![ValType::I64]);
    let seed_variable = types.index(vec![ValType::I32, ValType::I64], vec![ValType::I64]);
    let user: Vec<u32> = functions
        .iter()
        .map(|f| {
            let params = f.blocks[0]
                .params
                .iter()
                .flat_map(|&p| val_types(f.ty(p)).iter().copied())
                .collect();
            let results = f
                .sig
                .rets
                .iter()
                .flat_map(|&t| val_types(t).iter().copied())
                .collect();
            types.index(params, results)
        })
        .collect();
    let helper_types: Vec<u32> = helpers
        .iter()
        .map(|helper| {
            let (params, results) = helper.signature();
            types.index(params, results)
        })
        .collect();

    let mut module_bytes = WasmModule::new();

    let mut type_section = TypeSection::new();
    for (params, results) in &types.list {
        type_section
            .ty()
            .function(params.iter().copied(), results.iter().copied());
    }
    module_bytes.section(&type_section);

    let mut imports = ImportSection::new();
    imports.import(
        "wasi_snapshot_preview1",
        "fd_write",
        wasm_encoder::EntityType::Function(fd_write),
    );
    imports.import(
        "wasi_snapshot_preview1",
        "proc_exit",
        wasm_encoder::EntityType::Function(proc_exit),
    );
    let seed_imports = ["random_get", "environ_sizes_get", "environ_get"];
    for name in seed_imports.into_iter().filter(|_| seeded) {
        imports.import(
            "wasi_snapshot_preview1",
            name,
            wasm_encoder::EntityType::Function(two_words),
        );
    }
    module_bytes.section(&imports);

    let mut declared = FunctionSection::new();
    let seeding = [entropy, seed_variable].into_iter().filter(|_| seeded);
    for ty in [sys_write, sys_exit, fault].into_iter().chain(seeding) {
        declared.function(ty);
    }
    for &ty in &user {
        declared.function(ty);
    }
    declared.function(start);
    for &ty in &helper_types {
        declared.function(ty);
    }
    module_bytes.section(&declared);

    // A call through the table needs one, whether or not a function is in it.
    {
        let size = table.len() as u64 + 1;
        let mut tables = TableSection::new();
        tables.table(TableType {
            element_type: RefType::FUNCREF,
            minimum: size,
            maximum: Some(size),
            table64: false,
            shared: false,
        });
        module_bytes.section(&tables);
    }

    let mut memories = MemorySection::new();
    memories.memory(MemoryType {
        minimum: u64::from(pages),
        maximum: None,
        memory64: false,
        shared: false,
        page_size_log2: None,
    });
    module_bytes.section(&memories);

    let mut global_section = GlobalSection::new();
    global_section.global(
        GlobalType {
            val_type: ValType::I32,
            mutable: true,
            shared: false,
        },
        &ConstExpr::i32_const(STACK_SIZE as i32),
    );
    module_bytes.section(&global_section);

    let mut exports = ExportSection::new();
    exports.export("memory", ExportKind::Memory, 0);
    exports.export("_start", ExportKind::Func, start_index);
    module_bytes.section(&exports);

    if !table.is_empty() {
        let mut held: Vec<(u32, u32)> = table
            .iter()
            .map(|(name, &place)| (place, indices[name]))
            .collect();
        held.sort_unstable();
        let held: Vec<u32> = held.into_iter().map(|(_, function)| function).collect();
        let mut elements = ElementSection::new();
        elements.active(
            None,
            &ConstExpr::i32_const(1),
            Elements::Functions(held.into()),
        );
        module_bytes.section(&elements);
    }

    let mut code = CodeSection::new();
    code.function(&runtime::sys_write());
    code.function(&runtime::sys_exit());
    code.function(&runtime::fault(runtime.sys_write()));
    if seeded {
        code.function(&runtime::entropy());
        code.function(&runtime::seed_variable());
    }
    for body in bodies {
        let mut wasm = wasm_encoder::Function::new(body.locals);
        for instruction in &body.instructions {
            wasm.instruction(instruction);
        }
        code.function(&wasm);
    }
    let mut starter = wasm_encoder::Function::new([]);
    starter.instruction(&wasm_encoder::Instruction::Call(
        runtime.first_user() + entry_index as u32,
    ));
    starter.instruction(&wasm_encoder::Instruction::End);
    code.function(&starter);
    for helper in helpers {
        code.function(&helper.body(start_index + 1));
    }
    module_bytes.section(&code);

    let mut segments = DataSection::new();
    for (address, bytes) in &data {
        segments.active(
            0,
            &ConstExpr::i32_const(*address as i32),
            bytes.iter().copied(),
        );
    }
    module_bytes.section(&segments);

    let mut names = NameMap::new();
    names.append(FD_WRITE, "wasi.fd_write");
    names.append(PROC_EXIT, "wasi.proc_exit");
    if seeded {
        names.append(RANDOM_GET, "wasi.random_get");
        names.append(ENVIRON_SIZES_GET, "wasi.environ_sizes_get");
        names.append(ENVIRON_GET, "wasi.environ_get");
    }
    names.append(runtime.sys_write(), "mote.sys_write");
    names.append(runtime.sys_exit(), "mote.sys_exit");
    names.append(runtime.fault(), "mote.fault");
    if seeded {
        names.append(runtime.entropy(), "mote.entropy");
        names.append(runtime.seed_variable(), "mote.seed_variable");
    }
    for function in &functions {
        names.append(indices[&function.name], &function.name);
    }
    names.append(start_index, "_start");
    for (at, helper) in (start_index + 1..).zip(helpers) {
        names.append(at, helper.name());
    }
    let mut name_section = NameSection::new();
    name_section.functions(&names);
    module_bytes.section(&name_section);

    let bytes = module_bytes.finish();
    wasmparser::Validator::new()
        .validate_all(&bytes)
        .map_err(|error| {
            vec![WasmError::Validation {
                message: error.to_string(),
            }]
        })?;
    Ok(bytes)
}
