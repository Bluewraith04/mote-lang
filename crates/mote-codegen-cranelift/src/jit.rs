//! Compiles a module into executable memory of this process.
//!
//! Memory is mapped writable while code is written and made executable and
//! read only when the module is finalized; it is never both at once.

#![allow(unsafe_code)] // Calls into the compiled code.

use std::collections::BTreeMap;

use cranelift_codegen::Context;
use cranelift_codegen::ir::{self, LibCall, UserFuncName};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::FunctionBuilderContext;
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module as _, ModuleError};
use mote_base::Target;
use mote_ir::pass::PassError;
use mote_ir::{Address, CalleeRef, Global, Level, Loc, Module, Signature, Type};

use crate::error::{CodegenError, RunError};
use crate::opt::Opt;
use crate::runtime::{self, FaultSite};
use crate::translate::{self, Env, Imports, Sites, clif_signature, intrinsic_symbol};

/// The bytes of stack the program starts with, as a built executable has.
const MAIN_STACK: usize = 8 << 20;

/// The target this process runs on, if the compiler has it.
pub fn host_target() -> Option<Target> {
    if cfg!(all(target_arch = "x86_64", target_os = "windows")) {
        Some(Target::X86_64WindowsMsvc)
    } else if cfg!(all(target_arch = "aarch64", target_os = "windows")) {
        Some(Target::Aarch64WindowsMsvc)
    } else if cfg!(all(target_arch = "x86_64", target_os = "macos")) {
        Some(Target::X86_64Macos)
    } else if cfg!(all(target_arch = "aarch64", target_os = "macos")) {
        Some(Target::Aarch64Macos)
    } else if cfg!(all(
        target_arch = "x86_64",
        target_os = "linux",
        target_env = "musl"
    )) {
        Some(Target::X86_64LinuxMusl)
    } else if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
        Some(Target::X86_64LinuxGnu)
    } else if cfg!(all(
        target_arch = "aarch64",
        target_os = "linux",
        target_env = "musl"
    )) {
        Some(Target::Aarch64LinuxMusl)
    } else if cfg!(all(target_arch = "aarch64", target_os = "linux")) {
        Some(Target::Aarch64LinuxGnu)
    } else if cfg!(all(target_arch = "riscv64", target_os = "linux")) {
        Some(Target::Riscv64LinuxMusl)
    } else {
        None
    }
}

/// A module in executable memory.
pub struct Program {
    _module: JITModule,
    /// Boxed so that the addresses compiled code holds stay put.
    #[allow(clippy::vec_box)]
    _sites: Vec<Box<FaultSite>>,
    entries: BTreeMap<String, (usize, Signature)>,
}

impl Program {
    /// The names of the functions of the program.
    pub fn functions(&self) -> impl Iterator<Item = &str> {
        self.entries.keys().map(String::as_str)
    }

    /// Runs a function that takes and gives nothing.
    pub fn run(&self, name: &str) -> Result<(), RunError> {
        let address = self.entry(name, |sig| sig.params.is_empty() && sig.rets.is_empty())?;
        // SAFETY: the address is the finalized code of a function that takes
        // nothing and gives nothing, in the convention of the host.
        let entry: extern "C" fn() = unsafe { std::mem::transmute(address) };
        std::thread::scope(|scope| {
            let thread = std::thread::Builder::new()
                .name("main".to_string())
                .stack_size(MAIN_STACK)
                .spawn_scoped(scope, move || entry())
                .map_err(|error| RunError::Thread(error.to_string()))?;
            if let Err(panic) = thread.join() {
                std::panic::resume_unwind(panic);
            }
            Ok(())
        })
    }

    /// Calls a function of up to four `i64` parameters that gives one `i64` or
    /// nothing.
    pub fn call_i64(&self, name: &str, args: &[i64]) -> Result<Option<i64>, RunError> {
        let all_i64 = |types: &[Type]| types.iter().all(|&t| t == Type::I64);
        let address = self.entry(name, |sig| {
            sig.params.len() == args.len()
                && all_i64(&sig.params)
                && all_i64(&sig.rets)
                && sig.rets.len() <= 1
        })?;
        let returns = self.entries[name].1.rets.len() == 1;
        // SAFETY: the address is the finalized code of a function with
        // `args.len()` parameters of `i64` and a result of `i64` or none, in
        // the convention of the host.
        let result = unsafe {
            match (args, returns) {
                ([], true) => Some(std::mem::transmute::<usize, extern "C" fn() -> i64>(
                    address,
                )()),
                ([a], true) => Some(std::mem::transmute::<usize, extern "C" fn(i64) -> i64>(
                    address,
                )(*a)),
                ([a, b], true) => Some(
                    std::mem::transmute::<usize, extern "C" fn(i64, i64) -> i64>(address)(*a, *b),
                ),
                ([a, b, c], true) => Some(std::mem::transmute::<
                    usize,
                    extern "C" fn(i64, i64, i64) -> i64,
                >(address)(*a, *b, *c)),
                ([a, b, c, d], true) => Some(std::mem::transmute::<
                    usize,
                    extern "C" fn(i64, i64, i64, i64) -> i64,
                >(address)(*a, *b, *c, *d)),
                ([], false) => {
                    std::mem::transmute::<usize, extern "C" fn()>(address)();
                    None
                }
                ([a], false) => {
                    std::mem::transmute::<usize, extern "C" fn(i64)>(address)(*a);
                    None
                }
                ([a, b], false) => {
                    std::mem::transmute::<usize, extern "C" fn(i64, i64)>(address)(*a, *b);
                    None
                }
                ([a, b, c], false) => {
                    std::mem::transmute::<usize, extern "C" fn(i64, i64, i64)>(address)(*a, *b, *c);
                    None
                }
                ([a, b, c, d], false) => {
                    std::mem::transmute::<usize, extern "C" fn(i64, i64, i64, i64)>(address)(
                        *a, *b, *c, *d,
                    );
                    None
                }
                _ => {
                    return Err(RunError::Signature {
                        function: name.to_string(),
                        expected: "of at most four `i64` parameters".to_string(),
                    });
                }
            }
        };
        Ok(result)
    }

    fn entry(&self, name: &str, accepts: impl Fn(&Signature) -> bool) -> Result<usize, RunError> {
        let Some((address, sig)) = self.entries.get(name) else {
            return Err(RunError::NoFunction(name.to_string()));
        };
        if !accepts(sig) {
            return Err(RunError::Signature {
                function: name.to_string(),
                expected: "with the parameters and results of the call".to_string(),
            });
        }
        Ok(*address)
    }
}

/// Compiles every function of a module that is at level L2.
///
/// `locate` renders the source place of a fault.
pub fn compile(
    module: &Module,
    locate: &dyn Fn(Loc) -> String,
) -> Result<Program, Vec<CodegenError>> {
    compile_with(module, Opt::Debug, locate)
}

/// Compiles every function of a module that is at level L2 at the level `opt`.
pub fn compile_with(
    module: &Module,
    opt: Opt,
    locate: &dyn Fn(Loc) -> String,
) -> Result<Program, Vec<CodegenError>> {
    let errors = check(module, usize::BITS as usize);
    if !errors.is_empty() {
        return Err(errors);
    }
    let mut jit = new_module(opt).map_err(|e| vec![e])?;
    let config = jit.isa().frontend_config();
    let call_conv = jit.isa().default_call_conv();
    let pointer = config.pointer_type();

    let imports = declare_imports(&mut jit, pointer, call_conv).map_err(|e| vec![e])?;
    let mut functions: BTreeMap<String, FuncId> = BTreeMap::new();
    for function in module.functions() {
        let sig = clif_signature(&function.sig, pointer, call_conv);
        let id = jit
            .declare_function(&function.name, Linkage::Export, &sig)
            .map_err(|e| vec![compile_error(&function.name, &e)])?;
        functions.insert(function.name.clone(), id);
    }
    let data = define_globals(
        &mut jit,
        module,
        Linkage::Local,
        &|symbol| symbol.to_string(),
        &mut |_, target| Ok(functions[&target.name]),
    )
    .map_err(|e| vec![e])?;

    let mut sites = Sites::Memory(Vec::new());
    let mut context = Context::new();
    let mut builder_context = FunctionBuilderContext::new();
    let mut errors = Vec::new();
    for function in module.functions() {
        let id = functions[&function.name];
        context.clear();
        context.func = ir::Function::with_name_signature(
            UserFuncName::user(0, id.as_u32()),
            clif_signature(&function.sig, pointer, call_conv),
        );
        let mut env = Env {
            module: &mut jit,
            functions: &functions,
            data: &data,
            imports: &imports,
            sites: &mut sites,
            locate,
            config,
        };
        translate::translate(&mut env, function, &mut context.func, &mut builder_context);
        if let Err(error) = jit.define_function(id, &mut context) {
            errors.push(compile_error(&function.name, &error));
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    jit.finalize_definitions()
        .map_err(|e| vec![compile_error("the module", &e)])?;

    let entries = module
        .functions()
        .into_iter()
        .map(|f| {
            let address = jit.get_finalized_function(functions[&f.name]) as usize;
            (f.name.clone(), (address, f.sig.clone()))
        })
        .collect();
    Ok(Program {
        _module: jit,
        _sites: match sites {
            Sites::Memory(sites) => sites,
            Sites::Object(_) => unreachable!("the JIT keeps its sites in memory"),
        },
        entries,
    })
}

/// What is wrong with the module before any code is made.
pub(crate) fn check(module: &Module, pointer_bits: usize) -> Vec<CodegenError> {
    let mut errors = Vec::new();
    for function in module.functions() {
        if function.level != Level::L2 {
            errors.push(CodegenError::Invalid(PassError::WrongLevel {
                pass: "code generation",
                function: function.name.clone(),
                expected: Level::L2,
                found: function.level,
            }));
        }
        if usize::from(function.pointer_bits) != pointer_bits {
            errors.push(CodegenError::Target {
                function: function.name.clone(),
                pointer_bits: function.pointer_bits,
            });
        }
    }
    if !errors.is_empty() {
        return errors;
    }
    let invalid = module.verify();
    if !invalid.is_empty() {
        errors.push(CodegenError::Invalid(PassError::Invalid {
            after: "legalization",
            errors: invalid,
        }));
    }
    errors
}

pub(crate) fn setup_error(message: impl ToString) -> CodegenError {
    CodegenError::Compile {
        function: "the module".to_string(),
        message: message.to_string(),
    }
}

pub(crate) fn compile_error(function: &str, error: &ModuleError) -> CodegenError {
    let message = match error {
        ModuleError::Compilation(inner) => format!("{inner}"),
        other => other.to_string(),
    };
    if let ModuleError::Compilation(cranelift_codegen::CodegenError::Verifier(errors)) = error {
        return CodegenError::Verifier {
            function: function.to_string(),
            message: errors
                .0
                .first()
                .map(|e| e.to_string().chars().take(300).collect())
                .unwrap_or_default(),
        };
    }
    CodegenError::Compile {
        function: function.to_string(),
        message,
    }
}

/// A JIT module for the host with the runtime symbols registered.
pub(crate) fn new_module(opt: Opt) -> Result<JITModule, CodegenError> {
    let mut flags = settings::builder();
    let mut set = |name: &str, value: &str| flags.set(name, value).map_err(setup_error);
    set("opt_level", opt.level())?;
    set("regalloc_algorithm", opt.allocator())?;
    set("preserve_frame_pointers", "true")?;
    // A frame larger than a page touches each page, so the guard page is met.
    set("enable_probestack", "true")?;
    set("probestack_strategy", "inline")?;
    set(
        "enable_verifier",
        if cfg!(debug_assertions) {
            "true"
        } else {
            "false"
        },
    )?;
    set("use_colocated_libcalls", "false")?;
    // Passes 128 bit integers in signatures on every host convention.
    set("enable_llvm_abi_extensions", "true")?;
    // Results past the return registers, such as two 128 bit integers, are
    // written through a hidden address.
    set("enable_multi_ret_implicit_sret", "true")?;
    set(
        "is_pic",
        if cfg!(target_arch = "x86_64") {
            "true"
        } else {
            "false"
        },
    )?;
    let isa = cranelift_native::builder()
        .map_err(setup_error)?
        .finish(settings::Flags::new(flags))
        .map_err(setup_error)?;
    let names = Box::new(|call: LibCall| match call {
        LibCall::Memcpy => "mote_memcpy".to_string(),
        other => format!("{other}"),
    });
    let mut builder = JITBuilder::with_isa(isa, names);
    builder.symbol("mote_sys_write", runtime::mote_sys_write as *const u8);
    builder.symbol("mote_sys_exit", runtime::mote_sys_exit as *const u8);
    builder.symbol("mote_page_map", runtime::mote_page_map as *const u8);
    builder.symbol("mote_page_unmap", runtime::mote_page_unmap as *const u8);
    builder.symbol(
        "mote_page_decommit",
        runtime::mote_page_decommit as *const u8,
    );
    builder.symbol("mote_page_commit", runtime::mote_page_commit as *const u8);
    builder.symbol("mote_heap_state", runtime::mote_heap_state as *const u8);
    builder.symbol("mote_clock", runtime::mote_clock as *const u8);
    builder.symbol("mote_entropy", runtime::mote_entropy as *const u8);
    builder.symbol(
        "mote_seed_variable",
        runtime::mote_seed_variable as *const u8,
    );
    builder.symbol("mote_fault", runtime::mote_fault as *const u8);
    builder.symbol("mote_memcpy", runtime::mote_memcpy as *const u8);
    builder.symbol(
        "mote_int128_divrem",
        runtime::mote_int128_divrem as *const u8,
    );
    Ok(JITModule::new(builder))
}

pub(crate) fn declare_imports<M: cranelift_module::Module>(
    jit: &mut M,
    pointer: ir::Type,
    call_conv: cranelift_codegen::isa::CallConv,
) -> Result<Imports, CodegenError> {
    let mut import = |name: &str, sig: ir::Signature| {
        jit.declare_function(name, Linkage::Import, &sig)
            .map_err(|e| compile_error(name, &e))
    };
    let intrinsic = |i: mote_ir::Intrinsic| clif_signature(&i.signature(), pointer, call_conv);
    let sys_write = import(
        intrinsic_symbol(mote_ir::Intrinsic::SysWrite),
        intrinsic(mote_ir::Intrinsic::SysWrite),
    )?;
    let sys_exit = import(
        intrinsic_symbol(mote_ir::Intrinsic::SysExit),
        intrinsic(mote_ir::Intrinsic::SysExit),
    )?;
    let mut page = |i: mote_ir::Intrinsic| import(intrinsic_symbol(i), intrinsic(i));
    let page_map = page(mote_ir::Intrinsic::PageMap)?;
    let page_unmap = page(mote_ir::Intrinsic::PageUnmap)?;
    let page_decommit = page(mote_ir::Intrinsic::PageDecommit)?;
    let page_commit = page(mote_ir::Intrinsic::PageCommit)?;
    let heap_state = page(mote_ir::Intrinsic::HeapState)?;
    let clock = page(mote_ir::Intrinsic::Clock)?;
    let entropy = page(mote_ir::Intrinsic::Entropy)?;
    let seed_variable = page(mote_ir::Intrinsic::SeedVariable)?;
    let int = |ty| ir::AbiParam::new(ty);
    let mut fault = ir::Signature::new(call_conv);
    fault.params = vec![int(pointer), int(ir::types::I64), int(ir::types::I64)];
    let fault = import("mote_fault", fault)?;
    let mut divrem = ir::Signature::new(call_conv);
    divrem.params = vec![
        int(ir::types::I64),
        int(ir::types::I64),
        int(ir::types::I64),
        int(ir::types::I64),
        int(ir::types::I64),
        int(pointer),
    ];
    let int128_divrem = import("mote_int128_divrem", divrem)?;
    Ok(Imports {
        sys_write,
        sys_exit,
        page_map,
        page_unmap,
        page_decommit,
        page_commit,
        heap_state,
        clock,
        entropy,
        seed_variable,
        fault,
        int128_divrem,
    })
}

/// Declares the function a table names.
type FunctionId<'a, M> = dyn FnMut(&mut M, &CalleeRef) -> Result<FuncId, Box<ModuleError>> + 'a;

/// Defines every global of every function once, by symbol.
pub(crate) fn define_globals<M: cranelift_module::Module>(
    jit: &mut M,
    module: &Module,
    linkage: Linkage,
    name: &dyn Fn(&str) -> String,
    function_id: &mut FunctionId<'_, M>,
) -> Result<BTreeMap<String, DataId>, CodegenError> {
    let mut data: BTreeMap<String, DataId> = BTreeMap::new();
    let mut seen: BTreeMap<&str, (&str, &Global)> = BTreeMap::new();
    // Every global is declared before one names another.
    for function in module.functions() {
        for global in &function.globals {
            if let Some((_, known)) = seen.get(global.symbol.as_str()) {
                if *known != global {
                    return Err(CodegenError::GlobalClash {
                        symbol: global.symbol.clone(),
                    });
                }
                continue;
            }
            let id = jit
                .declare_data(&name(&global.symbol), linkage, false, false)
                .map_err(|e| compile_error(&function.name, &e))?;
            data.insert(global.symbol.clone(), id);
            seen.insert(&global.symbol, (&function.name, global));
        }
    }
    for (symbol, (of, global)) in seen {
        let mut description = DataDescription::new();
        description.define(global.bytes.clone().into_boxed_slice());
        description.set_align(global.align);
        for reloc in &global.relocs {
            let offset = reloc.offset as u32;
            match &reloc.target {
                Address::Function(target) => {
                    let id = function_id(jit, target).map_err(|e| compile_error(of, &e))?;
                    let code = jit.declare_func_in_data(id, &mut description);
                    description.write_function_addr(offset, code);
                }
                Address::Global(named) => {
                    let named = jit.declare_data_in_data(data[named], &mut description);
                    description.write_data_addr(offset, named, 0);
                }
            }
        }
        jit.define_data(data[symbol], &description)
            .map_err(|e| compile_error(of, &e))?;
    }
    Ok(data)
}
