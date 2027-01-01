//! Compiles a module into an object file, and writes the runtime object that
//! goes with it.
//!
//! The object holds one section per function and per datum, under the symbol
//! names of `mote_ir::mangle`. The runtime object defines the functions the
//! compiled code calls and the entry of the program.

use std::collections::BTreeMap;
use std::str::FromStr;

use cranelift_codegen::Context;
use cranelift_codegen::ir::{self, LibCall, UserFuncName};
use cranelift_codegen::isa::{OwnedTargetIsa, lookup};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::FunctionBuilderContext;
use cranelift_module::{DataDescription, Linkage, Module as _};
use cranelift_object::{ObjectBuilder, ObjectModule};
use mote_base::{Target, ice};
use mote_ir::mangle::{data_symbol, function_symbol};
use mote_ir::{CalleeRef, Module};
use target_lexicon::Triple;

use crate::error::CodegenError;
use crate::jit::{check, compile_error, declare_imports, define_globals, setup_error};
use crate::opt::Opt;
use crate::rtobj::{self, System, entry_symbol};
use crate::runtime::fault_record;
use crate::translate::{self, Env, Sites, clif_signature};

/// The name of the function a program starts in.
const ROOT: &str = "pkg";

/// The file format of an object, and so of the image made from it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObjectFormat {
    Coff,
    Elf,
}

/// What a program is built for.
#[derive(Clone, Copy, Debug)]
pub struct BuildTarget {
    pub target: Target,
    pub format: ObjectFormat,
    pub opt: Opt,
    system: System,
    triple: &'static str,
}

impl BuildTarget {
    /// The back end of `target`, if there is one.
    pub fn of(target: Target) -> Result<BuildTarget, CodegenError> {
        let (format, system, triple) = match target {
            Target::X86_64WindowsMsvc => (
                ObjectFormat::Coff,
                System::Windows,
                "x86_64-pc-windows-msvc",
            ),
            Target::X86_64LinuxGnu | Target::X86_64LinuxMusl => {
                (ObjectFormat::Elf, System::Linux, "x86_64-unknown-linux-gnu")
            }
            other => {
                return Err(CodegenError::Unsupported {
                    target: other.spec().triple.to_string(),
                });
            }
        };
        Ok(BuildTarget {
            target,
            format,
            opt: Opt::default(),
            system,
            triple,
        })
    }

    /// The same target, built at the level `opt`.
    pub fn with_opt(mut self, opt: Opt) -> BuildTarget {
        self.opt = opt;
        self
    }

    /// The symbol an image starts at.
    pub fn entry(&self) -> &'static str {
        entry_symbol(self.system)
    }

    /// The symbol of a function of the program.
    pub fn symbol(&self, function: &str) -> Result<String, CodegenError> {
        function_symbol(function).map_err(CodegenError::Symbol)
    }

    fn isa(&self) -> Result<OwnedTargetIsa, CodegenError> {
        let mut flags = settings::builder();
        let mut set = |name: &str, value: &str| flags.set(name, value).map_err(setup_error);
        set("opt_level", self.opt.level())?;
        set("regalloc_algorithm", self.opt.allocator())?;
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
        set("is_pic", "false")?;
        let triple = Triple::from_str(self.triple).map_err(setup_error)?;
        lookup(triple)
            .map_err(setup_error)?
            .finish(settings::Flags::new(flags))
            .map_err(setup_error)
    }

    fn module(&self, name: &str) -> Result<ObjectModule, CodegenError> {
        let names = Box::new(|call: LibCall| match call {
            LibCall::Memcpy => "mote_memcpy".to_string(),
            other => format!("{other}"),
        });
        let mut builder = ObjectBuilder::new(self.isa()?, name, names).map_err(setup_error)?;
        builder.per_function_section(true);
        builder.unwind_info(false);
        builder.per_data_object_section(true);
        Ok(ObjectModule::new(builder))
    }
}

fn emit(module: ObjectModule) -> Result<Vec<u8>, CodegenError> {
    module.finish().emit().map_err(setup_error)
}

/// Compiles every function of a module that is at level L2 into an object.
///
/// `locate` renders the source place of a fault.
pub fn compile_object(
    module: &Module,
    target: &BuildTarget,
    locate: &dyn Fn(mote_ir::Loc) -> String,
) -> Result<Vec<u8>, Vec<CodegenError>> {
    let errors = check(module, 64);
    if !errors.is_empty() {
        return Err(errors);
    }
    let mut object = target.module("mote").map_err(|e| vec![e])?;
    let config = object.isa().frontend_config();
    let call_conv = object.isa().default_call_conv();
    let pointer = config.pointer_type();

    let imports = declare_imports(&mut object, pointer, call_conv).map_err(|e| vec![e])?;
    let mut functions = BTreeMap::new();
    let mut errors = Vec::new();
    for function in module.functions() {
        let symbol = match target.symbol(&function.name) {
            Ok(symbol) => symbol,
            Err(error) => {
                errors.push(error);
                continue;
            }
        };
        let sig = clif_signature(&function.sig, pointer, call_conv);
        match object.declare_function(&symbol, Linkage::Export, &sig) {
            Ok(id) => {
                functions.insert(function.name.clone(), id);
            }
            Err(error) => errors.push(compile_error(&function.name, &error)),
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let data = define_globals(
        &mut object,
        module,
        Linkage::Local,
        &|symbol| data_symbol(ROOT, symbol).unwrap_or_else(|e| ice!("`{ROOT}` has no symbol: {e}")),
        &mut |_, target| Ok(functions[&target.name]),
    )
    .map_err(|e| vec![e])?;

    let mut sites = Sites::Object(Vec::new());
    let mut context = Context::new();
    let mut builder_context = FunctionBuilderContext::new();
    for function in module.functions() {
        let id = functions[&function.name];
        context.clear();
        context.func = ir::Function::with_name_signature(
            UserFuncName::user(0, id.as_u32()),
            clif_signature(&function.sig, pointer, call_conv),
        );
        let mut env = Env {
            module: &mut object,
            functions: &functions,
            data: &data,
            imports: &imports,
            sites: &mut sites,
            locate,
            config,
        };
        translate::translate(&mut env, function, &mut context.func, &mut builder_context);
        if let Err(error) = object.define_function(id, &mut context) {
            errors.push(compile_error(&function.name, &error));
        }
    }
    let Sites::Object(sites) = sites else {
        unreachable!("the sites of an object are data");
    };
    for (id, site) in &sites {
        let mut description = DataDescription::new();
        description.define(fault_record(site).into_boxed_slice());
        description.set_align(8);
        if let Err(error) = object.define_data(*id, &description) {
            errors.push(compile_error(&site.function, &error));
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    emit(object).map_err(|e| vec![e])
}

/// The object with the runtime and the entry, which starts `main`.
///
/// `main` is the name of the function of the program that runs first.
pub fn runtime_object(target: &BuildTarget, main: &str) -> Result<Vec<u8>, CodegenError> {
    let mut object = target.module("mote_runtime")?;
    let config = object.isa().frontend_config();
    let call_conv = object.isa().default_call_conv();
    let main = target.symbol(main)?;
    rtobj::define_runtime(&mut object, config, call_conv, target.system, &main)?;
    emit(object)
}

/// What is wrong with a module before any object is made from it.
pub fn check_module(module: &Module) -> Vec<CodegenError> {
    check(module, 64)
}

/// The object with one function of a module: the function is defined, the
/// functions it calls and the data it uses are left to other objects.
///
/// `locate` renders the source place of a fault. The module is not verified;
/// [`check_module`] does that.
pub fn function_object(
    function: &mote_ir::Function,
    target: &BuildTarget,
    locate: &dyn Fn(mote_ir::Loc) -> String,
) -> Result<Vec<u8>, Vec<CodegenError>> {
    use mote_ir::{Callee, Op};

    let mut object = target.module("mote").map_err(|e| vec![e])?;
    let config = object.isa().frontend_config();
    let call_conv = object.isa().default_call_conv();
    let pointer = config.pointer_type();
    let imports = declare_imports(&mut object, pointer, call_conv).map_err(|e| vec![e])?;

    let mut wanted = vec![(function.name.clone(), function.sig.clone(), Linkage::Export)];
    for inst in &function.insts {
        if let Op::Call {
            callee: Callee::Direct(callee),
            ..
        }
        | Op::FuncAddr(callee) = &inst.op
            && !wanted.iter().any(|(name, ..)| *name == callee.name)
        {
            wanted.push((callee.name.clone(), callee.sig.clone(), Linkage::Import));
        }
    }
    let mut functions = BTreeMap::new();
    for (name, sig, linkage) in wanted {
        let symbol = target.symbol(&name).map_err(|e| vec![e])?;
        let id = object
            .declare_function(&symbol, linkage, &clif_signature(&sig, pointer, call_conv))
            .map_err(|e| vec![compile_error(&name, &e)])?;
        functions.insert(name, id);
    }
    let mut data = BTreeMap::new();
    for global in &function.globals {
        let name = data_symbol(ROOT, &global.symbol)
            .unwrap_or_else(|e| ice!("`{ROOT}` has no symbol: {e}"));
        let id = object
            .declare_data(&name, Linkage::Import, false, false)
            .map_err(|e| vec![compile_error(&function.name, &e)])?;
        data.insert(global.symbol.clone(), id);
    }

    let mut sites = Sites::Object(Vec::new());
    let mut context = Context::new();
    let mut builder_context = FunctionBuilderContext::new();
    let id = functions[&function.name];
    context.func = ir::Function::with_name_signature(
        UserFuncName::user(0, id.as_u32()),
        clif_signature(&function.sig, pointer, call_conv),
    );
    let mut env = Env {
        module: &mut object,
        functions: &functions,
        data: &data,
        imports: &imports,
        sites: &mut sites,
        locate,
        config,
    };
    translate::translate(&mut env, function, &mut context.func, &mut builder_context);
    let mut errors = Vec::new();
    if let Err(error) = object.define_function(id, &mut context) {
        errors.push(compile_error(&function.name, &error));
    }
    let Sites::Object(sites) = sites else {
        unreachable!("the sites of an object are data");
    };
    for (id, site) in &sites {
        let mut description = DataDescription::new();
        description.define(fault_record(site).into_boxed_slice());
        description.set_align(8);
        if let Err(error) = object.define_data(*id, &description) {
            errors.push(compile_error(&site.function, &error));
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    emit(object).map_err(|e| vec![e])
}

/// The object with the data of every function of a module, under symbols
/// the objects of the functions refer to.
pub fn data_object(module: &Module, target: &BuildTarget) -> Result<Vec<u8>, Vec<CodegenError>> {
    let mut object = target.module("mote_data").map_err(|e| vec![e])?;
    let pointer = object.isa().frontend_config().pointer_type();
    let call_conv = object.isa().default_call_conv();
    // The functions a table names are in their own objects.
    let mut import = |object: &mut ObjectModule, callee: &CalleeRef| {
        let symbol = target
            .symbol(&callee.name)
            .unwrap_or_else(|e| ice!("`{}` has no symbol: {e:?}", callee.name));
        let sig = clif_signature(&callee.sig, pointer, call_conv);
        let declared = object.declare_function(&symbol, Linkage::Import, &sig);
        declared.map_err(Box::new)
    };
    define_globals(
        &mut object,
        module,
        Linkage::Export,
        &|symbol| data_symbol(ROOT, symbol).unwrap_or_else(|e| ice!("`{ROOT}` has no symbol: {e}")),
        &mut import,
    )
    .map_err(|e| vec![e])?;
    emit(object).map_err(|e| vec![e])
}
