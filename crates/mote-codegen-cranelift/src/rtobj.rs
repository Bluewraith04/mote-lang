//! The runtime of a built program, written as Cranelift functions.
//!
//! The functions have the names and signatures of the ones the JIT registers
//! (`runtime`), so compiled code calls them the same way. They reach the
//! operating system through the kernel32 functions on Windows and through
//! system calls on Linux.

use cranelift_codegen::Context;
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    self, AbiParam, BlockArg, InstBuilder, MemFlagsData, StackSlotData, StackSlotKind, TrapCode,
    UserFuncName, Value, types,
};
use cranelift_codegen::isa::{CallConv, TargetFrontendConfig};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{
    DataDescription, DataId, FuncId, Linkage, Module, ModuleReloc, ModuleRelocTarget,
};
use mote_ir::Intrinsic;

use crate::error::CodegenError;
use crate::jit::compile_error;
use crate::runtime::{FAULT_STATUS, HEAP_STATE};
use crate::translate::{clif_signature, intrinsic_symbol};

/// The operating system the runtime talks to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum System {
    Windows,
    Linux,
}

/// The symbol of the function a built program starts in.
pub(crate) fn entry_symbol(system: System) -> &'static str {
    match system {
        System::Windows => "mote_start",
        System::Linux => "_start",
    }
}

const EBADF: i64 = 9;
const EIO: i64 = 5;
const EINVAL: i64 = 22;

/// The Linux system call numbers of x86_64.
const SYS_WRITE: i64 = 1;
const SYS_MMAP: i64 = 9;
const SYS_MUNMAP: i64 = 11;
const SYS_MADVISE: i64 = 28;
const SYS_CLOCK_GETTIME: i64 = 228;
const CLOCK_MONOTONIC: i64 = 1;
const SYS_EXIT_GROUP: i64 = 231;
const SYS_GETRANDOM: i64 = 318;

/// The arguments of the memory calls on Linux.
const READ_WRITE: i64 = 3;
const PRIVATE_ANONYMOUS: i64 = 0x22;
const DONT_NEED: i64 = 4;

/// The arguments of the memory calls on Windows.
const COMMIT: i64 = 0x1000;
const COMMIT_AND_RESERVE: i64 = 0x3000;
const DECOMMIT: i64 = 0x4000;
const RELEASE: i64 = 0x8000;
const PAGE_READWRITE: i64 = 4;

/// The largest count handed to one `WriteFile`.
const WRITE_CHUNK: i64 = 1 << 30;

/// Where a function is declared and with which signature.
struct Decl {
    id: FuncId,
    sig: ir::Signature,
}

/// The functions that get and give back memory.
struct Pages {
    map: Decl,
    unmap: Decl,
    decommit: Decl,
    commit: Decl,
    clock: Decl,
    entropy: Decl,
    seed_variable: Decl,
}

/// What the generated functions know about the target.
struct Cx {
    pointer: ir::Type,
    call_conv: CallConv,
    config: TargetFrontendConfig,
}

impl Cx {
    fn sig(&self, params: &[ir::Type], returns: &[ir::Type]) -> ir::Signature {
        let mut sig = ir::Signature::new(self.call_conv);
        sig.params = params.iter().map(|&t| AbiParam::new(t)).collect();
        sig.returns = returns.iter().map(|&t| AbiParam::new(t)).collect();
        sig
    }
}

/// Defines the whole runtime in `module`, which gives its symbols.
///
/// `main` is the symbol of the function the program starts in.
pub(crate) fn define_runtime<M: Module>(
    module: &mut M,
    config: TargetFrontendConfig,
    call_conv: CallConv,
    system: System,
    main: &str,
) -> Result<(), CodegenError> {
    let cx = Cx {
        pointer: config.pointer_type(),
        call_conv,
        config,
    };
    let (i64t, ptr) = (types::I64, cx.pointer);
    let declare = |module: &mut M, name: &str, linkage, sig: ir::Signature| {
        let id = module
            .declare_function(name, linkage, &sig)
            .map_err(|e| compile_error(name, &e))?;
        Ok::<Decl, CodegenError>(Decl { id, sig })
    };
    let intrinsic = |i: Intrinsic| clif_signature(&i.signature(), ptr, call_conv);

    let write = declare(
        module,
        intrinsic_symbol(Intrinsic::SysWrite),
        Linkage::Export,
        intrinsic(Intrinsic::SysWrite),
    )?;
    let exit = declare(
        module,
        intrinsic_symbol(Intrinsic::SysExit),
        Linkage::Export,
        intrinsic(Intrinsic::SysExit),
    )?;
    let fault = declare(
        module,
        "mote_fault",
        Linkage::Export,
        cx.sig(&[ptr, i64t, i64t], &[]),
    )?;
    let memcpy = declare(
        module,
        "mote_memcpy",
        Linkage::Export,
        cx.sig(&[ptr, ptr, i64t], &[ptr]),
    )?;
    let divrem = declare(
        module,
        "mote_int128_divrem",
        Linkage::Export,
        cx.sig(&[i64t, i64t, i64t, i64t, i64t, ptr], &[]),
    )?;
    let start = declare(module, "mote_start", Linkage::Export, cx.sig(&[], &[]))?;
    let main = declare(module, main, Linkage::Import, cx.sig(&[], &[]))?;
    let mut page = |i: Intrinsic| {
        let name = intrinsic_symbol(i);
        declare(module, name, Linkage::Export, intrinsic(i))
    };

    let pages = Pages {
        map: page(Intrinsic::PageMap)?,
        unmap: page(Intrinsic::PageUnmap)?,
        decommit: page(Intrinsic::PageDecommit)?,
        commit: page(Intrinsic::PageCommit)?,
        clock: page(Intrinsic::Clock)?,
        entropy: page(Intrinsic::Entropy)?,
        seed_variable: page(Intrinsic::SeedVariable)?,
    };
    match system {
        System::Windows => {
            define_windows(module, &cx, &write, &exit, &pages)?;
            define_windows_seed(module, &cx, &pages)?;
        }
        System::Linux => define_linux(module, &cx, &write, &exit, &pages)?,
    }
    define_fault(module, &cx, &fault, &write, &exit)?;
    define_memcpy(module, &cx, &memcpy)?;
    define_divrem(module, &cx, &divrem)?;
    define_start(module, &cx, &start, &main, &exit)?;
    let heap_state = declare(
        module,
        intrinsic_symbol(Intrinsic::HeapState),
        Linkage::Export,
        intrinsic(Intrinsic::HeapState),
    )?;
    define_heap_state(module, &cx, &heap_state)?;
    Ok(())
}

/// Builds one function from `body`, which fills the entry block.
fn define<M: Module>(
    module: &mut M,
    cx: &Cx,
    decl: &Decl,
    body: impl FnOnce(&mut FunctionBuilder<'_>, &mut M, ir::Block),
) -> Result<(), CodegenError> {
    let mut context = Context::new();
    context.func = ir::Function::with_name_signature(
        UserFuncName::user(0, decl.id.as_u32()),
        decl.sig.clone(),
    );
    let mut builder_context = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut context.func, &mut builder_context);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    body(&mut builder, module, entry);
    builder.seal_all_blocks();
    builder.finalize(cx.config);
    module
        .define_function(decl.id, &mut context)
        .map_err(|e| compile_error("the runtime", &e))
}

fn func_ref<M: Module>(b: &mut FunctionBuilder<'_>, module: &mut M, id: FuncId) -> ir::FuncRef {
    module.declare_func_in_func(id, b.func)
}

fn flags() -> MemFlagsData {
    MemFlagsData::trusted()
}

fn int(b: &mut FunctionBuilder<'_>, ty: ir::Type, value: i64) -> Value {
    b.ins().iconst(ty, value)
}

fn slot(b: &mut FunctionBuilder<'_>, size: u32) -> ir::StackSlot {
    b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, size, 4))
}

fn value_arg(v: Value) -> BlockArg {
    BlockArg::Value(v)
}

/// The system functions on Windows: write and exit through kernel32.
fn define_windows<M: Module>(
    module: &mut M,
    cx: &Cx,
    write: &Decl,
    exit: &Decl,
    pages: &Pages,
) -> Result<(), CodegenError> {
    let (i64t, i32t, ptr) = (types::I64, types::I32, cx.pointer);
    let mut import = |name: &str, sig: ir::Signature| {
        module
            .declare_function(name, Linkage::Import, &sig)
            .map_err(|e| compile_error(name, &e))
    };
    let get_std_handle = import("GetStdHandle", cx.sig(&[i32t], &[i64t]))?;
    let write_file = import("WriteFile", cx.sig(&[i64t, ptr, i32t, ptr, ptr], &[i32t]))?;
    let exit_process = import("ExitProcess", cx.sig(&[i32t], &[]))?;
    let virtual_alloc = import("VirtualAlloc", cx.sig(&[ptr, i64t, i32t, i32t], &[ptr]))?;
    let virtual_free = import("VirtualFree", cx.sig(&[ptr, i64t, i32t], &[i32t]))?;
    let tick_count = import("GetTickCount64", cx.sig(&[], &[i64t]))?;

    define(module, cx, &pages.clock, |b, m, _| {
        let target = func_ref(b, m, tick_count);
        let call = b.ins().call(target, &[]);
        let now = b.inst_results(call)[0];
        let now = b.ins().iadd_imm_s(now, 1);
        b.ins().return_(&[now]);
    })?;

    define(module, cx, &pages.map, |b, m, entry| {
        let size = b.block_params(entry)[0];
        let any = int(b, ptr, 0);
        let how = int(b, i32t, COMMIT_AND_RESERVE);
        let protection = int(b, i32t, PAGE_READWRITE);
        let target = func_ref(b, m, virtual_alloc);
        let call = b.ins().call(target, &[any, size, how, protection]);
        let at = b.inst_results(call)[0];
        b.ins().return_(&[at]);
    })?;

    define(module, cx, &pages.unmap, |b, m, entry| {
        let at = b.block_params(entry)[0];
        // A release takes the whole mapping and no size.
        let none = int(b, i64t, 0);
        let how = int(b, i32t, RELEASE);
        let target = func_ref(b, m, virtual_free);
        b.ins().call(target, &[at, none, how]);
        b.ins().return_(&[]);
    })?;

    define(module, cx, &pages.decommit, |b, m, entry| {
        let (at, size) = {
            let p = b.block_params(entry);
            (p[0], p[1])
        };
        let how = int(b, i32t, DECOMMIT);
        let target = func_ref(b, m, virtual_free);
        b.ins().call(target, &[at, size, how]);
        b.ins().return_(&[]);
    })?;

    define(module, cx, &pages.commit, |b, m, entry| {
        let (at, size) = {
            let p = b.block_params(entry);
            (p[0], p[1])
        };
        let how = int(b, i32t, COMMIT);
        let protection = int(b, i32t, PAGE_READWRITE);
        let target = func_ref(b, m, virtual_alloc);
        let call = b.ins().call(target, &[at, size, how, protection]);
        let got = b.inst_results(call)[0];
        let done = b.ins().icmp_imm_s(IntCC::NotEqual, got, 0);
        let done = b.ins().uextend(i64t, done);
        b.ins().return_(&[done]);
    })?;

    define(module, cx, exit, |b, m, entry| {
        let code = b.block_params(entry)[0];
        let code = b.ins().ireduce(i32t, code);
        let target = func_ref(b, m, exit_process);
        b.ins().call(target, &[code]);
        b.ins().trap(TrapCode::unwrap_user(1));
    })?;

    define(module, cx, write, |b, m, entry| {
        let (fd, length, data) = {
            let p = b.block_params(entry);
            (p[0], p[1], p[2])
        };
        let invalid = b.create_block();
        let empty = b.create_block();
        let check_fd = b.create_block();
        let bad_fd = b.create_block();
        let go = b.create_block();
        let failed = b.create_block();
        let done = b.create_block();
        let result = b.append_block_param(done, i64t);

        let negative = b.ins().icmp_imm_s(IntCC::SignedLessThan, length, 0);
        let not_negative = b.create_block();
        b.ins().brif(negative, invalid, &[], not_negative, &[]);
        b.switch_to_block(invalid);
        let v = int(b, i64t, -EINVAL);
        b.ins().jump(done, &[value_arg(v)]);

        b.switch_to_block(not_negative);
        let zero = b.ins().icmp_imm_s(IntCC::Equal, length, 0);
        b.ins().brif(zero, empty, &[], check_fd, &[]);
        b.switch_to_block(empty);
        let v = int(b, i64t, 0);
        b.ins().jump(done, &[value_arg(v)]);

        b.switch_to_block(check_fd);
        let fd_less = b.ins().iadd_imm_s(fd, -1);
        let known = b
            .ins()
            .icmp_imm_s(IntCC::UnsignedLessThanOrEqual, fd_less, 1);
        b.ins().brif(known, go, &[], bad_fd, &[]);
        b.switch_to_block(bad_fd);
        let v = int(b, i64t, -EBADF);
        b.ins().jump(done, &[value_arg(v)]);

        b.switch_to_block(go);
        // The standard handles are numbered -11 for output and -12 for error.
        let negated = b.ins().ineg(fd);
        let id = b.ins().iadd_imm_s(negated, -10);
        let id = b.ins().ireduce(i32t, id);
        let get = func_ref(b, m, get_std_handle);
        let call = b.ins().call(get, &[id]);
        let handle = b.inst_results(call)[0];
        let written = slot(b, 8);
        let written_at = b.ins().stack_addr(ptr, written, 0);
        let cap = int(b, i64t, WRITE_CHUNK);
        let over = b.ins().icmp(IntCC::UnsignedGreaterThan, length, cap);
        let count = b.ins().select(over, cap, length);
        let count = b.ins().ireduce(i32t, count);
        let null = int(b, ptr, 0);
        let put = func_ref(b, m, write_file);
        let call = b.ins().call(put, &[handle, data, count, written_at, null]);
        let ok = b.inst_results(call)[0];
        let ok = b.ins().icmp_imm_s(IntCC::NotEqual, ok, 0);
        let succeeded = b.create_block();
        b.ins().brif(ok, succeeded, &[], failed, &[]);
        b.switch_to_block(succeeded);
        let n = b.ins().load(i32t, flags(), written_at, 0);
        let n = b.ins().uextend(i64t, n);
        b.ins().jump(done, &[value_arg(n)]);
        b.switch_to_block(failed);
        let v = int(b, i64t, -EIO);
        b.ins().jump(done, &[value_arg(v)]);

        b.switch_to_block(done);
        b.ins().return_(&[result]);
    })
}

/// The system functions on Linux: write and exit through system calls.
fn define_linux<M: Module>(
    module: &mut M,
    cx: &Cx,
    write: &Decl,
    exit: &Decl,
    pages: &Pages,
) -> Result<(), CodegenError> {
    let i64t = types::I64;
    let syscall3 = module
        .declare_function(
            "mote_syscall3",
            Linkage::Export,
            &cx.sig(&[i64t, i64t, i64t, i64t], &[i64t]),
        )
        .map_err(|e| compile_error("mote_syscall3", &e))?;
    // mov rax, rdi; mov rdi, rsi; mov rsi, rdx; mov rdx, rcx; syscall; ret
    const SYSCALL3: [u8; 15] = [
        0x48, 0x89, 0xF8, 0x48, 0x89, 0xF7, 0x48, 0x89, 0xD6, 0x48, 0x89, 0xCA, 0x0F, 0x05, 0xC3,
    ];
    module
        .define_function_bytes(syscall3, 16, &SYSCALL3, &[])
        .map_err(|e| compile_error("mote_syscall3", &e))?;
    let syscall6 = module
        .declare_function(
            "mote_syscall6",
            Linkage::Export,
            &cx.sig(&[i64t; 7], &[i64t]),
        )
        .map_err(|e| compile_error("mote_syscall6", &e))?;
    // mov rax, rdi; mov rdi, rsi; mov rsi, rdx; mov rdx, rcx; mov r10, r8;
    // mov r8, r9; mov r9, [rsp+8]; syscall; ret
    const SYSCALL6: [u8; 26] = [
        0x48, 0x89, 0xF8, 0x48, 0x89, 0xF7, 0x48, 0x89, 0xD6, 0x48, 0x89, 0xCA, 0x4D, 0x89, 0xC2,
        0x4D, 0x89, 0xC8, 0x4C, 0x8B, 0x4C, 0x24, 0x08, 0x0F, 0x05, 0xC3,
    ];
    module
        .define_function_bytes(syscall6, 16, &SYSCALL6, &[])
        .map_err(|e| compile_error("mote_syscall6", &e))?;
    let start = module
        .declare_function("_start", Linkage::Export, &cx.sig(&[], &[]))
        .map_err(|e| compile_error("_start", &e))?;
    let mote_start = module
        .declare_function("mote_start", Linkage::Export, &cx.sig(&[], &[]))
        .map_err(|e| compile_error("mote_start", &e))?;
    let mut description = DataDescription::new();
    description.define_zeroinit(8);
    description.set_align(8);
    let stack = runtime_data(module, "mote_initial_stack", true, &description)?;
    // xor ebp, ebp; mov [rip+mote_initial_stack], rsp; and rsp, -16;
    // call mote_start; ud2
    const START: [u8; 20] = [
        0x31, 0xED, 0x48, 0x89, 0x25, 0, 0, 0, 0, 0x48, 0x83, 0xE4, 0xF0, 0xE8, 0, 0, 0, 0, 0x0F,
        0x0B,
    ];
    let relocs = [
        ModuleReloc {
            offset: 5,
            kind: cranelift_codegen::binemit::Reloc::X86PCRel4,
            name: ModuleRelocTarget::user(1, stack.as_u32()),
            addend: -4,
        },
        ModuleReloc {
            offset: 14,
            kind: cranelift_codegen::binemit::Reloc::X86CallPCRel4,
            name: ModuleRelocTarget::user(0, mote_start.as_u32()),
            addend: -4,
        },
    ];
    define_linux_seed(module, cx, syscall3, stack, pages)?;
    module
        .define_function_bytes(start, 16, &START, &relocs)
        .map_err(|e| compile_error("_start", &e))?;

    define(module, cx, exit, |b, m, entry| {
        let code = b.block_params(entry)[0];
        let number = int(b, i64t, SYS_EXIT_GROUP);
        let zero = int(b, i64t, 0);
        let call = func_ref(b, m, syscall3);
        b.ins().call(call, &[number, code, zero, zero]);
        b.ins().trap(TrapCode::unwrap_user(1));
    })?;

    define(module, cx, write, |b, m, entry| {
        let (fd, length, data) = {
            let p = b.block_params(entry);
            (p[0], p[1], p[2])
        };
        let invalid = b.create_block();
        let not_negative = b.create_block();
        let empty = b.create_block();
        let check_fd = b.create_block();
        let bad_fd = b.create_block();
        let go = b.create_block();
        let done = b.create_block();
        let result = b.append_block_param(done, i64t);

        let negative = b.ins().icmp_imm_s(IntCC::SignedLessThan, length, 0);
        b.ins().brif(negative, invalid, &[], not_negative, &[]);
        b.switch_to_block(invalid);
        let v = int(b, i64t, -EINVAL);
        b.ins().jump(done, &[value_arg(v)]);

        b.switch_to_block(not_negative);
        let zero = b.ins().icmp_imm_s(IntCC::Equal, length, 0);
        b.ins().brif(zero, empty, &[], check_fd, &[]);
        b.switch_to_block(empty);
        let v = int(b, i64t, 0);
        b.ins().jump(done, &[value_arg(v)]);

        b.switch_to_block(check_fd);
        let fd_less = b.ins().iadd_imm_s(fd, -1);
        let known = b
            .ins()
            .icmp_imm_s(IntCC::UnsignedLessThanOrEqual, fd_less, 1);
        b.ins().brif(known, go, &[], bad_fd, &[]);
        b.switch_to_block(bad_fd);
        let v = int(b, i64t, -EBADF);
        b.ins().jump(done, &[value_arg(v)]);

        b.switch_to_block(go);
        let number = int(b, i64t, SYS_WRITE);
        let call = func_ref(b, m, syscall3);
        let call = b.ins().call(call, &[number, fd, data, length]);
        let n = b.inst_results(call)[0];
        b.ins().jump(done, &[value_arg(n)]);

        b.switch_to_block(done);
        b.ins().return_(&[result]);
    })?;

    define(module, cx, &pages.map, |b, m, entry| {
        let size = b.block_params(entry)[0];
        let number = int(b, i64t, SYS_MMAP);
        let any = int(b, i64t, 0);
        let protection = int(b, i64t, READ_WRITE);
        let kind = int(b, i64t, PRIVATE_ANONYMOUS);
        let file = int(b, i64t, -1);
        let offset = int(b, i64t, 0);
        let call = func_ref(b, m, syscall6);
        let call = b
            .ins()
            .call(call, &[number, any, size, protection, kind, file, offset]);
        let at = b.inst_results(call)[0];
        // An error is a negated number of at most 4095.
        let failed = b
            .ins()
            .icmp_imm_s(IntCC::UnsignedGreaterThanOrEqual, at, -4095);
        let null = int(b, i64t, 0);
        let at = b.ins().select(failed, null, at);
        b.ins().return_(&[at]);
    })?;

    for (decl, number, last) in [
        (&pages.unmap, SYS_MUNMAP, 0),
        (&pages.decommit, SYS_MADVISE, DONT_NEED),
    ] {
        define(module, cx, decl, |b, m, entry| {
            let (at, size) = {
                let p = b.block_params(entry);
                (p[0], p[1])
            };
            let number = int(b, i64t, number);
            let last = int(b, i64t, last);
            let call = func_ref(b, m, syscall3);
            b.ins().call(call, &[number, at, size, last]);
            b.ins().return_(&[]);
        })?;
    }

    define(module, cx, &pages.clock, |b, m, _| {
        let time = slot(b, 16);
        let at = b.ins().stack_addr(cx.pointer, time, 0);
        let number = int(b, i64t, SYS_CLOCK_GETTIME);
        let clock = int(b, i64t, CLOCK_MONOTONIC);
        let zero = int(b, i64t, 0);
        let call = func_ref(b, m, syscall3);
        b.ins().call(call, &[number, clock, at, zero]);
        let seconds = b.ins().load(i64t, flags(), at, 0);
        let nanos = b.ins().load(i64t, flags(), at, 8);
        let whole = b.ins().imul_imm_u(seconds, 1000);
        let part = b.ins().udiv_imm_u(nanos, 1_000_000);
        let now = b.ins().iadd(whole, part);
        let now = b.ins().iadd_imm_s(now, 1);
        b.ins().return_(&[now]);
    })?;

    // Anonymous pages are usable when mapped and after they are discarded.
    define(module, cx, &pages.commit, |b, _, _| {
        let done = int(b, i64t, 1);
        b.ins().return_(&[done]);
    })?;
    Ok(())
}

/// `mote_fault(site, first, second)`: writes the report and ends the process.
///
/// A site is three words (whether a number goes between the two texts, the
/// length of the first text, the length of the second) and then the texts.
fn define_fault<M: Module>(
    module: &mut M,
    cx: &Cx,
    fault: &Decl,
    write: &Decl,
    exit: &Decl,
) -> Result<(), CodegenError> {
    let (i64t, ptr) = (types::I64, cx.pointer);
    let (write_id, exit_id) = (write.id, exit.id);
    define(module, cx, fault, |b, m, entry| {
        let (site, first) = {
            let p = b.block_params(entry);
            (p[0], p[1])
        };
        let write = func_ref(b, m, write_id);
        let exit = func_ref(b, m, exit_id);
        let has_number = b.ins().load(i64t, flags(), site, 0);
        let head_length = b.ins().load(i64t, flags(), site, 8);
        let tail_length = b.ins().load(i64t, flags(), site, 16);
        let head = b.ins().iadd_imm_s(site, 24);
        let tail = b.ins().iadd(head, head_length);
        let stderr = int(b, i64t, 2);
        b.ins().call(write, &[stderr, head_length, head]);

        let number = b.create_block();
        let after = b.create_block();
        let digits = b.create_block();
        let pos = b.append_block_param(digits, i64t);
        let rest = b.append_block_param(digits, i64t);
        let print = b.create_block();
        let print_pos = b.append_block_param(print, i64t);
        let has = b.ins().icmp_imm_s(IntCC::NotEqual, has_number, 0);
        // A signed number that is negative is written as its magnitude.
        let signed = b.ins().icmp_imm_s(IntCC::Equal, has_number, 2);
        let below = b.ins().icmp_imm_s(IntCC::SignedLessThan, first, 0);
        let negative = b.ins().band(signed, below);
        let negated = b.ins().ineg(first);
        let magnitude = b.ins().select(negative, negated, first);
        b.ins().brif(has, number, &[], after, &[]);

        // The number is written backwards into a buffer, at least one digit.
        let buffer = slot(b, 32);
        b.switch_to_block(number);
        let end = int(b, i64t, 24);
        b.ins()
            .jump(digits, &[value_arg(end), value_arg(magnitude)]);
        b.switch_to_block(digits);
        let quotient = b.ins().udiv_imm_u(rest, 10);
        let tens = b.ins().imul_imm_u(quotient, 10);
        let digit = b.ins().isub(rest, tens);
        let digit = b.ins().iadd_imm_s(digit, i64::from(b'0'));
        let digit = b.ins().ireduce(types::I8, digit);
        let new_pos = b.ins().iadd_imm_s(pos, -1);
        let base = b.ins().stack_addr(ptr, buffer, 0);
        let at = b.ins().iadd(base, new_pos);
        b.ins().store(flags(), digit, at, 0);
        let more = b.ins().icmp_imm_s(IntCC::NotEqual, quotient, 0);
        b.ins().brif(
            more,
            digits,
            &[value_arg(new_pos), value_arg(quotient)],
            print,
            &[value_arg(new_pos)],
        );
        b.switch_to_block(print);
        let base = b.ins().stack_addr(ptr, buffer, 0);
        // The sign is stored before the digits and printed for a negative one.
        let before = b.ins().iadd_imm_s(print_pos, -1);
        let sign = b.ins().iadd(base, before);
        let minus = int(b, types::I8, i64::from(b'-'));
        b.ins().store(flags(), minus, sign, 0);
        let start = b.ins().select(negative, before, print_pos);
        let at = b.ins().iadd(base, start);
        let end = int(b, i64t, 24);
        let count = b.ins().isub(end, start);
        let stderr = int(b, i64t, 2);
        b.ins().call(write, &[stderr, count, at]);
        b.ins().jump(after, &[]);

        b.switch_to_block(after);
        let stderr = int(b, i64t, 2);
        b.ins().call(write, &[stderr, tail_length, tail]);
        let status = int(b, i64t, i64::from(FAULT_STATUS));
        b.ins().call(exit, &[status]);
        b.ins().trap(TrapCode::unwrap_user(1));
    })
}

/// The variable that fixes the seed of hashing.
const SEED_NAME: &str = "MOTE_HASH_SEED";

/// Declares zeroed or given bytes of the runtime.
fn runtime_data<M: Module>(
    module: &mut M,
    name: &str,
    writable: bool,
    description: &DataDescription,
) -> Result<DataId, CodegenError> {
    let data = module
        .declare_data(name, Linkage::Local, writable, false)
        .map_err(|e| compile_error(name, &e))?;
    module
        .define_data(data, description)
        .map_err(|e| compile_error(name, &e))?;
    Ok(data)
}

/// `mote_entropy` and `mote_seed_variable` on Windows: `ProcessPrng` and
/// `GetEnvironmentVariableA`.
fn define_windows_seed<M: Module>(
    module: &mut M,
    cx: &Cx,
    pages: &Pages,
) -> Result<(), CodegenError> {
    let (i64t, i32t, ptr) = (types::I64, types::I32, cx.pointer);
    let mut import = |name: &str, sig: ir::Signature| {
        module
            .declare_function(name, Linkage::Import, &sig)
            .map_err(|e| compile_error(name, &e))
    };
    let random = import("ProcessPrng", cx.sig(&[ptr, i64t], &[i32t]))?;
    let variable = import(
        "GetEnvironmentVariableA",
        cx.sig(&[ptr, ptr, i32t], &[i32t]),
    )?;
    let mut description = DataDescription::new();
    description.define([SEED_NAME.as_bytes(), &[0]].concat().into_boxed_slice());
    let name = runtime_data(module, "mote_seed_name", false, &description)?;

    define(module, cx, &pages.entropy, |b, m, _| {
        let at = slot(b, 8);
        let at = b.ins().stack_addr(ptr, at, 0);
        let size = int(b, i64t, 8);
        let target = func_ref(b, m, random);
        b.ins().call(target, &[at, size]);
        let bytes = b.ins().load(i64t, flags(), at, 0);
        b.ins().return_(&[bytes]);
    })?;

    define(module, cx, &pages.seed_variable, |b, m, entry| {
        let (at, cap) = {
            let p = b.block_params(entry);
            (p[0], p[1])
        };
        let name = m.declare_data_in_func(name, b.func);
        let name = b.ins().symbol_value(ptr, name);
        let cap = b.ins().ireduce(i32t, cap);
        let target = func_ref(b, m, variable);
        let call = b.ins().call(target, &[name, at, cap]);
        let length = b.inst_results(call)[0];
        let length = b.ins().uextend(i64t, length);
        b.ins().return_(&[length]);
    })
}

/// `mote_entropy` and `mote_seed_variable` on Linux: `getrandom`, and a walk
/// of the environment that stands after the arguments on the first stack.
fn define_linux_seed<M: Module>(
    module: &mut M,
    cx: &Cx,
    syscall3: FuncId,
    stack: DataId,
    pages: &Pages,
) -> Result<(), CodegenError> {
    let (i64t, i8t, ptr) = (types::I64, types::I8, cx.pointer);
    let mut description = DataDescription::new();
    description.define(format!("{SEED_NAME}=").into_bytes().into_boxed_slice());
    let name = runtime_data(module, "mote_seed_name", false, &description)?;
    let prefix = SEED_NAME.len() as i64 + 1;

    define(module, cx, &pages.entropy, |b, m, _| {
        let at = slot(b, 8);
        let at = b.ins().stack_addr(ptr, at, 0);
        let number = int(b, i64t, SYS_GETRANDOM);
        let size = int(b, i64t, 8);
        let none = int(b, i64t, 0);
        let target = func_ref(b, m, syscall3);
        b.ins().call(target, &[number, at, size, none]);
        let bytes = b.ins().load(i64t, flags(), at, 0);
        b.ins().return_(&[bytes]);
    })?;

    define(module, cx, &pages.seed_variable, |b, m, entry| {
        let (at, cap) = {
            let p = b.block_params(entry);
            (p[0], p[1])
        };
        let next = b.create_block();
        let compare = b.create_block();
        let matched = b.create_block();
        let value = b.create_block();
        let keep = b.create_block();
        let store = b.create_block();
        let step = b.create_block();
        let found = b.create_block();
        let unset = b.create_block();
        let entry_at = b.append_block_param(next, ptr);
        let text = b.append_block_param(compare, ptr);
        let index = b.append_block_param(compare, i64t);
        let length = b.append_block_param(value, i64t);

        let stack = m.declare_data_in_func(stack, b.func);
        let stack = b.ins().symbol_value(ptr, stack);
        let stack = b.ins().load(ptr, flags(), stack, 0);
        let count = b.ins().load(i64t, flags(), stack, 0);
        // The count, the arguments and the 0 that ends them.
        let skipped = b.ins().iadd_imm_s(count, 2);
        let skipped = b.ins().imul_imm_s(skipped, 8);
        let first = b.ins().iadd(stack, skipped);
        b.ins().jump(next, &[value_arg(first)]);

        b.switch_to_block(next);
        let variable = b.ins().load(ptr, flags(), entry_at, 0);
        let end = b.ins().icmp_imm_s(IntCC::Equal, variable, 0);
        let zero = int(b, i64t, 0);
        b.ins().brif(
            end,
            unset,
            &[],
            compare,
            &[value_arg(variable), value_arg(zero)],
        );

        // A variable ends in a 0, which no byte of the name is.
        b.switch_to_block(compare);
        let name = m.declare_data_in_func(name, b.func);
        let name = b.ins().symbol_value(ptr, name);
        let wanted = b.ins().iadd(name, index);
        let wanted = b.ins().load(i8t, flags(), wanted, 0);
        let held = b.ins().iadd(text, index);
        let held = b.ins().load(i8t, flags(), held, 0);
        let differs = b.ins().icmp(IntCC::NotEqual, wanted, held);
        let following = b.create_block();
        let same = b.create_block();
        b.ins().brif(differs, following, &[], same, &[]);
        b.switch_to_block(following);
        let after = b.ins().iadd_imm_s(entry_at, 8);
        b.ins().jump(next, &[value_arg(after)]);
        b.switch_to_block(same);
        let index = b.ins().iadd_imm_s(index, 1);
        let whole = b.ins().icmp_imm_s(IntCC::Equal, index, prefix);
        b.ins().brif(
            whole,
            matched,
            &[],
            compare,
            &[value_arg(text), value_arg(index)],
        );

        b.switch_to_block(matched);
        let from = b.ins().iadd_imm_s(text, prefix);
        let zero = int(b, i64t, 0);
        b.ins().jump(value, &[value_arg(zero)]);

        b.switch_to_block(value);
        let source = b.ins().iadd(from, length);
        let byte = b.ins().load(i8t, flags(), source, 0);
        let end = b.ins().icmp_imm_s(IntCC::Equal, byte, 0);
        b.ins().brif(end, found, &[], keep, &[]);
        b.switch_to_block(keep);
        let fits = b.ins().icmp(IntCC::SignedLessThan, length, cap);
        b.ins().brif(fits, store, &[], step, &[]);
        b.switch_to_block(store);
        let destination = b.ins().iadd(at, length);
        b.ins().store(flags(), byte, destination, 0);
        b.ins().jump(step, &[]);
        b.switch_to_block(step);
        let longer = b.ins().iadd_imm_s(length, 1);
        b.ins().jump(value, &[value_arg(longer)]);

        b.switch_to_block(found);
        b.ins().return_(&[length]);
        b.switch_to_block(unset);
        let zero = int(b, i64t, 0);
        b.ins().return_(&[zero]);
    })
}

/// `mote_heap_state()`: the address of the static the heap lives in.
fn define_heap_state<M: Module>(module: &mut M, cx: &Cx, state: &Decl) -> Result<(), CodegenError> {
    let name = "mote_heap";
    let data = module
        .declare_data(name, Linkage::Local, true, false)
        .map_err(|e| compile_error(name, &e))?;
    let mut description = DataDescription::new();
    description.define_zeroinit(HEAP_STATE);
    description.set_align(16);
    module
        .define_data(data, &description)
        .map_err(|e| compile_error(name, &e))?;
    let pointer = cx.pointer;
    define(module, cx, state, |b, m, _| {
        let data = m.declare_data_in_func(data, b.func);
        let at = b.ins().symbol_value(pointer, data);
        b.ins().return_(&[at]);
    })
}

/// `mote_memcpy(dst, src, length)`: copies bytes and gives `dst`.
fn define_memcpy<M: Module>(module: &mut M, cx: &Cx, memcpy: &Decl) -> Result<(), CodegenError> {
    let i64t = types::I64;
    define(module, cx, memcpy, |b, _, entry| {
        let (dst, src, length) = {
            let p = b.block_params(entry);
            (p[0], p[1], p[2])
        };
        let head = b.create_block();
        let index = b.append_block_param(head, i64t);
        let body = b.create_block();
        let done = b.create_block();
        let zero = int(b, i64t, 0);
        b.ins().jump(head, &[value_arg(zero)]);
        b.switch_to_block(head);
        let below = b.ins().icmp(IntCC::UnsignedLessThan, index, length);
        b.ins().brif(below, body, &[], done, &[]);
        b.switch_to_block(body);
        let from = b.ins().iadd(src, index);
        let to = b.ins().iadd(dst, index);
        let byte = b.ins().load(types::I8, flags(), from, 0);
        b.ins().store(flags(), byte, to, 0);
        let next = b.ins().iadd_imm_s(index, 1);
        b.ins().jump(head, &[value_arg(next)]);
        b.switch_to_block(done);
        b.ins().return_(&[dst]);
    })
}

/// `mote_int128_divrem(op, a_low, a_high, b_low, b_high, out)`.
///
/// Binary long division: one quotient bit per round, 128 rounds.
fn define_divrem<M: Module>(module: &mut M, cx: &Cx, divrem: &Decl) -> Result<(), CodegenError> {
    let (i64t, i128t) = (types::I64, types::I128);
    define(module, cx, divrem, |b, _, entry| {
        let p = b.block_params(entry).to_vec();
        let (op, out) = (p[0], p[5]);
        let a = b.ins().iconcat(p[1], p[2]);
        let divisor = b.ins().iconcat(p[3], p[4]);

        // Signed operations (0 and 2) divide the magnitudes.
        let low = b.ins().band_imm_u(op, 1);
        let signed = b.ins().icmp_imm_s(IntCC::Equal, low, 0);
        let a_negative = b.ins().icmp_imm_s(IntCC::SignedLessThan, a, 0);
        let b_negative = b.ins().icmp_imm_s(IntCC::SignedLessThan, divisor, 0);
        let a_negative = b.ins().band(a_negative, signed);
        let b_negative = b.ins().band(b_negative, signed);
        let a_neg = b.ins().ineg(a);
        let b_neg = b.ins().ineg(divisor);
        let ua = b.ins().select(a_negative, a_neg, a);
        let ub = b.ins().select(b_negative, b_neg, divisor);

        let head = b.create_block();
        let round = b.append_block_param(head, i64t);
        let quotient = b.append_block_param(head, i128t);
        let remainder = b.append_block_param(head, i128t);
        let body = b.create_block();
        let finish = b.create_block();
        let zero = int(b, i64t, 0);
        let zero128 = b.ins().uextend(i128t, zero);
        b.ins().jump(
            head,
            &[value_arg(zero), value_arg(zero128), value_arg(zero128)],
        );

        b.switch_to_block(head);
        let more = b.ins().icmp_imm_s(IntCC::UnsignedLessThan, round, 128);
        b.ins().brif(more, body, &[], finish, &[]);

        b.switch_to_block(body);
        let from_top = b.ins().ineg(round);
        let shift = b.ins().iadd_imm_s(from_top, 127);
        let moved = b.ins().ushr(ua, shift);
        let bit = b.ins().band_imm_u(moved, 1);
        let carry = b.ins().ushr_imm_u(remainder, 127);
        let shifted = b.ins().ishl_imm_u(remainder, 1);
        let next = b.ins().bor(shifted, bit);
        let at_least = b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, next, ub);
        let carried = b.ins().icmp_imm_s(IntCC::NotEqual, carry, 0);
        let takes = b.ins().bor(at_least, carried);
        let reduced = b.ins().isub(next, ub);
        let new_remainder = b.ins().select(takes, reduced, next);
        let doubled = b.ins().ishl_imm_u(quotient, 1);
        let with_bit = b.ins().bor_imm_u(doubled, 1);
        let new_quotient = b.ins().select(takes, with_bit, doubled);
        let next_round = b.ins().iadd_imm_s(round, 1);
        b.ins().jump(
            head,
            &[
                value_arg(next_round),
                value_arg(new_quotient),
                value_arg(new_remainder),
            ],
        );

        b.switch_to_block(finish);
        let is_rem = b.ins().icmp_imm_s(IntCC::UnsignedGreaterThanOrEqual, op, 2);
        let magnitude = b.ins().select(is_rem, remainder, quotient);
        let differ = b.ins().bxor(a_negative, b_negative);
        let negate = b.ins().select(is_rem, a_negative, differ);
        let negated = b.ins().ineg(magnitude);
        let result = b.ins().select(negate, negated, magnitude);
        // A zero divisor gives the dividend for a signed division and zero
        // for every other operation.
        let div_by_zero = b.ins().icmp_imm_s(IntCC::Equal, divisor, 0);
        let is_signed_div = b.ins().icmp_imm_s(IntCC::Equal, op, 0);
        let zero_result = b.ins().select(is_signed_div, a, zero128);
        let result = b.ins().select(div_by_zero, zero_result, result);
        let (result_low, result_high) = b.ins().isplit(result);
        b.ins().store(flags(), result_low, out, 0);
        b.ins().store(flags(), result_high, out, 8);
        b.ins().return_(&[]);
    })
}

/// `mote_start()`: runs the program and ends the process with status 0.
fn define_start<M: Module>(
    module: &mut M,
    cx: &Cx,
    start: &Decl,
    main: &Decl,
    exit: &Decl,
) -> Result<(), CodegenError> {
    let (main_id, exit_id) = (main.id, exit.id);
    define(module, cx, start, |b, m, _| {
        let main = func_ref(b, m, main_id);
        let exit = func_ref(b, m, exit_id);
        b.ins().call(main, &[]);
        let status = int(b, types::I64, 0);
        b.ins().call(exit, &[status]);
        b.ins().trap(TrapCode::unwrap_user(1));
    })
}

#[cfg(test)]
mod tests {
    use cranelift_codegen::isa::CallConv;
    use cranelift_module::{Linkage, Module};

    use super::*;
    use crate::jit::new_module;

    /// Defines one runtime function in a JIT module and gives its address.
    fn jit(
        name: &str,
        params: &[ir::Type],
        returns: &[ir::Type],
        define_it: fn(&mut cranelift_jit::JITModule, &Cx, &Decl) -> Result<(), CodegenError>,
    ) -> (cranelift_jit::JITModule, usize) {
        let mut module = new_module(crate::opt::Opt::Debug).expect("the JIT module is made");
        let config = module.isa().frontend_config();
        let call_conv: CallConv = module.isa().default_call_conv();
        let cx = Cx {
            pointer: config.pointer_type(),
            call_conv,
            config,
        };
        let sig = cx.sig(params, returns);
        let id = module
            .declare_function(name, Linkage::Export, &sig)
            .expect("the function is declared");
        define_it(&mut module, &cx, &Decl { id, sig }).expect("the function is defined");
        module
            .finalize_definitions()
            .expect("the module is finalized");
        let address = module.get_finalized_function(id) as usize;
        (module, address)
    }

    type Divrem = extern "C" fn(u64, u64, u64, u64, u64, *mut u64);

    fn divrem(op: u64, a: i128, b: i128, function: Divrem) -> i128 {
        let mut out = [0u64; 2];
        function(
            op,
            a as u64,
            (a >> 64) as u64,
            b as u64,
            (b >> 64) as u64,
            out.as_mut_ptr(),
        );
        (i128::from(out[1]) << 64) | i128::from(out[0])
    }

    #[test]
    #[allow(unsafe_code)] // Calls the code the test compiled.
    fn division_of_128_bit_integers_matches_the_machine() {
        let i64t = types::I64;
        let (_module, address) = jit(
            "divrem",
            &[i64t, i64t, i64t, i64t, i64t, i64t],
            &[],
            define_divrem,
        );
        // SAFETY: the address is the finalized function with this signature.
        let function: Divrem = unsafe { std::mem::transmute(address) };
        let values: [i128; 12] = [
            0,
            1,
            -1,
            7,
            -7,
            1 << 64,
            -(1 << 64) - 5,
            i128::MAX,
            i128::MIN,
            i128::MIN + 1,
            0x1234_5678_9abc_def0_1122_3344_5566_7788,
            -0x0fed_cba9_8765_4321_0123_4567_89ab_cdef,
        ];
        for &a in &values {
            for &b in &values {
                let (ua, ub) = (a as u128, b as u128);
                let expected = [
                    a.checked_div(b)
                        .unwrap_or(if b == 0 { a } else { i128::MIN }),
                    ua.checked_div(ub).unwrap_or(0) as i128,
                    a.checked_rem(b).unwrap_or(0),
                    ua.checked_rem(ub).unwrap_or(0) as i128,
                ];
                for (op, want) in expected.into_iter().enumerate() {
                    assert_eq!(divrem(op as u64, a, b, function), want, "op {op}: {a} {b}");
                }
            }
        }
    }

    #[test]
    #[allow(unsafe_code)] // Calls the code the test compiled.
    fn copying_moves_every_byte() {
        let (_module, address) = jit(
            "copy",
            &[types::I64, types::I64, types::I64],
            &[types::I64],
            define_memcpy,
        );
        // SAFETY: the address is the finalized function with this signature.
        let copy: extern "C" fn(*mut u8, *const u8, usize) -> *mut u8 =
            unsafe { std::mem::transmute(address) };
        let from: Vec<u8> = (0..200).map(|i| i as u8).collect();
        for length in [0, 1, 7, 8, 9, 199, 200] {
            let mut to = vec![0xAAu8; 200];
            let returned = copy(to.as_mut_ptr(), from.as_ptr(), length);
            assert_eq!(returned, to.as_mut_ptr());
            assert_eq!(&to[..length], &from[..length]);
            assert!(to[length..].iter().all(|&b| b == 0xAA));
        }
    }
}
