//! The functions every module carries: writing, exiting and faulting.
//!
//! They are written here as instructions and call the two WASI imports.

use wasm_encoder::{BlockType, Function, Instruction as I, MemArg, MemArgTarget, ValType};

use crate::{FD_WRITE, PROC_EXIT, SCRATCH, SYS_WRITE};

// The status of a program that faults.
const FAULT_STATUS: i32 = mote_ir::fault::FAULT_STATUS;

/// The end of the digits a fault writes; the digits fill backwards from here.
const DIGITS_END: u32 = SCRATCH + 40;

/// The error numbers `sys_write` gives, negated.
const EIO: i64 = 5;
const EBADF: i64 = 9;
const EINVAL: i64 = 22;

fn mem(offset: u64) -> MemArg {
    MemArg {
        offset,
        align: 0,
        target: MemArgTarget::Memory(0),
        ordering: None,
    }
}

fn finish(mut function: Function, instructions: &[I<'static>]) -> Function {
    for instruction in instructions {
        function.instruction(instruction);
    }
    function
}

/// `(fd: i64, length: i64, data: i32) -> i64`: writes every byte through
/// `fd_write`, and gives the count or the negated error number.
pub(crate) fn sys_write() -> Function {
    // Locals: 3 = bytes written so far, 4 = bytes of the last write,
    // 5 = the length as an i32.
    let function = Function::new([(3, ValType::I32)]);
    let fail = |code: i64| [I::I64Const(-code), I::Return];
    let mut body: Vec<I<'static>> = vec![
        // A length below 0 or above what memory holds.
        I::LocalGet(1),
        I::I64Const(0),
        I::I64LtS,
        I::LocalGet(1),
        I::I64Const(0xFFFF_FFFF),
        I::I64GtU,
        I::I32Or,
        I::If(BlockType::Empty),
    ];
    body.extend(fail(EINVAL));
    body.extend([
        I::End,
        I::LocalGet(1),
        I::I64Eqz,
        I::If(BlockType::Empty),
        I::I64Const(0),
        I::Return,
        I::End,
        // Only standard output and error.
        I::LocalGet(0),
        I::I64Const(1),
        I::I64Ne,
        I::LocalGet(0),
        I::I64Const(2),
        I::I64Ne,
        I::I32And,
        I::If(BlockType::Empty),
    ]);
    body.extend(fail(EBADF));
    body.extend([
        I::End,
        I::LocalGet(1),
        I::I32WrapI64,
        I::LocalSet(5),
        I::Loop(BlockType::Empty),
        // iovec: address and length of what is left.
        I::I32Const(SCRATCH as i32),
        I::LocalGet(2),
        I::LocalGet(3),
        I::I32Add,
        I::I32Store(mem(0)),
        I::I32Const(SCRATCH as i32),
        I::LocalGet(5),
        I::LocalGet(3),
        I::I32Sub,
        I::I32Store(mem(4)),
        I::LocalGet(0),
        I::I32WrapI64,
        I::I32Const(SCRATCH as i32),
        I::I32Const(1),
        I::I32Const(SCRATCH as i32 + 8),
        I::Call(FD_WRITE),
        I::If(BlockType::Empty),
    ]);
    body.extend(fail(EIO));
    body.extend([
        I::End,
        I::I32Const(SCRATCH as i32),
        I::I32Load(mem(8)),
        I::LocalTee(4),
        I::I32Eqz,
        I::If(BlockType::Empty),
    ]);
    body.extend(fail(EIO));
    body.extend([
        I::End,
        I::LocalGet(3),
        I::LocalGet(4),
        I::I32Add,
        I::LocalSet(3),
        I::LocalGet(3),
        I::LocalGet(5),
        I::I32LtU,
        I::BrIf(0),
        I::End,
        I::LocalGet(1),
        I::End,
    ]);
    finish(function, &body)
}

/// `(code: i64)`: ends the process.
pub(crate) fn sys_exit() -> Function {
    finish(
        Function::new([]),
        &[
            I::LocalGet(0),
            I::I32WrapI64,
            I::Call(PROC_EXIT),
            I::Unreachable,
            I::End,
        ],
    )
}

/// `(record: i32, first: i64)`: writes the report of a fault record to
/// standard error, with `first` in decimal between its two texts when the
/// record says so, and ends the process with the fault status.
pub(crate) fn fault() -> Function {
    // Locals: 2 = length of the first text, 3 = length of the second,
    // 4 = where the digits start; 5 = the number left to write; 6 = whether
    // it is negative.
    let function = Function::new([(3, ValType::I32), (1, ValType::I64), (1, ValType::I32)]);
    let write = |from: &[I<'static>]| {
        let mut body = vec![I::I64Const(2)];
        body.extend_from_slice(from);
        body.push(I::Call(SYS_WRITE));
        body.push(I::Drop);
        body
    };
    let mut body: Vec<I<'static>> = vec![
        I::LocalGet(0),
        I::I32Load(mem(8)),
        I::LocalSet(2),
        I::LocalGet(0),
        I::I32Load(mem(16)),
        I::LocalSet(3),
    ];
    body.extend(write(&[
        I::LocalGet(2),
        I::I64ExtendI32U,
        I::LocalGet(0),
        I::I32Const(24),
        I::I32Add,
    ]));
    body.extend([
        I::LocalGet(0),
        I::I32Load(mem(0)),
        I::If(BlockType::Empty),
        I::I32Const(DIGITS_END as i32),
        I::LocalSet(4),
        // A signed number that is negative is written as its magnitude.
        I::I64Const(0),
        I::LocalGet(1),
        I::I64Sub,
        I::LocalGet(1),
        I::LocalGet(0),
        I::I32Load(mem(0)),
        I::I32Const(2),
        I::I32Eq,
        I::LocalGet(1),
        I::I64Const(0),
        I::I64LtS,
        I::I32And,
        I::LocalTee(6),
        I::Select,
        I::LocalSet(5),
        I::Loop(BlockType::Empty),
        I::LocalGet(4),
        I::I32Const(1),
        I::I32Sub,
        I::LocalSet(4),
        I::LocalGet(4),
        I::LocalGet(5),
        I::I64Const(10),
        I::I64RemU,
        I::I32WrapI64,
        I::I32Const(i32::from(b'0')),
        I::I32Add,
        I::I32Store8(mem(0)),
        I::LocalGet(5),
        I::I64Const(10),
        I::I64DivU,
        I::LocalSet(5),
        I::LocalGet(5),
        I::I64Const(0),
        I::I64Ne,
        I::BrIf(0),
        I::End,
        I::LocalGet(6),
        I::If(BlockType::Empty),
        I::LocalGet(4),
        I::I32Const(1),
        I::I32Sub,
        I::LocalTee(4),
        I::I32Const(i32::from(b'-')),
        I::I32Store8(mem(0)),
        I::End,
    ]);
    body.extend(write(&[
        I::I32Const(DIGITS_END as i32),
        I::LocalGet(4),
        I::I32Sub,
        I::I64ExtendI32U,
        I::LocalGet(4),
    ]));
    body.push(I::End);
    body.extend(write(&[
        I::LocalGet(3),
        I::I64ExtendI32U,
        I::LocalGet(0),
        I::I32Const(24),
        I::I32Add,
        I::LocalGet(2),
        I::I32Add,
    ]));
    body.extend([
        I::I32Const(FAULT_STATUS),
        I::Call(PROC_EXIT),
        I::Unreachable,
        I::End,
    ]);
    finish(function, &body)
}
