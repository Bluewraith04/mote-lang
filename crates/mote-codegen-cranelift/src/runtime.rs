//! The functions that compiled code calls: system calls, faults and helpers.
//!
//! Compiled code reaches these through symbols the JIT registers by name.

#![allow(unsafe_code)] // Compiled code calls these with raw pointers.

use std::alloc::Layout;
use std::io::Write;

use mote_ir::fault::fault_report;
pub use mote_ir::fault::{
    FAULT_STATUS, FaultSite, fault_message, fault_record, fault_report_parts,
};

const EBADF: i64 = 9;
const EIO: i64 = 5;
const EINVAL: i64 = 22;

/// Writes bytes to standard output or error; gives the count or the negated
/// error number.
///
/// # Safety
///
/// `data` points to `length` readable bytes.
pub unsafe extern "C" fn mote_sys_write(fd: i64, length: i64, data: *const u8) -> i64 {
    let Ok(length) = usize::try_from(length) else {
        return -EINVAL;
    };
    if length == 0 {
        return 0;
    }
    // SAFETY: compiled code passes the address and length of one object.
    let bytes = unsafe { std::slice::from_raw_parts(data, length) };
    let written = match fd {
        1 => {
            let mut out = std::io::stdout().lock();
            out.write_all(bytes).and_then(|()| out.flush())
        }
        2 => {
            let mut err = std::io::stderr().lock();
            err.write_all(bytes).and_then(|()| err.flush())
        }
        _ => return -EBADF,
    };
    match written {
        Ok(()) => length as i64,
        Err(error) => -i64::from(error.raw_os_error().unwrap_or(EIO as i32)),
    }
}

/// Ends the process.
pub extern "C" fn mote_sys_exit(code: i64) -> ! {
    let _ = std::io::stdout().flush();
    std::process::exit(code as i32)
}

/// The alignment of the blocks `mote_page_map` gives.
const PAGE: usize = 4096;

/// The layout of a mapping of `size` bytes.
fn pages(size: i64) -> Option<Layout> {
    let size = usize::try_from(size).ok().filter(|&size| size > 0)?;
    Layout::from_size_align(size, PAGE).ok()
}

/// New zeroed memory of `size` bytes, or null.
pub extern "C" fn mote_page_map(size: i64) -> *mut u8 {
    match pages(size) {
        // SAFETY: the size is not 0.
        Some(layout) => unsafe { std::alloc::alloc_zeroed(layout) },
        None => std::ptr::null_mut(),
    }
}

/// Gives back a mapping.
///
/// # Safety
///
/// `at` is what `mote_page_map` gave for `size` bytes, and is not used again.
pub unsafe extern "C" fn mote_page_unmap(at: *mut u8, size: i64) {
    if let Some(layout) = pages(size) {
        // SAFETY: the caller states the block and its size.
        unsafe { std::alloc::dealloc(at, layout) }
    }
}

/// Discards the contents of a part of a mapping, which reads as zeroes.
///
/// # Safety
///
/// `size` bytes at `at` are in a mapping.
pub unsafe extern "C" fn mote_page_decommit(at: *mut u8, size: i64) {
    if let Ok(size) = usize::try_from(size) {
        // SAFETY: the caller states the range.
        unsafe { std::ptr::write_bytes(at, 0, size) }
    }
}

/// Makes a decommitted range usable; it always is.
pub extern "C" fn mote_page_commit(_at: *mut u8, _size: i64) -> i64 {
    1
}

/// The bytes of the static the heap lives in.
pub(crate) const HEAP_STATE: usize = 4096;

#[repr(C, align(16))]
struct HeapState(std::cell::UnsafeCell<[u8; HEAP_STATE]>);

// SAFETY: only the one thread of a compiled program reaches it.
unsafe impl Sync for HeapState {}

static STATE: HeapState = HeapState(std::cell::UnsafeCell::new([0; HEAP_STATE]));

/// The static the heap lives in, which starts as zeroes.
pub extern "C" fn mote_heap_state() -> *mut u8 {
    STATE.0.get().cast()
}

/// Random bytes of the operating system.
pub extern "C" fn mote_entropy() -> i64 {
    use std::hash::{BuildHasher, Hasher};
    // The keys of a `RandomState` come from the operating system.
    std::collections::hash_map::RandomState::new()
        .build_hasher()
        .finish() as i64
}

/// Writes the text of `MOTE_HASH_SEED`, up to `cap` bytes, and gives its
/// length, or 0 where it is unset.
///
/// # Safety
///
/// `at` is `cap` bytes that may be written.
pub unsafe extern "C" fn mote_seed_variable(at: *mut u8, cap: i64) -> i64 {
    let Some(value) = std::env::var_os("MOTE_HASH_SEED") else {
        return 0;
    };
    let bytes = value.as_encoded_bytes();
    let count = bytes.len().min(usize::try_from(cap).unwrap_or(0));
    // SAFETY: the caller states the room, and `count` is within it.
    unsafe { std::ptr::copy_nonoverlapping(bytes.as_ptr(), at, count) }
    i64::try_from(bytes.len()).unwrap_or(i64::MAX)
}

/// Milliseconds since the first call, from 1.
pub extern "C" fn mote_clock() -> i64 {
    static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
    let start = START.get_or_init(std::time::Instant::now);
    i64::try_from(start.elapsed().as_millis()).map_or(i64::MAX, |ms| ms.saturating_add(1))
}

/// Reports a fault and ends the process with the fault status.
///
/// # Safety
///
/// `site` points to a `FaultSite` that is alive.
pub unsafe extern "C" fn mote_fault(site: *const FaultSite, first: u64, _second: u64) -> ! {
    // SAFETY: compiled code passes the address of a site that the program owns.
    let site = unsafe { &*site };
    let report = fault_report(site, first);
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().write_all(report.as_bytes());
    std::process::exit(FAULT_STATUS)
}

/// Copies bytes between regions that do not overlap; gives `dst`.
///
/// # Safety
///
/// `src` and `dst` point to `length` bytes each, in regions that do not overlap.
pub unsafe extern "C" fn mote_memcpy(dst: *mut u8, src: *const u8, length: usize) -> *mut u8 {
    // SAFETY: the callers copy between two objects of at least `length` bytes.
    unsafe { std::ptr::copy_nonoverlapping(src, dst, length) };
    dst
}

/// Division and remainder of 128 bit integers, which have no instruction.
///
/// `op` is 0 for signed division, 1 for unsigned division, 2 for signed
/// remainder and 3 for unsigned remainder. The operands are halves, low then
/// high; the result is written to `out` as low then high. The checks that
/// fault ran before the call, so a zero divisor and the one signed overflow
/// give a wrapped value.
///
/// # Safety
///
/// `out` points to 16 writable bytes.
pub unsafe extern "C" fn mote_int128_divrem(
    op: u64,
    a_low: u64,
    a_high: u64,
    b_low: u64,
    b_high: u64,
    out: *mut u64,
) {
    let a = (u128::from(a_high) << 64) | u128::from(a_low);
    let b = (u128::from(b_high) << 64) | u128::from(b_low);
    let (sa, sb) = (a as i128, b as i128);
    let result = match op {
        0 => sa.checked_div(sb).map_or(a, |v| v as u128),
        1 => a.checked_div(b).unwrap_or(0),
        2 => sa.checked_rem(sb).map_or(0, |v| v as u128),
        _ => a.checked_rem(b).unwrap_or(0),
    };
    // SAFETY: compiled code passes the address of a 16 byte slot.
    unsafe {
        out.write(result as u64);
        out.add(1).write((result >> 64) as u64);
    }
}
