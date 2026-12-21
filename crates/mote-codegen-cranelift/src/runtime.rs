//! The functions that compiled code calls: system calls, faults and helpers.
//!
//! Compiled code reaches these through symbols the JIT registers by name.

#![allow(unsafe_code)] // Compiled code calls these with raw pointers.

use std::io::Write;

use mote_ir::FaultKind;

/// Where and why compiled code faults; one per fault instruction.
#[derive(Debug)]
pub struct FaultSite {
    pub function: String,
    pub kind: FaultKind,
    /// The source place of the fault, rendered by the caller of the compiler.
    pub location: Option<String>,
}

/// The exit status of a program that faults.
pub const FAULT_STATUS: i32 = 101;

const EBADF: i64 = 9;
const EIO: i64 = 5;
const EINVAL: i64 = 22;

/// The first line of a fault report, without the `fault: ` prefix.
pub fn fault_message(kind: FaultKind, operand: u64) -> String {
    match kind {
        FaultKind::OverflowAdd => "integer overflow: addition overflowed".to_string(),
        FaultKind::OverflowSub => "integer overflow: subtraction overflowed".to_string(),
        FaultKind::OverflowMul => "integer overflow: multiplication overflowed".to_string(),
        FaultKind::OverflowNeg => "integer overflow: negation overflowed".to_string(),
        FaultKind::OverflowDiv => "integer overflow: division overflowed".to_string(),
        FaultKind::OverflowRem => "integer overflow: remainder overflowed".to_string(),
        FaultKind::DivideByZero => "division by zero".to_string(),
        FaultKind::RemainderByZero => "remainder by zero".to_string(),
        FaultKind::ShiftOutOfRange => {
            format!("shift out of range: shift amount {operand} out of range")
        }
    }
}

/// The text written to standard error for a fault.
pub fn fault_report(site: &FaultSite, first_operand: u64) -> String {
    let (head, tail) = fault_report_parts(site);
    match tail {
        Some(tail) => format!("{head}{first_operand}{tail}"),
        None => head,
    }
}

/// The report of a fault in two texts with the first operand written between
/// them, or one text when the report does not show an operand.
pub fn fault_report_parts(site: &FaultSite) -> (String, Option<String>) {
    let mut rest = String::new();
    if let Some(location) = &site.location {
        rest.push_str(&format!("   --> {location}\n"));
    }
    rest.push_str(&format!("   = in: {}\n", site.function));
    match site.kind {
        FaultKind::ShiftOutOfRange => (
            "fault: shift out of range: shift amount ".to_string(),
            Some(format!(" out of range\n{rest}")),
        ),
        kind => (format!("fault: {}\n{rest}", fault_message(kind, 0)), None),
    }
}

/// The bytes of a fault site in a built program.
///
/// Three little endian 64 bit words, then the texts: whether a number goes
/// between the texts, the length of the first text and the length of the
/// second.
pub fn fault_record(site: &FaultSite) -> Vec<u8> {
    let (head, tail) = fault_report_parts(site);
    let tail_text = tail.as_deref().unwrap_or("");
    let mut record = Vec::new();
    record.extend_from_slice(&u64::from(tail.is_some()).to_le_bytes());
    record.extend_from_slice(&(head.len() as u64).to_le_bytes());
    record.extend_from_slice(&(tail_text.len() as u64).to_le_bytes());
    record.extend_from_slice(head.as_bytes());
    record.extend_from_slice(tail_text.as_bytes());
    record
}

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

#[cfg(test)]
mod tests {
    use super::*;

    const KINDS: [FaultKind; 9] = [
        FaultKind::OverflowAdd,
        FaultKind::OverflowSub,
        FaultKind::OverflowMul,
        FaultKind::OverflowNeg,
        FaultKind::OverflowDiv,
        FaultKind::OverflowRem,
        FaultKind::DivideByZero,
        FaultKind::RemainderByZero,
        FaultKind::ShiftOutOfRange,
    ];

    /// What the built runtime prints for a record: the texts with the number
    /// between them when the record says so.
    fn print(record: &[u8], first: u64) -> String {
        let word = |at: usize| u64::from_le_bytes(record[at..at + 8].try_into().unwrap()) as usize;
        let (has_number, head, tail) = (word(0), word(8), word(16));
        let text = |from: usize, length: usize| {
            String::from_utf8(record[24 + from..24 + from + length].to_vec()).unwrap()
        };
        let mut out = text(0, head);
        if has_number != 0 {
            out.push_str(&first.to_string());
        }
        out.push_str(&text(head, tail));
        out
    }

    #[test]
    fn a_record_prints_the_report_of_the_jit() {
        for kind in KINDS {
            for location in [None, Some("main.mote:2:5".to_string())] {
                let site = FaultSite {
                    function: "pkg.f".to_string(),
                    kind,
                    location,
                };
                for first in [0, 40, u64::MAX] {
                    assert_eq!(
                        print(&fault_record(&site), first),
                        fault_report(&site, first),
                        "{kind:?}"
                    );
                }
            }
        }
    }
}
