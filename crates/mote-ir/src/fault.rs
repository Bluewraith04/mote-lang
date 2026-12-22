//! The text a fault prints and the record that carries it in a built program.

use crate::ir::FaultKind;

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
        FaultKind::UnwrapNull => "unwrapped null".to_string(),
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

#[cfg(test)]
mod tests {
    use super::*;

    const KINDS: [FaultKind; 10] = [
        FaultKind::UnwrapNull,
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
