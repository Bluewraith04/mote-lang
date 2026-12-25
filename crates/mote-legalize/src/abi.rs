//! The calling convention: a result by address becomes a leading parameter.

use std::collections::BTreeMap;

use mote_ir::pass::{Pass, PassInfo};
use mote_ir::{BlockId, Callee, Function, InstId, Level, Op, Signature, Type, ValueId};

use crate::emit::Emit;

/// A function that returns the address of a value it owns writes the value
/// through an address its caller gives; a caller gives a slot of its own.
pub struct LowerAbi;

impl Pass for LowerAbi {
    fn info(&self) -> PassInfo {
        PassInfo {
            name: "lower_abi",
            input: Level::L2,
            output: Level::L2,
        }
    }

    fn run(&self, f: &mut Function) {
        if f.abi_lowered {
            mote_base::ice!("the ABI of `{}` is lowered twice", f.name);
        }
        let mut hoisted = Emit::new();
        let mut alias: BTreeMap<ValueId, ValueId> = BTreeMap::new();

        let result = f.sig.memory_ret;
        let result_address = result.map(|_| {
            let address = f.new_value(Type::Ptr);
            f.blocks[0].params.insert(0, address);
            f.sig.params.insert(0, Type::Ptr);
            f.sig.rets.clear();
            f.sig.memory_ret = None;
            address
        });

        for at in 0..f.blocks.len() {
            let block = BlockId(at as u32);
            let mut out = Emit::new();
            let ids: Vec<InstId> = f.block_insts(block).collect();
            for id in ids {
                out.loc = f.inst(id).loc;
                match f.inst(id).op.clone() {
                    Op::Call {
                        mut callee,
                        mut args,
                    } if callee.signature().memory_ret.is_some() => {
                        // The address of an indirect call stays first.
                        let (sig, at) = match &mut callee {
                            Callee::Direct(direct) => (&mut direct.sig, 0),
                            Callee::Indirect(sig) => (sig, 1),
                            Callee::Intrinsic(_) => {
                                mote_base::ice!("an intrinsic gives a result by address")
                            }
                        };
                        let (size, align) = sig.memory_ret.unwrap_or((0, 1));
                        lower_signature(sig);
                        let slot = f.new_slot(size, align);
                        let address = hoisted.one(f, Op::Slot(slot), Type::Ptr);
                        args.insert(at, address);
                        let old = std::mem::take(&mut f.insts[id.index()].results);
                        alias.insert(old[0], address);
                        f.insts[id.index()].op = Op::Call { callee, args };
                        out.ids.push(id);
                    }
                    Op::FuncAddr(mut target) if target.sig.memory_ret.is_some() => {
                        lower_signature(&mut target.sig);
                        f.insts[id.index()].op = Op::FuncAddr(target);
                        out.ids.push(id);
                    }
                    Op::Ret(values) if result.is_some() => {
                        let (size, _) = result.unwrap_or((0, 1));
                        let dst = result_address.unwrap_or_else(|| {
                            mote_base::ice!("a result by address has no address")
                        });
                        out.op(
                            f,
                            Op::Memcpy {
                                dst,
                                src: values[0],
                                size,
                            },
                            &[],
                        );
                        f.insts[id.index()].op = Op::Ret(Vec::new());
                        out.ids.push(id);
                    }
                    _ => out.ids.push(id),
                }
            }
            let mut ids = out.ids;
            if at == 0 {
                let mut entry = std::mem::take(&mut hoisted.ids);
                entry.extend(ids);
                ids = entry;
            }
            let term = ids.pop();
            let block = &mut f.blocks[at];
            block.insts = ids;
            block.term = term;
        }
        // Slots made for calls in later blocks are placed in the entry block.
        if !hoisted.ids.is_empty() {
            let mut entry = std::mem::take(&mut hoisted.ids);
            entry.append(&mut f.blocks[0].insts);
            f.blocks[0].insts = entry;
        }
        f.replace_uses(|v| alias.get(&v).copied().unwrap_or(v));
        f.abi_lowered = true;
    }
}

/// Makes a result by address the first parameter.
fn lower_signature(sig: &mut Signature) {
    sig.params.insert(0, Type::Ptr);
    sig.rets.clear();
    sig.memory_ret = None;
}
