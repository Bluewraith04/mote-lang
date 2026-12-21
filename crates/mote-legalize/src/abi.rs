//! Aggregates that live in memory cross calls by address.

use mote_ir::pass::{Pass, PassInfo};
use mote_ir::{AggClass, BlockId, Callee, Function, InstId, Level, Op, Signature, Type, ValueId};

use crate::emit::Emit;

/// Parameters of a memory aggregate become addresses and a returned one is
/// written through a leading address parameter.
pub struct LowerAbi;

impl Pass for LowerAbi {
    fn info(&self) -> PassInfo {
        PassInfo {
            name: "lower_abi",
            input: Level::L1,
            output: Level::L1,
        }
    }

    fn run(&self, f: &mut Function) {
        let old_sig = f.sig.clone();
        let sret = returns_memory(f, &old_sig);
        let mut hoisted = Emit::new();
        let mut prologue = Emit::new();

        let mut params = Vec::new();
        let sret_param = sret.then(|| f.new_value(Type::Ptr));
        params.extend(sret_param);
        for param in f.blocks[0].params.clone() {
            if is_memory(f, f.ty(param)) {
                let address = f.new_value(Type::Ptr);
                params.push(address);
                prologue.inst(f, Op::LoadAgg { ptr: address }, vec![param]);
            } else {
                params.push(param);
            }
        }

        let mut lists: Vec<Vec<InstId>> = Vec::new();
        for at in 0..f.blocks.len() {
            let block = BlockId(at as u32);
            let mut out = Emit::new();
            let ids: Vec<InstId> = f.block_insts(block).collect();
            for id in ids {
                out.loc = f.inst(id).loc;
                match f.inst(id).op.clone() {
                    Op::Call {
                        callee: Callee::Direct(mut callee),
                        mut args,
                    } if abi_sig(f, &callee.sig) != callee.sig => {
                        let result_slot = returns_memory(f, &callee.sig)
                            .then(|| memory_slot(f, &mut hoisted, callee.sig.rets[0]));
                        for (arg, ty) in args.iter_mut().zip(&callee.sig.params) {
                            if is_memory(f, *ty) {
                                let slot = memory_slot(f, &mut hoisted, *ty);
                                out.op(
                                    f,
                                    Op::StoreAgg {
                                        value: *arg,
                                        ptr: slot,
                                    },
                                    &[],
                                );
                                *arg = slot;
                            }
                        }
                        let old_results = f.insts[id.index()].results.clone();
                        let new_sig = abi_sig(f, &callee.sig);
                        callee.sig = new_sig;
                        let mut after = Vec::new();
                        if let Some(slot) = result_slot {
                            args.insert(0, slot);
                            after = old_results;
                            f.insts[id.index()].results.clear();
                        }
                        f.insts[id.index()].op = Op::Call {
                            callee: Callee::Direct(callee),
                            args,
                        };
                        out.ids.push(id);
                        if let Some(slot) = result_slot {
                            out.inst(f, Op::LoadAgg { ptr: slot }, after);
                        }
                    }
                    Op::Ret(values) if sret => {
                        let address =
                            sret_param.unwrap_or_else(|| mote_base::ice!("no result address"));
                        out.op(
                            f,
                            Op::StoreAgg {
                                value: values[0],
                                ptr: address,
                            },
                            &[],
                        );
                        f.insts[id.index()].op = Op::Ret(Vec::new());
                        out.ids.push(id);
                    }
                    _ => out.ids.push(id),
                }
            }
            lists.push(out.ids);
        }
        let mut entry = hoisted.ids;
        entry.extend(prologue.ids);
        entry.extend(lists[0].iter().copied());
        lists[0] = entry;
        for (at, mut ids) in lists.into_iter().enumerate() {
            let term = ids.pop();
            let block = &mut f.blocks[at];
            block.insts = ids;
            block.term = term;
        }
        f.blocks[0].params = params;
        f.sig = abi_sig(f, &old_sig);
    }
}

fn is_memory(f: &Function, ty: Type) -> bool {
    matches!(ty, Type::Agg(id) if f.agg(id).class == AggClass::Memory)
}

fn returns_memory(f: &Function, sig: &Signature) -> bool {
    matches!(sig.rets.as_slice(), [ty] if is_memory(f, *ty))
}

/// The signature with memory aggregates passed by address.
fn abi_sig(f: &Function, sig: &Signature) -> Signature {
    let mut params: Vec<Type> = sig
        .params
        .iter()
        .map(|&t| if is_memory(f, t) { Type::Ptr } else { t })
        .collect();
    let mut rets = sig.rets.clone();
    if returns_memory(f, sig) {
        params.insert(0, Type::Ptr);
        rets.clear();
    }
    Signature {
        params,
        rets,
        noreturn: sig.noreturn,
    }
}

/// The address of a new slot that holds a value of the aggregate type.
fn memory_slot(f: &mut Function, hoisted: &mut Emit, ty: Type) -> ValueId {
    let Type::Agg(id) = ty else {
        mote_base::ice!("a slot for a value that is not an aggregate");
    };
    let layout = f.agg(id);
    let (size, align) = (layout.size, layout.align);
    let slot = f.new_slot(size, align);
    hoisted.one(f, Op::Slot(slot), Type::Ptr)
}
