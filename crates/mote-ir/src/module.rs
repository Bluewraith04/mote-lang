//! A set of functions that are generated and checked together.

use std::collections::BTreeMap;

use crate::ir::{Address, Callee, Function, Op, Signature, Type};
use crate::verify::{Rule, VerifyError, verify};

/// Functions by name.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Module {
    functions: BTreeMap<String, Function>,
}

impl Module {
    pub fn insert(&mut self, function: Function) {
        self.functions.insert(function.name.clone(), function);
    }

    pub fn get(&self, name: &str) -> Option<&Function> {
        self.functions.get(name)
    }

    /// The functions in the order of their names.
    pub fn functions(&self) -> Vec<&Function> {
        self.functions.values().collect()
    }

    pub fn len(&self) -> usize {
        self.functions.len()
    }

    pub fn is_empty(&self) -> bool {
        self.functions.is_empty()
    }

    /// What is wrong with each function, and with the calls between them.
    ///
    /// A call to a function of the module must name the signature that
    /// function has.
    pub fn verify(&self) -> Vec<VerifyError> {
        let mut errors = Vec::new();
        for function in self.functions.values() {
            errors.extend(verify(function));
            let called = function.insts.iter().filter_map(|inst| match &inst.op {
                Op::Call {
                    callee: Callee::Direct(target),
                    ..
                }
                | Op::FuncAddr(target) => Some(target),
                _ => None,
            });
            let relocs = function.globals.iter().flat_map(|g| &g.relocs);
            let addressed = relocs.filter_map(|reloc| match &reloc.target {
                Address::Function(target) => Some(target),
                Address::Global(_) => None,
            });
            for target in called.chain(addressed) {
                match self.functions.get(&target.name) {
                    Some(callee) if !same_signature(callee, &callee.sig, function, &target.sig) => {
                        errors.push(VerifyError {
                            rule: Rule::Calls,
                            function: function.name.clone(),
                            block: None,
                            message: format!(
                                "the call of `{}` assumes another signature",
                                target.name
                            ),
                        })
                    }
                    Some(callee) if callee.suspends != target.suspends => {
                        errors.push(VerifyError {
                            rule: Rule::Calls,
                            function: function.name.clone(),
                            block: None,
                            message: format!(
                                "the call of `{}` disagrees with it on suspending",
                                target.name
                            ),
                        })
                    }
                    Some(callee) if callee.level != function.level => errors.push(VerifyError {
                        rule: Rule::Level,
                        function: function.name.clone(),
                        block: None,
                        message: format!("`{}` is at another level than its caller", target.name),
                    }),
                    Some(_) => {}
                    None => errors.push(VerifyError {
                        rule: Rule::Calls,
                        function: function.name.clone(),
                        block: None,
                        message: format!("the callee `{}` is not in the module", target.name),
                    }),
                }
            }
        }
        errors
    }
}

/// Whether two signatures agree, each read against the layouts of its own function.
fn same_signature(a: &Function, sa: &Signature, b: &Function, sb: &Signature) -> bool {
    let same = |x: &[Type], y: &[Type]| {
        x.len() == y.len()
            && x.iter().zip(y).all(|(&x, &y)| match (x, y) {
                (Type::Agg(x), Type::Agg(y)) => {
                    let (x, y) = (a.agg(x), b.agg(y));
                    (&x.name, x.size, x.align, &x.class) == (&y.name, y.size, y.align, &y.class)
                }
                (x, y) => x == y,
            })
    };
    sa.noreturn == sb.noreturn
        && sa.memory_ret == sb.memory_ret
        && same(&sa.params, &sb.params)
        && same(&sa.rets, &sb.rets)
}
