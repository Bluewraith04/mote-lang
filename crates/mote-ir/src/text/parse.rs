//! Reads the text form.

use std::collections::BTreeMap;
use std::fmt;

use super::names::{
    BINARY, CASTS, FLOAT_PREDS, INT_PREDS, OVERFLOW, UNARY, fault_kind, intrinsic, lookup,
    scalar_from_name, vector_from_name,
};
use crate::ir::{
    Address, AggClass, AggField, AggId, AggLayout, AggVariant, Block, BlockId, Callee, CalleeRef,
    Edge, FieldKind, Function, Global, GlobalId, GlobalKind, Inst, Level, Loc, LocId, Op, Reloc,
    Signature, Slot, SlotId, Tag, Type, ValueId,
};
use crate::module::Module;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub line: usize,
    pub message: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: {}", self.line, self.message)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Word(String),
    Value(String),
    Sym(String),
    Str(String),
    P(char),
    Arrow,
}

type Res<T> = Result<T, String>;

fn lex(line: &str) -> Res<Vec<Tok>> {
    let chars: Vec<char> = line.chars().collect();
    let mut at = 0;
    let mut out = Vec::new();
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '$';
    while at < chars.len() {
        let c = chars[at];
        if c.is_whitespace() {
            at += 1;
        } else if c == '"' {
            let mut text = String::new();
            at += 1;
            loop {
                match chars.get(at) {
                    None => return Err("a string is not closed".to_string()),
                    Some('"') => break,
                    Some('\\') => {
                        at += 1;
                        text.push(*chars.get(at).ok_or("a string is not closed")?);
                    }
                    Some(&c) => text.push(c),
                }
                at += 1;
            }
            at += 1;
            out.push(Tok::Str(text));
        } else if c == '-' && chars.get(at + 1) == Some(&'>') {
            out.push(Tok::Arrow);
            at += 2;
        } else if c == '%' {
            let start = at + 1;
            at = start;
            while at < chars.len() && word(chars[at]) {
                at += 1;
            }
            out.push(Tok::Value(chars[start..at].iter().collect()));
        } else if c == '@' {
            let start = at + 1;
            at = start;
            while at < chars.len() && !chars[at].is_whitespace() && !"(),".contains(chars[at]) {
                at += 1;
            }
            out.push(Tok::Sym(chars[start..at].iter().collect()));
        } else if word(c) {
            let start = at;
            while at < chars.len() && word(chars[at]) {
                at += 1;
            }
            out.push(Tok::Word(chars[start..at].iter().collect()));
        } else if "()[]{},:=!|".contains(c) {
            out.push(Tok::P(c));
            at += 1;
        } else {
            return Err(format!("unexpected character `{c}`"));
        }
    }
    Ok(out)
}

struct Cursor<'a> {
    toks: &'a [Tok],
    at: usize,
}

impl Cursor<'_> {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.at)
    }

    fn next(&mut self) -> Res<Tok> {
        let tok = self
            .toks
            .get(self.at)
            .cloned()
            .ok_or("the line ends too early")?;
        self.at += 1;
        Ok(tok)
    }

    fn done(&self) -> bool {
        self.at >= self.toks.len()
    }

    fn eat_p(&mut self, c: char) -> bool {
        if self.peek() == Some(&Tok::P(c)) {
            self.at += 1;
            true
        } else {
            false
        }
    }

    fn expect_p(&mut self, c: char) -> Res<()> {
        if self.eat_p(c) {
            Ok(())
        } else {
            Err(format!("`{c}` expected"))
        }
    }

    fn word(&mut self) -> Res<String> {
        match self.next()? {
            Tok::Word(w) => Ok(w),
            other => Err(format!("a word expected, found {other:?}")),
        }
    }

    fn expect_word(&mut self, text: &str) -> Res<()> {
        let w = self.word()?;
        if w == text {
            Ok(())
        } else {
            Err(format!("`{text}` expected, found `{w}`"))
        }
    }

    fn eat_word(&mut self, text: &str) -> bool {
        if self.peek() == Some(&Tok::Word(text.to_string())) {
            self.at += 1;
            true
        } else {
            false
        }
    }

    fn string(&mut self) -> Res<String> {
        match self.next()? {
            Tok::Str(s) => Ok(s),
            other => Err(format!("a string expected, found {other:?}")),
        }
    }

    fn number(&mut self) -> Res<u128> {
        let w = self.word()?;
        if let Some(hex) = w.strip_prefix("0x") {
            u128::from_str_radix(hex, 16).map_err(|_| format!("`{w}` is not a number"))
        } else {
            w.parse().map_err(|_| format!("`{w}` is not a number"))
        }
    }

    fn u32(&mut self) -> Res<u32> {
        u32::try_from(self.number()?).map_err(|_| "a number is too large".to_string())
    }

    /// `key=number`.
    fn keyed(&mut self, key: &str) -> Res<u128> {
        self.expect_word(key)?;
        self.expect_p('=')?;
        self.number()
    }

    /// A word of a letter and a number, such as `b3`.
    fn indexed(&mut self, letter: char) -> Res<u32> {
        let w = self.word()?;
        w.strip_prefix(letter)
            .and_then(|n| n.parse().ok())
            .ok_or_else(|| format!("`{w}` is not a `{letter}` index"))
    }

    fn ty(&mut self) -> Res<Type> {
        let w = self.word()?;
        if let Some(t) = scalar_from_name(&w) {
            return Ok(t);
        }
        if let Some(t) = vector_from_name(&w) {
            return Ok(t);
        }
        w.strip_prefix('a')
            .and_then(|n| n.parse().ok())
            .map(|n| Type::Agg(AggId(n)))
            .ok_or_else(|| format!("`{w}` is not a type"))
    }

    fn types(&mut self) -> Res<Vec<Type>> {
        let mut out = Vec::new();
        self.expect_p('(')?;
        if self.eat_p(')') {
            return Ok(out);
        }
        loop {
            out.push(self.ty()?);
            if self.eat_p(')') {
                return Ok(out);
            }
            self.expect_p(',')?;
        }
    }

    fn rets(&mut self, sig: &mut Signature) -> Res<()> {
        if self.eat_word("noreturn") {
            sig.noreturn = true;
        } else if self.peek() == Some(&Tok::P('(')) {
            sig.rets = self.types()?;
        } else {
            sig.rets = vec![self.ty()?];
        }
        if self.eat_word("memory") {
            self.expect_p('(')?;
            let size = self.number()?;
            self.expect_p(',')?;
            let align = self.number()?;
            self.expect_p(')')?;
            sig.memory_ret = Some((size as u64, align as u64));
        }
        Ok(())
    }

    fn level(&mut self) -> Res<Level> {
        match self.word()?.as_str() {
            "L0" => Ok(Level::L0),
            "L1" => Ok(Level::L1),
            "L2" => Ok(Level::L2),
            other => Err(format!("`{other}` is not a level")),
        }
    }
}

struct Parser {
    f: Function,
    values: BTreeMap<String, ValueId>,
    blocks: BTreeMap<String, BlockId>,
}

/// Reads one function.
pub fn parse_function(text: &str) -> Result<Function, ParseError> {
    let lines: Vec<(usize, &str)> = text
        .lines()
        .enumerate()
        .map(|(at, line)| (at + 1, line))
        .filter(|(_, line)| !line.trim().is_empty() && !line.trim_start().starts_with('#'))
        .collect();
    parse_lines(&lines)
}

/// Reads a module: functions one after another.
pub fn parse_module(text: &str) -> Result<Module, ParseError> {
    let mut module = Module::default();
    let lines: Vec<(usize, &str)> = text
        .lines()
        .enumerate()
        .map(|(at, line)| (at + 1, line))
        .filter(|(_, line)| !line.trim().is_empty() && !line.trim_start().starts_with('#'))
        .collect();
    let mut start = 0;
    for (at, (_, line)) in lines.iter().enumerate() {
        if line.trim() == "}" {
            let function = parse_lines(&lines[start..=at])?;
            module.insert(function);
            start = at + 1;
        }
    }
    if let Some(&(line, _)) = lines.get(start) {
        return Err(ParseError {
            line,
            message: "a function is not closed".to_string(),
        });
    }
    Ok(module)
}

fn parse_lines(lines: &[(usize, &str)]) -> Result<Function, ParseError> {
    let fail = |line: usize, message: String| ParseError { line, message };
    let mut toks: Vec<(usize, Vec<Tok>)> = Vec::new();
    for &(line, text) in lines {
        toks.push((line, lex(text).map_err(|m| fail(line, m))?));
    }
    let Some((first_line, header)) = toks.first() else {
        return Err(fail(0, "no function".to_string()));
    };
    let f = parse_header(header).map_err(|m| fail(*first_line, m))?;
    let mut parser = Parser {
        f,
        values: BTreeMap::new(),
        blocks: BTreeMap::new(),
    };
    let body = &toks[1..];
    match body.last() {
        Some((_, last)) if last.as_slice() == [Tok::P('}')] => {}
        _ => return Err(fail(first_line + body.len(), "`}` expected".to_string())),
    }
    let body = &body[..body.len() - 1];
    // First pass: tables, blocks, and the values that instructions define.
    for (line, toks) in body {
        parser.declare(toks).map_err(|m| fail(*line, m))?;
    }
    // Second pass: the instructions.
    let mut current: Option<usize> = None;
    for (line, toks) in body {
        if is_block_header(toks) {
            current = Some(current.map_or(0, |c| c + 1));
            continue;
        }
        if is_table(toks) {
            continue;
        }
        let Some(block) = current else {
            return Err(fail(*line, "an instruction outside a block".to_string()));
        };
        parser
            .instruction(block, toks)
            .map_err(|m| fail(*line, m))?;
    }
    Ok(parser.f)
}

fn parse_header(toks: &[Tok]) -> Res<Function> {
    let mut c = Cursor { toks, at: 0 };
    c.expect_word("func")?;
    let Tok::Sym(name) = c.next()? else {
        return Err("a function name expected".to_string());
    };
    let mut sig = Signature {
        params: c.types()?,
        ..Signature::default()
    };
    if c.next()? != Tok::Arrow {
        return Err("`->` expected".to_string());
    }
    c.rets(&mut sig)?;
    c.expect_word("level")?;
    c.expect_p('=')?;
    let level = c.level()?;
    let pointer_bits = c.keyed("ptr")?;
    let suspends = c.eat_word("suspends");
    let abi_lowered = c.eat_word("abi");
    c.expect_p('{')?;
    let mut f = Function::new(&name, level, pointer_bits as u8, sig);
    f.suspends = suspends;
    f.abi_lowered = abi_lowered;
    Ok(f)
}

fn is_table(toks: &[Tok]) -> bool {
    matches!(
        toks.first(),
        Some(Tok::Word(w)) if matches!(w.as_str(), "agg" | "global" | "reloc" | "slot" | "loc")
    )
}

fn is_block_header(toks: &[Tok]) -> bool {
    match toks.first() {
        Some(Tok::Word(w)) => {
            w.len() > 1
                && w.starts_with('b')
                && w[1..].bytes().all(|b| b.is_ascii_digit())
                && toks.get(1) == Some(&Tok::P('('))
        }
        _ => false,
    }
}

impl Parser {
    fn declare(&mut self, toks: &[Tok]) -> Res<()> {
        let mut c = Cursor { toks, at: 0 };
        if is_table(toks) {
            return self.table(&mut c);
        }
        if is_block_header(toks) {
            let name = c.word()?;
            let block = BlockId(self.f.blocks.len() as u32);
            if self.blocks.insert(name.clone(), block).is_some() {
                return Err(format!("block {name} is defined twice"));
            }
            self.f.blocks.push(Block::default());
            c.expect_p('(')?;
            if !c.eat_p(')') {
                loop {
                    let value = self.define(&mut c)?;
                    self.f.blocks[block.index()].params.push(value);
                    if c.eat_p(')') {
                        break;
                    }
                    c.expect_p(',')?;
                }
            }
            if c.eat_word("cold") {
                self.f.blocks[block.index()].cold = true;
            }
            c.expect_p(':')?;
            return Ok(());
        }
        // An instruction: the values it defines come before `=`.
        if matches!(toks.first(), Some(Tok::Value(_))) {
            loop {
                self.define(&mut c)?;
                if c.eat_p('=') {
                    break;
                }
                c.expect_p(',')?;
            }
        }
        Ok(())
    }

    /// `%name: type` defines a value.
    fn define(&mut self, c: &mut Cursor<'_>) -> Res<ValueId> {
        let Tok::Value(name) = c.next()? else {
            return Err("a value name expected".to_string());
        };
        c.expect_p(':')?;
        let ty = c.ty()?;
        let id = self.f.new_value(ty);
        if self.values.insert(name.clone(), id).is_some() {
            return Err(format!("%{name} is defined twice"));
        }
        Ok(id)
    }

    fn table(&mut self, c: &mut Cursor<'_>) -> Res<()> {
        match c.word()?.as_str() {
            "agg" => {
                let id = c.indexed('a')?;
                if id as usize != self.f.aggs.len() {
                    return Err("layouts are numbered in order".to_string());
                }
                let name = c.string()?;
                let size = c.keyed("size")? as u64;
                let align = c.keyed("align")? as u64;
                let class = match c.word()?.as_str() {
                    "zst" => AggClass::Zst,
                    "memory" => AggClass::Memory,
                    "regs" => {
                        c.expect_p('(')?;
                        let mut parts = Vec::new();
                        loop {
                            let offset = c.number()? as u64;
                            c.expect_p(':')?;
                            parts.push((offset, c.ty()?));
                            if c.eat_p(')') {
                                break;
                            }
                            c.expect_p(',')?;
                        }
                        AggClass::Regs(parts)
                    }
                    other => return Err(format!("`{other}` is not a class")),
                };
                let tag = self.tag(c)?;
                c.expect_p('[')?;
                let mut variants = Vec::new();
                while !c.eat_p(']') {
                    c.expect_p('[')?;
                    let mut fields = Vec::new();
                    while !c.eat_p(']') {
                        let offset = c.number()? as u64;
                        c.expect_p(':')?;
                        let kind = match c.word()?.as_str() {
                            "zst" => FieldKind::Zst,
                            other => match scalar_from_name(other) {
                                Some(t) => FieldKind::Scalar(t),
                                None => FieldKind::Agg(AggId(
                                    other
                                        .strip_prefix('a')
                                        .and_then(|n| n.parse().ok())
                                        .ok_or_else(|| format!("`{other}` is not a field type"))?,
                                )),
                            },
                        };
                        fields.push(AggField { offset, kind });
                        c.eat_p(',');
                    }
                    variants.push(AggVariant { fields });
                }
                self.f.aggs.push(AggLayout {
                    name,
                    size,
                    align,
                    class,
                    variants,
                    tag,
                });
            }
            "global" => {
                let id = c.indexed('g')?;
                if id as usize != self.f.globals.len() {
                    return Err("globals are numbered in order".to_string());
                }
                let symbol = c.string()?;
                let kind = match c.word()?.as_str() {
                    "string" => GlobalKind::StringLiteral,
                    "table" => GlobalKind::Vtable,
                    other => return Err(format!("`{other}` is not a kind of global")),
                };
                let align = c.keyed("align")? as u64;
                c.expect_word("bytes")?;
                c.expect_p('=')?;
                let hex = c.string()?;
                let mut bytes = Vec::new();
                for pair in hex.as_bytes().chunks(2) {
                    let text = std::str::from_utf8(pair).map_err(|_| "bad hex")?;
                    bytes.push(u8::from_str_radix(text, 16).map_err(|_| "bad hex")?);
                }
                self.f.globals.push(Global {
                    symbol,
                    kind,
                    align,
                    bytes,
                    relocs: Vec::new(),
                });
            }
            "reloc" => {
                let id = c.indexed('g')? as usize;
                let offset = c.keyed("offset")? as u64;
                let target = match c.word()?.as_str() {
                    "func_addr" => match self.func_addr(c)? {
                        Op::FuncAddr(target) => Address::Function(target),
                        _ => return Err("a function expected".to_string()),
                    },
                    "global_named" => Address::Global(c.string()?),
                    other => return Err(format!("`{other}` is not an address")),
                };
                let Some(global) = self.f.globals.get_mut(id) else {
                    return Err("an address in a global that does not exist".to_string());
                };
                global.relocs.push(Reloc { offset, target });
            }
            "slot" => {
                let id = c.indexed('s')?;
                if id as usize != self.f.slots.len() {
                    return Err("slots are numbered in order".to_string());
                }
                let size = c.keyed("size")? as u64;
                let align = c.keyed("align")? as u64;
                self.f.slots.push(Slot { size, align });
            }
            _ => {
                let id = c.indexed('l')?;
                if id as usize != self.f.locs.len() {
                    return Err("locations are numbered in order".to_string());
                }
                c.expect_p('=')?;
                let file = c.u32()?;
                c.expect_p(':')?;
                let offset = c.u32()?;
                self.f.locs.push(Loc { file, offset });
            }
        }
        Ok(())
    }

    fn tag(&mut self, c: &mut Cursor<'_>) -> Res<Tag> {
        match c.word()?.as_str() {
            "none" => Ok(Tag::None),
            "tagged" => {
                c.expect_p('(')?;
                let ty = c.ty()?;
                c.expect_p(',')?;
                c.expect_p('[')?;
                let mut marks = Vec::new();
                while !c.eat_p(']') {
                    marks.push(c.number()?);
                    c.eat_p(',');
                }
                c.expect_p(')')?;
                Ok(Tag::Tagged { ty, marks })
            }
            "niche" => {
                c.expect_p('(')?;
                let offset = c.number()? as u64;
                c.expect_p(':')?;
                let ty = c.ty()?;
                let untagged = c.keyed("untagged")? as u32;
                c.expect_p(',')?;
                c.expect_p('[')?;
                let mut marks = Vec::new();
                while !c.eat_p(']') {
                    if c.eat_word("_") {
                        marks.push(None);
                    } else {
                        marks.push(Some(c.number()?));
                    }
                    c.eat_p(',');
                }
                c.expect_p(')')?;
                Ok(Tag::Niche {
                    offset,
                    ty,
                    untagged,
                    marks,
                })
            }
            other => Err(format!("`{other}` is not a tag")),
        }
    }

    fn value(&self, c: &mut Cursor<'_>) -> Res<ValueId> {
        let Tok::Value(name) = c.next()? else {
            return Err("a value expected".to_string());
        };
        self.values
            .get(&name)
            .copied()
            .ok_or_else(|| format!("%{name} is not defined"))
    }

    fn values_until(&self, c: &mut Cursor<'_>, close: char) -> Res<Vec<ValueId>> {
        let mut out = Vec::new();
        if c.eat_p(close) {
            return Ok(out);
        }
        loop {
            out.push(self.value(c)?);
            if c.eat_p(close) {
                return Ok(out);
            }
            c.expect_p(',')?;
        }
    }

    fn edge(&self, c: &mut Cursor<'_>) -> Res<Edge> {
        let name = c.word()?;
        let block = self
            .blocks
            .get(&name)
            .copied()
            .ok_or_else(|| format!("block {name} does not exist"))?;
        c.expect_p('(')?;
        let args = self.values_until(c, ')')?;
        Ok(Edge { block, args })
    }

    fn instruction(&mut self, block: usize, toks: &[Tok]) -> Res<()> {
        let mut c = Cursor { toks, at: 0 };
        let mut results = Vec::new();
        if matches!(toks.first(), Some(Tok::Value(_))) {
            loop {
                let Tok::Value(name) = c.next()? else {
                    return Err("a value name expected".to_string());
                };
                c.expect_p(':')?;
                c.ty()?;
                results.push(self.values[&name]);
                if c.eat_p('=') {
                    break;
                }
                c.expect_p(',')?;
            }
        }
        let name = c.word()?;
        let op = self.op(&name, &mut c)?;
        let mut loc = None;
        if c.eat_p('!') {
            c.expect_word("loc")?;
            loc = Some(LocId(c.indexed('l')?));
        }
        if !c.done() {
            return Err("the line continues past the instruction".to_string());
        }
        let terminator = op.is_terminator();
        self.f.insts.push(Inst { op, results, loc });
        let id = crate::ir::InstId(self.f.insts.len() as u32 - 1);
        let block = &mut self.f.blocks[block];
        if terminator {
            if block.term.is_some() {
                return Err("a block has two terminators".to_string());
            }
            block.term = Some(id);
        } else {
            if block.term.is_some() {
                return Err("an instruction after the terminator".to_string());
            }
            block.insts.push(id);
        }
        Ok(())
    }

    fn op(&self, name: &str, c: &mut Cursor<'_>) -> Res<Op> {
        let two = |this: &Self, c: &mut Cursor<'_>| -> Res<(ValueId, ValueId)> {
            let a = this.value(c)?;
            c.expect_p(',')?;
            Ok((a, this.value(c)?))
        };
        if let Some(op) = lookup(UNARY, name) {
            return Ok(Op::Unary(op, self.value(c)?));
        }
        if let Some(op) = lookup(BINARY, name) {
            let (a, b) = two(self, c)?;
            return Ok(Op::Binary(op, a, b));
        }
        if let Some(op) = lookup(OVERFLOW, name) {
            let (a, b) = two(self, c)?;
            return Ok(Op::Overflow(op, a, b));
        }
        if let Some(op) = lookup(CASTS, name) {
            return Ok(Op::Cast(op, self.value(c)?));
        }
        Ok(match name {
            "iconst" => Op::Iconst(c.number()?),
            "fconst" => Op::Fconst(c.number()? as u64),
            "null" => Op::Null,
            "func_addr" => self.func_addr(c)?,
            "call_indirect" => self.call_indirect(c)?,
            "global_addr" => Op::GlobalAddr(GlobalId(c.indexed('g')?)),
            "slot" => Op::Slot(SlotId(c.indexed('s')?)),
            "icmp" => {
                let pred = lookup(INT_PREDS, &c.word()?).ok_or("an integer predicate expected")?;
                let (a, b) = two(self, c)?;
                Op::ICmp(pred, a, b)
            }
            "fcmp" => {
                let pred = lookup(FLOAT_PREDS, &c.word()?).ok_or("a float predicate expected")?;
                let (a, b) = two(self, c)?;
                Op::FCmp(pred, a, b)
            }
            "select" => {
                let cond = self.value(c)?;
                c.expect_p(',')?;
                let (a, b) = two(self, c)?;
                Op::Select(cond, a, b)
            }
            "load" => {
                let ptr = self.value(c)?;
                c.expect_p(',')?;
                c.expect_word("align")?;
                Op::Load {
                    ptr,
                    align: c.number()? as u64,
                }
            }
            "store" => {
                let (value, ptr) = two(self, c)?;
                c.expect_p(',')?;
                c.expect_word("align")?;
                Op::Store {
                    value,
                    ptr,
                    align: c.number()? as u64,
                }
            }
            "load_agg" => Op::LoadAgg {
                ptr: self.value(c)?,
            },
            "store_agg" => {
                let (value, ptr) = two(self, c)?;
                Op::StoreAgg { value, ptr }
            }
            "ptr_add" => {
                let inbounds = c.eat_word("inbounds");
                let (ptr, offset) = two(self, c)?;
                Op::PtrAdd {
                    ptr,
                    offset,
                    inbounds,
                }
            }
            "field_addr" => {
                let agg = AggId(c.indexed('a')?);
                c.expect_p(',')?;
                let ptr = self.value(c)?;
                c.expect_p(',')?;
                let variant = c.u32()?;
                c.expect_p(',')?;
                Op::FieldAddr {
                    agg,
                    ptr,
                    variant,
                    field: c.u32()?,
                }
            }
            "memcpy" => {
                let (dst, src) = two(self, c)?;
                c.expect_p(',')?;
                Op::Memcpy {
                    dst,
                    src,
                    size: c.number()? as u64,
                }
            }
            "make" => {
                let agg = AggId(c.indexed('a')?);
                c.expect_p('(')?;
                Op::Make {
                    agg,
                    fields: self.values_until(c, ')')?,
                }
            }
            "variant_make" => {
                let agg = AggId(c.indexed('a')?);
                c.expect_p(',')?;
                let variant = c.u32()?;
                c.expect_p('(')?;
                Op::VariantMake {
                    agg,
                    variant,
                    fields: self.values_until(c, ')')?,
                }
            }
            "extract" => {
                let agg = self.value(c)?;
                c.expect_p(',')?;
                Op::Extract {
                    agg,
                    index: c.u32()?,
                }
            }
            "insert" => {
                let agg = self.value(c)?;
                c.expect_p(',')?;
                let index = c.u32()?;
                c.expect_p(',')?;
                Op::Insert {
                    agg,
                    index,
                    value: self.value(c)?,
                }
            }
            "tag_of" => Op::TagOf(self.value(c)?),
            "variant_field" => {
                let agg = self.value(c)?;
                c.expect_p(',')?;
                let variant = c.u32()?;
                c.expect_p(',')?;
                Op::VariantField {
                    agg,
                    variant,
                    index: c.u32()?,
                }
            }
            "call" => self.call(c)?,
            "own" | "disown" => Op::Own {
                cell: c.u32()?,
                owned: name == "own",
            },
            "retain" => {
                let (ptr, glue) = self.glue_call(c)?;
                Op::Retain { ptr, glue }
            }
            "drop_value" => self.drop_value(c)?,
            "br" => Op::Br(self.edge(c)?),
            "cond_br" => {
                let cond = self.value(c)?;
                c.expect_p(',')?;
                let then = self.edge(c)?;
                c.expect_p(',')?;
                Op::CondBr {
                    cond,
                    then,
                    other: self.edge(c)?,
                }
            }
            "switch" => {
                let value = self.value(c)?;
                c.expect_p(',')?;
                c.expect_word("default")?;
                let default = self.edge(c)?;
                let mut cases = Vec::new();
                while c.eat_p(',') {
                    c.expect_word("case")?;
                    let case = c.number()?;
                    cases.push((case, self.edge(c)?));
                }
                Op::Switch {
                    value,
                    default,
                    cases,
                }
            }
            "ret" => {
                let mut values = Vec::new();
                if matches!(c.peek(), Some(Tok::Value(_))) {
                    loop {
                        values.push(self.value(c)?);
                        if !c.eat_p(',') {
                            break;
                        }
                    }
                }
                Op::Ret(values)
            }
            "fault" => {
                let kind = fault_kind(&c.word()?).ok_or("a fault kind expected")?;
                let mut operands = Vec::new();
                if matches!(c.peek(), Some(Tok::Value(_))) {
                    loop {
                        operands.push(self.value(c)?);
                        if !c.eat_p(',') {
                            break;
                        }
                    }
                }
                Op::Fault { kind, operands }
            }
            "unreachable" => Op::Unreachable,
            other => return Err(format!("`{other}` is not an operation")),
        })
    }

    /// `: (types) -> results`.
    fn signature(c: &mut Cursor<'_>) -> Res<Signature> {
        c.expect_p(':')?;
        let mut sig = Signature {
            params: c.types()?,
            ..Signature::default()
        };
        if c.next()? != Tok::Arrow {
            return Err("`->` expected".to_string());
        }
        c.rets(&mut sig)?;
        Ok(sig)
    }

    fn func_addr(&self, c: &mut Cursor<'_>) -> Res<Op> {
        let Tok::Sym(name) = c.next()? else {
            return Err("a function name expected".to_string());
        };
        let sig = Self::signature(c)?;
        let suspends = c.eat_word("suspends");
        Ok(Op::FuncAddr(CalleeRef {
            name,
            sig,
            suspends,
        }))
    }

    fn call_indirect(&self, c: &mut Cursor<'_>) -> Res<Op> {
        c.expect_p('(')?;
        let args = self.values_until(c, ')')?;
        let callee = Callee::Indirect(Self::signature(c)?);
        Ok(Op::Call { callee, args })
    }

    /// The one value given to glue, and the glue.
    fn glue_call(&self, c: &mut Cursor<'_>) -> Res<(ValueId, CalleeRef)> {
        let Op::Call {
            callee: Callee::Direct(glue),
            args,
        } = self.call(c)?
        else {
            return Err("a function name expected".to_string());
        };
        let &[ptr] = args.as_slice() else {
            return Err("one value for the glue expected".to_string());
        };
        Ok((ptr, glue))
    }

    fn drop_value(&self, c: &mut Cursor<'_>) -> Res<Op> {
        let (ptr, glue) = self.glue_call(c)?;
        let mut cells = Vec::new();
        while c.eat_word("if") {
            cells.push(c.u32()?);
        }
        Ok(Op::DropValue { ptr, glue, cells })
    }

    fn call(&self, c: &mut Cursor<'_>) -> Res<Op> {
        match c.next()? {
            Tok::Sym(name) => {
                c.expect_p('(')?;
                let args = self.values_until(c, ')')?;
                let sig = Self::signature(c)?;
                let suspends = c.eat_word("suspends");
                Ok(Op::Call {
                    callee: Callee::Direct(CalleeRef {
                        name,
                        sig,
                        suspends,
                    }),
                    args,
                })
            }
            Tok::Word(w) => {
                let intrinsic =
                    intrinsic(&w).ok_or_else(|| format!("`{w}` is not an intrinsic"))?;
                c.expect_p('(')?;
                Ok(Op::Call {
                    callee: Callee::Intrinsic(intrinsic),
                    args: self.values_until(c, ')')?,
                })
            }
            other => Err(format!("a callee expected, found {other:?}")),
        }
    }
}
