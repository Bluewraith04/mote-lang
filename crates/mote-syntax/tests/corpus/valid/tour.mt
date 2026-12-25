//! A tour of the grammar.

@@allow(unused-import)
@@feature(name = "x", list = [1, 2])

import std.io
import pkg.a.b as c
import std.{fs, net as n, path.{join, base}}

include system "math.h" as math {
    fn sin(x: f64) -> f64
    unsafe fn raw(p: Ptr<u8>)
    static var errno: i32

    const ZERO: f64 = 0.0
    pub type Angle = f64

    @link_name("cos")
    fn raw_cos(x: f64) -> f64

    /// The cosine of an angle.
    pub fn cos(x: Angle) -> f64 {
        unsafe { raw_cos(x) }
    }

    unsafe fn checked<T>(x: T) -> T where T: Copy {
        x
    }
}

const LIMIT: Int = 0x10
static NAME: String = "mote"
type Pair<T> = (T, T)

/// A point.
@derive(Eq, Debug)
pub struct Point {
    /// Horizontal.
    pub x: Int = 0,
    pub(pkg) y: Int; z: Int
}

struct Unit
struct Wrap(pub Int, String)

pub class Node<T: Display + Eq = Int, const N: usize = 4> where T: Clone {
    var next: Node<T>?
    value: T
}

class Sub: Base + Show {
    pub var count: Int = 1
}

enum Shape {
    Circle(f64)
    Rect { w: f64, h: f64 },
    Empty = 3,
}

pub unsafe trait Draw<T>: Show where T: Copy {
    type Out: Show = Int
    const ID: Int = 1
    fn draw(self) -> Self.Out
    fn name(var self: Self) -> String {
        "shape"
    }
}

extend<T> List<T>: Draw<T> where T: Copy {
    type Out = Int
    fn draw(self) -> Int {
        0
    }
}

extend Point {
    pub const ORIGIN: Point = Point { x: 0, y: 0, z: 0 }

    pub fn shift(var self, move by: Int, scale: Int = 1) {
        self.x += by * scale
    }

    extern "C" unsafe fn c_abi() {}
}

fn types(
    a: [u8; 4],
    b: (Int,),
    c: fn(var Int, move String) -> Int + Send,
    d: nosuspend fn(),
    e: dyn Draw<Int> + Send,
    f: List<List<Int>>?,
    g: (List<T> as Iterable).Item,
    h: _,
    i: Map<Key = Int, {N + 1}, -1>,
    j: Int??,
) {}

fn operators() {
    let a = 1 + 2 * 3 - 4 / 5 % 6
    let b = a << 2 >> 1 & 3 ^ 4 | 5
    let c = !(a < b) && b >= 1 || ~a == -b
    let d = maybe ?? other ?? 0
    let e = x as f64 as u8
    let f = 0..10
    let g = ..=5
    let h = a..
    var i = 0
    i += 1
    i <<= 2
    i >>= 2
    i ??= 3
    let total = a +
        b
    let chain = list
        .iter()
        .map(|x| x * 2)
        ?.first()
        ?? 0
}

fn postfix() {
    call(1, b: 2)
    obj.method(var x, move y)
    target.push(1)
    value.finish()
    arr[0][i + 1]
    pair.0.1
    result?.field?
    option!
    parse<Int>("1")
    Vec<Vec<Int>>.new()
    let less = a < b
    let generic = make<List<Int>>()
    @size_of<Int>()
    @line
}

fn literals() {
    let a = (1, 2.5, 'c', "s\n", b"b", r#"raw "x""#, true, false, null)
    let b = [1, 2, 3]
    let c = [0; 16]
    let d = {:}
    let e = {"a": 1, "b": 2}
    let f = {
        "multi": 1,
        "line": 2,
    }
    let g = f"{a.0} {b:>8} {c:{width}.{precision}} {{}} {f"inner {d}"}"
    let h = """
        indented
        """
}

fn control() {
    if a && let Some(x) = y && x > 0 {
        x
    } else if b {
    } else {
        return
    }
    match var shape {
        @allow(unused) Shape.Circle(r) if r > 0.0 => r,
        .Rect { w, h: var tall, .. } => w * tall
        Point { x: 0, .. } | _ => { 0.0 }
        [first, ..rest] => first
        [.., last] => last
        (a, ..var b) => a
        n @ 1..=9 => n
        -5..-1 => 0
        ..0 => 0
        10.. => 0
        "text" => 1
    }
    outer: loop {
        break outer 1
        continue outer
    }
    while let Some(x) = stack.pop() {}
    while var Some(var x) = slot {}
    if ready && var Some(var n) = slot && match var other { _ => true } {}
    for (k, var v) in map.iter_mut() {}
    for i in 0..n {
        break
    }
    with file = open(path), lock = mutex.lock() {
        file.read()
    }
    scope {
        spawn work(1)
        spawn { more() }
    }
    comptime {
        build_table()
    }
    let t = comptime for i in 0..4 {}
    unsafe { raw(p) }
    let f = |a, b: Int| -> Int { a + b }
    let g = || spawn f()
    let h = |(x, y)| x
    let s = Point { x, ..base }
    if x == (Point { x: 1 }) {}
    let Some(v) = opt else { return }
    fn local() {}
    struct Local
}
