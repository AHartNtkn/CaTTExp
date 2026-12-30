//! Concrete syntax of kernel files (`.ktt`). See checker/README.md.

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Id(String),
    Num(i64),
    Str(String),
    Sym(&'static str),
}

pub fn lex(src: &str) -> Result<Vec<(Tok, usize)>, String> {
    let mut out = vec![];
    let cs: Vec<char> = src.chars().collect();
    let mut i = 0;
    let mut line = 1;
    let syms = ["~>", "~=", "~~", "|>", ":=", "->", "==", "=>", "?", "(", ")", "[", "]", "{", "}", ",", ":", ";", "|", "*", "^"];
    while i < cs.len() {
        let c = cs[i];
        if c == '\n' {
            line += 1;
            i += 1;
            continue;
        }
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '-' && i + 1 < cs.len() && cs[i + 1] == '-' {
            while i < cs.len() && cs[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if c == '"' {
            let mut j = i + 1;
            while j < cs.len() && cs[j] != '"' {
                j += 1;
            }
            out.push((Tok::Str(cs[i + 1..j].iter().collect()), line));
            i = j + 1;
            continue;
        }
        if c.is_ascii_digit() || (c == '-' && i + 1 < cs.len() && cs[i + 1].is_ascii_digit()) {
            let mut j = i + 1;
            while j < cs.len() && cs[j].is_ascii_digit() {
                j += 1;
            }
            let s: String = cs[i..j].iter().collect();
            out.push((Tok::Num(s.parse().unwrap()), line));
            i = j;
            continue;
        }
        let mut matched = false;
        for s in syms {
            let sc: Vec<char> = s.chars().collect();
            if cs[i..].starts_with(&sc) {
                out.push((Tok::Sym(s), line));
                i += sc.len();
                matched = true;
                break;
            }
        }
        if matched {
            continue;
        }
        if c.is_alphanumeric() || c == '_' || c == '\'' || c == '.' || (c as u32) > 127 {
            let mut j = i;
            while j < cs.len() {
                let d = cs[j];
                if d.is_alphanumeric() || d == '_' || d == '\'' || d == '.' || ((d as u32) > 127 && !d.is_whitespace()) {
                    j += 1;
                } else {
                    break;
                }
            }
            // p::name, a name of a file imported `as p`
            let (mut a, id) = (i, |d: char| d.is_alphanumeric() || d == '_' || d == '\'' || d == '.' || ((d as u32) > 127 && !d.is_whitespace()));
            let mut w: String = cs[a..j].iter().collect();
            while j + 2 < cs.len() && cs[j] == ':' && cs[j + 1] == ':' && id(cs[j + 2]) {
                a = j + 2;
                j = a;
                while j < cs.len() && id(cs[j]) {
                    j += 1;
                }
                w.push_str("::");
                w.extend(&cs[a..j]);
            }
            out.push((Tok::Id(w), line));
            i = j;
            continue;
        }
        return Err(format!("line {}: unexpected character {:?}", line, c));
    }
    Ok(out)
}

#[derive(Clone, Debug)]
pub struct Binder {
    pub names: Vec<String>,
    pub ty: Type,
    pub implicit: bool,
}

#[derive(Clone, Debug)]
pub enum Type {
    Star,
    Arr(Expr, Expr),
    /// chapter 8: (X₁, …, Xₙ |> Z)
    Multi(Vec<Expr>, Expr),
    /// S101 (experimental): t == u
    Eqv(Expr, Expr),
    /// s ->[g] t: an arrow between multimaps in gap g (sheet §5)
    ArrG(Expr, Expr, u32),
    /// `(h₁ … hₙ : Mor{ Δ | σ⃗ | τ⃗ })`: a morphism h : σ → τ of sheet §6,
    /// one binder per entry; component i, with the names of the earlier ones
    MorAt(Box<Expr>, Vec<Expr>, Vec<Expr>, usize, Vec<String>),
    /// the part i of an entry over ⋆ with the name n (sheet §§6-8). One
    /// binder `(n : …)` stands for the binders n.a, n.b, … of its parts
    Part(Box<StarTy>, String, usize),
    /// the type of a term
    Of(Box<Expr>),
    /// the entries of a datum (sheet §4, §6, §9), written `(n : Inv(x))`,
    /// `(n : Grpd(C, 1))`, `(n : Trunc(C, k))`: one binder per part, named
    /// n.c, n.d (Inv, Grpd) or n.fill (and n.ctr at k = −2)
    Datum(Datum, usize, String),
}

/// What a datum binder stands for (sheet §4: Inv(θ) is c : a ≡ b and
/// d : |c| ≡ θ; §6: grpd₁ is Inv(ev₁); §9: trunc n is its filler)
#[derive(Clone, Debug)]
pub enum Datum {
    Inv(Expr),
    /// Inv(□_x), x a cell between maps out of B, □_x its Gray cell with the
    /// universal arrow of B: x is pseudo (sheet §6, "Notation for data")
    Ps(Expr),
    /// Inv(□_m) for a map m : (A, B |> Z): its square at the universal arrows
    /// of A and of B is invertible, which is mix(A|B)
    Mix(Expr),
    Grpd(Expr, u32),
    Trunc(Expr, i32),
}

impl Datum {
    pub fn parts(&self) -> &'static [&'static str] {
        match self {
            Datum::Inv(_) | Datum::Ps(_) | Datum::Mix(_) | Datum::Grpd(..) => &["c", "d"],
            Datum::Trunc(..) => &["s", "e"],
        }
    }
}

/// What an entry over ⋆ is, in contexts and in signatures
#[derive(Clone, Debug)]
pub enum StarTy {
    /// `Fib(X)`, `Fib(X; cart, before)`: a family over X. Parts E, p, al, o, l, c, j, k
    Fib(Expr, Vec<String>),
    /// `d over w`, `d over w in F`: the value w of the operation d, for the
    /// family F over the target of d (a carrier has one). Parts m, c, i, j
    OverV(Expr, Expr, Option<Expr>),
    /// `r over (w, c)`, `r over (w, c, i, j)`: the value of the cell r. Parts m, c
    OverC(Expr, Vec<Expr>, Option<Expr>),
    /// `F ~> G`, `F ~= G`: a cell between families. Parts m, c, and i, j for ≡
    Cell(bool, Expr, Expr),
    /// `r ~~ s`: a cell ≡ between two cells between families. Parts m, c
    Cells(String, String),
    /// `F ~> G | (m, c) ~~ (m2, c2)`: the same between two cells F → G that
    /// are given by their parts, or by a name. A further `| … ~~ …` has two
    /// cells between those as its ends. Parts m, c
    Between(Expr, Expr, Vec<[Vec<Expr>; 2]>),
}

impl StarTy {
    pub fn parts(&self) -> &'static [&'static str] {
        match self {
            StarTy::Fib(..) => &["E", "p", "al", "o", "l", "c", "j", "k"],
            StarTy::OverV(..) | StarTy::Cell(true, ..) => &["m", "c", "i", "j"],
            _ => &["m", "c"],
        }
    }
    fn exprs(&self) -> Vec<&Expr> {
        match self {
            StarTy::Fib(x, _) => vec![x],
            StarTy::OverV(d, w, f) => [d, w].into_iter().chain(f).collect(),
            StarTy::OverC(d, w, f) => std::iter::once(d).chain(w).chain(f).collect(),
            StarTy::Cell(_, f, g) => vec![f, g],
            StarTy::Cells(..) => vec![],
            StarTy::Between(f, g, bs) => [f, g].into_iter().chain(bs.iter().flatten().flatten()).collect(),
        }
    }
}

#[derive(Clone, Debug)]
pub enum Expr {
    Id(String, usize),
    /// name(g1; g2; …) — application with inference, or a built-in former
    App(String, Vec<Vec<Expr>>, usize),
    /// name[args] — full kernel substitution
    Sub(String, Vec<Expr>, usize),
    Lim(Vec<Binder>, Vec<Expr>),
    /// `First{ Δ }` / `Last{ Δ }`: a signature of sheet §6 and its first
    /// (μΔ) or last (∀Δ) structure
    Sig(Option<bool>, Vec<Binder>),
    /// `Nat{ Δ | σ⃗ | [t⃗ ; k⃗ => C] | τ⃗ | h⃗ | p }` and the like (sheet §6
    /// (nat), (nat-β), (unit), (unit-β)): the keyword, Δ, the segments that
    /// are lists of terms, and the displayed type C with the names it binds
    SgF(String, Box<Expr>, Vec<Vec<Expr>>, Vec<Vec<String>>, Box<Type>),
    /// `?`: a hole, filled by the untrusted filler (fill.rs) at its type
    Hole(usize),
    /// `match B { e => t | … }`: a map out of the initial model B given by
    /// its values on B's operations (Q7.2), elaborated to rec(B; A, t, …)
    Match(Box<Expr>, Vec<(String, Expr)>, usize),
    /// `glue S { a => EA | r => h, hc | s over (w, c) }`: the signature of
    /// the first structure S with a family over it, clause by clause (glue.rs)
    Glue(Box<Expr>, Vec<(String, bool, Vec<Expr>)>, usize),
    /// `draw{ row ; row }` and `layers{ row ; row }` (true): a 2-cell drawn as
    /// a string diagram, without and with heights (elab/draw.rs)
    Draw(bool, Vec<Vec<Expr>>, usize),
    /// `drag`: the cell between two layouts of one picture, at its type
    Drag(usize),
}

#[derive(Clone, Debug)]
pub enum Item {
    Import(String),
    /// `import "file" as p`: the names of the file, written p::name
    ImportAs(String, String),
    /// `include "file"`: the items of the file, read here
    Include(String),
    Coh { name: String, ctx: Vec<Binder>, ty: Type, line: usize, expect_fail: bool, disp: Option<(Vec<(String, String)>, Vec<String>)> },
    /// `con J (Γ) (y : B) (c : u == y) : C := p` (or `c : y == u`): the
    /// contraction rule (con) at (≡), spec/kernel-summary.md §4. J over
    /// Γ, y, c has type C; J_beta over Γ is (con-β), J[Γ, u, refl u] ≡ p.
    Con { name: String, ctx: Vec<Binder>, ty: Type, body: Expr, line: usize, expect_fail: bool },
    Let { name: String, ctx: Vec<Binder>, ty: Option<Type>, body: Expr, line: usize },
    /// `symbol h Γ : A` in core.ktt, an operation symbol of the kernel
    Symbol { name: String, ctx: Vec<Binder>, ty: Type, line: usize },
    Check { ctx: Vec<Binder>, ty: Type, body: Expr, line: usize, expect_fail: bool, label: Option<String> },
    /// `section S (assumptions)` … `end S` (spec Q3.3 option D)
    Section { name: String, ctx: Vec<Binder> },
    End { name: String, line: usize },
    /// `opaque S` … `end S`: the typed lets of the block are transparent
    /// inside it and become opaque heads at `end S`
    /// (notes/opaque-definitions.md)
    Opaque { name: String, line: usize },
}

pub struct Parser {
    toks: Vec<(Tok, usize)>,
    pos: usize,
    /// a `Trunc(C, 1)` was read: the file needs the checker's trunc1.ktt
    pub trunc1: bool,
}

type PR<T> = Result<T, String>;

impl Parser {
    pub fn new(toks: Vec<(Tok, usize)>) -> Parser {
        Parser { toks, pos: 0, trunc1: false }
    }
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos).map(|x| &x.0)
    }
    fn line(&self) -> usize {
        self.toks.get(self.pos).map(|x| x.1).unwrap_or(0)
    }
    fn next(&mut self) -> Option<Tok> {
        let t = self.toks.get(self.pos).map(|x| x.0.clone());
        self.pos += 1;
        t
    }
    fn is_sym(&self, s: &str) -> bool {
        matches!(self.peek(), Some(Tok::Sym(x)) if *x == s)
    }
    fn is_id(&self, s: &str) -> bool {
        matches!(self.peek(), Some(Tok::Id(x)) if x == s)
    }
    fn expect(&mut self, s: &str) -> PR<()> {
        if self.is_sym(s) {
            self.pos += 1;
            Ok(())
        } else {
            Err(format!("line {}: expected '{}', found {:?}", self.line(), s, self.peek()))
        }
    }
    /// a name that is being defined: not one of a qualified import
    fn new_name(&mut self) -> PR<String> {
        let n = self.ident()?;
        if n.contains("::") {
            return Err(format!("line {}: '{}' is a name of a qualified import and cannot be defined", self.line(), n));
        }
        Ok(n)
    }
    fn ident(&mut self) -> PR<String> {
        match self.next() {
            Some(Tok::Id(s)) => Ok(s),
            t => Err(format!("line {}: expected an identifier, found {:?}", self.line(), t)),
        }
    }

    pub fn items(&mut self) -> PR<Vec<Item>> {
        let mut out = vec![];
        while self.peek().is_some() {
            out.push(self.item()?);
        }
        Ok(out)
    }

    fn item(&mut self) -> PR<Item> {
        let line = self.line();
        let kw = self.ident()?;
        match kw.as_str() {
            "include" => match self.next() {
                Some(Tok::Str(s)) => Ok(Item::Include(s)),
                _ => Err(format!("line {}: include \"file\"", line)),
            },
            "import" => match self.next() {
                Some(Tok::Str(s)) if self.is_id("as") => {
                    self.next();
                    Ok(Item::ImportAs(s, self.new_name()?))
                }
                Some(Tok::Str(s)) => Ok(Item::Import(s)),
                _ => Err(format!("line {}: import \"file\"", line)),
            },
            "coh" => {
                let name = self.new_name()?;
                let ctx = self.ctx()?;
                self.expect(":")?;
                let ty = self.ty()?;
                let disp = self.disp()?;
                Ok(Item::Coh { name, ctx, ty, line, expect_fail: false, disp })
            }
            "symbol" => {
                let name = self.new_name()?;
                let ctx = self.ctx()?;
                self.expect(":")?;
                let ty = self.ty()?;
                Ok(Item::Symbol { name, ctx, ty, line })
            }
            "con" => self.con(line, false),
            "fail" if self.is_id("con") => {
                self.pos += 1;
                self.con(line, true)
            }
            "let" => {
                let name = self.new_name()?;
                let ctx = self.ctx()?;
                let ty = if self.is_sym(":") {
                    self.pos += 1;
                    Some(self.ty()?)
                } else {
                    None
                };
                self.expect(":=")?;
                let body = self.expr()?;
                Ok(Item::Let { name, ctx, ty, body, line })
            }
            "fail" if self.is_id("coh") => {
                self.pos += 1;
                let name = self.new_name()?;
                let ctx = self.ctx()?;
                self.expect(":")?;
                let ty = self.ty()?;
                let disp = self.disp()?;
                Ok(Item::Coh { name, ctx, ty, line, expect_fail: true, disp })
            }
            "check" | "fail" => {
                let label = if let Some(Tok::Str(s)) = self.peek().cloned() {
                    self.pos += 1;
                    Some(s)
                } else {
                    None
                };
                let ctx = self.ctx()?;
                self.expect(":")?;
                // `check (Γ) : _ := t`: t has a type, and it is the type that is exported
                let ty = if self.is_id("_") {
                    self.pos += 1;
                    None
                } else {
                    Some(self.ty()?)
                };
                self.expect(":=")?;
                let body = self.expr()?;
                let ty = ty.unwrap_or_else(|| Type::Of(Box::new(body.clone())));
                Ok(Item::Check { ctx, ty, body, line, expect_fail: kw == "fail", label })
            }
            "section" => {
                let name = self.ident()?;
                let ctx = self.ctx()?;
                Ok(Item::Section { name, ctx })
            }
            "opaque" => {
                let name = self.ident()?;
                Ok(Item::Opaque { name, line })
            }
            "end" => {
                let name = self.ident()?;
                Ok(Item::End { name, line })
            }
            _ => Err(format!("line {}: unknown item '{}'", line, kw)),
        }
    }

    /// `contract [c y, …] order [x, …]`: a displayed contraction, each
    /// step the ≡-entry c and the end y it removes
    fn disp(&mut self) -> PR<Option<(Vec<(String, String)>, Vec<String>)>> {
        if !self.is_id("contract") {
            return Ok(None);
        }
        self.pos += 1;
        self.expect("[")?;
        let mut steps = vec![];
        while !self.is_sym("]") {
            let c = self.ident()?;
            let y = self.ident()?;
            steps.push((c, y));
            if self.is_sym(",") {
                self.pos += 1;
            }
        }
        self.expect("]")?;
        let mut order = vec![];
        if self.is_id("order") {
            self.pos += 1;
            self.expect("[")?;
            while !self.is_sym("]") {
                order.push(self.ident()?);
                if self.is_sym(",") {
                    self.pos += 1;
                }
            }
            self.expect("]")?;
        }
        Ok(Some((steps, order)))
    }

    fn con(&mut self, line: usize, expect_fail: bool) -> PR<Item> {
        let name = self.new_name()?;
        let ctx = self.ctx()?;
        self.expect(":")?;
        let ty = self.ty()?;
        self.expect(":=")?;
        let body = self.expr()?;
        Ok(Item::Con { name, ctx, ty, body, line, expect_fail })
    }

    pub fn ctx(&mut self) -> PR<Vec<Binder>> {
        let mut out = vec![];
        while self.is_sym("(") || self.is_sym("{") {
            let implicit = self.is_sym("{");
            self.pos += 1;
            let mut names = vec![self.ident()?];
            while !self.is_sym(":") {
                names.push(self.ident()?);
            }
            self.expect(":")?;
            if self.is_id("Mor") {
                self.pos += 1;
                self.expect("{")?;
                let d = self.expr()?;
                let mut parts = vec![];
                for _ in 0..2 {
                    self.expect("|")?;
                    let mut xs = vec![];
                    loop {
                        xs.push(self.expr()?);
                        if self.is_sym(",") {
                            self.pos += 1;
                        } else {
                            break;
                        }
                    }
                    parts.push(xs);
                }
                self.expect("}")?;
                self.expect(if implicit { "}" } else { ")" })?;
                for (i, n) in names.iter().enumerate() {
                    let ty = Type::MorAt(Box::new(d.clone()), parts[0].clone(), parts[1].clone(), i, names[..i].to_vec());
                    out.push(Binder { names: vec![n.clone()], ty, implicit });
                }
                continue;
            }
            if let Some(t) = self.star_ty()? {
                self.expect(if implicit { "}" } else { ")" })?;
                for n in &names {
                    for (i, s) in t.parts().iter().enumerate() {
                        out.push(Binder { names: vec![format!("{}.{}", n, s)], ty: Type::Part(Box::new(t.clone()), n.clone(), i), implicit });
                    }
                }
                continue;
            }
            if let Some(d) = self.datum()? {
                self.expect(if implicit { "}" } else { ")" })?;
                for n in &names {
                    for (i, s) in d.parts().iter().enumerate() {
                        out.push(Binder { names: vec![format!("{}.{}", n, s)], ty: Type::Datum(d.clone(), i, n.clone()), implicit });
                    }
                }
                continue;
            }
            let ty = self.ty()?;
            self.expect(if implicit { "}" } else { ")" })?;
            out.push(Binder { names, ty, implicit });
        }
        Ok(out)
    }

    /// the type of an entry over ⋆, if one stands here
    fn star_ty(&mut self) -> PR<Option<StarTy>> {
        if self.is_id("Fib") {
            self.pos += 1;
            self.expect("(")?;
            let x = self.expr()?;
            let mut opts = vec![];
            while !self.is_sym(")") {
                if !self.is_sym(";") && !self.is_sym(",") {
                    return Err(format!("line {}: Fib(X), or Fib(X; cart, before)", self.line()));
                }
                self.pos += 1;
                opts.push(self.ident()?);
            }
            self.pos += 1;
            return Ok(Some(StarTy::Fib(x, opts)));
        }
        if self.is_sym("*") || self.is_sym("(") {
            return Ok(None);
        }
        let start = self.pos;
        let a = self.expr()?;
        if self.is_id("over") {
            self.pos += 1;
            let mut ws = vec![];
            let cell = self.is_sym("(");
            if cell {
                self.pos += 1;
                ws = self.args(")")?.concat();
            } else {
                ws.push(self.expr()?);
            }
            let f = if self.is_id("in") {
                self.pos += 1;
                Some(self.expr()?)
            } else {
                None
            };
            return Ok(Some(if cell { StarTy::OverC(a, ws, f) } else { StarTy::OverV(a, ws.remove(0), f) }));
        }
        for (s, eq) in [("~>", false), ("~=", true)] {
            if self.is_sym(s) {
                self.pos += 1;
                let b = self.expr()?;
                let mut bs = vec![];
                while !eq && self.is_sym("|") {
                    self.pos += 1;
                    let x = self.star_end()?;
                    self.expect("~~")?;
                    bs.push([x, self.star_end()?]);
                }
                return Ok(Some(if bs.is_empty() { StarTy::Cell(eq, a, b) } else { StarTy::Between(a, b, bs) }));
            }
        }
        if self.is_sym("~~") {
            self.pos += 1;
            return match (a, self.expr()?) {
                (Expr::Id(r, _), Expr::Id(s, _)) => Ok(Some(StarTy::Cells(r, s))),
                _ => Err(format!("line {}: r ~~ s for the names of two cells between families", self.line())),
            };
        }
        self.pos = start;
        Ok(None)
    }

    /// an end of a cell between two cells between families: (m, c), or a name
    fn star_end(&mut self) -> PR<Vec<Expr>> {
        let line = self.line();
        if !self.is_sym("(") {
            let n = self.ident()?;
            return Ok(["m", "c"].iter().map(|x| Expr::Id(format!("{}.{}", n, x), line)).collect());
        }
        self.pos += 1;
        let ws = self.args(")")?.concat();
        if ws.len() != 2 {
            return Err(format!("line {}: a cell between families is given as (m, c)", line));
        }
        Ok(ws)
    }

    /// `Inv(x)`, `Ps(x)`, `Mix(m)`, `Grpd(C, k)`, `Trunc(C, n)` as the type of a binder
    fn datum(&mut self) -> PR<Option<Datum>> {
        let kw = ["Inv", "Ps", "Mix", "Grpd", "Trunc"].into_iter().find(|k| self.is_id(k));
        let Some(kw) = kw else { return Ok(None) };
        if !matches!(self.toks.get(self.pos + 1).map(|x| &x.0), Some(Tok::Sym(s)) if *s == "(") {
            return Ok(None);
        }
        let line = self.line();
        self.pos += 2;
        let x = self.expr()?;
        let d = match kw {
            "Inv" => Datum::Inv(x),
            "Ps" => Datum::Ps(x),
            "Mix" => Datum::Mix(x),
            _ => {
                self.expect(",")?;
                let n = match self.next() {
                    Some(Tok::Num(n)) => n,
                    _ => return Err(format!("line {}: {}(C, n) needs a number", line, kw)),
                };
                if kw == "Grpd" {
                    if n < 1 {
                        return Err(format!("line {}: Grpd(C, k) needs k ≥ 1", line));
                    }
                    Datum::Grpd(x, n as u32)
                } else {
                    if n < -2 {
                        return Err(format!("line {}: Trunc(C, n) needs n ≥ −2", line));
                    }
                    self.trunc1 |= n == 1;
                    Datum::Trunc(x, n as i32)
                }
            }
        };
        self.expect(")")?;
        Ok(Some(d))
    }

    pub fn ty(&mut self) -> PR<Type> {
        if self.is_sym("*") {
            self.pos += 1;
            return Ok(Type::Star);
        }
        if self.is_sym("(") {
            self.pos += 1;
            let mut ins = vec![];
            while !self.is_sym("|>") {
                ins.push(self.expr()?);
                if self.is_sym(",") {
                    self.pos += 1;
                }
            }
            self.expect("|>")?;
            let out = self.expr()?;
            self.expect(")")?;
            return Ok(Type::Multi(ins, out));
        }
        let a = self.expr()?;
        if self.is_sym("==") {
            self.pos += 1;
            let b = self.expr()?;
            return Ok(Type::Eqv(a, b));
        }
        self.expect("->")?;
        if self.is_sym("[") {
            self.pos += 1;
            let line = self.line();
            let g = match self.next() {
                Some(Tok::Num(n)) if n >= 0 => n as u32,
                _ => return Err(format!("line {}: ->[g] needs a gap number g ≥ 0", line)),
            };
            self.expect("]")?;
            let b = self.expr()?;
            return Ok(Type::ArrG(a, b, g));
        }
        let b = self.expr()?;
        Ok(Type::Arr(a, b))
    }

    fn args(&mut self, close: &str) -> PR<Vec<Vec<Expr>>> {
        let mut groups = vec![vec![]];
        if self.is_sym(close) {
            self.pos += 1;
            return Ok(groups);
        }
        loop {
            if self.is_sym(close) {
                self.pos += 1;
                break;
            }
            if self.is_sym(";") {
                self.pos += 1;
                groups.push(vec![]);
                continue;
            }
            groups.last_mut().unwrap().push(self.expr()?);
            if self.is_sym(",") {
                self.pos += 1;
            } else if self.is_sym(";") {
                self.pos += 1;
                groups.push(vec![]);
            } else {
                self.expect(close)?;
                break;
            }
        }
        Ok(groups)
    }

    pub fn expr(&mut self) -> PR<Expr> {
        let line = self.line();
        if self.is_sym("(") {
            self.pos += 1;
            let e = self.expr()?;
            self.expect(")")?;
            return Ok(e);
        }
        if self.is_id("Lim") {
            self.pos += 1;
            self.expect("{")?;
            let ctx = self.ctx()?;
            self.expect("|")?;
            let g = self.args("}")?;
            if g.len() != 1 {
                return Err(format!("line {}: Lim{{ Θ | θ }} takes one argument list", line));
            }
            return Ok(Expr::Lim(ctx, g.into_iter().next().unwrap()));
        }
        if self.is_sym("?") {
            self.pos += 1;
            return Ok(Expr::Hole(line));
        }
        if (self.is_id("draw") || self.is_id("layers")) && matches!(self.toks.get(self.pos + 1), Some((Tok::Sym("{"), _))) {
            let heights = self.is_id("layers");
            self.pos += 2;
            let mut rows = vec![vec![]];
            while !self.is_sym("}") {
                if self.is_sym(";") {
                    self.pos += 1;
                    rows.push(vec![]);
                } else {
                    let e = self.expr()?;
                    rows.last_mut().unwrap().push(e);
                }
            }
            self.pos += 1;
            return Ok(Expr::Draw(heights, rows, line));
        }
        if self.is_id("drag") && !matches!(self.toks.get(self.pos + 1), Some((Tok::Sym("(" | "["), _))) {
            self.pos += 1;
            return Ok(Expr::Drag(line));
        }
        if self.is_id("match") {
            self.pos += 1;
            let b = self.expr()?;
            self.expect("{")?;
            let mut cl = vec![];
            while !self.is_sym("}") {
                if self.is_sym("|") {
                    self.pos += 1;
                }
                let n = self.ident()?;
                self.expect("=>")?;
                let e = self.expr()?;
                cl.push((n, e));
            }
            self.pos += 1;
            return Ok(Expr::Match(Box::new(b), cl, line));
        }
        if self.is_id("glue") && matches!(self.toks.get(self.pos + 1), Some((Tok::Id(_), _))) {
            self.pos += 1;
            let b = self.expr()?;
            self.expect("{")?;
            let mut cl = vec![];
            while !self.is_sym("}") {
                if self.is_sym("|") {
                    self.pos += 1;
                }
                let n = self.ident()?;
                let raw = self.is_id("over");
                let mut xs = vec![];
                if raw {
                    self.pos += 1;
                    self.expect("(")?;
                    xs = self.args(")")?.concat();
                } else {
                    self.expect("=>")?;
                    xs.push(self.expr()?);
                    while self.is_sym(",") {
                        self.pos += 1;
                        xs.push(self.expr()?);
                    }
                }
                cl.push((n, raw, xs));
            }
            self.pos += 1;
            return Ok(Expr::Glue(Box::new(b), cl, line));
        }
        if self.is_id("Nat") || self.is_id("NatB") || self.is_id("Unit") || self.is_id("UnitB") || self.is_id("ArrUnit") || self.is_id("ArrUnitB") || self.is_id("ResUnit") || self.is_id("ResUnitB") || self.is_id("Con") || self.is_id("ConB") {
            let kw = self.ident()?;
            self.expect("{")?;
            let d = self.expr()?;
            let mut lists = vec![];
            let mut binders = vec![];
            let mut cty = None;
            while self.is_sym("|") {
                self.pos += 1;
                if self.is_sym("[") {
                    self.pos += 1;
                    let mut cur = vec![];
                    loop {
                        if self.is_sym(";") {
                            self.pos += 1;
                            binders.push(std::mem::take(&mut cur));
                        } else if self.is_sym("=>") {
                            self.pos += 1;
                            binders.push(std::mem::take(&mut cur));
                            break;
                        } else {
                            cur.push(self.ident()?);
                        }
                    }
                    cty = Some(self.ty()?);
                    self.expect("]")?;
                    continue;
                }
                let mut xs = vec![];
                if !self.is_sym("|") && !self.is_sym("}") {
                    loop {
                        xs.push(self.expr()?);
                        if self.is_sym(",") {
                            self.pos += 1;
                        } else {
                            break;
                        }
                    }
                }
                lists.push(xs);
            }
            self.expect("}")?;
            let cty = cty.ok_or(format!("line {}: {}{{…}} displays its type as [names => C]", line, kw))?;
            return Ok(Expr::SgF(kw, Box::new(d), lists, binders, Box::new(cty)));
        }
        if self.is_id("First") || self.is_id("Last") || (self.is_id("Any") && matches!(self.toks.get(self.pos + 1), Some((Tok::Sym("{"), _)))) {
            let last = if self.is_id("Any") { None } else { Some(self.is_id("Last")) };
            self.pos += 1;
            self.expect("{")?;
            let ctx = self.ctx()?;
            self.expect("}")?;
            return Ok(Expr::Sig(last, ctx));
        }
        if let Some(Tok::Num(n)) = self.peek().cloned() {
            self.pos += 1;
            return Ok(Expr::Id(n.to_string(), line));
        }
        let name = self.ident()?;
        if self.is_sym("(") {
            self.pos += 1;
            let g = self.args(")")?;
            return Ok(Expr::App(name, g, line));
        }
        if self.is_sym("[") {
            self.pos += 1;
            let g = self.args("]")?;
            if g.len() != 1 {
                return Err(format!("line {}: a substitution is one comma-separated list", line));
            }
            return Ok(Expr::Sub(name, g.into_iter().next().unwrap(), line));
        }
        Ok(Expr::Id(name, line))
    }
}

/// Free identifiers of an expression (names that may refer to variables).
pub fn idents_expr(e: &Expr, out: &mut Vec<String>) {
    match e {
        Expr::Id(n, _) => out.push(n.clone()),
        Expr::App(_, gs, _) => {
            for g in gs {
                for x in g {
                    idents_expr(x, out);
                }
            }
        }
        Expr::Sub(_, xs, _) => {
            for x in xs {
                idents_expr(x, out);
            }
        }
        // diagram and positive contexts are closed; θ is not
        Expr::Lim(_, xs) => {
            for x in xs {
                idents_expr(x, out);
            }
        }
        Expr::Sig(..) | Expr::SgF(..) | Expr::Hole(_) => {}
        // a variable or a definition may have this name (Elab::expr)
        Expr::Drag(_) => out.push("drag".into()),
        Expr::Draw(_, rows, _) => {
            for x in rows.iter().flatten() {
                idents_expr(x, out);
            }
        }
        Expr::Glue(b, cl, _) => {
            idents_expr(b, out);
            for x in cl.iter().flat_map(|c| &c.2) {
                idents_expr(x, out);
            }
        }
        Expr::Match(b, cl, _) => {
            idents_expr(b, out);
            for (_, x) in cl {
                idents_expr(x, out);
            }
        }
    }
}

pub fn idents_ty(t: &Type, out: &mut Vec<String>) {
    match t {
        Type::MorAt(d, s, t, _, prev) => {
            idents_expr(d, out);
            for x in s.iter().chain(t.iter()) {
                idents_expr(x, out);
            }
            out.extend(prev.iter().cloned());
        }
        Type::Arr(a, b) | Type::Eqv(a, b) | Type::ArrG(a, b, _) => {
            idents_expr(a, out);
            idents_expr(b, out);
        }
        Type::Multi(xs, z) => {
            for x in xs {
                idents_expr(x, out);
            }
            idents_expr(z, out);
        }
        Type::Star => {}
        Type::Of(e) => idents_expr(e, out),
        Type::Datum(d, i, n) => {
            let (Datum::Inv(x) | Datum::Ps(x) | Datum::Mix(x) | Datum::Grpd(x, _) | Datum::Trunc(x, _)) = d;
            idents_expr(x, out);
            out.extend(d.parts()[..*i].iter().map(|s| format!("{}.{}", n, s)));
        }
        // the names of the parts before it, and of the families it uses
        Type::Part(t, n, i) => {
            let mut l = vec![];
            t.exprs().iter().for_each(|e| idents_expr(e, &mut l));
            if let StarTy::Cells(r, s) = &**t {
                l.extend([r.clone(), s.clone()]);
            }
            for x in l {
                out.extend(["E", "p", "al", "o", "l", "c", "j", "k", "m", "i"].iter().map(|s| format!("{}.{}", x, s)));
                out.push(x);
            }
            out.extend(t.parts()[..*i].iter().map(|s| format!("{}.{}", n, s)));
        }
    }
}
