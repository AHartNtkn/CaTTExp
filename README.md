# CaTTExp

CaTTExp is the design of a proof assistant in which the basic objects are ω-categories. An ω-category has objects, arrows between objects, 2-cells between arrows, and so on in every dimension, and its laws hold up to higher cells instead of as equations.

The starting point is CaTT, the type theory of Finster and Mimram ([arXiv:1706.02866](https://arxiv.org/abs/1706.02866)), which describes the cells of *one* weak ω-category. The theory here describes the world that *all* ω-categories form together. Its objects are ω-categories, its arrows are functors, and its 2-cells are lax transformations. On top of that it has limits, free objects, function objects and families, so that ordinary mathematics can be done in it. The long-term aim is an internal language for the ω-category of ω-categories that is pleasant to use.

This is a research repository. It holds a specification, two implementations of its rules, and the notes and proofs behind them. It is not a finished proof assistant.

## Ideas behind the design

- **Equations are cells.** Two terms are equal only if they are the same expression after substitution, and nothing computes. For example, a map into a product agrees with its components up to an invertible cell that the theory provides.
- **Lax comes first.** Where a construction has a lax and a pseudo version, the rules give the lax one. The pseudo one is had by assuming that certain cells are invertible.
- **The kernel is small.** A rule is added only if it gives a result that is wanted and is not a special case of a better rule. Notions such as fibrations are definitions, not rules.
- **The kernel and the surface are separate.** The kernel is the set of rules that a checker implements, with everything written out. The surface is what a person would write, and it is translated into kernel terms that the checker then checks.

The reasons are in [chapter 0 of the specification](spec/00-principles.md).

## The basic constructions

Everything below is input for the checker in this repository, and together the blocks form one file that it accepts. The syntax is that of the kernel, with everything written out. It is not the notation that a user would finally write.

`*` is the type of objects. `x -> y` is the type of arrows, or of higher cells, from `x` to `y`, and `x == y` is the type of *invertible* ones. `let` names a term, `check` states a type and gives a term of it, and `fail` marks something that the checker has to refuse.

### Composition and coherence

This is the part that comes from CaTT. `coh` takes a diagram of cells that can be pasted together and gives a cell over it, if the diagram determines that cell. This gives identities and composites, and the laws between them as invertible cells.

```ktt
coh id   (x : *) : x -> x
coh comp (x y : *) (f : x -> y) (z : *) (g : y -> z) : x -> z

coh assoc (w x : *) (f : w -> x) (y : *) (g : x -> y) (z : *) (h : y -> z)
  : comp(comp(f, g), h) == comp(f, comp(g, h))

-- an arrow does not have an inverse in general
fail coh reverse (x y : *) (f : x -> y) : y -> x
```

### Lax interchange

This is where the theory leaves CaTT. Take functors `f, f' : x -> y` and `g, g' : y -> z`, with transformations `a : f -> f'` and `b : g -> g'`. One can apply `b` first or `a` first. For lax transformations the results differ, and there is a cell from one to the other but not back.

```ktt
coh vcomp  (x y : *) (f g : x -> y) (a : f -> g) (h : x -> y) (b : g -> h) : f -> h
coh whiskL (x y : *) (f : x -> y) (z : *) (g g' : y -> z) (b : g -> g') : comp(f, g) -> comp(f, g')
coh whiskR (x y : *) (f f' : x -> y) (a : f -> f') (z : *) (g : y -> z) : comp(f, g) -> comp(f', g)

-- from "b first" to "a first"
coh interchange (x y : *) (f f' : x -> y) (a : f -> f') (z : *) (g g' : y -> z) (b : g -> g')
  : vcomp(whiskL(f, b), whiskR(a, g')) -> vcomp(whiskR(a, g), whiskL(f', b))

fail coh interchange_back (x y : *) (f f' : x -> y) (a : f -> f') (z : *) (g g' : y -> z) (b : g -> g')
  : vcomp(whiskR(a, g), whiskL(f', b)) -> vcomp(whiskL(f, b), whiskR(a, g'))
```

### Limits, as last structures

`Last{ … }` lists an object `W` and maps or cells out of it. It is the last object with that structure: any other object with the structure has a map to it, which is unique up to an invertible cell. Limits are of this form, and so are coinductive objects such as streams.

`liftS(S; …; W)` is the map that a structure on another object gives, and `ups(S; e)` is the entry `e` of `S` itself.

```ktt
let One               := Last{ (W : *) }
let Product (A B : *) := Last{ (W : *) (fst : W -> A) (snd : W -> B) }
let Stream  (A : *)   := Last{ (W : *) (head : W -> A) (tail : W -> W) }

-- a comma object: pairs with an arrow between their images
let Comma (A B C : *) (f : A -> C) (g : B -> C)
  := Last{ (W : *) (a : W -> A) (b : W -> B) (r : comp(a, f) -> comp(b, g)) }

let pair (A B X : *) (f : X -> A) (g : X -> B) : X -> Product(A, B)
  := liftS(Product(A, B); X, f, g; W)

-- the first component of a pair is the map that was put in
check "fst of a pair" (A B X : *) (f : X -> A) (g : X -> B)
  : comp(pair(A, B, X, f, g), ups(Product(A, B); fst)) == f
  := betaSE(Product(A, B); X, f, g; fst)
```

### Inductive objects and colimits, as first structures

`First{ … }` is the dual. It lists an object `X` with maps or cells into it, and it is the first object with that structure. Maps out of it are defined by recursion.

```ktt
let N             := First{ (X : *) (zero : One -> X) (succ : X -> X) }
let Sum (A B : *) := First{ (X : *) (inl : A -> X) (inr : B -> X) }
let Circle        := First{ (X : *) (base : One -> X) (loop : base == base) }

let fold (A : *) (a : One -> A) (f : A -> A) : N -> A := liftS(N; A, a, f; X)

-- addition, m + n by recursion on n, and its two defining equations as cells
let add (m : One -> N) : N -> N := fold(N, m, ups(N; succ))
check "m + 0" (m : One -> N) : comp(ups(N; zero), add(m)) -> m
  := beta(N; N, m, ups(N; succ); One; zero)
check "m + (n + 1)" (m : One -> N) : comp(ups(N; succ), add(m)) -> comp(add(m), ups(N; succ))
  := beta(N; N, m, ups(N; succ); N; succ)

-- induction: any h that preserves zero and succ (this is what Mor says) is fold
check "fold is unique" (A : *) (a : One -> A) (f : A -> A)
  (h h_zero h_succ : Mor{ N | N, ups(N; zero), ups(N; succ) | A, a, f }) : fold(A, a, f) == h
  := Unit{ N | A, a, f | [k k_zero k_succ => fold(A, a, f) == k] | h, h_zero, h_succ | refl(fold(A, a, f)) }
```

### Free objects

The first object that contains a given diagram is the free one on it. A map out of it is the same as such a diagram in the target.

```ktt
let Arrow := First{ (X : *) (src tgt : One -> X) (arr : src -> tgt) }

check "an arrow of C is a map out of Arrow" (C : *) (x y : One -> C) (f : x -> y) : Arrow -> C
  := liftS(Arrow; C, x, y, f; X)
```

### Maps with several inputs, tensor and function objects

`(A, B |> C)` is the type of maps with inputs `A` and `B`, in that order. The tensor (the lax Gray tensor) represents them, and function objects are obtained by currying. A transformation is a map with a free arrow `I` as an extra input.

```ktt
let Ten (A B : *) := First{ (X : *) (both : (A, B |> X)) }

-- lres(A, C) is built in. It is the last W with a map (A, W |> C)
let Fun (A C : *) := lres(A, C)
let curry (A B C : *) (m : (A, B |> C)) : B -> Fun(A, C) := cutc(l; m)
let eval  (A C : *) : (A, Fun(A, C) |> C) := evl(A, C)

check "evaluating a curried map" (A B C : *) (m : (A, B |> C))
  : mcomp(eval(A, C); id(A), curry(A, B, C, m)) == m
  := rescell(l; m)

let I := Interval()
check "a transformation as a map" (A B : *) (f g : A -> B) (a : f -> g) : (A, I |> B)
  := dlift(f, g, a)
```

### Equivalences and transport along them

An arrow with an inverse on each side gives an invertible cell. To prove something about an invertible cell `c : x == y`, it is enough to prove it when `y` is `x` and `c` is the identity. `con` is that rule, and it works for every construction.

```ktt
check "an equivalence gives ==" (x y : *) (f : x -> y) (g : y -> x)
  (l : comp(g, f) == id(y)) (r : comp(f, g) == id(x)) : x == y
  := eqv(f, g, l, g, r)

con product_respects (A B B' : *) (c : B == B') : Product(A, B) == Product(A, B')
  := refl(Product(A, B))
```

### Families

`Fib(X)` is the type of families of objects over `X`. A family `F` has a total object `F.E` with a map `F.p` to `X`, and an arrow of `X` carries one fibre to the next.

```ktt
-- Pb is the pullback
let Fibre (X : *) (F : Fib(X)) (x : One -> X) := Pb(F.p, x)

let transport (X : *) (F : Fib(X)) (x y : One -> X) (a : x -> y) : Fibre(X, F, x) -> Fibre(X, F, y)
  := liftS(Pb(F.p, y); Fibre(X, F, x), carry(a; F), ups(Pb(F.p, x); s), carryc(a; F); W)
```

### Gluing families (descent)

A first structure can carry a family, by giving its value at each entry. So a family over an object that is built from pieces is given by families over the pieces. Here is the case of a sum.

```ktt
let SumFamily (A B : *) (F : Fib(A)) (G : Fib(B))
  := First{ (X : *) (H : Fib(X)) (inl : A -> X) (onA : inl over F) (inr : B -> X) (onB : inr over G) }

-- pulling H back along this map gives the family over the sum
check "the map from the sum" (A B : *) (F : Fib(A)) (G : Fib(B)) : Sum(A, B) -> SumFamily(A, B, F, G)
  := liftS(Sum(A, B); SumFamily(A, B, F, G), ups(SumFamily(A, B, F, G); inl), ups(SumFamily(A, B, F, G); inr); X)

check "over A it is F" (A B : *) (F : Fib(A)) (G : Fib(B))
  : F.E == Pb(ups(SumFamily(A, B, F, G); H.p), ups(SumFamily(A, B, F, G); inl))
  := ups(SumFamily(A, B, F, G); onA.i)
```

### Universes

A universe is a first structure of the same kind: an object `X` whose points stand for objects, with the family `El` of those objects, closed under the operations that one lists. This one contains a given object `E`, and with any two objects the object of maps between them.

```ktt
-- Core(Y) is Y with only its invertible arrows, and Times is the product
import "core"

-- the maps El a -> El b, for a pair (a, b) of points of X
let Hom (X : *) (El : Fib(X)) := Last{ (W : *) (p : W -> Core(Times(X, X)))
  (r : pull(comp(p, comp(incl(Times(X, X)), ups(Times(X, X); a))); El)
    ~> pull(comp(p, comp(incl(Times(X, X)), ups(Times(X, X); b))); El)) }

let Universe (E : Fib(One)) := First{ (X : *) (El : Fib(X))
  (e   : One -> X)                (e_is   : e over E)
  (hom : Core(Times(X, X)) -> X)  (hom_is : hom over U(Times(X, X); Hom(X, El))) }
```

Longer examples are in [`checker/vignettes/`](checker/vignettes): [associativity of addition](checker/vignettes/05-nat.ktt), [families glued along an arrow](checker/vignettes/101-descent.ktt), [universes with pairs](checker/vignettes/100-universe.ktt) and [full images](checker/vignettes/98-full-carriers.ktt). [Chapter 9 of the specification](spec/09-ordinary-math.md) has groupoids, truncation and quotients. The rules behind all of this are on [one page](spec/kernel-summary.md).

## Where to start

| If you want to | Go to |
|---|---|
| understand the theory | [`spec/`](spec/README.md), chapters 0 to 3 first. They assume that you know CaTT |
| see every rule in one place | [`spec/kernel-summary.md`](spec/kernel-summary.md) |
| see worked examples | [the basic constructions](#the-basic-constructions) above, then [`checker/vignettes/`](checker/vignettes) |
| know what is proved and what is not | [`notes/spec-status.md`](notes/spec-status.md), chapter by chapter |
| know why a choice was made | [`notes/design-decisions.md`](notes/design-decisions.md) |
| find an open problem | [`notes/open-issues.md`](notes/open-issues.md) for the work list, [`notes/conjectures/`](notes/conjectures/README.md) for mathematical questions |

## Try the checker

`kcheck` is written in Rust and needs only `cargo`:

```sh
cd checker
cargo build --release
./target/release/kcheck vignettes/05-nat.ktt
```

It prints one line for each item in the file, and a total. `./check-readme.sh` runs it on the examples above. [`checker/README.md`](checker/README.md) says which part of the kernel it covers and how its results are compared with the Rocq formalization.

## What is in each folder

| Folder | Contents |
|---|---|
| [`spec/`](spec/README.md) | The specification: the current rules, and chapters that explain them. If a note disagrees with it, one of them has a mistake: please record it in `notes/open-issues.md` |
| [`checker/`](checker/README.md) | `kcheck`, a fast checker for files of kernel terms, and the example files |
| [`rocq/`](rocq/README.md) | The kernel's rules formalized in the Rocq prover, with proofs about them |
| [`notes/`](notes/README.md) | Proofs, comparisons, reviews and open questions, indexed by topic. Notes that are no longer used are in `notes/archive/` |
| [`tools/`](tools/README.md) | Python scripts that generate terms, test conjectures on small cases, and check the notes |
| `scripts/` | Smaller calculations that particular notes refer to |
| `archive/` | An earlier formalization in Agda, kept as a record |

## Making a change

- **A rule:** follow [the steps in `spec/README.md`](spec/README.md#changing-a-rule), which list the files that change together.
- **The Rocq code:** run the script that [`rocq/README.md`](rocq/README.md) names before merging.
- **Any Markdown file:** run both checks below. Each has to report 0 problems.

  ```sh
  python3 tools/check_links.py
  python3 tools/check_note_links.py
  ```

  If you change a `ktt` example in this file, run `checker/check-readme.sh` too. Markdown reads a formula such as `[f](x)` as a link, so put formulas in backticks.
- **An open problem that you find or close:** update [`notes/open-issues.md`](notes/open-issues.md).
