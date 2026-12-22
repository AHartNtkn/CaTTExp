# Surface mockups: the same proofs in candidate surface syntaxes

> **Archived 2026-12-22.** Mockups that compared candidate surface syntaxes. The questions are settled in `surface-decisions.md`.

*Thread "Build a runnable kernel checker and dogfood proofs", 2026-12-16. Grounds the open walkthrough questions Q2.2–Q9.4 (`notes/walkthrough-progress.md`) in proofs that actually check. Every "kernel" block below is an excerpt of a file in `checker/vignettes/` and is checked by `checker/` (`notes/kernel-checker.md`). The surface blocks are mockups: no elaborator for them exists yet, and each states what it would elaborate to. Decided questions are taken as decided: diagrammatic order, application `x ; F` (Q0.1); objects as terms `x : ⊤ → C` (Q0.2); automatic coherence insertion, now with the T₁ promise (Q0.3, S19); distinct names (Q1.1); heads take top-dimensional arguments (Q1.2).*

The surfaces compared:

- **K**: the kernel as `checker/` reads it. Everything explicit.
- **E** (explicit surface): K plus the decided conveniences (insertion of associators and unitors, named abbreviations), and nothing inferred that changes meaning.
- **I** (inferring surface): E plus inference of marks and of universal-property bureaucracy (named shapes, pattern-matching recursion, implicit currying).

The point of each section is what each option makes writable, what it hides, and what it costs, measured on these proofs.

## 1. Lax naturality (Q2.2, Q2.3, Q3.1, Q3.2)

**K** (`02-lax-naturality.ktt`). The two layerings of α : f ⇒ f′ and β : g ⇒ g′ across y, and the interchanger between them:

```
let beta_first {x y : *} {f f' : x -> y} {z : *} {g g' : y -> z} (a : f -> f') (b : g -> g')
  := vcomp(whiskL(f, b), whiskR(a, g'))
let alpha_first ... := vcomp(whiskR(a, g), whiskL(f', b))
coh ich (x y : *) (f f' : x -> y) (a : f -> f') (z : *) (g g' : y -> z) (b : g -> g')
  : beta_first(a, b) -> alpha_first(a, b)
check "pseudo naturality" (T B C : *) (x y : T -> B) (u : x -> y) (F G : B -> C) (al : F -> G)^ps
  : alpha_first(u, al) -> beta_first(u, al)
  := inv_l(nat(u, al))
```

**Q2.2 (horizontal composite across objects).** There is no horizontal composite in the kernel; `fail coh hcomp` in the vignette confirms the head comp(f, g) → comp(f′, g′) is rejected.

| option | the cell α ∗ β is written | what it costs here |
|---|---|---|
| A (no notation) | `vcomp(whiskL(f, b), whiskR(a, g'))` | 2 whiskerings + 1 composite per use; the vignette defines the two layerings once as `beta_first`/`alpha_first` and uses them 15 times |
| B (infix ∗ → ∂⁻-layering, β first) | `a * b` ↦ `beta_first(a, b)` | the interchanger `ich` goes from `a * b` to the other layering, so every other layering is reachable by a derivable cell; no inverse is ever needed |
| C (infix ∗ → ∂⁺-layering, α first) | `a * b` ↦ `alpha_first(a, b)` | reaching `beta_first` from it is `ich`'s reverse, which needs a `ps` mark (the vignette's `inv_l(nat(u, al))` under `al^ps`); without the mark it is rejected (`fail "lax naturality has no inverse"`) |

What the vignettes show: B is the only option under which no proof in the files needs an inverse it did not already need. Under C, the lax naturality vignette would fail at its first use of `∗` unless `ps` is added.

**Q2.3 (failed side condition).** Implemented: option C for the reversed-type case, as one extra side-condition run (`checker/src/check.rs`). The message for `ich_rev` reads:

```
side condition fails for the coherence of type vcomp[x, z, comp[x, y, f, z, g], comp[x, y, f', z, g],
whiskR[x, y, f, f', a, z, g], comp[x, y, f', z, g'], whiskL[x, y, f', z, g, g', b]] -> vcomp[x, z, comp[x…:
neither the coherence nor the operation clause holds in 𝔉. The reversed type is accepted.
```

Two things show up. The useful sentence is the last one. And the type is unreadable, because the checker prints the elaborated head with every implicit argument and has no record that the author wrote `alpha_first(a, b) -> beta_first(a, b)`; it truncates at 160 characters. So whichever option is taken, a readable report needs the surface to keep the author's names for subterms (definitions are already shared nodes, K1 of `kernel-checker.md`, so the printer can fold a node back to the definition it came from). Option A is the same message without the last sentence. Option B would add the two supports; for `ich_rev` they are short integer chains, so printing them costs a few lines. C needed no search for this error class; a general "nearest accepted type" needs one.

**Q3.1 (where marks are written) and Q3.2 (`ps` vs `ps*`).** The pseudo naturality square needs one mark, on α (`al^ps`), under M1. The same proof under each option:

| option | marks written in `02-lax-naturality` | failure mode |
|---|---|---|
| M0 (every mark) | M1's marks plus one on every derived cell whose invertibility is used (`inv_l(nat(u, al))` would need `nat(u, al)` marked) | verbose; no silent change |
| M1 (declarations only) | 4 in the file, one per test that uses an inverse (`al^ps`, `u^inv`, …) | forgetting the mark makes `inv_l` fail to check, with a clear message |
| M2 (pseudo by default) | one `lax` on each 2-cell variable of the lax tests (α in 3 tests, u in 1) | forgetting `lax` makes the lax-naturality negative control pass: it silently proves the pseudo statement |

Across all seven files under M1: 4 marks in ℕ, 3 in ℤ, 3 in S¹, 14 in limits (one per pseudo diagram arrow), 4 in lax naturality. Q3.2 option A (`pseudo` = ps on a cell and its boundary variables) would change none of these: no vignette marks a boundary variable only because a top cell is pseudo, since (PS-fac) and (OP-ps) read top-only `ps` (S47).

## 2. Object marks and h-levels (Q3.3, Q9.1)

**K** (`04-limits.ktt`, `05-nat.ktt`):

```
coh setid (X : *) (Y : *)^{trunc 0} (u : X -> Y) : u -> u
check "a pullback of sets is a set" (A B C : *)^{trunc 0} (F : A -> C) (G : B -> C)
  : id(pb(F, G)) -> id(pb(F, G)) := setid(id(pb(F, G)))
check "ℕ is a set" (m : top -> N) : m -> m := setid(m)
```

The mark on `pb(F, G)` and on `N` is not written: (T-lim) and (T-init) derive it. So Q9.1's option B ("inferred for every object built by limits, homs, coproducts and INIT") is what the kernel already does for formers; the only marks the author writes are on variables. The question that remains is Q3.3 for variables:

| option | `setid` lemma | a use at `A` unmarked |
|---|---|---|
| A (per declaration) | `(Y : *)^{trunc 0}` written | rejected: "object A has marks [], needs [trunc 0]" |
| B (inferred, shown in the elaborated statement) | `(Y : *)` written, elaborated statement shows `(Y : *)^{trunc 0}` | same rejection, reported at the use site |
| D (sections) | written once per section | a lemma in the section that does not need it still carries it, unless combined with B |

`linv_p` behaves differently on formers: it passes through limits only by way of `grpd 1` (`fail "linv does not pass through limits directly"` in `04-limits`). Under B, an inferring surface must know this exception, or it will infer marks the kernel rejects.

## 3. Limits (Q4.1, Q4.2, Q6.1, Q6.2, Q6.3)

**K** (`04-limits.ktt`):

```
let pb {A B C : *} (F : A -> C) (G : B -> C)
  := Lim{ (a c b : *) (f : a -> c)^inv (g : b -> c)^inv | A, C, B, F, G }
let pbmap {W A B C : *} {F : A -> C} {G : B -> C} {u : W -> A} {v : W -> B} (e : comp(u, F) -> comp(v, G))^inv
  := Lam(pb(F, G); W; u, comp(u, F), v, id2(comp(u, F)), e)
let comma {A B C : *} (F : A -> C) (G : B -> C)
  := Lim{ (a c b : *) (f : a -> c) (g : b -> c)^inv | A, C, B, F, G }
```

The kernel's cone has a leg at every vertex, including c, and a cell at every arrow, so the pullback map takes `u, comp(u, F), v, id2(comp(u, F)), e`: two of the five components are forced.

| option | pullback map | comma | what it hides |
|---|---|---|---|
| Q6.1 A (base context + substitution) | as K | as K, one mark fewer | nothing; 5 components per cone |
| Q6.1 B (named shapes) | `pullback F G`, `⟨u, v, e⟩` (the c-leg and its cell filled by the shape) | `comma F G` | which legs are marked: `comma` is lax at F and pseudo at G, a convention the reader must know |
| Q6.3 A (lax unless marked) | 2 marks per pullback | 1 mark | nothing |
| Q6.3 B (pseudo unless `lax`) | 0 marks | `(f : a -> c)^lax` | forgetting `lax` makes `comma` the pullback, and the vignette's `fail "the comma square has no inverse"` passes |

Measured: in `04-limits`, the pseudo pullback and comma account for 6 of the file's 14 marks. Q6.2's "how diagrams are given" is Q6.1 at the level of shapes; the kernel's diagram contexts of dimension ≤ 1 were enough for every limit in the files.

Q4.1/Q4.2 (⊢hpol, bases as polygraphs) do not arise in these vignettes: every base here is a context of dimension ≤ 1, for which context checking is the base rule. The vignettes cannot discriminate between Q4's options; a 2-dimensional diagram (e.g. an equalizer of 2-cells) would.

## 4. Initial models: ℕ and associativity (Q7.1, Q7.2, Q9.2, Q5.1, Q5.2, Q0.3)

**K** (`05-nat.ktt`, abridged; the whole file checks in 2.3 ms):

```
let N := Mu{ (X : *) (z : top -> X) (s : X -> X) }
let zero : top -> N := Lam(N; top; z)
let succ : N -> N := Lam(N; N; comp(rec(N; X, z, s), s))
let add (m : top -> N) : N -> N := rec(N; N, m, succ)
let add_s (m : top -> N) : comp(succ, add(m)) -> comp(add(m), succ)
  := beta(N; N, m, succ; N; comp(rec(N; X, z, s), s))
...
let assoc_maps (m n : top -> N) : comp(add(n), add(m)) -> add(plus(m, n))
  := vcomp3(lu'(comp(add(n), add(m))),
            whiskR(gen_id', comp(add(n), add(m))),
            cone(N; N, zero, succ; N, plus(m, n), succ; comp(add(n), add(m)); h_z(m, n), h_s(m, n)))
```

**E** (insertion on; mockup):

```
inductive N := μ(X : *, z : ⊤ → X, s : X → X)          -- Q9.2 A: the positive context, named
zero := Λ z ;  succ := Λ (rec ; s)
add m := rec(N, m, succ)
add_s m : succ ; add m ⇒ add m ; succ := β_s
h_s m n := (add_s n ▹ add m) ; (add n ◃ add_s m)      -- associators inserted (T₁)
assoc_maps m n : add n ; add m ⇒ add (m + n)
  := (gen_id' ▹ (add n ; add m)) ; cone((N, m+n, succ), add n ; add m, h_z m n, h_s m n)
```

**I** (mockup, pattern-matching recursion, Q7.2 B / Q9.2 B):

```
inductive N | zero | succ N
add m : N → N
  | zero   ↦ m
  | succ k ↦ succ (add m k)
assoc m n : add n ; add m ⇒ add (m + n) := by uniqueness
```

What each costs, measured on the K file:

- *Q0.3 / T₁ (insertion).* 30 of the file's 65 former applications are associators, unitors and whiskerings; E removes the associators and unitors (`assoc`, `assoc'`, `lu`, `lu'`: 10 occurrences) and keeps the whiskerings as `◃`/`▹`. Every inserted cell is in T₁'s guaranteed core (equal-image coherence-case heads), so none needs the bounded search.
- *Q7.1 (names of free objects).* K writes the positive context at each use of `N`; with `let N := Mu{…}` it is written once. Option B's declaration form is `let` with a keyword. Two declarations of the same context are the same object in K (hash-consing makes `Mu{…}` one node), so B's "the user must know that two declarations of the same context are the same object" is visible in the checker as node identity.
- *Q7.2 (lifts).* K writes `rec` and β explicitly. I's pattern matching would elaborate `add` to `rec(N; N, m, succ)` and insert `beta` where a computation needs it; the vignette's `"2 + 2 ⇒ 4, one step"` shows what is inserted: `vcomp3(assoc(zero, succ, add(m)), whiskL(zero, add_s(m)), assoc'(…))` per step, 3 heads per β-step.
- *Q5.1 (derived constructions visible?).* "by uniqueness" in I is the ℕ instance of Freyd's steps 3–4: `gen_id` (8 formers), its (DES) inverse, and the cone rule. In K it is 3 lets and about 15 lines. Option B (invisible) would have to produce exactly this; option A (named) would expose `gen_id` as a library lemma, which is how the vignette is structured.
- *Q5.2 (how much of the generated term the user sees).* Settled in favour of feasibility by K1 of `kernel-checker.md`: the checker accepts definitions by reference at no trust cost, and check time tracks DAG size (m + 10,000 by β-steps: 1.4 s, tree 5.9·10¹⁰). So option B's requirement is met.

## 5. Higher inductive objects (Q9.3, Q9.4)

**K** (`07-circle.ktt`):

```
let S1 := Mu{ (X : *) (b : top -> X) (l : b -> b)^inv }
let loop1 : base1 -> base1 := LamC(S1; top; l)
check "loop ; loop⁻¹ ⇒ id" : vcomp(loop1, inv_r(loop1)) -> id2(base1) := inv_rho(loop1)
```

Q9.3 (descent data) and Q9.4 (filler tactics) concern DESC and `fill`, which are outside this checker's slice; the circle file reaches only recursion and β. What the file does show: the first uniqueness statement about S¹ needs the cone rule with a cell variable (S52(b3)), so a surface's "define a family over S¹ by recursion" (Q9.3 B) depends on that item before it depends on any surface choice.

## 6. Closed structure (Q8.1, Q8.2, Q8.3)

Chapter 8's multimaps are not in the checker, so nothing here is checked. The swap ; swap ⇒ id proof of `04-limits` is the nearest analogue: there, the curried form (a map into a product) needs `Lam` with all components and η, Λ on cells and η again around a 3-step composite at each leg (27 former applications besides `prod`, `pi` and `swap`). Q8.3 B (implicit curry/uncurry) would insert the same η/Λ-on-cells pattern; finding K4 (Λ on cells has no mark clause) means each such inserted pattern is not derivably invertible, so an implicit currying surface would produce cells whose inverses the user then has to build by hand, unless (LAM-inv) is adopted (S67(a)).

## 7. Summary of what the evidence fixes and what it leaves open

*All of these questions were settled on 2026-12-16 in `surface-decisions.md`, using this note together with new measurements (mark inference, pseudo-by-default simulation, sections, folded error reports, `vignettes/10-surface.ktt`). The table below is the evidence as it stood before that.*

| question | what the dogfooding shows |
|---|---|
| Q2.2 | B is the only option under which no vignette needs an extra inverse |
| Q2.3 | C for reversed types costs one side check; implemented |
| Q3.1/Q3.2 | M1 needs 2–14 marks per file; M2 silently flips the lax negative controls; Q3.2 A changes no vignette |
| Q3.3/Q9.1 | formers already infer (T-lim, T-init); only variables carry written marks; `linv_p` is the one exception an inferring surface must model |
| Q4.1/Q4.2 | not exercised (needs 2-dimensional diagrams) |
| Q5.1/Q5.2 | stored terms by reference are free (K1); uniqueness proofs are library-sized (3 lets) |
| Q6.1–Q6.3 | named shapes save 2 of 5 cone components per pullback; pseudo-by-default flips the comma negative control |
| Q7.1/Q7.2/Q9.2 | positive contexts are written once with `let`; pattern matching would insert 3 heads per β-step |
| Q8.x, Q9.3, Q9.4 | outside the slice; Q8.3 B interacts with K4 |
