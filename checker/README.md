# kcheck: a native checker for a slice of the kernel

`kcheck` type-checks files of kernel terms for a concrete slice of the
two-tier L kernel (spec chapters 1–3, 6 and 9). It is a **native, untrusted**
implementation in the sense of `notes/trust-policy.md`. `cross-check.sh` runs
its test files a second time with the rules of the Rocq kernel, see "The second
check" below. Findings and measurements are in
`notes/kernel-checker.md`.

```
cargo build --release
./target/release/kcheck vignettes/05-nat.ktt          # one line per item
./target/release/kcheck --quiet vignettes/*.ktt       # failures and totals only
./target/release/kcheck --quiet vignettes/own-prelude/{client,order,names,import-as}.ktt   # `import "core"` reads no file; a name has one meaning
./target/release/kcheck --md FILE                     # a markdown table
./target/release/kcheck --rocq OUT.rx FILE...          # export the items for the second check
./target/release/kcheck --raw-print FILE                 # errors print elaborated heads in full (no folding)
./target/release/kcheck --unfold-opaque FILE                    # unfold every opaque head and re-check (S76)
./target/release/kcheck --opaque-all FILE                  # make every typed let opaque at once (where do proofs use unfoldings?)
./target/release/kcheck --hole-sweep FILE                # replace each derivable cell by a hole, one at a time (S73(a))
./target/release/kcheck --goals FILE                     # a goal display for every hole, a calc trace for every rw (S75)
./target/release/kcheck --draw FILE                      # 2-cells and the ends of 3-cells as string diagrams (S198)
./target/release/kcheck --rw-sweep FILE                  # re-prove each cell proof by rw over its non-coherence cells (S75)
./target/release/kcheck --canon FILE                     # evaluate the file's points to canonical form and its closed cells to words, each with a checked cell to the value
./target/release/kcheck --serve                          # goal queries on stdin: FILE:LINE -> the item's goals, then --END--
./check-readme.sh                                     # check the examples in the main README
./cross-check.sh                                      # check the exported items with the rules of rocq/Kernel (about 5 min)
CANON=1 ./cross-check.sh FILE.ktt                     # the same with the cells that --canon makes
python3 bench/gen.py bench/gen                        # generate the scaling benchmarks
./bench/pictures/run.sh                               # random tests of string diagrams (S198)
```

## Vignette numbers

Several threads add vignettes at once, so a number is reserved here before it is used: in a
small commit to main that adds a line below, before the PR that adds the vignette. Take the
next number after the last line and after the highest file in `vignettes/`. A PR whose number
is taken by main or by an open PR renames its file before merging.

| Number | Vignette | PR or thread |
|---|---|---|
| 205–207, 213 | homs at points over a base, all levels (213 was 204) | PR 4625 |
| 208, 209 | (img), (fill), (cubes) | PR 4629 |
| 210 | use₁ at every level | PR 4624 |
| 211 | entries of a pasting context in any order | PR 4628 |
| 212 | the grpd_k datum | PR 4630 |
| 214–216 | elaborator fills and families (were 208–210) | PR 4633 |
| 217 | the winding number, for `--canon` | "Compute closed terms to canonical form" |
| 218–224 | (E′) from (cubes): full maps with lifts on cores are equivalences | thread "Add full images to the checker" |
| 225, 226 | (T-lim) at n ≤ 1 for whole diagrams | thread "Add limits with 2-cells to checker" |
| 227 | drawn 2-cells | thread "Learn from paper's pasting geometry" |
| 228 | the directed torus and BN ⊗ BN | thread "Learn from paper's Gray product" |
| 229–235 | the family of the cubes and its homs at points; a slot beside a cone | "Build truncation and groupoid closure constructions", after PR 4625 |
| 236 | use_k for k ≥ 2 with several inputs or none and at every level | thread "Build higher groupoid conditions" |
| 237–243 | cells in inner gaps: the ends of the free arrow and of I ⊗ U | thread "Build level 3 groupoid inverses" |
| 244 | indexes up to rebracketing, on the strict surface | thread "Fill in more proof steps automatically" |
| 245–249 | attached directed cells are not invertible, and add no invertible cells (S196) | thread "Learn from paper's free categories" |
| 250 | 2-cells written as string diagrams | thread "Write 2-cells as string diagrams" |
| 251–259, 290–299 | inner gaps, continued: maps into a groupoid extend (251, 252), the triangle (253), the parts of an object without an arrow (254), their first arrows (255), the commas along composites (256), maps out of a comma over a pushout (257), equalities along a map with arrows both ways (258), maps from the glued object (259); paused 2026-12-31, left: the right inverse and Theorem A | thread "Build level 3 groupoid inverses" |
| 260 | the grpd_k datum of a cone of legs, k ≥ 2 | thread "Build higher groupoid conditions" |
| 261 | closed loops as words, for `--canon` | "Compute closed terms to canonical form" |
| 262–269 | attached directed cells, continued: maps of families over an attached arrow, and Theorem 3 (S200) | thread "Learn from paper's free categories" |
| 270, 271 | interchange inside a composite; maps that preserve entries, with the comparison put in | thread "Fill in more proof steps automatically" |
| 272–289 | attached directed cells, continued: the object that joins B to C along a map, and Theorem 3 (S200) | thread "Learn from paper's free categories" |
| 290, 291 | data of one item do not reach another; cones with 2-cells between composites | PR 4717 |

## What is kept between items

Two items whose contexts begin alike share the variables of that beginning, and
the memos of terms and types are kept from one item to the next. The entries
`Inv(x)`, `Ps(x)`, `Mix(x)`, `Trunc(C, n)` and `Grpd(C, k)` hold in their own item
only. So when a context opens and its entries are others than those before, the
checker forgets the old entries, all that was built from them, and every type and
signature that it has checked, since these may contain an inverse
(`set_item_data` in `src/grpd.rs`; S203, vignette 290). What stays is closed (heads,
definitions, registered data) or is a table of terms that the elaborator has
built. Those terms are checked again where they are used. At the end of an item
the checker refuses a term with a variable that is not in its context, and a
context in which a type names an entry that is not before it (`own_vars`, `own_ctx`).
| 272–279, 287–289 | attached directed cells, continued: the object that joins B to C along a map, and Theorem 3 (S200) | thread "Learn from paper's free categories" |
| 280–286 | (T-hom-pt) at n = 1: homs at points that are 0-truncated give a 1-truncated object | "Build truncation and groupoid closure constructions" |

## The second check

`cross-check.sh` exports every check, every `let` and every coherence of the
numbered vignettes, with its context and its type, as terms of the Rocq kernel
(`src/rexport.rs`). `rocq/Tests/replay.ml` then runs the table of
`rocq/Kernel/Rules.v`, extracted to OCaml, on them. An item passes if the table
gives the term the same type and all its premises hold, or if both refuse it.
Two terms or types count as the same if they differ only in the order of the
entries in the contexts of coherences. This is a change that `replay.ml` makes to
the equality of the extracted table, and Rocq has no proof about it.

Run `./check-slice-replay.sh` for the two Core slice regressions at side fuel
400. It requires both checkers to accept `97-over-core.ktt:17` and
`99-two-bases.ktt:28` (a map over Γ into Core(Z) in place of the projection,
S177). An absent export, timeout or exhausted budget fails the
check. The higher cell at line 17 exercises the replay adapter's coherence
ordering. The pure Rocq checker uses syntactic equality against the comparison
it generates in canonical order.

A `let` is an item like a check: its context, its type and its elaborated body
(S174). Each file exports its own lets, not those of the files it imports, and
the summary of `cross-check.sh` ends with how many lets were exported.

Result on 2026-12-30, on all 178 files, with vignettes 177 and 179 (PR 4584): 58,537
items accepted by both, 284 refused by both, none where the two differ (`replay-known.txt`
lists none), and 86 without an answer from the table in 20 seconds (51 different ones).
3,467 of the 3,469 lets are exported; the other two, of `24-sources`, use a former that
the table does not have. The run took 30 minutes with four files at a time in 16 GB. The opaque files are in the list
with their lets. A vignette that imports `client.ktt` exports its lets too, and
vignette 100 exports the lets of `core.ktt`, which cannot be checked alone. A check or let under a grpd₁ datum is exported with that datum,
and a variable's Inv is written as the derivation from it. A coherence that several
files import is counted in each, and so is an item without an answer. Most items
without an answer are large bodies of vignettes 100 to 164 that take longer than
20 seconds. Those of the run for S170 and those of
vignettes 165 to 179 are accepted by both when given up to 8 minutes.
The proofs of the lemmas in vignettes 196, 197, 200, 205 and 213 are opaque definitions, so an
export holds each of them once. Before that the export of 201 needed more than 12 GB; now it has
360 MB. In vignettes 195 to 203, 205 to 207, 213 and 229 to 235 all items are accepted, but 197 and 200 have proofs that take 1 to 3 minutes
(`opaque:c1L`, `opaque:l1Uv`, `opaque:m1L`, `opaque:m0L`), 198:70 takes 5, and 234:35 takes 6.
`ONLY=NAME,… LIMIT=1500 MEM=9 replay FILE.rx` runs single items, here with 1500
seconds and 9 GB for each. MEM is counted above what the file needs once it is read.
Exports of more than 200 MB (vignettes 192 to 203, 205 to 207, 213 and 229 to 234) run one at a time.

**What it shows.** `kcheck` and the Rocq table were written separately from the
sheet, and on these terms they agree. A slip in one of them that these terms
reach would show. The first run found two in the Rocq table: the type of mv was
ill formed when the free arrow is not the last input, and X ↓ N had its two
legs in another order than on the sheet.

**What it does not show.**

- It does not show that the rules are sound, or that `kcheck` is right on other
  terms.
- The program that decides the side conditions, `rocq/Checker/`, is not proved,
  and it is run after extraction. So an accepted item is not a theorem of Rocq.
- The export is not proved either. A wrong translation of an accepted item is
  refused by the table, but an item that both refuse can be refused for two
  different reasons.
- The checker's coherence c[i] is translated to another term of the table. mv(c[i]; κ₀, κ₁)
  is one coherence in both at every j, as on the sheet, and is exported as it is (S178(a)).
- (eqv) for t : x →[g] y between maps, with g before the last gap, gives x ≡ y in the
  gap g in the table, as on the sheet. `kcheck` writes ≡ between maps in the last gap
  only, so its rule is that one followed by (con) along c : x ≡ y in the gap g, with
  refl at the point. The export writes this derivation, and `eqvo` with (conβ)
  (S173, vignette 127).
- An opaque definition is an operation symbol of the table (§10 of the sheet). It is
  checked once, over the definitions before it, and an item that uses it does not see
  its body. An item can rest on a definition that got no answer, and the replay prints
  those by name (`opaque:NAME`). §10 has no blocks. So a definition that the type of
  another one in its block mentions (`sFy` in vignette 176) is unfolded everywhere, and
  for those opacity is not checked. A head of `con` is written as the term `Con{…}`
  that it stands for.
- A cell u ≡ v between maps has no gap in the checker, and in the table it stands
  in the first gap if it is an entry over ⋆ of the side `before`. The export writes
  that gap in the signature. Terms that use such an entry are not exported.
  These are 32 items of vignette 217 now. The same items on the other side of ⊗
  are exported and accepted.
- A type C at (nat) with terms of ⋆ has an orientation in Rocq that the checker does
  not write. For two terms U(Ψ) any is allowed, and the replay takes the one that
  the table writes.
- What the Rocq kernel does not have is not exported, about 370 items, and the
  script prints how many for each reason.

## The slice

- **Core.** CaTT with coh over pasting contexts; the side condition is
  (coh!) (spec/kernel-summary.md §2, notes/three-simplifications.md §1): a
  type t → u has a coherence iff the free Gray-enriched category 𝔉(Γ) has
  exactly one cell from ⟦t⟧ to ⟦u⟧, a set w of generators one dimension
  up with ∂w = ⟦u⟧ − ⟦t⟧ (§1.5: w = ∅ when ⟦t⟧ = ⟦u⟧, otherwise a bounded
  0/1 search that stops at two). That cell is the coherence's value, and
  (OP-inv)/(OP-ps) read it. `src/gray.rs`. The type may contain only
  variables and coherences, at every depth. Over a context with cells of type ≡
  `op_free_head` asks this of the context and the type before the contraction,
  which drops parts of them.
- **Data** (spec/kernel-summary.md §4 and "Labels"; spec
  10-surface.md Q3.1). Invertibility, groupoid data and truncation are
  entries. A binder `(e : Inv(x))` stands for the two entries `e.c : u ≡ v`
  and `e.d : |e.c| ≡ x`; `(g : Grpd(C, k))` for the two entries of Inv(ev_k),
  `g.c : υ[x₀] ≡ υ[x₁]` and `g.d : |g.c| ≡ υ[i]` for υ : (C/I, I ▸ C);
  `(t : Trunc(C, n))` for the sheet's datum of `trunc n` (§9): `t.s :
  P_{n+2}(C) → C_mC` and `t.e : comp(t.s, δ_n) ≡ id`, m = max(n, 0), and at
  n = −2 `t.s : ⊤ → C` and `t.e : comp(!, t.s) ≡ id`. `t.fill` and `t.ctr`
  are notation for the filler u₀ → v₀ over P_{max(n+2,1)}(C) and the centre
  derived from them (`fill_from_datum` in `src/check.rs`): at n = −1 and −2
  the filler is the underlying cell of a chain of cells of type ≡, so it is
  invertible; at n = 0 too, since both arrows f, g of P₂(C) are ≡ to one
  underlying cell (`tz_flat` in `src/tlimzero.rs`); at n = 1 it is the
  underlying cell of a ≡ b over P₃(C), `fill1` of `src/trunc1.ktt`, a file of
  terms that the checker reads and checks when `Trunc(_, 1)` is used or a datum is
  registered (its P₃(C), C₁C and δ₁ are those of vignette 187);
  `(e : Ps(t))` for the two entries of Inv(□_t), the sheet's `ps`, t : F → G
  between maps B → C; `(e : Mix(m))` for the two entries of Inv(□_m), the
  sheet's `mix(A|B)`, m : (A, B ▸ Z). They may stand in the context of a check, a
  let or a section, not in a coherence's pasting context, which has no
  entries for them. Inv of a term is built, never read: a variable has it
  from its `Inv(x)` entries, a coherence by (coh) over a mixed context, a
  cell of any level in the last gap into an object with a grpd₁ datum by
  use₁ (the datum is a `Grpd(C, 1)` entry, or derived from a datum of
  `trunc n`, n ≤ 0, whether entries or registered: at n = −2, −1 by
  uniqueness of maps and cells into C, at n = 0 through P₂(C), vignettes
  189 and 184) (`src/grpd.rs`, `src/grpd2.rs`, `src/grpd3.rs`, vignettes 72, 74, 210), a cell of level ℓ ≥ k ≥ 2
  in the last gap into an object with a `Grpd(C, k)` entry by use_k (`src/grpdk.rs`, vignettes 212 and 236),
  or into a cone of legs with such data (`src/grpdlim.rs`, vignette 260), the cone cells β
  and η by their constructions, Λ on cells into a cone, with or without
  arrows, from its components (`src/laminv.rs`, `src/laminvarr.rs`, vignette 181), an interchanger y ⊗ t or a square
  of m from the `Ps` or `Mix` entries of the cells t is composed of, or of the
  map m is composed of (`src/ps.rs`, vignette 183; for y or t of dimension
  above 2 `src/psn.rs` and `src/cellterm.rs`), a multimap composite
  around one cell from that cell, and an opaque head from the two further
  opaque heads `L.c`, `L.d` that its block exports when the body has Inv
  (sheet §10). A let's implicit datum parameters `{…}` are filled at each
  use from the argument: its Inv, its grpd_k datum, its Inv(□) or its `Trunc` datum. For
  n ≤ 0 that is a variable's own entries, raised to n by T-cum
  (`src/trunccum.rs`), or at a limit, with or without arrows, the datum built from the
  legs' (T-lim at n ≤ 0, `src/tlim.rs`, `src/tlimzero.rs`, `src/tlimarr.rs`, vignettes 182 and 226,
  and at n = 1, `src/tlimone.rs`, vignette 226), or
  the pair of checked lets that `-- kcheck: trunc-datum S E` registers, whose types
  have to be those of the datum at a level n ≤ 1 (a pair of the wrong type stops the file). The lets
  may have parameters, namely objects and `Trunc` data of these at levels ≤ 1. A pair at
  a variable C, from its own datum one level below, is a step of T-cum: vignette 199
  registers the one from 0 to 1, so with it every object with a datum of `trunc 0`, a
  limit of sets for example, has one of `trunc 1` (vignette 41). An
  object is an instance if some objects that occur in it, put for the parameters, give
  it back exactly (a bound variable of a signature is not a candidate); then their data are looked up in the same way (ℕ: vignette 184,
  lists: vignette 185, also nested, such as List(List(ℕ) × ℕ); ‖A‖₀, ‖A‖₋₁ and ‖A‖₋₂:
  vignette 186). Every use of a
  filler is a term derived from the datum, and the kernel checks its type.
  T-lim at n = 1 uses the 41 lemmas of vignette 225, which that file registers with
  `-- kcheck: trunc-lim tl` (`tl` is the prefix of their names). So a file that needs it imports
  vignette 225. At n ≤ 0 a limit needs vignettes 199 and 225 if its diagram has a cell of dimension 3 or an
  equation between 2-cells, or is a `Lim{…}` with a 2-cell. The lemmas are ordinary lets, and the type of the
  resulting ε is compared with the datum's. Not built, so refused (S94):
  use₁ and use_k in inner
  gaps, a datum for an initial model other than ℕ, lists and the truncations of vignette 186, or
  for these in a file that does not import vignettes 184 to 186,
  T-lim at n ≥ 2, and at n = 1 for a cone with an entry of dimension 4 or more, an equation between
  cells of type ≡, an entry in an inner gap or with several inputs, or a cell between maps
  other than a leg followed by maps, bracketed to the left, (T-init),
  (T-hom-pt), the datum of ‖A‖_n at n ≥ 2, and the grpd_k datum of a limit
  that is not a cone of legs. A
  development takes what it needs as entries of its context.
- **Operation sources** (spec §9.3; `notes/kernel-checker.md` K19). X may
  occur in an operation's source under finite limits with fixed arrows,
  colimits (initial models μ(Y, …) with X a parameter, operations into Y),
  ⊗ (with fixed objects or X ⊗ X), and cotensors `lres(P, S)`, `rres(S, P)`
  by Δ-free P; the cone rule uses each source's action S(h).
- **The full image and the core** are defined terms, in `import "core"` (spec §6).
- **DES.** `inv_l`, `inv_r` (the two inverses of an `inv` cell) and the
  cancellation cells `inv_lam`, `inv_rho`. No equations.
- **Limits.** `Lim{ diagram | θ }` over diagram contexts of
  dimension ≤ 2; its arrows are lax. A limit with entries of type ≡ (a
  pseudo pullback, say) is written as `Last{…}`. Formers `pi`, `Lam`, `beta`,
  `beta'` (object and arrow legs), `eta`, `eta'`, `LamC` (Λ on cells), also for
  a `Last{…}` whose 2-cells go between legs with or without a map after them
  (a comma object: `f : comp(b, G) -> comp(a, F)`), and
  `betaC(L; W; c; c'; m; g)`, β on a 2-cell between cones at an object
  entry g: (Λm ▹ π_g) · β_{c'}(g) ⇛ β_c(g) · m_g, spec §6.2's J2 comparison
  read through β, with its Inv built (S74(a); arrow entries not implemented).
  Diagram 2-cells go between paths of arrows (variables, identities, binary
  composites); over them a cone component is c_α : P(v) ⇛ P(u) · (c_x ◃ θα)
  (spec §5.4). Over a 2-dimensional diagram there are formation, cones, legs
  and β at a leg; β at a cell entry, η and Λ on cells are refused, and
  uniqueness is `Unit{…}` of the cone. Each 2-dimensional base gets a
  ⊢hpol report line (Q4.1 C), which changes no verdict.
- **Reversed names.** `beta'`, `betaC'`, `eta'`,
  `cone'` elaborate to the inverse of the forward cell: the kernel has no
  primitive inverse.
- **Sharing.** Terms, types, contexts, heads and diagrams are hash-consed;
  syntactic equality is node identity. Definitions (`let`) are kernel-level
  shared nodes: a definition applied to its own parameters is the stored node,
  and parameters are canonical variables, so a chain of lemmas costs its DAG
  size, not its tree size (`notes/kernel-checker.md` §3).

- **Opaque definitions (S76, `notes/opaque-definitions.md`).** `opaque S` …
  `end S`: the typed `let`s of the block are transparent inside it and
  become opaque heads at `end S` (term node `Opq`). An opaque head is typed
  by its interface (rule (op)). If the body has Inv, the block also exports
  `L.c` and `L.d`, two more opaque heads for its Inv entries, and Inv of the
  head is read from them (sheet §10); the body is never read. `--unfold-opaque` unfolds every opaque
  head in each check and re-checks it (`19-opaque`, `20-opaque-refactor`).

- **T₁ (coherence insertion, untrusted producer).** With the line
  `-- kcheck: insert` in a file, a head argument or a declared type that
  disagrees at its top boundary is closed by inserted coherence heads:
  one generalised head coh_Δ(ũ → ũ′)[σ], Δ a pasting context found by
  anti-unification, or a composite p ; t ; q. Every inserted head goes through
  the kernel's side condition; the output line counts them. Gaps below the top
  boundary and under binders are not attempted (`11-insertion`,
  `12-nat-insert`).

- **Chapter 8 (multimaps).** Types `(X1, …, Xn |> Z)` (unary is an ordinary
  map), objects `tensor(A, B)`, `lres(A, C)` (A\C), `rres(C, A)` (C/A),
  corollas `mpair`, `evl`, `evr`, `tt()`, planar substitution
  `mcomp(f; g1, …, gn)` with `_` for an input that is left alone (an empty
  slot; `id(X)` there is the identity substituted, another term), and the n = 0 cut goals `cutc(ROW; b)`,
  `cute(ROW; b)` for ROW `l`, `r`, `pairN`, `unitN`. Cells over a multimap
  type have their time slot in the rightmost gap; other gaps are ⟦D¹⟧ inputs.
  With the insert pragma, mismatches along the left and right rows get
  implicit currying (Q8.3).

- **Cells of type ≡ (`notes/eqv-checker.md`).** `t == u` at
  any type. `refl(a)` and `abs(c)` are coherences. A head whose context or
  type has ≡ is contracted (y := u, c := refl_u) before SC, and for ≡ only
  the coherence case counts. `con J (Γ) (y : B) (c : u == y) : C := p`
  is the contraction rule (con) at (≡) (spec/kernel-summary.md §4), with
  its (con-β) `J_beta : J[Γ, u, refl u] ≡ p`. `eqv(t, s, l, s', r)` and `eqvo(…)` are (eqv)
  with two inverses, for t in the last gap, in the first gap between maps V → W, or between
  arrows in an inner gap (vignette 218); no other definition can take a cell from an inner
  gap to the last one. Planar contexts with ≡-entries and with cells are read
  by the input word (vignettes 51–55).
- **Signatures (sheet §6, `src/sig.rs`).** `First{ Δ }` and
  `Last{ Δ }` are a signature of carriers, operations and cells, checked by
  the table of places (a first entry ends in a carrier; a last entry starts
  from one carrier with fixed objects beside it; no ≡ between objects).
  `car(Δ; X)` and `ups(Δ; e)` are (form)'s U and υ; `First{…}` itself is U
  at its first carrier. `liftS(Δ; σ⃗; e)` is (lift)'s [σ] at entry e. A
  morphism h : σ → τ has h_X : A → B at carriers and h_e :
  (S⃗(1) ; σ_e)⟨h⟩ ≡ S⃗(h) ; τ_e elsewhere, written as the binder
  `(h₁ … hₙ : Mor{ Δ | σ⃗ | τ⃗ })`. `Nat{ Δ | σ⃗ | [t⃗ ; k⃗ => C] | τ⃗ | h⃗ | p }`,
  `NatB{…}`, `Unit{ Δ | τ⃗ | [k⃗ => C] | h⃗ | p }` and `UnitB{…}` are (nat),
  (nat-β), (unit), (unit-β) with C displayed; (nat) checks that C's sources
  are over Γ and its target is a carrier or fixed. `Lim{…}` is notation for a `Last{…}` (vignettes 61–62).
  `Con{ u | [y c => C] | y′, c′ | p }` and `ConB{ u | [y c => C] | p }` are
  (con) and (con-β) at (≡), with C displayed over y and c : u ≡ y.
- **(arrow), every j ≥ 0 (`src/arrow.rs`).** At j = 0: `Interval()` is U of I = ⟦D¹⟧
  (entries X, x0, x1, i). For p, q : (X⃗, Y⃗ ▸ A) and r : p → q in the gap
  after X⃗, `dlift(p, q, r)` : (X⃗, I, Y⃗ ▸ A) is [p, q, r], with
  `dlift0` : c[0] ≡ p, `dlift1` : c[1] ≡ q and `dlifti` : mv(c[i]; κ₀, κ₁)
  ≡ r at c = [p, q, r], where c[x] puts υ(x) in the slot of I and
  `mv(m, k_a, k_b)` moves a cell m : a → b along k_a : a ≡ a′, k_b : b ≡ b′
  (one coherence). `ArrUnit{ p | q, r | [c k0 k1 ki => C] | c′, κ₀, κ₁, κᵢ |
  p_C }` and `ArrUnitB{…}` are its (unit) and (unit-β). The residual case:
  for σ : (A, W⃗ ▸ C), [σ] is `cutc(l; σ)` : (W⃗ ▸ A\C), `rescell(l; σ)` :
  [σ] ; υ ≡ σ, and `ResUnit{ σ | l | [f k => C] | f′, κ | p_C }` and
  `ResUnitB{…}` contract (f, κ : f ; υ ≡ σ) to [σ]; row `r` is C/A. At
  j = 1, `dlift(s, t, p, q, r)` : s → t for s, t : (X⃗, I, Y⃗ ▸ A), p :
  s[0] → t[0], q : s[1] → t[1], r : ∂ᵢ(s, t; p, q), where ∂ᵢ is
  s[i] ; q → p ; t[i] for the cell before I (the interchanger does the
  later shape first). The cell after I is derived on the sheet, so its
  reverse square is refused as a primitive (review R-1). `dmove(s, t, p,
  q, r; c, κ₀, κ₁)` is c[i] moved along κ₀, κ₁, one coherence over the
  generic cylinder checked by the rule; `dlifti` and (unit) use it. The
  same holds at every j ≥ 1 with s, t parallel (j−1)-cells before I: ∂ᵢ
  is read off the lax Gray cylinder, ∂^ε(c ⊗ i) = ∂^ε c ⊗ i ∪ c ⊗
  ∂^{(−1)^j ε} i, as s_{j−1}[i] ; P(c[z⁻]) → P(c[z⁺]) ; t_{j−1}[i], where
  P whiskers by the lower cells' cylinders. At j = 2 it is s[i] ; (p ▹
  v[i]) → (u[i] ◃ q) ; t[i]. Each c[i] is one coherence head checked by
  the planar rule, which reads a nested cylinder through its own reading
  over the chain, and the rule refuses the reversed head.
  `dcyl(x)` is x[i] for a cell x before I. Not yet: the cell after I
  through j = 0 and j = 1 (vignettes 64–66, 71).
- **Places with carriers in them (`src/sig.rs`).** An open place may hold
  A\F or F/A with A fixed, or F ⊗ G, with carriers in F and G: sources of
  first entries and targets of last ones. In S⃗(h) such a place S gives
  S(h) := 1_{S(A)}⟨h⟩, (nat) at (S(A) ▸ S(τ)) over the entries before, as
  the sheet defines it, and (nat) takes such targets; X\A is refused
  (vignette 67). A nested signature is such a place when the carriers
  stand only in its open places. A last entry may start from X.N, the lax
  pullback N ↓ X or X ↓ N along any n : N → P over Γ and an earlier entry
  x : X → P, with r in either gap, written as the nested `Last{…}`; it
  counts as the entry's carrier (S126, vignette 68). In a first
  signature, p : X → B right after the carrier X (B over Γ) makes X a
  carrier over B: each later entry d ending in X is followed by o_d :
  d ; p ≡ w, and a cell r : u → v between such entries by o_r :
  mv(r ▹ p; o_u, o_v) ≡ ω (vignette 69). An entry of a first signature
  whose target is `lim` and not a carrier is notation: A\F gives an entry
  (A, S⃗ ▸ F), F/A gives (S⃗, A ▸ F), and a last Δ′ with one source gives
  its entries at W := S, named `n_e`; n itself is bound to the curried map
  or the lift. A leg into an object over Γ is no entry: it is the display
  p of a carrier over that object. A cell between maps into a residual is
  the free arrow `n_arr` with I := ⟦D¹⟧ in its gap and its ends `n_0`,
  `n_1`; into a last Δ′ of operations it is a cell `n_e` for each leg not
  given by p. For a cell entry, n itself names no term yet: the cell back
  into the residual or the limit is not built (vignette 70). Not yet: cells over X whose
  ends are composites, the surface `X : * over B`, and cells between maps
  into a last Δ′ that has cells.
- **Carriers over ⋆ (S156, sheet §§6 to 8, `src/starsig.rs`,
  `src/star.rs`, `src/selfpull.rs`, `notes/structures-over-a-base.md`).** In a
  first signature `(F : Fib(X))` right after a carrier X is El: a total object
  F.E, its display F.p, the lifts F.al, F.o, F.l, F.c, and inverse data F.j,
  F.k. `Fib(X; cart)` and `Fib(X; before)` give the other variance and the other
  side. Every later entry d that ends in X is followed by its value: `(o : d
  over w)` for a map d and a term w of ⋆ over its source, `(o : r over (w, c))`
  for a cell r. The value may not mention d or r: over its own value an entry
  would have no condition, and that gives a contradiction (vignette 90). A term of ⋆ is a family over an object, or `pull(t; F)`. In a
  last signature `(r : F ~> G)`, `(r : F ~= G)` and `(q : r ~~ s)` are cells
  between families over the carrier. All rows of (form), (lift), (unit) and
  (nat) apply to such signatures. A morphism has four components at El and two
  at a value or a cell. The sources of a type C at (nat) are over Γ. Its
  target may be a total object E or a pullback S ×_X E, which are covariant. C
  may also be w ≡ w′ for terms of ⋆ over one source over Γ.
  The checker looks for these terms itself, writes them in the term, and checks
  them. A total object that is found this way is trusted no more than one that
  the author writes. Vignettes 86 to 89 have the rules, vignette 90 the
  signatures that are refused, and vignette 91 a cylinder: two families and a
  map between them as one family. An entry over ⋆ has one source; for several,
  take their tensor. Descent is (lift) into a carrier over ⋆, and there is no
  rule for it (vignette 101). A carrier over an object can be full over it, by
  two entries, and the full image is an example (vignette 98). A carrier can
  be full over ⋆ too, and a universe with objects of maps and of pairs is an
  example (vignette 103). Its second entry needs that transport commutes with
  base change, which is derived in vignette 102. An entry `(k : F ~> G | (m, c)
  ~~ (m′, c′))` is a cell ≡ between two maps of families given by terms, or by
  names.
- **Core and terms of ⋆ over Core(Z) (S156, sheet §8, `src/core.ktt`,
  `src/overcore.rs`).** `import "core"` gives `Top`, `Point`, `Times(A, B)`,
  `Core(X)` with `incl(X)`, and the operation symbols: (prod) at no factors and at
  two (`prod0`, `prod2`), (img) and (fill) (`img`, `fill`), each with its second
  cell (`prod0_over`, …). It also has the objects that (img) and (fill) speak
  about: `Img(G, L, g)`, `Cube(X)`, `Lifts(G, H, g)`, `Im(G, H, a)`, `gap` and
  `Filled(X, Y, f)`, the source of the premise of (fill) (vignette 208). (cubes), a map is invertible
  if it is on cubes, is derived from (fill): `cubes`, `cubes_over` in vignette 209. (E′), a full
  map with a section on the core is invertible, is derived from (cubes): `full_eq`,
  `full_eq_over` in vignette 224, the last of seven files. `symbol` declares an operation symbol,
  and is allowed in `core.ktt` only. Its names come to the user's file as from
  any import, so the import is refused if the user has given one of them another meaning. That file is read after the checker's own
  prelude, with no definition of the user in scope (`vignettes/own-prelude/`). `U(Z; Ψ)` is the family z ↦ U(Ψ_z) over
  Core(Z), for a signature Ψ = `First{…}` or `Last{…}` in the objects over
  Core(Z). Its first entries are W : ⋆ and p : W → Core(Z). Every source must be
  a fibre product over Core(Z), and every map and cell is followed by the cell
  that says that it lies over Core(Z): the projection of the source for a map,
  `based(w; o)` for a cell. No entry compares p with another map. Inside Ψ,
  `pull(t; F)` may use the families of the carriers around, and
  `pull(p; U(Z; …))` a term of ⋆ over Core(Z). A first Ψ may have its carrier
  over ⋆ too (vignette 99; the Rocq kernel does not accept this yet).
  `whiskl(f; c)` and `whiskr(c; f)` whisker a cell of any dimension by a map.
  Vignette 97 has the accepted and refused forms, vignette 100 a universe with
  objects of maps and of pairs.
- **Any signature at (mor) (sheet §6).** `Any{ Δ }` is a signature that need
  not be first or last. It stands in `Mor{…}`, `Nat{…}` and `NatB{…}` only, since
  it has no first or last structure. The sources and the target of each entry are
  covariant in the carriers, and an entry into a carrier over ⋆ is followed by its
  value, unless it is the last one. The map of a cell between
  families ends in a covariant total object too. So a U(Ψ) that is not covariant
  may be a value or the source of such a cell, and not its target. Vignette 110.
- **Lists are no objects (S169).** `lst(A, B)` writes the sources of a map or of a
  coherence. The sheet has (lift) at an object only, so a list is refused as an
  object, as a target, and as the apex of a structure. What holds at a list is
  derived from the tensor of the inputs (vignette 112).
- **Gaps (sheet §5).** `s ->[g] t` is an arrow between
  multimaps with n inputs in gap g < n, after the first g inputs; `s -> t`
  (or `->[n]`) is the last gap. A planar tree's vertex puts its shape in
  the word after the subwords of its first g_v inputs, and the tree pastes
  to a cell in the gap with that many objects before the shapes. The ends of
  a cell of the context are variables: a composite that only reads as one,
  like id₀(f) ; b, is refused (S178(b), vignette 124). The entries of a
  pasting context, globular or planar, may be listed in any order in which
  each follows the variables of its type (`pasting.rs`, vignette 211). A tree
  with no shape is a cell in every gap. mcomp shifts a whiskered cell's
  gap by the inputs before it. A globular coherence (vcomp, id, …) whose
  arguments are cells in gap g is an instance in gap g; cells of two gaps
  do not compose (vignette 56). The interchanger does the cell of the later
  shape of the word first: with one input, `β` first in the last gap and
  `α` first in the first gap. Inside a planar type, first-gap whiskers of
  maps X → Y (`whiskR`, `whiskL`) are read by the spine. Outside one, a
  globular coherence over three or more objects instantiated with gap-0
  cells of unary maps is the instance of its 1-dual (`ophead.rs`), checked
  by the rule, so §2's interchanger is refused there (S127); the same
  holds in gap 0 of a multimap, and in a gap g ≥ 1 only the first map of
  the chain has cells in it, so the instance is read as itself (vignette 63).
  `--cohinv-audit` checks each Inv(t) that is built.

Not in the slice: diagrams of dimension ≥ 3 and β at cells, η and Λ on cells over
2-dimensional ones, cone components at cell
variables over cells, coproducts, ⊗ and cotensors in operation sources,
chapter 8's inner-gap cells, probe pair row and n ≥ 1 cuts, and the data
listed as refused under "Data".

## Notation for limits and initial models

The kernel is `spec/kernel-summary.md` §§1–9, and the checker accepts only
what it derives: the formers below are notation for its terms, and their
cells are built by the producers named, each checked by the kernel.

- **Limits are the sheet's cones** (`src/cone.rs`, vignette 75). On a `Last{…}` cone
  whose entries are legs W → A, `pi`, `Lam`, `beta`, `eta` and `LamC` are
  notation for (lift), (unit), (nat) and (arrow) terms, and Inv of β and η
  is built, as are `betaC`, `LamCU`, `betaCU`, `etaTri` and (T-lim) at a
  cone. `betaCE` is the cell of type ≡ whose underlying cell `betaC` is. A discrete `Lim{…}`, ⊤ and P₁ are such cones. On any
  last signature with one carrier W and legs W → A, so also over a diagram with
  2-cells (P₃) and with entries of type ≡, `pi`, `Lam` and β at a leg are read. A
  `Lim{…}` with data entries is refused: write `Last{…}`. Limits of diagrams with lax
  arrows are cones too (next item). Inv of `LamC` is built from Inv of its
  components, for a cone of legs (`src/laminv.rs`) and for a cone with
  arrows (`src/laminvarr.rs`), vignette 181.
- **Cones of diagrams with lax arrows** (`src/acone.rs`, vignette 78). A last signature with legs W → A_v and
  cell entries a_y → a_x ; θ takes `pi`, `Lam`, `beta` (at vertices and
  arrows) and `eta`, built from (lift), (nat) and (unit), and Λ on cells
  and `betaC` at a leg, built from 2-cells out of a free object on a
  multimap (vignette 81). `Lim{ … }` with lax arrows is such a cone.
  `betaC` at an arrow entry (a 4-cell path_B ⇛ path_A) is the construction
  of `src/acbca.rs`, checked against that type. It
  runs once on a generic instance of the cone's shape (each vertex image
  D_v and arrow θ_f of the diagram, and each component of c⃗, c⃗′ and m⃗, a
  variable) and the result is instantiated, so an instance with equal
  components (c⃗ = c⃗′, an identity θ) uses the generic heads. Heads are
  recognised by every name the checker's constructions and its own files
  gave them (`Store::gen_names`), not by a user's name for the same head.
  Parts of the term that belong to another arrow entry (they mention its
  generic components or its θ) are left out of the heads built for this
  one. It closes for one arrow (vignette 38's arrL(F)) and at both arrows
  of P₂(C) (vignettes 18, 38's `bcP2`, 39).
- **2-cells out of a free object on a multimap** (`tcut(s)`, vignette 80):
  derived through the residual (curry, lift, evaluate), for Λ on cells
  into cones with arrows.
- **Initial models are the sheet's first structures** (`src/mufirst.rs`,
  vignette 5). On a `First{…}` structure,
  `rec`, `Lam`, `beta`, `eta`, `etaTri`, `cone` and `LamC` are notation
  for (lift), (unit) and (nat) terms; β is built by recursion on the body,
  and `match`, hole filling and `rw` work there. The entries may be data (`Inv`,
  `Grpd(X, 1)`), which `rec` and the others fill from the given terms. The
  producers read less than (form) and (lift) do: `beta` and `cone` read
  operations S → X, with S one of X, a fixed object or a cone of these, and
  cell entries between points with fixed sources (`betaC` too; vignette 77).
  β also reads substitutions into a multimap entry whose inputs are X or fixed
  objects (vignette 25).

## Input syntax

```
import "prelude.ktt"
coh assoc (x y : *) (f : x -> y) (z : *) (g : y -> z) (w : *) (h : z -> w)
  : comp(comp(f, g), h) -> comp(f, comp(g, h))
let swap (A B : *) : prod(A, B) -> prod(B, A) := Lam(prod(B, A); prod(A, B); pi(prod(A, B); b), pi(prod(A, B); a))
check "label" (x : *) {g : Grpd(x, 1)} (f : x -> x) {e : Inv(f)} : TYPE := TERM
fail "label" ... := TERM        -- must be rejected
fail coh name ... : TYPE        -- a head that must be rejected
opaque S                          -- typed lets until `end S` become opaque there
end S
```

- `check "label" (Γ) : _ := t` infers the type.
- Over ⋆: the parts of an entry are written `F.E`, `o.m`, `o.c`, `o.i`, `o.j`. In
  a list of arguments the name of the entry stands for all its parts. `carry(r;
  F)` and `carryc(r; F)` are the transport of the family F along the cell r and
  its cell, and `(refl(carry(r; F)), carryid(r; F))` is the value of 1 : r ≡ r. `Pb(p, f)` is the pullback, with entries W, e, s and i. `Tot(w)` and
  `tmap(w)` are the total object of a term of ⋆ and its map. `oneS(Δ; σ⃗; c)` is
  the component c of the identity morphism, with the components at El named `X`,
  `F.E`, `F.p`, `F.i`, `F.j`. `family(N; 8 parts; cart, before)` is a family
  given by its parts.
- Data: `(e : Inv(f))`, `(g : Grpd(C, k))` (k ≥ 1), `(t : Trunc(C, n))` (n ≥ −2), `(e : Ps(t))`, `(e : Mix(m))`, with parts `e.c`, `e.d`, `g.c`, `g.d`, `t.s`, `t.e` (and the derived `t.fill`, `t.ctr`).
- Sections (spec Q3.3 D): `section S (assumptions…)` … `end S`. Each `check` and `let` inside receives the assumptions it names, closed under dependency (used-only scoping), prepended to its context; in a `let` they are implicit parameters.
- Errors print terms as the definitions the author applied (`hc_plus(a, b)`), and a failed side condition reports both supports, the failed clause, and whether the reversed type is accepted (Q2.3, `notes/surface-decisions.md`).
- Heads take their locally maximal variables as explicit arguments; the
  others are inferred (spec Q1.2 B). `let` parameters in `{…}` are implicit.
- Distinct names, no shadowing (Q1.1). A second definition of a name is refused, and the
  message says in which file the first one is. This holds for imported names too, so two
  files that give one name different meanings cannot be imported together, except under a
  prefix (next item). The same
  definition again is allowed. In the vignettes a name that was taken has the number of its
  file added, as `cm_184` for the `cm` of vignette 184 (S199). Composition is diagrammatic (Q0.1).
- `import "file"` brings the names of a file and of the files it imports in scope.
  `import "file" as p` brings them as `p::name`, so none of them clashes with a name here
  (vignettes 282 to 286, `vignettes/own-prelude/import-as.ktt`). A prefix is known only in the file that
  writes it. A file is read once, with nothing of its importer in scope, so it means the
  same for everyone. (On the strict surface a `p::name` is not elaborated again at arguments
  that are not normal, as a plain name is; such a use is refused.) A `con` or an opaque name of a file is one operation along every way.
  `include "file"` reads the items of a file at that place, with the names that are in
  scope there (vignettes 19 and 20). The kernel sees no difference: a name stands for its term.
- Former arguments are grouped with `;`, e.g. `beta(N; N, m, succ; top; z)`
  is β of the initial model N at the model (N, m, succ), apex top, body z.
- Surface producers (S73(a), `notes/surface-producers.md`; untrusted: the
  kernel type-checks the term each one outputs):
  - `?` is a hole, filled at its type (Q5.1 C, Q9.4 B) by one coherence head,
    by β on paths for 2-cells between maps, by `inv_l` of a reversed fill when
    Inv of the cell is built, or by a named coherence whose type is an instance of
    the hole's. Its type comes from the check or typed `let`, from the other
    arguments of a head or `let`, or from the typing rule of the notation for structures.
  - `rw(c1, …, cn)` at a goal u → v (S75, `notes/directed-rewriting.md`)
    applies each non-coherence cell (β, η, a cone, a lemma, a cell
    variable) at an occurrence inside an end: a subterm (one congruence
    head, or one per layer), or modulo bracketing and units a subpath of a
    map or a run of factors of a vertical composite; forward at the source,
    forward into the target, and backwards (`inv_l`) only when Inv of the
    cell is built and it is written `rev(c)`; `at(k; c)` takes
    the k-th place; occurrences inside the body of an initial model's Λ are
    rewritten through `LamC`, occurrences in the legs of a limit's cone through `LamC` with a component per leg (lax direction tracked), and occurrences in the model of a `rec` through `cone` of the identity (invertible steps only). What is left is closed by the hole filler. A
    `let` or coherence named without arguments is a pattern whose
    parameters are found by matching (a parameter standing alone as an
    end matches only the whole current side). Identities are inserted
    where a path or a vertical composite passes a boundary. In an argument whose target is not
    fixed, `rw` rewrites forward from the source.
  - `draw{ row ; row }` and `layers{ row ; row }` are 2-cells written as string
    diagrams, without and with heights. `drag` is the cell between two layouts of
    one picture, and `rewrite(R)` puts the 3-cell R inside a picture and keeps the
    heights of the other vertices (S198, `notes/drawn-two-cells.md` §8, vignette 250).
  - `match B { op => value | … }` at a type `B -> A` is `rec(B; A, values…)`
    (Q7.2 B); computation cells are then holes.
  - `glue S { a => EA | r => h, hc }` is a family over the first structure S,
    with a clause for each entry: a family for a map into the carrier, and for
    an arrow a map between the values of its ends with its cell.
    `gluemap(S; G)` is the map S → G, and `fam(S; G)` the family over S
    (vignette 216, `notes/surface-producers.md` §7).
  - With `-- kcheck: surface`, two objects whose signatures differ by
    associativity, units and whisker distribution are one object
    (vignette 244, `notes/surface-producers.md` §6).

## Files

- `src/`: `syntax.rs` (hash-consed store, substitution, binders by
  de Bruijn depth), `fxmap.rs` (hash maps with a fast hash function), `gray.rs` (𝔉 side condition), `pasting.rs`,
  `check.rs` (typing, Inv, structures), `elab.rs` (surface of this tool), `insert.rs` (T₁, congruence heads), `gap.rs` (gaps of type ≡, between maps with several inputs, and by congruence), `indexnf.rs` (signatures in normal form, and maps between objects with equal ones), `glue.rs` and `families.ktt` (families clause by clause), `fill.rs` (holes, β on paths, strict normal forms), `draw.rs` and `elab/draw.rs` (string diagrams: `draw`, `layers`, `drag`, `rewrite`, `--draw`), `rewrite.rs` and `elab/rw.rs` (`rw`, `--goals`, `--rw-sweep`),
  `sig.rs` (signatures), `starsig.rs`, `star.rs` and `selfpull.rs` (entries over ⋆: conditions, terms, inverse data), `overcore.rs` (Core(Z) and the signatures over it), `core.ktt` (its definitions), `parse.rs`, `stats.rs` (DAG and tree sizes), `rexport.rs` (export to the Rocq kernel), `canon/` (`--canon`: the program of notes/canonicity-algorithm.md §8; `point.rs` for points, `con.rs` for (con), `prod.rs` and `pairs.ktt` for (prod), `over.rs`, `word.rs` and `over.ktt` for structures over ⋆, `mod.rs` for the report and for terms that are not points, where only (con-β) steps are taken).
- `vignettes/`: seven proof files (coherence; lax naturality; the Gray cube and
  Eckmann–Hilton; limits; ℕ; ℤ; the circle, with uniqueness out of S¹), the
  ways to build Inv one at a time (`08-inverses`), (LAM-inv) (`09-lam-inv`), the
  surface tests (`10-surface`), coherence insertion (`11-insertion`, and
  `12-nat-insert`, which is `05-nat` without its hand-written coherences),
  binary trees (`13-trees`), 2-dimensional limit diagrams
  (`14-diagrams`) multimaps (`15-multimaps`), and the
  surface producers (`17-producers`: holes, `match`), truncation as data (`18-trunc-defined`, S74(a)), opaque definitions (`19-opaque`, and `20-opaque-refactor`, the same client over a second implementation of addition; shared files in `vignettes/opaque/`) and directed rewriting (`21-rewrite`), each with negative controls
- `bench/gen.py`: scaling families (n-ary associativity, padded interchanger,
  ℕ addition by b β-steps).

