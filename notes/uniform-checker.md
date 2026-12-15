# The uniform checker (coh_S) in Agda

*2026-11-21. Code: `src/CaTTExp/Uniform/`. Ledger S3. Rule: `spec/02-lax-core.md` §2.2–2.3. Decision procedure on paper: lax r10 Response 3 (`conjectures/answered/lax-interchange-every-dimension-r10-2026-11-20.md`), with the normal forms (K65) of r9.*

Everything called "checked" below is verified when `src/Everything.agda` type-checks (`--safe`, no postulates). Checked locally with Agda 2.7.0.1.

## 1. What is checked

The work has two parts. The first is the kernel checker relative to the free objects, for every family of layers that has a grading bound (`Graded`; see §2 item 5 for layers with loops). The second is one concrete free-object layer: the one where the switches act.

### 1.1 The rule and its decision, for any free-object layer (`Rule.agda`)

A `Layer` is the data that r10 Response 3 step 3 reads:
- the cells of one dimension in normal form, with decidable equality;
- the finite contextual alphabet of letters one dimension up out of each cell (K50), with their targets;
- supports, their union, and a test "this support is full".

A cell one dimension up is a chronological path of letters. Its support is the union of the supports of its two faces and its letters. The side condition is

```
SC x z  =  Σ (p : Path x z) . T (full (suppP p))
```

which is the spec's SC_𝕋: a cell x → z of full support.

- **`Decide.sc?`**: SC is decidable once every path from x to z has length at most `bound x z` (`Graded`, the positive gradings (K45)/(K50)). The proof enumerates all paths up to the bound and filters them by support. This matches "filtering by support is a finite check on each path" in spec §2.3.
- **`coherence`**: the identity on a cell of full support is a witness (the coherence case).
- **`Transport.sc-map`**: suppose a map of layers sends letters to letters, commutes with supports through a union-preserving map, and sends full supports to full supports. Then it sends SC to SC. This is "imports run upwards" (spec §2.3), stated for any such map.

The fullness test is a parameter, so this part does not depend on how ledger S1 settles the support of V + S (see §3).

**Caveat (2026-11-21, from the S3a–S3c thread).** `Graded` holds only for layers without loops. Some layers Kernel must be instantiated with do have loops. In V at degree 4 on Γ_{2,2}, the loop H has pairwise distinct powers. On suspended grids at degree 5 in setting T₁₂, the positional square is a self-loop on the 2 × 2 grid. So spec §2.3's "paths have bounded length" is not true in general. r10 Response 3 decides reachability by breadth-first search over a finite vertex list instead. A decision that needs no `Graded` (search over pairs of a cell and an accumulated support, in a finite closed universe) is `RuleFin` (§1.5). `sc?` stays correct where `Graded` holds.

### 1.2 The kernel's judgments and checker (`Kernel.agda`)

The module is parameterised by, for each pasting context Δ and type A:
- a layer;
- its grading bound;
- a partial interpretation ⟦_⟧ of terms into the layer's cells.

It defines `side Δ A t u`. Then:
- **`side-sound`, `side-complete`**: `side Δ A t u` holds iff ⟦t⟧ = x, ⟦u⟧ = y and SC x y.
- **The judgments** are `CaTTExp.TypingWith` at this side condition. So the coh rule is exactly (coh_S), and `coh-S` / `coh-S⁻¹` state it in the spec's form.
- **The checker** is `CaTTExp.CheckWith` at this side condition. It is sound by construction and complete by `CaTTExp.Completeness`, which already holds for every side condition.

Completeness (`CheckerComplete`) takes the two hypotheses of `CaTTExp.Completeness` on the signature of constants: `==K-refl` (the equality test on constants is reflexive) and `valid?-complete` (`valid?` succeeds on valid constants). Pure CaTT satisfies both vacuously.

`KernelToy.agda` instantiates `Kernel` with a one-cell layer, so its parameters can be supplied. The resulting checker accepts coh_{(x : ⋆), x → x}[x]. This is not a model of V + S; it only shows the hypotheses are satisfiable.

Substitution, weakening and the rest of `CaTTExp.Subst` hold for these judgments too, since they are proved for every side condition.

### 1.3 Reachability in a finite graph (`FiniteGraph.agda`)

Reachability from a vertex of a finite universe closed under steps is decidable. The proof cuts loops, then applies the pigeonhole lemma `Join.Finite.pigeon`. Unlike `Join/BoundedReach.agda`, it needs no length bound as a hypothesis. `reachSet` computes the reachable set by breadth-first saturation with an early stop, and is proved to be exactly that set. This is the form the computation uses.

### 1.4 The switch layer: 4-cells on suspended grids (`Grid.agda`, `GridExamples.agda`)

**Model.** This is the model of r10 Response 3 ("Which equations the switches add") and of `check_switch_settings` in `scripts/e6/interchange_fibre_decorations.py`. Fix an m × n grid of inner cells a₁ … a_m and b₁ … b_n in interchange position.
- **Words** are the shuffles.
- **Edges** are the generating 3-advances: the block crossing ⟨i, p, q⟩ of a b-run of length p+1 past the a-run of length q+1 that follows it.
- **Raw paths** run from b…b a…a to a…a b…b.
- **Equations** are the enabled split laws, in every chronological context:
  - the left split (inner law, `icc`): ⟨i,p,a+1+b⟩ = ⟨i,p,a⟩ ; ⟨i+a+1,p,b⟩;
  - the right split (R, `rsp`): ⟨i,a+1+b,q⟩ = ⟨i+a+1,b,q⟩ ; ⟨i,a,q⟩.

V adds no equation between raw paths here. The 4-cells of setting S are therefore the classes of valid raw paths under the equivalence relation `S ⊢ p ≈ q` generated by typed one-step applications (both sides valid).

**Checked, for every m, n and every setting:**
- **`eq?`**: equality of 4-cells is decidable. It is connectivity in the finite graph of one-step applications, both directions. The universe is the valid paths of one charge, the grading Σ(p+1)(q+1), which every law preserves and which bounds path length.
- **`nf`**: normal forms, the first path of its class in a fixed enumeration (the rank selection "first word in each component"). They satisfy `nf-≈` (nf p ≈ p), `nf-cong` (p ≈ q ⇒ nf p = nf q) and `nf-complete` (the converse).
- **`≈-mono`, `nf-compare`**: for S ⊆ S′, equality in S implies equality in S′. Renormalizing the S-normal form in S′ gives the S′-normal form of the original path. So the comparison maps F_{V+S} → F_{V+S′} are well defined and computable on normal forms.
- **`Classes`**: suppose there is no run of more than K edges and the path list has no repetition (both checked by evaluation per grid). Then the paths that are their own normal form are a repetition-free system of representatives of all 4-cells: `reps-cover`, `reps-apart`, `reps-nodup`.

**Computed (by `refl`):**

| Grid | V | V + R | V + inner law | T₁₂ |
|---|---|---|---|---|
| 1 × 2 | 2 | 1 | 2 | 1 |
| 2 × 1 (the strip) | 2 | 2 | 1 | 1 |
| 2 × 3 (49 raw paths) | 49 | 14 | 29 | 2 |

These agree with the Python checker as it stands after the 2026-11-20 fix of the inner-law bit. The 2 × 3 row takes about two minutes to check.

**Example (b) of spec §2.3** is checked as an equality statement (`ExampleB`). On the strip, the direct crossing u = W(a₁a₂, b) and the paste v of the two crossings are equal 4-cells in V + inner law and in T₁₂, and different in V and in V + R. The mirror statement for R on the 1 × 2 grid is `ExampleR`.

### 1.5 Without a length bound, and degree five on grids (`RuleFin.agda`, `KernelDec.agda`, `GridFive.agda`, `GridFiveExamples.agda`; 2026-11-21, ledger S3b, S3e)

**Why a second decision.** `Rule.Decide` needs `Graded`: a bound on the length of every path between two cells. Layers with loops have none. Examples: the loop H of V at degree 4 on Σ[2] ∨ Σ[2] ((K45): its powers are pairwise distinct), and the degree-5 loop on the 2 × 2 grid below.

- **`RuleFin.DecideFin.sc?`**: SC x z is decidable, for every z, given finite lists of cells and supports that contain x and supp x and are closed under steps. The search is breadth-first over states (cell, support accumulated so far). The only algebraic hypothesis is associativity of the union of supports. This is r10 Response 3's search, with the support filter of spec §2.3 folded into the state.
- **`KernelDec`**: `Kernel` with the grading parameter replaced by any decision of SC per layer. `Rule.Decide` (from a bound) and `RuleFin.DecideFin` both supply one. `Kernel` is now `KernelDec` at `Rule.Decide.sc?`, so its interface is unchanged and the toy instance (`KernelToy`) still checks; instances with loops use `KernelDec` directly.

**The 5-letters on suspended grids (`GridFive`).** On Σ(Σ[m] ∨ Σ[n]) the only proper 5-letter is the positional square I₂(A, B) of two positive 4-cells on consecutive 3-intervals, from (u₀B)(Av₁) to (Av₀)(u₁B). This is a paper argument, not derived from raw syntax: r10 Response 1 (the paragraph on the suspended strip, around its line 490) and r9 Response 2 ("5- and 6-cells"). Every positive 4-cell uses both short spans, so no cut-1 variation or join has an active partner. A suspension has one outer span, so there is no cut-0 operation. The diagram has no 5-globe. Cut-3 squares need 5-cell inputs. And r10 Response 3 says the switches add no letter above degree four.
- **Raw letters** (`Sq`): swap adjacent edges e′ ; e into e ; e′ when e's window lies wholly left of e′'s. A letter out of a 4-cell applies to any representative of its class and lands in the class of the result.
- **Composite operands.** A square with composite operands has the same endpoints as the paste of atomic squares that moves A's edges one by one before B's. So atomic squares give the same 5-reachability. This is argued, not checked in Agda. The all-degree presentation response (`conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md` §5) gives the explicit atomic witness. It also shows that a composite-operand square is a *distinct letter* (grade 1 against grade 2 for the paste), so the reduction holds for reachability only, which is all SC reads. That response works on Σ[m] ∨ Σ[n], where wider grids also have N_L, N_R (from 3 × 3) and h₁ (from 4 × 4) at degree 5. The alphabet here, on Σ(Σ[m] ∨ Σ[n]), is still the r10 Response 1 argument.
- **Supports.** Under the S1 reading SC asks for full support of π(c). π kills every interchanger along a k-cell with k ≥ 1, so every cell and letter here maps to an identity on the composite of all a- and b-cells, which has full Gray support. The layer therefore has every support full, and SC between 4-cells is exactly 5-reachability.

**Checked, for every m, n and every setting:**
- `reach5?`: 5-reachability `_⇛_` (the closure of switch equality and typed squares) is decidable, by breadth-first search on the valid raw paths of one charge.
- `layer`: the 4-cells in normal form, with the squares as letters, form a `Layer`.
- `path→⇛`, `⇛→path`, `sc→⇛`, `⇛→sc`: paths of letters in the layer are exactly 5-reachability, and SC is exactly 5-reachability.
- `sc?`: SC on the layer is decidable, through `RuleFin`.

**Computed (`GridFiveExamples`, about 40 s):**
- **Example (b)** on the strip, for u = W(a₁a₂, b) and v the paste of the two crossings:
  - The strip has no 5-letter at all, since every edge moves the single b.
  - In V and in V + R, SC fails from u to v and from v to u (`noSC-V-uv`, `noSC-V-vu`, `noSC-R-uv`, `noSC-R-vu`).
  - In V + inner law and in T₁₂, u and v are the same cell and SC holds both ways.
  - `sc?` returns false, false, true, true in the four settings.
- **The 2 × 2 grid.** Let X = χ(b₂a₁) χ(b₂a₂) χ(b₁a₁) χ(b₁a₂) and Y = χ(b₂a₁) χ(b₁a₁) χ(b₂a₂) χ(b₁a₂). The positional square of χ(b₁a₁) and χ(b₂a₂) goes X ⇛ Y.
  - In V it is directed: X ≠ Y, SC holds from X to Y and fails from Y to X.
  - In T₁₂, X = Y, since they are the two split orders of the full crossing. So the square is a letter from the single 4-cell to itself (`loop-T`), the suspension of H. A Python run of the same model finds self-loops only with both switches on: 1 on 2 × 2, 1 on 2 × 3, 9 on 3 × 3. This loop is why `RuleFin` is needed. It is a whiskered square (the suspension of H) that is a 5-loop: the cut-3 whiskering [χ(b₂a₁) | I₂(χ(b₁a₁), χ(b₂a₂)) | χ(b₁a₂)] of a bare square that is directed in every setting. It is not a (K49) four-input rectangle, since no temporal cut of b₁b₂a₁a₂ separates the two active inputs (ledger S14, settled by DSGN).

### 1.6 The grid in raw T-syntax (`GridLink.agda`, `GridSep.agda`; 2026-11-21, ledger S3c)

`GridLink` translates grid paths into raw terms of the theory T of `Join/SepAlgebra.agda` and proves that equal grid paths have equal translations. `GridSep` proves the converse, so on valid paths Grid's equality is exactly T-equality of the translations (`GridSep.Converse.link-iff`).

- **The signature.** The suspended grid has 2-cells u₀ … u_m and v₀ … v_n and 3-cells aᵢ : uᵢ ⇛ uᵢ₊₁ and bⱼ : vⱼ ⇛ vⱼ₊₁. A word read from stage (i, j) is the 3-composite whose a-letter is `wr aᵢ vⱼ` and whose b-letter is `wl uᵢ bⱼ` (`w3`).
- **The translation.** A block crossing ⟨k, p, q⟩ at word w becomes `ctx P (ι F G) Q`. Here P is the first k letters, F and G are the a-run and the b-run as raw composites of generators, and Q is the rest (`trE`). A path becomes the composite of its edges' translations, ending in an identity (`tr`). Every translation is a pure-ι 4-term (`tr-inner`).
- **The relation ≈S.** It contains every equation of T except the raw support equations, together with the switched laws `SwitchLaws.Law sw`, closed under composition and context. The support equations are dropped because they identify parallel paths with the same edge set. V and the theory P of (K45) do not have them.
- **What is proved.**
  - `flat-≈3`: a normalizer for 3-terms built from ⨾, identities and 2-whiskering. Two such terms with the same nonempty list of whiskered letters are ≈3-equal.
  - `cross-sound` and `cross-complete`: the shape of a block crossing.
  - `core-left` and `core-right`: one left (right) split of a block crossing is an instance of `splitL` (`splitR`) up to T's structural equations.
  - `tr-step`: a split anywhere in a path that runs.
  - `Link.link`: if `sw ⊢ p ≈ q` in `Grid.OnGrid m n` (typed split steps between valid paths), then `sw ⊢ tr start p ≈S tr start q`.
- **The converse (`GridSep`).** It uses a model of T that reads a 3-term as its word of letters (junk when it has a χ with two non-identity arguments) and a 4-term as a raw path or junk. ι(F, G) becomes the block crossing ⟨0, |G| − 1, |F| − 1⟩ when F is all a's and G all b's, and the empty path when either side is empty. r and t become empty paths or junk, and ctx shifts by the length of its left whisker. Paths are compared up to Grid's split steps without the validity side condition.
  - `sem3-≈` and `sem-≈`: every equation of T in dimensions 3 and 4 holds on the nose, except the support equations.
  - `sem-law`: each switched law holds up to one split step.
  - `sem-tr`: the translation of a running path evaluates to that path.
  - `split-run`, `≈U→≈`: split steps keep a path running from the same word to the same word, in both directions. So the untyped split class of a valid path stays among valid paths and is Grid's typed equality.
  - `Converse.converse`: if p and q are valid and `sw ⊢ tr start p ≈S tr start q`, then `sw ⊢ p ≈ q`. So the raw presentation ≈S adds no equation on suspended grids beyond the splits; that V + S adds none follows under the by-inspection identification of ≈S with V + S (§2 item 2). In particular ≈S is not trivial there, although raw ≈ identifies all identity 4-terms (ι(id3 u, G) ≈ id4 F for every F).

### 1.7 Normal forms for any finite presentation (`Present.agda`, `GridPresent.agda`; 2026-11-22, ledger S3a, S20 (iii))

r10 Response 3 builds every layer of F_{V+S}(Γ) the same way: list the finitely many raw words over a value with fixed faces and weight, join two words when one rewrites to the other by one equation, and take the first word of each connected component. `Present` proves that construction correct once, for any carrier, so each degree only has to supply its presentation.

- **Input (`Presentation A`).** Raw words A with decidable equality, a one-step relation `Step`, a neighbour list `nb` that is sound and complete for steps in both directions, and a finite universe `U x` that contains x, is closed under steps, and is unchanged along a step (it depends only on conserved data such as faces and weight).
- **What is proved.** ≈, the equivalence generated by `Step`, is decidable (`eq?`, by search in `U x`). `nf x`, the first word of `U x` connected to x, satisfies `nf-≈`, `nf-cong`, `nf-complete` and `nf-idem`, so normal forms are exactly the classes. `Cell` is the type of normal forms, with decidable equality and `cellOf` a bijection with classes.
- **Comparison maps (`Compare`, `Compose`).** For a second presentation on the same words whose steps include the first's (a richer setting S ⊆ S′), `compare = nf′ ∘ nf` equals nf′, so it is well defined on classes, and successive comparisons compose.
- **Layers (`layerOf`).** Given letters on raw words with sources, targets and supports, it builds the `Rule.Layer` whose cells are the normal forms, ready for `RuleFin` and `KernelDec`. `LayerData` requires the outgoing letters and the support of a word to be invariant under ≈ (`out₀-cong`, `supp₀-cong`), so `layer-out` and `layer-supp` show that the layer's data at `cellOf x` is the raw data at x for every word x, not only at the representative.
- **The grid as an instance (`GridPresent`).** The degree-4 grid layer of §1.4 is a `Presentation` on valid raw paths in every setting, and the generic ≈ is exactly Grid's typed equality (`equiv-to`, `equiv-from`). So Grid's equality is the generic one, and `nf-agree` shows the generic normal form picks the same representative as Grid's own `nf`.

What this leaves for S3a is the input in every degree: the raw T₁₂ syntax, B's defining pairs, the guarded equations, and their finite grounding (that each `U x` is finite and closed). Once those give a `Presentation` and letters per degree, `layerOf`, `RuleFin` and `KernelDec` give the kernel checker, but three obligations remain per degree:

- (a) The ≈-invariance of `out₀` and `supp₀`, now fields of `LayerData` (2026-11-22), must be proved for each degree's letters. If a degree names letters by position in the word, equal lists may be too strong; equality up to ∈-equivalence would still suffice for `Rule`'s SC, and the field can be weakened then.
- (b) `RuleFin` still needs finite universes of cells and supports, closed under the letters one dimension up and under accumulating supports. These are still per degree.
- (b′) `Present`'s universe `U` (finiteness of each ≈-class) is discharged generically by `WordPresent` (2026-11-22). Over a finite alphabet with positive letter weights, a weight-preserving one-step relation gives a `Presentation` whose `U x` is the finite list of words of x's weight. Each degree still supplies its finite alphabet of contextual letters, the weights, and the steps.
- (c) The presentation must actually be F_{V+S} in that degree. For the grid this is still by inspection (§2 item 2).

### 1.8 The raw signature of P through degree four, on any pasting diagram (`SigP.agda`; 2026-11-22, ledger S3a)

The first piece of S3a's raw syntax that is not specific to grids. `scripts/e6/reachability_theory.py` states the support-free presentation P of (K45) as operations with guards and boundaries, equation schemas, and the directed 5-cell schemas. `scripts/e6/interchange_free.py` grounds that presentation on any finite pasting tree. `SigP` transcribes it as data.

- **Terms.** Variables and operations are untyped (`Tm`), with dimensions computed (`dim`). Typing conditions are guards, that is, equations between faces (`adjacent`), because the theory is essentially algebraic. The helpers `paste`, `face`, `ctx` and `vertical`, and the `Block` machinery for outer spans with stationary 1-whiskers, follow the Python.
- **Content.**
  - `sesquiOps n` and `sesqui n` give the sesquicategory structure in dimension n: faces, units, composition, the left and right actions of k-cells for k < n, and their laws. They are defined for every n ≥ 1. The Python stops at 4, and nothing in the schemas depends on that.
  - `compOps` and `comparisons` give χ, r, t, ι and h, with their boundaries, degeneracies and whiskering laws.
  - `outerEqs` gives (7a)–(21) and the binary join factorization.
  - `rules` gives W, δ, N_L, N_R, U_r and U_t.
- **Checked against the Python.** `scripts/sigp_check/check.sh` compiles a small dump harness. The harness is outside the `--safe` library, because it needs a GHC binding to print. The script compares the dump with the Python's output line by line. All 165 operations, equations and rules agree exactly, including the s_n and t_n entries, whose unstated boundaries both sides print as `?`. The check covers dimensions up to 4. `sesqui n` and `sesquiOps n` for n > 4 are the same schemas extended past the Python's bound, unchecked there.
- **The free algebra, as a specification (`FreeP.agda`).** The free algebra of a presentation in this format on a set of generators is given by two mutually inductive judgments on raw terms. `Typed x` says x is a defined cell: an operation applies when its arguments are typed with the declared dimensions and its guards are derivable. `x ≐ y` is the least congruence containing every instance of an equation schema whose guards hold, the boundary of every operation, and the generators' faces. It is parametric in the operations, schemas and generators. `FreeP gens` is P through degree four, and `Example` checks a composite and its source on a two-arrow diagram. `Models` defines a (partial) model of the judgments, and `Soundness` proves that every typed term is defined in a model and every derivable equality holds there. So a model that separates two terms shows they are distinct cells (`separate`). This is how a computed table of classes will be shown complete: a table closed under the operations and satisfying the schemas is such a model.
- **Points the next proofs must handle** (review of #436):
  1. Consistency witness: **done 2026-11-23** (`FreeP0.agda`). The model of 0-boundaries reads a term as the pair of names of its 0-source and 0-target. It is a `Model` of P on any generator list whose faces match (`GenCheck.okGen`). Each operation boundary and each schema is checked once, symbolically, up to the face equalities its guards and 0-dimensional variables impose. All of P through degree four passes by computation (`opsP-ok`, `eqsP-ok`). So FreeP separates cells with different 0-boundaries: on a → b → c, a ≐ c and f ≐ g both fail (`Example0`). It says nothing about cells with the same 0-boundary. The Gray model (Route step 1 below) separates those.
  2. `Typed` and `≐` are not tied together. `≐-s` and `≐-t` accept any n, so sF 7 f ≐ sF 7 f is derivable, and `Typed` is not shown to be closed under `≐`. Theorems about the free algebra must be stated over typed terms.
  3. `gens` has no well-formedness condition. Nothing requires `gsrc` and `gtgt` to name generators of the right dimension, or to be globular. A predicate for a generator list coming from a pasting tree is needed.
- **Not yet done.**
  - A computation of `FreeP` on a pasting tree, proved sound and complete for `Typed` and `≐`: ground the operations dimension by dimension on cells already quotiented, and take the congruence, as `interchange_free.py` does.
  - Its normal forms through `Present`.
  - The proof that it agrees with (K45) and with `Grid` on suspended grids.
  - The T₁₂ extensions of (K47) above degree four.
- **Route (2026-11-23).** Copying `interchange_free.py`'s table completion into Agda and checking it by normalization does not scale. A degree-3 table on a small tree already has hundreds of classes, and checking every schema instance over every tuple of classes is far beyond what Agda's normalizer can do. The plan instead proves the two directions structurally:
  1. **Distinctness, by a Gray model: done 2026-11-23** (`SuppAlg.agda`, `GrayTab.agda`, `FreeGray.agda`).
     - **The reading.** A term is read as its Gray table: its 0-source and 0-target, the supports of its i-faces for 1 ≤ i < n, and its top support. Supports are sets of tuples as in `Gray/Support.agda`, compared up to membership. A generator's top support is the one-letter tuple of its name.
     - **The operations.**
       - comp_n: the concatenation product of the tops for n = 1, their union for n ≥ 2.
       - A whisker by a 1-cell multiplies every level by the 1-cell's top. A whisker by a k-cell, k ≥ 2, adds the k-cell's top at level k only.
       - id: top is the unit tuple on a 0-cell, empty above.
       - χ, r and t: top x · top y.
       - h: top x · (2-target of y). The join factorization forces this, and so do both degeneracies.
       - ι: empty, since it is strict in the Gray image.
       - That these tables are the requirement-4 Gray image π is argued, not proved. The Agda shows only that they form a model, and every separation it gives stands either way.
       - The lower levels of a comparison are those of its two boundary terms (`SigP.compBounds`), read the same way.
     - **The model.** `FreeP.Models` now takes a setoid (`_≈_`, lifted to partial values). `FreeP0` uses `≡`. `ModelG` is a `Model` of P on any generator list whose faces are globular in this reading (`GenCheck.okGen`, decided).
     - **The check.** Each operation boundary and each schema is checked once, symbolically. A schema variable is read as a table of letters. Guards give object equalities, decided by connectivity as in `FreeP0`. They also give support equalities: one with a single letter on one side becomes a rewrite, and rewriting is sound because it is an interpretation (`SuppAlg.Rewrite`). The two sides must then agree as sets of words at every level. The reading commutes with interpreting the letters (`GrayTab.ev-hom`), so one check covers every instance.
     - **Result.** All of P through degree four passes by computation (`opsP-ok`, `eqsP-ok`, about a minute). A swapped χ is refused (`χ-swap`). The Python prototype (`scripts/sigp_check/gray_proto.py`, same 166 checks) caught every deliberately wrong formula tried (h with the 2-source, ι as a product, k = 1 whiskers as unions).
     - **Example.** On a ⇉ b ⇉ c with α : f ⇒ f′ and β : g ⇒ g′ (`ExampleG`), the two whiskered composites (α g)(f′ β) and (f β)(α g′) are both typed (`left-typed`, `right-typed`) and are distinct cells (`left≠right`), although they have the same 0-boundary. FreeP0 could not separate them.
     - **Not yet proved.** That this model separates *every* pair of distinct cells through degree three. That is (K45)'s exactness, and it needs step 2.
  2. **Identification, by normal forms.** Show that every typed term through degree three is ≐-equal to a Gray normal form. This is the exactness half of (K45), and it is where most of the proof lies. **Degrees 0 and 1 done (2026-12-14, §1.9).**
  3. **Degree four.** Over each Gray value, the 4-cells of P are the finite comparison fibre of (K65). Its presentation goes through `Present` and `WordPresent`, with letters read from `SigP`'s ι, r, t and h. `Grid` is the case of suspended grids.
  4. **Above degree four** (ledger S25, verified 2026-11-23). A cell is a typed list of transport-normalized whole records with a Boolean two-neighbour filter (no native fork at a junction), computed by the interval formula of `conjectures/answered/directed-interchange-closed-form-above-four-2026-11-23.md`. The Agda work is the record type, the two fork tables, transport normalization, and confluence from same-axis gluing (formula (1)) and the mixed-overlap exclusion. The d = 5 end-piece lemma can enter as a decided finite check.

### 1.9 Exactness in degrees 0 and 1 (`Exact1.agda`, `Exact1Gray.agda`; 2026-12-14, ledger S3a, Route step 2 base case)

The cells of FreeP of dimension 0 and 1, on any generator list that is well formed, has unique names and Gray-globular faces, are exactly the generators and the paths.

- **Statement.** Fix a generator list `gens` that is well formed (`WF`: every face of an (n+1)-generator names an n-generator; decided by `wf?`, `wf-sound`). Then:
  - `cell0`: every typed 0-cell is ≐ to `v 0 a` for a 0-generator a.
  - `cell1`: every typed 1-cell is ≐ to `reify a fs`, the right-nested composite of a valid path a = s(f₁), t(fᵢ) = s(fᵢ₊₁), or the identity `idT 0 (v 0 a)` when the path is empty.
  - `path-inj` (`Exact1Gray`): two valid paths with ≐ composites have the same start and the same list of generators.
  - `dec1` (`Exact1Gray`): ≐ is decidable on typed 1-cells.
  The distinctness half uses FreeGray's Gray model, so it needs FreeGray's hypotheses on `gens` (`GenCheck.okGen`, decided) and that each generator is the first one with its name (`uniq`). The completeness half takes one more parameter, `sep0` (0-generators with ≐ names are equal), which `Exact1Gray.Discharge` derives from the same model.
- **Proof.** Induction on `Typed` with an invariant NF: a 0-cell is ≐ to a 0-generator, a 1-cell is ≐ to a valid path, and a cell of dimension n ≥ 2 has both (n−1)-faces satisfying NF. Generators use `WF`; faces are immediate. For operations (`allNF`), every one of P's 25 operations through degree four is shown to preserve NF, by one clause each in opsP's order:
  - id0 and comp1: paths compose by concatenation (`concat`, from the associativity and unit schemas), with matching ends by `sep0`;
  - the other 18 sesquicategory operations: their boundaries are whiskerings or composites one dimension down (`viaBnd`), and the target side's guard comes from the globularity schemas;
  - χ: its boundaries are 2-cell composites of whiskerings, whose middle guard holds by the whiskerings' boundaries (both sides are ≐ to the same 1-cell composite);
  - r, t, ι, h: their boundaries are composites of 3-cells. Typing those composites needs equalities of 2-cells, which are derived from the operations' boundaries (≐-src, ≐-tgt), globularity of degree 2 and 3, and congruence of comp1, comp2 and the 1-whiskerings. About ten such equalities per operation; h is the longest.
- **Example** (`Exact1Gray.ExampleE1`): on a ⇉ b → c with α : f ⇒ f′, all hypotheses hold by computation and f·g and f′·g are distinct 1-cells.
- **Nit.** `uniq` (each generator is the first with its name) is checked by hand in the example; `wf?` and `okGen` are Boolean deciders.
- **Not covered.** Degrees 2 and 3 (the rest of Route step 2). The degree-1 invariant is the base of that induction: the degree-2 normal forms (lists of whiskered generators) will need the same per-operation clauses one dimension up, and the 2-cell equalities proved here for r, t, ι, h are instances of what degree 2 must decide in general.

### 1.10 Chain-table models and the plan for the all-degree presentation (`FreeChain.agda`, `FreeChainP4.agda`, `Surface/FreeChainSep.agda`; 2026-12-14, ledger S50 (b), (d), (d′))

**Done.** A Steiner-ν-style chain-table reading of FreeAll terms is a model of `presS` (sesqui operations and equations, every degree) and of `presP4ω` (comparison layer included). It reads every comparison operation strictly, as the identity on the composite of its operands along its cut. The degree-≤4 schemas are verified by a symbolic bag-of-atoms evaluator that is proved sound (`FreeChainP4.sound-sch`) and run by computation. On every variable context, distinct generators are never ≐, and no generator of dimension d is ≐ an identity idT k c with k < d.

**Degree five, checked 2026-12-14 (scratch run, not committed).** The six directed 5-cell schemas of `SigP.rules` (W, δ, N_L, N_R, U_r, U_t) also have equal source and target tables in the strict chain model. So the strict reading extends to them as identities, as requirement 4 predicts (every comparison becomes an identity in ν).

**Step 1 done (2026-12-14).** SigP's `Tm` (and FreeAll's `FTm`) has a general tagged constructor `opT : Tag → Tm → Tm → Tm`, alongside the degree-≤4 `cmp`. A tag carries the base degree and cut of its operation (`tagBase`, `tagCut`); the result has dimension `suc (tagBase t)`. The tags are the five degree-5 rule operations W, N_L, N_R, U_r, U_t (step 2 adds h₁) (`wT nLT nRT urT utT`, base 4) and the top-cut elementary square `sqT m` on two m-cells, for every m (in presP5ω, m ≥ 2), with cut m − 2 (`sqT 4` is δ, so `ruleOps` skips δ). `SigP.ruleOps` turns each schema of `rules` but δ into an operation: its two variables are the arguments, its lhs is the source, its rhs the target, and its guards are kept. `SigP.squareOp m` is the square with guard `adjacent F G (m − 2)` and boundaries `sqSrcT m F G = comp m (lft (m−1) m (src F) G) (rgt (m−1) m F (tgt G))` and `sqTgtT` (the other order), literally GrayHom's `sqSrc`/`sqTgt`. `FreeAll.presP5ω` is presP4ω plus the five rule operations and `IsSquare` (all `squareOp (k + 2)`); no equations are added yet. In the chain model every tagged operation is read strictly, as the identity on the composite along its cut. The five rule operations' boundaries pass the symbolic check (`FreeChainP4.ops5-ok`). For the squares there is one lemma for all degrees (`FreeChain.sq-src`, `sq-tgt`): both boundary composites evaluate to `cut m (along (m−2) F G)` for arbitrary tables, no adjacency needed. So `ChainP5.chainModelP5` is a model of presP5ω, and `ChainP5.chainModelSq` is a model of `InnerTrivial.trivialize presP5ω IsSquare` (every square equal to the identity on its source). `FreeChainSep` gives generator separation in both (`P5`, `Sq`; on Γ₀, f ≠ id). `Uniform/GraySquares.agda` gives the faithful `GrayHom.SquareOps` instance the PW-adjacent thread asked for (every field by refl) and applies `GrayHom.HomStrict`: the top-cut interchange law holds in every degree ≥ 3 in every model of the squares-trivialized theory, including the nondegenerate chain model. In the degree-≤4 models of P (`FreeP0`, `GrayTab`/`FreeGray`; the Gray one replaced in step 2 by `tgAll`, FreeP0 keeps its placeholder) the new constructor gets placeholder readings: lower/upper 0-boundary by its cut, and the identity table of dimension `suc (tagBase t)` on its first argument. These readings make no claim, because P never contains `opT`. All dependent modules re-check. The constructor is binary. Step 3's rectangles (four places, squares at lower cuts) and bridges with stored operand lists will need an n-ary form of the tag constructor, which will extend `opT` (and eventually absorb `cmp`) without changing these results.

**Step 2 done (2026-12-14).** *Comparison with the papers.* The rank-5 head table for two-chain grids in [Researcher Response 1](conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md#researcher-response-1) §5 has δ at cut 2 and N_L, N_R, **h₁** at cut 1. `SigP.rules` (and `scripts/e6/reachability_theory.py`, from which it was transcribed) has W, δ, N_L, N_R, U_r, U_t but **no h₁**. W, U_r, U_t are cut-0 heads, which do not occur on two-chain grids (§5: no proper input of hom rank two at cut 0), so their absence from the table is consistent. h₁ is the shifted join, already present as `shifted_join` in `scripts/e6/response12_degree_five.py` and as "shifted joins" in `uniform-marks.md` §8.6, but absent from SigP. The same Python file also has the degree-5 seed schemas H_L, H_R, K, J (paper §1), which SigP still lacks, so `ruleOps` is not yet the full degree-5 head set. h₁(X, Y) takes 4-cells X : F → F′ and Y : G → G′ with F, G composable along their 1-boundary (like ι(F, G)). Its faces are YF ; ι(F, G′) ; XG′ and GX ; YF′ ; ι(F′, G′), both from (uG)(Fv′) to (F′v)(u′G′). It is added as `SigP.h1Op` (tag `h1T`, cut 1) and joins `ruleOps` (now six operations), so it is in presP5ω. In terms of reachability, h₁'s source should reach its target by N_L(X, G′) followed by a δ that exchanges uY and Xv′ (argued here, not checked). As a letter it is distinct (charge 2, and the top list is free, per §5). *Models.* The strict chain model passes with h₁ (`FreeChainP4.ops5-ok`, `ruleOps-six`). The Gray model reads tagged operations for real now (`GrayTab.tgAll`, replacing the placeholder). Its levels below the top come from the boundary terms of `SigP.tagOp t`. Its top is the Gray tensor of the arguments at cut 0 (as for χ, r, t) and empty at a positive cut (as for ι). The top is a choice that no check tests, because no boundary or equation reads it. The six degree-5 operations and the top-cut squares in degrees 2 to 6 pass FreeGray's symbolic check (`FreeGray.ops5-ok`, by computation). That check says the two boundary terms of each are parallel in the Gray reading under its guards. So P plus these operations has a Gray model on every generator list with globular faces (`FreeGray.ModelG5`). The check is not vacuous: h₁'s boundary terms with a wrong last target step are not parallel (`h1-bad`), and breaking `SigP.h1Op` itself makes `ops5-ok` fail in both models. The checks test outer parallelism of the two boundary terms, not their internal composability; that h₁'s faces compose was checked by hand against the paper and the Python. Not done: squares in every degree in the Gray model (only degrees 2 to 6, by computation); a Gray separation of 5-cells.

**Degree-5 seeds added (2026-12-15).** The variation seeds H_L, H_R, K, J of `scripts/e6/response12_degree_five.py` (directed 5-boundaries of researcher Responses 8–12; the seeds of the answered presentation file §1) are transcribed term by term into `SigP.seedOps`. They are tags `hLT hRT kseedT jT`, all at cut 0, and each inserts one 4-cell variable into the histories S, V0, U0 of a binary join (`variation`). `ruleOps` now has ten operations (`FreeChainP4.ruleOps-ten`). All ten pass the strict chain model's symbolic check (`ops5-ok`) and FreeGray's Gray check (`FreeGray.ops5-ok`, inside `ModelG5`). As for h₁, these checks test outer parallelism of the two boundary terms, not their internal composability. Mutation tests by the honesty reviewer show how weak they are on their own: a wrong whisker, plus in place of minus, or a whole missing middle factor still passes, because such changes keep the outer faces of a vertical composite. Faithfulness is pinned down instead by `Uniform/SeedCheck.agda`, generated by `scripts/e6/seed_check_gen.py`: the Python terms of h₁ (`_shifted_join`), H_L, H_R, K, J, translated to SigP, equal `SigP.h1Op` and `SigP.seedOps` by refl (arguments, guards, source, target). Writing that check exposed that the step-2 `h1Op` differed syntactically from `_shifted_join` in its whisker faces (t G versus t G′ for v′, and t F versus t F′ for u′; equal cells by globularity); `h1Op` is now the Python's term. Whether `ruleOps` plus the squares is the full set of degree-5 operations of V is not settled here. The Python files are the repository's degree-5 record. The uniform raise of step 3 is what is meant to generate the complete family.

**Squares in every degree in the Gray reading (2026-12-15).** `Uniform/GraySquareAll.agda` proves, for every m ≥ 3, the Gray boundary conditions of the top-cut square `squareOp m`, which FreeGray checks by computation only for m = 2 to 6. For arbitrary tables X, Y, the source and target faces of the square's Gray table are exactly the tables of its two boundary composites (`sq-s`, `sq-t`); no adjacency hypothesis is needed, as in the strict chain model (`FreeChain.sq-src`). At level k = m − 2, both boundary composites have t-support `t X k ++ t Y k` and s-support `s X k ++ s Y k` (this parallelism is the real content; the remaining levels follow from how `opSh` is built). The lemmas also allow a ModelG for any finite list of squares without computation. Lifted to terms and to every FreeP substitution (`square-src-sub`, `square-tgt-sub`), this is exactly the `sat-src`/`sat-tgt` obligation of `squareOp m` in the Gray reading. Not done: a single model containing every square. FreeP's models take a finite list of operations, and a Gray model of FreeAll's presP5ω (an infinite family) would need FreeGray's reading ported to FreeAll's syntax; these lemmas are what it would use for the squares.

**Step 3, first part: the unary recursion reproduces the degree-4 and degree-5 unary heads (2026-12-15).** `Uniform/UnaryRaise.agda` encodes the unary recursion of the answered presentation file §1 (second bullet). A stage is a principal E(x) : L(x) → T(x) given as functions of the moving input, with one pure occurrence of x and every other use of x an absolute face. Left variation by z : x⁻ → x⁺ gives E(x⁻)·T[z] → L[z]·E(x⁺); right variation swaps the two faces. Fixed flanks are lifted by identities through SigP's `paste`. Starting from SigP's own χ and ι (each checked equal to compOps, and ι to `sqSrcT 3`/`sqTgtT 3`), one variation gives exactly SigP's r and t, and two give U_r and U_t; one variation of ι gives N_L and N_R. Every check is `refl` on terms modulo the globular normalization of iterated faces (`nf`, which only rewrites the inner steps of a face chain to s). The comparison is of boundaries; the new heads are labels, except that r's head enters U_r's boundary. Only the sources of U_r, U_t, N_L, N_R need `nf` (e.g. `tF 3 (tF 4 X)` against SigP's `tF 3 (sF 4 X)`); the rest are raw equalities. The honesty reviewer's mutation tests (wrong variation side, swapped faces, wrong fixed variable, wrong head or index) all break a check, and the absolute faces are needed (relative `src x` breaks N_R). So the degree-5 rule operations N_L, N_R, U_r, U_t of `SigP.rules` and `reachability_theory.py` are exactly the paper's unary recursion, with the paper's left/right face conventions. Not yet done: tags for the unary family in every degree and cut (so that it becomes part of the presentation), its boundary typing in every degree, and the two-variable raise (signed rows, contexts C_a^i, bridges).

**Step 3, the unary family as operations (2026-12-15).** SigP now has the unary family in every cut and degree: `Stage`, `leftV`, `rightV` (moved from UnaryRaise), `sqStage side k` (the top-cut square at cut k on (k+2)-cells as a stage, with head `sqT (k+2)`), `varStage side k n` (n variations), and the tag `varT side k n` with `tagOp (varT side k n) = varOp side k n` (moving input of dimension k+2+n, fixed input k+2, guard `adjacent _ _ k`, cut k). Its cut-1 first variations are N_L and N_R by refl modulo `nf`, after renaming ι's comparison tag to the cut-1 square `sqT 3` (the family's head at every cut is the square tag). Both models pass on every instance with cut 0–2 and 1–3 variations, up to degree 8 (`Uniform/UnaryRaiseModels.agda`, by computation; outer parallelism only, as for `ops5-ok`). Two limits of the checkers came up and are fixed. (1) FreeChainP4's symbolic check was capped at dimension 4 (`bnd M4`): it is now `schOKM M`, proved sound for every bound (`sound-schM`), and `schOK = schOKM 4` as before. (2) GrayTab's `tgAll` read the tags inside a tagged operation's boundary as placeholders (`tgNone`), so every operation whose boundary contains a tag failed the Gray check. The reading now recurses with fuel (`tgF n`, `tgAll t = tgF (suc (tagBase t)) t`). Along the unary family the fuel drops by one per variation, so each predecessor in the chain is read exactly as `tgAll` reads it (lower-index tags and the base square sit at shallow depth and get more fuel than `tgAll` gives them, which does not change their reading on these instances; that extra fuel never changes a reading is not proved in Agda); for boundaries without tags (all earlier operations) nothing changes, and `tgF-cong`/`tgF-hom` replace the old proofs. Not done: the family's boundary typing in every degree (the checks are by computation, per instance) and adding the family to `presP5ω`.

**Step 3, the unary family in every degree in the strict chain model (2026-12-15).** `Uniform/UnaryRaiseChain.agda` proves, for every cut k, every number of variations n and both sides, that both boundary terms of `varOp side k n` evaluate to the composite `cut (k+2+n) (along k X G)` (resp. `along k F Y`), for any valuation whose moving and fixed arguments are cells of their dimensions (`varL-src`/`varL-tgt`, `varR-src`/`varR-tgt`). The faces of the head do the same (`varL-sat-src`/`-tgt`, `varR-sat-src`/`-tgt`), so these are exactly the operation's boundary conditions in the strict reading, in every degree and not only for the instances that `UnaryRaiseModels` computes. The proof has three parts. The first is two flank lemmas on tables: if B agrees with A below level d and on one side at level d, and vanishes above d, then composing it with A along d on that side gives A back. The second is the base square for any moving dimension D ≥ k+2. The third is induction on n, generalised to any moving dimension D at least the stage's own. No adjacency hypothesis is needed. `Uniform/UnaryRaisePres.agda` defines `presUω` = presP5ω plus every variation `varOp side k (n+1)` (`IsVar`), with the chain tables as a FreeAll model (`chainModelU`) and `sound≗U`: ≐ in F_presUω(Γ) implies equal chain tables. Not done: the Gray reading of the family in every degree (only by computation through degree 8), and the two-variable raise.

**Plan for S50 (b) (the full V + S presentation in all degrees, owner FIMG).**
1. *Signature.* SigP's `Tm` and FreeAll's `FTm` carry only the five binary comparison tags of degree ≤ 4 (`cmp : CmpOp → Tm → Tm → Tm`). The all-degree signature of [Researcher Response 1](conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md#researcher-response-1) §1 needs tags indexed by degree, cut and bidegree. These are principals E_pq, seeds h, H_L, H_R, K, J, G, H, raising bridges b_a^ε, unaries and the placed rectangles (four places). Its letters also carry pads (l_i, r_i). The most general form is a tag type with an arity and a typing function (source and target as schema terms in the arguments), generated by induction on degree. Replacing `cmp` with `op : Tag → List Tm → Tm` touches SigP, FreeAll, FreeP0, GrayTab, FreeGray, Exact1 and FreeChain. Every existing degree-≤4 result is to be kept as the image of the old `cmp` tags.
2. *Degree 5 first.* Instantiate the tag type with `rules` as 5-cell operations. Extend the strict chain model, which is already checked above, and the Gray model, then compare with r10 Response 1 and r9 Response 2 (on wide grids degree 5 also has N_L, N_R and h₁ besides δ).
3. *The uniform raise.* Encode the raising recursion (signed rows r_a^ε, contexts C_a^i, bridges) as a function from (p, q, cut) to the boundary terms, with the typing induction of §1 as an Agda proof.
4. *Equations and guards* (§2): B's structural rules, the unary subdivisions and transports, the declared unit values, the switch laws R and inner law, and V's guard table in its unit-specialization form, which (K58) shows is equivalent on free objects.
5. *Marks.* Per-object `lsplit`/`rsplit` (`design-decisions.md` §1.8; `Uniform/ObjectMarks.agda`) as a predicate on the context that selects which switch equations apply at each crossing. Contexts in FreeAll then carry marks.
6. *Models.* The strict chain model for every step, which gives S50 (d′) for V + S. The forcedness half of S50 (c) comes after step 4: on linear Δ, F_{V+S}(Δ) ≅ ν(λΔ) (Lemma 6.7).

## 2. What this does not check (the trust boundary)

1. **The free objects F_{V+S}(Γ) are not constructed in Agda in general.** `Kernel` is the kernel checker relative to the layers. That suitable layers exist for V + S in every dimension, with finite alphabets and grading bounds, is the paper result: r9 (K65) and r10 Response 3, verified at the argument level. Constructing them needs the raw syntax of the T₁₂ signature in every degree, B's defining pairs, and the guarded equations. Only degree four exists in Agda (`Join/SepAlgebra.agda`), and `Join/SwitchLaws.agda` notes that there is no raw 5-dimensional syntax.
2. **The grid model is a model by inspection.** That these words, edges and split equations are the degree-4 layer of F_{V+S} on a suspended grid is taken from r10 Response 3 and the checker it cites. Since 2026-11-21 the link to raw T-syntax is checked in both directions (§1.6): on valid paths, grid equality is exactly equality of raw T-translations under T without the support equations plus the switched laws. What stays by inspection is that this raw presentation (SepAlgebra's T, with the support equations dropped) is V + S on these diagrams, and the paper claims behind it. This is the grid case of the "Link A–B" of `joining-completion.md` §8.
3. **5-letters by inspection.** `GridFive` takes the degree-5 alphabet on suspended grids (positional squares only) from the paper argument of §1.5, and treats composite-operand squares through their atomic pastes. Neither is derived from raw syntax. *(Until 2026-11-21 there were no 5-letters at all, and example (b) was checked only as u ≠ v.)*
4. **Supports of V + S.** The fullness test is a parameter. How it reads for V + S is ledger S1. The spec's 2.1 takes supports in the expanded basis, but (K45)/(K50) say that basis is infinite on some pasting diagrams, so "supp(c) = all generators" needs a reading. The point has been passed to the S1 check.
5. **`Graded` fails on layers with loops** (ledger S14): the loop H of V at degree 4 on Γ_{2,2}, and the positional self-loop at degree 5 on the 2 × 2 grid in T₁₂. *Resolved 2026-11-21 (S3e):* `RuleFin` decides SC by search over (cell, accumulated support) pairs with no length bound, and `Kernel` now uses it in place of `Graded`.

## 3. Open items

- **S3a**: construct the layers of F_{V+S} in every degree in Agda and instantiate `Kernel`. This means formalizing the raw syntax of the T₁₂ signature, B and the guarded equations, then the (K65) rank normal forms and the switch extension of r10 Response 3. The normal-form construction itself is proved for any finite presentation (§1.7), so what remains is supplying the presentation in each degree.
- **S3b**: done (§1.5).
- **S3e**: done (§1.5, `RuleFin`, `KernelDec`). The (K49) question raised by the T₁₂ loop is settled in ledger S14: the loop is a whiskered square, not a (K49) rectangle.
- **S3c**: done (§1.6, `GridLink`, `GridSep`).
- **S3d**: fix the support reading. The S1 reviewer (2026-11-21, ledger PR #350) recommends this reading: SC_{V+S} holds iff some cell c : ⟦t⟧ → ⟦u⟧ (identity allowed) has full support after the requirement-4 projection to 𝔉(Γ), meaning every Gray tuple generator. `Rule` already covers it: take `Supp` to be supports in 𝔉(Γ), `supp` and `suppL` to be the projected supports, and `full` the Gray fullness test. The reviewer also says which lift interprets a coherence is open. Distinct V-cells can share a Gray image, as u and v of example (b) do. That choice stays a parameter of `Kernel` (⟦_⟧).

Owners are recorded in the ledger (S3).
