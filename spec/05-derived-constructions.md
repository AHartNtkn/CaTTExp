# Chapter 5. Derived constructions

This chapter adds **no rules**. Every construction here is an algorithm that takes kernel syntax (contexts, terms, substitutions) and produces kernel syntax, which the kernel then checks like any other input. The algorithms are the Gray tensor of contexts, cylinders, naturality cells and cones. All of them rest on one construction, **relative coherence** (§5.1), which supplies the cells that connect two terms with the same strict meaning.

Each section gives the algorithm's input, its output, the steps, a worked example, the semantics, and its status.

## 5.0 Which core the constructions are valid in

The algorithms build plain CaTT terms: their correctness proofs use the reference side condition of chapter 1 (equality in the free strict ω-category). How they transfer to the kernel:
- **Inside a single hom.** L restricted to one hom is plain CaTT (chapter 2, §2.2: the 𝔉 instance on a single hom is Finster–Mimram's rule). So every construction whose context lives inside one hom 𝒦(X, C) is valid verbatim. That covers the cases the notes use: elements and their cells live in 𝒦(⊤, C) by suspension.
- **Across objects.** A construction is valid verbatim exactly when every coherence it emits is accepted. Classify the emitted coherences by their pasting context Q (`notes/uniform-marks.md` §6):
  - **(H1) interchange-free.** At most one hom of Q has cells of hd ≥ 1, and that hom's diagram is a globe or a vertical chain of globes. Examples are chain contexts of 1-cells, whiskerings, vertical composites, and unitors and associators of 1-cells. **No marks.**
  - **(H2) interchange inside one hom.** No marks (E1).
  - **(H3) across objects.** `ps` on the later factor, or `inv` on a factor, of every mixed Gray cell the coherence inverts (top-only `ps`, ledger S47), plus E5's relative coherence lemma and the realization of its strict comparison cells as L⁺ terms, which hold given SSC (chapter 3, Theorem 3.5.2; ledger E5).
- **Native naturality needs no construction.** For a native lax transformation α in 𝒦(B, C) and any cell c of 𝒦(X, B), the naturality cell is the Gray cell G(c, α): one operation-case coherence, with no marks. §5.2 is needed only for transformations given as cylinder data.

| Construction | Marks needed |
|---|---|
| RC(1) | none |
| RC(n ≥ 2), inside one hom | none |
| RC(n ≥ 2), across objects | `ps`/`inv` on the inverted mixed cells + E5 |
| N, Y without objects, inside one hom | none |
| N with objects in Y (cylinder data) | `ps` on the squares (2-cells, so the same as `ps*`) + E5; native transformations: G(c, α), none |
| Explicit cylinders (5.3.1); specified cone (5.4.1) | none (contexts only) |
| M ⊗ Dⁿ templates (5.3.2) | as RC (inside one hom / across objects) |
| Cones over arbitrary Γ (5.4.2) | hd-0 boundaries: none; higher: as RC across objects |
| Canonical Gray terms (5.5) | none |

**Status.** The "none" entries are **proved** (H1 and H2 coherences, or contexts only). The others are proved given SSC (Theorem 3.5.2). The corresponding table for the studied uniform core, where (H2) and (H3) also need `ord` and fibre connectivity, is in `notes/archive/uniform-l-alternative.md`. **Source:** `notes/uniform-marks.md` §6.

## 5.1 Relative coherence (RC)

**Input.** A finite strong-Steiner context Γ (every pasting context, every Gray tensor and join of pasting contexts, and every cylinder below is one), and two parallel n-terms T, T′ over Γ with the same strict image π(T) = π(T′) in F(Γ).

**Output.** An (n+1)-term K(T, T′) : T → T′ over Γ, built from substituted coherences. It is invertible (Benjamin–Markakis–Sarti).

**Algorithm (descent over strict subdivisions; RC r9 Response 15).** Lexicographic recursion on (n, n − l, h, |S|), where n is the input rank, l the current level of the literal face condition G_l, S the dependency-closed support of the common value, and h its generating height. Start at l = 0.
1. **h ≤ l:** globular contraction (Response 2).
2. **h = n:** compare intrinsic events (Response 3); the old caps have height ≤ n − 1 and inherit G_l.
3. **l < h < n:** write the common value as 1^{n−h} c with c intrinsic of rank h. Decompose c along Campion's decomposition poset Sd(c): every non-base generator x of the marked pullback has a least carrier p_x ∈ Sd(c), and the pieces V_p = base ∪ {x | p_x ≤ p} are closed under faces.
   - In each piece, lift with prescribed boundary, interpreting back and forth between the piece and the free weak algebra of its globular arity. Bridges JR ⇒ id come from recursive calls of smaller support or lower height; inverses are computed inside the piece.
   - Glue the local lifts along Sd(c) with three rules: a zigzag of comparable monotone maps from the identity to a constant; grouping along a monotone map; the cocartesian variant over a bottom element. Campion's proof of his Theorem 4.21 supplies the zigzags and the cocartesian projections (U_{k−2}, then the bottom fibre), with Sd_{{k−1}}(µ) ≅ Lin(At_k(µ)) and Arone's coreflection I ↦ I ∩ Min.
4. Variables below the current level stay literal; above it, the two staircases of Response 6 act on expressions, raising l when a lower mark is met.

Every recursive call decreases the measure (checked call by call, `notes/relative-coherence.md` §7.14 point 1). The algorithm never searches: generator assignments are computed on demand in increasing face rank.

**Example (RC(1), any context).** Two 1-terms with the same endpoints and the same flattened path w are both full parallel terms over the chain context C(w), pulled back along ι_w : C(w) → Γ. One coherence κ_w : a → b over C(w) connects them. In dimension 2, Theorem A gives K for every context, with a term generator `tools/rc2.py` whose output the certified checker accepts.

**Semantics.** RC for all n on Γ is equivalent, for finite torsion-free computads, to the unit condition η ∈ W, so it is what makes CaTT's free objects on Γ agree with the weak ones (`notes/conjectures/answered/catt-models-unit-condition-2026-11-19.md`).

**Status.**
- RC in every dimension for every finite strong-Steiner context: **proved** (verified researcher answer, `notes/conjectures/answered/relative-coherence-all-dimensions-r9-2026-11-20.md` Response 15; independent second check `notes/relative-coherence.md` §7.14). The one citation gap (cocartesianness of U_{k−2}) is closed at argument level in Campion's setting (§7.15, independently checked). It rests on Campion's §4 at the same level as his own Theorem 4.21.
- The gluing bookkeeping and the poset zigzags: **Agda-checked** (`CaTTExp.CarrierGluing`); the poset counts: computed (`tools/rc_lin_ideals.py`).
- RC(2) in every context: **proved** (`notes/relative-coherence.md` §2), generated terms **Agda-checked** on instances (§9 there).
- RC in every dimension for every finite **homotopical** context (by search, which terminates since a witness exists): RC_id(∞) ⟺ homotopical (verified, relative-coherence r8 Response 18). Homotopical classes beyond strong Steiner: loop-free Steiner complexes (Campion, arXiv 2311.00200, Rem. 1.5) and directed complexes with frame-acyclic molecules (Chanavat, arXiv 2603.22242, Thm 3.17). Source: `notes/limits-free-soundness.md` §1.
- RC fails for contexts with loops in dimension 3 (Eckmann–Hilton; the acyclic context (x, a : 1_x → 1_x)): counterexamples.
- Not pursued: an elementary size bound and a polynomial recognizer for shared canonical forms (E9′). These are cost questions only, and producer output is re-checked (ledger C1, E9).

**Source.** `notes/relative-coherence.md` §0, §2, §7.14–7.15; ledger C1, D2.

## 5.2 Naturality of coherences (N)

**Input.** A pasting context Q, a coherence term c over Q, and an up-closed set Y of variables of Q (the variables that move).

**Output.** The naturality cell of c over the cylinder context Q↑Y, which has two copies of Q, identified outside Y, and a cylinder generator for each variable of Y. When Y is everything, this is c's component in Q ⊗ D¹.

**Algorithm (N ⇐ RC, `notes/relative-coherence.md` §4.1).** By recursion on terms, in the order fixed by the verified ladder theorem: lower-dimensional lifts first, then the filler, then same-dimension structural recursion.
1. For a variable y ∈ Y, its lift is the cylinder generator y↑. For a variable outside Y, it is the identity.
2. For a coherence coh_{P,B}[γ], the lifts of the boundary of B are already built. They give two parallel terms over the cylinder context P↑(γ⁻¹Y) with the same strict image. RC (§5.1) on that cylinder connects them, which is the filler.
3. Substitute γ's lifts into the filler.

**Example (the associator, depth 2).** Over the full chain x → y → z → w, the associator's naturality 3-cell is generated by `tools/ladder.py` and accepted at exactly its stated type by the certified checker (`src/CaTTExp/Generated/AssociatorNaturality.agda`).

**Semantics.** The cell is the component of the lax transformation obtained by evaluating c on a cylinder, i.e. c's coherent naturality.

**Status.** N ⇐ RC: **proved**. With §5.1 this gives N at every depth for every cylinder Q↑Y that is strong Steiner, which includes every pasting Q. N for every term of dimension ≤ 2 and every up-closed Y: **proved** independently (§4.2 there). Ladder instance: **Agda-checked** (ledger C1b, closed). Mechanizing N in Agda beyond dimension 1 is ledger C1d.

## 5.3 Cylinders and the Gray tensor of contexts

### 5.3.1 Explicit cylinders over globular contexts

**Input.** A globular context Γ (every variable's boundary is a variable), a side (right: Γ ⊗ Pₚ, lax; left: Pₚ ⊗ Γ, oplax) and a path length p.

**Output.** The context `cyl sd p Γ`: p + 1 copies of Γ, then a cylinder generator per variable and edge.

**Algorithm.** Write xₐ, x_b for the copies at the ends of an edge e and x⊗e for the cylinder generator. For an object x, x⊗e : xₐ → x_b. For x : s → t of dimension m ≥ 1, writing ";" for composition along dimension m − 1:
- right: x⊗e : (s⊗e) ; L(x_ε) ⇒ R(x_ε′) ; (t⊗e), with ε = b, ε′ = a for m odd and ε = a, ε′ = b for m even;
- left: e⊗x : L′(xₐ) ; (e⊗t) ⇒ (e⊗s) ; R′(x_b).

The whiskerings are defined by recursion on m (▹, ◃ whisker along dimension m − 2):
```
right:  L_m^y c = R_{m−1}^{sy} c ▹ (t s y)⊗e        R_m^y c = (s s y)⊗e ◃ L_{m−1}^{sy} c
left:   L′_m^y c = L′_{m−1}^{sy} c ▹ (t s y)⊗e      R′_m^y c = (s s y)⊗e ◃ R′_{m−1}^{sy} c
L_1 = R_1 = L′_1 = R′_1 = identity
```

**Example.** Right side, low dimensions:
```
f⊗e : xₑ ; f_b ⇒ fₐ ; yₑ
α⊗e : fₑ ; (αₐ ▹ yₑ) ⇛ (xₑ ◃ α_b) ; gₑ
```
The first line is the lax naturality square α_x ; Gf ⇒ Ff ; α_y of `notes/conventions.md` §3.1.

**Semantics.** Maps out of Γ ⊗ D¹ are lax transformations; maps out of D¹ ⊗ Γ are oplax ones.

**Status.** Well-formedness for every globular Γ of dimension ≤ 5, both sides: **Agda-checked** (`NaturalWF.cylN-wf-all`). Cross-checked against the independent `CaTTExp.Free.Cylinder`. G3 (Γ ⊗ (D¹ ∨ D¹) is two glued cylinders) holds on the nose, checked for small Γ. **Source:** `notes/gray-cylinders.md` §1, §1a, §2.

### 5.3.2 The Gray tensor M ⊗ Dⁿ for every Steiner context

**Input.** A context M with a loop-free unital Steiner basis (not necessarily strongly loop-free) and n ≥ 1. The same for Dⁿ ⊗ M.

**Output.** A context T_n M with F(T_n M) ≅ F(M) ⊗ Dⁿ, and a translation of terms over M into terms over T_n M.

**Algorithm.** For each generator x of M and each cell y of Dⁿ, a variable x_y : B[Θ_{x,y}], where B is the **boundary template** for the pair of shapes. Terms translate structurally: ⟦coh[σ], y⟧ = C[σ̂_y], where C is the **coherence template**. Templates are checked by signed, dimension-indexed free-variable sets.
- Boundary templates exist once strict d-cells lift with prescribed boundary, which RC in dimension ≤ d − 1 gives (Lemma 2 of the answer). With §5.1, templates exist in every dimension.
- For loop-free M, M ⊗ Dⁿ and Dⁿ ⊗ M are loop-free Steiner (strongly loop-free ⊗ loop-free is loop-free, with odd duality for the other order: `notes/conjectures/answered/loop-free-steiner-tensor-2026-12-14.md` §6.1, §8, verified), hence homotopical (Campion, arXiv 2311.00200, Rem. 1.5), so RC holds there by §5.1's homotopical clause. When M is strong Steiner the explicit descent of §5.1 computes the lifts. Otherwise they are found by search, which terminates because a lift exists.

**Example.** M = the walking arrow, n = 1: T₁M is the lax square. M = the composable pair: T₁M is the cylinder of 5.3.1.

**Semantics.** Sound and canonical for every Steiner M and every n, and literally functorial in substitutions. For loop-free M, F(T_n M) ≅ ν(K(M) ⊗ K(Dⁿ)) also presents Campion's Gray tensor M ⊗_∞ Dⁿ (same answer, eq. (30)). This does not extend to binary tensors M ⊗ N of two loop-free contexts: there is an 8 + 8 counterexample, in which the product basis is not loop-free and ν(K ⊗ L) has a 2-cell that the strict and ∞ Gray tensors lack (same answer, §3–5). The rule only tensors with globes.

**Status.** The rule: **proved** (verified researcher answer, `notes/conjectures/answered/gray-tensor-of-contexts-rule-2026-11-18.md`); existence of templates in every dimension follows from §5.1. Agda (ledger D3): templates (B) and (C) and the translation for M ⊗ D¹ and D¹ ⊗ M, (B) certified for p ≤ 4 in both orders, T₁M certified for the walking arrow, triangle and lax square. **Open in Agda:** q ≥ 2, more C-templates, (B) for all p, typing of T₁M for every M (D3). Associativity of iterated tensors up to coherence (G4) reduces to RC, hence holds; the Gray cube's two bracketings agree on 26 of 27 generators on the nose (`GrayCtx/Cube.agda`, D4).

## 5.4 Cones, cocones and transfor shapes

### 5.4.1 The specified cone over a globular context

**Input.** A globular context Γ and a fresh apex name c.

**Output.** Cone(Γ; c): Γ, then c : ⋆, then for each variable t of Γ in order a variable p_t.

**Algorithm (Mikhail's Thm 3.3 formula).**
```
p_x : c → x                                                   (dim x = 0)
p_t : p_{τt}  →  p_{σt} ∗_{m−1} (p_{σ²t} ∗_{m−2} ( … (p_{σᵐt} ∗₀ t)))      (dim t = m ≥ 1)
```

**Example.**
```
f : x → y      p_f : p_y ⇒ p_x ∗₀ f
α : f ⇒ g      p_α : p_g ⇛ p_f ∗₁ (p_x ∗₀ α)
```

**Semantics.** For Steiner Γ, the free strict ω-category of Cone(Γ; c) is the Ara–Maltsiniotis join c ⋆ Γ (Prop. 2.5 there; the join's sign convention is cited, not re-checked). The cone is lax at the vertices, in Mikhail's orientation.

**Status.** Well-typedness: **proved** (Lemma 2.2), **Agda-checked** on 12 shapes up to dimension 4 (`CaTTExp.Cones`, `ConesExamples`); a general Agda typing proof is not pursued (ledger B22), because every cone is re-checked by the certified checker. It is one of the cones Mikhail's (KE) admits: **proved** and machine-checked. **Source:** `notes/specified-cones.md` §2.

### 5.4.2 Cones over arbitrary contexts

**Input.** Any finite context Γ of objects and cells whose boundaries are built from its variables by coherences (and, among multimaps, by planar substitution). The recursion below has no clause for an operation symbol, a binding former or evidence, so none may occur in Γ.

**Algorithm.** Extend p to all terms by recursion (lower lifts, then filler, then structural):
```
P(x)              := p_x
P(coh_{Q,B}[γ])   := Π(Q, B)[Cone(γ)]
```
where Cone(γ) sends q ↦ γ(q), c ↦ c, p_q ↦ P(γ(q)), and Π(Q, B) is a cell of Cone(Q; c) of type P(τc₀) → T_{c₀}, for c₀ = coh_{Q,B}[id]. Π(Q, B) is obtained by RC (§5.1) on the join context Cone(Q; c), through the cut translation that lowers RC by one dimension (cone-over-coherences r2).

**Displayed fillers (FIL) (ledger S99; `notes/displayed-fillers.md`, checked in `notes/reviews/displayed-fillers-check-2026-12-23.md`, PR 2496).** In the kernel, the fillers are **not computed**. Each rule whose type mentions a computed shape takes a *filler table* Φ in its index: a finite list of entries (Q, B) ↦ Π, one for each coherence head. The shape is computed with P_Φ(coh_{Q,B}[γ]) := Φ(Q, B)[Cone(γ)]. This covers Cone here, Tr_n and coTr_n (§5.4.3, keys (Q, B, l) for l a cell of Dⁿ), and Desc^μ (chapter 9, §9.2). RC is the elaborator's way of producing entries, not a kernel step. The premise (FIL) asks that Θ be a context of the kind in **Input** above, and has five clauses:
1. *Typing.* Φ(Q, B) is a term over Cone(Q; c) of type P_Φ(τc₀) → T_{c₀}. For Tr_n and coTr_n, the entry at (Q, B, l) is a term over the part of the shape that belongs to the closure of l.
2. *Purity (D1).* An entry is built from variables and coherences only. Its 𝔉-image is then the canonical one.
3. *Exact closure (D4).* The keys are exactly the heads that occur in the boundaries of Θ and, for each key (Q, B), in Q and B, and no others. (The type of an entry also contains the whiskers of the cone and the lifted entries. Their heads are not keys.) Keys are compared with the variables of Q numbered in order.
4. *Function.* No two entries have the same key.
5. *Descent data (D3).* A composite face of Desc^μ is read through the entries for its **heads**, by the same recursion, never through an entry for the face. Its entries also obey the restriction of chapter 9, §9.2, convention (C), on what the pasting is built from. *(M-3.)* Clause 2's claim that the 𝔉-image is automatic needs a strong Steiner scheme. That is shown for Cone and Tr_n over a pasting Q, but not for the Desc^μ scheme, which has marks and an identified boundary. So the surface reads descent entries **through the cocone**, as Theorem G does. The image condition is then the one for Cone.

A missing, impure or ill-typed entry makes the premise fail. Since Θ is closed and keys do not change under substitution, P_Φ is stable under substitution. Two tables give different shapes. They are related by a map of shapes τ, with comparisons θ_w : P_Φ(w) ⇝ P_Φ′(w)[τ], built by recursion on dimension from pure comparisons over S(Q). These are ordinary terms. *Kernel reading of §0.5:* the kernel chooses nothing beyond the formula of §5.4.1 for the type of a leg, which fixes the bracketing of its whiskers once and for all.

*Not required since 2026-12-23.* With indexes in normal form and written forms (ch. 0, Q0.3; `notes/surface-faithfulness.md` §§1.1–1.2), the faithfulness theorem asks nothing of a table beyond (FIL). The conditions below were needed only for Theorem G, under the older reading of ≈ on indexes. They are kept as one admissible way of choosing fillers, and as the record of that argument.

**(Fill), for either chooser** (`notes/reviews/g-loops-all-shapes-2026-12-22.md` §8, PR 2516). Every filler inserted for coh_{Q,B}, whether by the elaborator into a table or by any other producer, is a **function of (Q, B) alone**. It is used by substitution and never chosen per occurrence. Within it:
- (LF): intra-hom side-by-side pastings are left-first;
- (Late) = (LF-χ): each across-object interchanger stands after every layer it can pass;
- (T-1): interchangers tied for last are ordered inside-out, then left-first.

Cocone, which is defined by O, reads these through O. With displayed fillers, (Fill) is a syntactic check on the elaborated index.
- *Evidence (dimension-3 search, `tools/label_collision_dim3.py`, depth 4, 30,818 words).* Late with T-1 gives 0 label mismatches. Early, chosen per scheme, gives mismatches whose labels contain legs, so Proposition C would also need (A) for whiskers by leg composites. A per-occurrence choice gives 704 collisions, which are Example X. So **late is the right choice, not just an admissible one**, and per-occurrence choice is excluded.
- *Why per scheme suffices in the current ≈.* Aligned heads of w and w′ share a scheme, since ≈ relates distinct atoms only through clause (ii), to 1. The position rule keeps the labels index-only wherever the choice is not made per scheme.

**Surface conditions on tables.** The surface's faithfulness argument (Theorem G, `notes/reviews/desc-cocone-route-check-2026-12-22.md` §4.6) uses these, about the elaborator's one global table:
- (F1) one entry per head;
- (F1≈, D2), as corrected: for B ≈ B′ the entries Φ(Q, B) and Φ(Q, B′) need not be joined by a decorated comparison, since their faces can differ by (D₀). What is required is (CL) in (F2);
- (F2) every entry has the form (N′), with B-3′, and the table satisfies **(CL)**: coherence heads in one ≈-class share one middle part, and their outer parts are the splitting comparisons of their faces (`notes/matching-of-chosen-cells.md` §2, read correct in `notes/reviews/mc.md`, PR 2559). (CL) fixes a canonical normal form, so the pieces compose literally. The elaborator therefore chooses fillers **by ≈-class**. (LF) with (LF-χ) and T-1 is kept as one admissible way to choose the middle part. *Status:* this replaces (LF)/(LF-χ)/T-1 as the requirement; the dimension-3 search by "Review the conservativity reduction proof" is still to confirm it. Before (CL), the requirement was (LF) with (LF-χ) and T-1, (N′), and B-3′ (M-2 of `notes/reviews/displayed-fillers-second-reading-2026-12-23.md`, PR 2508). B-3′ is a separate clause: a table can meet (N′) and still fail it;
- (D5) the surface uses ≈ inside the values of a shape **only if** its table passes the syntactic check for (F2). Otherwise those values are opaque to ≈, and they are used only through the comparison τ.

- (M-1) **G1 holds for S_Φ(Γ) for every Φ meeting (FIL), by transport along τ.** τ is an equivalence: the two shapes attach the same generators along attaching maps that are joined by `inv` cells, in the left-proper raw model structure. Theorem G and Proposition M apply G1 to the shape of each table.

Mixed tables meeting these conditions give only null loops (Proposition M of the check, argued; second reading in PR 2508, which holds with M-1 to M-3).

**Example.** τ : f ∗₀ g ⇒ h: the cone needs P(f ∗₀ g), which is Π(composite) applied to p_f, p_g. Machine-checked.

*Not required since 2026-12-23 (see above): (LF) and its clauses are one admissible choice.*

**Whiskering convention (LF)** (ledger S66; `notes/reviews/g-loops-lemma-o-2026-12-22.md` Proposition C and Example X; `notes/conservativity-reduction.md` §11).
- *Cells of Cone(Q; c).* (Red) needs only the weaker description (N′) of `notes/reviews/desc-cocone-route-check-2026-12-22.md` §4.5: in Π(h), the leg p_X occurs once, whiskered, and the other factors before and after it depend only on h. **Condition (B-3′)** (`notes/reviews/g-loops-structure-check-2026-12-22.md` B-3, as weakened in `notes/reviews/g-loops-all-shapes-2026-12-22.md` §5.2): each factor of Π(h) other than p_X is either *h-local*, a coherence over the scheme of h determined by the instance of h alone, or has its partner's leg among its arguments. The left-first choice of §11 meets B-3′ but not B-3 as first worded. Its boundary coherences ι_S and ι_T are h-local, and in index dimension ≥ 3 they can have only index cells as arguments. The same condition, with shape generators as tags, is (N′_S) for Tr_n and coTr_n (same note, §5.3). That convention can always be met, and it is compatible with (LF) (`notes/conservativity-reduction.md` §11). So (LF) itself is not strengthened. *An admissible instance, not required: the compositional clauses (LF-P).* One choice of Π that meets (N′), with an empty prefix and a one-factor suffix, is this composite over the generic scheme, in every dimension j ≥ 0 of the whisker:
  - P(X ∗ₖ Y) := P(Y) ∗ₖ P(X), for vertical composition at the top dimension;
  - P(X ▹ⱼ v) := P(X) ▹ⱼ v, a right whisker, which adds no factor;
  - P(u ◃ⱼ X) := (u ◃ⱼ P(X)) ; I_j(p_u, X), a left whisker, which adds **exactly one** factor, the interchanger atom I_j(p_u, X), standing **directly after** the whiskered block;
  - P(1) := 1.

  Here I_j(p_u, X) is the coherence of its type over the generic whisker scheme. RC supplies it, since the join context is coherent in every dimension (ledger B19), and its direction is the lax orientation, which the crossing-aware check accepts.
  - *Survives substitution.* Π is substituted literally, and I_j(…)[Cone(γ)] is again one coherence head with a substitution, so one atom.
  - *What it gives.* Each whiskering adds at most one extra factor, directly after its block, which is (N). With the intra-hom clause below, it also fixes the order of side-by-side factors.
  - *To check:* the typing of I_j for j ≥ 1 (index dimension ≥ 3), and that the lax orientation puts the factor after the block in every dimension. If it is before, use the mirror clause, but then on one fixed side throughout.
- *Scope.* (LF) applies to side-by-side pastings **inside one hom**, where interchange is an equation in 𝔉 and coherences are accepted in both directions. Across an object, interchange is directed (§2). The type then fixes which crossings occur, but **not where an interchanger χ stands** relative to the whiskered layers it can pass by naturality, which is an equation in 𝔉 (`notes/reviews/g-loops-all-shapes-2026-12-22.md` §7, PR 2474). Hence the position rule:
  - **(LF-χ)** Every across-object interchanger stands **as late as possible**, after every whiskered layer it can pass by naturality. Equivalently, those layers are whiskered by the source form of the crossing.
  - **(T-1) Tie-break.** Two across-object interchangers that can each pass the other by naturality are ordered **inside-out**, by the nesting of their crossings in the tree, and **left-first** among crossings that are not nested (`notes/reviews/tr-actual-choice-and-late-rule-check-2026-12-23.md` §2).
  - (LF-χ) with (T-1) is deterministic on the chosen cell's tree and stable under putting P(X) in for p_X, so Proposition C applies.
  - It is met by **choosing** the filler with each χ late, which RC can do since the composite is a filler of the same type. No conjugation is needed.

  *Achievability:* take RC's filler F_LF : S_LF → T_LF, and compose it with intra-hom interchange coherences ι_S : S → S_LF and ι_T : T_LF → T, which are accepted both ways. Choose F_LF with each χ late, in the order of (T-1) (`notes/conservativity-reduction.md` §11, argued; checked with a typing fix in PR 2450).
- *What it says.* Every chosen cell of every shape (Π(Q, B) here; Tr_n's N fillers and coTr_n's decorations H_{Q,B,l} of §5.4.3, both chosen directly; Desc^μ's chosen pastings, chapter 9 §9.2 convention (C)) writes each whisker by an intra-hom pasting of side-by-side cells in one canonical form: the **left-first linearization**. Cocone := O(Cone(O–)) is defined by duality, so its chosen cells are the **O-images** of left-first cells, which are right-first in the odd directions (`notes/reviews/g-loops-all-shapes-2026-12-22.md` §2). coTr_n is not: in L it is a decoration whose H's are chosen directly (§5.4.3), so (LF) applies to them left-first (same note, §5.3). Proposition C needs only one deterministic convention for each shape, so this changes nothing else. The top cells of the pasting are listed in the order of the leftmost-first traversal of the pasting tree. For example, for α : f ⇒ f′ and β : g ⇒ g′ side by side, the form is (α ▹ g) ∗₁ (f′ ◃ β), never (f ◃ β) ∗₁ (α ▹ g′).
- *Why it costs the user nothing.*
  - Π is computed by the elaborator (RC on Cone(Q; c), once per pair (Q, B)), and so are the H's and Desc^μ's pastings. It writes them into the table. A user never supplies one, so nothing a user writes changes.
  - The convention is a deterministic rule on the pasting tree of Q, which is finite, so the algorithm can always follow it.
  - Under substitution, chosen cells are substituted literally, so the convention is preserved.
  - In the images of ≈, related heads (Q, B) ≈ (Q, B′) have the same Q and the same class in 𝔉. The linearization depends only on that class, so related heads get the same whiskers.
- *What it gives.* With (LF), each whisker in a P-value is a function of the 𝔉-class of the index subterm it whiskers by. That is Proposition C's determinism, so aligned whiskers of P(w) and P(w′) agree for w ≈ w′, and Example X cannot arise.
- *A table from elsewhere.* The kernel accepts any table that meets (FIL). The surface tests (LF) syntactically before it uses ≈ inside the table's values (D5), comparing each whisker with the left-first linearization of its pasting. The test is decidable, because pasting trees are finite.

**Status.** Existence for every finite context follows from RC on join contexts, which holds and is constructed in every dimension (ledger B19, settled S9; `notes/specified-cones.md` §9). Agda: `ConeT.cone` and `coconeT` build cones and cocones whenever boundary terms are variables, object identities, or composites of 1-cells (checked on the bubble, μ : a ∗₀ a ⇒ a, τ, and a mixed case), or are built by ∗₀, ∗₁ and identities from cells of dimension ≤ 2. `ConeRC` covers some 3-dimensional shapes with a re-checked RC oracle. What the two checkers accept as limit diagrams is narrower (ledger S77(r)).

### 5.4.3 Cocones and transfor shapes

- **Cocone(Γ; c) := O(Cone(OΓ; c))**, where O reverses odd dimensions. The closed formula equals the dual syntactically (Agda, by `refl`).
- **Transfor shapes Tr_k(Γ; c):** iterated cylinder of the cone in the projection direction, transfor index first (Dᵏ ⊗ Dᵐ). Cocone transfors put the diagram index first.
  - dim Γ ≤ 1, all k: **proved** with plain coherences only, checked k ≤ 3.
  - dim Γ = 2, all k: **proved** using only coherences over pasting contexts (`notes/specified-cones.md` Theorem 4.4), checked for k ≤ 2 (ledger B18).
  - dim Γ ≥ 3, and non-globular Γ: **proved at argument level**. The lifts are N fillers, which §5.2 supplies at every depth (`notes/specified-cones.md` §9; ledger B5, closed).
  - **Choices.** Tr_n makes its choices one cell of Dⁿ at a time. The term over (l, t), for a cell l of Dⁿ and a variable t of the cone, depends only on the closure of l and on t, so Tr_k(Γ; c) is a literal subcontext of Tr_n(Γ; c) over each k-cell. Its boundary terms are the images of the cone's boundaries under the cone of the cone.
- **Cocone transfors in two-tier L, every Γ.** Across objects the fillers above are CaTT fillers, which L accepts only over pasting arities. So in L, coTr_n(Γ; c) is defined as a decoration: Γ, c, and N(v, l) for each variable v and each cell l of Dⁿ, typed by the disk types T_{m,l}. Coherence terms are decorated by coherences H_{Q,B,l} that are chosen once, by prescribed-boundary FULL in coTr_n(Q; c) for pasting Q (homwise strong Steiner, hence coherent). Decoration commutes with substitution, which gives well-formedness, and the strict image is the cotensor model for every Γ. For pasting Γ this is the context itself. Different choices of these coherences, and the transposed cocone context, give contexts that are equivalent relative to Γ for every finite Γ (`notes/unified-engine.md` §5.3, 'Definition of coTr_n(Γ; c) in two-tier L'; `notes/conjectures/answered/gray-catt-base-fixing-decorations-analysis-2026-12-22.md`; ledger S37(e′)).
- **Horns are cones, reoriented:** Tr₁(Γ) ≃ Cone((D¹)^op ⊗ Γ)[π], worked out for the arrow up to unitors (B23, open in general).

**Source.** `notes/specified-cones.md` §3–5; ledger B5, B18, B19, B22, B23.

## 5.5 Canonical Gray terms (introducing a lax cell from components)

Under L, reading Gray-shaped components off a native lax cell needs no construction. **Introducing** a lax cell from component data needs a Gray-shaped context and a canonical way to fill it.

**Input.** A finite family of pasting diagrams P₁, …, P_k and their Gray tensor.

**Output.** A section: for every cell of ν(P₁ ⊗ … ⊗ P_k), a canonical term over the Gray context, functorial up to comparison.

**Status.** CT for all finite families: **proved** (r8 Response 13, verified); functoriality up to comparison and a padded recognizer (r9); coherent functoriality, an exact strict-class criterion, a superpolynomial lower bound on raw size with polynomial tableau forms, and computable comparisons (r10). Instances machine-checked: I ⊗ Dⁿ for n ≤ 4 (536 cells), D² ⊗ D² by transfer. **Source:** `notes/invertibility-markings.md` §4, §8; ledger E8.

## 5.6 Open surface questions

**Q5.1. Whether derived constructions are visible as names or only as elaborator output.**
- *Option A: named operations* (`nat c Y`, `cone Γ`, `cyl Γ`), elaborated to the algorithms' output. Readable; the user must know which construction exists for which context class.
- *Option B: invisible.* The elaborator fills a missing naturality cell or comparison whenever the user writes a hole whose type it can solve with RC. Least writing; error messages must explain a failed RC call (for example, a context with a loop).
- *Option C: both.*
- **Decision (evidence: `notes/surface-decisions.md`):** Option C (both). Names already exist as user abbreviations (Q1.2), and the filler implements automatic insertion for the coherence fragment, one of Q0.3's two open options. Under S62 a hole-filler is an untrusted producer whose output is re-checked. Built in `checker/` (`notes/surface-producers.md`): a hole `?` is filled by one coherence, by a named one, or by β on paths, and every derivable cell of the checker's vignettes that can have a type fills as a hole.

**Q5.2. How much of the generated term the user sees.** RC terms have no elementary size bound and raw canonical Gray terms are superpolynomial.
- *Option A: show the term.* Honest, but unreadable beyond dimension 3.
- *Option B: show only its type, and store the term* behind a name, as a proof assistant stores a tactic's proof term. Readable; requires the checker to accept stored terms by reference, which is a surface feature (sharing), not a kernel one.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B. Measured by K1 (`notes/kernel-checker.md`): the checker takes definitions by reference at no trust cost.
