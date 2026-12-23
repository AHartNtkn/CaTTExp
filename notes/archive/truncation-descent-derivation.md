# (DESC-tr) from finite descent and initial models

> **Archived 2026-12-23.** Written for the old kernel, with marks. The current proof of (DESC-tr) is `../wanted-rows-second-batch.md` §5.1, Theorem 4, from the classifier of a given family. It rests on `../directed-classifier.md`. If a gap is found there, this derivation is the fallback, and would have to be ported from marks to data.

*2026-12-22, "Verify coherence for homwise Steiner diagrams". Argued by hand. **Independently checked: correct with three fixes** (`reviews/truncation-descent-derivation-check-2026-12-22.md`), F1 in §2, F2 in (U) and F3 in Lemma E, all applied here. No term was run in a checker. In Rocq, `rocq/Descent/TelescopeFibre.v` proves (C1) and the main step of Lemma T, that the fibre of tel(B) → tel(D) at d is colim_j of the fibres at σʲd; this is synthetic, with descent as an axiom. The spec states (DESC-tr) as a lemma (§9.2).*

**Claim.** (DESC-tr) (spec §9.2) follows from finite descent (DESC at μ = all) and INIT, for every n ≥ −2, over every groupoid Y in every context. The two researcher rounds (`conjectures/answered/truncation-descent-2026-12-14.md`, `-r2-`) left essential surjectivity open. They allowed at most initial algebras of *polynomial* functors. The kernel's INIT is stronger: the source of an entry may contain finite limits and colimits of the sorts, and a sort may lie over ℕ. That is what the proof uses.

**Idea.** ‖Y‖ₘ is the colimit of a sequence Y = X₀ → X₁ → …, where X_{k+1} cones off all m+1-spheres in X_k. Descent along a sequential colimit is finite descent, since the colimit is a coequaliser of the total object X → ℕ. What seemed missing was the total object, because k ↦ X_k is a recursion with values in objects. But the step X ↦ X ⊔_{S × X^S} X^S is covariant in X, so the total object is an initial model over ℕ, as for R-U (spec §9.7). `rule-replacements.md` Part C missed this. It looked at the quotient by ‖g = g′‖, whose step is not of this form.

## 1. Conventions

Work over any context. All colimits below are pseudo and finite, and all bases of families are groupoids. So every map into a base is cocartesian (Lemma G0), and DESC₀, DESC_{k+1} and DESC-univ hold for all maps. "VK" means these three together. X^S is the marked cotensor.

n ≥ −1, m := n + 1 (n = −2 is trivial). S := S^{m+1}, the free groupoid on a point s₀ and an (m+1)-dimensional loop. It is a finite colimit, so X^S is a finite limit. ev : X^S → X is evaluation at s₀, const : X → X^S.

**Two facts on spheres.**
- (S1) A groupoid Z is m-truncated iff ev : Z^S → Z is an equivalence.
- (S2) If q : E → X has n-truncated fibres, E^S → X^S ×_X E (by q and ev) is an equivalence, and so is E^S × S → (X^S × S) ×_X E for evaluation at a variable point of S. *Reason:* a map out of S is a point with an (m+1)-loop on it. Over a given loop of X the lift of the loop is a relative cell of level m + 1 = n + 2, which exists uniquely by the relative (T-fill). The fibres may be n-categories; only their invertible cells occur. For the second form, S is connected and both sides are families over the groupoid X^S × S, so it can be tested at s₀.

**A sequence** is A → ℕ with σ : A → A over succ. tel(A) := coeq(1, σ : A ⇉ A).

- (C1) For d : B → A and e : A → B: coeq_A(1, d e) ≃ coeq_B(1, e d), induced by e. (Both are the colimit of the graph with arrows e : A → B and d : B → A.)
- (C2) tel(ℕ, succ) ≃ ⊤. (A map out is g with g ∘ succ ≅ g, i.e. a point z with a model map (ℕ, 0, succ) → (Z, z, 1), which is unique.)
- (C3) If σ is cartesian, i.e. A ≃ succ*A, then A ≃ A₀ × ℕ with σ = 1 × succ, and tel(A) ≃ A₀. (VK and (C2).)
- (C4) If q : (E, σ) → (A, σ) is a map of sequences and E ≃ σ*E, then E ≃ A ×_{tel A} tel(E). If the fibres of q are n-truncated, so are those of tel(E) → tel(A). (VK.)

## 2. The tower

For a map-closed treatment let Y be any object. Let Δ_Y be the signature with one sort over ℕ:
```
X → ℕ
y : Y → X                 over 0
i : X → X                 over succ
h : X^S_ℕ → X             over succ        X^S_ℕ := X^S ×_{ℕ^S} ℕ   (spheres in one stage)
r : i(f(s)) ≅ h(f)        inv,  over X^S_ℕ × S
```
Sources are `acc` (finite limits, cotensors by a fixed object, ×), targets are X, which is `lim`, and the base parts are 0, succ, succ and an identity cell of ℕ, which is `inv`. So INIT gives **T(Y) → ℕ**. The sort is unmarked, since (U) below needs models that are not groupoids. When Y is a groupoid, so is T := T(Y): Core(T) is again a model, by (CORE-uni) for y, i ∘ ι and h ∘ ι^S_ℕ and (CORE-cons) for r (spec §6.9; formerly (SUB-uni) and (SUB-cons), spec PR 2294). The premises of (CORE-uni) hold: Y, Core(T) (by (CORE-grpd)) and the finite limit Core(T)^S_ℕ are `grpd_1`, so a generic 1-cell into each is `inv` by (OBJ-1), and its image under y, i ∘ ι or h ∘ ι^S_ℕ is `inv` by (OP-inv). (CORE-cons) applies to r whiskered by ι, which is `inv`. So INIT gives s : T → Core(T) with ι ∘ s ≅ 1, which is the `grpd_1` datum. ((O-init-g) does not apply, because r is a cell variable.) Tel(Y) is then a groupoid by (O-colim).

*Marks (asked by "Prove the whole kernel sound", confirmed against spec §9.3).* The three operations y, i, h are unmarked. The only marked entry is the **cell** r, and its source X^S_ℕ × S is built from the sort. That is allowed. The restriction on sources is for *operations* marked `inv` or `grpd_k`, whose source must be `lim` or, in a nested signature, free of the outer sorts. The clause "inv on a CELL" has one condition, that the base part is `inv`, and here it is an identity cell. The reason is that a cell with an `inv` mark is a lift that factors through the localisation S ⊗ Dᵏ → (S ⊗ Dᵏ)[top cell inverted], which is an epimorphism natural in the source, so no preservation of limits is needed (form (M1); `reviews/signatures-by-construction-2026-12-22.md` §1, `reviews/brep-matching-and-nested-gluing-check-2026-12-22.md` §3, where a cell with a nested source may be `inv`). Other uses of the same kind are the squash cell of ‖A‖₋₁ and the cell of Im_B(v), over X ×_B X. The mark cannot be dropped: without it r would be a directed cell when X is not a groupoid. What the proof uses of it: (i) the r of the generic model is `inv`, by (BREP-mark); (ii) T is a groupoid for a groupoid Y, by the Core(T) argument above, which marks nothing on the sort. Tel(Y) and the stages are then groupoids, since they are a colimit and fibres over ℕ of groupoids. Δ_Y is not used as a nested signature.

Models of Δ_Y are algebras over ℕ for Φ(X) = Y ⊔ G(X), with Y over 0 and G(X) := X ⊔_{X^S_ℕ × S} X^S_ℕ placed over succ. By Lambek's lemma T ≃ Y ⊔ G(T). By VK over ℕ this is, on fibres,
```
T₀ ≃ Y,      T_{k+1} ≃ T_k ⊔_{T_k^S × S} T_k^S      (k a variable of ℕ).
```
(T, i) is a sequence. Put **Tel(Y) := tel(T(Y))**, with η : Y → Tel(Y) from stage 0. T and Tel are functorial in Y, by rec.

**Universal property (U).** Let F → B be S-local, meaning F^S ≃ B^S ×_B F, and let b : Tel(Y) → B. Restriction along η is an equivalence from maps Tel(Y) → F over B to maps Y → F over B, at every level of cells.
*Proof.* A map Tel(Y) → F over B is a : T → F over B with a ∘ i ≅ a over B. Give F_T := F ×_B T the operation i_F over i that keeps the F-component. By S-locality, maps h_F, r_F over h, r extending i_F exist and are unique up to a contractible choice: over f ∈ F^S and its sphere in T, the value h_F(f) is the transport of i_F(f(s₀)) along r at s₀, and r_F is then determined on all of S. So maps Tel(Y) → F over B restricting to a given g : Y → F are the sections of F_T → T that are model maps for the structure (g, i_F, h_F, r_F), and INIT-J1, J2 give exactly one. Neither B nor Y has to be a groupoid.
*Higher cells.* A k-cell over B between maps into F is a map into [Dᵏ, F]_B := [Dᵏ, F] ×_{[Dᵏ, B]} B. The map [Dᵏ, F]_B → [∂Dᵏ, F]_B is S-local, because cotensors by the groupoid S commute with cotensors by Dᵏ. So the case just proved, with the base [∂Dᵏ, F]_B, extends k-cells with prescribed boundary, uniquely. INIT's lax-level clause is not used. ∎

(For F → B n-truncated, S-locality is (S2). For B = ⊤ and F m-truncated it is (S1).)

## 3. Telescopes preserve finite limits

**Lemma T.** For maps of sequences of groupoids B → D ← C: tel(B ×_D C) ≃ tel(B) ×_{tel D} tel(C). Also tel(ℕ) = ⊤. So (tel A)^S ≃ tel(A^S_ℕ).

*Proof.* Write q : B → D. Iterating σ gives D × ℕ → D, (d, j) ↦ σʲd (recursion on j with parameter). Let
```
M := { (j, d, b) : σʲ d = q b },     α(j, d, b) = (j+1, d, σb),     ρ : M_{≥1} → M,  ρ(j+1, d, b) = (j, σd, b).
```
Here M_{≥1} is the part over succ. Put τ := ρα = (j, σd, σb) on M. On M_{≥1}, αρ is again (j+1, σd, σb), so it is the restriction of τ. R(B) := coeq(1, α : M ⇉ M) lies over D, and τ makes it a sequence over D.

1. *R(B) is cartesian over D.* ρ is cartesian over σ : D → D, so σ*R(B) ≃ coeq(1, α : M_{≥1} ⇉ M_{≥1}), and the structure map R(B) → σ*R(B) is induced by α : M → M_{≥1}. It is an equivalence by (C1), with e := α : M → M_{≥1} and d the inclusion.
2. *tel(R(B)) ≃ tel(B).* tel(R(B)) is the quotient of M by the commuting maps α and τ. Take τ first: U := coeq(1, τ : M ⇉ M). Since τ keeps j, U lies over ℕ, with U₀ = tel(B) (M₀ = B and τ = σ there), and succ*U = coeq(1, τ : M_{≥1} ⇉ M_{≥1}). The map ᾱ : U → succ*U is an equivalence by (C1), with e := α and d := ρ. So (U, ᾱ) is cartesian over ℕ, and by (C3) tel(R(B)) = coeq(1, ᾱ) ≃ U₀ = tel(B). The equivalence is induced by the inclusion of j = 0, so it is over tel(D).
3. By 1, 2 and (C4), D ×_{tel D} tel(B) ≃ R(B). Since C → tel(C) and VK make tel commute with base change, tel(B) ×_{tel D} tel(C) ≃ tel(R(B) ×_D C). And R(B) ×_D C ≃ R_C(B ×_D C), because {σʲ(c's image) = q b} is the same condition as {b, c′ over one point, c′ = σʲ c}. Apply 2 to B ×_D C → C. ∎

(This is the known theorem that sequential colimits commute with pullbacks, Sojakova–van Doorn–Rijke, LICS 2020. The proof is given because theirs uses a univalent universe.)

## 4. Tel(Y) is the truncation

Let Y be a groupoid. **Tel(Y) is m-truncated.** By (S1) and Lemma T we need ev : tel(T^S_ℕ) → tel(T) to be an equivalence. Take e := ev : T^S_ℕ → T and d := const ∘ i : T → T^S_ℕ, over succ. Then e d = i. And d e sends f to the constant sphere at i(f(s₀)), which r joins to i ∘ f: i(f(s)) ≅ h(f) ≅ i(f(s₀)). So d e ≅ i^S, and (C1) applies.

With (U) at B = ⊤, η : Y → Tel(Y) has the universal property of Y → ‖Y‖ₘ. So **‖Y‖ₘ ≃ Tel(Y)**.

## 5. Gluing objects

Let p : E → Y have n-truncated fibres. T(p) : T(E) → T(Y) is a map of sequences over ℕ.

**Lemma E.** (a) T(E) → T(Y) has n-truncated fibres. (b) T(E) ≃ i*T(E).

*Step.* Suppose E_k → X_k has n-truncated fibres, where E_k, X_k are the stages. Consider the map of pushout diagrams from (E_k ← E_k^S × S → E_k^S) to (X_k ← X_k^S × S → X_k^S). Its right square is cartesian, trivially. Its left square, by evaluation, is cartesian by (S2). So by VK, E_{k+1} pulls back to E_k over X_k and to E_k^S over X_k^S. That is (b) at k. Both of these have n-truncated fibres (for the second, (S2) says it is a pullback of E_k → X_k), so E_{k+1} → X_{k+1} has n-truncated fibres, by VK again.

*Induction on k.* The hypothesis must be an object over ℕ. "Relatively n-truncated" says that a map δ between finite limits of E and X, over ℕ, is an equivalence. Take δ : [Dⁿ, E]_X → P_{n+2}(E/X), f ↦ (1_f, 1_f), for n ≥ 0, and the diagonal E → E ×_X E for n = −1. (The restriction from relative (n+2)-disks to their boundaries is not enough: at n = 0 it is an equivalence for the fibre ⟦D¹⟧. An inverse of δ gives both halves of the relative datum, as in `rule-replacements.md` B.3, steps 4 and 5, with (GRPD-intro-rel).) Let P → ℕ be the core of the object of inverse data for δ: two maps backwards and two `inv` cells. It is a finite limit of fibrewise homs over the set ℕ, which exist by R-cot⁺ over a set base (spec §9.7). A map W → P is a map W → ℕ with inverse data for the pullback of δ. Stage 0 is E → Y, which gives a point of P over 0. The step, done over the parameter object P, gives P → P over succ. So P is a model of (X → ℕ, z, s) over ℕ, and initiality of ℕ gives a section, i.e. an inverse of δ over all of ℕ. (P need not be shown to be a proposition.) Then (b) follows from the step at the variable k. ∎

By (C4), **Tel(E) → Tel(Y) has n-truncated fibres, and its pullback along Y → Tel(Y) is T(E)₀ = E.** This is DESC-tr on objects: essential surjectivity, with the glued family ‖E‖-like and explicit.

## 6. Gluing maps, at every level

**Lemma F.** For F → Tel(Y) with n-truncated fibres, the map Tel(η*F) → F given by (U) is an equivalence.
*Proof.* Both sides have n-truncated fibres over Tel(Y), and the map g is an equivalence over Y. Pull back to T(Y) and show that g_k is an equivalence over X_k for all k, by the same induction (with g as δ). If g_k is one, g_{k+1} is one over X_{k+1} when it is over the pieces X_k and X_k^S (VK). Over X_k it is g_k, since both families come from Tel(Y). Over X_k^S, the map h is joined by r at s₀ to i ∘ ev, so the pullback along h is the pullback of g_k along ev. Then g is an equivalence over Tel(Y) by VK for the coequaliser. ∎

**Maps.** For F, F′ → Tel(Y) with n-truncated fibres, maps F → F′ over Tel(Y) are, by Lemma F, maps Tel(η*F) → F′ over Tel(Y), and by (U) with B := Tel(Y) these are the maps η*F → F′ over Tel(Y), i.e. η*F → η*F′ over Y. This is an equivalence at every level of cells. With §5 this is the whole of (DESC-tr). ∎

## 7. Rules used, and circularity

DESC at μ = all over groupoid bases (with Lemma G0, Prop. U); INIT with one sort over ℕ, and ℕ itself; finite limits; the relative filler of `trunc n`; the core, with (CORE-uni), (CORE-cons) and (CORE-grpd), derived rules (spec §6.9); (GRPD-intro-rel); (O-colim); fibrewise homs over ℕ (R-cot⁺ over a set base: chapter 8's hom, Prop. U and decidable equality on ℕ, from INIT). None of these is derived with (DESC-tr) in the spec. EX, which is, does not occur.

In the researchers' setting this proves: *an ∞-category with finite limits, finite descent and local cartesian closure, in which the functors X ↦ Y ⊔ succ_!(X ⊔_{X^S × S} X^S) on 𝒞/ℕ have initial algebras, has all n-truncations and satisfies TD(n) for all n.* Their round-2 obstruction does not apply. The telescope here is the internal one, and the internal family of stages, which they named as the missing input, comes from the initial algebra. Whether polynomial initial algebras alone suffice is not settled, and nothing in the project needs it.

## 8. What the check looked at first

1. The signature of §2 against spec §9.3: `acc` for X^S_ℕ × S, and the base parts.
2. Lemma T step 2: the homotopies ρα ≅ τ and αρ ≅ τ on M_{≥1}, and that quotienting by α then τ agrees with τ then α.
3. The induction object P in Lemma E when the fibres are n-categories and not groupoids.
4. (U) at levels k ≥ 1 of cells, with INIT's higher clause.
