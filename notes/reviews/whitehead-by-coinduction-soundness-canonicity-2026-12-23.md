# Reading: soundness and canonicity of detection by coinduction

*2026-12-23, thread "Prove the whole kernel sound", at the coordinator's request, ledger S137. It covers both forms of the rule: (detection) of the proposal, and (lifting) of §3 of [`whitehead-by-coinduction-reading-2026-12-23.md`](whitehead-by-coinduction-reading-2026-12-23.md) (§5 below). It reads §§5 and 6 of [`conjectures/outbox/whitehead-finite-families.md`](../conjectures/outbox/whitehead-finite-families.md), the companion of [`conjectures/outbox/whitehead-by-coinduction.md`](../conjectures/outbox/whitehead-by-coinduction.md) (Anthony's proposal to restate assumption 10). It also takes up the question that the proposal leaves open, whether the evaluator has a terminating clause for the inverse on arbitrary closed cells. The equivalence proofs (§§2–4) and the design case are read by "Check the strict inner interchange proof". Argument level. Notation of the companion: A p = p/I, D p the diagonal, q ≼ p a cartesian square, Cₖ the groupoid of maps out of Qₖ.*

## 0. Verdict

| Point | Verdict |
|---|---|
| §5, steps 1–3 (cube detection with Whitehead gives detection) | **holds** |
| §5, the reference-model check in C | **holds**, with R-1 and R-3 written out below |
| Soundness in the coinductive model D | **holds** (R-2): its groupoids are spaces too |
| §6, arity and substitution | **holds** |
| §6, the gluing argument | **holds**. Both comparisons it assumes are available: K1, and G preserving pullbacks and the cotensor by I (G-1) |
| §6, evaluation: a terminating clause for the inverse on arbitrary closed cells | **yes, there is one** (§3). Each closed cell of dimension k costs a number of calls that depends only on k. Every call is either the point clause or the evaluation of a premise at a closed canonical value. [argued, unread] |
| (lifting): soundness, gluing, evaluation | **hold, by the same arguments** (§5). The clause is simpler there, because no comparison inverses are needed. Both forms rest on one shared step: the canonical closed points of a relative image are labelled by preimages (§3). If that step failed, it would fail for both forms |

So, as far as soundness and canonicity go, nothing stands in the way of adopting the rule. The condition the proposal sets, that the evaluation clause be known first, is met at argument level by §3, which needs a reader.

## 1. The reference model (§5)

**Steps 1–3.** These hold.
- C₀ = Core, so the cover premise is C₀(p).
- Cₖ(A p) ≃ Cₖ₊₁(p), by currying the last I of Qₖ ⊗ I. Cₖ preserves pullbacks. So A p ≼ p gives Cₖ₊₁(p) ≼ Cₖ(p), and covers of groupoids pull back.
- D commutes with Cₖ, so D(Cube p) ≼ Cube p.
- Step 2: Ωu is the pullback of D u along t ↦ (x, x, t), so Ωu ≼ D u ≼ u.
- Covers give surjectivity on πₙ, and D-covers give injectivity. H(g) follows, and then Whitehead and cube detection.

**The direct check in C.**
- **R-1.** The step "in spaces this implies contractibility" is Whitehead's theorem for spaces. It holds because the groupoids of C are exactly the spaces: an (∞,ω)-category whose cells are all invertible is an ∞-groupoid (Loubaton arXiv:2307.11931, complete Segal Θ-spaces). Spaces are hypercomplete. The parametrised-spectra model is the one where this fails, so it is worth saying.
- **R-3.** The relative truncation is a first structure M over H, so a priori an object of C and not a groupoid. Its projection M → H is monic. Over a groupoid H, a monic map has subterminal fibres, so ∅ or ⊤, so M is a groupoid. It is then the image in spaces. So "Cover" in C means surjective on π₀ fibrewise, as the check uses. ✓
- Then the cube spaces Cₖ(p) are equivalences. Globes are retracts of cubes (`cubes-in-place-of-disks.md` Prop. 5), and globes detect equivalences in C, so p is invertible. ✓

**R-2, the model D.** `kernel-soundness.md` S.2 transfers §8 to D by the reflection Q. A rule with a Whitehead part needs more than that: the groupoids of D have to satisfy Whitehead too. They do. D is a full subcategory of the complete objects of GHF's ambient (`kernel-soundness.md` §43). A complete object whose cells are all invertible is a constant Θ-space, so it is a space. The rest of §5 runs as in C. ✓

## 2. The gluing (§6)

- *Arity and substitution.* The premises are terms: the two squares, each with a, b, θ and Inv of the comparison, and the cover as Inv of the image projection. The checker searches nothing. Substitution acts on these terms. ✓
- **G-1, the comparisons assumed.** G is a hom out of the unit (`kernel-soundness.md` S.6 (b): G = E_D(⊤, –)). An enriched representable preserves all weighted limits, so it preserves pullbacks and the cotensor X/I. Glued pullbacks and glued residuals by I are therefore componentwise. The componentwise core is K1 (`canonicity-descent-and-image.md` §2.2, read). These are the three comparisons §6 names. ✓
- *The cover, one way.* The argument holds.
  - G preserves monics, by the diagonal test.
  - The pullback of G(M_syn) to the semantic base contains the semantic source, so it contains the semantic image J.
  - (M_syn, J) is then a glued competitor, and initiality gives M_C → J.
  - An inverse of the glued projection therefore gives a section of J, so J's projection is invertible: it is monic and has a section.
  
  It does not need G to preserve images, and it gives exactly the semantic cover. ✓
- *The conclusion.* The syntactic component is the rule's own term. The semantic component is invertible by §1. A map of the comma Gl that is invertible in each component is invertible, so the glued Inv exists. ✓

The gluing gives the existence of a glued value. It does not give an algorithm. That is the next point.

## 3. A terminating clause for the inverse

Let p : E → B be closed, with closed premises. Let σ be the given inverse of the image projection M → Core(B), and let κ_A and κ_D be the given inverses of the comparisons of the two squares. By the induction hypothesis of canonicity, the premises are reducible. So σ, κ_A and κ_D applied to closed canonical values evaluate to closed canonical values, by finitely many steps. The clause for c⁻¹, the inverse map B → E of the conclusion, is defined at closed cells by recursion on their dimension. It calls only these premises and the clauses for kernel terms.

**Points (k = 0).** Let b be a closed canonical point of B. Evaluate σ(b). M is a first structure whose only point constructor is η : Core(E) → M; its other entry is a cell, which makes no points. So the canonical value is η(e) for a closed canonical e. Return e. Its identification p(e) ≡ b is the value of the cell σ ; proj ≡ 1 at b, and it is the d-component at b. No search is made, because the label e is part of the value. *Agreement with the semantic inverse:* both are lifts of b, and lifts along an equivalence are unique up to ≡. Canonicity is stated up to ≡. ✓

**Free lifts of cubes.** A k-cube of B is a point of B/Qₖ. Composing the A square with its images under –/I gives Aᵏ p ≼ p. Its comparison inverse is κ_A/Qₖ⁻¹, a kernel term built from κ_A by the residual. Given a closed k-cube c of B:
1. Map it down by the bottom map of the composite square to a point b of B.
2. Lift b by the point clause.
3. Apply the comparison inverse to the closed point (c, e, h).

This is a k-cube of E over c, the *free lift*. It costs one call to the point clause and one evaluation of a premise term.

**Prescribed faces.** The value c⁻¹(c) has to have the faces c⁻¹(∂c) that are already computed, because cell types are matched on their boundaries. Compare each face of the free lift with the prescribed face: both lie over the same face of c. Lift the pair along a composite square of the form D(Aʲ p) ≼ p, using pullback pasting with D p ≼ p. This is again one point clause and one premise evaluation, and it gives an identification of the two faces over the given one. Faces that meet on an edge get identifications that must agree there. Lifting along D²(Aʲ p) ≼ p gives the cell between them, and so on down to the vertices. This is a finite tower: it has at most k levels and one entry per face of Qₖ. Then compose the free lift with the inverted identification cells at its faces, a (coh′) pasting with contracted ≡-cells. The result is a k-cube with exactly the prescribed faces. The coherence clause of the evaluator evaluates this pasting. **Cells that are not cubes** are lifted as cubes along the section of Prop. 5 of `cubes-in-place-of-disks.md` and restricted by the retraction, as §6 of the companion says.

**Termination.** For a closed cell of dimension k the clause makes a number of calls bounded by a function of k: the free lift, and one D-lift per face of Qₖ and per level of the tower. Each call is the point clause, which is σ followed by reading a label, or an evaluation of a premise or kernel term at a closed canonical value. Both terminate by the induction hypothesis. The clause never calls itself at the same dimension on the same p. The only recursion is to the faces, which have smaller dimension. **So the clause terminates, and it is a reducible value**: it lies over c by the cells it carries, and it agrees with the semantic inverse up to ≡ by uniqueness of lifts.

*What makes this work.* An evaluator does not need a section of Core(p). The cover's inverse σ is a closed term, and a canonical point of the image carries its preimage as a label. Everything above dimension 0 reduces to dimension 0 through the two squares, as in the proof of §5. The algorithm is that proof, run on closed values.

*The canonical points of M.* M is a first structure over H with two entries. η : G → M ends in the carrier at points. The second entry is a cell of type ≡ on M ×_H M, so it ends in a cell of M and makes no points. By canonicity for first structures (`canonicity-new-kernel-assembled.md` §§9–12), the closed canonical points of an initial structure are its point entries applied to canonical arguments. So they are the η(g). A point obtained by transporting along a cell of the second entry is that cell's endpoint, and that endpoint is already such a value. ✓

*The tower, written out.*
- **k = 1.** c : b → b′ in B, with e := c⁻¹(b) and e′ := c⁻¹(b′) already computed.
  - The free lift is x : x₀ → x₁ over c, with identifications of its ends over b and b′.
  - At each end, (x₀, e) lies over b with a composite identification of their images. One D-lift gives θ₀ : x₀ ≡ e over that identification, and likewise θ₁ : x₁ ≡ e′.
  - Return |θ₀|⁻¹ ; x ; |θ₁| : e → e′. It lies over c by the pasting of the given cells.
  
  That is four calls.
- **k = 2.** c is a square with four edges and four vertices, all of whose lifts are already computed.
  - Make the free lift x, and take θ_v at the four vertices as in k = 1.
  - At each edge u of x, after transport by the θ_v at its ends, there is a pair (u, the prescribed edge) over one identification in C₁(B). A D-lift in dimension 1 gives ψ_u : u ≡ prescribed edge, whose components at the ends are some ψ₀, ψ₁.
  - These need not be the θ_v. But ψ₀ and θ₀ are two identifications between the same two points, over the same identification of their images. A second-level D-lift (D² at dimension 0) gives the 2-cell ψ₀ ≡ θ₀, and so ψ_u can be corrected to agree with the θ_v.
  - Paste x with the corrected ψ_u. The result is a square with exactly the prescribed boundary.
  
  The cost is one free lift, four vertex lifts, four edge lifts and eight corrections.
- **General k.** A j-face of Qₖ needs one D-lift at level 1 and corrections at levels 2, …, j + 1. So the number of calls is at most Σⱼ f_j(k) · (j + 1), where f_j(k) is the number of j-faces of Qₖ.

*Read:* §3.1 and the two paragraphs above, by `whitehead-evaluation-independent-reading-2026-12-23.md` (PR 4021). It could not break them. L-1 and L-2 are written in. Its T-1 to T-3 are gaps in the old face tower, and §3.1 removes them.

### 3.1 The clause in every dimension

*Added at the coordinator's request, so that adoption does not rest on k = 1 and k = 2. This replaces the face-by-face tower above, which is now an example of it. The idea: never correct faces one at a time. Instead, show that one map of groupoids, the boundary map R_k, has an evaluable point-lift, by closure properties that hold uniformly in k. Then contract once.*

**Liftable maps.** A map g : U → V of groupoids is **liftable** if there is an evaluator procedure that takes a closed canonical point v of V and returns a closed canonical point u of U with an identification g(u) ≡ v, by finitely many calls. It is **ω-liftable** if every iterated diagonal Dⁿ g, n ≥ 0, is liftable. Write N(g, n) for the number of point-clause calls (σ calls) that a lift along Dⁿ g makes.

**Lemma L (closure).** The following maps are ω-liftable.
1. *Identities,* with N = 0.
2. *Base changes.* Suppose g′ ≼ g by a square whose comparison inverse is a kernel term. To lift a point of V′ along g′: map it to V, lift it along g, and apply the comparison inverse. D commutes with base change by pullback pasting, so Dⁿ g′ ≼ Dⁿ g, and N(g′, n) = N(g, n).
3. *Retracts.* Suppose g′ is a retract of g in the arrow category. Lift along the section, then apply the retraction. D preserves retracts, so N(g′, n) = N(g, n).
4. *Gap maps of squares.* Let a square of groupoids have vertical maps g : U → V and g′ : U′ → V′, and horizontal maps r : U → U′ and s : V → V′. Its **gap map** is γ : U → V ×_{V′} U′. If g and g′ are ω-liftable, so is γ, with N(γ, n) = N(g, n) + N(g′, n + 1).
   - *Proof, n = 0.* A point of the target is (v, ℓ, h) with h : s(v) ≡ g′(ℓ).
   - Lift v along g to u, with δ : g(u) ≡ v.
   - The pair (r(u), ℓ) and the composite identification g′(r u) ≡ s(g u) ≡ s(v) ≡ g′(ℓ) (by δ and h) form a point of the target of D g′. Lift it to get ε : r(u) ≡ ℓ, with a 2-cell ω between g′(ε) and that composite.
   - Then (δ, ε, ω) is an identification γ(u) ≡ (v, ℓ, h) in the pullback.
   - *n ≥ 1.* D commutes with pullbacks, so Dⁿ γ is the gap map of the square of the Dⁿ's. Precisely, it is that gap map up to a comparison built from pullback cells. The comparison is a kernel term and costs no σ call (L-1 of `whitehead-evaluation-independent-reading-2026-12-23.md`). ∎
5. *Pullbacks.* The map between pullbacks of two cospans of ω-liftable maps h₁ → h₀ ← h₂ is ω-liftable, with N = N(h₁, n) + N(h₂, n) + N(h₀, n + 1). This is the same argument as 4: lift the two points separately, then join their images by a lift along D h₀.

**The base.** Let C^D_k(g) be g on the groupoids of maps out of the globe ⟦D_k⟧, and let C^∂_k(g) be g on the groupoids of maps out of ∂D_k.
- *(lifting).* Dⁿ(C_k f) ≃ gap_n(C_k f) is liftable by σ_{k,n}, so C_k f is ω-liftable with N = 1.
- *(detection).* C_k(f) ≃ Core(Aᵏ f), and Core commutes with D. So Dⁿ C_k f ≃ Core(Dⁿ Aᵏ f), and Dⁿ Aᵏ f ≼ f by composite squares, whose comparison inverses are kernel terms built from κ_A and κ_D. Then 2 applies over the cover, so N = 1.
- *Globes.* ⟦D_k⟧ is a retract of Q_k, by Prop. 5 of `cubes-in-place-of-disks.md`. So C^D_k f is a retract of C_k f and is ω-liftable by 3, with N = 1. The retraction holds only up to ≡, which is enough for 3. The section and the retraction are closed terms, built by recursion on the numeral k (L-2 of the independent reading).
- *Boundaries.* ∂D₀ = ∅, so C^∂_0 f is the identity of ⊤. ∂D_{k+1} is two copies of D_k glued along ∂D_k, so C^∂_{k+1} f is the map of pullbacks of C^D_k f → C^∂_k f ← C^D_k f. By 5 and induction, it is ω-liftable, with
  ```
  N^∂(0, n) = 0,      N^∂(k+1, n) = 2 + N^∂(k, n+1),      so  N^∂(k, n) = 2k.
  ```

**The boundary map.** The inclusion ∂D_k → D_k gives a square from C^D_k f to C^∂_k f. Its gap map is
```
R_k(f) : C^D_k(E) → C^D_k(B) ×_{C^∂_k(B)} C^∂_k(E).
```
A point of the target is a closed k-cell c of B, a closed boundary ℓ in E, and an identification h of f ∘ ℓ with ∂c. By 4, R_k(f) is liftable with N = 1 + 2k.

**The clause.** Let c be a closed canonical k-cell of B.
1. *Faces.* Recursively compute c⁻¹ at the two (k − 1)-faces of c, each together with its d-component, an identification of its image with the face. By induction (step 3) these values agree exactly on the common boundary, and so do their d-components. So they form a point ℓ of C^∂_k(E) and an identification h in C^∂_k(B).
2. *Lift.* Lift (c, ℓ, h) along R_k(f). This gives a k-cell x of E and an identification (δ, ε, ω) of R_k(x) with (c, ℓ, h). Here δ : f ∘ x ≡ c, ε : ∂x ≡ ℓ, and ω relates ∂δ to h along ε.
3. *Contract.* By (coh′) over a context with ≡-cells, contracted (sheet §4; `kernel-soundness.md` S.2, Lemmas V and W), a based identification can be contracted. Contract ε: this gives x′ with ∂x′ = ℓ as terms, so the cell type is right. Contract ω, one dimension up in C^D_k(B): this gives δ′ : f ∘ x′ ≡ c with ∂δ′ = h as terms. Return c⁻¹(c) := x′, with d-component δ′. *How the contraction is evaluated.* ε and ω are not cells between parallel cells: their components at the faces of ∂D_k have different boundaries. So step 3 is not a single whiskering. It is the transport "families are invariant under paths" for the family "k-cells with boundary ℓ", at the closed identification ε, and then the same at ω. This is a contracted (coh′) term, with ε and ω substituted at its contracted variables. That is the case `canonicity-algorithm.md` (fragment, closed cells c : t ≡ u) treats: closed ≡-cells enter only as entries at contracted variables, and need no value of their own. Internally, the contraction runs down the faces of ∂D_k, lowest dimension first. That is the face tower, done once by the kernel's own transport and not by hand.

Points are the case k = 0: ∂D₀ = ∅, so step 1 is empty, step 2 is the point clause, and step 3 does nothing.

**Termination and cost.** Step 2 makes 1 + 2k σ calls and finitely many evaluations of kernel terms. Step 3 evaluates contracted coherences, whose clause the evaluator already has (`canonicity-new-kernel-assembled.md`, the (coh′) rows). Step 1 recurses only to strictly smaller dimension. So the clause terminates at every closed cell. With memoisation of the faces it makes at most Σ_{j ≤ k} 2 · (1 + 2j) calls; without it, at most 2^{k+1}(1 + 2k). It is reducible: x′ lies over c by δ′. It agrees with the semantic inverse up to ≡, because lifts along an equivalence are unique.

*Why this is uniform.* The only facts about dimension that it uses are ∂D_{k+1} = D_k ⊔_{∂D_k} D_k, and that D_k is a retract of Q_k. Everything else is the closure Lemma L, which does not mention k.

*The examples above.* At k = 1, step 2 is the free lift together with the two D-lifts at the ends, and step 3 is the composite |θ₀|⁻¹ ; x ; |θ₁|. At k = 2 the "corrections" are the D-lifts of N^∂(1, 1) = 2 inside the gap map. The same clause run on cubes instead of globes gives the face tower that was written there first.


### 3.2 Cells of type ≡ (E-1 of `whitehead-by-coinduction-reading-2026-12-23.md`)

*Added 2026-12-23, after (fill) went on the sheet. The sheet's premise is i : Inv(Im(gap(Cube f)) → Lifts(Cube f)). It is (lifting) with the sphere index j as a second coordinate: σ_{k,j} is i⁻¹ at cube dimension k and sphere index j, S₀ = ∅.*

When does c⁻¹ meet a closed cell of type ≡? Closed ≡-cells need no value of their own. They enter only as legs and as entries at contracted variables (`canonicity-algorithm.md`, the fragment's closed cells c : t ≡ u). So c⁻¹ has to produce a cell of type ≡ of X only when one of these occurs in a closed term applied to c⁻¹. Step 3 of §3.1 is such a case, and so is the d-component.

**The clause.** Let θ be a closed cell of type ≡ in B, of dimension m in the groupoid of k-cubes. Its boundary is an (m − 1)-sphere of k-cubes and lower cells of type ≡, and c⁻¹ of it is already computed (recursion on m, as on k in §3.1). This gives:
- l : S_m ↓ ⊤ → Cube_k(X), the sphere of lifts;
- h : l ; Cube(f) ≡ the constant sphere at y, where y is a vertex of the boundary in Cube_k(B), and h is assembled from the d-components of the faces together with θ.

So (y, k, m, l, h) is a closed point of Lifts(Cube f). Evaluate σ_{k,m} there: by §3 the value is η(x, m). Its identification with (y, l, h) contains an identification of l with the constant sphere at x, lying over θ. That identification is a filling of l: a cell of type ≡ of dimension m in Cube_k(X), with boundary l up to the identification. Make the boundary exact by the contraction of §3.1 step 3, and return the result. *Wording from §7 of `whitehead-evaluation-independent-reading-2026-12-23.md`:*
- **Q-1.** The clause also returns its value's d-component. This is the part of the σ identification that lies over θ, made exact by the second contraction. The recursion's h uses the d-components of the cells of type ≡ in ∂θ.
- **Q-2.** c⁻¹ at a k-cube is computed cellwise, at globes of dimension ≤ k. This puts cubes into the (k, 0) part of the measure, since §3.1 is stated on globes.
- **Q-3.** The kernel's closed cells of type ≡ lie between parallel globes, not between cubes. So the lift is made in C^D_k f, which is a retract by Lemma L item 3 and L-2: go through i_k, then r_k, then contract the boundary. Cost and order are unchanged.
- *Paths between points* (k = 0, m = 1) are E-1's first case. b ≡ b′ with lifts e and e′ gives the sphere (e, e′) over b. σ_{0,1} joins e and e′ over the path.
- *Cost.* One σ call per cell, plus the recursion to the boundary and the contraction. Termination is by (k, m) in lexicographic order. Cubes of paths, that is cells of type ≡ between cubes, use both indices. That is the k and m above.
- *(detection).* The same clause, with the composite squares Dᵐ Aᵏ f ≼ f in place of σ_{k,m} (§3.1, the base).

## 5. The second form, (lifting)

(lifting) asks for one premise: σ, an inverse of the image projection of the map gap_n(C_k f) of groupoids over ℕ × ℕ. By Lemma 1 there, gap_n(C_k f) ≃ Dⁿ(C_k f).

- **Soundness in C and D.** The premise says that every Dⁿ(C_k f) is a cover. By Whitehead for spaces (R-1, R-2), each C_k f is an equivalence. Cubes detect (§1), so f is invertible. This is the same argument as §1 with the squares already unwound. ✓
- **Gluing.** The premise is one cover in Gl. The one-way argument of §2 applies unchanged. The comparisons are K1 for Core, and G preserving the cotensors by Q_k and by the spheres S_n. These are weighted limits, so G-1 gives them. ✓
- **Evaluation.** The clause of §3.1 holds with base N = 1 from σ_{k,n} directly. In the earlier form: the clause of §3 with σ_{k,n} in place of the squares:
  - the free lift of a k-cube c is σ_{k,0}(c);
  - the comparison of a j-face is σ_{j,1};
  - the corrections at level m are σ_{j,m}.
  
  No comparison inverses are evaluated, so the clause is shorter. The bound on calls and the termination argument are those of §3. ✓
- **The shared step.** In both forms every call ends in reading the label of a canonical point of a relative image. Everything else is evaluation of kernel terms. So the evaluator can fail for one form only if it fails for the other, and that would need a canonical point of M that is not some η(g). §3 excludes this.
- **Which to adopt, as far as this thread is concerned.** The two forms are equal on soundness and evaluation. (lifting) asks less of the checker: one inverse, and no square data. (detection) has no index. Neither one is preferred on metatheoretic grounds.

## 6. Rows if either form is adopted

| Column | Row |
|---|---|
| Soundness in C | §1: the companion's §5 with R-1 and R-3; for (lifting), §5 |
| Soundness in D | R-2 |
| Theorem R | componentwise. Covers, pullbacks, residuals and Core are computed pointwise in 𝒱^J, and Whitehead holds pointwise for diagrams of spaces |
| Canonicity | §2 for the glued value, §3 for the clause; for (lifting), §5 |
| Decidability | the premises are terms checked by their types, and nothing is searched (§6 of the companion) |
| Independence | the parametrised-spectra model (cube detection holds, detection fails) and 𝒩 (detection fails, since cube detection does). These are claimed in the proposal and not read here |

## 7. Items

| Item | Owner |
|---|---|
| A reader for §§3, 3.1 and 5: above all the canonical points of M, Lemma L 4, and the double contraction in step 3 of §3.1 | the coordinator is asked to name one |
| The rule rows of `kernel-soundness.md` S.2, `kernel-coverage.md`, `canonicity-algorithm.md` and `decidability-new-kernel.md`, once the sheet adopts a form | this thread (the rows are written in §6, so it is a copy) |
| The same premise in Rocq | "Move the formalization to Rocq" |
| The equivalence proofs (§§2–4 of the companion) and the design case | "Check the strict inner interchange proof" |
| The rows in `kernel-soundness.md` and `kernel-coverage.md`, if the sheet adopts the rule | this thread |
