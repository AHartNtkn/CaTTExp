# Independent reading: the evaluation clause for detection by coinduction (S137) (2026-12-23)

*Thread "Review the conservativity reduction proof", at the coordinator's request, as the independent reader that §7 of [`whitehead-by-coinduction-soundness-canonicity-2026-12-23.md`](whitehead-by-coinduction-soundness-canonicity-2026-12-23.md) asks for (PR 4006). Since then the sheet has adopted the form (lifting) as (fill), in §6 of the first reading (PR 4012), so this reading is of the clause for (fill), and also for the derived (detection). It reads §§3, 3.1 and 5 there. §3.1, merged in PR 4010 while this reading was under way, gives the clause in every dimension and replaces the face-by-face tower. Those sections give the clause for the inverse c⁻¹ on closed cells, for (detection) of [`conjectures/outbox/whitehead-by-coinduction.md`](../conjectures/outbox/whitehead-by-coinduction.md) and for (lifting) of §3 of [`whitehead-by-coinduction-reading-2026-12-23.md`](whitehead-by-coinduction-reading-2026-12-23.md). I also read §6 of [`conjectures/outbox/whitehead-finite-families.md`](../conjectures/outbox/whitehead-finite-families.md). The aim was to break the claim that the inverse has a terminating clause. Argument level.*

## 0. Verdict

**I could not break it. With §3.1 the inverse has a terminating clause on every closed cell, in every dimension, with 1 + 2k cover calls per k-cell, plus the recursion to its faces.** Every call is either σ at a closed value, followed by reading a label, or the evaluation of a kernel or premise term at closed canonical values. Both terminate by the induction hypothesis.

| Point | Verdict |
|---|---|
| Points: reading the label of σ(b) | **holds**. It is consistent on ≡ in the sense canonicity needs, and it works for closed values in families (§1) |
| Lemma L, items 1–3 and 5 | **hold**. In item 3, retracts up to ≡ are enough (L-2) |
| Lemma L, item 4 (gap maps) | **holds**: (δ, ε, ω) is exactly an identification in the pullback. The step from n to n + 1 holds, with the comparison being a kernel term that costs no σ call (L-1) |
| The base: C_k f, C^D_k f, C^∂_k f ω-liftable, with N^∂(k, n) = 2k | **holds**. The recurrence is right, and so is N(R_k) = 1 + 2k |
| The clause, step 1: the faces agree on the common boundary | **holds**, because the invariant of step 3 (∂x′ = ℓ and ∂δ′ = h as terms) is carried by the induction. This is what the face-by-face tower lacked (§3, T-1) |
| The clause, step 3: the double contraction | **holds** (§3). Both are transports at closed ≡-cells in families whose types are syntactic in their boundary. The second family is that of cylinder top cells |
| The bounds | **hold**. The memoised one is slightly generous, and the one without memoisation is right |
| The superseded tower of §3 | had three gaps, T-1 to T-3 (§4). §3.1 removes all three, so they are recorded here only for the record |
| (lifting) | **holds the same way** (§5) |
| The shared step: closed points of the relative image are η(e) | **holds up to ≡**, which is enough. Transport in M makes no new points of the total object |

## 1. Points, ≡, and families

- *The value.* σ : Core(B) → M is a closed term, and σ(b) is a closed point of a first structure whose only point entry is η. By canonicity for first structures (read), σ(b) ≡ η(e) for a closed canonical e, which the evaluator outputs. Then p(e) ≡ proj(η e) ≡ proj(σ b) ≡ b. ✓
- **Does it respect ≡?** Not as a function on ≡-classes. For b ≡ b′, the labels of σ(b) and σ(b′) can be unrelated, since η(e) ≡ η(e′) in M holds for any two e and e′ in the same fibre, through the truncation cell, with no path e ≡ e′ in E. **Canonicity does not need more.**
  - The evaluator is a function on closed terms.
  - The image under c⁻¹ of a closed identification γ : b ≡ b′ is computed by the clause in dimension 1, with a D-lift of the pair (e, e′) over p(e) ≡ b ≡ b′ ≡ p(e′). That gives e ≡ e′ over γ.
  - So c⁻¹ is consistent on ≡, and its values agree with the semantic inverse up to ≡, by uniqueness of lifts.
- *Transport.* M → H is monic over a groupoid, so it is a family, and a closed term tr_γ(η e) can occur. In the total object it is ≡ η(e), joined by the lift of γ. So it has the label e, with fibre identification proj ∘ … ≡ b through γ. Reading labels off total-space values is therefore enough. No canonical form other than η is needed. This is the point at which a cubical evaluator needs extra canonical forms (hcomp, transp) for higher inductive types. Here it does not, because canonicity is only up to ≡.
- **Closed values in families.** A closed map V → M is in general not ≡ η ∘ g, because that would be a section. So the clause cannot read a label off a family V → Core(B). It does not need to:
  - A closed map V → E, or c⁻¹ ∘ c, is evaluated on the closed cells of V.
  - A cube, which is a Q_k-family, is turned into one point of B at another grade by the A-squares (§2). That is exactly what the squares are for, and why the evidence must include them.
  - For (lifting), σ is one map over ℕ × ℕ, evaluated at closed (k, n), which are numerals.
  - For (detection) over the word family, grades are closed words. ✓

## 2. Lemma L

- **Item 4, n = 0.** γ(u) = (g u, r u, κ_u), where κ is the cell of the square (an identity when it commutes as terms, as for R_k). An identification (v₁, ℓ₁, h₁) ≡ (v₂, ℓ₂, h₂) in V ×_{V′} U′ is a triple (α, β, θ), with θ a 2-cell h₁ ; g′β ≡ sα ; h₂.
  - With α = δ and β = ε, the 2-cell needed is κ_u ; g′ε ≡ sδ ; h.
  - The D g′-lift is made at the composite κ_u⁻¹ ; sδ ; h. So its 2-cell ω is that 2-cell, up to a kernel-term reassociation. ✓
- **L-1, item 4 for n ≥ 1.** Dγ : U → U ×_P U, where P is the target of γ. A point of its target is (u₁, u₂) with (α, β, θ) : γu₁ ≡ γu₂. That is a point of (U ×_V U) ×_{U′ ×_{V′} U′} U′, the gap target of the square from D g to D g′, whose horizontal maps are r and r ×_s r.
  - So Dγ is that gap map up to a comparison built from pullback cells, a kernel term that costs no σ call.
  - The count N(γ, n) = N(g, n) + N(g′, n + 1) follows by applying n = 0 to (Dⁿg, Dⁿg′). It uses all of g′'s diagonals, which is why ω-liftable is the right notion. ✓
- **L-2, item 3.** The retraction of Prop. 5 of `cubes-in-place-of-disks.md` holds only up to ≡, since r s ≡ 1 is Σ_R(q s_n) ≡ 1. That is enough: the lift along g′ is r(u), with g′(r u) ≡ r(g u) ≡ r(s v′) ≡ v′. The last identification is a kernel term at no σ cost, and D preserves retracts up to ≡. The section and the retraction are closed terms built by recursion on the numeral k (C-2 of that note), so they can be evaluated at closed k. ✓
- **Item 5 and the boundaries.** Maps out of a polygraph pushout into a groupoid form the pullback, because Core preserves pullbacks. So C^∂_{k+1} f is the map of pullbacks of the cospan C^D_k f → C^∂_k f ← C^D_k f. This gives N^∂(k + 1, n) = 2N^D(k, n) + N^∂(k, n + 1) = 2 + N^∂(k, n + 1). The point is that N^D(k, n) = 1 for every n. With N^∂(0, n) = 0, this gives N^∂(k, n) = 2k, and so N(R_k, 0) = N^D(k, 0) + N^∂(k, 1) = 1 + 2k. ✓
- **The base for (detection).** Dⁿ(Aᵏ f) ≼ f is obtained by base change of the D-square along the composite A-square, and Core preserves pullbacks. So item 2 over σ gives N = 1. ✓

## 3. The clause of §3.1

- **Step 1.** For a globe c, s c and t c have the same boundary as terms, by globularity. By the induction hypothesis the clause's values at them have boundaries exactly c⁻¹(∂ s c) = c⁻¹(∂ t c), and the same holds for their d-components. So ℓ is a point of C^∂_k(E) as terms, and h is an identification in C^∂_k(B). This is the invariant that T-1 asks for, and step 3 restores it at each dimension. ✓
- **Step 2.** R_k is a gap map whose square commutes as terms, f ∘ ∂x = ∂(f ∘ x). ✓
- **Step 3, first contraction.** A k-cell's type is its boundary, so transport along ε : ∂x ≡ ℓ is a contracted (coh′) term of type ⟦ℓ⟧. It is applied to x, with ε at its contracted variables. ✓
- **Step 3, second contraction.** An identification δ in C^D_k(B) between globes with different boundaries is a cylinder: components over the faces of ∂D_k, and a top cell whose type is a composite of those components with the two globes. After the first contraction, δ composed with the transport path is such a cylinder, between f ∘ x′ and c. Its boundary part is related to h by ω. Transport of the top cell along ω is again a contracted (coh′) term, and its type is syntactic in the components. So ∂δ′ = h as terms. ✓
- **The contracted terms are values.** These are the closed ≡-cells at contracted variables that the fragment of `canonicity-algorithm.md` covers, so no new clause is needed. ✓
- **The bounds.** A k-globe has two faces in each dimension j < k. With memoisation the count is Σ_{j<k} 2(1 + 2j) + (1 + 2k), which is under the stated Σ_{j≤k} 2(1 + 2j). Without memoisation, T(k) = 2T(k − 1) + 1 + 2k, and T(k) ≤ 2^{k+1}(1 + 2k) by induction. ✓
- **Termination.** The recursion is on dimension only. No call to σ or to a premise is made at a value that the clause itself produced at the same dimension. ✓

## 4. The superseded tower (T-1 to T-3)

These are the gaps in the face-by-face tower of §3 as first written, kept for the record. §3.1 removes all three.
- **T-1.** The k = 2 text says ψ₀ and θ₀ lie over "the same identification of their images". They do so only up to the 2-cell relating h_u|_v to h_v. The invariant has to carry the d-components with exact boundaries, as §3.1 step 1 does.
- **T-2.** The corrections are indexed by chains of faces, not by faces times levels, so the count Σⱼ f_j(k)(j + 1) was too small. It was still bounded in k.
- **T-3.** Restricting a cube lift to a globe also needs the globe's boundary corrected. §3.1 works with globes directly and uses the retraction only for liftability, not for values.

**On §6 of [`whitehead-by-coinduction-reading-2026-12-23.md`](whitehead-by-coinduction-reading-2026-12-23.md).** That reading finds that ψ₀ and θ₀ lie over the same identification of images. I find T-1: they do so only up to a 2-cell. This no longer matters, because §3.1 replaces the tower. Its E-1, the clause at closed cells of type ≡, is the case in the bullet on ≡ in §1 above, and §3.1 covers it with ∂D₁ and k = 1. It agrees with E-1.

## 5. (lifting)

σ_{k,n} is the inverse of the image projection of gap_n(C_k f). A Dᵐ-lift at a j-face has to be written as a point of the target of gap_m(C_j f), through the equivalence gap_m ≃ Dᵐ of Lemma 1 at the numeral m. That is a closed composite, so it can be evaluated. G-1 of the independent reading, which avoids Dⁿ as a family, does not affect this, since evaluation needs only the instance at a numeral. Then the base of Lemma L is σ_{k,n}, so N = 1, and the clause of §3.1 runs unchanged. ✓

## 6. Items

| Item | Owner |
|---|---|
| L-1 and L-2 as one sentence each in §3.1. Then, if a form is adopted, the clause of §3.1 in the rows of `canonicity-algorithm.md` | "Prove the whole kernel sound" |
| None for the equivalence proofs. The evaluation question no longer stands in the way of adoption | "Check the strict inner interchange proof" (informed) |

## 7. Second reading: §3.2 (cells of type ≡) and the rows for (fill)

*Added the same day, at the coordinator's request, after PRs 4025 and 4027. It is checked against the sheet's text, `spec/kernel-summary.md` §8: i : Inv(Im(gap(Cube f)) → Lifts(Cube f)), with S, Lifts and Im as defined there.*

**Verdict: §3.2 holds, and the order (cube dimension, then sphere dimension) decreases on every call. The rows match the sheet. There are three points of wording, Q-1 to Q-3, and none is a gap in the argument.**

- **The point of Lifts.** For a closed θ of dimension m in Cube_k(B), the tuple (y, k, m, l, h) is a fibre point of Lifts(Cube f) over the index m: y is a k-cube, l : S_m → Cube_k(X), and h : l ; Cube f ≡ const y. That is the sheet's ∀(y, j, l, h) at W = ⊤, with j = m. S_m is the sphere of dimension m − 1, so S₁ is the two endpoints of a path, as §3.2 uses. h comes from the d-components of ∂θ, contracted to the vertex y through θ itself. ✓
- **The value.** σ_{k,m}(y, l, h) is ≡ η(x, m), by §1 above with η : Cube(X) × ℕ → M. Its identification with (y, l, h) in Lifts consists of a path x ↦ y over Cube f and a null-homotopy of l at x, lying over h. A null-homotopy of an (m − 1)-sphere is an m-cell with boundary l, up to the contraction of §3.1 step 3. ✓
- **Q-1.** The recursion's h uses the d-components of the cells of type ≡ in ∂θ. So the clause also has to return the d-component of its value. That is the part of the same identification that lies over θ, made exact by the second contraction of §3.1 step 3. §3.2 says "lying over θ", and it should say that this is returned too.
- **The order.** The measure is (k, m), compared lexicographically, on ℕ × ℕ.
  - A call at (k, m) with m ≥ 1 recurses to ∂θ. Its cells of type ≡ are at (k, m′) with m′ < m, and its k-cubes are at (k, 0).
  - A call at (k, 0) is the clause of §3.1. It recurses only to faces, at (k′, 0) with k′ < k.
  - σ and the premise terms are evaluations, not recursive calls.
  
  So every call decreases, and the order is well founded. ✓
- **Q-2.** §3.1 is stated on globes, but the measure in §3.2 is on cubes. A closed k-cube is a finite tuple of cells, since Q_k is a finite polygraph. c⁻¹ at it is computed cellwise, at globes of dimension ≤ k, and each of those is at (k′ ≤ k, 0). One sentence saying so makes the measure exact.
- **Q-3.** The kernel's closed cells of type ≡ are between parallel cells (or points), which are globes and not cubes. For these, lift in C^D_k f, which is a retract of C_k f by Lemma L item 3 and L-2. This is one σ call at (k, m) after the section i_k, then the retraction r_k, then the contraction that makes the boundary components exact (identities on the common boundary). The cost and the order are the same. This is T-3 again, one level up.
- *Cost.* One σ call per cell of type ≡, plus the recursion and the contractions, as §3.2 says. ✓
- *(detection).* Using the squares Dᵐ Aᵏ f ≼ f in place of σ_{k,m} is the base of Lemma L. ✓

**The rows for (fill)** in `kernel-soundness.md` (§8, §11 and the S137 sheet rows), `kernel-coverage.md` §8, `canonicity-algorithm.md` (the Inv row and the (fill) bullet) and `decidability-new-kernel.md` (the table and §5.1).
- *Premise.* Each row states it as on the sheet: i : Inv(Im(gap(Cube f)) → Lifts(Cube f)). ✓
- *Pieces.* S is a first signature with four entries (p, n, s, c), Im has two (η, t), and Lifts is a last structure with source S ↓ W. Arity fixed and nothing searched. ✓
- *Evaluation at a point.* i⁻¹ at (y, 0, 0), that is the 0-cube at sphere index 0, gives η(x) with label x. ✓
- *Independence by 𝒩.* 𝒩 fails (cubes), and (fill) gives (cubes), so 𝒩 fails (fill). ✓
- *Soundness in C and D.* By R-1 to R-3. ✓
- *Derived (cubes) and Whitehead for groupoids.* In §11. ✓
- *The wording of the canonicity row.* "one call at sphere index m" should say "at cube dimension k and sphere index m" (Q-3), since σ is indexed by both.

| Item | Owner |
|---|---|
| Q-1 to Q-3, one sentence each in §3.2, and "at (k, m)" in the canonicity row | "Prove the whole kernel sound" |
