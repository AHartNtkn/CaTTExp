# Check of `desc-cell-match.md`, and of the vertical cotensor lemma above degree one

*2026-12-22, by "Check kernel derivations and research answers", at the coordinator's request (gap G6, ledger E31, S59(a)). Read against `desc-cell-match.md` on main, which came in with PR 2389, and against `conjectures/answered/lax-straightening-all-functors-2026-12-22.md`: round 1, Response 2, §§1–3, and round 2, Response 2, §§2, 4, together with that round's verification. I did not have the Gepner–Heine papers. Where a step rests on one of their numbered results, I say so.*

**Verdicts.**
- **The vertical cotensor lemma, degree ≥ 2** (round 1, Response 2, §2, "Proof in higher degrees", with §3's passage from I to general K): **CORRECT WITH PRECISIONS V1–V4.** I checked the induction step in full. I also checked degree 2 by hand against the hom formula (3).
- **`desc-cell-match.md`:** **CORRECT WITH PRECISIONS D1–D4.** Every cited result is used only within the variance and the preservation conditions it covers (§2 below). None of the precisions changes a statement.

## 1. The induction in the vertical arrow lemma

**What the induction claims.** Fix n ≥ 2, and assume the lemma through dimension n − 1, for both variances. Then the hom of V_I Y between two vertical arrows a, b is a fibration over N = S(s, t) of the opposite variance, through dimension n − 1, whose distinguished cells are those whose ends and mixed cell pass. The recursive criterion (Fibrations Prop. 3.2.12) then lifts this to V_I Y through dimension n.

**The steps, checked.**
1. *The pieces of (3) are fibrations, and the legs preserve distinguished cells.*
   - M_ij = Y(x_i, z_j) → N is a fibration of the opposite variance. This is the recursive description of a fibration.
   - The maps (u, v) ↦ (va, bu) preserve distinguished cells, because whiskering by a, b does in Y. This is part of the same description.
   - V_I(M₀₁ → N) is a fibration through n − 1 by the induction hypothesis, applied to the fibration M₀₁ → N, with its evaluations preserving.
   - All three live over the one base N.
2. *Limits.* A limit of fibrations over a fixed base, along maps that preserve distinguished cells, is a fibration whose distinguished cells are detected by the projections. The response's argument is the standard one: the spaces of lifts are contractible, the transition maps carry lifts to lifts, and a limit of contractible spaces is contractible. It also cites Fibrations §3.3.
3. *The detected cells are the lemma's.* I checked n = 2 by hand. A 2-cell of V_I Y from (u, v, d) to (u′, v′, d′) has three components: α : u ⇒ u′ in M₀₀, β : v ⇒ v′ in M₁₁, and an arrow of V_I(M₀₁) from d to d′. That arrow has ends βa and bα, and its filler is the mixed 3-cell Θ. By step 2 it is distinguished iff α and β are distinguished, and the V_I(M₀₁)-arrow is distinguished. By degree one in M₀₁, the arrow is distinguished iff its ends βa and bα are distinguished, which is automatic by step 1, and Θ is invertible. That is exactly "both ends distinguished and the mixed cell invertible". The same bookkeeping, one level up, is the response's "iterated oriented hom formula".
4. *Whiskering in V_I Y by 1-cells.* This is the third input of the recursive criterion. See V2.
5. *General K* (§3).
   - Cubes come from (4), V_{K⊗L} ≃ V_K V_L, together with the lemma for coefficients V_L Y. That is legitimate, because the lemma is proved for every fibration.
   - The atomic test implies the full test, by the cube collapse and the closure statement Fibrations Prop. 4.3.6.
   - General K is a limit over the cubes mapping to K, by density (Fibrations Thm 2.2.29) and step 2. The transition maps preserve distinguished cells, as §3 shows.
   - The globe form of the test, which the note uses at K = Dᵏ and K = ∂Dᵏ, follows by restriction along the cube collapse.

**Precisions.**
- **V1 (handedness of the connecting factor).** The induction applies "the lemma" to the connecting factor of (3), and the lemma is stated for [I, –]_r only. The hom formula for oriented arrow objects alternates which end is fixed (see the reading of Fibrations Cor. 2.3.24 in `dj-over-l.md` Lemma A, and the period-2 alternation found in `reviews/cores-r6-partial-answer-check-2026-12-22.md` §1A). It may also land in the other handedness [I, –]_ℓ. The induction closes in either case:
  - Swapping the ends is harmless, because the test is symmetric in the two ends.
  - If the handedness flips, run the induction over both handednesses at once, so four cases with the two variances. The degree-one proof goes through verbatim for [I, –]_ℓ. Its lift square c₁a ≃ a′c₀ has an invertible filler, so its direction does not matter. The pullback-along-precomposition step uses only that [I, –] preserves pullbacks and that constant diagrams are natural, and both hold for either handedness.

  Which case holds is a reading of Cor. 2.3.24 that I could not do without the paper. The lemma holds either way.
- **V2 (why whiskering keeps the mixed cell invertible).** The response cites Prop. 4.3.6 and says that whiskering a comparison "uses only lower-dimensional whiskerings". The missing sentence is why the extra cells are invertible.
  - Whiskering a cell θ of the hom by a square (p, q, e) produces the whiskered mixed cell. It is pasted with the interchange of e and θ's end cell.
  - That interchange is the image, under the composition functor Y(z, w) × Y(x, z) → Y(x, w), of a cell of a **cartesian** product. So it is invertible.
  - Hence the whiskered mixed cell is invertible by closure (F2). No hypothesis on e is used, which matches the response's remark that e need not be distinguished.
- **V3 (the inputs of Prop. 3.2.12 are all present).** They are:
  - lifts of 1-cells: the degree-one proof;
  - homs that are fibrations of the opposite variance: step 1–3;
  - whiskering by 1-cells preserves distinguished cells: V2.

  The response names the criterion but not this list.
- **V4 (model).** The response works "in the complete (∞,ω) model". See D3 for how the note transfers this to C and D.

## 2. `desc-cell-match.md`: what each citation covers, and how it is used

| Input | What it covers | Where the note uses it | Within scope? |
|---|---|---|---|
| (I1) = R1 Resp. 2 (5) | V_K Y for a cocartesian or cartesian Y, any small K, with the vertex and mixed test, base change, and maps of fibrations | §3 step 1 at E′ over S and E′_x over γ(x); Lemma 2 at Y over A ⊗ I; step 4 at γ(v)*E′_y | yes: every Y is cocartesian, and K = Dᵏ, ∂Dᵏ |
| (I2) arrow test = R2 Resp. 2 §2 | invertibility of an arrow of the **lax** mapping object [P, –]_ℓ (right adjoint to P ⊗ –): vertices and mixed cells | Lemma 1 (c : K ⊗ I → M); Lemma 2 step 2, after currying P out | yes: both uses curry into [–, –]_ℓ (D1) |
| (I2) product test | A ⊗ T → Z factors through A × T iff the positive-positive mixed cells are invertible | Lemma 1 (K ⊗ I → K × I); Lemma 2 step 2 (K ⊗ I → K × I under P ⊗ –) | yes, with D1 |
| (I3) = R2 Resp. 2 (6)–(7) at K = ⊤ | descent for **preserving** maps E → F, with comparison paths in the space of **all** maps W_v → γ(v)*F_y | Part 1 step 2, at F = V_K E′ | yes. It is applied only to preserving maps, which respects the earlier round-2 restriction (R1 of `reviews/lax-straightening-round2-verification-2026-12-22.md`: cocartesian components only). The paths lie in the all-map space, which settles the note's §6 item 2 |
| (DESC-univ), and ⊗ K preserves colimits | full μ: E is the pseudo colimit of the pieces | Part 2 only | yes: Part 2 assumes a full μ |
| (tr-cc), (FIB-tr) | distinguished families with a given start are unique | Lemma 2 step 4 | yes |

**The note's §6 items.**
1. *Lemma 2 step 1: holds at every p, positive cells of P included.*
   - The composite P ⊗ K → Y₀ → A is constant in K. So the cell p ⊗ κ, with κ positive, lies over an identity cell of A.
   - (identity) ⊗ i is an identity cell of A ⊗ I.
   - So λ(ev(p, κ), i) is distinguished over an identity cell, hence invertible.

   This is what the factorisation in step 2 needs. By D1 it needs the cells at **all** p, not only the vertices.
2. *(I3)'s path lies in the all-map space: yes.* That is what the round-2 verification checked ("invertible in the core of the ambient all-map hom"). It is what Part 1 step 4 needs, because E_v need not preserve distinguished cells.
3. *(I1) in degree ≥ 2:* §1 above.

**Precisions.**
- **D1 (the factorisation under P ⊗ –).** Lemma 2 step 2 factors P ⊗ K ⊗ I → Y through P ⊗ (K × I). The cited product test is for A ⊗ T alone. Curry P out to get K ⊗ I → [P, Y]_ℓ, and apply the product test there. The cells to invert are mixed cells of [P, Y]_ℓ. By the arrow test, a cell there is invertible iff its values at the vertices of P and its mixed cells with the positive cells of P are invertible. Those are the cells (p, κ, i) for all p, which step 1 supplies. One sentence would close this.
- **D2 (inverses of cocartesian cells).** In §4, "(LIFT-inv) at R_μ … reflects invertibility" is proved inside the cc sub-(∞,ω)-categories. (LIFT-inv)'s premise is invertibility in Desc^μ, so the step also needs the cc cells to be closed under inverses. That holds by two-out-of-three on mixed cells:
  - the mixed cell of a composite is the pasting of the mixed cells with invertible interchanges (V2);
  - the mixed cells of an identity are identities;
  - so if θ is cc and invertible, its inverse is cc.
  
  Add the sentence.
- **D3 (models).** The cited theorems are stated by the responses "in the complete (∞,ω) model". §5 transfers them to D through the completeness of E′. Two remarks:
  - For this to be one argument, the invertibility in the tests must be read in E′. E′ is coinductively complete, so inductive and coinductive invertibility agree there (F1).
  - For values in C, §5's claim "the proof is in C, where the cited theorems are stated" should say which model Gepner–Heine use. If they use the coinductive one, the transfer runs in the other direction, by the same remark.
- **D4 (wording).** In (I1), "distinguished iff its values at the vertices of K are, and its mixed cells with positive cells of K are invertible" is (5) of the response. The response states its test on mixed cells with distinguished cells of X, in the right-hand side of (1). The note uses only the form in (5), which is right.

## 3. Consequence

G6 is closed at argument level, relative to V1's reading of Cor. 2.3.24 (either reading suffices) and to the cited Gepner–Heine results. (DESC_{k+1}), (DESC-cc) and (LIFT-inv) at R_μ hold, the last with D2, at a full μ for all cells and at a partial μ for cocartesian cells. E31's DESC rows no longer rest on an assumption.
