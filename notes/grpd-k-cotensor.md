# `grpd_k` as its cotensor datum, at every k (kernels K_A and K_B)

*2026-12-22, thread "Derive groupoid marks from the core". **Checked 2026-12-22 (`reviews/grpd-k-cotensor-check-2026-12-22.md`, PR 2302): correct.** Lemmas R and U, (GRPD-intro), (O-init), the retract lemma and §9 hold, and (OBJ-gap) is sound with its canonicity row. The fixes from the check are applied. Items G and H are now derived (`reviews/globe-test-gt-check-2026-12-22.md` §§2–3, second reading `reviews/gt-prime-second-reading-2026-12-22.md`), so no new mark rule remains. Ledger S78 and S90. This is precondition 2 of `groupoid-core.md` §1.30. The target is now K_A, with no SUB at all. §§1–8 were written for K_B, where k ≥ 2 moves to the cotensor datum, and they carry over to K_A unchanged. §9 adds k = 1, which K_A also moves to the cotensor datum. The note gives the exact clauses and goes through every rule that reads or concludes `grpd_k`. It is at argument level. Markers follow `universe-free-principles.md`.*

## 0. Outcome

1. **Definition (§1).** For k ≥ 2, `(C : ⋆)^{grpd_k}` is the telescope `C : ⋆, s_C : C_kC → C_{k−1}C, (ε_C : d_C ∘ s_C ⇒ 1_{C_kC})^{inv}`. Here C_jC is the lax cotensor [⟦Dʲ⟧, C] and d_C is restriction along the collapse σ_k : Dᵏ → Dᵏ⁻¹. No SUB object occurs. In K_B `grpd_1` stays the SUB datum. In K_A, the target, `grpd_1` is the same cotensor datum at k = 1 (§9).
2. **One cell carries the whole datum (§2).**
   - Lemma R: every datum has s_C ≅ r_C, where r_C is restriction along the source face, so d_C is an equivalence.
   - Lemma U: C has the datum iff the universal level-k cell u_C of 𝒦(C_kC, C) is `inv`.
3. **(GRPD-intro) keeps its premise (§3).** The premise is still "a generic level-k cell α of 𝒦(X, C) is `inv`". Only the conclusion changes: it is now the canonical datum (r_C, κ_C), by a substitution at X := C_kC, α := u_C, and no longer SUB-uni at 1_C. Every concluder that reaches `grpd_k` through (GRPD-intro) therefore keeps its proof: (T-lim), (T-hom), residuals by free shapes, (T-hom-pt), (O-init), and the entailments.
   - Exception: the premise restricted by (GLB) cannot be instantiated at C_kC. That form is **derived** by another route, through homs, at every k ≥ 1 (`reviews/globe-test-gt-check-2026-12-22.md` §3, read a second time in `reviews/gt-prime-second-reading-2026-12-22.md`). See §3, item G.
4. **(OBJ-k) stays admissible (§4).**
   - At level k it follows in three steps from Lemma U.
   - At levels j > k it follows from the upward step of `grpd-datum.md` §7.1.4 item 3′, whose one lemma (K2) is closed in house as (K2′).
   - At a shape input that is not in the rightmost gap it is admissible when the inputs to the right of the slot are free objects on computads, and for any inputs on the left. For a general input on the right it is derived at k = 2, through the gap mark's target clause. At k ≥ 3 none of my routes worked. It is **derived** at every k ≥ 2 by Theorem GT′ (`reviews/globe-test-gt-check-2026-12-22.md` §2, read a second time in `reviews/gt-prime-second-reading-2026-12-22.md`). So (OBJ-gap) is not a rule. The clause, its soundness and its canonicity row stay in §4 as the statement that is derived (item H). Today it is admissible through (SUB-tail) at every gap on the k-core, which K_B removes for k ≥ 2.
5. **INIT carriers (§5).**
   - A `grpd_k` carrier, k ≥ 2, unfolds to an (OP) s_X : C_kX → C_{k−1}X and an `inv` (CELL) ε_X. Both are ordinary entry forms: the source is a finite limit of the sort, and the target is `lim`.
   - Option A's Sub target-class entry is then needed only for the core (k = 1) in K_B. In K_A it goes entirely (§9).
   - (O-init) is (GRPD-intro) at μΔ, proved by `grpd-datum.md` §7.1.1 (v) steps 1–4 with the level-k use rule of X in place of (SUB-tail).
   - (PW-mark) needs A/⟦Dʲ⟧ `grpd_k`, which holds by the shape case of §4.
   - (O-colim) and (O-init-g) go through the closure theorem at h := 1_L (§9). The route through T_k and the retract lemma (§6) also works, given t_k monic.
6. **Nothing becomes unsound.** The new datum and the SUB datum are both properties with the same models (C ∈ Cat_{k−1}). So every reader's soundness proof, which uses only the semantic content of the mark, is unchanged. What changes is which readers are *admissible* from the datum. The table in §7 gives this, rule by rule.

## 1. Definition

Write C_jY := [⟦Dʲ⟧, Y], the lax cotensor of chapter 8: maps W → C_jY are maps W ⊗ Dʲ → Y, and level-j cells of 𝒦(W, Y) are the same thing. Write σ_k : Dᵏ → Dᵏ⁻¹ for the collapse and ∂⁻ : Dᵏ⁻¹ → Dᵏ for the source face. Then σ_k ∘ ∂⁻ = 1. The shape maps act contravariantly (lim's Λ, chapter 6):
```
d_Y := C(σ_k) : C_{k−1}Y → C_kY        degenerate cells
r_Y := C(∂⁻)  : C_kY → C_{k−1}Y        source faces
ζ_Y : r_Y ∘ d_Y ≅ 1                    the functoriality cell of C(σ_k ∘ ∂⁻) = C(1); inv (LAM-inv on coherence components)
```
For k ≥ 2:
```
(C : ⋆)^{grpd_k}  :=  C : ⋆,   s_C : C_kC → C_{k−1}C,   (ε_C : d_C ∘ s_C ⇒ 1_{C_kC})^{inv}
```
This is `grpd-datum.md` §7.1.4 item 2, the case B = ⊤ of the relative datum: C_j⊤ = ⊤, so P_p = C_kC and c_p = d_C. The researchers' answer, checked and filed, shows that the datum exists iff C ∈ Cat_{k−1}, and that its space is contractible (§7.1.4). For k = 1 the same form reads s : [⟦D¹⟧, C] → C. K_B does not use that form. `grpd_1` stays `s_C : C → C^{≃1}, ε_C : ι ∘ s_C ⇒ 1` over SUB's core.

## 2. Two lemmas on the datum

**Lemma R (s ≅ r) [argued].** Given a datum (s_C, ε_C), there is an `inv` cell s_C ≅ r_C, and so an `inv` cell s_C ∘ d_C ≅ 1. Hence d_C is an equivalence with inverse s_C.

*Proof.* s_C ≅ r_C ∘ d_C ∘ s_C by ζ⁻¹ whiskered by s_C, and r_C ∘ d_C ∘ s_C ≅ r_C by r_C whiskered by ε_C. Both cells are `inv`, by (DES-inv) and (INV-fac), and so is their composite, by (OP-inv). Then s_C ∘ d_C ≅ r_C ∘ d_C ≅ 1 by this cell whiskered by d_C, followed by ζ. ∎

So the datum can always be replaced by the canonical pair (r_C, κ_C) below. This is the syntactic shadow of "s ≃ r, the restriction along a face" in the answer.

**The canonical cell κ_C.** There is a map of shapes ρ_k : ⟦D¹⟧ ⊗ ⟦Dᵏ⟧ → ⟦Dᵏ⟧ with ρ_k ∘ (0 ⊗ 1) = ∂⁻ ∘ σ_k and ρ_k ∘ (1 ⊗ 1) = 1, the contraction of Dᵏ onto its source face. It is a substitution out of the tensor's computad (chapter 5), and it sends each generator e₁ ⊗ x as follows:
- x a generator of the source face, or of lower dimension: to an identity or a unitor;
- x the target (k−1)-generator: to the top generator e_k, conjugated by unitors;
- x = e_k: to a unitor coherence.

κ_C : d_C ∘ r_C ⇒ 1_{C_kC} is C(ρ_k) read as a 1-cell of 𝒦(C_kC, C_kC). Equivalently, it is lim's Λ on cells, in horn form, of the cylinder whose components are the images above, with u_C in place of e_k. Here u_C is the universal level-k cell of 𝒦(C_kC, C), the evaluation C_kC ⊗ Dᵏ → C.

**Lemma U [argued].** The following are equivalent, each implication being a kernel derivation:
(a) C has a datum (s_C, ε_C);
(b) u_C is `inv` (bare or by evidence);
(c) κ_C is `inv`.

*Proof.*
- (c ⇒ a): take (r_C, κ_C).
- (b ⇒ c): the components of κ_C are coherence-case cells and one conjugate of u_C. (LAM-inv) makes κ_C `inv`, with an evidenced premise when u_C is `inv` only by evidence (spec §3.3, "Evidence at premises").
- (a ⇒ b): ε_C is an `inv` 1-cell into the cotensor C_kC. Its component at each generator of Dᵏ is a Gray cell with ε_C as a factor of dimension 1, so it is `inv` by (INV-fac). Read as a cylinder of k-cells of 𝒦(C_kC, C), ε_C therefore joins ev ∘ (d_C s_C ⊗ 1) to u_C by an `inv` cylinder. Its source is a degenerate cell, which is `inv`: it is conjugate by lim's β to the identity coherence of a (k−1)-cell, `inv` by (COH-inv). So u_C is `inv` by evidence, by (S-conj). ∎

## 3. (GRPD-intro)

```
(GRPD-intro)   Γ ⊢ C : ⋆,     Γ, X : ⋆, α : a generic level-k cell of 𝒦(X, C) ⊢ α inv     (bare or by evidence)
               ⟹  C grpd_k,  with datum s_C := r_C,  ε_C := κ_C
```
*Derivation.* Substitute X := C_kC, α := u_C into the premise. This gives u_C `inv`, and Lemma U (b ⇒ c) gives κ_C `inv`. As before, the rule is a substitution, now without SUB-uni.

The premise is word for word the tail premise of SUB-uni at 1_C, which the present (GRPD-intro) uses (spec §3.9). So every derivation that ends in (GRPD-intro) keeps its proof of the premise. Only the last step changes.

**Open item G: the (GLB) form.** (GLB) lets the premise be proved only for X := U ⊗ 𝔻_n with U `grpd_1`. That premise cannot be instantiated at X := C_kC, so the derivation above does not apply. Today the (GLB) form is SUB-uni's tail premise, whose soundness is semantic (`grpd-locality.md` §9.3′). Under K_B, at k ≥ 2, there are three options:
- (i) keep (GLB)-(GRPD-intro) at k ≥ 2 as a primitive intro, sound by §9.3′. This costs one rule.
- (ii) route it through T_k's lifting rule, if that rule has a (GLB) form. This is not known.
- (iii) restrict (GLB) to the core profile (k = 1) and check that every use of the (GLB) form is at k = 1. *Ruled out by the check:* `k-core-closure.md` §3 (K1) uses (GLB-Σ) at every k ≥ 2.
- (iv) **Derived, closed.** `reviews/globe-test-gt-check-2026-12-22.md` §3 proves it through homs: (MIX-intro) with (GLB) at k = 1, then T1 of `k-core-theorem.md` at k ≥ 2. It uses no (S1), SUB, k-core theorem or `grpd_j` for j ≥ 2. Read a second time in `reviews/gt-prime-second-reading-2026-12-22.md`. (GLB) stays primitive only in (MIX-intro). The relative form (GRPD-intro-rel) with (GLB) is not covered: it still needs (S1), owned by "Verify coherence for homwise Steiner diagrams".

The uses named in the spec are (MIX-intro) and the cores line's cut one, which is at k = 1 (spec §3.9, *Why the groupoid parameter*). So (iii) looks enough, but I have not checked every use.

## 4. The use rule (OBJ-k) and its relatives

**Level k [argued].** Let θ be a level-k cell of 𝒦(W, C), with transpose θ̂ : W → C_kC. Then θ ≅ u_C ∘ (θ̂ ⊗ 1) by lim's β, which is `inv`. The right side is the whisker of u_C by θ̂. Lemma U (a ⇒ b) makes u_C `inv`, so the whisker is `inv` by (INV-fac). So θ is `inv` by evidence, by (S-conj). This is `grpd-datum.md` §7.1.4 item 3's "immediate" case, with the universal cell made explicit.

**Levels j > k [argued, checked relative to Lemma F].** `grpd-datum.md` §7.1.4 item 3′, at B = ⊤:
- Let c_j := d_j : C_{j−1}C → C_jC.
- Show by induction on j ≥ k that c_j is an equivalence, using (K1) cotensor functoriality, (K2) the suspension decomposition C_{j+1}Y ≃ C_I C_jY ×_{C_E C_jY} C_E Y, and (K3) limits of equivalences.
- (K2) is closed in house as (K2′), generator-wise lid transport. It is checked at argument level relative to Lemma F at every m (Agda has m ≤ 2) and to the action N (`reviews/k2-prime-lid-transport-check-2026-12-22.md`).
- Then argue at level j as at level k, with c_j's inverse.

Two points from §7.1.4 carry over unchanged:
- (S-conj) accepts evidenced cylinders, so the bareness of ε_j is no longer needed for the absolute mark.
- When θ ▹ p is `inv` only by evidence, the relative point needs evidence at lim's Λ premise. This applies to the relative mark only (§8).

**(OBJ-seg).** It is (OBJ-k) followed by Lemma 2.1, so it is unchanged.

**F(Δ, μ) in (COH).** "Cells of hom-dimension ≥ k into a `grpd_k` object are inverted" is (OBJ-k) read inside 𝔉(Δ), so it is unchanged.

**Shape inputs in other gaps (chapter 8 §8.1).** A cell (Z, ⟦Dᵐ⟧, Z′ ▸ C) is `inv` iff its full currying, an m-cell of 𝒦(⊤, Z\(C/Z′)), is `inv`. So the gap reading is admissible as soon as Z\(C/Z′) is `grpd_k`.
- *Z′ the free object ⟦Θ⟧ on a finite computad [argued].* C/⟦Θ⟧ is the lax limit of the constant diagram C over Θ° (chapter 6, §6.5, through the shape-pair row). A level-k cell α of 𝒦(X, C/⟦Θ⟧) has as components, at the generators t of Θ of dimension d, cells of 𝒦(X, C) of level k + d. These are `inv` by (OBJ-k) at level k + d, which needs the upward step. Then α ≅ Λ(components) by lim's η in horn form, which is `inv` by (LAM-inv). So α is `inv` by (S-conj), and (GRPD-intro) gives C/⟦Θ⟧ `grpd_k`. The same argument applies to ⟦Θ⟧\C on the left. This covers C_jC = C/⟦Dʲ⟧, which is what (PW-mark) and (T-exp) at shapes use.
- *Z a general object on the left.* This reduces to the last gap: Z\[⟦Dᵏ⟧, C] ≃ [⟦Dᵏ⟧, Z\C], which is derivable from the rows (`reviews/core-without-sub-check-2026-12-22.md` §5).
- *Z′ a general object on the right: not derived; stated as a rule (item H).* The reading at (X, ⟦Dʲ⟧, X′ ▸ C) needs C ⊥ W ⊗ σ_k ⊗ V for every W and every V. The datum gives only V = ⊤. Every route I tried needs that orthogonality somewhere else in the same form:
  1. *Through (GRPD-intro) on C/X′.* Its premise is a generic level-k cell of 𝒦(Y, C/X′), which is again a cell in an inner gap. This is circular.
  2. *Through components, as for ⟦Θ⟧.* A general X′ has no generators.
  3. *Through the target clause of the gap mark.* For (X, ⟦Dʲ⟧ | X′) with X, X′ arbitrary, the blocks are only `linv_1`, so the clause needs C `grpd_2`. At k = 2 this works, so **(OBJ-gap) at k = 2 is derived**. The target clause at p = q = 1 gives mix(X, ⟦Dʲ⟧ | X′). Then the review's §4 steps 3–4 apply: swap, restrict along κ, the last-gap reading at j ≥ 2, uniqueness in (×-out), then (S-conj). At k ≥ 3 it fails, because "the target clause gives mix(X, ⟦Dᵏ⟧ | X′) only when p + q ≥ k" (§5 there), and the blocks here are only `linv_1`.
  4. *Through (EQ-pt) on d_V : C/(Dᵏ⁻¹ ⊗ V) → C/(Dᵏ ⊗ V).* Points lift only if (⟦Dᵏ⟧, V ▸ C), a cell in the *first* gap, is joined to a degenerate one. That is the same reading again, at W = ⊤. Full faithfulness is the same statement one level up, for C/I over C × C, so the induction does not end (the review found the same).
  5. *Through density (D)^k,* presenting V as the colimit of its globes for Cat_{k−1}-valued maps. This would give C/V ≃ lim C/⟦Dᵈ⟧, and the shape case would finish. But (D)^k as derived from (EQ-pt) is about maps *into* the k-core, (D)^k of `collage-rule.md` §0 item 5. It does not present V by globes inside a residual. I see no way to make it do so without the orthogonality above.

  **Resolved: derived at every k ≥ 2** by Theorem GT′ (`reviews/globe-test-gt-check-2026-12-22.md` §2, with h := 1_C and B := ⊤, from the use rule at the last gap for every W), read a second time in `reviews/gt-prime-second-reading-2026-12-22.md`. The proof uses cubes on the right of the slot and then (EQ-pt). The clause below is the statement it derives. Its soundness and canonicity rows are kept as a cross-check, and it is not a rule:
```
(OBJ-gap)   C grpd_k  (k ≥ 3),   t : (X, ⟦Dʲ⟧, X′ ▸ C)  a cell at a shape input in any gap,  j ≥ k   ⟹   t inv
```
  - *Form.* It concludes a mark on a cell, read off the target and the slot's dimension, as (SUB-tail) at gaps did. So "object-level invertibility enters the kernel only through cell clauses" (`grpd-datum.md` §6) still holds, and no object mark becomes primitive. It replaces (SUB-tail)'s gap reading on the k-cores, k ≥ 2, so the count of primitive clauses is unchanged. It is admissible at the last gap, at X′ = ⟦Θ⟧, for inputs on the left, and at k ≤ 2: through §4, the shape case, route 3, and the review's §§4–5.
  - *Soundness.* The datum holds iff C ∈ Cat_{k−1} (§1). Cat_{k−1} is an exponential ideal for both Gray homs (Campion, Cor. 3.15, as spec §8.1 cites for the present gap reading), so C/X′ ∈ Cat_{k−1}, and the full currying of t, a j-cell into X\(C/X′), is invertible. This is the soundness argument of the present reading, which reads the same semantic content.
  - *Canonicity row [sketch].* The conclusion is a mark, as in row 48 and the (EQ-pt) row (`collage-rule.md` §5). In the gluing, t̃ is `inv` iff t is `inv` in the syntax and |t̃| is invertible on totals. The syntax half is the rule. For the totals half, G and the totals preserve lax cotensors and finite limits, since these are limits represented at every level. So the glued datum on C̃ gives |C̃| the datum, and |C̃| ∈ Cat_{k−1} by soundness in the model. Then |t̃| is invertible by the soundness argument above. As for (EQ-pt), no lift has to be chosen, because `inv` data are unique up to contractible choice.
  - *Decidability.* The test is syntactic (the slot's dimension and the target's mark), so the judgment gets no new search.
  - *Evidence.* The conclusion is the judgment `!`. A substitution that sends C to an object with only a datum goes through (S-sub), as for (OBJ-k).

**The gap mark's target clause.** The clause (Z `grpd_{p+q}` ⟹ t mix(P|Q)) reads the atom and is sound by Theorem 1.3 of the gray-cartesian locality answer. It was not derived from the datum before, and it is not now. Its soundness is unchanged. Its most common instance is p = q = 1, that is `grpd_2`, through the product row of §9.6, so that instance now reads a cotensor datum.

## 5. INIT carriers marked `grpd_k`, k ≥ 2

**The entries.** On an unbased sort X, or one whose base carries the mark, `grpd_k` unfolds to:
```
s_X : C_kX → C_{k−1}X                       an (OP)
ε_X : d_X ∘ s_X ⇒ 1_{C_kX},  inv            a (CELL)
```
- *Entry forms (spec §9.3).* The source C_kX is a finite lax limit of the sort, so it is `acc` (finite limits commute with filtered colimits) and `lim`. The target is `lim`. d_X is a term over Δ (lim's Λ), so it may occur in the boundary of a (CELL). Base parts:
  - on an unbased sort, trivial, since C_j⊤ = ⊤;
  - over a base B carrying the mark, d♭ := s_B and β♭ := ε_B, as `grpd-datum.md` §7.1.4 item 1 says.
- *Marks.* "inv on a CELL: β♭ inv" holds in both cases.
- *What goes.* For k ≥ 2, Option A's Sub target-class entry (§7.1.1 (i)), its cone-target entry ((iii)) and the structure-map extension for ι ((iv)) are no longer used by `grpd_k`. They stay for the core, that is for `grpd_1` and `⋆^{≤0}`.
  - This also sidesteps PR 2232 §3(b) for k ≥ 2. That issue concerns the target of s_X when the core is not a SUB object.
  - For k = 1 under K_B the target is still Sub(X; ; inv), which `lim` lists, so that issue does not arise.

**(O-init) at k ≥ 2 [argued].** μΔ `grpd_k` is (GRPD-intro) at μΔ. Its premise is `grpd-datum.md` §7.1.1 (v) steps 1–4, with one change at step 1:
1. For a generic Y and a generic level-k cell α of 𝒦(Y, μΔ), π_{X,Δ} ∘ α is a level-k cell into X in Γ, Δ. It is `inv` by the level-k use rule of §4, read from the entries s_X, ε_X, which are variables in Δ.
2. Λᵏ(π_{X,Δ} ∘ α) in horn form is parallel to α and `inv` by (LAM-inv).
3. Its comparison E is `inv` by the head-mark clause, and N := Λ^{k+1}(E) is `inv` by (LAM-inv).
4. Lemma C makes α `inv`.

No SUB, no map into ∀Δ.Sub(X; π), and only level k of the use rule are needed. The datum on μΔ is then (r_μ, κ_μ). The generic model's operations at s_X and ε_X are not used.

**Proposition B.1 with these entries [sketch].** The models of Δ with the datum are the models of Δ with carrier in Cat_{k−1}. The datum is a property (§1), so BREP's soundness theorem applies unchanged, as in §7.1. Lemma D of §7.1.2 is redone for the cotensor datum:
- *Item 1, the datum on a representable R:* by (GRPD-intro), as for μΔ.
- *Item 2, legs strong at s:* for a leg p : R → A, J_p : C_{k−1}p ∘ s_R ≅ s_A ∘ C_kp is the composite of Lemma R at R, the naturality cell C_{k−1}p ∘ r_R ≅ r_A ∘ C_kp (cotensor functoriality, a coherence-component Λ, `inv`), and Lemma R at A inverted. No (SUB-cons) is used.
- *Item 3, legs strong at ε:* after Lemma R both sides are κ-forms, κ_A whiskered by C_kp against C_kp whiskered by κ_R. κ is natural in the object because it is C(ρ_k) of a fixed shape map, so the cell between them is a Λ of coherence components. This is written as a sketch. It replaces the 11-coherence term of vignette 31.
- **Items 2 and 3 together, by Lemma A (2026-12-23)** (`grpd-items-under-equiv.md` §1, read in `reviews/grpd-items-under-equiv-check-2026-12-23.md` §1). Apply Lemma A of `object-mark-certificates.md` §1 at r := d_A, h := s_A, and θ from Lemma R at A, with W := C_kR and a := C_{k−1}(p) ∘ s_R, b := s_A ∘ C_k(p), φ := χ′⁻ ∘ χ. The ψ it gives is J_p, and Ψ is the cylinder at ε. This replaces the sketch above. The proof uses nothing about p being a leg, so **every map between objects with data is strong at s and ε**: the models with the datum are a full subcategory, syntactically.
- **The relative datum** (read in `reviews/grpd-k-cotensor-s5-lemma-a-check-2026-12-23.md` §§2–3, with its fixes R1 and R2 applied). For a sort A over a base B with structure map q, d_A alone is not an equivalence. Use r := c_A = ⟨d_A, C_{k−1}q⟩ : C_{k−1}A → P_A := C_kA ×_{C_kB} C_{k−1}B. Its inverse is s_A (the relative datum's section), and ε_A : c_A s_A ⇒ 1_{P_A} is a cell into the pullback, with a C_kA-component, a C_{k−1}B-component and the pullback's comparison. The retraction cell θ is Lemma R relatively: s_A ≅ r_A d_A s_A ≅ r_A π₁, by r_A ▹ π₁(ε_A), where π₁(ε_A) is `inv` since projections preserve it (INV-fac). Then s_A c_A ≅ r_A π₁ c_A ≅ r_A d_A ≅ 1, by the pullback's cell π₁ c_A ≅ d_A and ζ_A. Only ε_A's first component is used. For p : R → A over b : B_R → B_A with its triangle τ : q_A p ≅ b q_R (b the identity for a fixed base), let P_p : P_R → P_A be induced by C_k(p), C_{k−1}(b) and C_k(τ). Run Lemma A with W := P_R, a := C_{k−1}(p) s_R and b := s_A P_p: r a ⇒ P_p is ε_R pushed along P_p, r b ⇒ P_p is ε_A ▹ P_p, both `inv`, and φ is their composite. ψ is J_p. The cell at ε is the whole Ψ, a cylinder in P_A, since ε lives in P_A. Its C_{k−1}B-component is not an identity: ε_R and ε_A each have a C_{k−1}B-component (in the canonical datum of §8, the cell r(α) ▹ p ≅ b), and Ψ's component there is an `inv` cylinder between them, transported along τ. No datum on B and no pullback of A along b is needed. *(Corrected 2026-12-23: an earlier version said the B-component was the identity, and handled a moving base through an absolute datum on B, which need not exist.)*
- **Cells between strong morphisms (step 5 of Proposition B.1)** (read in the same review, §4, with R3 applied). Let κ : p ⇒ p′ be invertible between strong morphisms. Its cell at s is a 2-cell between x := J_p ; (s_A ∘ C_kκ) and y := (C_{k−1}κ ∘ s_R) ; J_{p′}, two 1-cells between the fixed maps C_{k−1}(p) ∘ s_R and s_A ∘ C_k(p′). Their images under d_A ∘ – agree up to an `inv` Φ : d_A x ⇛ d_A y, built from Ψ_p, Ψ_{p′} and the naturality of ε_A at C_kκ. Lemma A alone gives cells between maps, not between two cells with fixed ends. Lemma A⁺ of `object-mark-certificates.md` §1 makes (d_A ∘ –)_* an equivalence on the hom object between the two fixed maps, and Lemma A applied to it gives the cell at s, with its cylinder at ε as (d_A ∘ –)_* of it. One level up, A⁺ applies to (d_A ∘ –)_* itself, and so on: each level is a finite term, by induction on the external level.
- *Item 4:* not needed, because there is no comparison map into a core.

**(PW-mark) [argued].** The pointwise model on A/⟦Dʲ⟧ needs A/⟦Dʲ⟧ to carry the datum. By the shape case of §4 it is `grpd_k`, derived. So (PW-mark) still covers s_X and ε_X. ‖A‖_n for n ≥ 1, whose carrier is `grpd_{n+1}`, passes as before.

**(T-init) [unchanged].** The side condition reads marks on sorts and operations, not the datum. "No other marked operations or cell variables" still exempts the entries that a mark unfolds to. The spec text should say so explicitly; it already needed that wording for the SUB datum (`grpd-datum.md` §7.1.1, *Spec text to change*).

## 6. The other concluders

- **Entailments.**
  - `grpd_k ⇒ grpd_{k′}` for 2 ≤ k ≤ k′: (GRPD-intro) at k′. Its premise is (OBJ-k) at level k′ from C's level-k datum, which needs the upward step when k′ > k.
  - `grpd_1 ⇒ grpd_k` for k ≥ 2: (GRPD-intro) at k, with the premise given by (OBJ-k) at k = 1: a level-k cell into C has hom-dimension ≥ 1, and (OBJ-1) is admissible from the datum at every level (spec §3.3; above level 1 through the core, `grpd-datum.md` §7.1.4 item 3″). (This used (SUB-tail) on the core before spec PR 2294.)
  - `trunc n ⇒ grpd_k`: a projection of the telescope, then the above.
  - `grpd_1 ⇒ linv_p`: unchanged. It reads only `grpd_1`, through FULL's V_d under K_B.
- **(T-lim).** (GRPD-intro). The components of a level-k cell into the limit are cells of level ≥ k into the vertices (higher generators of a lax limit give higher levels). They are `inv` by (OBJ-k), and the cell is ≅ Λ of them, `inv` by (LAM-inv).
- **(T-hom)** (Hom_C(a, b) is `grpd_{k−1}` when C is `grpd_k`, for k ≥ 3, and when it lands at k − 1 = 1 the core datum). A level-(k−1) cell into Hom_C(a, b) is a level-k cell into C after the hom's Λ. It is `inv` by (OBJ-k), then (GRPD-intro) at k − 1 (SUB-uni at 1 for the core when k − 1 = 1).
- **(T-hom-pt).** It concludes `trunc n`, whose telescope contains `grpd_{n+1}` (n ≥ 1, so k ≥ 2). Its last step is (GRPD-intro) with the same premise, so it is unchanged. This is "meets it directly" in §1.28.
- **Retract lemma [argued].** If C is a retract of a `grpd_k` object D, with i : C → D, p : D → C and an `inv` e : p ∘ i ≅ 1, then C is `grpd_k`.
  *Proof.* For a generic level-k cell α into C, α ≅ p ▹ (i ▹ α) by e. The cell i ▹ α is `inv` by (OBJ-k) at D, and so is its whisker by p. Apply (S-conj), then (GRPD-intro). ∎
- **(O-colim), (O-init-g) at k ≥ 2 [inherit T_k's status].** Under K_B the k-cores are T_k, derived from (EQ-pt) through (D)^k (`collage-rule.md` §5). I assume three things of T_k:
  - ι_k : T_k L → L;
  - T_k L `grpd_k`;
  - a lift of every h : W → L with W `grpd_k` (or with the generic-cell premise), with an `inv` cell to h, and uniqueness up to an `inv` cell.

  For a colimit L of `grpd_k` vertices, the vertices' lifts and the colimit's universal property give L → T_k L. Its composite with ι_k is ≅ 1 by the colimit's uniqueness. So L is a retract of T_k L, and the retract lemma applies. (O-init-g) does the same with INIT-J2 in place of the colimit's uniqueness, as `grpd-datum.md` §4 does with SUB.

  So these two clauses depend on T_k's closure and monicity, which are checked sketches (§1.28). For k = 1 they keep SUB.
- **Sub(L; ; inv) `grpd_1`.** Unchanged (k = 1).
- **(G-abs), DJ_L, (PW-grpd).** These read `grpd_1` only, so they are unchanged.

## 7. Readers and concluders, rule by rule

"Derived" means a kernel derivation from the new datum. "Sound" is unchanged for every row (§0 item 6).

| Rule | Reads or concludes | Before (SUB datum) | K_B (cotensor datum, k ≥ 2) |
|---|---|---|---|
| (mark), declarations | concludes | telescope over C^{≃k} | telescope over C_kC, C_{k−1}C (§1) |
| (GRPD-intro) | concludes | SUB-uni at 1_C | substitution at u_C, Lemma U (§3) |
| (GRPD-intro) with (GLB) | concludes | SUB-uni's tail premise | **derived**, through homs (item G) |
| entailments | both | SUB-uni at ι or 1_C | (GRPD-intro) and the use rule (§6) |
| (T-lim), (T-hom) | concludes | (GRPD-intro) | (GRPD-intro), the same premise proof (§6) |
| (T-exp) at shapes, C/⟦Θ⟧, ⟦Θ⟧\C | concludes | (SUB-tail) at gaps | derived through the lim presentation (§4) |
| residuals by general objects on the right | concludes | (SUB-tail) at gaps | through (OBJ-gap), derived by GT′ (§4, item H) |
| (T-hom-pt) | concludes `trunc n` | (GRPD-intro) | unchanged (§6) |
| (O-init) | concludes | Option A + §7.1.1 (v) | (GRPD-intro) at μΔ, §7.1.1 (v) with the level-k use rule (§5) |
| (O-colim), (O-init-g) | concludes | SUB-uni into the k-core | T_k and the retract lemma; T_k's status (§6) |
| (GRPD-intro-rel), relative `grpd_k` | concludes | primitive relative reading | §8 |
| (OBJ-k), rightmost gap | reads | (SUB-tail) + Lemma C, all j | level k: Lemma U; j > k: upward step with (K2′) (§4) |
| (OBJ-k), other gaps | reads | (SUB-tail) at gaps | derived at every k: left inputs and free shapes directly, general right inputs by route 3 (k = 2) and GT′ (every k ≥ 2) |
| (OBJ-seg), F(Δ, μ) in (COH) | reads | through (OBJ-k) | unchanged |
| mix(P\|Q) target clause | reads | primitive clause, not derived | the same |
| (PW-mark) | reads entries | A/⟦Dᵏ⟧ by (T-exp) | the same, (T-exp) at shapes derived (§5) |
| (T-init) side conditions | reads | the atom | unchanged; the entry exemption needs wording (§5) |
| BREP-mark, based-sort half | reads | primitive | §8 |
| evidence `rel(p; e)` | reads relative | primitive relative reading | §8 |

## 8. The relative mark (optional, the most general form)

`grpd-datum.md` §7.1.4 gives the relative datum for X over B (or p : S → T):
```
P_p := C_kX ×_{C_kB} C_{k−1}B,    c_p := ⟨d_X, C_{k−1}p⟩,    s_X : P_p → C_{k−1}X,    (ε_X : c_p ∘ s_X ⇒ 1_{P_p})^{inv}
```
Its use rule at level k is the relative version of §4, and at every level above it is the same upward step (item 3′, (K2′)). §7.1.4 held adoption back until "item 3, the syntactic use rule above level k". That step is now argued and checked relative to Lemma F, so the relative mark can move to the datum at the same time as the absolute one. That would remove the kernel's last primitive use of an object mark (spec §3.2, "The mark is primitive in one place only").
- *(GRPD-intro-rel).* The premise is unchanged. The conclusion is the canonical relative datum: s := r_X ∘ π₁, and ε has a κ-component on the C_kX side and the cell r(α) ▹ p ≅ b, read off the pullback's ω, on the C_{k−1}B side. [sketch]
- *Costs.* Proposition B.1 over a base (S78(a3″)) and the evidence at lim's Λ premise for evidenced θ ▹ p, both named in §7.1.4.

This section is separable: K_B as stated in §1.28 needs only §§1–7.

## 9. k = 1 in K_A

In K_A there is no SUB, so `grpd_1` is a cotensor datum too (`groupoid-core.md` §1.30). Everything in §§1–3 is stated for every k ≥ 1 and holds at k = 1 as written:
- C_0C = C;
- d_C : C → [I, C] sends a point to its identity arrow;
- r_C : [I, C] → C is the source;
- σ_1 : D¹ → D⁰ and ∂⁻ : D⁰ → D¹.

So:
```
(C : ⋆)^{grpd_1}  :=  C : ⋆,   s_C : [I, C] → C,   (ε_C : d_C ∘ s_C ⇒ 1_{[I, C]})^{inv}
```
- Lemma R gives s_C ≅ r_C, and Lemma U says the datum is the universal arrow u_C of 𝒦([I, C], C) being `inv`.
- (GRPD-intro) at k = 1 is the substitution at u_C, with the premise "a generic 1-cell of 𝒦(X, C) is `inv`". It no longer goes through SUB-uni at 1_C, because there is no SUB.

**The use rule at every level and every gap [argued, from `reviews/core-without-sub-check-2026-12-22.md` §§4–5].**
- Level 1 is §4's level-k step.
- Levels above 1 do not need the upward step: they come through Core(C) := Core_def, whose rules are derived in K_A (`grpd-datum.md` §7.1.4 item 3″).
- Inner gaps come through the gap mark's target clause at p = q = 1 (review §4). That clause needs C `grpd_2`. This holds by (GRPD-intro) at 2, with premise (OBJ-1) at level 2 from the short route. So route 3 alone covers k ≤ 2. At k ≥ 3, (OBJ-gap) is derived by GT′ (§4), in K_A as in K_B.

**INIT carriers marked `grpd_1`.** On an unbased sort, or one whose base carries the mark, the mark unfolds to:
```
s_X : [I, X] → X                     an (OP)
ε_X : d_X ∘ s_X ⇒ 1_{[I, X]},  inv   a (CELL)
```
- *Entry forms.* The source is a finite lax limit of the sort, so it is `acc`. The target is the sort itself. The cell's target [I, X] is `lim`. Base parts are as in §5.
- *Option A goes entirely.* Sub is no longer used, so the Sub target-class entry, the cone-target entry and the ι extension of `grpd-datum.md` §7.1.1 (i), (iii) and (iv) are not needed at any k. This is the repair of PR 2232 §3(b) that `groupoid-core.md` §1.30 counts: the target is `lim`.
- *S¹, ‖A‖₀ and set-level quotients* keep their signatures, with these two entries in place of the Sub pair.

**(O-init) and T-init-grpd at k = 1.** (O-init) is (GRPD-intro) at μΔ, by §5 with the level-1 use rule of X. T-init-grpd (μΔ is `grpd_1` when its parameters are) used "μΔ is a retract of (μΔ)^≃" (spec ch. 6 §6.9, *Uses*). In K_A it is the retract lemma of §6 with D := Core_def(μΔ), or (GRPD-intro) directly, whichever the lemma's proof needs.

**(O-colim) and (O-init-g) at k = 1.** Factor the vertices through Core_def(L) by its derived lifting rule. Core_def(L) is `grpd_1` by the datum that its tail exports once (§1.30, *In K_A*). Then the retract lemma applies, as in §6 with T_1 = Core_def.

**Readers of `grpd_1` alone.** (G-abs), DJ_L, (PW-grpd), `grpd_1 ⇒ linv_p` (FULL-uni into V_d, whose premise is a d-cell at a generic point, `inv` by (OBJ-1)), and the source clause of the gap mark. None of their soundness proofs changes. `grpd_1 ⇒ linv_p` keeps its derivation through V_d. The others are primitive readers and stay primitive.

**Item G at k = 1.** In K_A the (GLB) form of the premise can no longer fall back on SUB-uni at k = 1 either. Item G therefore covers every k. Its uses, (MIX-intro) and the cores line's cut one, need a fresh look under K_A. The cut-one use was for building the core without SUB, which K_A now does through Core_def, so it may simply have gone.

**A second route for (O-colim) at every k.** H_k(1_L) ("the identity of L sends cells of level ≥ k to `inv` cells") is exactly (GRPD-intro)'s premise. So the closure theorem of `k-test-closure.md`, applied to h := 1_L, gives (O-colim) with no T_k at all. That theorem is "if h passes H_k on A, B and C, it passes on the pushout", and the vertices' inclusions pass H_k because the vertices are `grpd_k`. The route through T_k in §6 needs T_k(L) `grpd_k`. That follows from claims (i) and (ii) of `groupoid-core.md` §1.31, t_k monic and t_k passing H_k (`reviews/grpd-k-cotensor-check-2026-12-22.md` §6). So both routes work. The closure route is the primary one: it uses no T_k, and its status is the closure theorem's. The T_k route needs t_k monic in its interface.

## 10. Open items

| Item | What | Owner |
|---|---|---|
| G | (GRPD-intro) with a (GLB)-restricted premise, at every k ≥ 1: **derived** (`reviews/globe-test-gt-check-2026-12-22.md` §3; second reading `reviews/gt-prime-second-reading-2026-12-22.md`). The relative form (GRPD-intro-rel) with (GLB) still needs (S1) | closed; (S1): "Verify coherence for homwise Steiner diagrams" |
| H | (OBJ-gap) at every k ≥ 2: **derived** by GT′ (`reviews/globe-test-gt-check-2026-12-22.md` §2; second reading `reviews/gt-prime-second-reading-2026-12-22.md`). It is not a rule | closed |
| — | Lemma D item 3 for the cotensor datum written as a term (replaces vignette 31) | this thread |
| — | T_k's interface (§6): T_k(L) `grpd_k` follows from §1.31's (i) and (ii) (check §6); the T_k route needs t_k monic | closed by the check |
| — | an independent check of this note | requested |
| — | spec text (chapter 3 §3.2 and §3.9, chapter 6 §6.9 *Uses*, chapter 9 §9.3 *The carrier datum*, kernel summary §4) | "Get the groupoid core by comprehension", from this note |
| — | Rocq encoding of the datum and of Lemmas R and U | this thread (standard 9) |
