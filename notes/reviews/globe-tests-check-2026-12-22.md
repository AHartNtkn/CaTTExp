# Independent check: (GLB) and (GRPD-intro-rel)

*2026-12-22, by "Verify the repaired inner interchange proof", at the coordinator's request. The object is `notes/globe-tests.md` §§1–5 (PR 2064, ledger E27). By hand, argument level.*

## 1. Verdict

**PASS. Neither rule needs a substantive repair, and both can go into the spec.** Four points of wording should go in with them (§2–§4: W1–W4). One claim outside the rules is wrong as stated: cut one does not need (GLT), but it still uses the point test (§6). That costs nothing, because (INV-pt) is in the kernel.

There is also a simpler form that does not need 𝔻 → ℕ (§5). It is optional.

## 2. Soundness

**(MIX-intro) with globes.** The existing soundness proof (`no-go-reexamined.md` §1.6, step 2) only ever instantiates X := Dⁱ⁻¹ and Y := Dʲ⁻¹. These are instances of the restricted premise, with U = ⊤ and n a numeral. So the restricted rule is sound by the proof already accepted for the full one.

**(GRPD-intro) with globes.** The same holds. The proof in `grpd-locality.md` §9.3′ takes X := Dʲ, and a collapse Dʲ ⊗ Dᵏ → Dʲ⁺ᵏ that sends e_j ⊗ e_k to the top cell. That collapse exists for all j and k. On Steiner complexes, take
- q : e₀ ⊗ e_b ↦ e_b for b < k, e_i ⊗ e_b ↦ 0 for i ≥ 1 and b < k, and e_i ⊗ e_k ↦ e_{i+k};
- q′ : e_i ⊗ e₀ ↦ e_i, e_i ⊗ e_b ↦ 0 for i < j and b ≥ 1, and e_j ⊗ e_b ↦ e_{j+b}, with the sign of e_b reversed when j is odd.

Both commute with ∂, and send basis elements to basis elements or 0.

**(GRPD-intro-rel).** Sound, with or without the restriction, but **only q′ proves it (W1).** Let u be a (j+k)-cell of S with u ▹ p invertible.
- With q, the cell α := u ∘ q has the faces of u of dimension ≥ k among its components. The hypothesis "(α ▹ p) inv" would then ask that these also become invertible under p. That only gives the weaker, core-relative mark (C) of `grpd-datum.md` §7.1.3. Example at k = 1: let p : D² → D¹ collapse the 2-cell u. The faces of u do not become invertible, so α := u ∘ q never meets the hypothesis, although u ▹ p is invertible and u is not.
- With q′, the components of α at the lower cells of Dʲ are degenerate and the one at the top is u. By Theorem 2.2′, (α ▹ p) is `inv` exactly when u ▹ p is. The premise gives α `inv`, and Lemma L gives u invertible.
- For u in 𝒦(W, S), of level m ≥ k with u ▹ p `inv`: each u(x ⊗ e_m) is a cell of S of dimension ≥ k with invertible image, so it is invertible, and u is `inv` by Theorem 2.2′. This is the relative reading of spec §9.3.

The note's soundness paragraph says "reflection at every cell of S" without the collapse. It should name q′.

**Non-empty contexts.** The marks are judged at each instantiation γ of Γ. The premise is a judgment in Γ, U, n, α, so it holds at every γ. The argument above is then run on S_γ, T_γ and p_γ. Nothing mixes cells of Γ with globes, because no rule here concludes anything about naturality in Γ. When a family u is given over W, its W-cells are covered by the last bullet. Under a substitution σ, the premise pulls back and U, n and α are discharged. S, T and C must not mention U or n, as for (INV-pt).

**Premise as a context (W2).** The kernel puts marks on variables, not on composites. "(α ▹ p) inv" should be the telescope β : fp ⇒ gp, `inv`, with γ : α ▹ p ⇛ β, `inv`. Then α ▹ p is `inv` by conjugation. The two forms have the same models, since (β, γ) is a contractible choice when α ▹ p is invertible.

**Where to state it (W3).** (GRPD-intro) is by definition (SUB-uni) at 1_C (spec §3.9). So (GLB) for it has to be stated for the **tail premise of (SUB-uni)**. That is sound for every h : W → L: h factors through Sub(L; π) iff it inverts the cells of W above level n and marks the lower ones, and the restricted tail tests exactly those cells. (GRPD-intro) then inherits it.

## 3. Collapse tests

- **θ̂** (identity components, naturality cell α in D²) fails the restricted (MIX-intro) premise **already at n := 0**: X = Y = ⊤ with identity a and b gives sq = α. The note says n := 1 with x the 1-globe. That is the (GLT) indexing. In (MIX-intro) the factor ⟦D¹⟧ is separate, so X := 𝔻_n tests the (n+1)-globes of W **(W4)**.
- **A lax cell above any bound.** A mixed cell e_i ⊗ e_j that is not inverted is seen at X := Dⁱ⁻¹, Y := Dʲ⁻¹. No lax cell passes.
- **X and Y.** Use separate parameters U ⊗ 𝔻_n and U′ ⊗ 𝔻_{n′}. A shared n would also be sound, since lower globes are retracts of 𝔻_n. The side on which U is written does not matter, as U is a groupoid.
- **Relative against absolute.** 1 : ⟦D¹⟧ → ⟦D¹⟧ is relatively `grpd_1`, correctly. The absolute mark still follows only when the base carries it, so the collapse of ledger S82, D3 does not return.
- **As a base mark.** The new rule enlarges what may be used as "p♭ grpd_k" for an operation entry in spec §9.3. The existence proof for signatures uses only that p♭ is right orthogonal to the σ_m with m ≥ k. That is what the rule proves.
- **D² → D¹** at k = 1 is rejected (α := u ∘ q′ meets the hypothesis and has no inverse).

## 4. The generic dimension and 𝔻 → ℕ

**n covers every dimension.** In Cat_ω a point of ℕ is a numeral, and the instances n = 0, 1, 2, … are what §2 uses. In a parametrised model n is locally a numeral, as ℕ is a set.

**𝔻 → ℕ is a legal signature.** Take one sort over the fixed base ℕ:
```
𝔻 over ℕ (p),   z : ⊤ → 𝔻 over 0,   s, t : ℕ → 𝔻 over suc,   c : s ∘ p ⇒ t ∘ p : 𝔻 → 𝔻 over suc ∘ p
```
- z, s and t are (OP) entries and c is an unmarked (CELL). The sources ⊤, ℕ, 𝔻 are `acc`, the target 𝔻 is `lim`, and the boundary uses only p, s and t. The base model is (ℕ, 1, 0, suc, suc, identity).
- A cell c is a map 𝔻 ⊗ D¹ → 𝔻 whose ends factor through p. So 𝔻 ≃ ⊤ ⊔ Σ_ℕ(𝔻) over ℕ ≃ ⊤ ⊔ ℕ, by the initial-algebra equivalence.
- For the fibres, 𝔻_0 ≃ ⊤ and 𝔻_{suc n} ≃ Σ(𝔻_n) at a generic n. Equality on ℕ is decidable, so 𝔻 splits at n as a coproduct, and ⊗ D¹ and pushouts preserve coproducts. This uses DESC for coproducts.
- For closed n this gives 𝔻_n ≃ ⟦Dⁿ⟧, by induction outside the kernel.

**Recursion over n.** This works, but it needs a sentence. The inverse data at n lives over a family whose exponent 𝔻_n varies with n. ℕ-induction (spec §9.4) needs that family as one object over ℕ. It exists: as ℕ has decidable equality, "maps 𝔻_n → S" is the finite limit [𝔻, S ⊔ ⊤] ×_{[𝔻, ⊤ ⊔ ⊤]} ℕ. The conclusion "α is `inv`" becomes a section into the marked cotensor, and gives evidence for α by conjugation. So ℕ-induction can meet such premises. Cut one needs only a case split (§6).

## 5. A form without 𝔻 → ℕ [suggestion]

Every positive globe is a suspension. So these two instances of the parameter, with A : ⋆ generic and unrestricted, already contain all globes:
```
(GLB-Σ)   X := U,    and    X := U ⊗ ΣA        (U grpd_1;  A : ⋆ generic)
```
- **Sound** by §2, since D⁰ = ⊤ and Dʲ⁺¹ = ΣDʲ. The same applies to the list U, U ⊗ ΣA, …, U ⊗ Σᵈ⁻¹A, U ⊗ ΣᵈA for any fixed d.
- **Stronger premise than (GLB)**, as A := 𝔻_m gives back 𝔻_{m+1}. So it proves less in principle.
- **Enough for cut one** (§6), and probably for a cut-d argument that changes the outer poles d times.
- It is a finite list of premises, with no ℕ, no recursion and no glued 𝔻 → ℕ.

Both can be kept: (GLB) as the rule, and (GLB-Σ) as the instance for which nothing has to be built.

## 6. Cut one

**(GLT) is not needed: confirmed.** My cut-one review said that the lift g : W ⊗ I → T needs (GLT). That is true of the written proof. With t relatively `grpd_1`, rel(t; e) gives g `inv` directly for every W. No circle arises: `-absorption` proves (1) before it uses reflection.

**The premise can be met, uniformly in n [sketch].** Let α be a 1-cell of 𝒦(X, T) with α ▹ t `inv`.
1. *X = U.* α is a U-family of arrows of T, and it is `inv` by L₁(1_T) (`-absorption` §1). The equivalence (1) alone would not give this. *[Reworded the same day; see `groupoid-core-higher-cuts-second-reading-2026-12-22.md` §2.]*
2. *X = U ⊗ ΣA.* By 1, α is `inv` at the two poles. Conjugate the target along these two arrows. α becomes a 1-cell between maps A → Hom_T(z, y) over U.
3. U is a groupoid, so t z factors through Core(Y), and z ≃ q x for some x : U → X. By (1), Hom_T(q x, y) → Hom_Y(t q x, t y) is mono, with image the arrows invertible at points.
4. The image of α in Hom_Y is `inv`, so it factors through the collapse A ⊗ D¹ → A. The collapse has a section and the map is mono, so α factors through it too. This holds for every A.
5. ΣA is presented by its poles and one cell, so α is `inv` by (LIFT-inv).

For A = 𝔻_m this is the case n = m + 1 of (GLB). So the "uniform in n" question of E27 has a positive answer at sketch level, by the case split n = 0 or n = m + 1 and no induction. Step 3 uses the groupoid parameter, and this is why the unrestricted rule does not suffice. The owner should still write the term.

**(P) is still used at cut one.** The note's last line ("(P) is then not needed at cut one at all") and the ledger's "neither (GLT) nor (P)" are too strong.
- The step with g does not use it. Correct.
- The final reduction does (cut-one review §4): a pseudo family K × I → W with image in Y invertible at points is constant. The relative mark does not give this, because its hypothesis is `inv` for the whole family, not at points.
- The criterion for universal cells in `-absorption` §2 is also pointwise. In the kernel it is inside DJ-cocart_L.

So the exact statement is: **cut one needs (INV-pt), which the kernel has, and the relative mark on t, and no (GLT).**

## 7. C5⁺

The sketch holds, at the level of rows 43 and 48 of `kernel-soundness.md`.
- *(MIX-intro) and (SUB-uni) rows.* The proofs for the unrestricted rules use the glued premise only at glued globes. A displayed cell of dimension j lies over a closed syntactic j-cell, and together they are a map from the glued 𝔻_j, with n the glued numeral j and U := ⊤.
- *(GRPD-intro-rel).* The syntactic part of the conclusion is the rule itself. For the displayed part, take a glued u with u ▹ p `inv` in both components, form u ∘ q′ over the glued globe, and use the glued premise. Then apply Theorem 2.2′ in the glued category, as in row 48.
- *Glued 𝔻 → ℕ* is an instance of the INIT row, with a fixed base. With (GLB-Σ) it is replaced by the row for colimits.
- *Dependencies.* The same as rows 43 and 48: the reading of generic parameters at points of the glued context, and the relative form of the criterion. I found no new one.

## 8. Owners

- Spec text for both rules, with W1–W4, and the C5⁺ rows: "Prove the whole kernel sound" (E27).
- The kernel term of §6 and the wording about (P): "Get the groupoid core by comprehension" (E27, S64).
- Reading (GRPD-intro-rel) as a substitution into the one-square datum of `grpd-datum.md` §7.1.4 (the unrestricted premise at X := P_p is that datum): with its open use rule (K2), same owner as there.
