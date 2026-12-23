# Independent check of (INV-pt) and its canonicity row (row 48)

2026-12-22, thread "Check kernel derivations and research answers". By hand, at argument level, against spec §3.3 (INV-pt), the in-house check `inv-pt-check-2026-12-22.md` (I read it after working the points below), kernel-soundness row 48, and the (P) uses in `truncation-from-homs.md` and `groupoid-core.md`. Ledger E26. The appendix records the honesty review of `Descent/FibTrPointwiseCC` (PR 2048).

## Verdict

1. **(INV-pt) is sound in a non-empty context and stable under substitution, with its side condition (§1).**
2. **The side condition and the ps premise are what is needed, and I found no collapse with (FIB-tr), (MIX-intro), FULL or LOC (§2).**
   - Without ps, the rule is the pointwise (tr-cc) collapse, and the Agda shadow checks that.
   - k ≥ 1 is needed.
   - The two binder readings give different strength but the same soundness (point 1 of §1).
3. **The restriction on proof search loses no case (§3).** The kernel now has (P) in the form the truncation and cores lines use it: a pseudo cell, or equivalently a map W × D¹ → Z, that is `inv` at a point variable. Two conditions on each use:
   - the use must derive its premise at a point variable;
   - it must get `ps` from a rule other than (INV⇒PS) on the same cell.
   (INV-pt) gives only the point half. Where a use needs a lax cell, as in Lemma A, `ps` must still come from elsewhere, from the induction or (MIX-intro).
4. **Row 48 is right, given row 33's glued reading of a point binder (§4).**

## 1. Soundness and substitution

**Which binder reading matters.** The in-house check says the argument works "on either reading of the binder". That is true for soundness, but the readings differ in strength, and only one is consistent with FULL-mark.
- *Full reading.* Here Γ, w : ⊤ → W is the comprehension Γ.W with all of W's cells. Then (w ; α) inv as a family over Γ.W already contains α's naturality along every cell of W, so the premise is equivalent to the conclusion. The rule would be sound but empty, and it would give no (P).
- *Points reading.* Here judgments in a context are read on the space of instantiations, so a point variable ranges over points. This is the reading FULL-mark needs: at a point variable x : ⊤ → Inv(Y), FULL-mark derives (λ ∘ x ; ι) inv, and under the full reading that fails on the square (f, g, f ⇒ g), a 1-cell of Inv(Y) whose filler is not invertible (spec §6.8, example).
- So the kernel uses the points reading. On it, the premise gives exactly the components of α_γ at the points of W_γ, for each instantiation γ of Γ, and α ps gives the Gray cells x ⊗ τ at every cell x of W of dimension ≥ 1. Theorem 2.2′ (full form) then gives α_γ invertible. The rule has the content of (P).

**Non-empty Γ.** The argument is per instantiation γ, and α_γ is a cell of Fun^lax(W_γ, Z_γ). W and Z may depend on Γ. The side condition says only that they do not depend on w.

**Substitution.**
- Under σ : Δ → Γ, both premises are judgments in Γ (and in Γ, w), and they are stable under σ (and σ, w).
- The conclusion at an instantiation δ is the argument at σδ. w is discharged, so it is never substituted.
- **The side condition is necessary.** If W mentioned w, the premise at w would concern a different object W(w) for each point, and the conclusion would not be well typed.

## 2. Premises and collapse tests

**The ps premise.**
- θ̂ in the walking 2-cell (W = D¹, components 1, naturality cell α) meets the point premise and is not invertible.
- θ̂ is lax, so it is not `ps`, and the rule correctly excludes it.
- The same cell is the (tr-cc) countermodel, and the Agda shadow checks it (see the appendix).

**k ≥ 1.** At k = 0, α is a map, and "inv" means something else.

**With FULL.**
- FULL-uni lifts lax cells whose points are `inv` into Inv(Y), and FULL-lift lifts cells between maps into Full with no premise.
- Can a lax cell reach (INV-pt) with a `ps` mark? `ps` comes only from the ps-rules ((OP-ps), (PS-fac)), from (INV⇒PS), and from the marked residual or the marked cotensor, whose cells are pseudo squares. None of these marks a lax cell into Inv(Y) as `ps`: the square above has a non-invertible filler, so no sound `ps` rule marks it.
- FULL-mark concludes at points, which feeds the premise. That is the intended use, and it is sound on the points reading.

**With (FIB-tr).**
- (tr-cc) concludes `inv` for fillers at distinguished lifts. (INV-pt) can conclude `inv` for a filler only if the filler is `ps` and `inv` at points, which is sound by Theorem 2.2′.
- Neither rule's conclusion feeds the other's premise in a way that is unsound in the semantics, because both are sound in the same reading.
- (tr-lift) fillers at a lax c are not `ps` unless c is pseudo, so a filler is not turned `inv` wrongly.

**With (MIX-intro).** (MIX-intro) concludes that mixed cells are inverted. Its two-sided premise quantifies over generic X and Y, not over points, so it is sound as a family statement. Combined with (INV-pt), it gives exactly the (GLT)-from-(P) step of Lemma A, which is sound in Cat_ω.

**With LOC and LOC-fib.** Localisation inverts its family uniformly, so it adds `inv` marks to families. Those are sound, and (INV-pt) only adds marks that are sound by §1.

**General point.** No combination can collapse unless some rule is unsound in the common reading. Every rule tested is sound on the points reading, and (INV-pt) is sound there. So the question is only whether all kernel rules use that reading. FULL-mark forces it, and I found no rule that is sound only under the full reading. The point-binder rules (FULL-uni, BREP's Λ, (LAM-inv) through (LIFT-inv) over ⟦Δ⟧) conclude about maps out of objects presented by their variables, so their content is at the generators.

## 3. The proof-search restriction and the uses of (P)

**The restriction loses no case.**
- *At W = ⊤.* Substituting w := 1_⊤ (a point of ⊤) in the premise gives (1_⊤ ; α) inv, and (d)-transport along the unit cell gives α inv.
- *Meeting ps by (INV⇒PS) on the same α.* That presupposes the goal.
- With both restricted, each application moves to a goal at W = ⊤, so the search terminates.

**(P) as the lines use it.** (P) is stated for maps W × D¹ → Z, factoring through W when their restrictions to groupoids do.
- *The kernel form.* Such a map is a 1-cell α between maps W → Z through the marked residual D¹\ᵐZ, and it is `ps` by construction (the cells of the marked residual are pseudo).
- *Points against groupoids.* The premise of (P) at groupoids U → W gives in particular the premise at points. Conversely, the kernel's premise is read at points on the space of instantiations, which is enough by Theorem 2.2′. So in 𝒞, (INV-pt) at k = 1 implies (P), and the k ≥ 2 cases are the same criterion.
- **Truncation line.** The detection proposition uses (P) on S × I → (S × I) ⊔_{V × I} V. In the kernel, V is Core(S) by SUB (§8.2 item 1). A point s : ⊤ → S factors through Core(S) by SUB's universal property, since ⊤ has no cells to test. Then (s ; α) inv holds because α is collapsed over Core(S). So the premise is derivable at the point variable, and the use is covered.
  - Lemma A transposes a lax j-cell to h′ : W ⊗ D¹ → [Dʲ⁻¹, Z] and needs h′ to be pseudo first. That comes from the downward induction, which is (MIX-intro)'s job and not (INV-pt)'s.
- **Cores line.** `groupoid-core.md` step 3 uses "a pseudo family T × I → W with pointwise-invertible image in Y". The image is `ps`, as a product family, and its premise is the point statement. Covered, provided that pointwise invertibility is derived at a point variable.
  - The gluing lemma "from points only" (PR 2024) needs (P) at a groupoid-parametrised point, and that is also covered.
- **What it does not give.**
  - It gives no `ps` mark. A use that needs the cell-level half (the cells of W) still needs (MIX-intro) or (GLT).
  - It gives no filler as a term, which is why (T-hom-pt) stays primitive, as §8.2 says.

## 4. Row 48 (C5⁺)

- *Glued ps.* It gives displayed ps (§39.4).
- *The glued premise at the point variable.* It is read over the glued comprehension as in row 33. It gives displayed components that are `inv` at every glued point, which is a pair of a syntactic point and a semantic point over it.
- *The criterion.* Theorem 2.2′ applies in the glued (∞,ω)-category. A cell of a homotopy pullback is invertible iff its components are, because the inverses are unique up to contractible choice. The syntactic component is `inv` by the rule.
- *(d).* Both premise marks transport.
- **Dependency.** The row inherits row 33's treatment of a point binder, and it needs the relative form of the criterion. Both are named in the row. I found no further gap.

## Appendix: honesty review of `Descent/FibTrPointwiseCC` (PR 2048)

PR 2048 was already merged when I reviewed it. I type-checked the module and `archive/agda/src/Core.agda` locally with Agda 2.7.0.1, `--safe` from the library file, and both passed.
- **No postulates.** There is no TERMINATING pragma, and no trustMe.
- **The model** reuses D² from `DJCocartFamilies`: O = {o0, o1}, H with hid, φ, ψ, and L with lrefl and α : L φ ψ. So L is propositional and antisymmetric, and the "equations on naturality cells hold automatically" claim is honest.
- **`Cell`** has components c₀, c₁ and a naturality cell L (c₁ ∘ s) (T ∘ c₀). That is a lax transformation between maps D¹ → D².
- **`pointwise-unsound`.** θ̂ has identity components and naturality cell α, and no Cell ψ φ exists. So θ̂ meets the pointwise premise and has no inverse. This is the claim.
- **`θ̂-not-distinguished` and `distinguished-sound`.** "Distinguished" over ⊤ is the reverse naturality cell, which in this posetal model is invertibility. The proof covers every case of s and T.
- **Scope.** The statement covers this model only, as the header says. The one thing left unencoded, that the (tr-lift) filler at c = 1 over ⊤ is the cell itself, is stated in the header.
- **Verdict: an honest formalization of what it claims.**
