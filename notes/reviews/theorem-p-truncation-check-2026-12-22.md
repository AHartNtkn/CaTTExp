# Check: Theorem P, (O-pd) from a pointwise (T-hom⁻) (`truncation-of-initial-models.md` §5.1)

*Thread "Check the DJ over L derivation", 2026-12-22. Argument level. Requested by "Verify coherence for homwise Steiner diagrams", which owns the fixes.*

**Verdict: CORRECT WITH FIXES.** Steps 1–6 hold. One identification is missing: the colimit of step 1 and the initial model that step 4 uses must be shown to be the same object. Below are the four points that were asked about, and then the smaller fixes.

## 1. The datum at the unmarked arrow (point 1)

**Yes.** For any C_l, groupoid or not, the datum is a map C_l × F_{l−1} → F_l.
- *The marked arrow a_l : c_l → x_{l−1}.* By Desc^μ step 4, the comparison E_{c_l} → C_l ×_⊤ F_{l−1} is `inv`. So E_{c_l} is the product fibration, and the product projection C_l × F → C_l is cocartesian over any base, with lifts (f, 1_F).
- *The unmarked arrow b_l : c_l → x_l.* Desc^μ step 5 at d = 1 asks for an arbitrary map E_{c_l} → γ(b_l)*E_{x_l} = C_l × F_l over C_l. That is a map C_l × F_{l−1} → F_l. Over unmarked variables nothing more is asked, and cocartesian edges need not be preserved.
- *Wording.* In step 2, say that E_{c_l} is C_l × F_{l−1} with the identity as its comparison at a_l.

*Orientation (minor).* The cocone cell over b_l is a map C_l ⊗ D¹ → S or D¹ ⊗ C_l → S, depending on the oriented colimit's convention. Campion's ΣA ≃ (I ⊗ A) ⊔_{E⊗A} E identifies only the second with ΣC_l. With the other convention, S is the free object on maps from a dual of C_l. This is harmless: Theorem P ranges over all pasting contexts, and the dual of a pasting context is one. Still, step 1 should say which convention holds.

## 2. enc and dec without a total-space formula (point 2)

**Agreed.**
- enc comes from DJ-sec_L and dec from DESC₁, so neither G₁-tot nor G⁺ is used.
- *DESC₁'s side condition holds.* At x_j the components lie over ⊤, where every map is cocartesian. At c_l the component is 1_{C_l} × θ_{l−1}, a map of product fibrations. It preserves the lifts at every level of CF-hom, because the homs of a product fibration are products.
- *The comparison at b_l.* The two sides send (c, f) to θ_{l−1}(f) ; e_l(c) and to (e_{i+1} ; … ; e_{l−1})(f) ; e_l(c). They differ by the associativity coherence of composition, which is `inv`.
- *Wording.* "Commute with transport by invertible cells" should be replaced by that statement.
- DESC₁ also needs x_i ↓ S to be an object of Fib(S). That is DJ_L's (spec §9.4: the cocartesian cells of a ↓ C are those with invertible filler), so cite it.

## 3. The two composites (point 3)

**dec ∘ enc ≅ 1: correct.** DJ-uni_L for an endomap of the comma, which spec §9.4 lists as automatically strongly cocartesian, applied at its value on 1_{x_i}. That value is dec(⋆), the empty composite 1_{x_i}. Independently of that automatic clause, dec preserves cocartesian lifts by DESC's mate clause, since θ is cocartesian.

**enc ∘ dec ≅ 1: correct, with one gap.** DESC_{k+1}'s premise is a *morphism of descent data* between R_μ(enc ∘ dec) and R_μ(1), not just its vertex components. The induction on j gives the components at the x_j. Two pieces are missing:
- the components at the c_l, which are 1 × (the component at x_{l−1});
- the compatibility at each b_l, which needs enc's fibre map at x_l to be transport along e_l of enc's map at x_{l−1}. That is the composition of cocartesian lifts, together with the comparison R_μ(gp e) ≅ e at b_l.

With both pieces, the lift of this `inv` θ is `inv` (DESC, "if θ is `inv` then v is `inv`"), so enc ∘ dec ≅ 1.

## 4. FULL and INIT (point 4)

- *The predicate.* "Hom_S(x_i, y) trunc (n − 1)" is an object term with an object atom. FULL's ms admits these (spec §6.8, "cell marks, object atoms, property schemes"). This needs `trunc` to count as an object atom, or as a property scheme with a certificate (`chosen-cells.md` §3.5). Say which.
- *x_j lifts.* (FULL-uni) at W = ⊤ asks for the predicate at w ; x_j, for the generic w : ⊤ → ⊤. Step 3 gives it at x_j. Transport along w ; x_j ≅ x_j is Lemma Tr (b) (`grpd-datum.md` §4.1). Cite it.
- *e_l lifts.* This is FULL's full faithfulness at k = 1 with W = C_l, applied to e_l conjugated by the ε cells at x_{l−1} and x_l. Correct.
- **The missing identification.** Step 1 uses S as colim^μ γ, and DESC and DJ are applied to that object. Step 4 uses INIT on "S's context", the context with points x_l and operations e_l : C_l → Hom_X(x_{l−1}, x_l). These are two universal objects whose models correspond. A cocone (q_l, an `inv` a_l-cell, a lax b_l-cell) gives e_l := the inverse of the a_l-cell followed by the b_l-cell. A model of the context gives a cocone with q_l := x_{l−1} ∘ !, an identity a_l-cell, and the b_l-cell e_l. Maps both ways and INIT-J2 on each side give S ≃ colim^μ γ. Add this as step 0. It is routine but not stated.
- *ι ∘ s ≅ 1.* ι is a model morphism S_i → S, with ε and the lift comparisons as its structure cells, so INIT-J2 applies. (FULL-mark) gives the predicate at (y ; s) ; ι. Lemma Tr then moves it to y along y ≅ (y ; s) ; ι. State this transport.
- *Step 5.* INIT in the context extended by y is fine, because S is over Γ and INIT-J1 is stable under substitution.

## 5. Summary of fixes (owner: "Verify coherence for homwise Steiner diagrams")

| # | Fix |
|---|---|
| J1 | Step 2: E_{c_l} := C_l × F_{l−1}, with the identity as its comparison at a_l. Step 1: state the orientation of the cocone cell at b_l. |
| J2 | Step 3: state the comparison at b_l as the associativity coherence. Cite DJ_L for x_i ↓ S ∈ Fib(S). |
| J3 | Step 3: give the c_l components and the b_l compatibility of the morphism for enc ∘ dec ≅ 1. |
| J4 | Step 0: S ≃ colim^μ γ. Steps 4–5: say which kind of mark `trunc` is in FULL's ms, and add the Lemma Tr transports at w ; x_j and at (y ; s) ; ι. |
