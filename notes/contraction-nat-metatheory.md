# Metatheory rows for (nat) in the contraction form

*2026-12-23, thread "Review the conservativity reduction proof", at the coordinator's request. Argument level. Read (`reviews/contraction-nat-metatheory-check-2026-12-23.md`): holds, with K-1 to K-3 applied. **These rows apply once the sheet replaces (nat), (nat-β) and the program for the type of a morphism by the rule of `morphisms-by-contraction.md` §2.** That note is read in `reviews/morphisms-by-contraction-check-2026-12-23.md`, which has W-1 to W-3. The decision belongs to "Make the kernel uniform in CaTT style". Until then the rows in force are `theorem-r-proof.md` §5.0, the H4′(b) part of `kernel-soundness.md` §62.3, and the canonicity rows for (nat).*

```
(nat)      p : C[σ, 1_σ]     ⟹   p⟨h⟩ : C        for the generic h : σ → τ
(nat-β)                      ⟹   p⟨1_σ⟩ ≡ p
           C a type over Γ, Δ^σ of multimaps, or of cells between multimaps,
           with every source over Γ and its target a covariant expression in the carriers (whose terms may mention τ and h, W-1)
h_e  :  (S⃗(1) ; σ_e)⟨h⟩ ≡ S⃗(h) ; τ_e,    S(h) := 1_{S(σ)}⟨h⟩
```

## 0. Result

**The present rows carry over with one substitution, and two of their steps drop out.** There are two ways to see it, and both are given.
- *By the translation (§1).* The two forms prove the same judgments, up to moves along derived cells. For soundness and Theorem R this is enough as it stands. For canonicity it needs one more step, and determination (§3.2 of the note) supplies it.
- *Directly (§§2–4).* Each row is the present (nat) row with the prescribed value at 1_σ taken to be p instead of the unit cell. This form is shorter, because the comparison of the kernel's T(h) with the reading of T is no longer needed.

| Row | Replaces | Content |
|---|---|---|
| **Soundness** in C and D | the (nat) row of `kernel-soundness.md` S.2 | the Yoneda lemma in the coslice σ/Str_Δ, with 1_σ initial |
| **Theorem R** | `theorem-r-proof.md` §5.0, "The package for (nat)" and "(nat-β) at every identity" | §5.0 with Gr(1_σ) := p*σ and the value p prescribed. The step "Comparison of T" goes |
| **T5, Gl^J** | the (nat) part of `kernel-soundness.md` §62.3 | the same package in Gl^{(J)}, with H4′(b) there (§62.3). No new input |
| **Canonicity** | the canonicity rows for (nat), and the transports ϑ of `opaque-definitions.md` §4.5 | the value of p⟨h⟩ is the transport of p along h. ϑ are not needed |

## 1. By the translation

`morphisms-by-contraction.md` §4, with W-2 of the check, gives two translations.
- *Old ⇒ new.* p⟨h⟩ := p ▹ T(h), moved along nat_a(m) and nat_b(m), where m : (A, σ, 1_σ) → (B, τ, h) is the morphism of Δ^σ. This is built by induction on the length of Δ, with m needed only on the prefix.
- *New ⇒ old.* Old (nat) at c is the new rule at C := (c[σ] ; T(h) ≡ S⃗(h) ; c[τ]). The old morphism types are reached by determination.

The two notions of morphism differ entry by entry by a move along a derived cell of type ≡.

**Soundness and Theorem R.** Regard the new (nat) as an opaque definition over the old kernel, with the old body as its body, and conversely. Theorem′ of `opaque-definitions.md` §4.5 (read) then gives the same models and the same theorems. The value of p⟨h⟩ is the value of its old body, and (E), (I), (S) hold for every term. So soundness in C and D, and Theorem R, are those of the present (nat).

**Canonicity.** The descent translation needed one more step (`descent-forms-translation.md` §3, step 3): after a round trip, a term contains c° := (c)₂₁ in place of c, and one needs c° ≡ c. For descent this held because the types of the symbols are properties. Here C is any type, so that argument does not apply. **Determination does the job instead.** c° and p⟨h⟩ are two terms of type C over Γ, Δ^σ. At 1_σ both are ≡ to p: c° by the old (nat-β) and the step-4 normalisation m ≡ 1, and p⟨h⟩ by the new (nat-β). So c° ≡ p⟨h⟩ by the new rule at the type c° ≡ p⟨h⟩ (`morphisms-by-contraction.md` §3.2). This cell is a term over the arity, so it is natural in the arguments. *(K-2)* It is the rule itself at the type c° ≡ p⟨h⟩, which satisfies the side conditions: its sources are those of C, over Γ, and its target is that of C, and the move in Gl₂ of step 3 of the descent translation goes through as written.

So the translation alone carries all rows over.

## 2. Theorem R directly

The package of §5.0, with two changes.
- **Data.** h : σ → τ, a strong J-morphism of Δ-structures, with the new component types. The value of p, which is constant along Λ because p is over Γ. The values of the ends a, b of C over all shapes.
  - *The new component types.* They are typed by ⟨h⟩ at the prefix, so they are values of this package at shorter signatures, by induction on the length of Δ. The space of such h is equivalent to the space of strong morphisms in the usual sense, because the two component types differ by moves along invertible cells (§1).
- **Solutions.** An element of C at (τ, h), with an identification with the transport of p along the graph of h. In detail: H4′ holds for C, because its sources are over Γ, hence trivially pointwise, and its target is a covariant expression, which is H4′(b). The ends a and b have natural values by Theorem R for the terms a and b. So C is a left fibration over the coslice σ/Str_J(Δ)^{str} (check, W-3). By Lemma 4.6′ the graph of h is a Λ-arrow in Str_J(Δ) out of σ. The solutions are the cocartesian lifts of that arrow starting at p. *(S-contr):* the space of such lifts is contractible.
- **(nat-β).** Prescribe Gr(1_σ) := p*σ with the identity identification, as in §5.0. The lift there is p, degenerate along Λ. So p⟨1_σ⟩ has the value p, and (nat-β) is the degenerate cell. These data are closed under faces and projections, so the relative Lemma S extends the choice.
- **What drops out: "Comparison of T".** §5.0 identified the kernel's T(h), "built by the morphism program from the h_d and from (nat) for the terms inside T", with the reading T_h, by recursion on T. Now T(h) := 1_{T(σ)}⟨h⟩ is itself an instance of the rule, at C := (T(σ) ▸ T(τ)) and p := 1. So its value is the cocartesian lift above, which is T_h by definition. The recursion on T leaves the package, as the morphism program leaves the trusted text.
- **One level up.** C may be a cell type of any dimension. The package is the same, because the left fibration is over the coslice and C's dimension does not enter. The correction T3 on boundaries is not needed: the ends of C are given, and they are not moved.

## 3. T5 in Gl^{(J)}

- **The package of §2 in Gl^{(J)}.** It needs:
  - 1_σ initial in the coslice of strong Gl-structures, which holds in any category;
  - C a left fibration over it: its sources are over Γ, so constant and componentwise, and its target satisfies H4′(b) in Gl^{(J)} (`kernel-soundness.md` §62.3, which covers limits, linear sources, and nested first and last expressions);
  - the ends a, b natural, which is the relative Theorem R in Gl for the terms a, b.
- So the row is §62.3's H4′(b) together with the package of §2. **No new input.**
- Since T(h) is an instance of the rule, the componentwise structure maps for T(h) that §62.3 asks ("functoriality on strong morphisms is that of each component, with the structure maps natural by (G1) and (G2)") are the rule's own row at C := (T(σ) ▸ T(τ)).

## 4. Canonicity directly

- **In Gl** *(corrected after K-1 of `reviews/contraction-nat-metatheory-check-2026-12-23.md`)*. The value of p⟨h⟩ is the cocartesian lift of p along h in the left fibration F_Gl over the coslice σ/Str_Gl, where 1_σ is initial. Its syntactic part is ≡ p⟨h⟩, by determination in 𝒮. Its C-part is the transport in the C-part of the glued target. That is T_C(h_C) applied to p_C only when T is componentwise (limits, linear sources). When T is a last structure, the glued target is (P, U_syn, x) with P over G(U_syn), and the transport lives in P. Canonicity reads C-parts only at free shapes, so nothing downstream changes. This is the canonicity row for (nat), with p in place of the unit cell.
- **Opaque definitions.** The type of a morphism no longer reads the form of a term (`morphisms-by-contraction.md` §3.3). So it commutes literally with unfolding, and the transports ϑ : nat_c(h) ≡ P(c) of `opaque-definitions.md` §4.5, and the moves in Theorem′ that they make, are not needed. Theorem′ then holds with plain replacement.
- **The algorithm.** At a closed morphism h, the evaluator computes p⟨h⟩ through its old body p ▹ T(h), moved along nat_a(m) and nat_b(m) (§1). Every part of that body has a row already. At h = 1_σ it may use (nat-β) directly. This is a pointer for `canonicity-algorithm.md`, not a new case. *(K-3)* At C := (T(σ) ▸ T(τ)) and p := 1, the old body is 1 ▹ T(h), so the evaluator computes T(h) at a closed h by recursion on T and on the h_d. That is the old morphism program. It leaves the checker's trusted text but stays in the evaluator, where it terminates because it recurses on T. This is with the algorithm's author. That evaluation is owned by the canonicity-algorithm's author.

## 5. What else changes once the sheet adopts the rule

- `theorem-r-proof.md` S.3: the (nat) row points here. The row for opaque definitions loses the ϑ transport.
- §5.0 "The package for (nat)" becomes §2 above, and "(nat-β) at every identity" is unchanged except that p replaces the unit cell. This is W-3 of the check.
- §4.13 and the (pairs) rows are not affected.
