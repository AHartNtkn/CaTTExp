# Soundness, Theorem R and canonicity for descent as one rule

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. The rule is (effective) of `spec/kernel-summary.md` §7 after PRs 3389 and 3395. It is for cocartesian families, at T ∈ {≡, →}. The glued object G_T(h) is a plain pushout: E_B ⊔_{j*E_B} E_C along h at ≡, and (A ⊗ I) ×_A E₀ ⊔_{E₀} E₁ along h at the end 1 at →. The rule has two clauses: a fibration structure on q : G_T(h) → S, and Inv of the maps from the given totals to the restrictions. The derived rows of sheet §11 are (universal), (glue-tr), (C2), the cartesian rule, (DESC) and (DESC-maps). Argument level, read (`reviews/descent-single-rule-soundness-check-2026-12-23.md`); its additions P-1 and P-2 are in §§2 and 3. This note replaces the descent rows of `kernel-soundness.md` S.2, §62.2 (T5) and `theorem-r-proof.md` §4.9′, and `canonicity-new-kernel-assembled.md` §15.*

## 0. Outcome

1. **(effective) is sound in C and in D** (§1). In any model of the other rules, the rule is equivalent to one plain statement: a gluing datum is realised by *some* fibration. In C that statement is straightening, which is already cited. Identifying the pushout G_T(h) with the total object of that fibration is a derivation in the kernel (`descent-is-effectivity.md` Proposition 2), so it holds in every model and needs no citation.
2. **Theorem R's package (§2) and T5 (§3) are shorter.** The glued object is a colimit of limits, so it is pointwise, and no first structure with an Inv entry is left. The one non-trivial step is that the transitions, and the gluing map λ in Gl, preserve lifts. That step is the formula of `descent-is-effectivity.md` §7 Proposition 9 step 1, which says that a map out of G_→(h) is determined by its value at the end 0.
3. **Canonicity (§4) is the same argument, in Gl.** Every other descent row is now a derived term, so its canonicity is that of its body. The old §15 of the canonicity note becomes a check of those bodies.
4. **The duality** (§5): the image of an instance of (effective) under D is a derived term, not a rule instance. That is one line in S.3.

## 1. Soundness

> **Proposition E.** Let 𝒱 be a model of the rules of the sheet other than descent. Then (effective) holds in 𝒱 iff the following holds:
>
> (Glue_T): for every datum of the row T there is a fibration F over S whose restrictions to the pieces are the given ones. At ≡ the identification over A is h. At →, the transport along c is h.

*Proof.* (⇒): take F := G_T(h), with the identifications of the second clause, and at → the transport given by (glue-tr). (glue-tr) is derived from (universal) and the pushout, and does not use (effective).

(⇐): let F be as in (Glue_T), with total object E → S.
- *T = ≡.* Pullback along E → S preserves colimits, since E → S is a fibration (in the kernel: last structures with a source N ×_P X, `universality-from-last-structures.md`). So E ≃ E ×_S (B ⊔_A C) ≃ ι_B*E ⊔_{(ι_B j)*E} ι_C*E. Under the given identifications this is E_B ⊔_{j*E_B} E_C along h, which is G_≡(h). The map is over S, and its legs are the inclusions of the restrictions.
- *T = →.* Let t be the transport of F. By `descent-is-effectivity.md` Proposition 2 (read three times), the canonical map P(t) := (A ⊗ I) ×_A E₀ ⊔_{E₀} E₁ → E over S is invertible. Its inputs are Lemma 1 (Π(E, Z) is a family of the other variance), (universal) at ≡, the entry Inv(P) of Fib, and (lift) at an arrow. None of them is descent. t ≅ h, so P(t) ≅ P(h) = G_→(h) over S, as pushouts along isomorphic maps.

In both cases q : G_T(h) → S is isomorphic over S to a fibration. A fibration structure is a property and moves along the isomorphism, which gives the first clause. The legs of the pushout go to the inclusions of the restrictions: at →, m₀(e) = (a, 0, e) goes to the transport of e along the identity, which is e. So the maps E_B → ι_B*G_T(h) (and the others) are the given identifications composed with an isomorphism, which gives the second clause. ∎

**In C.** (Glue_T) is straightening. Both are already in S.2 (`kernel-soundness.md` §61.2, read):
- at ≡, CoCart(B ⊔_A C) ≃ CoCart(B) ×_{CoCart(A)} CoCart(C), by Loubaton arXiv:2406.05425 Thm 4.1.4.2 with Fun(–, Cat) sending colimits to limits;
- at →, a functor A ⊗ I → Cat is a lax transformation, and these correspond to **arbitrary** maps over A between the unstraightenings, by Loubaton Prop. 4.1.3.28 and Cor. 4.1.3.30 with A♭ on the base. The transport of the unstraightening is the component, which is h (§61.2).

The rest of the sheet is sound in C (S.2), so Proposition E applies.

**In D.** (Glue_T) in D is §61.3 items 1–4, with Q0′ proved there: CoCart_D(S_D) ≃ Fun(S, Cat_D), and §61.2 applies with Cat_D. Colimits and ⊗ in D are Q of those in C. Proposition E is applied inside D, so the pushout G_T(h) is the one of D and nothing has to be compared with C.

**In C^{(J)}, 𝒱^J.** (Glue_T) holds pointwise, with the transitions of §2.

*Remark.* Proposition E does not use the clause "with Inv(h)" at ≡ to identify the total object. It uses it only for (Glue_≡) to be meaningful. At → the clause "any h" is exactly what straightening gives (lax transformations, not strong ones).

## 2. Theorem R: the package for (effective) in 𝒱^J

*Replaces `theorem-r-proof.md` §4.9′ (b) and (c), and the rows for (universal), (effective) and v = − in its table. (a), Fib(X) in the ℓ-form, is unchanged.*

**Data.** At →: F₀, F₁ ∈ Fib_J(A) and any h : E₀ → E₁ over A. At ≡: F_B ∈ Fib_J(B), F_C ∈ Fib_J(C) and h with Inv(h).

**The glued object is pointwise.** G_T(h) is a pushout of a pullback. Pullbacks and pushouts in 𝒱^J are pointwise, and so are S = A ⊗ I (⊗ with a closed shape) and S = B ⊔_A C. So G_T(h)_j = G_T(h_j). No first structure with an Inv entry occurs, so the uncurried reading of §4.12 (b) and R-2 of the old (b) are not needed.

**The outputs, in order.**
- *A fibration structure on q.* By (a) this is a property. It exists iff each G_T(h_j) → S_j is a fibration, which is (effective) in 𝒱, and each transition τ_u : G_T(h_j) → G_T(h_{j′}), over σ_u := a_u ⊗ I (or the map of pushouts), is a map of fibrations. For τ_u, base change along σ_u turns it into a map over S_j, as in R-1 of the old (c):
  1. σ_u*G_→(h_{j′}) is the fibration with ends a*E_{k,j′} and transport a*h_{j′}, by (glue-tr) in 𝒱 and because base change preserves lifts. So by Proposition E in 𝒱 it is G_→(a*h_{j′}).
  2. The transitions of F₀ and F₁ are vertical maps of fibrations u_k : E_{k,j} → a*E_{k,j′}, and the naturality square of h is σ : a*h_{j′} ∘ u₀ ≡ u₁ ∘ h_j.
  3. τ_u is the map of pushouts given by (a ⊗ I) ×_a u₀ on the cylinder piece and by u₁ on E₁. On the cylinder piece it sends (x, i, e) to (x, i, u₀ e). This is short for a comparison of multimaps, since A ⊗ I has cells that are not pairs: a map out of (A ⊗ I) ×_A E₀ is determined by its multimap (E₀, I ▸ Z) at the end 0 with the inverted squares (`descent-comparison-form.md` §1 (a)), and the comparison τ_u ≡ Φ(u₀, u₁, σ) is made on E₁ and on that multimap (P-1). Under the identification of the cylinder piece with transport out of the end 0 (Proposition 2), this is e ↦ (0 → i)_! u₀(e). So τ_u = Φ(u₀, u₁, σ) in the notation of `descent-is-effectivity.md` §7 Proposition 9 step 1, and Φ preserves lifts by §4 there (Lemma 4 of `descent-comparison-form.md` with P in place of L, and Lemma 5 there).
  4. Composing with the cartesian map σ_u*G(h_{j′}) → G(h_{j′}) shows that τ_u is a map of fibrations over σ_u.

  At ≡ the transition is the map of pushouts of u_B and u_C. Its restrictions to the pieces are maps of fibrations, and by (DESC-maps) at ≡ in 𝒱 (derived, `what-could-still-go.md` §2) a map over S out of a glued family whose restrictions are maps of fibrations is one.
- *Inv of the ends.* These are propositions, and the maps are pointwise (legs of a pointwise pushout, with q). They are invertible at each j by (effective) in 𝒱. The comparison of (R-4) in the old (c), for the choice of fibration structure, is no longer needed. The maps of the second clause do not mention the structure, since the clause "tr_c ⇒ h" is now (glue-tr), a derived row.

So each solution space is a proposition and is inhabited, which gives (S-contr). (S-face) and (S-deg) hold because faces and projections are values.

**What goes.** The packages for (universal) and for v = − are not needed: these are derived terms of sheet §11, and their values in 𝒱^J are those of their bodies, by `descent-forms-translation.md` §§1–2 (read). The old packages for (DESC) and (DESC-maps) in §4.9 were already kept only as a check.

## 3. T5: the row for (effective) in Gl^J

*Replaces the three descent rows of `kernel-soundness.md` §62.2 that are added since 2026-12-23: (universal), (effective) and v = −.*

Let F₀, F₁ ∈ Fib_Gl(A) and h be glued data. So each F_k is (F_{k,C}, F_{k,syn}, ψ_k) with ψ_k a map of fibrations into φ_A* G F_{k,syn}, and h = (h_C, h_syn, σ) with σ : G(h_syn) ∘ ψ₀ ≡ ψ₁ ∘ h_C.

- *S and G_T(h) are componentwise.* At ≡, S is a pushout (the colimit row). At →, S is the cylinder A ⊗ I (⊗ with a closed shape). G_T(h) is a pushout of a pullback, and in Gl pullbacks are componentwise because G preserves limits, and colimits are componentwise. So G_T(h) = (G_T(h_C), G_T(h_syn), λ), with λ : G_T(h_C) → φ_S* G G_T(h_syn) the map induced on the pushout.
- *The fibration structure* is, by Row 2, three things:
  - one on G_T(h_C), given by (effective) in C^{(J)};
  - one on G_T(h_syn), given by (effective) in 𝒮;
  - that λ is a map of fibrations.

  Put F′ := φ_S* G G_→(h_syn). It is a fibration over S_C by (G1) and base change. Its ends are φ* G E_{k,syn}, and its transport is φ* G(h_syn), by (glue-tr) in 𝒮 and because G preserves lifts. λ is ψ₁ on E_{1,C}. On the cylinder piece it is, read on the multimap (E_{0,C}, I ▸ F′) as in §2 step 3, (x, i, e) ↦ (φ(x, i), ψ₀ e). There φ_S sends the generating arrow to G of the syntactic one, by the formula for (G2) on labelled pairs (`canonicity-new-kernel-assembled.md` §17.3) (P-2). This is the map which by Proposition 2 in 𝒮 (carried by G) is e ↦ (0 → i)_! ψ₀(e). So λ = Φ(ψ₀, ψ₁, σ), as in §2 step 3, and it preserves lifts. At ≡, λ is the map of pushouts of ψ_B and ψ_C, and (DESC-maps) at ≡ in C^{(J)} applies as in §2.
- *The Inv clauses* are componentwise, and each component holds by (effective) in C^{(J)} and in 𝒮.

Compared with the old row, the comparison "λ ≡ Φ(ψ₀, ψ₁, σ) by uniqueness out of L_C(h_C)" is replaced by a computation on the pieces of a pushout. **Preserved:** yes.

*The derived rows* ((universal), (glue-tr), (C2), the cartesian rule, (DESC), (DESC-maps)) need no row in §62.2. Conservativity (T5) is about rules, and their values in Gl^J are those of their bodies.

## 4. Canonicity

*Restates `canonicity-new-kernel-assembled.md` §15 for the present rule.*

**The rule in Gl.** §3 with J trivial is the statement for Gl: G_T(h) in Gl is (G_T(h_C), G_T(h_syn), λ), the fibration structure is the three parts of §3, and the Inv clauses are componentwise. The rule's type is a property. It is a fibration structure, which is contractible once inhabited (`fibrations-by-lifts.md` §2), together with Inv entries. So its transition cell is determined, and step 3 of `descent-forms-translation.md` §3 applies as before: the span translation needs no coherence instance of its own.

**What §15 was for.** §15 showed that (DESC-po, maps) and (DESC-lax, maps) hold in Gl, by splitting the glued map objects into three parts. These two are now (DESC-maps), a derived term (sheet §11). So their canonicity is that of their body, and §15 becomes a check of that body in Gl. The check stays valid as written, because its inputs ((DESC-maps) in C, at semantic pairs and at mixed pairs) are now consequences of Proposition E in C. The same holds for (DESC), (universal), (glue-tr), (C2) and the cartesian rule.

**What changes in the inputs of canonicity.**
- The "level 0 (glue)" input of `canonicity-descent-and-image.md` §1.1 used ψ_glue, built from (DESC-po, maps) in C at W = ⊤. Now the structure map is λ of §3. It is the map induced on a pushout, so it needs no descent at all to *exist*. Descent is used only for it to preserve lifts.
- *Both variances.* Only the cocartesian one is a rule. The cartesian rule is a derived term (`descent-is-effectivity.md` §5), whose canonicity is that of its body.

## 5. The duality, S.3

D sends the cocartesian families of an instance of (effective) to cartesian ones, with the ends of c exchanged and the order in ⊗ kept. The image is the statement of `descent-is-effectivity.md` §5 Theorem 7 and Corollary 8, with P⁻(h) glued at the end 0. That statement is not an instance of a rule. It is a derived term. So the self-duality theorem holds in its clause "or of a term derived from rules": the D-image of a derivation is a derivation once each image of (effective) is replaced by the term of §5 there. The image of a term is then no longer about as long as the term (`descent-is-effectivity.md` §6).

## 6. Items

| Item | Owner |
|---|---|
| A reading of §§1–4 | requested from the coordinator |
| Q0′ in D (§61.3 item 4) is an input of §1 in D | **read** (`reviews/cells-soundness-and-q0-prime-check-2026-12-23.md` §2) |
