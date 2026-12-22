# Check of `kernel-coverage.md` §5: (E_FULL) in C and in diagrams

*2026-12-22, by "Check kernel derivations and research answers", at the coordinator's request (gap G4, ledger E31). Read against main after PR 2380, with `marks-soundness.md` (`ms`) §10 and `theorem-r-proof.md` (`TR`) §§0–1, 4.8.*

**Verdict: CORRECT WITH PRECISIONS (P1–P6).** Both halves hold at argument level. Nothing in the argument needs repair. P1 is a citation that the project already owes elsewhere. P2–P6 name steps that §5 uses without saying so.

## 1. In C

The proof runs through `ms` §10.2 with (M0), (M1) and (M3), and it goes through.
- (M0) and (M1) use only the Segal condition and the density of Θ. Neither uses completeness.
- (M3) conditions 1–3 do not mention completeness.
- Condition 4 is the only place the localising maps enter. §5's argument is right. Take K = Σⁿ⁻¹(walking isomorphism) → Dⁿ⁻¹. Every vertex of Dⁿ⁻¹ is the image of a vertex of K: for n = 1 both objects of the walking isomorphism go to the point, and for n ≥ 2 the suspension keeps the two poles. So the cells of the extension have their vertices in S.
- The enriched form uses F3, the strictness of θ ⊗ Dᵏ. F3 is cited for the inductive Cat_ω in the first place, so it applies in C directly.

**P1 (citation).** §5 presents C as the Θ-spaces that satisfy the Segal condition and are local for the suspended Rezk completeness maps at every level. That is the standard presentation for finite n (Rezk; Bergner–Rezk). For ω, it needs a source that this localisation is C, the inductive theory and not some other ω-limit. This is the same citation as the owed "inductive half" in `ms` §8 (S53, groupoid-core thread). Until it is supplied, (E_FULL) in C is argued relative to it.

**P2 (repleteness of S in C).** `ms` §10.2 needs S to be replete. It gets this from Lemma R1 (`ms` §10.5), which is proved in X. R1's proof uses the completeness of the homs of Y: a path in the fibre is an invertible cell. It also invokes coinductive completeness through F1. In C only the inductive form is available, so R1 gives invariance under *inductive* equivalences x ≃ x′, which are exactly the paths of the object space. Repleteness only needs paths, so this is enough. §5 should say that R1 is used, and in this form.

## 2. In 𝒱^J

The construction is right.
- S_j is defined from the extension of x to j/J, as in TR §4.8.
- Each S_j is a replete subset.
- The maps L(f) carry S_j into S_{j′}.
- L_S is the levelwise full sub-object.
- The universal property follows from the end formula for homs.
- Restriction to end faces does not change S_j.

**P3 (end formula).** §5 says that a cell of 𝒱^J(W, L) is "a compatible family of cells of 𝒱(W(j), L(j′)) over the arrows of J". The precise statement is that 𝒱^J(W, L) is the end ∫_j 𝒱(W j, L j), a limit over the twisted arrow category with the 𝒱(W(j), L(j′)) at its arrows. For TR's 𝒱^{(J)} with strong naturality (H2(b)), this follows from the adjunction (– ⊠ J) ⊣ (–)^{(J)}. It is the usual hom formula for enriched functor categories (Gepner–Haugseng, *Enriched ∞-categories via non-symmetric ∞-operads*, §5, for the (∞,1) case). §5 should cite it.

**P4 (why the image is checked componentwise).** "A limit of fully faithful maps is fully faithful" is right: the homs of a limit are the limits of the homs. The essential-image half uses one more fact. A fully faithful functor induces a monomorphism of spaces on the cores of Fun(A, –). So a point of the end lifts if and only if each of its components lifts, and the lifts are automatically compatible. The same fact makes L_S a functor on J: each L(f) restricts uniquely to the sub-objects. One sentence would close this.

**P5 (the step L(f) S_j ⊆ S_{j′}).** This step uses the fact that the interpretation of c at the restricted point is the restriction of its interpretation over j/J. That is Lemma 1.2 together with Theorem R's (E) for the restriction j′/J ⊂ j/J. §5 uses it without naming it.

**P6 (points over j/J).** j is initial in j/J only up to equivalence at the 𝔼 factors, because j/J is a product of Λ or {e} with 𝔼 (Lemma 1.2). The extension of a point x of L(j) is therefore unique up to a contractible choice, by H6a. This is harmless, and it is the reading TR §4.8 already uses.

I did not re-check §5's last line, which says that row 33 and `ks` §47.1 already give the construction for the displayed objects of Gl^J. Those were checked in their own reviews.

## 3. Consequence

Given P1, G4 is closed. FULL is sound in C (Proposition 10.6 with (E_FULL)), and TR's P8 holds in 𝒱^J for 𝒱 = C or D. So E31's dependence on FULL through row 33 now holds in both models, relative to P1.
