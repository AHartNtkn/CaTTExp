# Review: whole-kernel soundness note (ledger E11)

*Thread "Verify coherence for homwise Steiner diagrams", 2026-12-22. Reviewed: `notes/kernel-soundness.md` §§1–3 (PR 1371), and §§6–11, added while this check ran (PRs 1374, 1376, 1379). Compared with `spec/kernel-summary.md` rule by rule, `limits-free-soundness.md` §§3, 10.1, 12.3, `marks-soundness.md` §§1–10, `binder-representability.md`, `parametricity.md` §6, spec §§9.0–9.3, `marked-init.md`, and the two verified descent answers. Everything below is argued by hand. Loubaton's and Gepner–Heine's papers were not reread; their use is checked against the repository's earlier verifications.*

## Verdict

| Question | Verdict |
|---|---|
| (1) C′ does not cover the binding formers | **Conclusion right, reason wrong.** Pointwise choice is not the obstacle. FULL and SUB are already interpreted that way in Theorem M §10. What C′ lacks is a clause for bodies (easy), and for BREP the *naturality of bodies* along model morphisms (the real gap). |
| (2) C″ | **Does not close the gap as written.** Interpreting at generic points gives no action on arrows, open binders are not covered by its substitution step, and BREP-β needs an input it does not have. A repair is in §3 below. |
| (3) The table | **Not complete, and row 8 overstates its status.** BREP-β has no soundness proof over L. Rows 9, 11, 12 and 14 need corrections, and some rules have no row (§4). The DESC and INIT sources are right except for one wrong citation, one transfer that is not written, and a wrong reading of the lax clause (§5). |
| C5⁺ (§10) | **Does not follow from Theorem K.** Soundness gives the statement about cells between terms. The statement about every derivable cell needs gluing (§7). |
| The list of hypotheses (§11) | **Incomplete** (§8). |
| Closed binders | They make strict substitution and the choice order immediate. They do not help with naturality of bodies (§6). |

## 1. Claim (1): why C′ does not cover the binders

**Pointwise choice is compatible with binders.** Give a binder a second-order clause. For a former with a body c over Γ, Δ, choose its interpretation as a function of the *semantic* data at γ ∈ X(Γ): the interpretations of its parameters at γ, and the function δ ↦ ⟦c⟧(γ, δ) on the points of Δ over γ. Write F for the choice function. Then for τ : Γ′ → Γ and γ′ ∈ X(Γ′),

  ⟦(B c)[τ]⟧(γ′) = F(δ ↦ ⟦c[τ↑]⟧(γ′, δ)) = F(δ ↦ ⟦c⟧(τγ′, δ)) = ⟦B c⟧(τγ′),

on the nose, by induction on terms. Nested binders are the same step with Γ, Δ in place of Γ. So no functoriality is needed for strict substitution, only that the choice depends on semantic data and not on γ or on the syntax of c.

**FULL and SUB need nothing more than this.**
- FULL's universal object depends on the set S of points x of ⟦L⟧ at which ⟦c(x)⟧ has the marks. That is a function on points. S must be replete, i.e. invariant under invertible cells. This is Lemma R1 of `marks-soundness.md` §10.5, obtained by choosing fillers by sections. FULL-uni's premise is a judgment over Γ, w : ⊤ → W, so it holds at every point w.
- SUB(L; π) has no body. π is a finite index, and Sub(L; π) is a head with arity (L : ⋆). Only the premises of SUB-uni quantify over fresh cells, and they hold at every point.
- So §3 item 1 contradicts row 10, which cites Theorem M §10 correctly. *Proviso on row 10:* R1's proof covers bodies containing INIT and DESC terms only "once they are interpreted", so row 10 is relative to rows 8, 11 and 12 for such bodies.

**BREP needs more, and it is not an action of choices.** Take ∀Δ.Φ := Φ(μΔ), π_σ := Φ(rec_σ) and Λ_Δ c := ⟦c⟧ at the generic model. Formation, legs, intro and the cone rule then need only the initial model. BREP-β needs

  Φ(rec_σ) ∘ ⟦c⟧(μΔ) ≅ ⟦c⟧(σ)  for every model σ,

i.e. naturality of the body along rec_σ. It fails for an arbitrary family of points. *Example.* Δ = (X, z : ⊤ → X), W = ⊤, with the family that is 1 at the model ([1], 0) and z at every other model. μΔ = ⊤, so Λ of the family composed with the leg at ([1], 0) is 0, not 1. So condition (a) of C′, read as "a filler exists for every body family", is false for β. It has to be restricted to families that come from terms, and the induction must prove that those families are natural. That is parametricity of the interpretation, and it is the main gap.

## 2. Claim (2): what fails in C″

1. **A larger context does not give an action on arrows.** §3 says that a term over (X : ⋆) acts on f : X → X′ by "the interpretation over the larger context". Weakening t to (X₀ → X₁ → X₂) gives the three objects t(X₀), t(X₁), t(X₂) and no arrow between them. An action on f is a different term, built with the universal property of t's head, and it exists only for covariant t. For those terms t(f ; g) and t(f) ; t(g) are different terms joined by an invertible cell, so the action is not functorial "on the nose" either.
2. **§6's version is false as stated.** It says that an open object term is a functor 𝒱 → 𝒱. The kernel has the object term t(X) = X\∅ over (X : ⋆), with ∅ the initial model of (X). Its values are ⟦t⟧(∅) = ⊤ and ⟦t⟧(⊤) = ∅. A functor would send ∅ → ⊤ to a map ⊤ → ∅, and there is none. With "core on objects" (step 5 of §6) the claim is right, but then t is only a functor on the core of 𝒱. That is invariance under equivalences, i.e. what the choice by sections in `marks-soundness.md` §10.5 already gives. It says nothing about non-invertible model morphisms such as rec_σ.
3. **Step 4 of §6 assumes the gap away.** "BREP-intro, β and η are the universal property of the limit over Mod(Δ)" holds for a *cone* over Mod(Δ). A section over the points of Δ is not yet a cone. The body c may use X in both variances inside (for example through X\X) while its conclusion is covariant, so naturality cannot be read off c's subterms as functors (`parametricity.md` §5.5).
4. **Strict substitution is proved only for heads.** Step 2 of §6 treats h[σ]. Substituting into an open binder gives Λ(…[τ]; c[τ↑]), a new instance with a new body, not h ∘ τ. If fillers are chosen per instance at its own generic point, nothing makes the two choices agree. The choice has to be keyed to semantic data as in §1, or the binder has to be closed (§6).
5. **The rank is not stable under substitution.** The rank of ∀Δ.Φ by the formers occurring in Δ and Φ goes up when a variable of Γ is replaced by a term with binders. With choices keyed to semantic data no rank on instances is needed: structural recursion on the term is enough.
6. **"The generic point".** S_L(Y)(X : ⋆) is the set of objects of Y. It contains no generic object, so the wording of §3 has to go. §6's caveat replaces it by the tautological family, and that is point 2.

**What survives.** Contractible fillers give sections (§6 step 1), marks hold pointwise (step 3), and FULL and SUB. Marks in bodies cause no new problem: points of a marked Δ satisfy its marks, so a mark derived over Γ, Δ holds at every point, and (LAM-inv) and (BREP-mark) read it at μΔ. Two additions to the head-by-head list: ⟨h⟩ with ε_h for FULL and SUB is contractible because ι is a mono. §6's later rule, one section per package, is right.

## 3. Proposed repair

**Proposition (target; the parts marked "to do" are not proved here).** Interpret every term by structural recursion, with binder choices keyed to semantic data, *simultaneously* in 𝒱 and relationally over 𝒱 in the diagram categories 𝒱^J, for J a finite product of finite spines of spans 0 ← r → 1.

- **Models.** 𝒱^J is Fun(J, 𝒱) with strong naturality squares. Its homs are limits of homs of 𝒱, so they are coinductively complete. Choose algebraically fibrant presentations with fibrations Y_J → Y × … × Y over the ends that preserve the chosen fillers strictly. This is possible because fillers lift along fibrations. Theorem L then interprets coherences in each S_L(Y_J), and evaluation at the ends is strict.
- **Induction hypothesis.** ⟦t⟧_J lies strictly over ⟦t⟧ at the ends, and at a constant diagram it is the constant diagram on ⟦t⟧, up to equivalence over the ends (identity extension).
- **β.** The graph μΔ ← μΔ → A of rec_σ, with legs 1 and rec_σ, is a J-point of Δ, because rec_σ is strong and sources are covariant. The apex over W is constant. So ⟦c⟧_J at it is a map c_r : W → Φ(μΔ) with c_r ≅ ⟦c⟧(μΔ) and Φ(rec_σ) ∘ c_r ≅ ⟦c⟧(σ). That is β. c is a proper subterm, so the recursion is well founded. Nested binders need β in 𝒱^J itself, which is the same statement in 𝒱^{J × J′}. That is why all J are taken together.
- **Heads.** `parametricity.md` §6.2 already has the semantic clauses for lim, colim, ⟦Γ⟧, DES, ⊗, the residuals (Reynolds' arrow) and μΔ (evaluation at an end has a right adjoint on models, so it preserves initial models).
- **FULL and SUB (new).** They have no clause in `parametricity.md`, and they cannot be read internally in 𝒱^J, because ⊤ does not detect the ends there. For W with W_r = ∅ and W_0 = ⊤ there is no point ⊤ → W at all, so the premise of FULL-uni is vacuous while its conclusion can fail. Read *over the ends* they work. Full's apex is the full sub-object of L_r on the points x with c_r(x) having the marks. It maps to Full at the ends because evaluation preserves the marks. FULL-uni holds at the ends by the interpretation in 𝒱, and at the apex because every point of W_r is a J-point of W. SUB is the same, with the profile at the apex.

*Why not cite the span translation instead.* `binder-representability.md` §3 gets β's soundness from Proposition B.3, the *syntactic* span translation. That translation assumes SSC and is proved for P only. Spec §9.0 says so, and adds that no rule depends on it. The soundness proof of a rule does. The semantic version above does not use SSC, because the relational model is built in 𝒱^J and not in the syntax.

**To do:** (i) identity extension, former by former, including FULL, SUB and DESC; (ii) DESC's clauses in 𝒱^J (pointwise, with cocartesian transition maps); (iii) spines, for the coherence of β with composition in (C1) and (C3); (iv) the positivity lemma: for each admitted source and target, a functor on strong model morphisms that is accessible (for targets also limit-preserving) and whose values are the chosen interpretations. §2.2 (ii)'s "every kernel term defines an accessible functor of X" is false (X\∅ again) and is not needed: only the source and target grammars matter.

## 4. The table against the kernel summary

**Wrong or overstated**
- **Row 8 (BREP).** "Φ = X: [cited] Adámek–Rosický" covers the existence of μΔ, i.e. INIT-form, J1 and J2. It does not cover BREP-β for an open body. Over L that is **open**, by §1 and the end of §3. This is the weakest entry of the table.
- **Row 9.** ⊗, I and the residuals are BREP instances read in the multimap judgment, so their status is relative to row 14, not [paper] alone.
- **Row 14, and §§3 and 5.** S40 is **owned**: "Settle chapter 8's multimap judgment" (judgment, corollas, cut goals), and "Get the groupoid core by comprehension" (gap marks, \ᵐ). The interpretation now exists at argument level (`chapter8-brep.md` §3.6).
- **Row 7.** "Inv projections" are DES and belong to row 4. They form one package (§6 of the note).

**Rules with no row**

| Rule | Where it should go | Source that exists |
|---|---|---|
| (LAM-inv), (BREP-mark) | row 8 | `marks-soundness.md` §§4.1, 4.4, relative to BREP |
| BREP's carrier `grpd_k` mark (still primitive) | rows 5 and 8, S78(a3) | spec §9.1's per-former fact |
| several sorts, and sorts over bases | row 8 or 11 | the verified INIT answer (any presentable category of carriers) |
| list apices and multimap entries (E1, E2) | row 14 | `chapter8-brep.md` §§3.4, 3.6 |
| h-level closure clauses other than (T-init) and (O-pd): T-unit, T-lim, T-hom, T-hom⁻, O-colim, O-init-g | row 6 | spec §9.1 Semantics; `marks-soundness.md` §4.3 |
| the colimit heads, in particular `couni`, still in the head table | row 9 | `limits-free-soundness.md` §12.2 (semantics). The open premise in S37(e′) is about derivability, not soundness |
| (MIX-intro) | row 15 | `marks-soundness.md` §4.6; coinductive half cited |

**Agree with their sources:** rows 1–5, 6 (as "to write out"), 10 (with the proviso in §1), 13, 15 and 16. Row 11 agrees for existence and uniqueness (§5).

## 5. DESC and INIT at citation level

**DESC**
- **DESC₀ at a general μ and DESC_{k+1} at cocartesian θ: sources right, one citation wrong.** Gepner–Heine Col Thm 3.4.6 is about the *cartesian-weighted* lax colimit, which the round-2 review separates from the oriented one. The oriented statement is Def. 3.3.6 with Thms 1.8.1–1.8.2 and Cor. 1.8.4, plus round 2 Q3 for cocartesian θ at every k. Drop Thm 3.4.6.
- **DESC-univ:** cite Loubaton Thm 3.2.3.15 and Cor. 3.2.3.16, the source that was verified (2026-11-21 answer, Q1(a)). Col Thm 4.7.3 is a consistent second source.
- **DESC-tr:** matches Q1(c), with maps.
- **Model mismatch, not mentioned in the note.** The 2026-11-21 answer works in Loubaton's *inductive* univalent (∞,ω)-categories, and Gepner–Heine's oriented category allows non-univalent ones. Theorem K is about the *coinductively complete* theory D ⊂ C. A transfer is needed. It looks routine (sketch, to be written out by the owner):
  - *DESC-tr and groupoid bases.* If E → Y has complete fibres and Y is a groupoid, a map ℰⁿ → E lies over a constant map to Y, hence in a fibre. So E is complete, and the statement restricts to D.
  - *DESC₀.* The classifier of fibrations with complete fibres is itself coinductively complete, since its homs Fun(A, B) are. So it cannot distinguish a colimit in C from its completion.
  - *DESC-univ.* Base change along a cocartesian fibration must preserve the completion maps. That reduces to ℰⁿ → Dⁿ⁻¹. For n = 1 it is that completion preserves products, and higher n follow by induction on homs.
- **DESC_k fillers and marks:** agree with the spec's clauses.
- **§8 (i), points of Desc^μ: passes, with three precisions.** It does not need C″: points of a context are iterated fibres (`marks-soundness.md` §10.5). The entries are not finitely many per generator, since CF-hom is a tower, so the pullback is an inverse limit of stages. And B17 was reviewed for *unmarked* diagram generators only (`limits-free-soundness.md` §10.3), while Desc^μ marks its transversal cells, so the marked version has to be cited or argued.
- **§8 (ii), mates: passes** at argument level.

**INIT**
- **Existence and uniqueness:** the verified answer covers any presentable category of carriers, and D is one (a localisation at a set of maps). So the transfer in "remaining (i)" is immediate at the level of mapping spaces. This also settles §9's owed presentability citation: complete Θ-spaces with coinductive completeness are the presheaves on Θ local for a set of maps (Campion Def. 1.33, ORW Def. 5.25, both already cited in `marks-soundness.md` §1.1).
- **"INIT-J2 is … initiality in the lax hom (Theorem L)" is wrong.** INIT-J2 is uniqueness among *strong* morphisms. Theorem L is a derived rule, and it says that rec is an initial object of the lax hom, which is not a contractible hom (`marked-init.md` §4).
- **New: the pointwise model on [⟦Dᵏ⟧, A] does not exist for every positive Δ.** The derived (higher) clause of spec §9.3, and Lemma 2.1 behind Theorem L, use a model on the lax cotensor A/⟦Dᵏ⟧ (maps W ⊗ Dᵏ → A). An operation with source S needs a map S(A/⟦Dᵏ⟧) ⊗ Dᵏ → S(A).
  - It exists for F ⊗ X, X × F, X × X and X-free sources.
  - For X ⊗ F, X ⊗ X, and a cell variable whose source contains X (a cell out of X ⊗ Dʲ), the time slot would have to move past F, X or Dʲ, and the Gray tensor has no such exchange.
  - *Smallest case.* Δ = (X, f, g : X → X, α : f ⇒ g) with α unmarked, k = 1. At an arrow κ : a → b of A, α's naturality square is a cell α_a ; gκ ⇒ fκ ; α_b (first factor κ, second factor α). An arrow fκ → gκ of A/⟦D¹⟧ needs a cell fκ ; α_b ⇒ α_a ; gκ. The two directions are opposite.
  - It is no problem for contexts that are hom-shaped in X (cocones, Δ_Γ; `unified-engine.md` Lemma U4.5), for map operations out of products, or where the mixed cells are invertible.
  - The rules INIT-J1 and J2 and BREP's own (higher) clause (apex W ⊗ Dᵏ) do not use this model, so they are unaffected. The *derived* lax-level clause, B.1 step 5's last sentence on the directed levels, and Theorem L need a side condition on Δ (sources of the forms in the first bullet, or invertible mixed cells). This should be checked by someone else before the spec is changed.
- **§9 (i) rests on this point.** It says that S([D¹, M]) → [D¹, S(M)] exists for every (∞,ω)-functor S "by acting on cells". That needs S to be enriched for the Gray tensor on the side of the cotensor, which X ⊗ F, X ⊗ X and X ⊗ Dʲ are not. For Δ with the good sources the coinduction in §9 (i) is right.
- **§9 (ii).** "Every open kernel term is an (∞,ω)-functor" is false (§2 item 2), but the proof only uses the source and target grammars. Two small fixes: cotensors by an X-free A are κ-accessible for κ depending on A, not ℵ₁ uniformly; and the spec's grammar has sources beyond the encoded ones (colimits, ⊗ with X), which are accessible as well.

## 6. Closed binders

In closed form a binder is a head h with closed data (P, Δ, body) applied to ρ : P.
- **Easier.** Strict substitution is literally C′'s h[ρ][τ] = h[ρ ∘ τ]. Choices are made on X(P), as for any head. The head order is stable, because substitution never enters the body. R1 and the relational clause are stated once per closed head. None of this needs functoriality.
- **Not easier.** β still needs naturality of the closed body over (P, Δ), so §3's relational interpretation is needed just the same.
- **Caveats.** Two closed forms of one open term get independent choices, equivalent but not equal, so one closed form has to be fixed (the maximal one from the factorization lemma). The closed form is settled for the signature covered so far. `inv` variables, FULL, SUB and general BREP are still being built ("Build comparison cells for closed binders").

So the soundness proof should be written with choices keyed to semantic data (§1). It then covers the open formers in the kernel today, and it specialises to closed binders without change.

## 7. C5⁺: what §10 proves and what it does not

**What the proof uses.** (a) An interpretation of the derivation in X (Theorem K). (b) ⟦t[η_Θ]⟧ = ẽ(t). (c) ẽ ∈ W, from (U). These are correct, and (U) is an extra verified input besides Theorem K.

**What they give (C5-full).** If a closed cell c : t[η] → u[η] is derivable for CaTT terms t, u over Θ, then ⟦c⟧ runs between ẽ(t) and ẽ(u), and essential surjectivity on homs gives a CaTT term w : t → u. Both ends are terms, and only the existence of w is claimed. This also gives the non-collapse half for the whole kernel. §10 cites Prop. 5L in 𝔖 for that, but 𝔖 has been shown to interpret the biclosed fragment and ⟦Γ⟧, not DESC, FULL or SUB.

**What they do not give (C5-ess, which C5⁺ asserts).** For a derivable closed cell e of ⟦Θ⟧ the argument finds a term w with ẽ(w) equivalent to ⟦e⟧ *in X*. C5⁺ says that e is connected to w[η] by an invertible cell *of the kernel*. An equivalence in one model does not produce a derivation.

*Counterexample to the inference.* Add to the kernel one constant k : ⊤ → ⟦D¹⟧ with no other rule. Interpreting k as the endpoint 0 is a sound interpretation in X with ⟦Θ⟧ = Free_∞(Θ), and (a), (b), (c) all hold. If the argument of §10 were valid, k would be derivably connected to an endpoint of D¹. But interpreting k as 1 is equally sound, and 0 and 1 are not equivalent in D¹. So no invertible cell from k to either endpoint is derivable. The argument therefore cannot prove C5⁺ for the kernel either: it never uses that the kernel has no such constant.

The same step was already too quick in `free-objects-proofs.md` §5.2 ("C5-ess similarly") and `limits-free-soundness.md` §3.4 ("C5-ess follows the same way"). Proposition C5w itself is stated only for cells between terms, and it stands.

**What would prove it.** This is homotopy canonicity for ⟦Θ⟧, and the standard method is gluing. Let 𝓕 be the oriented category presented by the closed kernel, with derivable cells, and N := 𝓕(⊤, –). Interpret the whole kernel in the gluing category of triples (S, X, s : S → N X), with ⟦Θ⟧ over ⟦Θ⟧ as (Free_∞(Θ), ⟦Θ⟧, η). Then every closed cell of ⟦Θ⟧ factors through η up to an equivalence of N⟦Θ⟧, and those *are* derivable invertible cells. The repository has this argument for chapter 8 alone (Theorem S40(a)′ part 3), and `one-sort-closed-structure.md` §7.3 records that extending it to limits and INIT was not checked. The new inputs are:
- 𝓕 has the formers with their full universal property. For BREP this uses the coherence clauses (C1)–(C4).
- The gluing category interprets every former over 𝓕. Limits, FULL and SUB should be direct, since N preserves limits. Initial models need an initial model over the base N(μΔ). DESC needs descent for the glued category at the cocartesian class. BREP-β needs the relational interpretation of §3 again, now over 𝓕.

No counterexample to C5⁺ is known. It is a real open statement, not a corollary. If the gluing argument stalls, it is a good question for the external researchers in the general form (canonicity for free objects in a type theory with these formers).

**Wording: "L-term over Θ".** §10 ends with "CaTT terms are L-terms by restriction along 𝕋_L → 𝕋". The restriction goes the other way: every L-term is a CaTT term, and not conversely. For Θ = D² ∨₀ D², the reverse interchanger is a cell of ⟦Θ⟧, because interchange inside an object is an equation, and it is a CaTT term over Θ. It is not an L-term over Θ, because across the objects of Θ L has the interchanger in one direction only. So C5⁺, and Proposition S40.1 and spec §8.5 with it, should say "CaTT terms over Θ" (equivalently, L-terms in the single hom 𝒦(⊤, ⟦Θ⟧)). Read literally, C5⁺ is false at that Θ.

**Consequences.** Spec §8.5's "relative to C5⁺" must not be replaced by "relative to E11". Its semantic form, proved without C5⁺ for chapter 8's fragment, is unaffected.

## 8. §11's list of hypotheses

Missing from it:
1. naturality of bodies, i.e. BREP-β over L, also at Φ = X (item 3 lists only general Φ);
2. the positivity lemma in the form of §3 (iv), and identity extension;
3. the transfer of DESC to the coinductive theory, and the marked version of B17 (§5);
4. the side condition for INIT's lax-level clause (§5);
5. gap marks and \ᵐ ("Get the groupoid core by comprehension"), which item 4 leaves out;
6. the rows missing from the table (§4): BREP's carrier mark, sorts over bases, the h-level clauses, `couni`;
7. (T-init)'s soundness reference, listed in row 7 as to be checked;
8. for C5⁺ only: (U), which is verified, and the gluing argument of §7.

C″'s step 5 (X(Γ) as an (∞,ω)-category) can be dropped from the list. The repair in §3 uses only the point spaces of `marks-soundness.md` §10.5, taken in each 𝒱^J.

## 9. Open items

| Item | Owner |
|---|---|
| §3's relational interpretation, with its to-do list (i)–(iv); β's soundness over L until then | "Prove the whole kernel sound" (E11) |
| Table corrections and missing rows (§4) | same |
| DESC's transfer to the coinductive theory; the citation fixes (§5) | same |
| The pointwise model on lax cotensors: side condition for INIT's derived higher clause and Theorem L (§5) | same, with "Encode BREP β on cells and telescopes" for the syntax |
| C5⁺ by gluing, and its wording in S40.1 and spec §8.5 (§7) | same, with "Settle chapter 8's multimap judgment" as consumer |
| Chapter 8's rows and gap marks | "Settle chapter 8's multimap judgment"; "Get the groupoid core by comprehension" |
