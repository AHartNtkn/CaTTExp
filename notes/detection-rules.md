# The three detection rules: (GLB), (tr-cc), (FIB-tr)

*2026-12-23, ledger E32 (also S90, E25, E27). By "Check the strict inner interchange proof", at the coordinator's request. By hand, argument level. Checked in `reviews/detection-rules-check-2026-12-23.md`; its G1–G3 and the remark on (DESC-cc) are applied. (EQ-pt) is now derived from the other rules (`conjectures/answered/invertibility-cores-exactness-r6-eq-pt-2026-12-22.md`; first reading `reviews/eq-pt-derivation-check-first-reader-2026-12-22.md`). This note asks what the three rules that carry that proof really assume.*

## 0. Outcome

| | (GLB) in (MIX-intro) | (tr-cc) | (FIB-tr) with (tr-lift) |
|---|---|---|---|
| In plain terms | two maps out of an object agree up to a given cell as soon as they do on its globes | a lift that is universal at points and at each cell is universal as a family | cocartesian lifts of single arrows assemble into transport along a lax family |
| Hidden principle | **globes see all non-invertible mixed cells** (the uniqueness half of density) | **points detect invertibility**, for families whose naturality is already good | **pseudo families determine lax families** |
| Derivable from the rest? | not known. From (EQ-pt) as now proved it would be circular | not known. From (EQ-pt) it would be circular. It splits into a formal part and two detection clauses (§2) | not known. It reduces to one instance for each base (§3) |
| Can it be weakened? | yes, for (EQ-pt): one-sided, at W = ⟦D¹⟧, with two parameters and no ℕ. (OBJ-gap) at k ≥ 3 still uses the family 𝔻 | yes: (INV-pt) for product families, and two clauses | yes, to the universal lax cell. Not by a lax (CF-1) |
| Soundness checked? | yes | yes, after a repair | yes, relative to straightening, which is cited |
| Spec = what the proof proves? | yes. Two stale remarks | yes | yes. One stale status line and one missing certificate |

**None of the three is unsound as far as I can see, and none is shown to be redundant.** They are assumptions of the kernel, and the spec should name them as such. The honest list of detection assumptions of K_A without (EQ-pt) is these three, and (FULL-mark) at points with (G-abs), which fix what a point is. (DESC-cc) stands beside them: it recognises a preserving map over a glued base from its pieces. That is detection along a cover, not at points.

## 1. (GLB)

**What it says.** To see that t : (A, W ▸ Z) inverts every mixed cell, it is enough to test squares whose outer parameters are globes with groupoid parameters.

**What it hides.** Let A_good → A be the pullback of the monic map from the cartesian to the lax cotensor, Z^W → [W, Z], along the curried t. A map V → A factors through it exactly when t is good on V. The premise of (GLB) says that A_good receives all globes. The conclusion says that A_good ≃ A.
- So (GLB) is an instance of density (D), "a mono that receives all globes is an equivalence", for monos of this form.
- In the other direction, (GLB) gives only half of (D), and this is a statement *about the models*, not a kernel derivation. The premise tests maps out of the cylinders U ⊗ 𝔻_n ⊗ I, and a mono that receives globes need not lift those for a generic n (G2 of the check). For a mono J → A that receives all globes, the argument of r6-eq-pt §2 makes the two maps A ⇉ (A ⊗ I) ⊔_{J ⊗ I} J agree. So maps out of A are *determined* by their restriction to J. It does not *produce* a map A → J. That is the part that (EQ-pt) adds, for J fully faithful.
- So "close to density" is right for uniqueness, and wrong for existence.

**Derivable from (EQ-pt)?**
- *Circular with the present proof.* r6-eq-pt §2 uses (GLB-Σ). A kernel can take one of the two as primitive and derive (EQ-pt), or take (EQ-pt) and ask for (GLB). It cannot justify both from each other.
- *With (EQ-pt) taken as primitive, still not known.* One wants (EQ-pt) at A_good → A. A generic point lifts. Full faithfulness asks that the square on an arrow family X ⊗ I → A be good for *every* X, once its ends are good. (GLB-Σ) gives it for X = U ⊗ ΣC, so for all arrow families between two *fixed* points. For moving ends one meets the same question one level up. If Z is `grpd_k` for a numeral k, this stops and (GLB) follows. For general Z it does not stop.
- *What would close it:* a preserving map of cocartesian fibrations that is `inv` at a generic point of the base is `inv`. The known proof of that lemma uses the mixed half of (GLB) (ledger E27 (c)).

**A weaker rule is enough for (EQ-pt).** The proof uses (MIX-intro) once, at t : (A, ⟦D¹⟧ ▸ P), with X := U and X := U ⊗ ΣC, and Y arbitrary. So this is all it needs:
```
(GLB₁)   α a 1-cell between maps A → Z.  Γ, U grpd_1, C, Y : ⋆ ⊢ the square of α ∘ (a, b) is inv,
         for a : (X, ⟦D¹⟧ ▸ A) and b : (⟦D¹⟧, Y ▸ ⟦D¹⟧) generic, at X := U and at X := U ⊗ ΣC      ⟹   α ps
```
It says: a lax transformation is pseudo if it is pseudo on arrows with groupoid parameters and on arrow families between fixed points. With Y and b generic it is an instance of (MIX-intro) with (GLB-Σ), and it is what the derivation of (EQ-pt) proves. (An earlier version had b = 1. That has a weaker premise, so it is a stronger rule; G1.) It is finite and has no 𝔻 → ℕ. It is sound by the same proof, since D⁰ = ⊤ and Dʲ⁺¹ = ΣDʲ.

**Who else uses (GLB).**

| Use | Form needed | Still needed in K_A? |
|---|---|---|
| (EQ-pt), r6-eq-pt §2 | (GLB₁) | yes |
| (OBJ-gap), by GT′ at k = 1 (`reviews/globe-test-gt-check-2026-12-22.md` §2), which feeds every k | right parameter 𝔻_n ⊗ U′, generic n | yes, for inner gaps at k ≥ 3. At k ≤ 2 the gap mark's own clauses suffice |
| (GRPD-intro) with a globe-restricted premise (§3 there) | left parameter U ⊗ 𝔻_n | I found no consumer once SUB is gone |
| (GRPD-intro-rel) with (GLB) | its own primitive clause | no use left (`object-marks-as-data.md` §2.3) |
| `k-core-theorem.md`, `collage-rule.md` §§4, 8 | none | – |

So the full family 𝔻 stays in the kernel only for (OBJ-gap). A proof of GT′ at k = 1 with right parameters U′ and ΣC ⊗ U′ would remove it. The present method does not give one: for an arbitrary C, the step of Lemma 1 leads back to the same claim for all right parameters, with no base case (G3).

**Soundness against the text.** `no-go-reexamined.md` §1.6, checked in `reviews/globe-tests-check-2026-12-22.md`.
- *It proves what the rule states.* Step 2 there instantiates X and Y at globes only, with U = ⊤. So the restricted premise is what the proof uses. It covers a context Γ because a mark is judged at each instance.
- *It is a theorem about Cat_ω and the inductive model:* an ω-category has no cells except its globes. That is the place where the kernel says that its objects are ω-categories and nothing more.
- *Relative to:* completeness of the two models (cited), as for (MIX-intro).
- *Stale in the spec:* the clause for (GRPD-intro-rel), if `object-marks-as-data.md` is adopted, and the sentence that the soundness of (GRPD-intro) is part of (GLB)'s, since that form is derived.

## 2. (tr-cc)

**What it says.** Transport along c has a universal lift λ_c. If θ is another lift that is distinguished, the comparison between them is `inv`. "Distinguished" is asked at points and at every positive cell, level by level.

**What it hides.** Take X = ⊤ and c = 1. Then it says: *a cell between maps that is `inv` at points, and has `inv` naturality, is `inv`.* That is (INV-pt). So point detection for cells was already a primitive rule, under another name, before (FULL-mark) at maps or (EQ-pt) were added. This is the clearest case of a hidden assumption among the three.

**Derivable?**
- *From (EQ-pt)* (`kernel-shortcuts.md` §4): the route is now **circular**, for a second reason besides the missing induction. r6-eq-pt uses (tr-cc) in §1.1 and in its last step. It is not circular if (EQ-pt) is kept as primitive, but the infinite tower remains: `dist` is a statement at every level, and `inv` of a family needs one inverse.
- *From (INV-pt) and the 𝔻-form of (GLB)*: one would show the comparison pseudo on U ⊗ 𝔻_n by recursion on n. That needs the levels of the (CF-hom) tower indexed by an internal n. They are indexed by numerals outside the kernel. So this does not work as it stands.

**A split into what is formal and what is not.** State the lifting rule in its usual, stronger form:
```
(tr-lift⁺)   for c : c₀ ⇒ c₁, c′ : c₁ ⇒ c₂, s : W → c₀*E, T : W → c₂*E over B:
             precomposition with λ_c is LIFT from 2-cells pr₁ ∘ tr_c ∘ s ⇒ pr₂ ∘ T over c′
             to 2-cells pr₀ ∘ s ⇒ pr₂ ∘ T over c ; c′
```
This is "λ_c is a cocartesian family" in the textbook sense. The present (tr-lift) is the case c′ = 1. Given (tr-cc), it follows from (tr-lift) by (tr-comp). Then:

| Derived rule | From (tr-lift⁺) alone? |
|---|---|
| (tr-nat), along B′ → B and along X → X′ | yes: λ_c restricted along a map has the same universal property, because s ranges over all W |
| (tr-comp), identity and composite | yes: universal lifts compose |
| (tr-ps): λ at a pseudo c is the chosen lift ℓ^♮ | **no** |
| (tr-map): a preserving map takes λ to λ | **no** |
| point detection over ⊤, used in r6-eq-pt §1.1 | **no**: this is (INV-pt) |

So (tr-cc) is equivalent, for the uses I know, to (tr-lift⁺) with three clauses: (tr-ps), (tr-map) at preserving u, and (INV-pt) for product families. Each says one thing, and none mentions the predicate `dist` on families. *Argued for the uses in spec §9.2 and r6-eq-pt. That (tr-cc) itself follows from the three is not shown.* This gives "Rewrite the kernel summary sheet" a choice: one strong rule, or three weak ones.

**A better single rule** (`kernel-shortcuts.md` §4, checked in `reviews/small-certificates-collage-tr-lift-check-2026-12-23.md` §3). State the lifting property at every distinguished θ, not only at λ_c. That is equivalent to (tr-lift) with (tr-cc), and it says the assumption openly: *a family recognised as distinguished from its points and naturality cells is cocartesian as a family.* Over the base ⊤ it does not follow from the other fibration clauses: they hold in modules over (ℤ, ≤), and it fails there. I now recommend this form over the split above and over the present pair.

**Soundness against the text.** `reviews/fib-tr-lift-form-check-2026-12-22.md` §1.3, for the repaired premise.
- The spec's premise is the one that the proof uses, orientation included. The pointwise version was unsound, and is excluded by `Descent/FibTrPointwiseCC`.
- *The tower is harmless in C.* The proof checks invertibility at each cell separately, and each check uses one level. Like every rule with an `inv` entry it is for evidence without tower sources.
- *Now written* (`former-certificates.md` §7, checked)*:* the certificate that Y → ⊤ is `cocart` with distinguished = `inv` (A1 of the first reading). Every use over ⊤ needs it.

## 3. (FIB-tr)

**What it says.** p : E → X is `cocart` when arrows of X lift, in families that factor through a product B × ⟦D¹⟧. (FIB-tr) says that such a fibration also has transport along families out of the lax B ⊗ ⟦D¹⟧, as a map over B, with a universal lift.

**What it hides.** The premise is about pseudo families, the conclusion about lax ones. In a model where an object is determined by its cells, the one gives the other, because a transport map is built cell by cell from the hom tower. In general it does not:

> **Example** (`eq-pt-independence.md` §7.1, confirmed here in §4). In modules over (ℤ, ≤), s : ⊤ → ΣM satisfies (CF-1), (CF-hom) and (CF-wh). Transport along the lax family M ⊗ I → ΣM would be a map M → ∅.

This is where r6-eq-pt gets its map W → J. The proof shows that E → ΣW is `cocart` by looking only at *pseudo* arrows, whose fixed-end object is a groupoid, and so meets the point premise. Then (FIB-tr) returns a map on all of W. So (FIB-tr) is the rule that turns information on points into a map on a directed object.

**Reduction to one instance.** Every c : B ⊗ I → X is ev_X restricted along ĉ : B → [I, X]. By (tr-nat), tr_c is the pullback of tr at ev_X. So (FIB-tr) for all c is equivalent to its instance at c = ev_X, and that instance is a map
```
ℓ : p ↓ X → [⟦D¹⟧, E]        on the LAX comma, with its universal property,
```
where (CF-1) gives ℓ^♮ on the pseudo comma only. So the rule can be read as: *the lift operation extends from the marked comma to the lax comma.* Conversely the universal property at ev_X gives it at every c, because s ranges over all W.

**Should `cocart` ask for this ℓ from the start?** It is tempting, since (FIB-tr) would become a projection and not a rule. The cost is exact:
- every rule and certificate that concludes `cocart` must supply the lax ℓ;
- r6-eq-pt could then not conclude that p_E is `cocart`. The lax ℓ for p_E contains the map W → J that is wanted. So the present proof of (EQ-pt) would fail, and (EQ-pt) would have to be assumed again, or found in another way.

So there is a real choice of where the assumption sits: in (FIB-tr) with a pseudo premise, or in (EQ-pt) with a lax definition. The first has fewer rules. The second states its assumption more openly. I recommend the first, with the assumption written next to the rule. (The full lax *adjoint* is not an option in either case: spec §9.2, "Why not a full lax adjoint".)

**Derivable?** Not known.
- Not from limits, colimits, cotensors, Σ, × and Core: the example.
- Not from lax DESC₀ in any way I see. DESC₀ builds fibrations from transport maps. (FIB-tr) reads the transport off an arbitrary fibration. It is the statement that every fibration over B ⊗ I is glued.
- From (EQ-pt) as a primitive: one would take the object of distinguished arrows over c and show that its source map to c₀*E is `inv`. Its arrows are squares with a *distinguished* filler. That is a restriction on arrows, not on points, so FULL does not form it.

**Soundness against the text.** Spec §9.2 and `kernel-soundness.md` §43.5, checked in PR 2040.
- *It proves what the rule states:* any X, any B, any lax c, and (tr-lift) for all W.
- *Relative to:* the mixed collage form, that every fibration over B ⊗ I is a map E₀ → E₁ over B (Gepner–Heine 2608.02592, Cor. 2.3.24, cited), and the identification of the kernel's `cocart` with their notion. The second is where the pseudo premise is matched with a lax conclusion, so it is the citation to look at again.
- *Stale in the spec:* "The statement of (tr-lift) for families over B ⊗ ⟦D¹⟧ is argued, and its independent check is ledger E25." It has been checked. "Higher cells of W" is by a routine induction that is not written out.

## 4. Check of `eq-pt-independence.md` §7

**Correct, with one precision.**
- *The pseudo cotensor.* Right. In 𝒞_M it exists, but it is not computed on underlying objects. The fibre of [I, ΣM]^♮ over (s, t) is empty, while its underlying version is ℤ. I found the same independently (§6 of the first reading). Theorem 5.1 of the independence review speaks of the lax cotensor, so it stands, and the warning is added there.
- *The run at W = M.* Right. P is the comma s ↓ ΣM. E = ⊤, and p_E = s is `cocart`. Section 3 of the proof is vacuous. The proof breaks at (FIB-tr) along φ, and only there.
- *The map of rules to steps* (§7.2). Right. Add that (GRPD-intro) at k = 1 and the marked-residual test are used in §4, for A₀.
- **Precision.** "Lax DESC₀ over A ⊗ I [is] undefined or unsound in 𝒞_M". A ⊗ I is defined there, since I has the trivial action. What is undefined is U ⊗ ΣC for two modules. And R_μ, in which DESC₀ states its comparison, needs (FIB-tr), which fails.
- *Pseudo-only descent, and no FULL at points.* Right as statements about this proof. They are not models.

## 5. Items

| Item | Owner |
|---|---|
| Independent check of §§1–3 | done, `reviews/detection-rules-check-2026-12-23.md` |
| (tr-cc): choose between the strong rule and the split of §2; show or refute that (tr-cc) follows from the three clauses | "Rewrite the kernel summary sheet", who has the question, with this thread |
| GT′ at k = 1 with right parameters U′ and ΣC ⊗ U′, which would remove 𝔻 from (GLB), or a proof that it cannot be done | "Verify the repaired inner interchange proof" |
| Whether `cocart` in the spec is Gepner–Heine's notion in the sense that (FIB-tr) needs | "Check the strict inner interchange proof" |
| Spec: name the hidden principle next to each rule, the stale lines of §§1 and 3, and A1 | with the (EQ-pt) change, "Get the groupoid core by comprehension" |
| The precision of §4 | "Prove the whole kernel sound" |
