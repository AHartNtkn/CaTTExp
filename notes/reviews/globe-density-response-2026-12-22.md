# Independent check of the globe-density response

*2026-12-22, thread "Verify coherence for homwise Steiner diagrams". The reviewer wrote neither the prompt nor the response. Object: `conjectures/answered/globe-density-derivability-analysis-2026-12-22.md` and `-check.py` (commit feaf8d50).*

**Verdict: pass, argument level.** (D) is independent of the six formers. (C), with an invertible comparison, is derivable. The principle in §6 is equivalent to (D). No step needs repair. The limits on what follows are in §5 below. Nothing here is formalized.

## 1. Collapse, §1

| Step | Verdict |
|---|---|
| §1.1, comparison (a s)σ ≃ a | passes. The generator comparisons are 1 below the last pair, 1_x and u on it, and a unit filler. All are invertible, and only u is used, so no adjoint-equivalence data is needed. The uniqueness used is that of strong model morphisms (INIT-J2). A lax version would not suffice |
| §1.2, whole fibre | passes. q r ≃ 1 is the face law. r q ≃ 1 is (1) at a = i plus uniqueness of localisation |
| §1.2, packaging over N | passes. R(I), R(J), R(∗) at index m are Σᵐ of I, J, ∗ |
| §1.3, without cell constructors | passes. The contraction concerns maps into W and an invertible cell between them, so it does not assume (C). The induction restricts to the two vertices, which σ_{n+1} fixes for n ≥ 1 |
| §1.4, strict remark | passes. The isomorphism-filled square has two distinct boundary paths, so it has no strict map from I × I with that boundary. Strict ω-categories therefore fail former 3 as stated |

The prompt's "(C) fails in strict ω-categories" is about strict equality of maps. It is not a counterexample to (C) as asked.

## 2. The model, §§2–4

An object is (A, P), with P a set of arrows up to equivalence, containing the equivalences and closed under composition. Maps preserve P. I re-derived each former by the same test: the underlying universal property holds, and a map is allowed on one side exactly when it is allowed on the other.

| Former | Why it keeps its universal property |
|---|---|
| Gray tensor | F : A ⊗ B → C is allowed iff it preserves (p, b) and (a, q). Objects of A ⊗ B are represented by pairs |
| Both residuals, exponential | "F(a, –) preserves Q for every object a" is factoring through the full part on allowed functors. "F(p, b) ∈ R for every b" is the componentwise class |
| × as a localisation of ⊗ | pure arrows go to pure arrows, and (p, q) = (p, 1)(1, q) generates the product class |
| Cells | X ⊗ (Dᵏ)^♭ → B is an underlying cell with allowed end maps. Its invertibility is computed underneath |
| Limits, including lax | an arrow is distinguished iff its projection to every object leg is. The lax cone cells impose no condition, by the row above. j preserves the class |
| Colimits | dual, with the class generated from the legs |
| Full subobjects | restricted class. Factoring is a condition on points, and the predicates are invariant under equivalence |
| Localisation | J ≃ ∗ in the base, so W × J adds no distinguished arrow that W × {0} does not already give |
| Initial algebras | the category of models is accessible and has limits, so it has an initial object. The step to check is that limits of lifts (2) need T and B, but not S, to preserve limits. That holds |
| Cell constructors | [Dᵏ, X] → [∂Dᵏ, X] in the model has the underlying cells as its lifts. Working over [Dᵏ, L] for based sorts is needed and is done |

Monos are the point where the model differs from the ambient. A^♭ → (A, P) is mono, and an underlying equivalence, but not an equivalence. This agrees with the image signature, whose models are monos and not full subobjects.

## 3. The evaluation, §5

- K(W) is the underlying core. A space has only one decoration.
- M(Dⁿ, W) is the space of all underlying n-globes, since globes have the least class.
- The domain of ev_W therefore has only equivalences distinguished, and ev_W factors through A^♭ → W.
- For W = I^♯, a section of the image gives a map I^♯ → I^♭ over I^♯, which must fix the edge. The edge is distinguished only in the source, so there is none. This step does not use the identification of the image.
- The exact formula (3) also holds. It uses globe detection in the base.

The prompt listed "if every globe of C lifts, then Im_B(v) ≃ C" among constructions available in the language. At C = W that is (D). It is a fact about the ambient and is false in this model.

## 4. The equivalent principle, §6

Passes in both directions. (4) gives (D) by applying it to the image. (D) gives (4) by the recursor, a section, and monicity. "Weakest" means only that (4) is equivalent to (D). It is not a reduction to something easier.

## 5. What follows for SUB, and what does not

1. **(D) is not a part of SUB.** The model interprets the inv instances of SUB: take the underlying wide subobject with the restricted class. So SUB does not prove (D). Conversely (D) with the formers gives the existence part of inv SUB-uni (`groupoid-core.md` §1.8, using the derived (C)). Replacing SUB by (4) is therefore a strengthening. It excludes models that SUB allows, including every model with extra structure on arrows of this kind.
2. **The k = 2 failure is about one formula.** It shows that the *image* formula for the k-core cannot be given SUB's lifting rule by any proof from the six formers. It does not show that no other term from those formers has that rule. The model cannot decide this, because it has k-cores.
3. **The core itself is not affected.** Theorem P's lift uses that j is mono, not (D), so the case k = 1 needs no density.
4. **Only the six formers are covered.** DESC and DESC-tr are not in the list. Whether they hold in the model is not checked. Colimits indexed by groupoids look unproblematic, because every distinguished arrow over a space lies in a fibre up to equivalence. The directed cases need an argument.

## 6. Checks run

- The response's script: exit 0, with the counts stated in its §7. It covers posets and maps of a three-element set.
- An independent throwaway script on five small categories, including ones with several parallel arrows or nontrivial isomorphisms (the interval, the idempotent monoid, ℤ/2, the multiplicative monoid ℤ/3, the walking isomorphism). The two product classes agree, and currying agrees in 2,144 cases. For all 8 decorated targets, a section up to natural isomorphism exists exactly when the class is least. It fails for 3.
- Both are one-dimensional. The Gray tensor, lax limits, cell constructors and accessibility were checked by argument only.
- The citations to Campion, Kerodon and Loubaton were not opened. They are used for standard facts: cubes generate, and an accessible category with limits is presentable.

## 7. Open items

All proposed to the thread "Get the groupoid core by comprehension", which owns S64(c⁗).

1. DESC and DESC-tr in the decorated model, before anyone says (D) is independent of the whole kernel.
2. Whether a k-core with SUB's lifting rule, k ≥ 2, is definable from the six formers by some other term.
3. Agda for the countermodel's smallest instance (standard 9): decorated categories, and no section at the interval.
