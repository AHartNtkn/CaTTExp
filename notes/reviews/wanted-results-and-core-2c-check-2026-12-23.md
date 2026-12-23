# Check of `wanted-results.md` (S106) and of §2C of `core-and-points-operations.md`

*2026-12-23, thread "Get the groupoid core by comprehension", at the coordinator's request. Argument level.*

## Verdict

- **`wanted-results.md` §0.1 stands.** I tried to find a wanted result that needs a rule about a generic point, and found none. Propositions 1 and 2 hold, with the inputs named in W1 and W2. One claim of §1 is too strong (W4): constructions that use initial models or colimits in the fibres move to **T**, not to Yes. That does not bring back a point rule.
- **§2C is correct, and it answers the question "four operations or one universal property?"** The core is one limit in the kernel's own form, once the cone shapes are extended to sources that are linear initial models. That is a generalisation of the cone shapes that BREP already has, not a new kind of rule. Items 1–4 hold. Item 5 holds, but it uses one lemma, that the constant map Y → [I, Y] is monic, and the note gives no source for it (C3). Neither (susp) nor (gen) is used, provided that lemma does not use them.
- **One conflict between proposals:**
  - `invertible-cells-by-coherence.md` keeps the condition that a signature has no entry of type ≡. Its refused examples N1, N2 and N4 rely on that condition.
  - Img(g) (`full-by-image.md` §1), and so (obj)/(gen), need such entries: "d inverse to the comparison".
  - The linear signatures of §2C, clause 2, also allow them.
  - One of the two must change. See W1 and C5.

## `wanted-results.md`

**W1. Proposition 1 holds.**
- J with v, s and the inverse of the comparison is a model of the signature of Img(ι).
- Initiality and (obj) give s′ : W → J with v s′ ≡ 1.
- A fully faithful map is monic, so s′ v ≡ 1.
- The proof that a fully faithful map is monic (`eq-pt-derivation.md` §3, second bullet) is already in family form. It lifts the universal equivalence on the kernel pair J ×_W J, which is a family, and it lifts higher cells by pulling back over boundary families. It does not use the last bullet of §3, the one that lifts a generic point.
- The converse is right.
- The one open input is §6.1: the signature of Img(ι) needs entries of type ≡, which conflicts with the invertible-cells note.

**W2. Proposition 2 holds,** given steps 1–3 of `collage-rule.md` §5, Proposition 3. They build J ⊆ W as a pullback of the invertible part along α, and they use no point. ι lifts because ι ; α is invertible. Then Proposition 1 applies.

**W3. (obj) is (gen).** (obj) here is the same operation as (gen) of `core-and-points-operations.md` §2A, and Proposition 1 is (E′) there. Use one name in both notes and in the ledger.

**W4. §1 overstates "initial models are available over G".**
- They are available. But a construction at b that uses μ, or a colimit, becomes a construction over G, and the step from it back to the value at one b is base change of an initial model along b : ⊤ → G. That step is descent, **T**.
- Limits, commas and homs are stable under base change by pullback pasting, so for them the rewriting is **Yes**.
- So the rewriting of §1 is Yes for constructions made of limits, commas and homs, and **T** for those that use μ or colimits in the fibres. Add this to §1 and to the rows of §3 that depend on it.
- It is not a point rule: the version with families needs no point. It needs only the transport that the rows marked T already wait for.

**W5. Attempts to break §0.1.** For each candidate, the version with families is the right statement, and it needs at most **T**, **O** or **F**:

| Candidate | Version with families | Needs |
|---|---|---|
| A right adjoint from a universal arrow at each object | a section of (ι ↓ R) over Core(B) that is initial in each fibre. This is said by the vertical hom from the section being Inv | **T** only, to restrict to one b |
| S¹ is connected: every point is merely equal to base | ⊤ → S¹ is an effective epimorphism | **T** |
| Whitehead's theorem, at all basepoints | homotopy groups as a family over Core(A) | **T**, and **F** for fibrewise truncation |
| A property of one specific object a, such as Yoneda at a | a is a term ⊤ → C. No generic point is involved | nothing |
| Induction on a higher inductive type | families | **T** |
| Essential surjectivity as a property, not as a section | Core(A) → Core(B) is an effective epimorphism | **T**. The pointwise version would need a truncation at a point. For the fully faithful maps of Proposition 1, a section and an effective epimorphism agree, since a monic effective epimorphism is invertible |

**W6. C becomes Yes with §2C.** By `core-and-points-operations.md` §2C item 4, "Core(Y) is a groupoid" is a theorem of the extended limit form. So **C** in §3 and §4, and its dependence on O2 and descent, can be replaced by "§2C". The "ℕ is a groupoid" row is then Yes too.

**W7. F is sound.**
- Every map A → G into an ∞-groupoid is exponentiable. A map [2] → G factors, up to equivalence, through ⊤, so the Conduché condition holds. In fact Cat_ω/G ≃ Fun(G, Cat_ω).
- So the universal property of §4 holds for every W over G.
- §2C lists it as the linear entry L ×_G A, which agrees with this.

## `core-and-points-operations.md` §2C

**C1. Items 1–3 hold.**
- Item 1 needs one sentence. A map of models of μ(X; η; datum) is any map that commutes with η: the datum is a property, so it is preserved automatically. Without that sentence, η r ≡ 1 does not follow from initiality, because η r has to be a model map.
- Item 3 needs the naturality of η, that is |⟨h⟩| η ≡ η ⟨h⟩, which holds by the definition of |–| on maps. With it, ι ⟨h⟩ = ε η ⟨h⟩ ≡ ε |⟨h⟩| η ≡ h r η ≡ h.

**C2. Item 4 holds.**
- The inverse of |W ⊗ I| → |W| comes from the transpose W → Z/I of η, followed by the datum Z/I ≃ Z, at Z := |W ⊗ I|. Both composites are ≡ 1 by uniqueness out of the initial models.
- The step from "maps W → Core(Y)/I correspond to maps W → Core(Y), naturally in W" to "Core(Y) → Core(Y)/I is invertible" is the Yoneda argument at W := Core(Y)/I. It is legal because the correspondence is induced by the constant map.
- The other side needs the datum on both sides, as the note says.

**C3. Item 5 holds, with one lemma to cite or prove, and one sentence to fix.**
- The sentence "every arrow of |W| is a degenerate one" is wrong as written: the arrows of |W| are invertible, not degenerate.
- The correct computation is [I, E] ≃ [I, |W|] ×_{[I,Y]²} [I, Y] ≃ |W| ×_{[I,Y]²} [I, Y] ≃ |W| ×_{Y²} (Y² ×_{[I,Y]²} [I, Y]) ≃ |W| ×_{Y²} Y = E. The steps use, in order: cotensors preserve limits; |W| is a groupoid; and **Y → [I, Y] is monic**.
- I found no derivation of that lemma in the notes. A retraction (evaluation at an end) is not enough: a map with a retraction need not be monic, for example ⊤ → S¹.
- The lemma is true semantically: the constant map is fully faithful, since ev₀ ⊣ const and the unit is invertible.
- In the kernel it should follow from (CONN), through the same adjunction. **This is the one step that decides whether the derivation is free of (susp) and (gen).**
- Also state that the cell f ≡ g agrees on W with the given cell. It does, because σ η is (η, the given cell). Without this, item 5 gives injectivity on maps but not the inverse of the diagonal Core(Y) → Core(Y) ×_Y Core(Y) that §2B's mono asks for.

**C4. (susp) and (gen) are not used in items 1–5,** given C3. (gen) is still used by §2B's (CORE-uni) for a general W, and **step 1 of that derivation abstracts over a generic arrow**: "for the generic arrow a of W … a lifts to P. That gives a section." That is a step of the kind the redesign removes. It needs a proof in family form. The premise would be "[I, W] → [I, Y] lands in the invertible arrows", and the section of the comparison would be built over that family. The naive version, through E ⊗ I → Core(Y), does not work: the lax squares of E have directed 2-cells, so they are not inverted. Owner: the author of §2B/§2C.

**C5. The linearity claim.**
- *The claim is right at argument level,* with three corrections to the reasons:
  - |W| preserves colimits because |–| is a left adjoint, the reflection onto groupoids.
  - A × L uses that × is cartesian closed, which is (C1′).
  - L ×_G A uses W7.
- The free algebra on a colimit-preserving signature is ⊔ₙ Fⁿ(S(W)), followed by quotients. Both steps preserve colimits.
- *Soundness is for presentable models,* by the adjoint functor theorem. The reference models are presentable. Say so in §6 of whichever note states the rule.
- *Clause 2 allows ≡ between maps out of L(X).* This is the conflict named in the verdict. A way out that keeps both proposals: allow ≡-entries in signatures **only in linear signatures, between maps out of L(X)**. Check that N1, N2 and N4 of the invertible-cells note are not linear signatures of that kind. They are about entries of type ≡ between variables of the context, not about cells between operations of a sort. Owner: "Make the kernel uniform in CaTT style".
- *Recommendation:* keep the general linear form, by rule 4. If the claim's proof stalls, the specific entries |W|_k, A ⊗ W, W ⊗ A, A × W and W ×_G A are each sound on their own.

## Open

| Item | Owner |
|---|---|
| C3: Y → [I, Y] monic, from (CONN) | "Check the strict inner interchange proof" (author of §2C) |
| C4: (CORE-uni) step 1 in family form | the same |
| C5: ≡-entries in signatures, reconciled with N1, N2, N4 | "Make the kernel uniform in CaTT style" |
| W3: one name for (obj)/(gen) | "Verify the repaired inner interchange proof" |
| W4: §1 and §3 rows that use μ in fibres moved to T | the same |
| W6: C replaced by §2C in `wanted-results.md` | the same |

## Addendum: §2C as it now stands on main (same day)

The first pass above read §2C before three parts were added. This addendum checks them, and the three steps the author asked to test hardest. C1–C5 stand. Only C5's reason is sharpened (A3).

**A1. "Clause 3 cannot be avoided" holds.**
- Interpret every operation by the projection that forgets the A's, followed by h when W occurs. Then every map L → X built from the operations is a projection, or a projection followed by h. So every cell entry can be the identity, and Y is a model.
- If μΔ(W) ≃ |W| over W, then h extends along W → |W|. At W = Y = I with h = 1, I would be a retract of a groupoid, which is false.
- The step "η is a term W → μΔ(W), sent to h" is right, because linearity puts exactly one W or X at the bottom of each source.

**A2. The groupoid as two ordinary entries c, r over [I, X] is right, with one sentence to add.**
- c and r make every 1-cell of X the arrow of a cell of type ≡.
- That higher cells are invertible too comes from c acting on the higher cells of [I, X]. A 2-cell α : f ⇒ g is an arrow of [I, X] with identity ends. c sends it to an arrow of [I, X]^≡ = [J, X], and a lax arrow between maps out of J is invertible at the invertible generator. This is the same pseudo-naturality at an invertible cell that S5 of the invertible-cells check accepts. Say this, or state c and r at every level k, as the note offers.
- Example 2 (b_f with no law, on the walking composite) is correct, and it shows why [I, X] sources cannot be allowed in general.
- "Closure under colimits from the core" is right. The cocone into Core(Q) is compatible because ι is monic, and a retract of an equivalence is an equivalence.

**A3. Linear signatures preserve colimits. The claim holds, and the reason should be stated precisely.**
- "Colimits of algebras are computed on X" is false for algebras in general: only sifted colimits are. Here it is true *because of linearity*.
  - Each operation is unary in X, so the free-algebra monad T is a coproduct, over trees, of composites of colimit-preserving functors A ⊗ –, – ⊗ A, A × – and – ×_G A.
  - So T preserves colimits, and then the forgetful functor creates them.
- Cell entries keep this. The theory with cells is still linear, so its monad is again built from colimit-preserving pieces by colimits.
- The `grpd_k` clause keeps it too. Groupoid algebras are closed under colimits in algebras, because colimits there are computed in Cat and groupoids are closed under colimits. So the forgetful functor from groupoid algebras still preserves colimits. The free groupoid algebra is a composite of left adjoints, so it preserves colimits in W.
- *Write the proof this way.* "Linear" is exactly what makes T preserve colimits. A non-unary operation, such as X × X → X, would break it.

**A4. "Higher cells" holds, and it uses the core for maps only.**
- Item 1 (mono as the inverse of the diagonal) uses item 5 at W := Core(Y) ×_Y Core(Y). It needs C3's compatibility sentence: the cell p₁ ≡ p₂ must agree with the pullback's cell. Then the diagonal has an inverse.
- Item 2: lifting the G-family of loops of type ≡ along ι is a map G → Core(Q) ×_Q Core(Q). Mono turns it into a loop of Core(Q). Do this at n = 1, and by cotensors for higher n. It is a statement about maps G → …, so families are fine.
- Item 3: J ≃ ⊤ by contraction, so [J, Z] ≃ Z, and [S, Z] is a limit of copies of Z. Limits of groupoids are groupoids, because cotensors commute with limits.
- Item 4: both composites are identities by initiality of |W ⊗ S| and of |W|, the latter into the groupoid [S, |W| ⊗ S], which is a groupoid by 2 and 3. Higher cells of cones occur nowhere.
- **No circle.**

**A5. The test of mono is still C3.**
- The equaliser argument is unchanged in the new version, and it still rests on "Y → [I, Y] is monic". The sentence "every arrow of |W| is a degenerate one" is still there and still wrong as written.
- With C3's computation and that lemma, the argument is right.
- Since everything in §2C runs through mono, **that lemma is the one input that decides whether §2C is free of (susp) and (gen).**

**A6. The final form: inversions over a pasting context, and the spec draft.**
- *The loop counterexample is correct.* It names the right second condition: every k-cell of a colimit is a composite of k-cells of the pieces, and a loop is not a composite of loops.
- *The claim "for a pasting context the entry says exactly that every k-cell of X is invertible" holds for CaTT pasting contexts,* with one step to make explicit.
  - "Put the given cell in one place of t and identities elsewhere" is a map K → Dᵏ that sends one k-generator of t to the top cell and collapses every other generator to an identity. Then t ↦ the top cell, up to unit coherences.
  - For globular pasting contexts this collapse exists, because sources and targets are variables.
  - A non-identity k-cell t contains a k-generator, since its top chain is non-zero. The converse holds because t is a k-cell.
  - *For the Gray shapes of 𝔉,* such as I ⊗ I, the collapse must send a boundary that is a sum of generators to a single generator. I checked that it exists for I ⊗ I, by sending one summand of each side to the boundary arrow and the others to identities. For general Steiner pasting contexts it should be stated as a lemma, or the clause restricted to globular K.
  - That the cells above k are then invertible too is A2's argument, at level k.
- *The spec draft is right,* with two additions:
  - The "Derived" line rests on the lemma of C3/A5, that Y → [I, Y] is monic. Cite it once it is proved.
  - An inversion is an entry of type ≡ in a signature. That is the conflict of C5 with the condition of `invertible-cells-by-coherence.md`. The spec text should say which signatures may have such entries: inversions, and cells r : u ≡ v between maps out of a linear L.

**A7. The repaired step 1 of (CORE-uni) holds (PR 2916).**
- *The hypothesis.* The hypothesis is now that h ∘ ã, with parameter E := [I, W], is a cell of type ≡. That is the right ω-categorical premise, and not a strengthening of it. Its naturality cells at the lax squares of E are h of the 2-cells of W, and so on upward. So it says that h inverts the cells of W in every dimension. A premise only about 1-cells would be too weak: h could send a 2-cell to a non-invertible one, and then h does not factor through Core(Y).
- *The proof.*
  - p₀ ≡ p₁ follows from mono at the parameter E′, together with the compatibility of C3.
  - The cell of type ≡ is joined to the constant arrow on its source. Transporting the end along p₀ ≡ p₁, which lies over the same cell, gives a lift of h ∘ ã with the ends p₀ and p₁.
  - With ã, this lift gives the section E′ ⊗ I → P of the comparison.
  - Everything is a family. No arrow is bound.
- *What it uses.* The step still uses (gen), through (E′), as its heading says. With this, §2B, §2C and the spec draft are checked.
