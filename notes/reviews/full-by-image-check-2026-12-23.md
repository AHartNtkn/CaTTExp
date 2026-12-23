# Reading of `full-by-image.md`, and comparison with (eq) of `core-and-points-operations.md` §2

*2026-12-23, "Review the conservativity reduction proof", at the coordinator's request. Argument level. It builds on `reviews/full-mark-2026-12-23.md`.*

## 0. Verdict

1. **(img) is sound** in Cat_ω and in every internal model, and it holds in the model of `without-fibration-types.md` §3. It **fails** in ω-Cat over D¹ read by sections, as it should, since (Ends) fails there.
2. **It binds no point**, and it has no premise at a generic point. ✓
3. **(img) is (FULL-mark) in its point-free form.** (img) ⇒ (FULL-mark) uses only (CORE-uni). The converse needs Lemma GM. So adopting (img) is exactly adopting (FULL-mark) as an operation.
4. **Coverage.** It covers tests on cells of a fixed object, and also (Ends), because there G is given directly as ⊤ ⊔ ⊤. It does **not** cover tests on objects that depend on the point. These include the object-mark tests and E_b trunc n, and also the two premises of (eq) itself as stated with FULL (§3).
5. **(img) and (eq) are independent in one direction, and probably both.** (img) does not give (eq): the §3 model has (img) and refutes (eq). (eq) does not visibly give (img): what (img) adds is the existence of points of Img(g) in G, which (eq) takes as a premise. But (img)'s (FULL-uni) needs an (EQ-pt). So the kernel needs **both**, and (eq) can be weakened to the point-free (E′) of §4.
6. **The outbox prompt.** If (img) is adopted, the prompt's Question 1 becomes "is (img) derivable?". The model of §3 of `without-fibration-types.md` satisfies (img), so it gives no answer to that. Whether (img) follows from the rules with (E′) is open, and its only payoff is one operation fewer. **I recommend retiring the prompt** if (img) is adopted, and keeping the question as a low-priority ledger row.

## 1. Soundness

- *Cat_ω, and internal models* (`full-mark-2026-12-23.md` §§1, 6.1). Img(g) is the full sub-object on the objects of G. A monic G → Core(L) is a full sub-groupoid, a union of components. So Core(Img g) is G. ✓
- *Fun({0 → 1}, Cat_ω).* A fully faithful map is fully faithful in each component. The initial X under G has X₀ the full image of G₀ in L₀, and X₁ the full image in L₁ of G₁ together with the image of X₀. The image of G₀ lies in G₁, so X₁ is the full image of G₁. Since G_i → Core(L_i) is monic, Core(X_i) = G_i. So (img) holds. ✓
- *ω-Cat over S = D¹, read by sections.* Take G = ⊤ ⊔ ⊤ = S ⊔ S → S × I. The diagonal section is a map from ⊤ (a groupoid) into S × I = Img(g), so it factors through Core(Img g). But it does not factor through S ⊔ S. So (img) fails here, consistently with §5.2 of `primitive-rules.md`. (My earlier remark, in `full-mark-2026-12-23.md` §7.4, that Core(S × I) is S × Core(I) in the slice was wrong, and nothing used it.)

## 2. (img) and (FULL-mark)

- (img) ⇒ (FULL-mark): a point ⊤ → Img(g) factors through Core(Img g) by (CORE-uni), since ⊤ is a groupoid, and so through G.
- (FULL-mark) ⇒ (img): G → Core(Img g) is monic, because both are full sub-groupoids of Core(L), and a generic point lifts, so Lemma GM gives that it is invertible.

So (img) is the point-free form of (FULL-mark), as the author says in §5, item 2.

## 3. Which present uses it covers

The table is that of `kernel-without-marks-full-and-cores.md` §1, item 4.

| Use | Test | Covered by (img)? |
|---|---|---|
| Inv(Y), Ps(Y), lim^pt, V_d (`linv_p`) | a cell of a fixed object | **yes**: G := Core(L) ×_{C_k Z} C_{k−1} Z is a limit, monic by Proposition 3, step 2, of `collage-rule.md` §5 |
| V of formula (4) (`eq-pt-derivation.md`) | ρ_d f, arrows of the fixed D | **yes**, the same way |
| (Ends) | c(b) with domain depending on b | **yes**, by giving G = ⊤ ⊔ ⊤ directly, not as a locus |
| ⟨–⟩ of gap-marked maps, Inv(□) | the square at universal arrows, of fixed objects | yes, if □ is a cell of fixed objects. To be checked case by case |
| object-mark tests Inv(κ_{C(x)}), Inv(ρ), Inv(ι_{V_d}) | maps between objects C(x) that depend on x | **no** (author's §4) |
| Full(B; b. E_b trunc n) | Inv(κ_{E_b}) | **no** |
| (eq)'s own premises F, H | Inv(P_b → ⊤), and Inv on Hom_P(x, y) at points | **no**. But they can be avoided (§4) |
| Map^cc, FULL at `cocart`, `cart` | fibration data | leaving the kernel |

## 4. (img) against (eq)

- **(img) does not give (eq).** In the model of `without-fibration-types.md` §3, (img) holds (§1), and (eq) fails at (∅ → ∅) → (∅ → ⊤) (`core-and-points-operations.md` §2).
- **(eq) does not visibly give (img).** Apply (eq) to G → Core(Img g). Premise 2 holds by full faithfulness. Premise 1 is that every point of Core(Img g) lifts to G, which is (FULL-mark) itself.
- **But (img) needs an (EQ-pt).** The derivation of (FULL-uni) in §3 of the note uses (EQ-pt) for Img(g) ×_L W → W, and (EQ-pt) no longer has a proof without fibrations. So the kernel needs (img) and some form of (eq).
- **A point-free (E′) is enough, and avoids FULL in (eq):**

      (E′)   f : P → B,  Inv([I, P] → (P × P) ×_{B×B} [I, B]),  s : Core(B) → P,  f s ≡ ι    ⟹   Inv(f)

  This is sound in Cat_ω, since f is fully faithful and essentially surjective, and it binds no point.
  - For (FULL-uni): the section is Core(W) → G → Img(g), paired with Core(W) → W.
  - For (INV-pt), through Proposition 3 of `collage-rule.md` §5, with its premise read on Core(W): step 1 at V := Core(W) gives the section.
  - (T-hom-pt) of §2 there would need its premise restated over Core(C × C), as a map of hom objects there.
  - (E′) replaces (eq)'s premise 1, which is FULL at a varying test, by a section. It replaces premise 2 by full faithfulness as one map.

| Item | Owner |
|---|---|
| Adopt (img) together with (E′) or (eq), not either alone | "Make the kernel uniform in CaTT style" |
| Coverage of the varying tests (object marks, E_b trunc n) under (img) | the same |
| Whether (img) is derivable from the rest with (E′). Low priority; the outbox prompt can be retired if (img) is adopted | this thread |

## 5. (gen) of `core-and-points-operations.md` §2A, and (img)

The author has since replaced (eq) by (gen): Inv(Img(ι_B) → B), with arity B : ⋆ alone. My (E′) of §4 is the (E′) of §2A there.

- **(gen) ⟺ (E′).** Checked as written.
  - (gen) ⇒ (E′): a fully faithful P over B with s : Core(B) → P over ι is a model of the signature of Img(ι_B). Initiality and (gen) then give a section of f. A monic map with a section is an equivalence.
  - (E′) ⇒ (gen): apply it to Img(ι_B) → B with s := j. ✓
- **(gen) gives (FULL-uni) without (EQ-pt) and without (Ends).** The pullback Img(g) ×_L W → W is fully faithful, because [I, –] preserves pullbacks. The factorization of h ∘ ι_W through G gives the lift Core(W) → G → Img(g), paired with ι_W. Then (E′) applies. ✓
- **(INV-pt) over the core, and Lemma GM** come as the note says. ✓ So do the arities: (gen) has arity B : ⋆, and (img) has L, G, the datum, g and the monic data. Both are finite contexts. ✓
- **Sound.** (gen) holds in Cat_ω, in presheaf models with Core computed stagewise (so in the model of `without-fibration-types.md` §3), and also in ω-Cat over D¹. In the slice, a groupoid is a map to S that inverts every cell over an identity. So Core(S × I) has all four objects, and its image is all of S × I.

**Are (img) and (gen) cases of one statement? Not as far as I can see. They are independent in at least one direction.**
- (gen) does **not** give (img). The model over D¹ satisfies (gen), as just shown, and refutes (img) at G = ⊤ ⊔ ⊤ → I, by §1. *Correction (2026-12-23, `img-derivability-2026-12-23.md` §4): this model is not known to satisfy the closed structure of chapter 8, so it does not show independence from the whole kernel. The question is open.*
- (img) does not visibly give (gen). With (img) at G := Core(B), the map Img(ι_B) → B is fully faithful and an equivalence on cores. Concluding that it is an equivalence is (E′) itself. I have no model with (img) and without (gen).
- A common generalization would have to say what Core(Img g) is for a g that is **not** monic: the image of G in Core(L). The kernel has no image factorization of groupoids to state that. So two operations stay.

**So the kernel would have:** the full image Img (an initial model, no new rule), (img) and (gen). They replace FULL's four rules, (G-abs), (EQ-pt), (INV-pt) and GM.
- What is lost is the versions *at a generic point*, which become versions over ι : Core(W) → W.
- (T-hom-pt) needs the pairwise version (E″) and the hom formula, as the note says.
- Lemma A1 needs the proposed change to the groupoid datum.

| Item | Owner |
|---|---|
| Adopt (img) and (gen) as two operations | "Make the kernel uniform in CaTT style" |
| A model with (img) and without (gen), or a derivation of one from the other with the rest | this thread, low priority |
| The outbox prompt `archive/conjectures/retired/full-subobjects-on-points.md` | **withdrawn**, moved to `archive/conjectures/retired/` |

## 6. Second version (PR 2845): §§4–5, and §2B of `core-and-points-operations.md`

- **§4, tests on varying objects.** The universal X with k : X → K and s, s′ : X ×_K C → X ×_K A over X, with cells of type ≡.
  - *Legal as a cone* once the shape (F) of `wanted-results.md` §4 is admitted. The source X ×_K C is a finite limit of the sort with fixed objects, so it is `acc`, and the target X ×_K A is `lim`. Without (F) it is not a present cone shape. The note says this.
  - *Sound.* Over a groupoid K, Cat_ω/K ≃ Fun(K, Cat_ω), so – ×_K C preserves colimits, has a right adjoint, and the functor of data is representable. The same holds stagewise in presheaf models. ✓
  - *Monic* over K: inverse data with separate left and right inverses is a property. ✓
  - *The graph example* is correct, and it is a genuine wanted use of (img). It is now in §3 of `full-image-and-core-draft.md`.
- **§5, (C1′) kept as an operation without its label.** Correct. Both uses (natural transformations as maps out of A × ⟦D¹⟧, and functors into a groupoid) are wanted results.
- **§2B, Core by its universal property.** Its derivation of (CORE-uni) for a general W from (gen) is correct, with one step to spell out. In step 1 an invertible h ∘ a between the images of two maps into Core(Y) lifts to Core(Y) because invertible cells are cells of type ≡, and *mono* makes ι an equivalence on paths. That is what "its two ends agree in Core(Y) by mono" should say. ✓
