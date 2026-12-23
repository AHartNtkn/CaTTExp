# Check of `monads-and-fractions.md`, §§1–3 (with a lighter reading of §§4–6)

*2026-12-23, "Check kernel derivations and research answers", at the coordinator's request. Independent reading. `directed-classifier.md` is taken as given (its own check is `reviews/directed-classifier-check-2026-12-23.md`). Argument level.*

## Verdict

| Question | Verdict |
|---|---|
| A coherent monad is an object D with a left adjoint j : C → D that hits every object (§1) | **Holds.** Both conditions are properties, so the definition is finite and has no choice in it. It is the Kleisli form, and for (∞,1)-categories the equivalence with monads is in the literature (Henry–Meadows, checked, see M1). For ω-categories it is argued, not cited |
| The object of algebras is built with nothing like a universe (§3) | **Holds.** Every object used is made from the given family Hom_C over Core(C) × Core(C), by the classifier of that family, a function object, a pullback and a core (M5) |
| Proposition 1 (maps into EM; U has a left adjoint whose full image is D) | **Holds**, with one naturality step to write out (M6) |
| §2, families over a fixed base D | **Holds at argument level, with one step to write out** (M3): a family over X × D has to be read as a fibration over X with a map to D, and gluing that map uses (COLL′) |
| Citations | Henry–Meadows is right. The Haugseng theorem numbers are not confirmed (M1) |

No error was found that changes a statement.

## M1. §1, the definition

- Condition 1 is a universal arrow at each object of D (`wanted-rows-derivations.md` §3). Condition 2 is Img(j ∘ ι_C) → D being invertible. Both are properties, so a monad is a finite datum with no coherence tower. ✓
- *Literature.* [Henry–Meadows, "Higher theories and monads", arXiv:2106.02706](https://arxiv.org/abs/2106.02706): the introduction states that the Kleisli construction gives an equivalence between monads on an ∞-category C and essentially surjective left adjoints C → K. The proof is in §7, "Monads as Kleisli categories". Their Def. 4.1 takes the Kleisli category as the full subcategory of free algebras, the same as the note's D. ✓
- [Haugseng, "On lax transformations, adjunctions, and monads in (∞,2)-categories", arXiv:2002.01037](https://arxiv.org/abs/2002.01037): the abstract identifies lax transformations of monads with squares of monadic right adjoints. I could not confirm "Theorem 1.2 and Corollary 5.8" from what I could read. The usual reference for the side of algebras is Lurie, *Higher Algebra* §4.7.3 (Barr–Beck–Lurie). **Repair:** cite theorem numbers only after checking them, or cite Lurie.
- For ω-categories the definition is the same with ω-categorical homs: Hom_D(j c, j c′) ≃ Hom_C(c, T c′) as ω-categories. No published equivalence is cited for that case, and none is needed for the note, which uses the definition and not the comparison. This is correct as stated in the note ("It is the right notion" is about (∞,1)).
- *Every adjunction gives one.* The step "R restricted to D is still right adjoint" is fine. It also needs L to factor through D = Img(L ∘ ι_C). That is (FULL-uni) (`core-and-points-operations.md` §2A): L ∘ ι_C factors through the objects of the image, so L factors through Img. **Add the citation.**
- *From T, η, μ.* The note defines free on Core(C). The left adjoint j : C → D also needs its action on arrows, f ↦ T f. It comes either from T directly, or from the universal arrows at each object (the dual of `wanted-rows-derivations.md` §3), and then factors through D by (FULL-uni) as above. **Say which.** For n-categories, "finitely many further cells" is right: Fun(C, C) is an n-category, so the coherence of T stops at dimension n.

## M2. §2, the representables

- D ↓ d → D is the free cartesian fibration on d (the dual of the free fibration of the encode–decode lemma, which holds in both variances, `descent-and-what-it-gives.md` §1). So maps D ↓ d → D ↓ d′ that preserve lifts are the fibre Hom_D(d, d′). ✓
- D → P is given by the family [I, D] → D × D, with source contravariant and target covariant. It is fully faithful by the above, and it restricts to j on Core(D), which hits every object. D ≃ P then uses (E′), that is (gen). ✓ **Add the citation of (E′).**

## M3. §2, the proof with a base D

The note says that the gluing of `directed-classifier.md` "concerns X only". Taken literally that is not right: a fibration over X_{n+1} × D is not a fibration over a lax pushout, since (T ⊗ I) × D is not (T × D) ⊗ I (already I ⊗ I ≠ I × I). The proof goes through when the family is read as **a fibration E → X with a map E → D**, each fibre E_x → D being cartesian and transport preserving lifts over D. Then:
1. (DESC) at → and at ≡ glue the fibration E → X_{n+1} from its pieces exactly as in `directed-classifier.md`.
2. The map to D is glued from maps on the pieces. That needs the total object over the glued base to be the glue of the total objects, which is (COLL′) (`descent-and-what-it-gives.md` §6).
3. The conditions "fibres are cartesian over D" and "transport preserves lifts" are fibrewise, so they are checked on the pieces.

So the statement holds, using (COLL′) in addition to what the note lists. **Repair:** state the reading and add (COLL′) to the note's uses. This is the first item of the note's own §7 table. The limit (F⁺) for "maps over D that preserve lifts" is fine: preserving lifts is Inv of the comparison cell, a limit.

## M4. §3, step 1: the cartesian form of the classifier

`directed-classifier.md` states the covariant form only. The cartesian form is obtained by running the same proof with the arrows g_t reversed and (DESC) in its other variance. Every ingredient comes in both variances: (DESC) at → and ≡ (H1, H6 of the descent check), the encode–decode lemma, Lemma S, Corollary 2 and (E′), which do not mention a direction. One also gets it from the duality that reverses cells of every dimension. Under it a cocartesian fibration over D becomes a cartesian one whose action on 2-cells is that of a presheaf D^op → ω-Cat, with only 1-cells reversed, which is the variance the algebras need. ✓ **Repair:** add one sentence saying where the cartesian form comes from.

## M5. §3, step 2: no universe

- x ↦ C ↓ x is the family [I, C] ×_C Core(C) → C × Core(C) (source contravariant, target in the core). Its fibre at (c, x) is Hom_C(c, x), a member of the given family F := Hom_C over Core(C) × Core(C). So it is a map Core(C) × C → B⁻ by Theorem 2, and curried, Core(C) → Fun(C, B⁻). ✓
- Restriction along j is precomposition. The pullback, Fun and Core are kernel operations. So K is a groupoid of the kernel. ✓
- B⁻ is made from F only. F is not "all ω-categories" but the homs of C. EM is then the object of §2 for the pullback of El⁻ along K × D → B⁻. ✓
- Every algebra is a point of Fun(D, B⁻): its fibre at d is merely P(j c) ≃ Hom_C(c, x), since d is merely some j c. ✓ So nothing is lost by building EM inside Fun(D, B⁻).

## M6. Proposition 1

- *Maps W → EM.* From §2, they are families over W × D (covariant in W) whose members over Core(W) are points of K. A point of K carries x and the equivalence of restrictions. Over W, the restriction along j is a family over W × C of representables, so by §2 for C it is C ↓ x for a unique x : W → C. ✓ (the note's §7 item 3).
- *The adjunction.* D ↓ j c is an algebra with carrier T c, by the adjunction j ⊣ U at d = j c. Hom_EM(D ↓ j c, P) ≃ P(j c) ≃ Hom_C(c, x) by Yoneda and the algebra structure. **To write out:** this composite is f ↦ U f ∘ η_c. That holds because the algebra equivalence is natural in maps of algebras (Proposition 1, first part, at W = I) and sends 1_{j c} to η_c. With that it is the universal arrow of `wanted-rows-derivations.md` §3. ✓
- *Full image D.* d ↦ D ↓ d is an algebra for every d, with carrier U d, by the adjunction. It is fully faithful by M2, so Img of C → EM is D, using condition 2. ✓

## M7. Is this "the" object of algebras?

The note defines algebras as presheaves on D whose restriction along j is representable. For 1-categories this is the classical description of Eilenberg–Moore algebras as the presheaves on the Kleisli category that restrict to representables. In the higher case the note proves what matters: EM has a right adjoint to C whose Kleisli object is D (Proposition 1), and §4's Theorem 2 says when a given adjunction is equivalent to it. In Cat_ω the classical object of algebras satisfies Theorem 2's conditions (Barr–Beck–Lurie), so the two agree there. ✓ This could be one sentence in §3.

## M8. §§4–6, a lighter reading

- *Theorem 2.* Both directions read correctly. In the converse, the carrier condition is x → U κ κ⁻¹ P = x. ✓
- *Theorem 3.* Step 3 is right: a fibration over N with invertible transports comes from |N| ≃ ⊤ by (DESC) at ≡, so it is constant. The z of step 2 send arrows of N to identities, so they factor through |N| and are the points of F′_c. The Ore part is the usual argument. The Cisinski citation (§7.2) is from memory and is not confirmed here.
- *§6.* Agrees with the coherent-adjunction remark.

## Open items

| Item | Owner |
|---|---|
| The repairs in M1 (citations, (FULL-uni)), M2 ((E′)), M3 (the reading and (COLL′)), M4 (one sentence), M6 (the naturality line) | "Check the strict inner interchange proof", the author of the note |
| The Haugseng theorem numbers and the Cisinski §7.2 citation | same |
