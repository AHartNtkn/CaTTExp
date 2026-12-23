# Check: `filtered-colimits-finality-lax-adjoints.md` (PR 3690)

*2026-12-23, "Rewrite the kernel summary sheet", at the coordinator's request. Every step of §§1–5 is read against the sheet of today (after PR 3654), and §6 for its corrections. The statements are compared with the papers themselves for D5, D8 and E11, and with the list for B26 and E15. Argument level. Notation of the note; f ; g is f first.*

## Verdict

| Section | The derivation | The statement against the literature |
|---|---|---|
| §3, D8, adjoints of lax transformations | **holds**, with two sentences to add (A-2, A-3). The remark on C/A is **wrong** (A-1) | the same as Theorem B of Abellán–Gagna–Haugseng and Theorem 4.6(i) of Haugseng, for any object A |
| §1, B26, filtered colimits | **holds**, with one line missing in Corollary 3 (F-1) | the same, for families of groupoids. Compact objects and Ind(C) are not covered, as the note says |
| §2, D5, finality | **holds after a repair of the definition of S** (M-1). As written, with S a set of arrows, Corollary 6 is false | with the repair, the direction from the condition to the limits. The converse is proved for families, not for functors (M-2) |
| §4, E15, recognition | **holds** | **weaker**: true almost by definition. The theorem of the literature is about algebras over an operad (R-1) |
| §5, E11, twisted field theories | the proof **holds** | **weaker**: for C an n-category the twisted theories are all invertible, and the criterion by adjoints is missing (T-1, T-2) |

No step uses a rule that is not on the sheet.

## §3, adjoints of lax transformations

**What was checked.**
- *The datum.* l ⊣ r with ε : r ; l → 1 and η : 1 → l ; r. Transposition along ε sends φ : f → g ; r to (φ ; l) · (g ; ε), and ψ ↦ (f ; η) · (ψ ; r) is the candidate for the inverse. The round trips need one interchange of φ with η, and one of ψ with ε. These are cells **inside** the object Z, where interchange is an equation (sheet §2). So the usual argument applies, also when Z has cells of every dimension. The composites are φ · (g ; B) and (f ; A) · ψ, for A and B the two triangle composites. This is (♯). ✓
- *Lemma 7.* C/⟦Adj⟧ is the residual by a first structure of points and cells ("Diagrams as inputs", §6). Its W-points are (W, ⟦Adj⟧ ▸ C), so its n-cells are adjoint data in ⟦Dⁿ⟧\C. Monic is Inv of the diagonal, and Cell of the diagonal is the diagonal of Cell. ✓
- *Lemma 8, if.* σ : l ; g → f ; l′. The mate of σ⁻¹ is
  ```
  r ; f  →  r ; f ; l′ ; r′  →  r ; l ; g ; r′  →  g ; r′         by η′, σ⁻¹, ε
  ```
  which is lax, as a cell of ρ has to be. σ itself has no mate for right adjoints. ✓ A 2-cell of ⟦D¹⟧\C is invertible if its ends and its mixed cell are, by contraction. ✓
- *Lemma 8, converse, computed.* Let τ : r ; f → g ; r′ be the cell of ρ, and m(τ) := (η f l′) · (l τ l′) · (l g ε′) : f ; l′ → l ; g. With the mixed cells of the unit and counit invertible,
  ```
  unit     (η f) · (l τ) · (σ r′)  ≡  f η′            so   m(τ) · σ  ≡  (f η′ l′) · (f l′ ε′)  ≡  1
  counit   (r σ) · (τ l′) · (g ε′)  ≡  ε g            so   σ · m(τ)  ≡  (η l g) · (l ε g)  ≡  1
  ```
  by the two triangle laws. So σ is invertible on both sides. ✓ This is also Haugseng's proof.
- *Theorem 9.* ⟦Dⁿ⁺¹⟧ is ⟦Dⁿ⟧ ⊗ I with its ends collapsed (sheet §11). ⟦Dⁿ ⊗ D¹⟧\C is ⟦D¹⟧\(⟦Dⁿ⟧\C), in this order. ✓ Data in a pullback are compatible triples, and over Y they agree because they are a property. ✓ Lemma 8, "if", is used at ⟦Dⁿ⟧\C, which need not be a 2-category, and "if" does not ask for it. ✓

**A-1. The remark "For the other function object C/A … 2 and 3 are as stated" is wrong. They change places.** In C/A a transformation is oplax, σ_h : F h ; α_y → α_x ; G h.
- σ_h then has a mate for *right* adjoints, r_x ; F h → G h ; r_y. The right adjoint has to be oplax, G h ; r_y → r_x ; F h, so it needs that mate to be invertible.
- For *left* adjoints one needs σ_h itself invertible.
- *Reason.* The dualities that exchange the two sides of ⊗ reverse 1-cells or 2-cells and not both, so they exchange left and right adjoints as well.

So the text should be: *in C/A, α has a left adjoint iff every component has one and every σ_h is invertible, and a right adjoint iff every component has one and the mate of every σ_h is invertible.* This is Haugseng's Theorem 4.6(ii).

**A-2. Theorem 9.3, two places to write out.**
- *The passage to Dⁿ is not quite "the same as in 1".* In 1 the induction carries "pseudo". Here α is not pseudo. The induction should carry *the arrow has left adjoints at the points, and the mates over the arrows of ⟦Dⁿ⟧ are invertible*. In the step, the mate of the 2-cell σ̃ of ⟦Dⁿ⟧\C has the mates of σ as its components, and its mixed cells have dimension ≥ 3, so they are invertible because C is a 2-category. Then the version of Lemma 8 for left adjoints applies at ⟦Dⁿ⟧\C.
- *"Only if" is not said.* Let β be a left adjoint of α. Then β has the right adjoint α, so by 2 the cells of β are invertible, and the cells of α are the mates of their inverses. So the mates of the cells of α are the inverses of the cells of β.

**A-3. n is a variable.** (cells) asks for one map over ℕ, and not for an argument at each n (compare D-1 of [`wanted-results-literature-check-2026-12-23.md`](wanted-results-literature-check-2026-12-23.md)). Here this can be met, since the step from n to n + 1 is uniform. But Lemma 8 has to be stated for a family Z → V over a groupoid V, with its arrow objects taken in the fibres. The proof is the same, as it uses finite limits and coherences only. Then Q is a monic family over ℕ, and its section is given by induction on ℕ. One sentence is enough.

**Against the literature.** Theorem B of *Straightening for lax transformations and adjunctions* (arXiv:2404.03971) has exactly the two halves of 2 and 3, for lax transformations of functors between (∞,2)-categories. Haugseng's 4.6 has the half with invertible squares. The note is more general in A, and part 1 is more general in C. The *Literature* line should cite Theorem B too, since 4.6 does not contain part 3 for lax transformations.

## §1, filtered colimits

**Variance, steps 1 to 3.** All right.
1. For a covariant F, the colimit does not change along i : K′ → K if |k ↓ i| ≃ ⊤ for all k. For u\* : j′ ↓ J → j ↓ J and p : j → x, the objects of p ↓ u\* are q : j′ → y with x → y and a cell between p ; (x → y) and u ; q. That is Coc(x ← j → j′). ✓
2. F → j ↓ J has unique lifts of arrows, as its fibres are groupoids. So e ↓ (F′ → F) is p ↓ u\*. ✓
3. An arrow g → f(e) of G is an arrow p : j → x with f(e) ≡ p_! g. So g ↓ f is (j ↓ J) ×_G E, a family of groupoids over j ↓ J. For g′ = u_! g, g′ ↓ f is its base change along u\*. ✓

**Steps 4 and 5.** Theorem B is used where every arrow g → g′ gives an equivalence g′ ↓ f → g ↓ f. ✓ In step 5 the map between the fibres is the identity of |g ↓ f|, so the square is a pullback. ✓ This rests on Theorem 10 of `literature-rows-written-out.md`, which is unread. I read its use here, not its proof.

**Proposition 2** ✓. The pullback of x ↓ J and y ↓ J over j ↓ J is Coc(s). With HTT 5.3.3.3 this shows that the definition is the usual one.

**F-1. Corollary 3, part 1, needs one line.** "Use Theorem 1 for the paths" is over j ↓ J, since the section a lives there. So j ↓ J has to satisfy the condition on spans. It does: a completion in j ↓ J of a span under k is a completion in J, because the arrow from j to the new object is determined by the rest. So the two Coc's are the same. Another way is to stay over J: for ā : j ↓ J → E, the family (j ↓ J) ×_E (j ↓ J) has the colimit ⊤ ×_{|E|} ⊤ by Theorem 1.

Part 2 and Corollary 4 ✓.

## §2, finality with marks

**M-1. S has to be an object with an arrow over it, and "sends S to lifts" has to be read for the whole arrow.** The note says "S is a family of arrows of A". If this is a set of arrows, tested one by one, then **Corollary 6 is false** when B has 2-cells.

*Counterexample.* B := ⟦D²⟧, with arrows u, u′ : 0 → 1 and θ : u → u′, f := 1_B, and T the set of all arrows. In B ↓ 1 the marked arrows are (0, u) → (1, 1) over u and (0, u′) → (1, 1) over u′, those with an identity as 2-cell. Inverting them identifies the three objects. What is left is an arrow t from (0, u) to (0, u′), now a loop, and the 2-cell that θ gives between 1 and t. This is not ⊤: it maps to the monoid (ℕ, +, ≤), as a 2-category with one object, by t ↦ 1. On the other side, a section g of M that sends u and u′ to lifts still has a directed cell g(θ), and a map of families B → M has an invertible one, since on the sheet the arrow that is sent to a lift is the universal one, a cell between maps out of [⟦D¹⟧, B] (§7).

*Repair.* Let S be any object with an arrow s : a₀ → a₁ between maps S → A. "g sends S to lifts" says that g(s) is cocartesian as a cell between maps out of S, and L_S(f) inverts the arrow over S in the same sense, with its cells y ⊗ s. Then:
- "All arrows" is S := [⟦D¹⟧, A] with its universal arrow. Corollary 6 holds with its proof.
- Theorem 5 holds with its proof. The localisation that it needs is the one of `localisation-of-families.md`, which is for exactly this: V any object, and all y ⊗ c inverted. (Its L-2 is the same correction.)
- The parameter W on the left is then covered too: a section over W ⊗ A sends s to a lift as a cell between maps out of W ⊗ S.
- **It also covers marks on cells of every dimension.** A k-cell of A is an arrow between two maps ⟦Dᵏ⁻¹⟧ → A that is constant on the boundary. So a family of marked k-cells is such an S, with ⟦Dᵏ⁻¹⟧ as a factor. This is needed for "all marks", since Loubaton marks n-cells for every n > 0 (his Definition 3.1.1.1).

**M-2. Against Loubaton's Theorem 4.2.3.21.** I compared with the text (arXiv:2406.05425).
- *The condition* is the same: ⊥I_{/j} → ⊥J_{/j} is an equivalence for every object j, with the marks of the slices pulled back from the total slice of J. I take these to be the lifts of marked cells, those whose own triangle is an identity, as in the note. I did not trace the marking of his slice through his chapter 3.
- *The conclusion.* His theorem is an equivalence: (1) for every functor F : J → A♯ with a lax colimit, F and i ; F have the same one, iff (2) the condition. The note proves (2) ⟹ (1), which is what one uses. Its "iff" is with sections of **all families M**, which is a stronger form of (1). So (1) ⟹ (2), testing on functors only, is not derived. The usual proof takes a universe as the target. The table should say this.

**Checks of the note** ✓: groupoid fibres, and ⟦D¹⟧ with the point 0.

## §4, recognition

**The proof** ✓. Step 1: every object is merely the point, and in the iterated homs below dimension n every cell is merely an identity. So any two parallel (n−1)-cells can be identified with the iterated identity. This uses that the target, "is invertible", is a property. Steps 2 and 3 ✓. The converse ✓: Y′, the fibre of Y → ‖Y‖_{n−1}, is (n−1)-connected and has the same ΩⁿY.

**R-1. The statement is weaker than the one in the literature, and the row should say so.** With an E_n-monoid *defined* as its n-fold delooping, "a grouplike one is an n-fold loop object" says that a delooping whose top cells are invertible is a groupoid. HA 5.2.6.10 and 5.2.6.15 start from an algebra over the little cubes, and there the content is that the delooping **exists**. The note says this in its last paragraph. But the row in `wanted-results-literature-compared.md` says "derivable" and the outcome table "derived". I would write: *derivable for the definition by deloopings; for algebras over an operad unknown, with E14.*

## §5, lax twisted field theories

**The proof of Proposition 11** ✓. –/⟦D¹⟧ and ⟦D¹⟧\– keep products and cells of type ≡, and an arrow of F\C is a map F → C/⟦D¹⟧.

**T-1. C should be allowed to have dimension n + 1 or more.** In Johnson-Freyd–Scheimbauer (Theorems 1.5, 1.6) the bordisms form an n-category and the target C an (∞, n+1)-category, and in 7.6 an (∞, N)-category with N ≥ n. The note takes C an n-category. Then every lax twisted theory is **invertible**: its arrow f is n times adjunctible, and in an n-category the n-cells that have adjoints are invertible, so f is, by descending. The note's own example at n = 1 shows this. *Repair:* let F be free on n-dualisable generators and let C be any symmetric monoidal object. The proof does not change. The universal property of F has to be stated for targets of any dimension, which a first structure gives.

**T-2. The classification by adjoints is missing.** Theorem 1.6 says that a lax T-twisted theory is an arrow f : 1 → T(pt) that is **n times left adjunctible**. Its content is Theorem 7.6 there: an arrow is n-dualisable as an object of the arrow category iff its ends are and it is n times adjunctible. The note stops at "fully dualisable objects of the object of lax arrows", which is the step before. For n = 1 the missing part should follow from the calculation in Lemma 8, with duals in place of adjoints. For n ≥ 2 it is an induction (Propositions 7.10 and 7.13 there). So the row E11 is derived up to this step.

## §6

- **B33** ✓ as a correction: a simplicial groupoid is a family over Δᵒᵖ, and its realisation is the free groupoid on the total object. That Δᵒᵖ is sifted is the condition of Corollary 4 and has to be shown.
- **E22, the case** ✓: End(U) ≃ U(m), by Yoneda.

## Items

| Item | Owner |
|---|---|
| A-1 (wrong remark), A-2, A-3, F-1, M-1 (definition of S), T-1: repairs in the note | "Check the strict inner interchange proof" |
| T-2: n-dualisable arrows are the n times adjunctible ones, first at n = 1 | "Check the strict inner interchange proof" |
| M-2, R-1, T-2: the wording of rows D5, E15 and E11 in `wanted-results-literature-compared.md` and in §0 | "Check the strict inner interchange proof" |
| Theorem 10 of `literature-rows-written-out.md`, on which §1 rests | its reader, "Review the conservativity reduction proof" (S125) |
