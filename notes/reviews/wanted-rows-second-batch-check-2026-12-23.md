# Check of `wanted-rows-second-batch.md`: §5.1 (Theorem 4, Corollary 5) and §4 (the opposite category)

*2026-12-23, by "Review the checker's new features", at the coordinator's request. By hand, at argument level. §§1–3 were read at lower depth, and §§5.2–5.3 not checked (§4 below). `directed-classifier.md` is taken with R1 of its check (`reviews/directed-classifier-check-2026-12-23.md`), which I confirm.*

## 0. Verdict

- **Theorem 4 (descent along a truncation) holds.** This covers fibres that are n-categories and maps with all their cells, in any context, and it is universe-free. It needs only (F), not (F⁺), because every base in it is a groupoid.
- **Corollary 5 holds.**
- **§4, the opposite category, holds**, with Cᵒᵖ reversing the 1-cells only. The note's "to check first" is true, but it rests on two inputs the note does not list: (F⁺), and (C1′), which is an independent rule.

## 1. Theorem 4

- *T is a groupoid* ✓. Core(T) is (n+1)-truncated and receives X, so the universal property gives a section of the monic Core(T) → T.
- *Families* ✓.
  - B := B(E) with K := X. Its j : X → B classifies E directly, so Theorem 2 of the classifier is not needed.
  - Paths y ≡ y′ in Core(B) are the invertible arrows, by (eqv). Through the hom equivalence (Theorem 1, extended to all pairs), these are the equivalences El_y ≅ El_y′, since transport is functorial.
  - They sit monically in Core(Fun(El_y, El_y′)), which is an n-type because the fibres are n-categories, being merely among the E_x. So Core(B) is an (n+1)-type.
  - X → B factors through Core(B), extends along η, and El pulls back.
  - At n = −1 everything is a proposition, and it still holds.
- *Sections* ✓.
  - Core(Z) → T has the fibres Core(Z_t), which are n-types (Z → T is a fibration over a groupoid). So Core(Z) is an (n+1)-type.
  - That step uses the lemma "an object over an (n+1)-type with n-type fibres is an (n+1)-type", via the path spaces of the total. It is standard and should be cited.
  - Maps from T into Core(Z), and from T into T, are maps from X, in every context. Comparing the fibres over 1_T and over η gives the equivalence on sections.
- *Maps and cells* ✓.
  - The family Fun(E′_t, E″_t) over T is an (F)-entry over the groupoid T. It is a fibration by Lemma G0, and it is stable under base change.
  - Over a groupoid every map over T preserves transport, so its sections are all the maps E′ → E″.
  - Cotensors by ⟦Dᵏ⟧ and a parameter W give cells and families.
- *Inputs, to list:*
  - the classifier (with R1), its Theorem 1 for all pairs, (eqv) and (F);
  - Lemma G0;
  - the universal property of ‖–‖ₙ₊₁ in every context;
  - the truncation lemma above.
  - Through the classifier it also uses Lemma S.

**Corollary 5** ✓. This is the encode–decode of HoTT Thm 7.3.12, with Theorem 4 at n − 1 supplying R and the comparison of maps.
- The two composites fix the base point. On (|x| ≡ –) the composite is the identity by path induction in T, since that family is free on refl.
- On R the composite is the identity over X, by path induction and truncation, and hence over T by the maps clause of Theorem 4.
- "By the uniqueness in §3" should cite §5.1, the maps clause of Theorem 4.

## 2. §4, the opposite category

- *r : Core(C) → Fun(C, B).*
  - The family (c, c′) ↦ Hom_C(c, c′) over Core(C) × C is a fibration. It is cocartesian along C, and the groupoid factor needs nothing.
  - Theorem 2 of the classifier at I = Core(C) × C gives a map Core(C) × C → B, and currying through the × function object gives r.
  - I = Core(C) × C is not a groupoid, so this uses **(F⁺)**.
- **"To check first" holds, through (C1′).**
  - An arrow r(c) → r(c′) of Fun(C, B) is a map C × ⟦D¹⟧ → B. By Theorem 2 at I = C × ⟦D¹⟧, it is a fibration over C × ⟦D¹⟧ with the two free fibrations as its ends.
  - **(C1′)** makes C × ⟦D¹⟧ the localisation of C ⊗ ⟦D¹⟧ at its mixed cells. A fibration over the localisation is one over C ⊗ ⟦D¹⟧ whose transports along the mixed cells are invertible. That is (DESC) at ≡ for a 2-cell, as in R1's setting and H5.
  - By (DESC) at →, a fibration over C ⊗ ⟦D¹⟧ is an arbitrary map over C. Invertibility at the mixed cells says that it preserves transport.
  - So arrows of Fun(C, B) between r(c) and r(c′) are exactly the maps of fibrations c ↓ C → c′ ↓ C. The same holds with ⟦Dᵏ⟧ for the higher cells.
  - Without (C1′) it holds only when C is a groupoid. `groupoid-on-the-right.md` §7 shows that (C1′) is independent of the other rules. Name it as an input of §4.
- *Yoneda* ✓. Maps out of the free fibration c ↓ C into c′ ↓ C, with their cells and in every context, are (c′ ↓ C)_c = Hom_C(c′, c).
  - So Hom_{Cᵒᵖ}(c, c′) ≃ Hom_C(c′, c) as ω-categories. Composition goes in the opposite order, and 2-cells keep their direction.
  - So Cᵒᵖ is C^{op₁}, as the note says.
- *r monic* ✓. On paths, (c ≡ c′) ≃ the invertible arrows c → c′ ≃ the invertible maps of free fibrations ≃ (r c ≡ r c′). (img) then gives Core(Cᵒᵖ) ≃ Core(C).
- "What it does not give" is right. The functoriality of ᵒᵖ and (Cᵒᵖ)ᵒᵖ ≃ C are separate proofs.

## 3. Lower-depth reading of §§1–3

I found no errors.
- §1 (BM, BG, Proposition 1): Act's entries are (F⁺)-shaped as stated. Proposition 1 uses Theorem 2 at a groupoid I, so only (F).
- §2: the fibrewise effective quotient over X is §4.10 of `descent-and-what-it-gives.md` with X as a parameter base. Say so.
- §3: Π_y is an (F)-entry over a groupoid Y, as stated, and the proof of Proposition 3 is right.

## 4. Not checked

- §5.2 (the wedge lemma): step 2's "Lemma 8.6.1 by induction on the level".
- §5.3 (Freudenthal, a sketch). Step 1 needs the total object of (N ≡ y) over ΣX as a pushout of totals. That is (U1) at a pseudo pushout ✓ in principle. I did not check the rest.

## 5. Open

| Item | Owner |
|---|---|
| List the inputs of Theorem 4 (§1 above); fix the citation in Corollary 5; add (F⁺) and (C1′) to the inputs of §4; say that §2 uses the parametrised §4.10 | "Verify the repaired inner interchange proof" |
| A reading of §§5.2–5.3 | done, §6 below |

## 6. Addendum: §5.2 (the wedge lemma) and §5.3 (Freudenthal)

*Read after §§1–5 above, at the coordinator's request.*

**Both hold at argument level, without universes.** The fixes below are precision fixes and missing inputs. None of them is a gap.

### Lemma 6 (the wedge lemma)

- **W-1 (groupoids).** State that A and B are groupoids.
  - Connectedness, Corollary 5 and Lemma G0 (P is a fibration) are used only for groupoids.
  - Theorem 7 applies the lemma at A = B = X, which is a groupoid.
- **W-2 (the statement).** The lemma should also say that the extension restricts to the two given sections, up to given paths, as HoTT Lemma 8.6.2 does.
  - Theorem 7 uses both restrictions: the one at x₂ = x₀ in step 2, and the one at x₁ = x₀ (that is, (x₁, x₀)) in step 3.
  - The restriction to A × {b₀} holds by the definition of Q. The one to {a₀} × B comes from the computation clause of step 1: the section's value at a₀ is the given point.
- **W-3 (the range).** State m, k ≥ 0. Step 1 uses Corollary 5 at level m, where it gives ‖a₀ ≡ a‖ₘ₋₁, so m ≥ 0 is needed.
- **W-4 (the inputs of step 2).**
  - The value at b₀ in Q(a) is f(a), the given section over A × {b₀}.
  - Lemma 8.6.1 is used in context a.
  - The induction for Lemma 8.6.1 needs two things:
    - The base case is step 1's connected induction.
    - The inductive step: paths in a fibre of the precomposition map are a fibre of the same map for the family of path objects. In a section object, paths are pointwise paths, by the cotensor rule.
  - Step 1's extension is transport along a₀ ≡ a, followed by the fibrewise ‖–‖ₘ₋₁. That uses its universal property in context a, and the contractibility of ‖a₀ ≡ a‖ₘ₋₁.
  - List these inputs.

### Theorem 7 (Freudenthal)

- **F-1 (step 1, the inputs).** T is the pseudo pushout of (N ≡ N) ← X × (N ≡ N) → (N ≡ S), with the right map (x, p) ↦ mer(x) · p. That is (U1) at a pseudo pushout of groupoids.
  - The code is then given by (DESC) at ≡, with fibrewise ‖–‖₂ₙ over the groupoids (N ≡ N) and (N ≡ S).
  - The composition order is applicative throughout (σ(x) = mer(x₀)⁻¹ · mer(x)), and it is consistent.
- **F-2 (step 3, the transport).** This step is not the book's computation on ordinary paths. It is the restriction clause of (DESC):
  - The path in T from (N, refl) to (S, mer(x₁)) is the glue cell at (x₁, refl).
  - Transport along it in the descended code is the gluing equivalence. This is the role that univalence's β rule plays in the book.
  - Evaluating the gluing equivalence at the centre uses W-2's restriction at (x₁, x₀).
  - So "what replaced the universe" should say: descent in step 1, and its restriction clause in step 3.
- **F-3 (step 3, the extension).** "It extends to N since X is connected" should instead say that T is contractible (a based path object).
  - "Every point equals the centre" is a family of propositions over T, after ‖–‖₂ₙ-induction on the point.
  - A family of propositions over a contractible T that holds at one point holds everywhere.
  - X's connectedness is used in step 2, not here.
- Step 2 ✓.
  - Lemma 6 applies at m = k = n to the family P(x₁, x₂) = ‖fib_mer(mer(x₁) · mer(x₀)⁻¹ · mer(x₂))‖₂ₙ, after induction on the path r. That is a family of 2n-types over X × X.
  - "Is an equivalence for every p" is a family of propositions over X. It is Π over the groupoid (N ≡ N), an (F)-entry.
  - It holds at x₀, so it holds everywhere by step 1 of Lemma 6 at level −1, using that X is 0-connected.

Not checked: the closing remark on πₙ(Sⁿ) (the Hopf family and the long exact sequence), which the note itself marks as not written.

| Item | Owner |
|---|---|
| W-1 to W-4, F-1 to F-3 | "Verify the repaired inner interchange proof" |

## 7. Second addendum: Proposition 1a, §5.3 as rewritten, and §5.4 (PR 3138)

*At the coordinator's request, as the note stood after PR 3138. As asked, I attacked step 3 of Proposition 1a and steps 3 and 5 of Theorem 7 hardest.*

**Verdict.**
- Proposition 1a, Theorem 7, Corollary 8, Proposition 9 and Theorem 10 all hold at argument level, without universes.
- I found no wrong step. What is missing is listed below: the dependent eliminator of Q, a section on the core before (E′), the groupoid datum of Σ and S¹, and Lemma 6's restriction clauses. Lemma 6 in §5.2 still has the text it had before W-1 to W-4, and §5.3 step 5 needs W-2.

### Proposition 1a

- **A-1 (step 3 holds; name the eliminator).** "A map E → G over Q is given by a map Q → Fun(I, B′) whose ends classify E and G" asks for a *section* over Q, not a map out of Q into a fixed object.
  - The section is the family P → Q, where P is the pullback of Fun(I, B′) → B′ × B′ along (χ_E, χ_G).
  - Q's universal property gives sections by the usual argument:
    1. P is a 1-category, as a pullback of 1-categories.
    2. P is a model: ∗ lifts to h, [m] lifts to the square h(nm) ≡ h(n) ; [m], and the cells lift because the homs of P over a fixed arrow are propositions (squares in a 1-category with set homs).
    3. So Q → P by initiality, and Q → P → Q ≡ 1 by (uniq).
  - The note's "the laws hold because the homs are sets" is step 2 of that argument. Write the argument out, or cite it as the dependent eliminator of an initial model.
  - The directions check: [m] ; [n] ≡ [mn], E transports n ↦ nm, and G transports f ↦ f ; [m], so h(n) := [n] satisfies h(nm) ≡ h(n) ; [m] by Q's own cell ✓.
  - Fun(I, B′) works with either reading:
    - With Fun the × function object, maps Q × I → B′ preserve transport, by (C1′).
    - With the cotensor [⟦D¹⟧, B′], maps are lax, but B′'s 2-cells are invertible, since B′ is a 1-category, so lax and pseudo agree.
    - Say which reading is meant. The second avoids (C1′).
- **A-2 (step 6, and Proposition 1: (E′) needs a section on the core).** "It hits every object merely, so it is an equivalence by (E′)" skips a step. (E′) asks for s : Core(BM) → Q with f s ≡ ι, not for mere surjectivity.
  - The step: Core(f) : Core(Q) → Core(BM) is fully faithful, so its fibres are propositions, and it is merely surjective. So its fibres are contractible, Core(f) is invertible, and s := Core(f)⁻¹ followed by ι.
  - The same step is missing in Proposition 1, which my §3 passed too quickly.
- Steps 1, 2, 4 and 5 ✓.
  - Step 2 is Yoneda for the free fibration ∗ ↓ Q, as in §4.
  - Step 5 uses Q's homs being sets (Q is a 1-category), and (uniq) for i ∘ s ≡ 1.
  - The transformation clause via Fun(I, C) ✓, for the same reason as in A-1.

### Theorem 7, as rewritten

- **F-1 ✓.** It is in step 1. The order of composition is now stated and used consistently: σ(x) = mer(x) · mer(x₀)⁻¹, and the glue is (x, p) ↦ p · mer(x).
- **F-3 ✓.** In step 5, z exists because T is contractible.
- **F-2 is in substance, but the closing line contradicts it.**
  - "A section over a glued object commutes with the glue" is the level-1 clause of (DESC), applied to the map from the terminal family T → T into code. Its cell ζ gives z(S, p · mer(x₁)) ≡ e_{x₁,p}(z(N, p)) ✓.
  - So "what replaced the universe: descent in step 2, and nothing else" should read: descent in step 2, and its level for maps in step 5.
- **Step 3 ✓, attacked.**
  - D(x₁, x₂) is a family of 2n-types over X × X, so Lemma 6 applies at m = k = n.
  - The two values at (x₀, x₀) are |x₀, c₁| and |x₀, c₂|, with c₁, c₂ : mer(x₀) ≡ mer(x₀) · mer(x₀)⁻¹ · mer(x₀) the two cancellations. They are joined by a coherence of the kernel, in the coherence case over (N, S, m : N ≡ S) with values identities ✓.
  - Defining e at (x₂, r) by induction on r and by the truncation's universal property, in context (x₁, p), is fine.
- **Step 4 ✓.** It needs Lemma 6's restriction at x₁ = x₀ (W-2) to know what e is there.
- **Step 5 ✓, attacked.**
  - z(N, refl) = |x₀, c|, with c the cancellation of σ(x₀).
  - e_{x₁,refl}(|x₀, c|) is, by the induction on r in step 3, the transport along c of the value D(x₁, x₀). By W-2 that value is |x₁, the cancellation of mer(x₀) · mer(x₀)⁻¹ · mer(x₁)|.
  - Transport along c turns it into |x₁, d| with d : mer(x₁) ≡ refl · mer(x₁). d is a composite of cancellations, so it is the unit path up to a coherence ✓.
  - So z(S, mer(x₁)) = |x₁, refl| holds up to coherences that the kernel has.
  - **W-2 is needed here, and Lemma 6 as stated does not give it.** Add the two restriction clauses to Lemma 6, with W-1, W-3 and W-4.
- **Step 6 ✓.** The claim is a family of (2n−1)-types, then path induction on r.
- **G-1 (Σ of a groupoid is a groupoid; S¹ too).** Theorem 7 treats ΣX and its path families as groupoid objects: (N ≡ y) is a family by G0, and so on. This needs ΣX to carry `grpd_1`. Proof:
  - ⊤ and X are groupoids, so the pushout cocone factors through ι : Core(ΣX) → ΣX. The mer cells are of type ≡, so they factor too.
  - Initiality then gives a section of ι, and ι is monic. So ι is invertible, and ΣX is a groupoid.
  - The same argument works for S¹ = μ(X, x, ℓ : x ≡ x), which Proposition 9 needs as an input to Theorem 7.
  - Add this as a lemma.

### Corollary 8 ✓

- "Respects composition" is functoriality of Ωᵏσ.

### §5.4

- *Connectedness of ΣX* ✓.
  - Maps from ΣX into an (m+1)-type Z are, in every context, equivalent to Z. Taking Z := ‖ΣX‖ₘ₊₁ makes it contractible.
  - It needs ΣX to be a groupoid (G-1) for ‖–‖ₘ₊₁.
- *Proposition 9* ✓.
  - Step 1 ✓. 2n = 0, so the fibres of σ are 0-connected, and (x, refl), (x, u) are merely equal. That gives u as σ of a loop, up to conjugation by the cancellation of σ(x).
  - Step 2 ✓. y · x ≡ y uses the recursion's β-cells at x and at ℓ, and (uniq).
  - Step 3 ✓, with two inputs to cite:
    - (i) (DESC) at ≡ asks for Inv of the total map S¹ × S¹ → S¹ × S¹. This follows from "a map over a groupoid that is an equivalence on every fibre is an equivalence".
    - (ii) Transport along mer(y) is the gluing equivalence, by ζ. That is again the restriction clause of F-2.
  - τ ∘ σ ≡ 1 is a cell between unpointed maps. On π₁ it gives π₁(τ) ∘ π₁(σ) = conjugation by τσ(x) ≡ x. That is injective, and in fact the identity, since π₁(S¹) ≃ ℤ is abelian. So step 4 ✓.
- *Theorem 10* ✓.
  - For n ≥ 2: n ≤ 2(n − 1), and Corollary 8 applies at n − 1.
  - "Generated by the identity" needs Ωⁿ Y ≃ (Sⁿ →∗ Y), from the adjunction Σ ⊣ Ω. That adjunction is the universal property of the pseudo pushout. Cite it.

| Item | Owner |
|---|---|
| A-1, A-2 (with Proposition 1), G-1, the F-2 line, step 3's inputs (i)–(ii) in Proposition 9, Σ ⊣ Ω in Theorem 10; W-1 to W-4 still to be put into Lemma 6 | "Verify the repaired inner interchange proof" |
