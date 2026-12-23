# Reading of `monads-and-fractions.md` §§4–6 against today's sheet

*Reader: thread "Get the groupoid core by comprehension", 2026-12-23, at the coordinator's request. I checked each step against `spec/kernel-summary.md` as merged today. On today's sheet, descent is one rule, (effective), with (DESC) and (DESC-maps) derived. Fibrations are data defined by lifts, and their maps are Fib(G, G′).*

## Verdict

| Section | Verdict |
|---|---|
| §4 Monadicity (Theorem 2, Beck, example) | **holds**. One step is used without being written: the fibrewise test for maps of fibrations over a directed base (M-1) |
| §5 Fractions (Theorem 3, Ore) | **the statement holds, the proof has three unwritten inputs against today's sheet**: the construction of H (M-2, cite (LOC-fib)); "(DESC) at ≡" for C → C[W⁻¹], which today's sheet gives only after writing C[W⁻¹] as a glued base (M-3); and the universal property of the free fibration at a general q (M-4). The Ore part for 1-categories is correct |
| §6 Coherent adjunctions | **holds**. There is one notation slip |

No step is false. Every gap has a route through rules on today's sheet, given below.

## §4

**Checked.**
- **κ is well defined.** By Proposition 1 at W := E, κ needs a family over E × D that is covariant in E and contravariant in D. That family is the comma ι ↓ E:
  - by cod, it is the free cocartesian fibration (DJ-cocart_L) at q := ι;
  - its fibres ι ↓ e → D are cartesian, by the dual at q := e;
  - its transports are postcomposition, which preserves the cartesian lifts.
  This is exactly §2's reading of a family over X × D. Its restriction along j is Hom_E(L c, e) ≃ Hom_C(c, R e), the adjunction read as an equivalence of families (§6). So the carrier is R e.
- **Hom_EM(P, κ e) is Fib(P, κ e).** §2 defines the homs of P as the maps over D that preserve lifts. Today these are the W-points of Fib(G, G′), at W = ⊤ and ⟦Dᵏ⟧. So the weighted colimit's universal property is stated with the sheet's map objects. The parameter W on the left gives the higher cells.
- **The rest of the "if" direction holds.** The left adjoint comes from universal arrows (`wanted-rows-derivations.md` §3). The unit is an equivalence at each j c. By the triangle law κ(ε) is invertible, R = U κ, and condition 1 gives ε. The "only if" direction also holds.
- **Beck.** Beck's hypotheses give condition 2, which is the direction that matters. P is the pointwise coequaliser of y(j T x) ⇉ y(j x): at j c it is Hom(c, T² x) ⇉ Hom(c, T x) → Hom(c, x), which is split by η. So |P| is the coequaliser of L T x ⇉ L x, and R preserves it because it is R-split. The note's sentence is correct as one direction. The converse is not claimed and not needed.

**M-1. The fibrewise test.** Both directions use "a map of families over D is one if it is one at each j c". Today's sheet lists tests at a generic point as **not derived** ("Not derived", S108), except over the core, where (INV-pt) follows from (E′).
- The test needed here is over a *directed* base D, so it is not literally (INV-pt). It follows from (E′) as follows.
  1. The lift property j of a fibration splits a hom of the total object over f : d → d′ into Hom_D(d, d′) and a vertical hom f_! x → x′.
  2. A map of fibrations commutes with f_! up to its cell c_m.
  3. So if it is invertible on every fibre, it is fully faithful on total objects, in every dimension through V_W.
  4. It hits the core, because the fibres over Core(D) are hit.
- Then "every object of D is some j c" is (obj) for D, the full image of Core(C).
- **Repair:** write this lemma once, as (INV-fib): a map of fibrations over any base that is invertible on fibres over Core(D) is invertible. Cite it in both directions of Theorem 2, and in §3 Proposition 1 if it is used there.

## §5

**M-2. The construction of H.** "The fibration over C that is free on s ↓ C with its vertical cells made invertible; it is an initial model with transport data."
- Today a fibration is (α, ℓ) together with the lift property j, which is an Inv-entry over Q and L. A first structure whose models are fibrations would need j among its entries. Nobody has checked that signature against the source conditions.
- **Repair:** H := Loc_w(s ↓ C), with w the vertical arrows (n, f s(v)) → (n′, f). These are vertical (ν) and stable under transport (τ), since transport is postcomposition with f. Then (LOC-fib)(a) makes H a fibration and (b) makes s ↓ C → H a map of fibrations. (LOC-fib) is derived from descent (`localisation-from-descent.md`, checked), and it appears on the sheet as B′.
- With this, the closing remark of §5 ("H_y is the fibrewise localisation") is (LOC-fib)(c) at a := y. Theorem 3 still does not need it.

**M-3. "By (DESC) at ≡, H comes from a fibration over C[W⁻¹]", and step 3, "By (DESC) at ≡ it comes from |N|".**
- Today's (DESC) glues over S_≡ = B ⊔^≡_A C along one cell. A localisation is not of that form until it is written as one.
- **Repair (descent along a localisation).**
  1. Let W̃ be the object of arrows of W, and K := Core(W̃). Write J := ⊤ ⊔^≡_⊤ ⊤ for the walking equivalence, so that J is an S_≡ with the trivial cell.
  2. Then C[W⁻¹] ≃ C ⊔^≡_{K ⊗ ⟦D¹⟧} (K ⊗ J): the pushout along the evaluation map and K ⊗ (⟦D¹⟧ → J), with the trivial ≡-cell. A pseudo pushout along an ≡-cell is the plain pushout.
  3. K ⊗ J is itself an S_≡, because ⊗ with K preserves the glue.
  4. Objects: (DESC) twice gives a fibration over C[W⁻¹] from H over C, provided its transports along K are invertible, since the gluing map e must have Inv. This is the hypothesis of Theorem 3. Over K ⊗ ⟦D¹⟧, H restricted is (universal) at → for ⟦D¹⟧ = ⊤ ⊔^→_⊤ ⊤.
  5. Maps: (DESC-maps) at the same spans says that maps of fibrations over C[W⁻¹] are the maps over C. That is what the encode–decode lemma needs: "maps H → F′ for F′ over C whose transports along W are equivalences".
- **Step 3 is the same result for N → |N|**, with W the arrows of N. The cocartesian sections of s*F′ are Fib(1_N, s*F′). By descent along N → |N| they are Fib(1_{|N|}, F″) for the descended F″, so they are the points of F″ over |N| ≃ ⊤, which are the points of F′_c. This also answers the §7 item "Theorem 3, step 3".
- |N| ≃ ⊤ for an N with a terminal object needs one line. The terminal object gives a map N → [⟦D¹⟧, N] to it, which is a contraction once the arrows are inverted.

**M-4. Step 1, "maps s ↓ C → F′ are maps z : N → F′ over s".**
- This is the universal property of the free fibration at q := s : N → C. The sheet states (DJ-sec_L) and (DJ-uni_L) only at q := a : ⊤ → C.
- The general form, Fib(q ↓ C, F) ≃ the maps Y → E over q, with all cells, is not on the sheet and not cited.
- **Repair:** derive it from the a-form with the parameter of Fib(G, G′), or cite where it is derived. It is used throughout `directed-classifier.md` too, so it belongs on the sheet once.

**The rest of §5 (checked).**
- Step 2: the image of a vertical arrow (n, f s(v)) → (n′, f) is f_! applied to the vertical part of z_v. So it is invertible for all f exactly when z sends the arrows of N to lifts. This holds, with "z_{n′} ≡ s(v)·z_n" read as that statement.
- **Ore conditions.**
  - Surjectivity: (O1) gives v ∈ W, and (w, h) ~ (w v, h v) = (w v, t k), using that composites lie in W.
  - Injectivity: (O1) applied inside W gives a common refinement, then (O2) gives one more step u, and composites keep w v u in W.
  - In the 1-category setting H must be read as its fibrewise set truncation, consistently with "only families of sets F′ occur". The note says this, so it is fine.
- **Cisinski §7.2.** The note's citation is from memory, and §7 of the note already lists it as unchecked. I did not check it either.

## §6

- **It holds.** The equivalence L ↓ E ≃ C ↓ R of families over C × E, read as in §2 (a fibration over C × E with lifts), carries all the coherence. Two data (η, ε, t₁, t₂) that give the same equivalence can differ in t₂, which is the familiar fact that the unit together with one triangle law determines the adjunction, but the second triangle cell is extra.
- **Slip.** §6 writes "L ↓ D ≃ C ↓ R over C × D", where D is the target of L. In §4, D is the monad and E the target. It should be L ↓ E, C ↓ R, over C × E.

## Items and owners

| Item | Owner |
|---|---|
| M-1: write (INV-fib), the fibrewise test over a directed base, and cite it in §4 | "Verify the repaired inner interchange proof" |
| M-2: construct H by (LOC-fib) | same |
| M-3: descent along a localisation, by the two pushouts above, and step 3 from it | same |
| M-4: the free fibration at a general q, derived or cited, and added to the sheet next to (DJ-sec_L) | same, with "Rewrite the kernel summary sheet" for the sheet line |
| §6 notation | same |
| Cisinski §7.2 wording, unchecked | same (already in §7 of the note) |
