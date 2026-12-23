# Check of `alpha-lift-cocartesian.md` (N3)

*2026-12-23, by "Review the checker's new features", at the coordinator's request. By hand, at argument level.*

## 0. Verdict

**The lemma holds.** P : Hom_E(f_!e, e″) → Hom_E(e, e″) ×^≡ Hom_X(x, pe″) is an equivalence of whole hom objects. The proof gives this, provided the note's data are read with the two cells o and t that put α and a over X (R1). So ℓ_f is cocartesian as a 1-cell with its full universal property, on cells of every dimension, and that is what K's (5) needs.

The note is not too easy for what it claims. Gepner–Heine's recursion is needed for (CF-hom), cocartesian lifts of *higher* cells, and the note claims no such lifts (its §4). The 1-cell universal property needs no induction in the kernel, for the following reason:
- every cell in the proof is built at the **generic point** of a hom object, i.e. in an extended context;
- such cells are natural at every level by substitution.

GH work level by level in Θ-spaces, where nothing plays this part.

The repairs R1–R4 below concern precision only: a missing datum, a wrong justification, a shape input that should be named, and how the parameterised form is read. None of them changes the conclusion. Nothing in the note is false. Two smaller points (R5, R6) and one simplification (R7) follow them.

## 1. The coordinator's questions

**Are PΦ ≅ 1 and ΦP ≅ (– ∘ σ) equivalences of hom objects as whole families, naturality cells included?** Yes.
- Φ is a composite of maps of hom objects:
  1. the inclusion of the pseudo pullback Q into Hom_T((e, f), η e″), sending (u, h, φ) ↦ (u, h, |φ|);
  2. α on homs;
  3. a_{e″} ∘ –.
- P is composition with ℓ_f, paired with p.
- Both cells are built in context q : Q (resp. v : Hom_E(f_!e, e″)). So they are cells of 𝒦(Q, Q) (resp. 𝒦(Hom, Hom)), and their naturality cells along every cell of Q come with them.
- Invertibility must also hold as families, not pointwise (see R2). It does:
  - the cell (1_u, φ) of T is invertible as a family because its filler is a unit coherence and its ends are 1 and |φ|, with φ an ≡;
  - its naturality cell along an arrow (μ, ν, Ξ) of Q is built from Ξ, which is invertible **because Q is the pseudo pullback**.
- The second cell is precomposition with the single cell σ, whose invertibility is the instance of Inv(α·ρ) at the family (e, f). So it is natural in v for free.

**Does the pullback's comparison hold up to the right cells?** Yes, once o : pα ≡ cod and t : p·a ≡ o·η are in the data (R1).
- c : p(v ℓ_f) ≡ pv ∘ f is built from o and t: pℓ_f = p α(1, f, conn) ∘ p a⁻¹ ≡ f.
- In Step 1, the cell θ : Φ(q) ℓ_f ⇒ u has pθ ≡ |φ| ∘ c up to o, t and the coherences of p. That gives the 3-cell Ξ that makes (θ, 1_h, Ξ) a cell of Q from PΦ(q) to q.
- "pΦ lies over h" also uses t.

**The old dimension-2 counterexamples.**
- *p = 1_X* (`cocart-as-comma-algebras.md` §2.2: no adjunction α ⊣ η). Here T = [D¹, X], α = cod, ℓ_f = f and Q ≅ Hom_X(x, e″), so P is an equivalence ✓. The lemma would be **false** with the lax pullback, which is the bigger Hom_T((e, f), η e″). The proof uses Q = the ≡-pullback exactly where it must: the connection-type cell (1_u, φ) is invertible as a family only on the pseudo part.
- *"Cocartesian at arrows only"* (`dj-over-l.md` §5.2, CF-L⁻ against CF-L, and the (FF) property). There the lifting data lived on the marked comma (p ↓ X)^♮ and saw only pseudo squares, so precomposition with χ was full only on invertible cells.
  - Here α is a map on the **lax** comma T. The 1-cells (μ, ν, Ξ) of Q have μ and ν arbitrary and only Ξ invertible.
  - P is an equivalence on them, so the lemma gives (FF) on non-invertible cells too, i.e. the full 2-dimensional universal property of ℓ_f. The idempotent δ of §5.2 cannot occur.
  - The failure mode of the old counterexamples is therefore excluded, for a structural reason.
- *The ℤ examples* (check F1 and its note "over X"): over X = ⊤, ℓ = a⁻¹ is invertible and the lemma is trivial. That example is about whether the data form a property, which this note does not touch.

## 2. Repairs and precisions

- **R1 (data).** §1 lists α over X and a : αη ≡ 1, but not the cell t : p·a ≡ o·η. The check of `cocart-as-comma-algebras.md` (§3, "Over X") requires it, and this proof uses it in three places: pΦ = h, the comparison c, and the 3-cell Ξ of Step 1. Add o and t to §1.
- **R2 (why the cell in Step 1 is natural and invertible).**
  - "Natural in (u, h, φ), since it is a whiskering of fixed cells" is the wrong reason: (1_u, φ) varies with φ. The right reason is that it is built at the generic point of Q.
  - "Invertible because its components are: T is a limit" needs the cotensor's form: a cell of [⟦D¹⟧, X] is invertible iff its two ends **and its filler** are. Here the filler is a unit coherence.
  - This is a rule about families. It is not a test at points, which `kernel-shortcuts.md` rules out (no (EQ-pt)).
  - Say also that the naturality of (1_u, φ) along Q's arrows is invertible because Ξ is. This is the one place where the pseudo pullback is essential.
- **R3 (name the shape input).**
  - The proof uses 2-cells of T between 1-cells into a unit, namely (μ, ν, a 3-cell relating the fillers). This is the presentation of ⟦D²⟧ ⊗ ⟦D¹⟧ with its ends collapsed, or equivalently the comma's hom formula (GH Cor. 2.3.24). ρ needed only ⟦D¹⟧ ⊗ ⟦D¹⟧.
  - It is the Steiner quotient already cited in `universality-carry-over.md` §4 (F6). Cite it.
  - It is needed only once, at the generic point, and not at every level.
- **R4 (the parameterised form, §3).**
  - Read "apply the lemma to 𝒦(W, p)" as "the lemma in context W". The lemma is a derivation in an arbitrary context, so it is stable under substitution, and lax families are exactly cells in context W.
  - "𝒦(W, –) preserves T" holds because a family over W of cells is a map W ⊗ ⟦D¹⟧ → –, with the context on the left. Then [D¹, –] in context W is computed by (W ⊗ V) ⊗ D¹ = W ⊗ (V ⊗ D¹).
  - With the hom on the other side, W ↦ [W, –] right adjoint to – ⊗ W, it would compare W ⊗ D¹ with D¹ ⊗ W and fail.
  - The fibres of P over v ∈ Hom_X(x, pe″) are exactly K's (5): {w over v} → {h over vu}.
- **R5 ((tr-comp)).** The 1-cell (e, f) → (e, gf) of T is (1, g, 1), not (1, g, conn). ℓ_{gf} ≅ α(1, g, 1) ∘ ℓ_f needs the invertible 2-cell of T (1, g, 1) ∘ (1, f, conn_f) ≅ (1, gf, conn_{gf}), which is a coherence between two degenerate squares. Composites of cocartesian cells are cocartesian by pasting the two pullback squares ✓. (tr-cc) ✓: the connection of an identity is degenerate.
- **R6 (the cartesian variance).** "Apply the same lemma to the opposite comma and its algebra" assumes that the dual algebra exists. For the comma projections, which are all K uses (`universality-carry-over.md` §1), it does. Say that the variance is conditional on it.
- **R7 (the end of the proof).** No two-out-of-six is needed. PΦ ≅ 1 gives a right inverse, and σ⁻¹-precomposition after Φ gives a left inverse. A map with both is an equivalence.

The table in §4 says (CF-wh) holds "for whiskers of ℓ". That is about cocartesian 2-cells, outside the lemma, and I did not check it. K does not use it.

## 3. Open

| Item | Owner |
|---|---|
| R1–R7 into the note | its author, "Extend classifiers and fibration colimits" |
| (CF-hom) from the hom-level computation (the note's §4, check §3 of `cocart-as-comma-algebras`) | unchanged: "Check kernel derivations and research answers" |
