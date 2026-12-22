# Closure of the k-test under pseudo pushouts, without SUB's tail

> **Superseded 2026-12-22 by `k-test-closure.md`**, which proves closure at every k ≥ 2 from the (k − 1)-core.

*2026-12-22, S64(c⁗)(ix), thread "Get the groupoid core by comprehension". This repairs `groupoid-core.md` §1.20 after its check, `reviews/k-core-block-check-2026-12-22.md` (PR 2113, by "Build one integrated Agda kernel"). That check found (K2) false as stated: the zig-zag stages are not free fibrations, and the maps between stages do not exist. It argued a repair: one free tower, its colimit, one localisation. This note writes the repair out in full, with the check's precision on (K3) and its (SUB-cons) point, and works through the check's two examples. Argument level, sketch.*

> **Checked 2026-12-22 (`reviews/k-core-closure-check-2026-12-22.md`): (K2′) is false as stated.** The arrows of kinds 1 and 2 (§4.3) do not exist in G_A, and adding them gives extra loops, already at A = B = C = ⊤. So §§4–5 prove nothing for k ≥ 2. §2 (k = 1), (K1) and the remark on SUB's tail are right. §3 of the check proves k = 2 without words (sketch, unchecked) and reduces k ≥ 3 to a lemma (REL). The comparisons of §7 item 4 need their own proof. **Second check, `reviews/k-core-closure-k2-check-and-rel-2026-12-22.md`:** the k = 2 proof is correct with a fix in its step 4, and closure at k follows from the (k − 1)-core with its lifting rule (sketch). **Third check, `reviews/rel-reduction-check-2026-12-22.md`:** that reduction is not circular, but it does not show that its repeated quotient is a fibration. §3 there replaces the quotient by one localisation and one coequaliser (sketch, unchecked).

## 0. Statement and why it matters

Write H_k(h) for "h : W → Z sends every cell of W at a level ≥ k to an invertible cell".

**Theorem (closure).** For every k ≥ 1, every pseudo pushout S = A ⊔_C B and every map h : S → Z, if h passes H_k on A, B and C, then h passes H_k.

This is the only block in the k-core route (§1.20 and §1.19 of `groupoid-core.md`):
- the stage signature with a **pseudo** cell constructor B → [Dⁿ, X]^♮, one for each n ≥ k through 𝔻 → ℕ;
- passing of t by the closure theorem and the induction over N;
- then the low-core comparisons of `low-cores-higher-cuts.md`, uniformly in n.

**If SUB's tail profile is available, the theorem is immediate.** Apply the k = 1 argument of §2 with the k-core Sub(Z; [], …, []; inv) in place of Core(Z). So the theorem matters only for this line's aim: getting the k-cores without SUB's tail. "Circular" in §1.20 means circular for that aim. The argument does not fail in the kernel as it stands.

## 1. Inputs

| Input | Where |
|---|---|
| (K1), the hom-wise test | §3 below; (GLB-Σ) at SUB-uni's tail premise (globe-tests check W3), (G-abs) |
| DJ_L, DJ-uni_L for a general map | derived, sketch (`universe-classifiers-higher.md` §2.3) |
| (LOC-fib): localisation, base change, functoriality | spec §9.2 |
| DESC at v = +: gluing at a pseudo pushout, the map clause (DESC₁) | spec §9.2 |
| INIT for a free graded tower with finite-limit sources | spec, K-I16 |
| (SUB-cons) | `groupoid-core.md` §2.2, Proposition H |

DESC^− is not used.

## 2. The base case k = 1

H₁(h) says h factors through Core(Z) = Sub(Z; ; inv).
- The legs give ⟨h_A⟩, ⟨h_B⟩, ⟨h_C⟩ by SUB-uni.
- The two composites C → Core(Z) are joined after ι by an inv cell, built from the ε cells. (SUB-cons) lifts it to an inv cell between the composites themselves.
- The pseudo pushout's universal property gives S → Core(Z). Its ι-image is ≅ h, by uniqueness out of the pushout.
- So H₁(h) holds. Marks are carried along inv cells by the (COH) clauses.

The same argument works for any pseudo colimit over a finite graph.

## 3. (K1), the hom-wise test

**Lemma (K1).** For k ≥ 2, h : S → Z passes H_k exactly when, for every groupoid U and every pair s, s′ : U → S, the map Hom_S(s, s′) → Hom_Z(h s, h s′) over U passes H_{k−1}.

*Proof.* (⇒) is whiskering. (⇐): by (GLB-Σ) at the tail premise of SUB-uni, H_k is tested at the parameters U and U ⊗ ΣA, with U grpd_1 and A generic. At U, a cell of level ≥ k ≥ 2 is a cell between the two 0-ends, so a cell of level ≥ k − 1 of the hom. At U ⊗ ΣA, the collapse q′ gives a pair of poles and a cell of level ≥ k − 1 in the hom between them, over U. (G-abs), with G := U, assembles the test from its values at the points of U. ∎

Since a cell of a hom is again a cell of S, the hom-wise test is used below with a point s of A and a variable second point. In fibration form it reads: the preserving map of cocartesian fibrations over S

    ĥ : L_S(s) → h*L_Z(h s),     (u, φ) ↦ (u, h φ),

passes H_{k−1} on fibres. Here L_S(s) = s ↓ S is the free fibration on s : U → S, with fibre Hom_S(s, –).

## 4. (K2) repaired: the free fibration on a point of a pseudo pushout

Fix s : U → A (U groupoidal). The aim is to present L_S(s) by its restrictions to A and to B, from data that INIT and (LOC-fib) form, with **one** localisation.

### 4.1 Words

A *word* from s is a finite alternating sequence

    s u →φ₀ c₁ →φ₁ c₂ →φ₂ ⋯ →φ_j e

in which φ₀, φ₂, … are arrows of A, φ₁, φ₃, … are arrows of B, every intermediate end c_i lies in C (through its two legs), and the last end e lies in A or in B, according to the parity of j. The empty word is s u itself. Words of every length, with all their cells, form one object Wd over ℕ × (A ⊔ B), by the end and the length.

*Formation.* Wd is the initial model of a free graded signature with two sorts, Wd_A over ℕ × A and Wd_B over ℕ × B. It has:
- the point s at length 0 in Wd_A;
- an operation Wd_A ×_A [D¹, A] → Wd_A, appending an arrow of A to a word whose last arrow is in A. The length does not change, because consecutive arrows in the same piece are composed later, by the localisation;
- an operation (Wd_A ×_A C) ×_B [D¹, B] → Wd_B, crossing at a point of C, at length + 1, and the same from B to A.

The sources are finite limits of sorts with fixed objects, and the targets are sorts. No operation is marked inv and no cell constructor is needed. So the signature satisfies item 5's conditions and K-I16, and S77(u)'s refusal of an inv cell into a based sort does not arise. This is the check's "free-only tower". Its sequential colimit over the length is the coproduct over ℕ, since the operations already index every length at once.

### 4.2 The free fibrations

Let G_A := L_A(Wd_A → A) and G_B := L_B(Wd_B → B) be the free fibrations on the end maps, by DJ_L for a general map. A point of G_A over a ∈ A is a word w ending in A together with an arrow e(w) → a of A.

### 4.3 The family to invert

W_A is the family of vertical arrows of G_A, closed under transport, generated by three kinds. Each is an arrow in a fibre between two words that have the same composite in S.
1. *Composition in a piece.* (…, φ, ψ ; χ) → (…, φ ; ψ, χ) for consecutive arrows in the same piece. Equivalently, the append operation followed by the fibre arrow is identified with the fibre arrow applied first.
2. *Identities.* A crossing by an identity arrow 1_c at c ∈ C is identified with no crossing: (…, φ, 1_c) → (…, φ).
3. *Arrows of C.* An arrow γ of C may be read in A or in B: (…, φ ; ι_A γ, ψ) → (…, φ, ι_B γ ; ψ). The comparison cell of the pushout over C gives the arrow between the two composites in S.

W_B is defined in the same way. Each generator lies in a fibre of G_A, because both words end at the same point. Transport in G_A is postcomposition with an arrow of A, and it carries each generator to a generator of the same kind. So (LOC-fib)'s premises hold. Put

    E_A := Loc_{W_A} G_A = G_A ⊔_{W_A × D¹} W_A,     E_B := Loc_{W_B} G_B.

By (LOC-fib) these are cocartesian fibrations over A and B, the maps from G_A and G_B preserve cocartesian cells, and localisation commutes with base change.

### 4.4 Gluing and identification

*The transition over C.* Over C, E_A|_C → E_B|_C sends a word ending at c ∈ C, with its last arrow in A, to the same word followed by the crossing 1_c. Its inverse uses the generators of kind 2 and 3. So it is an equivalence of fibrations over C. DESC glues E_A and E_B into a cocartesian fibration E over S, with a point over s (the empty word).

**Proposition (K2′).** E ≃ L_S(s) over S.

*Proof.*
1. *Encode.* L_S(s) → E is the preserving map that sends the identity at s to the empty word, by DJ_L for s.
2. *Decode.* Composition in S sends a word with its final arrow to a point of L_S(s). It preserves cocartesian cells, since transport in both is postcomposition. It inverts W_A and W_B, since each generator relates two words with the same composite, through the pushout's comparison cells. So it factors through E_A and E_B, by (LOC-fib)'s universal property among preserving maps. The two factorisations agree over C, so DESC₁ glues them into E → L_S(s).
3. *Encode then decode* is the identity on L_S(s), by DJ-uni_L: it is preserving and fixes the identity at s.
4. *Decode then encode* is the identity on E. It suffices to check it on G_A and G_B, because maps out of a localisation are determined on G. G_A is free on Wd_A, so it suffices to check it on the words themselves. The check is by induction on the word, which is an INIT induction on Wd:
   - for the empty word it is step 1;
   - appending an arrow of A to a word is transport in E_A, and decode then encode commutes with transport, since both maps preserve cocartesian cells;
   - a crossing at c ∈ C is the transition of §4.4, which decode then encode respects by construction. ∎

So Hom_S(s, a) is the fibre of E_A at a: the localisation, at the fibre of W_A, of the fibre of G_A. The fibre of G_A at a is the object of words w ending in A, with an arrow e(w) → a.

## 5. (K3) and the induction

Fix k ≥ 2, and assume the theorem at k − 1, for every pseudo pushout and every target. By (K1) it is enough to show that ĥ : L_S(s) → h*L_Z(h s) passes H_{k−1} on the fibre over each groupoid point a of A, and likewise of B.

The fibre E_{A,a} is the pseudo pushout G_{A,a} ⊔_{W_{A,a} × D¹} W_{A,a}, because localisation commutes with base change along a. Its map to M_a := Hom_Z(h s, h a) is ĥ_a. By the induction hypothesis at k − 1 it suffices that the three legs pass H_{k−1}.

**(i) G_{A,a}.** This is the total of the fibration over Wd_A whose fibre at w is Hom_A(e(w), a). Its map to M_a is "compose the image of w with the image of the arrow". This is a map of fibrations, over the map Wd_A → Hom_Z(h s, h e(–)) that sends a word to the image of its composite, and it preserves cocartesian cells: transport on both sides is postcomposition. That is the precision the check asks for. So it suffices that:
- *the base Wd_A → Hom_Z(h s, h e(–)) passes H_{k−1}.* This is by INIT induction on the word. Appending an arrow of A whiskers by a cell of Hom_A, and Hom_A → Hom_Z passes H_{k−1} by (K1) applied to the leg h_A. A crossing at C uses Hom_B and h_B likewise. The cells of the intermediate points c_i of C at levels ≥ k − 1 enter only through the cells of the comma that join consecutive arrows. Those are cells of A or B at levels ≥ k, and h_A, h_B invert them. Words of all lengths form one object over ℕ, so no sequential colimit is taken;
- *each fibre* Hom_A(e(w), a) → Hom_Z(h e(w), h a) passes H_{k−1}, by (K1) at h_A;
- *totals.* A cell of the total at a level ≥ k − 1 factors through a lift of a cell of the base and a vertical cell. At a cocartesian level the lift comes first, at a cartesian level of (CF-hom)'s alternation second. The map sends lifts to lifts of invertible cells, which are invertible, and vertical cells to invertible cells. A composite of invertible cells is invertible. DESC^− is not needed here.

**(ii) W_{A,a} and W_{A,a} × D¹.** W_{A,a} is a sub-object of pairs of words in G_{A,a}, so its cells are pairs of cells of G_{A,a}. These pass by (i). In W_{A,a} × D¹, the D¹ direction goes to the generators. Each generator maps to an invertible cell of M_a, because its two words have the same image in Z, up to the image of a pushout comparison cell, which is inv. The mixed cells of the product are invertible.

So the localisation passes H_{k−1}, and ĥ passes H_{k−1} on every fibre. By (K1), h passes H_k. ∎

## 6. The two examples of the check

**The free composable pair.** A = (x →f y), B = (y →g z), C = {y}, s = x. The stated (K2) failed here: F₂ had nothing over x, and with x added back, f appeared twice.
- *Words ending in B over z.* The crossings are at y only. The length-1 words are (f, ψ) with ψ ∈ Hom_B(y, z) = {g}. The longer ones are (f, 1_y, 1_y, …, g), with the identity crossings. Composing in a piece also gives (f ; 1_y, g) and its variants.
- *Before localising*, the fibre of G_B at z has one point for each such word.
- *W_B* identifies each identity crossing with no crossing (kind 2) and each composite in a piece with its factors (kind 1). There are no arrows of C besides 1_y (kind 3).
- *After localising*, Hom_S(x, z) ≃ {g f}, a single point. Over x, the fibre of E_A is {1_x}. The empty word is there from the start, so nothing is missing.

**Two 2-cells, S = D² ⊔_{∂D²} D².** A has α : f ⇒ g, B has β : f ⇒ g, both with f, g : x → y, and C = ∂D² = {x, y, f, g}. Take s = x and h with h α, h β invertible, k = 2.
- *Words ending in A over y.* Hom_A(x, y) = D¹_α, the arrow α from f to g. Longer words cross at x or at y. At y, the crossing arrow is in Hom_B(y, y) = {1_y}. At x, the first arrow is 1_x and then an arrow of Hom_B(x, y) = D¹_β, followed by a crossing back at y. So before localising, the fibre of G_A at y is D¹_α ⊔ D¹_β ⊔ (identity variants). In this, f and g appear twice: once as arrows of A, once as arrows of B.
- *W_A.* Kind 3 identifies f read in A with f read in B, and the same for g, since f, g ∈ C. Kind 2 removes the identity crossings.
- *After localising*, the fibre is the pseudo pushout D¹_α ⊔_{∂D¹} D¹_β, two parallel arrows α, β from f to g. This is Hom_S(x, y), as the check computes directly.
- *The induction.* The map to Hom_Z(h x, h y) sends α and β to invertible cells. The three legs of the localisation pass H₁: D¹_α and D¹_β by h α, h β invertible, ∂D¹ trivially. So by the base case k = 1 (§2, Core's lifting with (SUB-cons)) the pushout passes H₁. By (K1), h passes H₂, as it should.

The two examples test different things. The first is the smallest real zig-zag, with x ∈ A \ C and z ∈ B \ C. The second is the smallest case where kind 3 is needed. There C contains both ends, so the hom is a pushout of homs.

## 7. What to look at hardest

1. *Kind 1 as a localisation.* §4.1 keeps consecutive arrows in one piece unmerged, so that the operations are free. The localisation then has to merge them, coherently at all levels: a ternary composite has two merging paths, and their comparison must be inverted too. Here this is handled by taking W_A closed under transport and composition. Whether Loc at a generated family gives the coherent quotient, and not only the 1-dimensional one, is the step to check.
2. *Step 4 of (K2′).* "Maps out of a localisation are determined on G, and maps out of G on the words" combines (LOC-fib)'s universal property with DJ-uni_L. The INIT induction on Wd must be internal: it is a map out of the initial model into a FULL on the fibre, with a (−2)-test.
3. *§5 (i), the base.* The claim about the cells of the intermediate points c_i needs the cells of the comma Wd_A ×_A [D¹, A] to be what they look like: pairs of cells joined by a cell of A.
4. *The reduction to the k-cores.* With this theorem, §1.19's ℕ-indexed term passes the k-test. Its comparisons are those of `low-cores-higher-cuts.md` §5. They must be applied uniformly in n over 𝔻 → ℕ, by ℕ-recursion, as (GLB)'s premises are met. That is the last step to write.

## 8. Owners

- This note and the k-core route: "Get the groupoid core by comprehension" (S64(c⁗)(ix)).
- The independent check: done, `reviews/k-core-closure-check-2026-12-22.md`. Its §5 lists what is open.
