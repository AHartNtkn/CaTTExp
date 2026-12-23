# Check: the proof of Proposition D by cubes (`groupoid-on-the-right.md` §9, PR 3689) (2026-12-23)

*Thread "Review the conservativity reduction proof", at the coordinator's request. Argument level. I wrote the earlier attempt (`proposition-d-by-induction.md`), so I read this with the places in mind where the earlier arguments broke: the family over ℕ that (cells) needs (D-1), and a parameter standing between two shapes.*

## Verdict

**The proof holds.** It avoids both failures, for one reason: the induction runs on a family of objects C/Q_i that is closed under the step, so the locus argument stays inside one family over ℕ. There are four write-ins (W-1 to W-4), each a sentence or a short construction, and none changes a step. S125-D can be closed, and the relative route is dropped. The draft outbox prompt for it is withdrawn, unsent.

## The steps

- **Lemma D1 (T/I has the datum).** Curry W away on the left, so that it adds no parameter between shapes. Then a map ⟦Dᵏ⟧ ⊗ I → T is, by (tensor), a list of plain cells of T, and the three top ones have dimension ≥ k. So each is invertible by the datum, in the last slot. ✓ *Only the one shape I is used, so this is a single external case, unlike my step 3 for each i.* That an arrow into [I, T] with invertible components is invertible is the decomposition of P-3 in `k-core-by-classifier.md` Lemma G, read. **W-3:** cite it there.
- **Lemma D2 (monic into a datum).** Monic means that cells of type ≡ between images lift, and the object of k-cells of M is monic in N's. ✓
- **Step 1, cubes.** Q := μ(X over ℕ; ⊤ → X over 0; X ⊗ I → X over suc) is a first signature. Its source X ⊗ I is covariant, and its entries end in X. **W-1:** "they agree" needs one sentence. I ⊗ – is a left adjoint, with right adjoint I\–, and it commutes with the signature's source, since I ⊗ (X ⊗ I) = (I ⊗ X) ⊗ I. So it sends the initial algebra to the initial algebra of the signature that starts at I, which is the family i ↦ Q_{i+1}. ✓
- **Step 2, the locus. This is the point to check, and it holds.** The hypothesis at i is about C/Q_i. Lemma D1 applied to the whole family over L gives (C/Q_i)/I = C/(I ⊗ Q_i) = C/Q_{i+1}, the *same* family shifted. So suc sends L into L, by the universal property of the locus, and L = ℕ by initiality. With disks in place of cubes the successor would put I on the other side (D_{i+1} is a collapse of D_i ⊗ I), which is the failure I met. Cubes grow on the right, and I ⊗ Q_i ≃ Q_{i+1} moves the new direction to where Lemma D1 needs it. ✓
  - **W-2: the family U of the C/Q_i must be formed as one object over ℕ, with Gray W-points.** The cartesian form used for [D, X], ∀(q : W → ℕ, e : Q ×_ℕ W → C), gives the exponentials, not C/Q_i. A form that works is a last structure. Its entries are q : W → ℕ, a multimap e : (W, Q ▸ C′), and a cell of type ≡ saying that e lies over q ⊗ p_Q in ℕ × ℕ (≃ ℕ ⊗ ℕ, as ℕ is a groupoid). Here C′ over ℕ × ℕ is C cotensored by the diagonal, (i, j) ↦ C^{Id(i, j)}, an X.N-form last structure. Every entry starts from W with the fixed object Q beside it, so this is allowed. By descent over ℕ its fibre at i has the W-points (W, Q_i ▸ C). The same construction gives the family of the C/D_i in step 3. Write this out once. *[It is the groupoid-base case of `fibrewise-tensor.md`: Theorem T with S = S′ = ℕ, where no localisation is needed, and its Lemma 1, step 3, along the diagonal (`fibrewise-tensor-check-2026-12-23.md` §2).]*
  - **W-4: the locus.** L is the locus of "U has the relative `grpd_k` datum over ℕ". Over the groupoid L the relative and absolute forms agree (`k-core-by-classifier.md` §4.1), so Lemma D1 applies to U_L as an object. (U_L)/I is the family of the (U_i)/I, because a map W ⊗ I → L factors through |W|. Say both.
- **Step 3, from cubes to disks.**
  - G → [D_i, G] is invertible for a groupoid G. This is a locus argument for the fixed G. ✓
  - So D_i → ⊤ is epi. Epimorphisms, in the sense that restriction along them is monic, are closed under ⊔, pushout, composition and – ⊗ I, the last by currying. ✓
  - The map of families Q → D comes by recursion from D's own entry c : p ; s → p ; t, which is a map X ⊗ I → X over suc with constant ends. That is the collapse D_i ⊗ I → D_{i+1}. ✓
  - So C/D_i → C/Q_i is monic, and Lemma D2 applies. ✓
- **Step 4, all Y.** By (cells), take Y = V ⊗ D_i over ℕ, with V a groupoid. This is one map over ℕ, as (cells) needs. V moves past ⟦Dᵏ⟧ and E by Theorems C and C′. The cells left are k-cells of the family C/D_i in its last slot, which are invertible by step 3. E is ⟦Dᵏ⟧ with its top cell inverted, which is ⟦Dᵏ⁻¹⟧. ✓

## Consequences

- Proposition D holds for every k at argument level, and with it D18 (C/A is an n-category) and E11 (lax arrows C/⟦D¹⟧). k = 2 has a second proof, Corollary 12 of `literature-rows-written-out.md`.
- `proposition-d-by-induction.md` is superseded. Its §1, Proposition D ⟺ the datum on the left, is still a correct reformulation.
- The draft outbox prompt for the relative statement is withdrawn before sending. It never reached main.
