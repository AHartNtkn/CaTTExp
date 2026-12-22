# Test of the prompt "Do homs between points determine truncation?", with a check of Lemma M, Proposition Q and Proposition D (2026-12-22)

*Thread "Verify the repaired inner interchange proof", at the coordinator's request, taken over from "Prove the whole kernel sound". By hand, argument level. Scope: `conjectures/outbox/truncation-from-homs-at-points.md` as of PR 1782, and `truncation-of-initial-models.md` §5.3 as of PR 1795.*

**Verdict on the prompt: READY TO SEND after the re-read (§6).** The first test found it not ready. Four of the stated rules differ from the spec. With one of them the intended model 𝒞 is not a model, and another is vacuous (F1–F4). The groupoid case that the prompt states as known has a gap (F5). The main question itself survives: I found no cheap answer in either direction.

**Verdict on §5.3.** Lemma M's proof infers `grpd_3` for ΣP from homs at points, which is the inference under question. With another target the proof needs only that ⟦D²⟧ is `grpd_3` (§2). Proposition Q is correct relative to Lemma M. Proposition D is correct with one hypothesis added, and CF-hom for D_Z(X) is still owed (§4).

## 1. The stated rules against the spec

- **F1 (item 3, maps of fibrations).** The prompt says that gluing along a lax colimit "holds for maps between fibrations over S and their higher cells". The spec restricts this. At a partially lax marking DESC_{k+1} is for cocartesian θ with `inv` comparisons only (§9.2, *Restriction*), and at a full marking the comparisons must be `inv`. Without this it is false in 𝒞, so 𝒞 would not be a model. *Fix:* "maps between fibrations that preserve cocartesian cells at every level, compatible with the transitions up to invertible cells; likewise their higher cells".
- **F2 (item 4, Full).** Only the introduction rule is stated. Full(C; φ) := C satisfies everything in the item, so the item says nothing. *Fix:* add (FULL-mark): a point of C that factors through Full(C; φ) has φ. State it for points only. A generic version ("φ holds over Full") is stronger than the spec and would nearly beg the question.
- **F3 (item 6, sides and range).** The spec takes u from (X, Dⁱ ▸ P) and v from (Dʲ, Y ▸ Q), so that u ⊗ v is a cell X ⊗ Dⁱ ⊗ Dʲ ⊗ Y → Z. The prompt takes both parameters on the left ("a cell of 𝒦(Y, Q)"). Then Y stands between the globes and u ⊗ v is not a mixed cell. *Fix:* v : Dʲ ⊗ Y → Q. Also say that p, q range over {1, 2, …, ∞}, with no condition on Z when p or q is ∞. This is what gives T ⊗ W ≃ T × W for a groupoid T, which the groupoid case uses.
- **F4 (missing rule).** The spec's C1′ is not in the prompt: P ⊗ Q → P × Q is the localisation at the mixed cells. Without it nothing relates × to ⊗, although T × D¹ is used. *Fix:* add it to item 6. §3 gives a structure in which this omission matters.

These agree with the spec: item 1; item 2; the object half of item 3 (arbitrary maps along unmarked arrows, base change along a cocartesian fibration); item 5 (the profile's low levels at ⊤, its tail at every X; the lifting rules follow because the inclusion is a mono and SUB-uni applies at W ⊗ Dᵏ); the definition of n-truncated.

**README tests.**
1. *Collapse.* With F1 repaired I found no point of ∅, no filler for arbitrary parallel cells and no invertibility of an arbitrary cell.
2. *Side conditions.* F1–F4.
3. *Two presentations of D².* Only graph-indexed lax colimits are stated. D² is reached as the quotient of D¹ ⊗ D¹, the lax colimit of 1 : D¹ → D¹, and descent there gives the data over the generating 2-cell with one boundary cell. That agrees with the spec's clause for a 2-cell variable. No second clause is stated, so there is nothing to conflict.
4. *Chosen comparisons.* None: the universal properties are stated for spaces of maps.
- *Paths.* The grep has no hits.
- *Format.* There is no paragraph on why the question matters and no literature section. Both are asked for by the README (F7).

## 2. Lemma M

*The gap (F5).* The proof says that the homs of P are ⊤ and S_t, "so P is `grpd_2`", and that ΣP is `grpd_3`. `grpd_k` is a statement about 𝒦(W, –) for every W. Descent computes homs out of the vertices, not out of a generic source. So the step goes from homs at points, or over T, to all W. That is the inference the prompt asks about. The case T = ⊤, S = ∅ shows it plainly: there ΣP = ⟦D²⟧, and in the kernel "⟦D²⟧ is `grpd_3`" now comes from (O-pd), which rests on (T-hom-pt).

The other steps hold:
- P is `linv_2`. A 1-cell of P at ⊤ lies over a point t of T, since T is a groupoid. S_t is subterminal and has a point, so S_t ≃ ⊤, and P_t ≃ ⟦D¹⟧ with its arrow inverted, that is ⊤. No homs of P are needed.
- Base change along t : ⊤ → T is along a cocartesian fibration, because T is a groupoid.

*Repair.* The target ΣP can be replaced, and then P need not be `grpd_2`. Assume

    (D2)   ⟦D²⟧ is `grpd_3`.

1. Let L := T × ⟦D²⟧ with its 2-cell inverted over S, the pushout of T × ⟦D²⟧ ← S × ⟦D²⟧ → S × ⟦D¹⟧. Let Z := Sub(L; ∅, ∅; inv), its 3-core. Z is `grpd_3` by construction.
2. T × ⟦D²⟧ and S × ⟦D¹⟧ are `grpd_3` by (D2), so their maps to L factor through Z.
3. A map P ⊗ ⟦D¹⟧ → Z is a map T × (⟦D¹⟧ ⊗ ⟦D¹⟧) → Z whose restriction to S inverts the first arrow, since – ⊗ ⟦D¹⟧ preserves the pushout P. Take T × (⟦D¹⟧ ⊗ ⟦D¹⟧) → T × ⟦D²⟧ → Z. Over S it factors through S × ⟦D¹⟧ by step 2, because Z → L is a mono.
4. The target clause at (p, q) = (2, 1) inverts the generic mixed cell. So T × ⟦D²⟧ → Z → L factors through T × ⟦D¹⟧.
5. T × ⟦D²⟧ → L is an epi, as a pushout of an epi. So the maps T × ⟦D¹⟧ → L and L → T × ⟦D¹⟧ are inverse to each other. Over T, compare the hom from the target 1-cell to the source 1-cell. In L it is S: over the groupoid T, descent gives Hom_L(0, 1) ≃ P, and then Hom_P(1, 0) ≃ S. Both have a vertex as source. In T × ⟦D¹⟧ it is ⊤. So S ≃ T. ∎

So **Lemma M holds given (D2)**, and (D2) is the fallback question of the prompt at C = ⟦D²⟧, n = 2. The analogue one dimension down is not a problem: ⟦D¹⟧ is `trunc 1` by §5.2 of the note.

*Consequence for (T-hom-pt) as a derived rule.* The groupoid case is not circular if (D2) is taken from another source. If (D2) is taken from (O-pd), it uses (T-hom-pt) at ⟦D²⟧. The spec's sentence "derivable for groupoids C" should name (D2).

## 3. Proposition Q, the corollary, and cheap answers

**Proposition Q: correct relative to Lemma M.** B is a groupoid, so – ×_B X preserves colimits and mapping objects over B exist. The functor sending W → B to the space of bi-inverse data for g over W is representable, and its values are empty or contractible, so M → B is a mono. A point b factors through M exactly when g_b is an equivalence. This argument is about presentable models. In the kernel it needs a former for mapping objects over B, and the note should say which reading is meant.

**The corollary: correct** in the same reading. The fibrewise (n − 1)-truncation over B commutes with base change to a point b, since b* preserves colimits and the local objects over B are tested against all W → B.

**Yes direction.** I found no cheap proof.
- FULL gives every property φ over C × C at points only, by (FULL-mark). So it does not make Hom_C(x, y) truncated over a generic W.
- SUB and the target clause see parameters only through invertibility, which does not produce fillers.
- The comparison of C with its n-truncation is an equivalence on cells over groupoids. That is (GD) again.

**No direction.** Two structures were tried.
- *The class-of-arrows model.* The prompt says that it leaves out 5 and 6. By my reading both hold there: invertibility of a cell of dimension ≥ 1 is computed in 𝒞, and the hypotheses of both items speak only of underlying cells. What I have not checked is item 3. The sentence should be corrected (F6). It is right that the model does not refute the statement.
- *A bimodule of hidden arrows.* Objects are pairs (A, M), with A in 𝒞 and M(f) a space for each arrow f of its (∞,1)-localisation, functorial under pre- and postcomposition. M is contractible at equivalences, and the canonical point c(f) of M(f), the image of the point over an identity, is a component with no loops. Then A ↦ (A, ⊤) embeds 𝒞. Hidden elements of a Gray tensor sit over (f, b) and (a, g), and are natural against the arrows of A only. For C = (D¹, M(0 → 1) = {c} ⊔ K(ℤ, n + 1)) every hom between points is ⊤ or ∅, and C is not n-truncated. A cell is invertible as soon as its underlying cell is, so I expect items 1, 2, 4, 5 and 6 to hold (argued, not checked by a second reader). It is **not** a countermodel:
  - Item 3 fails. Over the composite of a hidden arrow h : 0 → 1 with b : 1 → 2, the hidden part of a fibration over b·h is not determined by its parts over h and over b. So gluing along that pushout is not faithful.
  - C1′ fails as well: the product of two hidden arrows has a hidden diagonal that the tensor does not generate.

  So a proof has to use descent or C1′. That is worth knowing in house. If it goes into the prompt, it should first get a second reader.

## 4. Proposition D (PR 1795)

Statement: a map φ : X → Y over a pasting object S, with X and Y finite fibre products of slices S ↓ x_j, is an equivalence if it is one over every vertex.

- **D-1, a missing hypothesis.** φ must preserve cartesian arrows at every level. Otherwise φ* is not a map of cocartesian fibrations, DESC₁ does not apply (F1's restriction), and the statement is false in general: over ⟦D¹⟧ a map of cartesian fibrations that is an equivalence on both fibres can have a non-invertible comparison φ₀ u* ⇒ v* φ₁. The use at n = 1 is fine, since the diagonal preserves cartesian arrows.
- **Step 1, colimits: correct.** (q ↓ x_j) is the fibre at x_j of the free cocartesian fibration on q. The free functor is a left adjoint. By DESC, Fib(S) is the category of families on the pieces, with maps C_l × F_{l−1} → F_l. C_l × – preserves colimits, by DESC-univ over ⊤, so colimits of families are computed at each piece.
- **Step 2, D_Z(X) is cocartesian: right in orientation, CF-1 explicit, CF-hom owed.**
  - *Orientation.* With the convention of 𝒦, an arrow f → g of S ↓ x_j over a is a 2-cell f ⇒ g ∘ a. So the fibres are covariant along 2-cells of S and contravariant along arrows. An arrow of D_Z(X) over a is φ ∘ a* ⇒ φ′, which is contravariant in a, as CF-hom asks. With the other convention for the lax triangle the variance would be wrong, so the note should state the convention.
  - *CF-1.* For h : W × ⟦D¹⟧ → S, the lift is precomposition with ((w, t), f) ↦ (w, f ∘ h(w, 0 → t)). This is a map because h is pseudo in W, and the marked cotensor supplies exactly such h.
  - *CF-hom and CF-wh.* These need the same construction for the cells of S of each dimension. I see no obstruction, but it is not written.
- **Step 3, fibres: correct.** Z^{X_i} is the cartesian exponential.
- *Existence of D_Z(X)* is by the adjoint functor theorem. So this is an argument in presentable models, like Proposition Q, and gives no kernel term.
- **Consequence at n = 1: correct.** For the target variable use the free fibration on x : W → S, as a fibration over S mapping to W × S → S, and check its diagonal at the vertices. Then no gluing over W × S is needed.
- *Relation to §2.* The proof uses only that S is glued from finitely many points and objects C_l. (D2) is the first case it does not reach: it needs the objects of 1-cells of the homs, which is (BC) at k = 1.

## 5. Fixes for the prompt

- F1–F4 as in §1.
- **F5.** Replace "It holds when C is a groupoid" by: it holds when C is a groupoid, *provided D² is 3-groupoidal in the model*, which is Question 2 for D². Give the argument of §2 in place of the one with ΣP. The bullets on the groupoid core and on ∞-topoi inherit the condition. For ω-categories internal to an ∞-topos (D2) holds.
- **F6.** Correct the sentence on the class-of-arrows model.
- **F7.** Add why the question matters and the literature status.
- Question 2 becomes more useful: its case D² gives the groupoid case. Say so there.
- Leave Proposition D out until CF-hom is written.

## 6. Re-read after PR 1806: READY TO SEND

- F1–F7 are applied, and items 1–6 now agree with the spec's rules. The third clause of item 6 is the spec's source clause of the gap mark.
- *"Inverts" in item 6.* Correct: the top cell of Dⁱ ⊗ Dʲ is an (i + j)-cell, and its image in X\(Z/Y) is invertible exactly when the mixed cell is, by adjunction. The notation X\(Z/Y) was not defined. I added its universal property.
- *Question 2 at D².* The case n = 2 includes more than D² being 3-groupoidal (it also asks for fillers). Reworded.
- *The groupoid case.* It is the argument of §2, with its condition stated.
- *Literature.* I confirmed the arXiv numbers, the authors and the subjects from the abstract pages, and not from the papers. (For 1112.0040, arXiv has the title "On the Unicity of the Homotopy Theory of Higher Categories".) One more search found no statement of the question.
- *§5.3 of the note.* Lemma M and Proposition D have the corrections. One sentence there still said that the class-of-arrows model leaves out SUB's rules and the target clause; corrected as in F6. The new paragraph "Descent along the cells of the index" is outside this check.
