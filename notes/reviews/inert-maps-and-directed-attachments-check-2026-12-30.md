# Review of `inert-maps-and-directed-attachments.md` (S197)

Reviewer: the thread "Review new images, groupoids and limits", 2026-12-30. Read: §§1 to 5 in the version of PR 4651, with Proposition 6 and Theorem 7, and then §4.3 with Lemma 8, Proposition 9 and Theorem 10 (PR 4656) and the draft question on exponentiable functors. Argument level: nothing was formalized or run.

**Verdict on §4.3 and the question (§§5, 6 below).** Lemma 8 and Proposition 9 hold. The proof of Theorem 10 in the kernel has a gap for k ≥ 3 (J-1); its statement is true in the model, by Theorem 4. The question is **not ready to send**: its first part is already answered in a paper that it cites. *(Both changed with PR 4666; see §7.)*

**Verdict on the rest: Theorems 1 to 5 and 7 and Proposition 6 hold. I found no false theorem.** Two proofs need a repair before they are complete: one step of the lemma on composites (I-1), and the construction in Proposition 6 (I-2, I-3). One remark after Theorem 3 is false as stated (I-4). No step rests on arXiv:2612.47110.

## 1. Findings

**I-1. The lemma on composites uses a splitting that is not proved or cited** (§1). "P is composite. Then P = P₁ ⊔_Q P₂" says two things: that the total cell splits, and that P is the *pushout* of the two parts over their common boundary.
- If P₁ and P₂ share exactly the cells of Q, the pushout follows by attaching atoms on both sides (`strict-equals-weak-steiner.md` Theorem A and its Remark). That they share no other cell is not shown. Statements of this kind are where the theories of pasting diagrams had errors, so it needs a source or a proof.
- "Loop-free" should be "strongly loop-free" (with a unital basis). Steiner's result that the class is closed under ⊗ is for that one (arXiv:math/0403237, Example 3.10), and so is Campion's site (arXiv:2311.00205, Example 3.2).
- *A route without the general lemma.* The proof only uses D¹ ⊗ Dᵏ and D¹ ⊗ (Dᵏ ⊔ Dᵏ). Loubaton's formula writes [C,1] ⊗ [1] as the colimit of [1] ∨ [C,1] ← [C ⊗ {0},1] → [C ⊗ [1],1] ← [C ⊗ {1},1] → [C,1] ∨ [1] (arXiv:2406.05425, Prop. 2.3.1.10). The class 𝓛 is closed under suspension, since suspension permutes the generators.
  1. For a generator s = Σt, the map s ⊗ [1] is a colimit of [1] ∨ Σt, Σ(t ⊗ [1]) and Σt ∨ [1], so it is in 𝓛 by induction.
  2. For D¹ → D⁰ it is a colimit of collapses.
  3. The composite cell Dᵏ⁺¹ → Dᵏ ⊗ [1] is Σ of the one below, followed by a pushout of two maps ∇. So it is in 𝓛 by induction.
  4. For ∇₀ₖ, use the cancellation of the note. The composite cell of (Dᵏ ⊔ Dᵏ) ⊗ [1], glued along a point, is one composition along dimension 1 of two whiskered cells. I checked this for k = 1 and only sketched it for larger k.

  The factor D¹ is on the other side here. The dualities exchange the sides and permute the generators.

**I-2. Proposition 6 does not say what 𝒟 is** (§4.1). "The object of families over Aᵒᵖ" reads as a universe, and the kernel has none. A small one is enough, and our notes have it.
- Take the category of fibres of the family x ↦ ∫(Hom_A(–, x) ⊔ ⊤) over Core(A), together with A itself (`directed-classifier.md` Theorem 1). Take its slice over A, as in Theorem C of `segal-families-by-modules.md`.
- Choose the arrows that preserve cartesian lifts and the summand ⊤ (`objects-from-homs.md` Theorem A). Preserving the summand is a property, because the maps from ⊤ to the summand ⊤ are one point.
- The map κ_W then comes from Theorem 2 of `directed-classifier.md`, which holds over any base W. Its condition holds: the fibre at y is Hom_{W⁰}(–, y) ⊔ ⊤, and every object of W is in W⁰.

**I-3. Z(u) is not the pushforward of families** (§4.1). The pushforward u_! of the constant family ⊤ is not ⊤ in general. Over a′ it is the classifying space of the arrows from a′ to objects u(a). *Example:* for u : ∅ → ⊤ it is ∅. So u_!(Hom_A(–, x) ⊔ ⊤) is Hom_{A′}(–, u x) ⊔ u_!⊤. The right map is the pushforward of *pointed* families: u_! followed by the pushout along u_!⊤ → ⊤. This is left adjoint to restriction on pointed families, and it gives Hom_{A′}(–, u x) ⊔ ⊤. Steps 2 and 3 hold with it.

**I-4. "The unlabelled arrow entries can be ignored" is false for a general signature** (§3). Theorem 3 is about arrows attached *last*. *Counterexample:* one point x with arrows f, g, h : x → x and entries f ; g ≡ 1 and h ; f ≡ 1. The result is S¹, whose core has ℤ many loops. The arrow entries cannot be dropped, because the entries of type ≡ mention them. The last sentence of that paragraph, that a new invertible cell needs an entry of type ≡, is right. The example with ℤ many objects is right too.

**Small points (I-5).**
- *Theorem 4 step 3.* Degrees add for composition along dimensions below k. Along dimension k or above, the two cells have the same degree. The conclusion does not change.
- *Theorem 4, Corollary.* "Attaching cells above dimension j changes no j-cell" is Theorem 4 at the higher k: every cell below k has degree 0. Say so.
- *Theorem 5.* S has to contain the boundaries of its cells, as Theorem A_k needs. If the source of an entry is not a groupoid, "the cells of every entry" includes the cells over the higher cells of the source.
- *Proposition 6 step 3.* The comparison is a map of families over W. That is why it is invertible when it is so at each point. For a lax transformation it would not follow.
- *Theorem 7 step 1, and Theorem 10.* (DESC) is stated for gluing along an arrow or an invertible cell. The case of a k-cell needs a line. Dᵏ is the lax pushout of ⊤ ← Dᵏ⁻¹ → ⊤. So by (DESC) at → a fibration over it is two objects X₀, X₁ and an arbitrary map Dᵏ⁻¹ × X₀ → Dᵏ⁻¹ × X₁ over Dᵏ⁻¹, that is, a map X₀ × Dᵏ⁻¹ → X₁. The product is ×, as the proofs use.

## 2. What I tried, and why it holds

**Theorem 1.**
- *Conduché gives the entries.* The two facts about composite cells hold in chain complexes: D¹ ⊗ ∇ sends the top cell e ⊗ d to e ⊗ (d₁ + d₂), which is the total cell, and D¹ ⊗ (collapse) sends it to an identity. Cancellation then applies.
- *The entries give Conduché.* The set of generators is closed under D¹ ⊗ – up to colimits, because Dᵐ ⊗ – preserves colimits. In step 3, collapsing the parts over 0, 2 and then 1 gives ∇₀ₖ and not another map, by the same count of top cells.

**Theorem 2, step 2.** This was named as the first place to attack. It holds.
- *Yoneda with a parameter.* T(b p) is a pullback of a cotensor along a constant map, so the free fibration on a constant map H → B is the cartesian product H × T(b p), for any object H. So maps of fibrations H_n(a p) × T(b p) → F_B are maps H_n(a p) → F_B(b p), with all their cells.
- *The square.* (DESC-maps) at → asks for one cell of type ≡ between two maps out of P ×_a E_B. Since E_B is a coproduct, this is one equation for each n, and it fixes h_{n+1} and nothing else.
- *All n at once.* The families (h_n) with their equations form a contractible object by induction on ℕ, because each h_{n+1} together with its cell is contractible over h_n.
- P must be a groupoid here. The theorem says so.

**Theorem 3.** Monic on cores by the summand H₀, and surjective by (img). Both steps hold.

**Theorem 4.** I checked that ⊤ → 𝔹ᵏℕ is orthogonal to both kinds of generators in every dimension, also above k. A cell above k that contains some e ⊗ top has a k-dimensional source of positive degree, by the same orthogonality. So the part of degree 0 is Dᵐ ⊗ ∂Dᵏ.

**Theorem 5.** q is monic because an invertible arrow is a transported identity, so S contains it. Then r ; q ≡ 1 makes q invertible.

**Proposition 6.**
- *In the model* the right adjoint exists, because ⊤ → 𝔹Bool is discrete Conduché, and Z(A) is it: over the arrow 1 its arrows are the maps from two points to A.
- *κ of Z(A) is the identity.* Hom_{Z(A)}(x, y) is y(x) by the Yoneda lemma, naturally in both. Its part of degree 1 is already ⊤, so the collapse does nothing.
- *Maps over 𝔹Bool* have no extra data: 0 is the only invertible degree, so maps W → 𝔹Bool form a set.
- *Z_B(T) is a fibration.* Precomposition with a lift of degree 0 is the comparison of T on the part of degree 0, and the identity comparison of B on the part of degree 1.

**Theorem 7.**
- *Step 2.* W = Z_B(F)(a p) × ⟦D¹⟧ gets the degree "deg z or deg t". Its part of degree 0 is the two ends. So α_p exists, is unique, and has the right ends, because Z(f_!) is the transport of Z_B(F). The product is × and not ⊗, since a fibration over an arrow is a mapping cylinder for ×.
- *The map E → 𝔹Bool.* It needs a transformation from the identity of 𝔹Bool to itself with component 1. It is natural because "or" is commutative.
- *Step 5.* Both maps keep α, because cells between maps out of W are fixed by their two ends. This is the step that makes the inclusion monic, and I found no gap in it.

## 3. The outside results

| Used for | Source | Independent of 2612.47110, and says what is needed? |
|---|---|---|
| Discrete Conduché maps; pullback along them preserves colimits | Loubaton, arXiv:2406.05425, Def. 2.2.2.2 and Thm 2.2.2.10 | Yes. I read the statements and the proof of Lemma 2.2.2.3, which is a composite lemma for shapes in Θ |
| Discs are retracts of cubes | Campion, arXiv:2209.09376, (4.4). The note cites no source and should | Yes |
| The formula for [C,1] ⊗ [1], in the repair of I-1 | Loubaton, arXiv:2406.05425, Prop. 2.3.1.10 | Yes |
| ⊗ and the strict free object on a diagram | our `strict-equals-weak-steiner.md` and `gray-tensor-and-localisations.md`, which repair Campion; Steiner, arXiv:math/0403237 | Yes, for strongly loop-free diagrams (I-1). The first note takes the outline of its Theorem A from 2612.47110 and proves it. Its own second reading is still open, and Theorem 1 depends on it |
| P₁ and P₂ meet only in Q | none cited | **Missing** (I-1) |

I read the statements used and not every proof behind them.

## 4. Standard 14, and S196

No rule is proposed, and none is needed. I agree that inert maps are a definition.

## 5. §4.3: partial maps in every dimension, and directed k-cells

**Lemma 8 holds.** In (b), the adjoint along the first map gives an object over T, so the second needs objects over T as targets, and not only constant ones. This follows from the constant case by a pullback, as for Z_B(T) in §4.1. The note should say so.

**Proposition 9 holds, for either convention of ⊗.** This was named as the first place to attack.
- *The signs.* Step 3 uses the cylinder D¹ ⊗ σ. The kernel's comma uses σ ⊗ ⟦D¹⟧, and there ∂(σ ⊗ e) = ∂σ ⊗ e + (−1)ʲ(σ ⊗ 1 − σ ⊗ 0). So the direction changes with the parity of j, and "in every dimension" is false for the kernel's own comma. "The two choices of T are exchanged" is not accurate either: they are exchanged for one parity only.
- *Why it does not matter.* In every convention, γ stands beside m or beside m′, and the two choices of T put it on opposite sides of the (j + 1)-cell. So exactly one choice puts γ on the smaller side. There the relation is "m or γ ≤ m′" or "m′ or γ ≤ m". Then δ is a functor to I_{j−1}^±, and degree 0 at both ends forces γ = 0. For M_j either choice works. I suggest this argument in place of the table.
- *The other steps.* I_{j−1}^± is locally a poset, so δ needs only that the cells exist. The part of T of degree 0 is ⊤ in every dimension, also at the (j + 1)-cells. The map ⊤ → T is the identity arrow.
- For j = 1 this is a second construction of Z(A), independent of 𝒟 and so of I-2 and I-3.

**J-1. Theorem 10 needs that Z_B(T) → B is a fibration, and for k ≥ 3 nothing shows it.** Initiality of E is among fibrations over B, so steps 2, 3 and 5 all use it. For j = 1 the note reads it off from the homs of Z(A) (§4.1). For j ≥ 2 the object comes from Proposition 9, whose homs are not computed, and "repeat the proof of Theorem 7" does not cover this.
- *What is needed.* The transport is clear. Its lift is a map Q ⊗ ⟦D¹⟧ → Z_B(T) of constant degree along ⟦D¹⟧. To define it one needs (Q ⊗ ⟦D¹⟧)⁰ ≃ Q⁰ ⊗ ⟦D¹⟧, for degrees that come from Q. The same statement in terms of targets is

      Z([⟦D¹⟧, A])  ≃  [⟦D¹⟧, Z(A)] ×_{[⟦D¹⟧, M_j]} M_j.

- *It is true in the model.* Both sides preserve colimits in Q, by Loubaton's theorem. For Q a disc, a cell of Dᵐ ⊗ D¹ has degree 0 iff it uses no σ ⊗ e with σ of positive degree.
- *In the kernel* this proof is not available, since an object is not given as a colimit of discs. Two ways to try: the homs, Hom_{Z_j(A)}(x, x′) ≃ Z_{j−1}(Hom_A(x, x′)), by induction on j; or following the lift through the two steps of Proposition 9.

**J-2. That the kernel can form M_j and I_j^± for j ≥ 2 is not shown.** "Finitely many equations" is right for j = 1. For j ≥ 2, 𝔹ʲBool is an object with one point and hom 𝔹ʲ⁻¹Bool, and its composition has to be given with all coherence. Theorem C of `segal-families-by-modules.md` gives it from a family over Δ with fibres (𝔹ʲ⁻¹Bool)ⁿ. The maps between these fibres that occur form sets, because 0 is the only invertible degree. So I expect that the family can be formed from a functor between 1-categories, but it has to be written down.

**The rest of Theorem 10.**
- *Degrees.* E → M_{k−1} needs a (k − 1)-cell from the identity of M_{k−1} to itself with value 1. It is "or", as a map M_{k−1} × M_{k−1} → M_{k−1}, which exists because "or" is commutative.
- *The part of degree 0* of E(a p) × ⟦Dᵏ⁻¹⟧ is E⁰(a p) × ⟦∂Dᵏ⁻¹⟧, because "x or y is 0" holds only if both are. There α_p is given by the ends of the attached cell.
- Given J-1 and J-2, the steps of Theorem 7 go through as the note says.

*For S196.* So (a) is not finished for k ≥ 3. The hom formula in J-1 is the same statement that the first version of the note asked for.

## 6. The question `exponentiable-functors-higher-cells.md`

**Not ready to send.** The text is self-contained and free of project context, and it asks for the general theorem. But part of it is already answered.

- **Q-1. "Is the last condition above sufficient?" is answered: yes.** Gepner and Heine, arXiv:2608.02592, Proposition 4.7.6: p is exponentiable iff for every θ in Θ and every θ → B, base change along p preserves the standard decomposition of θ into discs. The draft cites this paper, for another theorem. The doubt in §4.4 of the note, about completeness in positive dimensions, is settled by Loubaton's Proposition 2.2.2.9, which holds for *any* functor p. With his Corollary 2.1.3.4 it gives a second proof.
- **What is left of question 1.** (i) Is it enough to ask the condition for sums of two discs? (ii) The form by contractible spaces of factorisations. I found neither in the literature. Lead with (ii), for all dimensions, and list Proposition 4.7.6 under "What is known".
- **Question 2 is open** as far as I found. It is general, with the discrete Conduché case only as a fallback, as our rules ask.
- **Q-2. A citation.** For fibrations, the statement in Gepner and Heine that is meant is Theorem 4.7.3 (every cocartesian fibration is exponentiable). Theorem 1.8.11 says that a functor is a cocartesian fibration iff it is exponentiable and locally cocartesian. Both are true. For Loubaton, name Theorem 3.2.3.15.
- *The other statements under "What is known" are right.* I checked the (∞,1) criterion, the example {0 < 2} → [2] and that it is U → U ↓ B for the identity of D¹, closure under composition and pullback, and necessity of the condition on globular sums.
- *Literature searched on 2026-12-30:* exponentiable functors for (∞,2)-, (∞,n)- and (∞,ω)-categories, and for strict 2-categories. Near results that do not answer it: Blom, Loubaton and Ruit (arXiv:2603.29815, algebraic patterns), and Fujii and Lack (arXiv:2612.27887, generalized multicategories, read in the abstract and introduction only).

## 7. The new proofs of PR 4666

Read on the same day: Lemma S′, Lemma 11, the new Theorem 10 and the new text of the question.

**Verdict: Lemma S′, Lemma 11 and Theorem 10 hold, given Proposition 9. J-1 and J-2 are closed. One construction inside Proposition 9 is still to be written for the kernel (K-1).**

**Lemma S′ holds.** I followed the gluing in step 3 by objects. ΣC ⊗ Λ has the objects (s, i) and (t, i) for i = 0, 1, 2.
- After a. the middle copy M runs from (s, 0) to (t, 2). Step b. writes it as g · e with g ending at (t, 1). Step c. writes it as f · h with h starting at (s, 1). Step d. gives w from (s, 1) to (t, 1).
- The result is the two halves, the first followed by the last edge and the second preceded by the first edge, glued along [1] ∨ w ∨ [1]. This is ([1] ∨ w) ⊔_w (w ∨ [1]), so the gluing is that of the two copies of (*) along w.
- In b. and c. the outer end is already whiskered by the edge in question, as the relative form of step 2 needs. The cancellation in d. is right.

**Lemma 11 holds.** "Or" makes 1 a commutative monoid object of Mat, and the Segal maps are projections, so they are matrices. Theorem F applies: Matᵒᵖ is an (∞,1)-category, the vertices are ⊤, and a family that is cartesian over the product has commuting transports. 0 is the only invertible degree, so the point of A₁(n) has no new loops.
- *Wording.* The induction should be on a family that is cartesian over Matᵒᵖ, and not on a functor Mat → B. Then the step pulls it back along Matᵒᵖ × Δ → Matᵒᵖ, and no passage from covariant to contravariant families is needed. The base case can be written in that form.

**Theorem 10 holds.** Maps out of C⁰ are computed by the adjoint, and the four equivalences are right.
- (Dᵏ)⁰ = ∂Dᵏ by induction on homs, with the formula for the homs of a suspension.
- The attachment is along P × ∂Dᵏ for a groupoid P, so × and ⊗ agree.
- That every point of C is a point of B needs no (img): every point has degree 0, so it lies in C⁰ ≃ B.

**K-1. The map δ : T → I_{j−1}^± in Proposition 9 has to be constructed, for j ≥ 2.** The note says that I_{j−1}^± is locally a poset, "so nothing more is needed", and §5 above said the same. That is enough in the model, where T and I_{j−1}^± are strict and have no non-identity invertible cells. In the kernel T is a comma object with one point, and a map out of it has to be given with its action on composites. That is the same kind of question as J-2, and I missed it in the first reading.
- *A way to do it.* For j = 1, T has two objects and decidable homs, and δ is a map of finite posets. For the step, the hom of T_{j+1} at its point is one of the two commas for M_j or I_j. Do this for all powers at once, as families over Mat. Then δ_{j+1} is 𝔹δ_j, by the last sentence of Theorem F (maps of Segal families are maps of the objects).
- *What to check:* that the composition on the hom of T_{j+1} is "or" on T_j, naturally in Mat.

So S196(a) has one step left for k ≥ 2 by this route. For k = 1 and k = 2, Theorems 3 and 7 do not use it. The model statement is Theorem 4.

**The question is ready to send.** The statements under "What is known" are right. I read Proposition 4.7.6 and Theorem 4.7.3 of arXiv:2608.02592 in the paper, and they say what the text says. Question 1 now asks for the general form and is not answered by a source I found. I changed one thing: "Loubaton, same paper" stood after Gepner and Heine, and now has its number.

## 8. Lemma 12 (PR 4675)

**Verdict: holds. K-1 is closed.** So Proposition 9 and Theorem 10 are read at argument level, with the kernel constructions written out. Nothing is formalized or run.

- *Step 1.* An arrow of T₁(n) is a γ with one relation, and its homs are posets. So a map to A₀^ε(n) is a map on points with a property. Exactly one side puts γ on the smaller side. At m = m′ = 0 this gives γ = 0.
- *Step 2, the conditions.* The vertex of T_{j+1}(n) is the identity arrow of the point, since A_j(n) has only the point 𝟎. So for a simplex of the nerve, each {i} ⊗ W ⊗ D¹ → A_{j+1}(n) is constant. This is the vertex condition of N(A_{j+1}(n))_m at the parameter W ⊗ D¹. The condition at the end 0 of D¹ is that W → N(A_{j+1}(n))_m is the degenerate simplex, which is 𝟎 of A_j(n·m). Both sides are limits of the same diagram, so the cells of type ≡ in these conditions agree too. The bracketing needs [m] and D¹ on opposite sides of W, and they are.
- *Step 2, the nerve on the left.* Theorems C to F may be used for it. The sheet is closed under the mirror, which exchanges the two sides of ⊗: "what is derived for one side holds for the other, by the mirrored derivation" (`spec/kernel-summary.md` §7, *Side*; `kernel-soundness.md` S.6). This depends on (effective) being stated for both sides, which it is since S125-G; §2 of `descent-four-variances.md` is from before that. The mirror carries families at ◁ to families at ▷. The bases here are Δ and Matᵒᵖ × Δ, which have no directed 2-cells, and over such a base the two kinds of family are the same (`descent-four-variances.md` §1). Fun is taken for ×, which the exchange does not change. The note should give this reason, since "by the exchange of the two sides" alone would leave families at the other side.
- *No parity.* This is why the side can be chosen once: the hom is formed with D¹ on the left of W, and the comma with D¹ on the right.
- *Step 3.* T_{j+1}(n) has one point up to ≡, so with its vertex it is one of the objects that Theorem F treats. The map δ_j on the pulled back families preserves both transports.
- *Step 4.* The pullback has one point, because 𝟎 has no loops in A_j^ε(n) but the trivial one. Its hom is the part of degree 0 of T_j(n).

