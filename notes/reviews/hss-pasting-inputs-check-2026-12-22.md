# Cone(Q; c), Tr_n(Q; c) and Q ⊗ D¹ meet the hypotheses of Theorem HSS, for every pasting Q

*2026-12-22, thread "Check the strict inner interchange proof", at the coordinator's request; ledger S66. Object: `conservativity-reduction.md` §9, "Input for the upstairs half", which cites `unified-engine.md` §5.3, "Consequences" after Theorem HSS. Argument level, by hand, with a script.*

## 0. Verdict

1. **The input holds, for every pasting context Q and every n.** Every hom is strong Steiner, the endpoint graph is acyclic, and the face tables are atom tables.
2. **The cited paragraph covers only two of the three shapes.** For Cone and Tr_n it rests on the researcher answer R1 Part III (`conjectures/answered/gray-catt-relative-coherence-steiner-2026-12-14.md`), the θ check and the odd-dual check. I re-derived what they give. **Q ⊗ D¹ was not covered anywhere.** R1 Part III is about cocones and their cylinders. The T23 check computes homs of Q ⊗ D, but does not prove loop-freeness. §3 supplies the proof.
3. **Theorem HSS has had an independent check** (`reviews/theorem-hss-2026-12-22.md`): pass with amendments. The checker replaced one step of the proof, and the theorem's author gave that replacement a second reading (§7 there). I did not repeat it. §5 lists what it still rests on.
4. **Limit.** The input is about unmarked shapes over pasting Q. It says nothing about Desc^μ itself, whose cells are marked and whose boundary is identified (§4).

## 1. One lemma for all three shapes

Let Δ be a finite L-context with an acyclic endpoint graph. For a hom (a, b), let K(a, b) be its word complex: words of declared variables from a to b, with the Leibniz differential.

**Lemma W.** Suppose that
- (i) for every declared variable x : a → b, the face table of x is the atom table of the one-letter word x in K(a, b);
- (ii) every K(a, b) is strongly loop-free.

Then every K(a, b) is a finite strong Steiner complex, and every word's table is its atom table. So Δ meets the hypotheses of Theorem HSS.

*Proof.* The Gray product K(a, v) ⊗ K(v, b) → K(a, b) is injective on bases, and its image is closed under faces. The atom of a tensor of basis elements is the tensor of the atoms (Steiner, Ara–Maltsiniotis). So by induction on length, the atom table of a word is the tensor of the tables of its letters. That is the word's actual table in 𝔉(Δ). Its two ends are the products of the ends of its letters, each a single point, so the complex is unital. ∎

So for each shape there are three things to check: the endpoint graph, (i) and (ii).

**Lemma F (checking (i)).** Let x have declared faces x⁻, x⁺ that are parallel cells of νK, with top rows (dx)^- and (dx)^+. If, below the top row, the rows of x⁻ or of x⁺ are those of the atom ⟨x⟩, then x's table is the atom table. *Proof.* Parallel cells have the same lower rows. ∎

## 2. Cone(Q; c) and Tr_n(Q; c)

Write Q = ΣΘ₁ ∨ … ∨ ΣΘ_m with vertices a₀, …, a_m, and T_i for the complex of Θ_i.

**Endpoint graph.** c → a_i and a_{i−1} → a_i only. It is acyclic. The homs (a_i, a_j) are T_{i+1} ⊗ … ⊗ T_j, which is strong Steiner because Ara–Maltsiniotis's Prop. A.3 gives closure under ⊗.

**Loop-freeness.** This is R1 Part III §2, in cocone form. I re-derived its gluing lemma.
- H_i = C(T_{i+1}) ⊔ (T_{i+1} ⊗ H_{i+1}). Send θ ⊗ z and q_θ to θ, and the apex q to a new least element.
- The faces that come from dθ have sign +, so along each incidence edge the value goes up or stays the same.
- Over a fixed θ there are the vectors θ ⊗ z, ordered as H_{i+1} or as its reverse, and the one vector q_θ. That vector meets the others in one edge only. So there is no cycle.
- Tensoring with the parameter (λDⁿ)° keeps strong Steinerness, by the same Prop. A.3.

The cone side follows by the odd dual, which was checked separately (`unified-engine.md` §5.3, odd-dual check). The dual reverses an order or keeps it, so it preserves loop-freeness and unitality.

**Face tables, Cone.** Apply Lemma F to the printed type of spec §5.4.1, p_t : p_{τt} → p_{σt} ∗ ( … ∗ (p_x ∗₀ t)).
- The two sides are parallel (`specified-cones.md` Lemma 2.2).
- The top rows are p_{τt} and p_{σt} + p_x ⊗ t, the two parts of dp_t.
- The source is a single generator. By induction its table is the atom of p_{τt}. The lower rows of ⟨p_t⟩ on the source side come from its row p_{τt} by the same recursion. So they agree.

This holds in every dimension. No word with two factors of positive degree occurs, so R1's "mixed corrections" are absent at n = 0.

**Face tables, Tr_n.** In two-tier L, the types of Tr_n(Q; c) are *chosen* with the canonical 𝔉-images (`unified-engine.md` §5.3, "Definition of coTr_n(Γ; c) in two-tier L", and its odd dual). So (i) holds by definition. The choice is not circular. The variables before a given one form a face-closed subcomplex, which satisfies Lemma W, so Theorem HSS and FULL apply to it and supply the terms.

A definition of Tr_n with other templates would have to be checked again. Equal strict images are not enough, because mixed words vanish in the strict quotient.

## 3. Q ⊗ D¹

Objects (a_i, 0) and (a_i, 1). Declared cells are two copies of Q, the edges e_i : (a_i, 0) → (a_i, 1), and x ⊗ e : (a_{i−1}, 0) → (a_i, 1) for each cell x of ΣΘ_i of positive dimension.

**Endpoint graph.** Every declared cell keeps or raises both coordinates and raises at least one. It is acyclic.

**Homs.** Between two objects with the same second coordinate, the hom is a tensor of T's. From second coordinate 1 to 0 it is empty. Let L_m be the hom from (a₀, 0) to (a_m, 1). Its words are
- θ₁ … θ_i · e_i · θ_{i+1} … θ_m, with the first i letters in copy 0 and the rest in copy 1;
- θ₁ … θ_{i−1} · (θ_i ⊗ e) · θ_{i+1} … θ_m, likewise.

In hom degrees |e_i| = 0 and |θ ⊗ e| = |θ| + 1, with

  d(θ ⊗ e) = dθ ⊗ e + (−1)^{|θ|} (θ⁰ · e_i − e_{i−1} · θ¹).

So **no word has a factor of positive degree in the D¹ direction**, and the mixed words that complicate Q ⊗ Dⁿ for n ≥ 2 do not occur.

**Proposition 1.** L_m is strongly loop-free, for every m.

*Proof.* Induction on m. L₀ is a point. For m ≥ 1, send each word to its letter θ₁ in T₁, which every word has: as θ₁⁰, as θ₁ ⊗ e, or as θ₁¹ after e₀. Faces that change θ₁ come from dθ₁ with sign +, since the letters before it have degree 0. So the value in T₁ goes up along such an edge, and it is constant along all the others. A cycle therefore lies over a single θ₁. There the words fall into three groups:
- A: θ₁⁰ · w, with w in L_{m−1};
- B: (θ₁ ⊗ e) · t, with t in T₂ ⊗ … ⊗ T_m;
- C: e₀ · θ₁¹ · t, with t as in B.

Inside a group, the relation is that of L_{m−1} or of T₂ ⊗ … ⊗ T_m, or its reverse, so it has no cycle. Edges between groups come only from the two end faces of θ₁ ⊗ e. They join B to A and B to C with opposite signs, and the signs depend only on |θ₁|. So all such edges go along A, B, C, or all go along C, B, A. Hence there is no cycle. ∎

**Face tables.** The hom that contains θ ⊗ e is T_i ⊗ I, with I an interval. Its atoms are the tensors ⟨x⟩ ⊗ ⟨e⟩. Take the printed type of spec §5.3.1, x ⊗ e : (s ⊗ e) ; L(x_ε) ⇒ R(x_ε′) ; (t ⊗ e), for x : s → t.
- The top rows are s ⊗ e + x_ε and x_ε′ + t ⊗ e, the two parts of the differential.
- Below them, the source rows of the first composite are those of its first factor s ⊗ e, and its target rows are those of its last factor. By induction these are atom rows of s ⊗ e and of t ⊗ e. The atom ⟨x⟩ ⊗ ⟨e⟩ has the same rows, because the lower rows of ⟨x⟩ are those of s on the source side and those of t on the target side.

So (i) holds, and Lemma W applies. **Q ⊗ D¹ meets the hypotheses for every pasting Q.**

## 4. What this does not cover

- **Desc^μ.** Its shape starts from Q ⊗ D¹, but marks the transversal cells `inv`, substitutes γ at one end, and identifies part of the boundary. `conservativity-reduction.md` §9, in the (MIX) attempt, says of the datum "with one boundary identification over ∂D^d ⊗ D¹" that these are "Gray tensors of strong Steiner complexes, hence strong Steiner". That covers the shape before the identification only. The identified and marked shape needs its own argument. Desc^μ is already listed as open there.
- **Non-pasting index contexts.** Cones over contexts with loops do not meet the hypotheses. The (G) argument does not use them there.
- **Q ⊗ Dⁿ for n ≥ 2.** Not needed for (G), and not checked.
- **A remark on the T23 check** (`reviews/t23-hom-identity-2026-12-22.md` §2). It says that *every* presentation of Q ⊗ Dⁿ with the right strict images has the canonical tables, because an extra common term z in the faces satisfies dz = 0. I do not see why dz = 0. A mixed cell z has a differential whose strict image is 0 without dz being 0, so z could come back in the lower rows. I have no counterexample. B23 does not need the claim, since 𝒞_III is defined with prescribed 𝔉-images. For n = 1 there are no mixed words, and §3 is a direct proof.

## 5. What Theorem HSS rests on

| Input | Status |
|---|---|
| The proof of the theorem | independent check, pass with amendments. The new Step 1 was read by the theorem's author, who did not write it (`reviews/theorem-hss-2026-12-22.md`) |
| (3.1), (5.2), D3, D4, D6 of the round-5 answer on mixed cells | independently reviewed (same review §3, `conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md`) |
| Relative coherence for strong Steiner contexts in CaTT (SSC) | proved, with a second check. It relies on Campion's §4 (spec §5.1, status) |
| R1 Part III, the canonical homs | its verification re-ran the scripts. Its proof is re-derived in §2 above |
| Formalization | none |

So the result for (G) is at argument level, like the theorem. No hypothesis is left unchecked for Cone and Tr_n.

## 6. Machine check

`tools/hss_pasting_inputs.py` runs over all 197 pasting contexts with at most 6 generating edges in their tree: 57 of dimension 2, 81 of dimension 3, and up to dimension 6. Tr₃ is run on the 65 contexts with at most 5 edges. On every hom it checks that the incidence relation is acyclic, that atoms are unital, and that each word's table, the tensor of its letters' atom tables, equals its atom table.

| Shape | homs | words | printed types checked |
|---|---|---|---|
| Cone | 1,429 | 12,151 | 1,728 |
| Tr₁ | 1,429 | 28,769 | chosen by definition |
| Tr₂ | 1,429 | 45,387 | chosen by definition |
| Tr₃ | 428 | 13,912 | chosen by definition |
| Q ⊗ D¹ | 3,037 | 25,885 | 1,728 |

There were no failures. For Cone and Q ⊗ D¹ the printed formulas of spec §§5.4.1 and 5.3.1 are evaluated with composition of tables, which also checks that their composites are defined and their faces parallel.

Controls:
- the cylinder formula without the alternation of ends is rejected each time (573 cells);
- a generator attached between whiskered faces, for which d² = 0 holds, fails the table test.

## 7. Open items

| Item | Owner |
|---|---|
| A reading of §3, the new part | to be assigned by the coordinator |
| The identified and marked shape of Desc^μ (§4) | "Settle what the surface may identify" (owner of S66), with (G) for Desc^μ |
| Justify or drop the claim dz = 0 in the T23 check §2 | **Done 2026-12-22: dropped** by its author; §2 there is rewritten |
