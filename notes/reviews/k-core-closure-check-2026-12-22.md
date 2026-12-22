# Independent check of `k-core-closure.md`

*2026-12-22, ledger S64(c⁗)(ix). By "Verify the repaired inner interchange proof". Argument level, by hand, plus a small count (`tools/researcher-checks/k-core-closure-check-2026-12-22/check.py`).*

## Verdict

**(K2′) is false as stated, so the note proves the theorem only for k = 1.** The localisation of §4.3 does not give Hom_S, already at A = B = C = ⊤. The other steps are right or have small fixes.

**A different argument proves k = 2 and needs no word object** (§3 below, sketch, needs its own check). It glues the target of ĥ, not the homs of S. For k ≥ 3 it reduces the theorem to one lemma, (REL), which is not proved.

| Question | Answer |
|---|---|
| 1. Coherent quotient for kind 1 | No. The arrows of kinds 1 and 2 do not exist in G_A. If they are added, the quotient has extra loops |
| 2. Internal induction in step 4 | The signature is legal and the form of the induction is right. What it proves is false, because of 1 |
| 3. Cells of the comma in §5(i) | The base claim is false as written. It is right relative to the end map, and that is enough |
| 4. Immediate with SUB's tail | Yes, and not circular in the kernel |
| 5. What is left for the k-cores | The comparisons need their own proof for k ≥ 2 |

## 1. The quotient (§§4.3–4.4)

**The arrows of kinds 1 and 2 do not exist.** (LOC-fib) takes w : W → [⟦D¹⟧, G]^♮, so it inverts arrows that G already has. Wd has no cell constructor, so its arrows come from cells of A, B and C. Send A, B and C to ⊤. This gives a map from Wd to the discrete object of word shapes (how many appends in each block, how many crossings). So an arrow of Wd never changes the shape. Kind 1 removes an append, and kind 2 removes a crossing. Neither is an arrow of G_A.

**Counterexample.** A = B = C = ⊤, so S = ⊤ and Hom_S(s, s) = ⊤.
- G_A is an infinite discrete object, and E_A = G_A.
- So E_A is not ⊤. The first example of the note's §6 fails for the same reason: (f, g) and (f, 1_y, 1_y, g) stay different points.

**Adding the arrows does not repair it.** Suppose kinds 1 and 2 are cell constructors, or the family is glued on. In the counterexample the quotient is a graph, with a vertex for each word and an edge for each generator. It is ⊤ only if it is a tree. The script counts, for words of size ≤ 7 ending in A:

| Generators act | Components | Independent loops |
|---|---|---|
| at the end of a word only | 32 | 0 |
| at any place | 1 | 362 |

- All generators shorten a word, so the words of bounded size span a full subgraph, and these loops are loops of the whole quotient.
- Loops come from the two merging paths of a triple, and from merges at separate places. Closing W under composition adds composites of the edges, and no 2-cells between them.
- So the answer to the note's §7 item 1 is no. A repair on these lines needs cells of every dimension.

**Kind 3 is fine.** The arrow (…, φ, ι_Bγ ; ψ) → (…, φ ; ι_Aγ, ψ) does exist, over γ, in the comma. It goes from c to c′, so its direction is the opposite of the one written. Inverting it is the usual colimit over C.

**The transition over C** (§4.4) uses kind 2 for its inverse, so it is not an equivalence either.

## 2. The other steps

**The induction in step 4.** No operation is marked inv, and the sources are finite limits. So the rule on inv operations with sources built from the sorts is not touched. The induction would be a map from the initial model into Full(Wd; w. c(w) inv), with c(w) the comparison cell at w. That form is legal. Its crossing case uses the transition over C, which fails by §1.

**§5(i), the base.** "Wd_A → Hom_Z(h s, h e(–)) passes H_{k−1}" is false as written, because the end moves.
- Take k = 2, A = Z = ⟦D¹⟧ with arrow f, B = C = ∅, h = 1 and s = 0. The arrow 1₀ → f of [⟦D¹⟧, A] gives an arrow of Wd_A over f, and f is not invertible in Z.
- The right claim is relative to e. A cell of Wd_A at a level j ≥ k − 1 has a filler at level j + 1 ≥ k, and h inverts the filler. The cells of the ends c_i and e are not claimed to be inverted.
- That is enough. In G_{A,a} the end e(w) is joined to the fixed a by an arrow of A. The filler of that triangle is a cell of A at a level ≥ k, so h inverts it. The image in M_a is a composite of inverted fillers.

**§5(ii).** W_{A,a} is a family, not a sub-object of pairs. This does not matter: if G_{A,a} → M_a passes H_{k−1}, so does its composite with any map into G_{A,a}.

**(K1).** It quantifies over every s : U → S, and the note fixes s : U → A. Points of S have to be covered too. §3 below does this with FULL.

**§2, k = 1.** Correct.

**The remark on SUB's tail is right.** Spec §6.9 has Sub(Z; [], …, []; inv) as a primitive.
- SUB-uni's tail premise is H_k, so each leg factors.
- (SUB-cons) holds at every profile, so it joins the two composites from C.
- The pushout gives S → Sub(Z; …), and (SUB-tail) with ε gives H_k(h).
- No step uses the theorem. So **the kernel as it stands has the theorem**, and only the aim of dropping SUB's tail needs more.

## 3. A proof for k = 2 without words [sketch]

> **Checked 2026-12-22 (`k-core-closure-k2-check-and-rel-2026-12-22.md`): correct, with a fix in step 4** (the body of the FULL must be formed with a pullback). What closure needs of (REL) is reduced there to the absolute (k − 1)-core.

Let h pass H₂ on A, B and C. Let s : U → S be any map with U grpd_1. Write Λ := h*L_Z(h s), the cocartesian fibration over S with fibre Hom_Z(h s, h x).

1. *The pieces.* Let K_A := h s ↓^♮ h_A be the marked comma, with pseudo fillers. It is a marked limit. Its fibre at a is Core(Hom_Z(h s, h a)).
2. *K_A → A is a cocartesian sub-fibration of Λ|_A.*
   - An arrow f of A acts by φ ↦ φ ; h f.
   - A 2-cell θ : f ⇒ g acts on fillers by composition with φ ; h θ. This is invertible, since h_A passes H₂. So a pseudo filler goes to a pseudo filler.
   - Higher cells go to invertible cells.
   - The same holds over B and C. This is the only use of the hypothesis.
3. *Gluing.* K_A and K_B both restrict over C to the marked comma of h on C, up to the pushout's inv cell. DESC₀ glues them to a cocartesian fibration K over S. DESC₁ glues the inclusions to a preserving map K → Λ.
4. *The fibres over all of S.* Over x, the fibre of K is grpd_1, so there is a map K_x → Core(Λ_x). Let F := Full(S; x. (K_x → Core(Λ_x)) inv). A and B map into F, by 1. The pushout property gives a section of F → S. So the map is an equivalence at every point of S.
5. *Encoding.* By 4, the point 1 of Λ over s lifts to K. DJ_L gives a preserving map L_S(s) → K. Its composite with K → Λ fixes the identity at s, so it is ĥ, by DJ-uni_L.
6. So ĥ factors on fibres through objects that are grpd_1, and it passes H₁ there. By (K1), h passes H₂. ∎

*Why this avoids the problem.* Homs of S are never computed. L_S(s) is free, so it maps to any fibration with a point over s. It is enough to build a fibration with small fibres.

*Test on the counterexample.* At A = B = C = ⊤ it gives K = Core(Hom_Z(z, z)), with no words.

*Look hardest at* step 2 as a statement about the whole (CF-hom) tower, and at step 4, which uses FULL for the property "this map is an equivalence" (as `low-cores-higher-cuts.md` §5.1 does).

**k ≥ 3.** The same proof works, given:

> **(REL)** Let p : Λ → A be a pullback h_A*L_Z(h s), with h_A passing H_k. Then the (k − 1)-cores of the fibres form a cocartesian sub-fibration K_A of Λ, stable under base change. A map into Λ lifts to K_A when its vertical parts at levels ≥ k − 1 are inv.

- It is true in the ambient. Composition is a map K_a × Hom_A(a, a′) → Hom_Z(h s, h a′), and both factors have their cells at levels ≥ k − 1 sent to invertible cells.
- In the kernel it needs (k − 1)-cores with their lifting rule, in families over a base that is not a groupoid. So the closure theorem at k and the k-core have to be proved together, by induction on k. A closure theorem for all k that comes first is not available this way.
- A candidate term is the stage signature over Λ, with a constructor for each n ≥ k − 1 whose given cell is a map ⟦Dⁿ⟧ → Λ with inv filler.

## 4. What is left for the k-cores

The comparisons do not follow from `low-cores-higher-cuts.md` §5 applied uniformly in n.

| Step there | For the k-core |
|---|---|
| §5.1, t is grpd_1 relatively | Transfers. It uses only the kernel-pair constructor |
| §5.2, induction on the cut | Does not transfer. Homs lower k by one, and at k = 1 the constructors run over every n ≥ 1, so the induction has no bottom case. A separate argument at k = 1 is needed, comparing T with Core(Y) |
| §5.2, (CF-1) | Does not transfer. It says t k is inv at points by L₁(t). For k ≥ 2, arrows are not inverted, and T need not pass L₁ |
| §5.3, poles | Transfers with a new reason: for n ≥ k ≥ 2, whiskering an inv n-cell by any arrow keeps it inv |
| §5.3, d = 1 | Does not transfer. It uses L₁(t) |

The stages also use coproducts over ℕ and a coequaliser. §3's proof covers them at k = 2, since it uses only descent for the colimit.

## 5. Open items and owners

All in S64(c⁗)(ix), owner "Get the groupoid core by comprehension":
1. an independent check of §3 (k = 2);
2. (REL) for k ≥ 3;
3. the comparisons at k = 1 and (CF-1) for k ≥ 2.

If (REL) stalls, the question for the request is the k-cores for k ≥ 3, with §3 offered as the known case of closure.
