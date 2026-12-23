# Metatheory rows for the shape form of arrows into a limit

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request. Argument level, **unread**. **These rows apply once the sheet replaces the clause "Arrows into a limit" (§6) by (pairs)**, as `arrows-into-limits-as-shapes.md` proposes. The decision belongs to "Make the kernel uniform in CaTT style". Until then the rows in force are the old ones: `theorem-r-proof.md` §4.13, `kernel-soundness.md` §62.2 (the row "the clause for k-cells into ∀Φ"), and `canonicity-new-kernel-assembled.md` §17. The consequences were read in `reviews/arrows-into-limits-as-shapes-consequences-check-2026-12-23.md`.*

```
(pairs)   k, j ≥ 1   ⟹   Inv( c_{k,j} : ⟦Q_{k,j}⟧ → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ )
```
Here Q_{k,j} is the Gray polygraph of two globes and c_{k,j} := rec_σ with σ(a, b) := a ⊗ b (note §1). It is a closed term. Inv is an operation symbol of empty arity, of the same kind as (A1) and (prod).

## 0. Result

The metatheory of (pairs) is **one theorem about C and three short rows.** None of them has a variable, a premise, or a computed type.

| Row | Replaces | Content |
|---|---|---|
| **Theorem S** (C) | the soundness input of `cells-of-structures.md` §5.6 | c_{k,j} is invertible in Cat_ω |
| **Theorem R** | `theorem-r-proof.md` §4.13 | the package of a closed Inv constant. Its (S-contr) is Theorem S, at each vertex |
| **T5, Gl^J** | `kernel-soundness.md` §62.2, row "the clause for k-cells into ∀Φ", and T-1 of `reviews/t5-rows-for-new-rules-check-2026-12-23.md` | c_{k,j} is a map of Gl between componentwise objects, invertible on each part |
| **Canonicity** | `canonicity-new-kernel-assembled.md` §17.2, §17.4's flc- and al- rules | §17.3 alone, for (k, j). The inverse is an Inv-typed result, determined by O8. One table entry in the algorithm |

The clause becomes a derived rule (note §3). A derived rule needs no row: it is a term built from rules that have rows, so it is interpreted by Theorem R, it is sound by T5, and it is canonical by the canonicity of its parts. **§4.13 of Theorem R, the clause's row in §62.2, and §17.2 drop out.** §17.2 was the derivation of the clause from c_j, read in Gl. That derivation is now the note's §3, read in the syntax.

## 1. Theorem S

> **Theorem S.** In C, which presents Cat_ω with Campion's Gray tensor (F1), the map c_{k,j} : ⟦Q_{k,j}⟧ → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ is invertible for all k, j ≥ 0.

*Proof.* By induction on k + j. For k = 0 or j = 0 it is the unit isomorphism ⟦D⁰⟧ ⊗ X ≅ X. Let k, j ≥ 1.
1. *The boundary.* Q_{k,j} is its boundary ∂Q with the one generator (top_k, top_j) attached along a sphere. ∂Q is the colimit of the Q_{k′,j′} for the proper faces, glued along shared faces. ⟦–⟧ sends this to a colimit, since it is a first structure, a left adjoint on finite polygraphs. Dually, ∂(k, j) := ⟦∂Dᵏ⟧ ⊗ ⟦Dʲ⟧ ∪ ⟦Dᵏ⟧ ⊗ ⟦∂Dʲ⟧ is the same colimit of ⟦D^{k′}⟧ ⊗ ⟦D^{j′}⟧, since ⊗ is biclosed (F1) and so preserves colimits in each variable. By induction the c_{k′,j′} are invertible and compatible with the face maps, since all of them are rec_σ with the same σ on generators. So c_{k,j} restricts to an equivalence ⟦∂Q⟧ ≃ ∂(k, j).
2. *The top cell.* ⟦Q_{k,j}⟧ is the pushout of ⟦∂Q⟧ ← ⟦∂D^{k+j}⟧ → ⟦D^{k+j}⟧. So it suffices to show that ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ is the pushout of ∂(k, j) along the same attaching map.
   - *Strictly* this is Steiner's theorem. The strict Gray tensor of globes is ν(λDᵏ ⊗ λDʲ), the basis is strongly loop-free and unital, and ν of such a complex is free on its atoms. The atoms are the pairs (a, b), with one top atom (Steiner, *Omega-categories and chain complexes*, Homology Homotopy Appl. 6 (2004)).
   - *In C* the tensor of two disks is the strict one, and the pushouts that attach cells may be computed strictly or weakly (Campion arXiv:2311.00205, Lemma 3.6; as used in `canonicity-new-kernel-assembled.md` §17.3, "The input", and its review §4). So the strict pushout is a pushout in C. ∎

*What is cited.* F1 (C presents Cat_ω, and its tensor is Campion's and biclosed), Steiner 2004, and Campion's Lemma 3.6. All three are already inputs of `semantics-gaps.md` and of the old rows. Theorem S adds none.

*The mirror.* c_{j,k} is the same theorem with the factors exchanged. Both families are part of (pairs) (C-2 of the consequences review).

## 2. Theorem R: the package for Inv(c_{k,j})

Theorem R interprets each former by a package: data, solutions, (S-contr), (S), (nat) (`theorem-r-proof.md` §4). For (pairs):
- *Data:* none. c_{k,j} is a closed term, interpreted by the package for first structures (P1/P4, §4.3 there) at the constant shapes, so it has no premise.
- *Solutions:* inverse data for ⟦c_{k,j}⟧: a map d, cells c ; d ≡ 1 and d ; c ≡ 1, with the coherence that Inv asks for (the same as for (A1) and (prod)).
- *(S-contr):* the space of inverse data of a map is contractible iff the map is invertible. In Y_• the values are constant in the context, and at each vertex c_{k,j} is invertible by Theorem S. ✓
- *(S):* the term is closed, so substitution acts as the identity. ✓
- *(nat), (nat-β):* at a term over Γ, h_u is an identity (sheet §6). For a closed term (nat) and (nat-β) are identities. ✓

**Removed:** §4.13's package for the clause. Its data were κ and a cell of type ∂(κ, r), its (S-contr) went through the same Campion polygraph, and its "move along λ" under precomposition needed mv over associators. None of this is needed now. The move is a pasting inside the derivation of note §3, so it is a coherence like any other.

**Kept:** the corrected reading at sources N ×_P X (`fibrations-from-cells.md` §1): the component of a k-cell is the value at the apex W ⊗ ⟦Dᵏ⟧. That is P3 at that apex, the rule for maps. §4.13's paragraphs on it stay as the record, and they are now about (lift) on a list, not about the clause.

## 3. T5: the row in Gl^J

| Former in Gl^{(J)} | How it exists | Pointwise in J, and preserved by faces and projections |
|---|---|---|
| Inv(c_{k,j}), (pairs) | The source ⟦Q_{k,j}⟧ is (Q_C, ⟦Q⟧_syn, e_Q), componentwise by the colimit row. The target ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ is componentwise by the ⊗ row with (G2). c is a map of Gl: (G2) ∘ (e ⊗ e) and G(c_syn) ∘ e_Q agree on each generator (a, b), where both give c_syn(g_{a,b}), by the formula for (G2) on labelled pairs. Inv is componentwise. The syntactic part is the rule in 𝒮. The C-part is Theorem S. So Inv(c) holds in Gl^{(J)} | yes: the shapes are constant diagrams, so c is the same at every vertex, and faces and projections fix it |

This is T-1's step 2 of `reviews/t5-rows-for-new-rules-check-2026-12-23.md`, for every (k, j). **Removed:** T-1's step 1, the derivation of the clause in Gl, and with it the warning that ∀Φ is not componentwise. The clause is derived, so it holds in Gl as soon as its parts do. The objection "most cones are not componentwise" no longer touches any row, since no row speaks of a cone.

## 4. Canonicity

- *The row.* `canonicity-new-kernel-assembled.md` §17.3 already proves c_j invertible in Gl. Read it for c_{k,j}, with Theorem S as "the input". That is the whole row. §17.2, the reduction of the clause to c_j, becomes the derivation of note §3 and is not part of canonicity.
- *The inverse as a step.* d = c_{k,j}⁻¹ is the result of an Inv-typed operation. Its cell is determined by O8, as for (full) and (img) (`canonicity-descent-and-image.md` §2). Its value in the algorithm is the inverse renaming of generators: at a ⊗ b it is g_{a,b} (note §5.2). This is one table entry in `canonicity-algorithm.md` §7.1, in place of "the value of an arrow into U is a pair".
- *Lemma P_𝒞.* The rules flc-beta, flc-unit, atc-ups and the al- rules of §17.4 modelled the clause's formers. With (pairs) those formers are derived, and their rules are consequences, not new rewrite rules. What is new is c and c⁻¹ with the two Inv laws. These are an instance of the rules that every Inv constant already has. I have not rerun `scripts/lemma-p/critical_pairs.py`. The expected run is the old one without `--cells` and `--arrow-lift`, which has 0 open pairs (§17.4's table). **Owner of the run:** "Settle what the surface may identify", who wrote §17.4, once the sheet changes.
- *The surface* (§17.5). c_{k,j} and its inverse are atoms of ≈, so nothing is added.

## 5. What each old text becomes, once the sheet changes

| Text | Change |
|---|---|
| `theorem-r-proof.md` §4.13 | a pointer to §2 here; its counterexample and the N ×_P X reading stay as a record |
| the row of `theorem-r-proof.md` §1 that cites §4.13 | "§6, (pairs): §2 of `shape-form-metatheory.md`" |
| `kernel-soundness.md` §62.2, the clause's row | the row of §3 here |
| `canonicity-new-kernel-assembled.md` §17 | §17.3 for (k, j), and §4 here. §§17.2 and 17.4's clause rules become derived |
| `cells-of-structures.md` §5.6, the soundness input | Theorem S |

Each change is for the owner of the text. I added a pointer line to each of the first, third and fourth, so that a reader finds this note.
