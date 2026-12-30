# "The Moduli of Pasting Diagrams", the part on suspension, duality and Gray products

*2026-12-30, thread "Learn from paper's Gray product", ledger S191. Bustillo Vazquez,* The Moduli of Pasting Diagrams for (∞,n)-Categories, *[arXiv:2612.47110](https://arxiv.org/abs/2612.47110). Read: the introduction and chapters 4, 24 and 25, with parts of 7 and 23. Compared with `spec/kernel-summary.md`.*

> **Status of the paper.** Its author says that it was written by AI and that no person has checked the proofs line by line. So its theorems are treated here as **conjectures with a proof sketch**. Nothing in our notes rests on them, and agreement with the paper does not confirm a proof of ours.

## 0. Result

1. **No change to the kernel is suggested.**
2. **A theorem that our notes cite is false as stated, and what we need from it is now proved.** It is Theorem 3.14 of Campion's paper on the Gray tensor, about localisations. The paper's audit files pointed to it. The repair is `gray-tensor-and-localisations.md`: no result of ours changes.
3. **A new derived theorem:** the tensor of two first structures given by cells is again one, with one entry for each pair of entries (`tensor-of-first-structures.md`). We had this for pasting contexts only, and used it for others. The paper states the case of (∞,ω)-categories, and our proof does not use it.
4. For the uniqueness of the Gray tensor, duality and maps with several inputs, we have as much as the paper claims or more (§1).

## 1. The questions

| Question | What the paper claims | What we have | What follows |
|---|---|---|---|
| Maps with several inputs | Nothing with cells in several gaps. Its monoidal category of pasting shapes describes maps out of a tensor by families on tuples of shapes (chapter 25) | Trees with one gap for each vertex (sheet §5), `multimap-presentation.md` | Nothing |
| The interchanger | The square I ⊗ I has one 2-cell, with a direction (introduction) | The same: sheet §5 and vignette 228, where the reverse is refused | Nothing |
| Cubes | Each cell of a cube occurs in it in an essentially unique way (Theorem 25.4.6), and cubes have no automorphisms | (cubes) of sheet §8, and the contractions by min and max in `gray-tensor-is-rigid.md` | No use found (§2) |
| The coherence rule over products of shapes | Products of pasting shapes are pasting shapes with a unique composite (Theorems 4.4.4, 4.4.5). Products of all free categories are free (Theorem 4.3.40) | (tensor) of sheet §11, for pasting contexts, derived from (arrow) | The general case, proved in `tensor-of-first-structures.md` |
| Uniqueness of the Gray product | One monoidal structure that agrees with the given one on cubes and passes to colimits (Theorem 25.5.7) | `gray-tensor-is-rigid.md`: one monoidal structure whose binary tensor is equivalent to ⊗, with no condition on cubes or associators | Ours is stronger |
| Duality | Reversing the odd or the even dimensions reverses the order of ⊗. Reversing all keeps it. Collapsing C ⊗ I gives ΣC, and collapsing I ⊗ C gives Σ of the total dual of C | The same: `descent-four-variances.md` §1, and Σ_R and Σ_L in `cubes-in-place-of-disks.md` | The two cylinders are what Theorem 3.14 of Campion gets wrong |
| The cylinder on a suspension | Lemma 4.3.15 | Proposition 3 of `cubes-in-place-of-disks.md`, the same formula | Nothing |

## 2. Ideas looked at and not taken

- **Lemma G,** Σ_L Σ_R V ≃ Σ_R Σ_L V, which `descent-four-variances.md` leaves open. The paper gets such statements from reversal functors on all categories. The kernel has reversal as a symmetry of derivations and not as an operation on objects, so the proofs do not carry over. No wanted result asks for the lemma.
- **Unique occurrences in cubes.** For the kernel this would say that a cell of ⟦I⟧ ⊗ … ⊗ ⟦I⟧ can be the marked cell of a larger pasting in one way. The coherence rule never asks where a cell occurs, only which cell a term is, so it has nothing to use it for.
- **The Gray product from geometry** (chapter 24): products of point sets with a generic projection. It is a construction of ⊗ in a model. In the kernel ⊗ is defined by a first structure, so it is not needed.

*By instruction 14:* no candidate for a rule came up. The one addition, the theorem of result 3, is derived.

## 3. Follow-up

- `gray-tensor-and-localisations.md` and `tensor-of-first-structures.md` are read (`reviews/gray-localisations-and-tensors-reading-2026-12-30.md`). Both hold, and two proofs in the first are repaired (S191).
- The proof of Campion's Corollary 3.5, which both the tensor on C and the repair use, has a gap. It is repaired for the shapes that we use, and read (`strict-equals-weak-steiner.md`, Corollary 7). Nothing is left open here.
