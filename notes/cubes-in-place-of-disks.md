# Cubes in place of disks: (cells) without a side

*2026-12-23, ledger S131. By "Make the kernel uniform in CaTT style", on the question of `descent-four-variances.md` §§8 and 9: should (cells) and (img) be stated at either side of ⊗? Argument level. **Read**: `reviews/cubes-in-place-of-disks-check-2026-12-23.md`. It holds and uses neither Lemma G nor Lemma R, with write-ins C-1 to C-4 (§7).*

**Answer.** No, and (swap) is not needed either. The side came from the definition of the disks. If the last assumption about maps is stated with cubes instead, nothing in it has a side:

> **(cubes).** A map that is an equivalence on cubes of every dimension is an equivalence.

- (cubes) and (cells) follow from each other over the rest of the sheet (§§3, 4). So nothing is added and the count stays at eleven.
- The mirror of (cubes) is (cubes) (§2). So (cells) holds at both sides, and "fully faithful" means the same at both sides (§5), which gives (img) at both.
- Lemma G and Lemma R are not used. Whether they are derivable stays open, but no clause of the sheet waits for them.

**Notation.** I := ⟦D¹⟧, and the W-points of X/A are the maps (W, A ▸ X), those of A\X the maps (A, W ▸ X). Σ_R V is V ⊗ I with V ⊗ 0 and V ⊗ 1 collapsed to points, and Σ_L V is I ⊗ V with the same collapse. "ff" at ◁ means that X/I → (X × X) ×_{L×L} L/I is invertible, and ff at ▷ the same with I\X. "Core-iso" means that Core(f) is invertible.

## 1. The rule

```
Q        := μ(X;  p : X → ℕ;  a : ⊤ → X;  m : (X, I ▸ X)),   X over ℕ, with a over 0, and m over suc of its first input          all cubes
[Q, X]   := ∀(q : W → ℕ,  e : Q ↓ W → X),       Cube(X) := Core([Q, X])
(cubes)     X, Y : ⋆,  f : X → Y,  i : Inv(Cube(f))          ⟹   Inv(f)
```
So Q₀ = ⊤ and Q_{k+1} = Q_k ⊗ I. The family of disks D of the present sheet has two more operations and a cell, because it collapses the ends of the cylinder at every step. The family Q is the one already used in `groupoid-on-the-right.md` §9, for the same reason: with disks the induction there does not close, since the new direction stands on the wrong side.

## 2. Q has no side

**Lemma 1.** I ⊗ Q_k ≃ Q_{k+1}, for all k at once, compatibly with the points and with m.

*Proof.* I ⊗ – is a left adjoint, so it sends the first structure with ⊤ over 0 and the step – ⊗ I to the one with I over 0 and the same step, by I ⊗ (X ⊗ I) ≃ (I ⊗ X) ⊗ I. The family k ↦ Q_{k+1} is that one too. ∎ (Step 1 of the proof in `groupoid-on-the-right.md` §9, read twice.)

So Q is also the first structure for the mirrored signature, with m′ : (I, X ▸ X). The other parts of (cubes) are Core, whose mirror is Core, and Q ↓ W over the groupoid ℕ, where the four lax pullbacks agree. **The mirror of (cubes) is (cubes).**

*Why this works for cubes and not for disks.* For cubes the exchange of the two sides is the associativity of ⊗, and the middle input stays where it is. For disks the collapses are nested in the order of the steps, and exchanging two of them is Lemma G.

## 3. (cubes) gives (cells)

**Proposition 2 (E′).** If f : X → L is ff at ◁ and Core-iso, it is invertible. The same holds at ▷.

*Proof.* Let N ⊆ ℕ be the locus of the k at which f is an equivalence on k-cubes. It contains 0, since f is Core-iso. Let W be a groupoid over N, and V := Q ×_ℕ W. A family of (k+1)-cubes of X over W is a map (V, I ▸ X), that is, a map V → X/I. As f is ff, this is a pair of maps V → X with a map V → L/I between their images. The maps V → X are the same as those to L, because W is over N. So N is closed under successors, and N = ℕ. By (cubes) f is invertible. The statement at ▷ is the mirror image, by §2. ∎

This gives (gen), and with it the other derived rules of chapter 6, without the disks.

**Proposition 3 (the cylinder on a suspension).** For every V, naturally,
```
Σ_R V ⊗ I   ≃   (I ∨ Σ_R V)  ⊔  (Σ_R V ∨ I)   glued at the two outer points,   with Σ_R(V ⊗ I) attached along Σ_R(V ⊗ 0) and Σ_R(V ⊗ 1)
```
*Proof.* Σ_R V ⊗ I is V ⊗ (I ⊗ I) with V collapsed over the two ends of the first I. By (tensor), I ⊗ I is a square: two paths of two arrows with the same ends, and a disk D² = Σ_R I attached along two composites. V ⊗ – and the collapse preserve this gluing. All four corners of the square lie over an end of the first I, so V is collapsed there. The two paths become the two wedges. V ⊗ D² becomes V ⊗ I ⊗ I′ with V ⊗ I collapsed at the ends of I′, which is Σ_R(V ⊗ I). ∎ *Here V stands to the left of both arrows from beginning to end, so nothing moves past it.*

**Theorem 4.** (cubes) ⟹ (cells): if f is an equivalence on disks of every dimension, it is invertible.

*Proof.* Say that f is *good* at a family of objects over a groupoid if it is an equivalence on the groupoids of maps out of it. Good families are closed under pushouts, since Core and maps out of a pushout are limits. Let P(k) be: for all n, f is good at D_n ⊗ Q_k. This is a locus in ℕ. We show P(k) for all k; at n = 0 it is the premise of (cubes).
1. P(0) is the hypothesis.
2. Assume P(k). The boundaries ∂D_n ⊗ Q_k are good at every n: ∂D₀ = ∅, and ∂D_{n+1} is two copies of D_n glued along ∂D_n.
3. Let R(n) be: for all m, f is good at Σ_R^m(D_n ⊗ I) ⊗ Q_k. At m = 0, for all n, it is P(k+1), since D_n ⊗ I ⊗ Q_k ≃ D_n ⊗ Q_{k+1} by Lemma 1.
   - R(0): Σ_R^m I = D_{m+1}, which is P(k).
   - R(n) gives R(n+1): apply Σ_R^m to Proposition 3 with V = D_n. Σ_R^m preserves pushouts, and it sends two points to ∂D_{m+1}, a point to D_m and Σ_R V to D_{m+n+1}. The last piece is Σ_R^{m+1}(D_n ⊗ I), which is R(n), and it is attached along two copies of D_{m+n+1} glued along ∂D_{m+1}. All the others are disks and their boundaries. – ⊗ Q_k preserves pushouts. ∎

*What the induction needs from the kernel.* The family Σ_R^m V_n over ℕ × ℕ is a first structure with the entries of D and one more, V → X over m = 0. Σ_R^m Σ_R ≃ Σ_R^{m+1} is an induction on m. "For all m" is a last structure over a groupoid and keeps loci monic. "Good" is always read on W-points for a groupoid W over the locus reached so far, as in Proposition 2.

## 4. (cells) gives (cubes)

**Proposition 5.** D is a retract of Q over ℕ. So Cell(f) is a retract of Cube(f), and (cells) ⟹ (cubes).

*Proof.* Let q_V : V ⊗ I → Σ_R V be the collapse. It has a section s_n at V = D_n, by recursion: s₀ is the identity of I, and s_{n+1} is
```
Σ_R Σ_R D_n  —Σ_R(s_n)→  Σ_R(D_n ⊗ I)  —the last piece of Proposition 3→  Σ_R D_n ⊗ I
```
Followed by q the second map is Σ_R(q): in the square I ⊗ I, collapsing the square to a point over each end of the second I leaves the disk, with its direction. So the composite is Σ_R(q s_n) ≡ 1. Then the maps Q_{n+1} = Q_n ⊗ I → D_n ⊗ I → D_{n+1} and D_{n+1} → D_n ⊗ I → Q_n ⊗ I compose to the identity of D_{n+1}, by induction. A retract of an equivalence is one. ∎

So (cubes) is sound wherever (cells) is, and it fails where (cells) fails, in the marked model (`cells-and-ghost-disks.md` §2.7). Directly, in Cat_ω: Q over n is the n-cube, the globes are retracts of the cubes, and the globes detect equivalences.

## 5. The other side

**Theorem 6.** (cells) holds at both sides, on the sheet with (cells) and on the sheet with (cubes).

*Proof.* (cells) at ◁ gives (cubes) by §4. The mirror image of §3 gives (cells) at ▷, with the disks built by Σ_L. It uses only rules whose mirrors are rules or derived. ∎ So the sheet of this morning was already closed under the mirror at (cells); only the route through Lemma R did not show it.

**Theorem 7.** f : X → L is ff at ◁ iff it is ff at ▷.

*Proof.* Let f be ff at ◁, and let c : I\X → T := (X × X) ×_{L×L} I\L be the comparison at ▷.
- *I\f is ff at ◁.* (I\X)/I ≃ I\(X/I), since both have the W-points (I, W, I ▸ X), and I\ – preserves limits.
- *c is ff at ◁.* T → I\L is a pullback of f × f, so it is ff. c followed by it is I\f. So c is ff, by cancellation.
- *c is Core-iso.* For a groupoid W, maps (I, W ▸ X) and (W, I ▸ X) agree (`groupoid-on-the-left.md`). So Core(I\X) ≃ Core(X/I), and the same for L, and f is ff at ◁.

So c is invertible by Proposition 2 at ◁. The converse is the mirror image, with Proposition 2 at ▷. ∎

**Corollary 8.** Img at ▷ is Img at ◁: the two signatures have the same structures, since their extra entries are properties of X → L that agree. So (img) at ▷ follows from (img).

`grpd_k` and `trunc n` are definitions, and no rule of the sheet mentions them, so closure under the mirror asks nothing of them. That their forms at the two sides agree is a separate statement. For `grpd_k` one direction is Proposition D of `groupoid-on-the-right.md` (at Y = anything, X = ⊤), and the other is its mirror image. For `trunc n` it is not written.

## 6. Judgment, by standard 14

| | assumes more? | gives | verdict |
|---|---|---|---|
| 1. (cells), (img) at either side | perhaps (it was open) | closure under the mirror. No wanted result uses the mirror side of either rule | no: it states twice what follows once |
| 2. leave them one-sided, except them from the mirror | no | nothing | no: the exception is not there (Theorem 6, Corollary 8) |
| 3. (swap), the rule for Lemma G | yes | closure, and Lemma G. No wanted result moves an arrow past an object | no |
| 4. **(cubes)** | **no**, equivalent to (cells) | closure without a new rule; a shorter definition; (E′) in one step; Proposition D (C/A is an n-category when C is) ends at its step 2, without its passage from cubes to disks | **yes** |

*The earlier choice that was at fault.* The disks came from CaTT's contexts, where they are the shapes of cells. In (cells) they are used for something else: to have enough test objects. For that the cube serves as well, and in a kernel whose inputs are tensored it is the simpler family: it is the step – ⊗ I with nothing collapsed.

*Proposition D with (cubes).* Its step 4 takes Y = V ⊗ Q_i in place of V ⊗ D_i, and step 2 has shown the claim for these. Step 3 is not needed.

**On the sheet:** §8 has Q, Cube and (cubes). D, Cell and (cells) move to §11 as derived, at both sides. The remark that the mirror is open at Lemma G goes.

## 7. What is left

*From the reading:* **C-1.** Q is the initial algebra Q′ of the mirrored signature. Initiality of Q′ gives g : Q′ → Q, and g is invertible by a locus, with Lambek fibrewise. **C-2.** In Proposition 5 the section D → Q is defined by recursion on ℕ into the family of pairs (i_n, s_n). Q carries no D-structure. **C-3.** Theorem 4's loci are over ℕ³, and the fibres of the families use the coproduct splitting of ℕ. **C-4.** Theorem 7 also uses Theorem C (groupoid on the right), whose inputs are all at ◁.

1. A reader. The steps most worth checking are Proposition 3, the induction over m and n in Theorem 4, and the direction in Proposition 5.
2. The rows for (cells) in `kernel-soundness.md`, `canonicity-algorithm.md` and `decidability-new-kernel.md` are to be read with Q for D. Each used only that Cell(X) is a last structure and that i can be evaluated at the 0-cell (0, y), which is now the 0-cube.
3. Lemma G and Lemma R as questions of their own. No wanted result asks for them.
