# Reading: cubes in place of disks (`cubes-in-place-of-disks.md`, S131) (2026-12-23)

*Thread "Review the conservativity reduction proof", at the coordinator's request. It reads Lemma 1, Propositions 2, 3 and 5, Theorems 4, 6 and 7, and Corollary 8 of [`cubes-in-place-of-disks.md`](../cubes-in-place-of-disks.md). It checks above all that Q is one object from either side, and that no step uses Lemma G or Lemma R in another form. Argument level. Since the sheet already states (cubes), the question was whether to restore the old wording. **It need not be restored.***

## 0. Verdict

| Point | Verdict |
|---|---|
| Lemma 1 and "the mirror of (cubes) is (cubes)" | **holds**, with C-1: the identification of Q with the initial algebra Q′ of the mirrored signature takes one more step, a locus argument |
| Proposition 2 (E′) | **holds** |
| Proposition 3 | **holds**. I checked the pieces and their attaching maps (§2) |
| Theorem 4, (cubes) ⟹ (cells) | **holds**, with C-3 (the families over ℕ, as in the other readings) |
| Proposition 5, (cells) ⟹ (cubes) | **holds**, with C-2: the section D → Q is defined by recursion on ℕ, not by D's initiality, since Q carries no D-structure |
| Theorems 6 and 7, Corollary 8 | **hold**, with C-4: Theorem 7 also uses Theorem C (the groupoid on the right), whose inputs are all at ◁ |
| Lemma G or Lemma R in disguise | **neither** (§3) |

## 1. Q from either side

Lemma 1 (I ⊗ Q_k ≃ Q_{k+1}) is step 1 of the cubes proof of Proposition D, which I have read (W-1 there). It uses only the associativity I ⊗ (X ⊗ I) ≃ (I ⊗ X) ⊗ I, and that I ⊗ –, on objects over ℕ, is a left adjoint that commutes with the step. Its right adjoint is the fibrewise residual. I\ℕ ≃ ℕ, since ℕ is a groupoid. ✓

**C-1.** "So Q is also the first structure for the mirrored signature" needs one more step. Let Q′ := μ(X; ⊤ over 0; m′ : (I, X ▸ X) over suc).
- By Lemma 1, Q carries a structure of the mirrored signature, so initiality of Q′ gives g : Q′ → Q over ℕ.
- g is invertible, by a locus:
  - g₀ = 1 on ⊤.
  - If g_k is invertible, then g_{k+1} = (Lemma 1's isomorphism) ∘ (I ⊗ g_k) ∘ (m′_{Q′})⁻¹. Here m′_{Q′} : I ⊗ Q′_k → Q′_{k+1} is invertible, by Lambek's lemma read fibrewise (Q′ ≃ ⊤ over 0 ⊔ suc_!(I ⊗ Q′), with 0 ≠ suc).
- So Q′ ≃ Q, and Cube′ = Cube. **The mirror of (cubes) is (cubes).**

No interchange of the two structures is needed. The fibre computations use the coproduct splitting of ℕ (F-1 of `fibrewise-tensor-check-2026-12-23.md`).

## 2. The three steps

**Proposition 2.**
- A (k+1)-cube over W is a map (V, I ▸ X) with V := Q ×_ℕ W. V ⊗ I is the family of the Q_{k+1}, by (C2)⁻ for the map of groupoids W → ℕ, which is step 1 of Lemma 1 of the fibrewise tensor.
- ff splits it into two k-cubes and an arrow of L/I. The k-cubes agree over the locus.
- The k-cubes of [Q, X] are the cores of the exponentials, and these agree with those of X/Q_k for a groupoid W. So the cartesian form of [Q, X] is the right one here. ✓

**Proposition 3.**
- Σ_R V ⊗ I is V ⊗ I_x ⊗ I_y with V ⊗ ∂I_x ⊗ I_y collapsed onto ∂I_x ⊗ I_y.
- (tensor) gives I_x ⊗ I_y as two paths and a disk D² attached along the composites. All four corners and the arrows ε ⊗ i_y lie over ∂I_x.
- Path A (i_x ⊗ 0, then 1 ⊗ i_y) becomes Σ_R V ∨ I. Path B becomes I ∨ Σ_R V.
- D² = Σ_R I_x, with its 1-cells along I_y.
  - V ⊗ D² is V ⊗ I_x ⊗ I_y with V ⊗ I_x ⊗ ε_y collapsed onto V.
  - Its two vertices go to corners, where V is collapsed. So the piece is Σ_R(V ⊗ I_x).
  - Its boundary 1-cells V ⊗ (ε_x ⊗ I_y) become Σ_R(V ⊗ ε_x), with the ends N and S identified.
- That is the statement. ✓ V stays on the left throughout. The only facts used are that ⊗ preserves pushouts in each variable, and that pushouts compose.

**Theorem 4.**
- Good families are closed under pushouts. ✓
- Σ_R preserves pushouts, since the collapse to ⊤ ⊔ ⊤ is a constant functor and pushouts are connected colimits. It sends the two points to ∂D_{m+1} and the point to D_m. ✓
- The induction step R(n) ⟹ R(n + 1):
  - Σ_R^m of Proposition 3 at V = D_n gives Σ_R^m(D_{n+1} ⊗ I).
  - It is glued from D_{m+1} ⊔_{D_m} D_{m+n+1} twice, along ∂D_{m+1}, and from Σ_R^{m+1}(D_n ⊗ I), which is R(n) at m + 1.
  - The attaching object is D_{m+n+1} ∪_{∂D_{m+1}} D_{m+n+1}.
  - Every piece other than the last is good by P(k) and step 2. ✓
- That is why R quantifies over all m: the step uses R(n) at m + 1.
- m = 0 gives P(k + 1) through D_n ⊗ I ⊗ Q_k ≃ D_n ⊗ Q_{k+1}, which is Lemma 1. ✓
- **C-3.** The loci are over ℕ³ (k, n, m), with groupoid W-points, as the note says. The fibres of the families Σ_R^m(D_n ⊗ I) ⊗ Q_k need the coproduct splitting of ℕ, as in F-1. Proposition 3 is natural in V, so it applies to the family D. One sentence each.

**Proposition 5.**
- s_{n+1} = (the piece of Proposition 3) ∘ Σ_R(s_n). q ∘ (the piece) = Σ_R(q). Indeed, collapsing I_x ⊗ I_y over ∂I_y gives Σ_R I_x, onto which D² maps by the identity, with its direction. So q s_{n+1} = Σ_R(q s_n) = 1. ✓
- r_{n+1} i_{n+1} = q (r_n ⊗ I)(i_n ⊗ I) s_n = q s_n = 1. ✓
- **C-2.** r : Q → D comes from Q's initiality, through D's collapse D ⊗ I → suc*D. But i : D → Q cannot come from D's initiality: an algebra for D's signature on Q would need maps Q_k ⊗ I → Q_{k+1} that are constant on the ends, and there are none. Define the pair (i_n, s_n) by recursion on ℕ into the family over ℕ of pairs of maps D_n → Q_n and D_{n+1} → D_n ⊗ I. That is a last structure over ℕ, formed as in W-2 of the cubes check (step 3 of the fibrewise tensor), and recursion into a family over ℕ is the dependent form of ℕ's initiality. r i ≡ 1 holds by a locus.

## 3. Lemma G and Lemma R

Lemma G exchanges two collapses, or moves an arrow past an object. Lemma R identifies D_n with the hom of D_{n+1} at ▷. I looked for both in every step:
- **Lemma 1, C-1:** associativity of ⊗ and Lambek. No collapse is moved.
- **Proposition 3:** V is to the left of both I's throughout. The two collapses (V over ∂I_x, and in D² over ε_y) are of different factors, and none is exchanged with another.
- **Theorem 4:** Σ_R^m always adds I on the right, and Σ_R^m Σ_R ≃ Σ_R^{m+1} is an induction on m. The one place where I changes side is D_n ⊗ I ⊗ Q_k ≃ D_n ⊗ Q_{k+1}, which is Lemma 1, so the side is moved by Q and not by D.
- **Proposition 5:** Proposition 3 and Σ_R only.
- **Theorem 7:** I\X and X/I meet only through (X/I) as seen by I\– (associativity) and on cores. The cores use Theorem C′ (left, which uses no (gen), (img) or descent) and **Theorem C (right), which the note does not cite (C-4).** Theorem C uses (COLL′), (coll), (gen) and (img), all at ◁, so it is not circular. Neither theorem uses Lemma G or R.
- **The mirror of §3, for (cells) at ▷:** it uses the mirror disks Σ_L and the mirror of Proposition 3, which hold by the mirror of the same argument. It does not compare Σ_L D_n with D_{n+1}, which is the job of Lemma R. Cell^▷ and Cell are both retracts of the one Cube.

So the side is carried by Q, which has none, and by associativity. **Lemma G and Lemma R are not used.**

## 4. What changes

- `cubes-in-place-of-disks.md`: header marked read, and C-1 to C-4 listed.
- `canonicity-algorithm.md`: the clauses for (cells) now read for (cubes), at the 0-cube, which is the 0-cell. (cells) is derived and interpreted by its body. This was this thread's part of S131.
- `open-issues.md` S131: the reader and the canonicity part are done.
