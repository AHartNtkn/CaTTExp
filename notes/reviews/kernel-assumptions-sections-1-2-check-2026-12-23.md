# Check: §§1–2 of the researcher note "What the kernel can stop assuming"

*2026-12-23, "Check the strict inner interchange proof", at the coordinator's request. Read: `conjectures/answered/kernel-assumptions-2026-12-23.md` at commit 795d9dc2, §§1 and 2, with §§3 and 4 only for what §2 uses. Against §§4, 6 and 11 of the sheet. The note is owned by "Make the kernel uniform in CaTT style". By hand, argument level.*

## Verdict

**Both sections hold.**
- **§1.** A path k(h) from the lift to each competing morphism gives (unit) and (unit-β). The converse holds too. So the strength is the same as now: what goes is a computation line and an arbitrary motive, and what comes is a recursive definition of paths of telescopes inside the rule.
- **§2.** This is a real reduction. (shape) at dimension 0 and all cones of operations on a list follow from the two residuals. It can go on the sheet independently of §1.

| Point pressed | Verdict |
|---|---|
| Is Path_H well typed in order, also at h_e? | yes (§1.1) |
| Circularity through (nat) or uniqueness of the lift | none (§1.2) |
| The normalisation at h = a with two or more entries | right, if the whole path is cancelled (§1.3) |
| (shape) at dimension 0 with nonempty sides | follows (§2.1) |
| Can (unit-β) be dropped with nothing put in its place? | **no** (§1.4) |

## 1. One path for each morphism

### 1.1 Typing

An entry of H is a multimap or a cell, never an object. The type D(x) of an entry z mentions only the prefix x. So move_D(q, z₀), with q : Path(x₀, x), is defined over (x₀, x, q, z₀) before z occurs, and move_D(q, z₀) ≡ z is a type.
- *At h_e.* D is the type (S⃗(1) ; σ_e)⟨h⟩ ≡ S⃗(h) ; τ_e. By the sheet it uses h only at the entries before e. ⟨h⟩ occurs in it as a term with its arguments. A move treats it as opaque.
- *Based first structures.* The entries of ! count as entries of Δ, so H has them in the same order.
- *Input rules.* H is f, followed by the κ in order of dimension. The type of a κ contains f|_{Dᵏ}, moved along the κ at the ends, so again only the prefix.
- *Substitution.* A move is written once over generic variables and then instantiated, so the type of k_e(h) is stable under substitution.

**The two-entry step.** (coh′) alone does not contract a telescope to the pair (x₀, z₀). After x and q are contracted, the last path starts at move_D(refl, z₀), which is not a variable and not z₀. With ρ : move_D(refl, z₀) ≡ z₀ the computation cell, replace r by ρ⁻¹ · r : z₀ ≡ z, contract that, and use ρ · (ρ⁻¹ · r) ≡ r. At r = ρ both changes cancel. This is what the note says. The induction on the prefix has z and r as later variables that depend on it. That form of induction is derived from (coh′) and (coh-β) for any given term (`ind-without-marks.md` Prop. 1; `one-contraction-rule-check-2026-12-23.md` §2).

### 1.2 No circle

The moves, their computation cells, inverses, composites and congruence for telescopes use §4 of the sheet only. (nat) and (nat-β) occur in the types of H, but the construction applies neither. That lifts are unique is not used: a is a fixed structure with its cells, and k is the only premise about it.

### 1.3 The normalisation

Let t(h) := k(h), as a path of the whole telescope, and n(h) := t(a)⁻¹ · t(h).
- n(a) = t(a)⁻¹ · t(a) ≡ refl, as a path between paths of the telescope. This is induction on t(a), generalised to a path with a free end. Its base is refl⁻¹ · refl ≡ refl, from the computation cells. ✓
- q ↦ move_C(q, p) is a term over q : Path_H(a, a) with values in the fixed type C(a), so it acts on this comparison. Then move_C(refl, p) ≡ p. ✓

*Two entries,* H = (f, κ) with loops q₁ : a_f ≡ a_f and q₂ over q₁. If only q₁ is cancelled, C(f, κ) is still moved by q₂, now read over refl, which is any loop at a_κ. If each entry is cancelled for itself, the second cancellation has no type, since q₂ lies over q₁. Cancelling the pair is the only reading that types, and it is enough. The same holds for any number of entries.

**No freedom is left.** For any path t from a to h, n(h) ≡ t, by induction on (h, t) with n(a) ≡ refl as base. In particular k(h) ≡ n(h), and so k(a) ≡ refl. So k is determined, and the paths from a to h are unique at every level.

**The converse** holds in the order of the note. Suppose the prefix path is given with its value at a joined to refl. The base for the next entry is move_D(k_{<e}(a), a_e) ≡ a_e, from that comparison and the computation cell. (unit) extends it to all h, and (unit-β) extends the comparison to the next prefix.

### 1.4 What cannot be shortened further

Two shorter versions look possible, and both fail. This is why the list Path_H has to stand in the rule.
1. *(unit) as it is, without (unit-β).* The same normalisation builds an operation that has the computation cell, one entry at a time. So nothing is lost in what can be proved. But the given operation itself is then undetermined: for C := ( ▸ ℕ), the closed term 0⦃[τ]⦄ is a number that no rule decides. So canonicity fails.
2. *A path for each entry by itself,* k_e(h) of a type t(h) ≡ h_e, without asking that the later paths lie over the earlier ones. The loop k_f(a) at the first entry is then undetermined, because the space of the maps f alone is not contractible.

In the form of the note k(a) is a loop of the whole telescope, and such loops are trivial.

### 1.5 Should the sheet take it?

It is not an assumption less: both forms say that the morphisms between υ and τ form a contractible space. The present form says it in the words that (coh′) and (nat) use, "give it at the point", and a reader can check its type by one substitution. The new form has a type that the checker has to build with moves, their inverses and their computation cells, entry by entry. So the definition of a move becomes part of the trusted text. *My recommendation is to keep (unit) and (unit-β) on the sheet* and to record the equivalence: a model, or a proof of Theorem R or canonicity, may check the path form instead of all motives C. The owner of the sheet decides.

## 2. Extra inputs

*Kept:* the residuals A\C and C/A, with structures on any list W⃗ (the empty list included), and (shape) with sides at k ≥ 1.

**The equivalence.** For lists L⃗, V⃗, R⃗ let H be the iterated residual of T, with L⃗ taken off from the outside on the left and R⃗ from the outside on the right.
- (L⃗, V⃗, R⃗ ▸ T) and (V⃗ ▸ H) correspond by the residuals on lists. At each step the list that is left contains V⃗ and the inner side inputs. It is empty only at the last step for an empty V⃗.
- (V⃗ ▸ H) and (B(V⃗) ▸ H) correspond by the first structure of m : (V⃗ ▸ X), whose sources are over Γ. The cell of a morphism there is m⟨h⟩ ≡ …, and m⟨h⟩ ≡ m ; h by (nat) at maps. This uses no rule about lists as inputs.
- Each step is an equivalence with its ≡ cells, since it has the form "the pairs (f, κ) are contractible".

### 2.1 (shape) at dimension 0

At V⃗ empty, B(V⃗) = μ(X, x : ( ▸ X)) is ⟦D⁰⟧ literally. *With sides A and B:* α : (A, B ▸ C) becomes (B ▸ A\C), then a : ( ▸ (A\C)/B). Lift it to g : ⟦D⁰⟧ → (A\C)/B, and plug g into the two evaluations. This gives [α] : (A, ⟦D⁰⟧, B ▸ C). Its restriction along x is the two evaluations at x ; g ≡ a, so ≡ α, by associativity in the tree. For uniqueness, (f, κ) goes through the same equivalence to a pair (g, x ; g ≡ a), and those are contractible. ✓ (A1) is not used, and ⊤ does not occur.

### 2.2 Cones of operations on a list

- *Existence.* σ_d : (L⃗_d, V⃗, R⃗_d ▸ T_d) corresponds to σ̂_d : (L⃗_d, B(V⃗), R⃗_d ▸ T_d). These are an ordinary cone on B(V⃗). Lift it to g : B(V⃗) → ∀Δ and take m ; g.
- *Uniqueness, with the given κ.* (V⃗ ▸ ∀Δ) and (B(V⃗) ▸ ∀Δ) correspond with empty sides. A comparison f ; υ_d ≡ σ_d corresponds to g ; υ_d ≡ σ̂_d, because plugging υ_d after m in the slot is associative. So the space of pairs (f, κ) is that of pairs (g, κ̂), and that one is contractible by the ordinary rule.
- *The empty cone* is ⊤, and the argument is the same with no d. With V⃗ empty it gives the point of ⊤.
- It matters that a cone of operations has no cells. So the comparisons at different d do not depend on each other.

### 2.3 Why the rest has to stay

- *Both residuals on lists.* The equivalence above is built from them, for lists of every length.
- *(shape) with sides at k ≥ 1.* To take the sides off a k-cell α one needs that cells into A\C are cells into C with one more input. That is not the residual rule, which speaks of maps. It is what (shape) with sides says.

### 2.4 Should the sheet take it?

*Yes.* The clause for cones of operations becomes one for the two residuals, and k ≥ 0 becomes k ≥ 1. No new notion is needed, and the general cases move to §11 with the proof above. No case is lost, also not at the level of comparisons.

## 3. Items

| Item | Owner |
|---|---|
| Decide on §1 (keep the present form, recommended), and put §2 on the sheet | "Make the kernel uniform in CaTT style" |
| §§3 and 4 of the note | not read here, except that §2 uses only (nat) at maps |
