# Chapter 8's uses of the lax square against `cells-of-structures.md` §5, and where the derivation broke

*2026-12-23, thread "Settle chapter 8's multimap judgment" (ledger S113), at the coordinator's request. It reads `notes/cells-of-structures.md` §§1, 5 against `notes/chapter8-brep.md` §7.9 and the history of the sheet. Argument level. I = ⟦D¹⟧.*

## Verdict

1. **The diagnosis of `cells-of-structures.md` §1 is right, and the break is PR 2991** (commit 67a60d21, 2026-12-22, "Signatures and cones as plain contexts; the core as a limit"). Before it, the sheet's (higher) read "Λ on cells: W ⊗ Dᵏ in place of W, with prescribed boundary maps and cells into ∀Δ.Φ". Here W ⊗ Dᵏ is the Gray tensor of contexts, a transfor shape computed by chapter 5's algorithm with a filler table. So a k-cell of cones was given in transfor form, with a filled square at each cell entry. The BREP row of the table said that 𝒦(W, ∀Δ.Φ) → Φ(W) is an equivalence at all levels. PR 2991 removed the transfor shapes and the filler tables. It defined a k-cell of cones as a cone with apex (W, ⟦Dᵏ⟧), which by (shape) is a multimap out of the list. From then on (higher) is (lift) at a list apex and says nothing about cells (§1 there).
2. **What §7.9 used.** Step 2's Lemma C: "the lax j-cells between maps ⟦Dᵐ⟧ → A are equivalent to (Dᵐ ⊗ Dʲ)-diagrams". It reads the cells of the residual A/⟦Dʲ⟧ ≃ L_j(A), a limit, in transfor form through the horn form. That reading is exactly what PR 2991 dropped. The other inputs are unaffected:
   - κ_n's inverse, now §8.0 item 3 (iii);
   - step 1's comparison of contexts (Theorem 6.6, R2 Part X, Theorem HSS);
   - Prop. P's reduction to disk pairs.

   The later removals of (a′) (PR 2633) and of (CEN) (commit a2812b2e) did not break it. Each time κ_n's inverse was derived again.
3. **Chapter 8's uses do not all follow from §5 as it stands.**
   - Chapter 8 needs p_{Dᵐ,Dⁿ} and the shape-pair row at every disk pair. It needs Lemma C at every (m, j) for the higher levels of the probe row. `mix` reads the row at D¹ ⊗ D¹.
   - §5's first clause gives only the pair (1, 1): Lemma C at m = j = 1, p_{1,1} and `mix`.
   - Every pair with m ≥ 2 or j ≥ 2 is a cell between structures of a cone with an entry of dimension ≥ 2. §5 leaves this case to its conjecture.
4. **§5's conjecture reduces to two statements (§2 below, argued).**
   - The first is the second case of §5 (a cell between last entries lifts, i.e. ⟦D^{j+1}⟧ is the tensor suspension of ⟦Dʲ⟧) at every j.
   - The second is the transport of a j-cell along a 1-cell of its boundary, with a connection-type filler, at every j.
   - With both, every disk pair follows. So do Lemma C and all of chapter 8's uses. Descent gives the second statement at j = 1 (`connections-from-descent.md` Propositions 1, 1′, 2). For j ≥ 2 it is open, and I expect the same construction to work.
5. **With descent along →, without §5.** I have neither a proof nor a countermodel (§3). The question reduces to one map. The interchange coherence gives q : ⟦D²⟧ → ΣI. Is q invertible? Descent computes the homs of ΣI, and nothing computes those of ⟦D²⟧.

## 1. The comparison that exists

The direction from a multimap to a square is a coherence. Take the tree T with a vertex g : (y ▸ z) carrying a cell β : g →₀ g′ in gap 0, and a nullary vertex f : ( ▸ y) carrying α : f → f′. The word is ⟦Θ_g⟧, ⟦Θ_f⟧. The shapes stand together after 0 objects, so the operation case gives a cell of the point g ∘ f of z with the boundary of the total cell of D¹ ⊗ D¹. Now instantiate:
- y := I, with α the generic arrow;
- z := A;
- β := a multimap u : (I, I ▸ A), with its first input as β's direction (by (shape)).

The result is a lax square of A with the sides of u. At A := I ⊗ I and u the universal multimap, this is c : ⟦D¹ ⊗ D¹⟧ → I ⊗ I. The lax square p is its inverse. This is `cells-of-structures.md` §4's "(nat) and the coherence rule go from a multimap to a square", written as one coherence.

## 2. Reduction of §5's conjecture

Write P(m, j) for: the j-cells between maps ⟦Dᵐ⟧ → A, relative to their boundary, are the (Dᵐ ⊗ Dʲ)-diagrams in A (Lemma C). P(m, j) for all m, j gives every p_{Dᵐ,Dʲ}, and with Prop. P every shape pair.

- **Reduction to j = 1.** By §5's second case, ⟦Dʲ⟧ is ⟦D^{j−1}⟧ ⊗ I with its two ends collapsed, and X ⊗ – preserves that pushout. So a j-cell between maps X → A is a map out of X ⊗ ⟦D^{j−1}⟧ ⊗ I that is constant on the collapsed part. That is a 1-cell between maps X ⊗ ⟦D^{j−1}⟧ → A, constant on a part of the boundary. So P(m, j) follows from P(·, 1) at the shape Dᵐ ⊗ D^{j−1} (by induction on j) together with the same pushout on the Steiner side. Strict associativity of Steiner's tensor identifies the results.
- **Reduction to disks.** For a pasting shape X = colim of disks (its cells attached along boundaries), [X, A] is the matching limit of the [Dᵏ, A]. Its 1-cells are then families of 1-cells of the pieces that agree on the overlaps. Entries are operations and cells of type ≡, so §5's first clause covers this step. Since ⊗ I preserves colimits, P(X, 1) follows from P(Dᵏ, 1) for k ≤ dim X.
- **The disk case P(k, 1).** A 1-cell κ : c → c′ between k-cells, as structures of the k-disk's cone, has two parts:
  - a 1-cell κ_∂ between their boundaries, given by P(∂Dᵏ, 1) and so by induction on k;
  - a top filler.

  Transport c along κ_∂. This gives c″, with the boundary of c′ and a connection-type square c → c″. That is the second statement of Verdict item 4. Then the filler is a (k+1)-cell c″ → c′ relative to the boundary, and the second case of §5 turns it into a 1-cell c″ → c′. The composite is κ. At k = 1 this is exactly §5's three-arrow decomposition.
- **Uniqueness.** The two sides are compared by (unit) at the cells, as §5 says.

What is not checked:
- that the transport at k ≥ 2 follows from (DESC) as it does at k = 1;
- that the composite's interchange cell is the given filler up to units, at every k. At k = 1, §5 argues this.

## 3. With descent alone

§5's second case at j = 1 says ⟦D²⟧ ≅ ΣI. Here ΣI is the lax pushout of ⊤ ← I → ⊤ (sheet §7). A map out of it is two points and a multimap (I, I ▸ A) whose ends are constant.
- **⟦D²⟧ → ΣI exists.** It is a 2-cell of ΣI, given by §1's coherence applied to the generic collapsed multimap.
- **The inverse ΣI → ⟦D²⟧ needs a collapsed multimap built from α.** That is the missing direction again.
- **What descent says.** Descent gives Hom_{ΣI}(s, t) ≃ I (`descent-and-what-it-gives.md` §4.4), and Fib(ΣI) by gluing. It says nothing about the homs of ⟦D²⟧, or about Fib(⟦D²⟧) apart from Lemma S, which assumes the answer.
- **(cells).** (cells) would decide whether q is invertible if the tensor disks could be mapped into ⟦D²⟧. That is again the question.
- **No countermodel.** The model of `cells-of-structures.md` §3 refutes descent. So the derivability of p from descent at → stays open.

## 4. Against the rewritten §5 (PR 3239)

*Added the same day. §§1–3 above read the earlier version of §5, which had two cases. The rewritten §5.1 gives, at each entry e of dimension j, a component k_e with the type of the interchange cell of κ with e, for every k and j. Here I check it on the disk pairs by writing out the types.*

**Verdict: every disk pair comes out, and so do Lemma C and chapter 8's uses, with one wording point.**
- §2's reduction and conjecture are no longer needed.
- §3 still stands, for descent alone.

*Which pair is which.* By (shape), a k-cell between maps W → U is a multimap (W, ⟦Dᵏ⟧ ▸ U). Take U := ∀Φ_j, the cone of a j-cell, whose structures on W are the multimaps (W, ⟦Dʲ⟧ ▸ A). Then k-cells of cones on W = ⊤ are multimaps (⟦Dᵏ⟧, ⟦Dʲ⟧ ▸ A). The word order puts κ first, so the tensor is Dᵏ ⊗ Dʲ, as in §5.1's table. So:
- p_{Dᵐ,Dⁿ} is the rule at k = m with Φ = Φ_n, at the generic target;
- Lemma C at (m, j) is the rule at k = m with Φ = Φ_j;
- every ordered pair is covered;
- W carries the other inputs.

*Orientation, (1, 1).* Steiner's tensor gives d(κ ⊗ r) = (κ⁺ − κ⁻) ⊗ r − κ ⊗ (r⁺ − r⁻). So the source of the top cell is κ⁻ ⊗ r followed by κ ⊗ r⁺, that is, c_r · (v ◃ κ). The target is κ ⊗ r⁻ followed by κ⁺ ⊗ r, that is, (u ◃ κ) · c′_r. This is §5.1's row, with κ first. ✓

*(2, 1).* Φ = (a, b, r : a → b), and K : k ⇒ k′ is a 2-cell of cones between 1-cells k, k′ : c → c′. The components are:
- K_a : k_a ⇒ k′_a and K_b : k_b ⇒ k′_b, which are 2-cells between the values;
- K_r, a 3-cell from (c_r ◃ K_b) ; k′_r to k_r ; (K_a ▹ c′_r). Both sides are 2-cells from c_r · k_b to k′_a · c′_r.

This is the top cell of D² ⊗ D¹. The data are c, c′, k, k′ and K, each with components at a, b and r. That is 15 cells, the Steiner basis of D² ⊗ D¹, {s₀, t₀, s₁, t₁, α} × {a, b, r}. Their types are the Steiner faces. ✓

*(1, 2).* Φ = (a, b, f, g : a → b, α : f → g), and k : c → c′ is a 1-cell of cones. The components are:
- k_a and k_b, which are 1-cells;
- the lax squares k_f : c_f · k_b → k_a · c′_f and k_g : c_g · k_b → k_a · c′_g;
- k_α, a 3-cell from (c_α ◃ k_b) ; k_g to k_f ; (k_a ▹ c′_α). Both sides are 2-cells from c_f · k_b to k_a · c′_g.

This is the top cell of D¹ ⊗ D², and again there are 15 cells, {0, 1, κ} × {a, b, f, g, α}. ✓

*All (k, j).* The recursion of §5.1 is on Φ for the entries and on the ends for the lower cells of Dᵏ. It produces one component for each pair of a basis cell of Dᵏ and a basis cell of Dʲ, each with the type of its Steiner face. (lift) and (unit) say that this description and the multimap (⟦Dᵏ⟧, ⟦Dʲ⟧ ▸ A) agree, which gives p and its inverse at every pair. With Prop. P this covers every pair of pasting shapes. So chapter 8 §8.0 item 3 (iv) is derived again, and so are §7.9's Lemma C and `mix`, once the rule is adopted.

*The wording point.* §5.1 says that the faces of r at the ends of κ are moved along υ₀ ∘ [c₀] ≡ c₀. The side faces need the same. In the type of k_α, the faces f ⊗ κ and g ⊗ κ are interchange coherences of f[υ₀] with κ = [k₀]. The diagram needs the components k_f and k_g there. The two agree by the cell υ₀ ∘ [k₀] ≡ k₀ of (lift) at Φ₀, whose component at f is exactly that interchange cell. So the text should say "the faces of r, at the ends of κ and along κ, are moved along the cells of (lift) at Φ₀". The alternative is to write the type with k_f and k_g directly. Neither changes what is accepted. Both make the assembled data a (Dᵏ ⊗ Dʲ)-diagram only up to these ≡ moves, which is how §7.9 reads it.
