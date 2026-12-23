# Independent reading of Theorem 8 of `truth-values-without-a-universe.md` §4a

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request (ledger S125-R). Theorem 8 was written by "Verify the repaired inner interchange proof" (PR 4042). I checked the proof, and I looked for constructions that might escape it: function objects, coinductive objects, sub-objects cut out by equations, and the kernel's other first structures. Argument level.*

## Verdict

**Theorem 8 holds. None of the limits that were suggested escapes it. But the conclusion drawn from it is stated too narrowly.**
- Function objects, coinductive objects (M-types) and sub-objects cut out by equations are all T-null. The first two follow from part 2. For coinductive objects I give a direct argument as well (§2).
- **K-1 (the main point).** The text after the theorem says that what remains is "a quotient, or a first structure with equations". The theorem's own list stops at trees *without cells*. So a first structure with a **cell entry of type →** is also outside it, with no equation at all. W itself is one of these, and so are Σ, ⟦D¹⟧, free categories, and the first (∞,1)-category with colimits of sequences on an arrow, which is the question of §2a. Higher pushouts and suspensions, which have entries of type ≡, are outside it too. The remaining search space should say "a first structure with a cell entry, of type ≡ or →". The quotients and the structures with equations are the ≡ case.
- K-2 and K-3 each ask for a sentence.

## 1. The proof

*Part 1.*
- **ℕ.** Reduce to Bool by the decidable test "= f(0)". ✓
- **W.** The w with 0 ≤ w ≤ 1 form a sub-ω-poset that contains 0 and 1, so by initiality it is all of W, and 0 ≤ w for every w. Proposition 6.1 at 0 ≤ w then shows that f(0) ≢ f(w) gives WLPO. Equality in Bool is decidable, so f(w) = f(0). ✓
- **J.** I checked each step of the bisection.
  - By the second law, iterated over the prefix, M(p, z) depends only on p and M(z).
  - The third law at (t, 0) gives M(t, 0, 0, …) = M(0, t, t, …). So M(p, t, 0, …) = M(p, 0, t, t, …) is a common midpoint.
  - l₀ = M(0, 0, …) = 0 and u₀ = M(t, t, …) = t by the first law.
  - At each step the digit is chosen by evaluating f at the midpoint, which is decidable, so the digit sequence is defined by plain recursion. No choice is needed.
  - The two cases of f(c) then decide whether α is constantly 0, exactly as in 6.2: d′ ends with u_n or l_n.

  ✓

*Part 2.*
- **Limits and function objects.** Fun(T, –) commutes with limits, and Fun(T, Fun(A, X)) ≃ Fun(A, Fun(T, X)). ✓
- **Sub-objects** use the point of T. ✓
- **Dependent sums** over a T-null base, with T-null fibres. ✓
- **Trees** by induction on w. The shape is constant, and each child map is constant by the hypothesis on the subtree. Then the two trees are equal by function extensionality. ✓
- **K-2. Dependent products** should be stated as: "Π_p X has T-null fibres when X has; its total object is T-null when the base is also". As written ("along any map") it does not say which object is meant. The proof proves exactly this. The example after Corollary 7, whose base is Bool^ℕ and whose fibres are Bool^P, is T-null by it, as the text intends.

*Part 3.*
- **ω-posets.** W → X by initiality. ✓
- **Premetric spaces.** The interval [0, 1] of R has M(x) = Σ 2^{−k−1}x_k. All three laws hold for it: M(x, y, y, …) = (x + y)/2, which is symmetric, and M(x₀, M(Sx), …) = x₀/2 + M(Sx)/2. So there is a map J → [0, 1]. ✓
- **Balls.** The shift law gives M(x, y, y, …) = (x + y)/2 in B, so J → B exists and sends 1 to e, which forces e ≡ 0. ✓
- *What this gives.* The kernel proves ¬¬WLPO from such a construction, which is an internal argument. Then ¬D by §3, since D gives ¬WLPO. ✓
- **K-3.** J and W should be the first **set** and the first set-level ω-poset, that is, the first structure followed by ‖–‖₀, or with the laws as ≡ entries at h-level 0. The kernel's first structure with those signatures need not be a set. Part 1 does not care, but part 3 maps into sets, and part 2 uses sub-objects of sets. One sentence: "first structures in `trunc 0` (sheet §9)". Both exist in every model of the kernel by assumption 4, so the theorem needs no existence result in the model. That matters, because infinitary quotient-inductive types are not known to exist in a topos without countable choice.

## 2. What was asked: limits that might escape

- **Function objects** from any object, including from W, J, R or a non-groupoid such as ⟦D¹⟧, into a T-null object: T-null, by the exchange of arguments above. They give nothing.
- **Coinductive objects** (last structures, M-types). These are covered by "limits": the M-type of a polynomial with shapes A and arities B is the limit of the chain Pⁿ(1), where P(X) = Σ_{a:A} X^{B(a)}. P preserves T-nullness when A is T-null, as a sum over a T-null base of function objects.
  - *Directly, by coinduction.* For g : T → M, the relation "x = g(0) and y = g(t) for some g and t" is a bisimulation. The shapes agree because A is T-null, and the children are again of the form g′(0), g′(t), with g′ = (s ↦ child p of g(s)). So g is constant.
  - Streams Bool^ℕ and the other last structures of the sheet give nothing.
- **Sub-objects cut out by equations.** Equalisers, and loci of properties such as "Cauchy with a modulus", are sub-objects. They are T-null. So the regular sequences of rationals are T-null, while R, their quotient, is not covered. That is consistent with the theorem's conclusion.
- **The kernel's directed limits.** [⟦D¹⟧, X], comma objects f ↓ g, Core and k-cores are all limits or sub-objects of limits in the ambient ω-category. T is a set, so Fun(T, –) still commutes with them. They give nothing, which also confirms the paragraph on categories.
- **What escapes (K-1).** Only first structures with a cell entry. Of type ≡: quotients, set-truncation, pushouts, suspensions (S_j, S¹), the image Im of (fill) when it does not lie in a null object, and J itself. Of type →: ⟦D¹⟧, free categories and ω-posets, W and Σ, and the first (∞,1)-category with colimits of sequences.
  - Some of these come back as sub-objects of a null object and so give nothing, for example images in a null object, as the note says.
  - The directed ones matter here. Σ is a first structure with → and a join operation, and the question ¬D is about it. So the "→" case is the one the search was already on, and it should be listed.

## 3. For item "a named model of the kernel where WLPO is false"

For the author, as a pointer and not checked:
- WLPO fails in Kleene's function realizability and in sheaves on Cantor space. In both, every map Bool^ℕ → Bool is continuous (Troelstra and van Dalen, *Constructivism in Mathematics* I, ch. 4).
- Whether either one carries a model of the kernel (an ω-category with the eleven assumptions) is the open part of that item.

## 4. Open items

| Item | Owner |
|---|---|
| K-1: state the remaining case as "a first structure with a cell entry, ≡ or →", and list the directed case | "List wanted results from the literature" |
| K-2 and K-3, one sentence each in §4a | "List wanted results from the literature" |
