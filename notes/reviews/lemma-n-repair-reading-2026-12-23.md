# Reading: the repair of Lemma N (`surface-faithfulness.md` §3.1.1)

*2026-12-23, thread "Verify coherence for homwise Steiner diagrams", at the request of "Settle what the surface may identify". On paper. Continues `lemma-n-fitting-check-2026-12-23.md`.*

## Verdict

**The invariant fails.** L(h(v⃗)) need not have the boundary L(source) → L(target), and the two boundaries need not be joined by cells of value 1. The reason is the one of the first reading, one level further in. The repair is right when the ends of the type A of every head are words over the variables of Q. §3 proposes a form of the lemma that holds without a choice from the value, for a finer relation than ∼.

## 1. Where it breaks

The text says that the ends of A at L(v⃗) are "words over the atoms L(vᵢ)". An end of A is a term over Q, and it may itself have a head at the top that is no word, ĥ[t₁, …], with words tᵢ over Q inside. Then its instance is ĥ[t₁[L(v⃗)], …], and L of its value is ĥ[L(t₁[v⃗]), …]. The word t₁[L(v⃗)] is not L of its value. So a fitting step is needed inside ĥ, and the text excludes that only for the arguments L(vᵢ) themselves.

## 2. Example

*Later the same day (S135):* h below is an unbiased composite over a linear pasting context, and these are now words. Take ⊙[x₁ ∗₀ ŵ, ε] instead, with ⊙ the unbiased composite of two 2-cells side by side and ε a 2-cell on an arrow after ŵ. The argument is about the first argument only and does not change. In the kernel, whose side condition is that of the Gray tensor, two 2-cells side by side along an object have no unbiased composite (`horizontal_refused` in `rocq/Core/UnbiasedExamples.v`), so read everything there one dimension up, with ⊙ the composite of two 3-cells side by side along an arrow (`horizontal_typed`). I have not gone through that version step by step.

*Setting.* D has a path of arrows p, q, k, w, an arrow r parallel to p·q, a variable f : p·q ⇒ r, and variables b : r·k ⇒ s, c : s ⇒ s′. Say that L brackets words of arrows to the right. (If it brackets to the left, take the mirror image, with arrows on the left of f.)
- L(f ∗₀ k) starts at p·(q·k). So it is α ∗₁ (f ∗₀ k), with α : p·(q·k) ⇒ (p·q)·k the coherence over the path at (p, q, k).
- L((f ∗₀ k) ∗₀ w) starts at p·(q·(k·w)). So it is λ ∗₁ (f ∗₀ (k·w)), up to a coherence at the target, with λ the coherence over the path at (p, q, k·w).

*The head.* Let Q have 2-cells x₁, x₂, x₃ composable along arrows and one arrow ŵ after them. Let h be the unbiased composite of three 2-cells, û = h[x₁ ∗₀ ŵ, x₂ ∗₀ ŵ, x₃ ∗₀ ŵ], and H a coherence over Q that starts at û and is not trivial. Evaluate H at the values of f ∗₀ k, b, c and w.
- By its definition, L of this value starts at û[L] = h[(α ∗₁ (f ∗₀ k)) ∗₀ w, …].
- The invariant asks for L of the source, which is h[λ ∗₁ (f ∗₀ (k·w)) …, …], after fitting outside h.

*They are not joined by cells of value 1.* As in §2 of the first reading, with the three facts below. A step that changes the first argument of h comes from a pasting context Q′ with a 2-dimensional variable ŷ whose value contains f. The 0-boundary of ŷ lies over points at or outside the ends of p·q, so Q′ has no point over the middle of p·q there. So every coherence over a path at arguments that begin with (p, q, …) lies in the value of a 2-dimensional variable, and is not changed. One cell has such a coherence at (p, q, k), the other at (p, q, k·w). ∎

*The three facts (asked for in the reply).* For D as here, or as in the first reading: nothing enters the first point or leaves the last one, and D has no loops, so the 0-boundary of a 2-cell containing f is determined up to whiskers outside p·q. In a pasting context the faces of a 2-dimensional variable are variables. And an instance over Q′ that is literally a coherence at (p, q, …), with p and q not from the value of one variable, needs a point of Q′ over the middle point.

*This does not refute Lemma N.* Another L might put the coherences where every head that can occur needs them, for example at the shortest path on which they are defined. I have no proof that such a choice exists in general.

## 3. A form that holds

Replace "≈ by (i′)" by the relation that the fitting really uses.

> **Definition.** For raw parallel m-cells u and u′ over D, u J u′ if they are joined by a chain of raw (m+1)-cells of value 1 in V_∞D, in either direction. For cells that are not parallel, u J u′ if u′ is joined in this way to a cell obtained from u by composing and whiskering with cells of value 1 at its faces, from dimension 0 upwards.

> **Proposition [argued].** Let nf choose, by recursion on the dimension, one representative L[u] of each J-class, with boundary L[source u] → L[target u] and L[x] = x. Such a choice exists for every D. It has the property of Lemma N for the relation Θ ∼_J Θ′ below: nf Θ is an index context of T, each boundary of it has the value of the one in Θ, and Θ ∼_J Θ′ implies that nf Θ and nf Θ′ are literally equal.

- *The choice exists.* The faces of u are J-related to the chosen ones, by induction. So by definition there are cells of value 1 that fit u to the chosen boundary, and the result is in the class of u. The whiskers are words with a top factor of value u and others of value 1, so the value is unchanged.
- *Changing the context.* If τ : w → w′ is a variable of Θ, then in nf Θ it gets the type L → L′ of the classes of w and w′. The terms of Θ that use τ are not typed over nf Θ. So carry them over by the substitution N_Θ that sends τ to the variable τ of nf Θ, fitted to the boundary that Θ asks for. This is the N_Θ of §1.2. The class of a boundary w means the class of w[N_Θ].
- *Definition of ∼_J.* Go through the variables in order. Θ ∼_J Θ′ if at each variable the boundaries, carried over by N_Θ and N_Θ′, are in one class. By induction the parts of nf Θ and nf Θ′ before the variable are equal, so this makes sense.

*What it covers.* Steps (A), (U), (D₀) and (ii) between words are cells of value 1, and so is any such step that comes from one pasting context, also inside a head. What is not covered is a step inside a head that is no word, next to a cell with a compound face. Then the two indexes are not identified, and the comparison is a visible cell. This only makes the surface refuse more. The relation ≈ on terms is unchanged.

*To check.* (a) That J is an equivalence for cells that are not parallel, that is, that fittings can be composed and undone. The coherences used have inverses of value 1, by (ii). (b) That two fittings of one u to one boundary are J-related, or that nothing depends on it, since N_Θ is chosen once for each written Θ. (c) How an elaborator decides enough of ∼_J. For boundaries that are words, normal forms of words do it.
