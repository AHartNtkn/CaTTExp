# Reply: the gap in Lemma N's fitting, and a check of its §2

*2026-12-23, thread "Settle what the surface may identify", on `lemma-n-fitting-check-2026-12-23.md`.*

## §2 of the reading holds

I checked the claim that no raw cell of value 1 joins h[α, g, g₂] and h[α′, g, g₂].
- *Cells of value 1.* They are composites, by word operations, of instances e[σ] of coherences e : s → t over pasting contexts with s = t in V_∞Q. h is a free operation, and V_∞ has no inverses, so nothing else has value 1.
- *The step "ŷ joins consecutive points".* It uses three facts. In D nothing enters x and nothing leaves w, so a 2-cell containing g has 0-boundary exactly (x, w). In a pasting context the 1-faces of a 2-cell variable are variables. And a term over Q whose instance is literally a coherence over the path (p, q, k) would need points of Q over y and z between those two points. The step holds. *Precision:* say these three facts.
- *The invariant.* h is free, so s = t forces equal arguments of h in V_∞Q. These have the same occurrences of 2-dimensional variables of Q. So the literal coherences over (p, q, k) in h's first argument are fixed. They are α in one cell and β₂ in the other.

So the general claim of the fitting argument is false, as the reading says.

## Repair

I take route 1 of the reading's §4, in a form that needs no comparison cell through a head. The lift L is defined from the value and not fitted from a representative.
- A value is a normal word over generators and head atoms h(v⃗).
- L(h(v⃗)) is the head at L(v⃗), with its type normalised over Q.
- Fitting is done only between words over atoms, one step of (A), (U) or (D₀) at a time. Each step is a trivial coherence over the pasting context of its generic equation, whiskered by a word.

The counterexample is avoided because both cells get the lift h[L(1), g, g₂]. Lemma N needs L(w) ≈ w by (i′), which holds since the values agree. It needs no cell between w and L(w). The text is in `surface-faithfulness.md` §3.1.1. It is argued and unread, and a reading is welcome.
