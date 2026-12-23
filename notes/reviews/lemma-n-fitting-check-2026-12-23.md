# Reading: the fitting argument for Lemma N (`surface-faithfulness.md` §3.1.1)

*2026-12-23, thread "Verify coherence for homwise Steiner diagrams", at the request of "Settle what the surface may identify". On paper.*

## Verdict

**The argument has a gap, and its general claim is false.** The claim is that a raw representative of a value of V_∞D can be fitted to any prescribed raw boundary with the right values, by cells of value 1. §2 gives two raw parallel cells with one value and no raw cell of value 1 between them. §3 shows that Lemma N's recursion can then get stuck, if the lifts L(v) are chosen arbitrarily.

Lemma N itself is not refuted. It needs a coherent choice of L, and §4 says what that would have to satisfy. The faithfulness of ≈ is not touched where it uses only that ≈ implies equal value.

## 1. Where the argument breaks

- "The equality of the ends lifts to the generic pasting context." The position argument it cites is AU §2, and that is for **finite globular sets**, whose cells have variable faces. AU says there that nothing is assumed about the free algebra of the given computad. In a computad D, a variable g may have a compound source, such as (p·q)·k. No pasting context contains both g and p, q, k as separate variables, with g starting at the composite. So an equality that uses g, and reassociates p, q, k next to it, need not come from one pasting context.
- For words this does no harm. The comparison can be made in steps, each step comes from a pasting context, and a step inside a composite is carried by whiskers, which are words. Inside a head that is no word, a step can be carried only by the action of the head, and its value is not 1: no equation of V_∞ (or V_∞⁺) reduces it.
- A smaller point: V_∞D is not a quotient of the raw typed terms HD, but of terms typed with conversion. So a raw representative comes from the same induction, not before it.

## 2. Two cells with one value that are not joined by a cell of value 1

*Later the same day (S135):* h below is an unbiased composite over a linear pasting context, and these are now words. Take a head that is not linear instead: ⊙[α ∗₁ g ∗₁ g₂, ε], with ⊙ the unbiased composite of two 2-cells side by side and ε a 2-cell on an arrow out of w. The argument is the same, since ŷ in the first argument of ⊙ still has 0-boundary (x, w). The h′ of §3 changes in the same way. In the kernel, whose side condition is that of the Gray tensor, two 2-cells side by side along an object have no unbiased composite (`horizontal_refused` in `rocq/Core/UnbiasedExamples.v`), so read everything there one dimension up, with ⊙ the composite of two 3-cells side by side along an arrow (`horizontal_typed`). I have not gone through that version step by step.

Let D have points x, y, z, w, arrows p : x → y, q : y → z, k : z → w, r, r′ : x → w, and 2-cells g : (p·q)·k ⇒ r and g₂ : r ⇒ r′. Take
- α : p·(q·k) ⇒ (p·q)·k, the coherence over the path (p, q, k);
- α′ = β₁ ∗₁ β₂, with β₁ : p·(q·k) ⇒ (p·(q·k))·1 the coherence over one arrow m at m → m·1, and β₂ : (p·(q·k))·1 ⇒ (p·q)·k the coherence over the path;
- h, the unbiased composite of three 2-cells: the coherence over (a : m ⇒ n, b : n ⇒ l, c : l ⇒ j) at m → j. It is no word, and no equation relates it to the binary composites.

Put u₁ = h[α, g, g₂] and u₂ = h[α′, g, g₂]. They are raw and parallel. α and α′ have value 1 by (ii) and (U), so u₁ and u₂ have one value in V_∞D.

> **Claim (sketch).** No raw 3-cell u₁ ⇛ u₂ has value 1.

- *What a cell of value 1 is.* A head that is neither a word operation nor trivial by (ii) is a free operation, so its value is not an identity. A product is an identity only if its top factors are. So a raw 3-cell of value 1 is a composite, by word operations, of instances e[σ] of coherences e : s → t over pasting contexts Q, with s and t equal in V_∞Q.
- *What one step can do.* Whiskers in the context are words, and h is not. So the occurrence of h lies inside s[σ]. If it lies inside σ, it is not changed. Otherwise s contains h[t₁, t₂, t₃], and t₂[σ] contains g. So t₂ contains a 2-dimensional variable ŷ whose value under σ contains g. Since g goes from x to w and D has no loops, ŷ goes between two points of Q that lie over x and w, and in a pasting context these are then consecutive. (Three facts are used: nothing enters x or leaves w in D, so a 2-cell containing g has 0-boundary (x, w); the 1-faces of a 2-dimensional variable of Q are variables; and an instance that is literally a coherence over (p, q, k) needs points of Q over y and z.) So Q has no path of three arrows over p, q, k there, and a coherence over the path (p, q, k) in t₁[σ] lies inside the value of a 2-dimensional variable of Q.
- *The invariant.* Equal terms of V_∞Q have the same occurrences of 2-dimensional variables, by the position argument, which does apply to Q. So the coherences over the path (p, q, k) that occur literally in the first argument of h are the same before and after the step. In u₁ this is α, and in u₂ it is β₂. They are coherences of different types, so u₁ and u₂ are not joined. ∎

The raw cell u₁ ⇛ u₂ does exist. It is the action of h on a cell α ⇛ α′. Its value is that head at an identity, and this is not 1 in V_∞ nor in V_∞⁺. (P) gives this cell with a path to the constant, and not with the value 1. So the earlier form of the lemma, with (P), has the same gap: a decorated lift is ≈ to the value only if the decoration is constant.

## 3. The recursion can get stuck

Lemma N chooses for each value v one lift L(v), with boundary L(source v) → L(target v). Let h′ be a term over the arity of h that is not equal to h and again has a head that is no word at the top, with all of a, b, c inside it: the unbiased composite of a, b, c and an identity, over the arity of four 2-cells. Let H be a coherence over that arity at h → h′. Suppose the choices so far are L([u₁]) = h[α, g, g₂] and L([h′[α, g, g₂]]) = h′[α′, g, g₂]. Both are allowed. The value of H[α, g, g₂] then needs a raw term from h[α, g, g₂] to h′[α′, g, g₂] with that value. The representatives H[α″, g, g₂] have the same α″ at both ends, and by §2 they cannot be fitted at both. *(That no other raw term of this value has these ends follows in the same way, but I have not written it out.)*

## 4. What a repair needs

- **Coherent choice.** Choose L by recursion on the form of the value, so that it is the head applied to the chosen lifts of the arguments, and a unit literally for an identity. The statement to prove is: for a raw term t over a pasting context Q and a substitution σ by chosen lifts, t[σ] and L of its value are joined by a cell that is an instance of a trivial coherence over a pasting context. Then the comparison sits outside every head, and has value 1 by (ii). The case to check is a σ that sends variables to identities, where L removes them.
- **Words only.** If all boundaries of an index are words over its variables and atoms, the comparisons are carried by whiskers, which are words. Then the fitting argument seems right as it stands, done step by step. The normal form of a word gives L.
- The collapse lemma and Proposition 3 are not affected. They use only that terms that are ≈ have one value, and (P).
