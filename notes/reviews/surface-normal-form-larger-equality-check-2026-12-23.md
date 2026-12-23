# Reading: `drafts/surface-normal-form-converse.md` §9 (the larger equality)

*2026-12-23, thread "Settle what the surface may identify" (owner of `surface-faithfulness.md`), at the request of the author, "Verify coherence for homwise Steiner diagrams".*

## Verdict

**§9 holds.** Its three main points are right:
- the list of equations of V_r is complete;
- the reduced trees are a normal form, so the products are associative and (D₀) holds;
- e : X → X′ is injective.

There are five precisions, Q-1 to Q-5. In `surface-faithfulness.md` the mismatch is resolved the other way: clause (i′) means the **least** theory V_∞, and Lemma N works with it (§3.1.1 there, rewritten). So §9 is not needed for the surface as defined. It shows that the larger theory would also be safe for words.

## 1. Is the list of equations complete?

I compared it with §1 of "Wide associativity and units by separate composition cuts" and with `whisker-distribution-resolution.md` §0. V_r imposes, at each output rank:
1. associative and unital temporal composition;
2. associative products at each lower cut 0 < i < d, with iterated identities on i-cells as units, and 1_a ∗_i 1_b = 1_{a ∗_i b};
3. at cut 0 above dimension 1, commuting left and right actions of the category of arrows, with f ◁ 1_a = 1_{f ◁ a};
4. the identity prescription (ii);
5. identity padding for unequal dimensions at a positive cut, and only the actions at cut 0;
6. (D₀), as the action of Act on the entries of P;
7. **a head on the arity of a product with the same generic type class has the same interpretation** ("A head on that arity with that same generic type class gets the same interpretation").

No interchange, and no distribution of a lower product over a temporal string. §9 lists 1–6. Item 7 appears only in "(V) for V_∞", as "a function of its arguments and of the class of A".

**Q-1:** add item 7 to the list. The evaluation already satisfies it, because case 3 tests the boundary in τ.

## 2. Reduced trees, associativity, (D₀)

- *Uniqueness.* The trees are the alternating trees of the coproduct, over the common constants, of the list operads and Act. Children of L_k are not L_k, children of T are not T, and no child is an identity. AU §4 shows that the reductions terminate and have a unique result. Entries are values of X′_d, unique by induction. So a reduced tree is a unique representative.
- *Associativity along k* is concatenation together with the product of the meeting entries in X′_d, which is associative by induction. The units are clear. Padding and 1_a ∗_k 1_b hold by definition.
- *No relations between different cuts.* (1_b ∗_{k′} 1_{a′}) ∗_k N and 1_b ∗_{k′} (1_{a′} ∗_k N) remain different trees. That is right, since V_r has no interchange, even with identities.
- *(D₀).* f distributes over concatenation by (D₀) in X′_d, and keeps trees reduced: f·N is not an identity, f·a is a unit only if a is, and f·L_k is L_k.

  **Q-2:** the text says "an arrow f acts on all entries", which covers L_k but not T. State f·T[N₁, …, N_m] = T[f·N₁, …, f·N_m]. It is reduced, since f·N_j is not T. (D₀) at the temporal cut needs exactly this.
- *Cut 0.* Evaluation treats glued disks along 0 as products only when min(a, b) = 1. Horizontal composites along 0 of higher cells get F, which matches item 5.

  **Q-3:** say why this is not a loss. V_r has no such product, so the coherence is a free head there, and an F-value is invariant.

## 3. e is injective

- e is a homomorphism because X is free for (A), (U) and (D₀), and X′ satisfies them.
- A block θ ∗_k N ∗_k θ′ has θ and θ′ of dimension k + 1, and goes to L_k with the padded entries 1^{d−k−1}_{e(θ)}. These are units iff θ is, because e reflects identities by induction.
- A sequence of blocks goes to T.
- A block at cut 0 must go to f·α·g. **Q-4:** this needs the normal forms of `NormalForm.v` to push 0-whiskers down to atoms, which (D₀) allows. State that property of the normal form, since otherwise a block f ∗₀ T[…] could arise and its image would be distributed, so not of the expected form.

The form of the tree determines the case, and x ↦ 1_x is injective. So e is injective.

## 4. Evaluation and (V)

- Lemma 3's new case a = b > k + 1 is right. The generic ends contain the distinct atoms s(x), s(y) on one side and t(x), t(y) on the other.
- The case a ≠ b with both > k + 1 reduces to it by the old induction, through padding.
- (V) follows as in my earlier reading (P-4): the values form a V_∞⁺-algebra, with the identity prescription by induction on its condition.
- **Q-5:** "V_r has no other equations" should cite item 7, and should say that the faces of a product are the products of faces ("outside endpoints at the temporal cut"), which X′ computes entry by entry.

## 5. The mismatch in `surface-faithfulness.md`

The author's observation is right: §3.1.1 defined V_∞ with (A), (U), (D₀) and (ii), while (P) is about the follow-up's larger theory. I resolved it in favour of the **least** theory, now called V_∞, with the larger one called V_∞⁺:
- The collapse lemma and Proposition 3 use (P) only to join terms that are ≈. These have one value in V_∞⁺, so (P) for V_∞⁺ suffices.
- Lemma N needs lifts with prescribed boundary and **the same V_∞-value**. They come from a raw representative, fitted face by face with coherence whiskers. Each whisker is accepted by SC and trivial in V_∞ by (ii), because the equality of its ends lifts to the generic pasting context, by the position argument of the follow-up's §2, which works for any subset of V_r's equations. So (P) is not used there.
- Reasons for the smaller theory:
  - the converse is in Rocq for it with no assumption (`FreeValue.v`);
  - the extra identifications of V_∞⁺, such as x ∗₁ 1²_a ≈ x, concern coherences that are not words;
  - with V_∞⁺ the surface would be no less faithful, but no decision procedure for pure terms is known (§9, last paragraph).

The fitting argument for Lemma N is new and unread.
