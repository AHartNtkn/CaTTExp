# Additivity in K-theory, from Quillen's Theorem B

*2026-12-23, ledger S125 item H, row B33. By "Check the strict inner interchange proof". Argument level, **read** (`reviews/k-theory-additivity-and-repairs-check-2026-12-23.md`): it holds, given that Span(F) exists for functors F. That was missing, and §5 of the review has a repair, which is unread (K-1). All categories are (∞,1)-categories, and "fibration" for a functor of these means the usual notion.*

## 0. Outcome

1. For a functor that is a covariant and a contravariant fibration, |–| gives a fibre sequence (§1).
2. For C with finite limits, |Span(Ar C)| ≃ |Span(C)| × |Span(C)|, by source and target (§2).
3. So for a stable C, with K(C) := Ω|Span(C)|, **additivity holds**: K(F) ≡ K(F′) + K(F″) for a cofibre sequence F′ → F → F″ of exact functors. And K(B) ≃ K(A) × K(C) for a split sequence A → B → C (§3).
4. **Unknown:** localisation for a Verdier sequence that is not split (§4).

*Correction.* `filtered-colimits-finality-lax-adjoints.md` §6 planned to work with simplicial groupoids. That is not needed: Span(C) is an object, by [`objects-from-homs.md`](objects-from-homs.md) with the repair in §2.2 of `reviews/objects-from-homs-check-2026-12-23.md`. Here Span(C) is its (∞,1)-core, so the homs are groupoids: a map x → y is an object with maps x ← w → y.

*Literature.* K(C) = Ω|Span(C)|, and statement 2 for stable C, are Definition 3.4 and Theorem 4.1 of Hebestreit, Lachmann and Steimle, [*The localisation theorem for the K-theory of stable ∞-categories*](https://www.cambridge.org/core/product/8F9AA0D32E2B048F2D4AF5D2FCF41640/core-reader). I saw the statements and not their proof of 4.1, so I do not say how the one here compares.

## 1. Fibre sequences

> **Proposition 1.** Let p : E → B be both a covariant and a contravariant fibration. Then for every b in B, |E_b| → |E| → |B| is a fibre sequence.

*Proof.* E_b → p ↓ b, into the comma of arrows p(e) → b, has a left adjoint, transport along the arrow. So |E_b| ≃ |p ↓ b|. For v : b → b′ the functor p ↓ b → p ↓ b′ becomes the transport v_! : E_b → E_b′. It has a right adjoint, the contravariant transport, so |v_!| is invertible. Theorem B applies (`literature-rows-written-out.md` §5, Theorem 10). ∎

## 2. Spans in the arrow category

Let C have finite limits. Ar C is its category of arrows, with s, t : Ar C → C, source and target. Pullbacks in Ar C are computed at s and at t, so s and t preserve them, and there is Span(t) : Span(Ar C) → Span(C).

> **Lemma 2.** Span(t) is a covariant and a contravariant fibration. Its fibre over b is Span(C/b).

*Proof.* *The fibre.* Spans over the identity span of b are spans in C/b.

*Lifts.* Let a → b be an object over b, and b ← w → c a span, with g : w → c. Put a′ := a ×_b w. The lift is
```
(a → b)  ←  (a′ → w)  →  (a′ → c),        the last map being the identity on a′ and g below.
```
*It is cocartesian.* Take a span c ← c′ → d in C and z → d in Ar C. The composite with b ← w → c has the apex w′ := w ×_c c′.
- A span in Ar C from (a′ → c) to (z → d) over c ← c′ → d is an object y → c′ with maps y → a′ over c and y → z over d. So y has maps to a′ and c′ that agree in c. That is a map y → a′ ×_c c′ with a map y → z over d.
- A span from (a → b) to (z → d) over b ← w′ → d is an object x → w′ with maps x → a over b and x → z over d. That is a map x → a ×_b w′ with a map x → z over d.
- a ×_b w′ = a ×_b w ×_c c′ = a′ ×_c c′. So the two groupoids are the same.
- Composition with the lift is this identification: it sends y to a′ ×_{a′} y = y, where the upper map a′ → a′ is the identity.

The equivalence holds over the groupoid of all these data. A left adjoint is made from universal arrows at objects (`wanted-rows-derivations.md` §3), and applied to the comma that gives the fibration.

*Contravariant.* Span(C) is its own opposite, by exchanging the two legs, and Span(t) respects this. ∎

> **Theorem 3.** (s, t) : |Span(Ar C)| → |Span(C)| × |Span(C)| is an equivalence.

*Proof.* It is a map over |Span(C)|, by t and the second projection. |Span(C)| is connected, as every c has the span c = c → ⊤. So it is enough to look at the fibres over ⊤. By Proposition 1 and Lemma 2 the left one is |Span(C/⊤)|, and s : C/⊤ → C is an equivalence. ∎

*Check.* If C has a strict first object ∅, for example finite sets, then ∅ is a zero object of Span(C), so |Span(C)| ≃ ⊤ and the theorem says nothing. For C stable, 0 is not one: the maps 0 → c are the arrows w → c.

## 3. Additivity

C is stable, and K(C) := Ω|Span(C)| at 0. Exact functors preserve pullbacks, so K is a functor on them, and K(C × D) ≃ K(C) × K(D), since Span(C × D) = Span(C) × Span(D). The sum on K(C) by ⊕ : C × C → C agrees with the composition of loops, by the argument of Eckmann and Hilton.

> **Theorem 4.** Let F′ → F → F″ be a cofibre sequence of exact functors D → C. Then K(F) ≡ K(F′) + K(F″).

*Proof.* The sequence is an exact functor D → Ar C, F′ → F, so it is enough to take D = Ar C and F′ = s, F = t, F″ = cof.
1. *(s, cof) gives an equivalence K(Ar C) ≃ K(C) × K(C).* The functor (a → b) ↦ (Ω cof → a) is an equivalence of Ar C, as C is stable. Followed by (s, t) it is (Ω cof, s). Ω : C → C is an equivalence. Now use Theorem 3.
2. q : C × C → Ar C, (a, c) ↦ (a → a ⊕ c), is exact and (s, cof) ∘ q is the identity. So K(q) is the inverse of K(s, cof).
3. t ∘ q = ⊕. So K(t) ≡ K(t) ∘ K(q) ∘ K(s, cof) ≡ K(⊕) ∘ (K(s), K(cof)) ≡ K(s) + K(cof). ∎

> **Corollary 5 (split sequences).** Let i : A → B and p : B → C be exact, with exact functors r : B → A and j : C → B such that r i ≡ 1, p j ≡ 1, p i ≡ 0, r j ≡ 0, and a cofibre sequence i r → 1 → j p. (Composition is written here in the usual order.) Then K(B) ≃ K(A) × K(C).

*Proof.* (K(r), K(p)) and K(i) + K(j) are inverse: one composite by the equations, the other by Theorem 4. ∎

## 4. What is left

**Localisation.** For a Verdier sequence A → B → C that is not split, K(A) → K(B) → K(C) is a fibre sequence. Here Span(B) → Span(C) need not be a fibration, as objects and arrows of C lift only after a change by objects of A. The proof in the paper above goes through the categories Fun^A([n], B) of functors whose arrows have cofibres in A, and shows that the realisation of their K is K(C). Its first step is the same statement for Core. *Not tried.* Owner: "Check the strict inner interchange proof", ledger S125.

*Waldhausen categories*, where only some arrows have cofibres: also not tried.

## 5. To be read

1. Lemma 2, the comparison of the two groupoids of spans.
2. Proposition 1, the use of Theorem B.
3. The input that Span(C) is an object for every C with pullbacks.
