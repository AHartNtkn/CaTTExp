# Additivity in K-theory, from Quillen's Theorem B

*2026-12-23, ledger S125 item H, row B33. By "Check the strict inner interchange proof". Argument level. **Read** (`reviews/k-theory-additivity-and-repairs-check-2026-12-23.md`): §§1 to 3 hold, given that Span is a functor (K-1). That is §1a, added since, **unread** in the part named there. All categories are (∞,1)-categories, and "fibration" for a functor of these means the usual notion.*

## 0. Outcome

1. For a functor that is a covariant and a contravariant fibration, |–| gives a fibre sequence (§1).
2. For C with finite limits, |Span(Ar C)| ≃ |Span(C)| × |Span(C)|, by source and target (§2).
3. So for a stable C, with K(C) := Ω|Span(C)|, **additivity holds**: K(F) ≡ K(F′) + K(F″) for a cofibre sequence F′ → F → F″ of exact functors. And K(B) ≃ K(A) × K(C) for a split sequence A → B → C (§3).
4. **Unknown:** localisation for a Verdier sequence that is not split (§4).

*Correction.* `filtered-colimits-finality-lax-adjoints.md` §6 planned to work with simplicial groupoids. That is not needed: Span(C) is an object, by [`objects-from-homs.md`](objects-from-homs.md) with the repair in §2.2 of `reviews/objects-from-homs-check-2026-12-23.md`. Here Span(C) is its (∞,1)-core, so the homs are groupoids: a map x → y is an object with maps x ← w → y.

*Literature.* K(C) = Ω|Span(C)|, and statement 2 for stable C, are Definition 3.4 and Theorem 4.1 of Hebestreit, Lachmann and Steimle, [*The localisation theorem for the K-theory of stable ∞-categories*](https://www.cambridge.org/core/product/8F9AA0D32E2B048F2D4AF5D2FCF41640/core-reader). Their proof of 4.1 is another one: it replaces Span(Ar C) by the spans of the twisted arrow category, which uses that C is stable, and shows that (s, t) from there is cofinal. Here Theorem B is applied to Span(t), and C needs only finite limits.

## 1. Fibre sequences

> **Proposition 1.** Let p : E → B be both a covariant and a contravariant fibration. Then for every b in B, |E_b| → |E| → |B| is a fibre sequence.

*Proof.* E_b → p ↓ b, into the comma of arrows p(e) → b, has a left adjoint, transport along the arrow. So |E_b| ≃ |p ↓ b|. For v : b → b′ the functor p ↓ b → p ↓ b′ becomes the transport v_! : E_b → E_b′. It has a right adjoint, the contravariant transport, so |v_!| is invertible. Theorem B applies (`literature-rows-written-out.md` §5, Theorem 10). ∎

## 1a. Span as a functor

*Added after the reading (K-1). The construction is the reader's, `reviews/k-theory-additivity-and-repairs-check-2026-12-23.md` §5, which I have read: it holds, and its step 3, closure under composition, is written out below. One step was missing in it, that the fibres are the given objects Span(C) and Span(D). It is Lemma R with step 4, which are mine and **unread**.*

For C with pullbacks, Span(C) is L_S for L := Fun(C, B), g x := (z ↦ C/(z, x)), and S the functors s ∘ – for spans s (`reviews/objects-from-homs-check-2026-12-23.md` §2.2). The object depends on this L, so a functor C → D does not act on it directly.

> **Lemma R (change of L).** Let f : L′ → L be a map, g′ : K → Core(L′) and g := g′ ; f, with g monic. Let S′ and S be loci of arrows as in Theorem A of `objects-from-homs.md`, such that f restricts to an equivalence Hom_{S′}(k, k′) → Hom_S(k, k′) over K × K. Then f induces an equivalence L′_{S′} → L_S.

*Proof.* As g is monic, L_S → L is monic: on objects it is g, up to completion, and on homs it is a full inclusion. So a lift of L′_{S′} → L′ → L to L_S is a property, and by (cells) it holds if every cell lifts, which is the hypothesis. The lift is an equivalence on homs and merely surjective on objects. ∎

> **Theorem 1b.** Let F : C → D preserve pullbacks. There is a functor Span(F) : Span(C) → Span(D) that sends x to F x and x ← w → y to F x ← F w → F y. It respects composition of functors and invertible cells between them.

*Proof.*
1. *One category over ⟦D¹⟧.* Let M → ⟦D¹⟧ be the contravariant family with the fibres D over 0 and C over 1, and with transport F. An arrow d → x from D to C is an arrow d → F x of D, and there are none from C to D. M has pullbacks: those of D, those of C, which stay pullbacks since F preserves them, and F x ×_{F z} d for x → z ← d.
2. *Spans in M.* A span between x, y in C has its apex in C or in D. A span from x to d has its apex in D, and it is a span F x ← u → d. The same from d to x.
3. *The locus.* Take L := Fun(M, B) × ⟦D¹⟧, with x in C over 0 and d in D over 1. Let S consist of the spans from x to y with **apex in C**, all spans from x to d, and all from d to d′. There are none from d to x, as ⟦D¹⟧ has no arrow from 1 to 0. S has the identities. It is closed under composition:
   - x to y to y′: the apex is w ×_y w′, with all three in C, so it is in C;
   - x to y to d: w ×_y u with u in D is F w ×_{F y} u, in D;
   - x to d to d′, and d to d′ to d″: pullbacks in D.

   No composite of two of these leads from C to C through D. So N := L_S exists, with a map to ⟦D¹⟧.
4. *The fibres are Span(C) and Span(D).*
   - *Over 1.* Restrict z from M to D. For d in D, M/(z, d) is D/(z, d) for z in D, since an object with a map to d is in D. So Fun(M, B) → Fun(D, B) sends g d to the g d of Span(D), and s ∘ – to s ∘ –. By the Proposition of the review cited above, for M and for D, the transformations are maps of spans on both sides. So Lemma R applies.
   - *Over 0.* For x in C and z in M let C/(z, x) be the full sub-category of M/(z, x) on the apexes in C. It is empty for z in D. It is covariant in z, and s ∘ – preserves it for s with apex in C. So there is a third choice, L′ := Fun(M, Fun(I, B′)), with g′ x := (z ↦ (C/(z, x) → M/(z, x))), where B′ is the category of the fibres of both families. An arrow is a pair of functors with a cell of type ≡ over the inclusion. A transformation from s to s′ is a pair of transformations with a path between their restrictions to C/(z, x). Each of the two, and each restriction, is a map of spans s → s′, by evaluation at the last object x of C/x, which is also the last object of M/x. So the pair is one map s → s′. Hence the arrows s ∘ – form a locus S′ in L′ with Hom_{S′} the category of spans in C. By Lemma R for the two evaluations of Fun(I, B′), and for restriction of z to C, L′_{S′} is equivalent to N₀ and to Span(C).
5. *N → ⟦D¹⟧ is a covariant fibration.* The lift of 0 → 1 at x is x ← F x → F x with both legs from 1_{F x}. Composition with it, from the spans F x ← u → d in D to the arrows of N from x to d, is the identity. So it is cocartesian. The transport is Span(F).
6. *On arrows.* For x ← w → y in C, followed by the lift at y, the apex is w ×_y F y = F w. This is the lift at x followed by F x ← F w → F y.
7. *Composites.* For C → D → E take M over the category [2] in the same way. The fibration N → [2] gives Span(F) ; Span(G) ≡ Span(F ; G). For an identity, M = C × ⟦D¹⟧ and N = Span(C) × ⟦D¹⟧. An invertible cell F ≡ F′ is a path, and the construction respects paths. ∎

*A shorter way that fails.* One would like to take L := Span(C) × Span(D) with the graph of s ↦ F s as the class of arrows. The graph of a map between groupoids is monic only if the target is a set, so Theorem A′ does not apply. If it did, a functor would need no coherence.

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

*Split squares.* In a cartesian square of such projections B → C and B′ → C′, both have the same kernel A. By Corollary 5, K(B) → K(C) and K(B′) → K(C′) both split off K(A), compatibly, and all values are groups. So K sends the square to a cartesian square. This is "additive" in the sense of the paper above, Definition 2.1. Corollary 5 asks for one adjoint on each side, which is less than "split" there.

## 4. What is left

**Localisation.** For a Verdier sequence A → B → C that is not split, K(A) → K(B) → K(C) is a fibre sequence. Here Span(B) → Span(C) need not be a fibration, as objects and arrows of C lift only after a change by objects of A. The proof in the paper above goes through the categories Fun^A([n], B) of functors whose arrows have cofibres in A, and shows that the realisation of their K is K(C). Its first step is the same statement for Core. *Not tried.* Owner: "Check the strict inner interchange proof", ledger S125.

*Waldhausen categories*, where only some arrows have cofibres: also not tried.

## 5. To be read

1. Lemma 2, the comparison of the two groupoids of spans.
2. Proposition 1, the use of Theorem B.
3. The input that Span(C) is an object for every C with pullbacks.

1 to 3 are read. Still to be read: Lemma R and step 4 of Theorem 1b.
