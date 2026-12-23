# Additivity and localisation in K-theory, from Quillen's Theorem B

*2026-12-23, ledger S125 item H, row B33. By "Check the strict inner interchange proof". Argument level. **Read** (`reviews/k-theory-additivity-and-repairs-check-2026-12-23.md`): §§1 to 3 hold, given that Span is a functor (K-1). That is §1a, added since. §1a and §4 are **read** (`reviews/k-theory-span-families-and-localisation-reading-2026-12-23.md`): they hold given the repairs A-1 to A-4 listed there. **All four are made since** (step 5 and 6 of Theorem 1b, and steps 3 and 4 of §4). Step 5 is read, the others not again. All categories are (∞,1)-categories, and "fibration" for a functor of these means the usual notion.*

## 0. Outcome

1. For a functor that is a covariant and a contravariant fibration, |–| gives a fibre sequence (§1).
2. For C with finite limits, |Span(Ar C)| ≃ |Span(C)| × |Span(C)|, by source and target (§2).
3. So for a stable C, with K(C) := Ω|Span(C)|, **additivity holds**: K(F) ≡ K(F′) + K(F″) for a cofibre sequence F′ → F → F″ of exact functors. And K(B) ≃ K(A) × K(C) for a split sequence A → B → C (§3).
4. **Localisation holds:** for a Verdier sequence A → B → C of stable categories, K(A) → K(B) → K(C) is a fibre sequence (§4, read; the repair A-1 it asked for is in step 5 of Theorem 1b, read).
5. **Waldhausen categories:** additivity holds, and an exact functor A → B gives a fibre sequence with a third term made from chains (§4a, **read**, `reviews/waldhausen-additivity-check-2026-12-23.md`). The fibration theorem for weak equivalences with cylinders holds too, with the hypotheses as stated there now.

*Correction.* `filtered-colimits-finality-lax-adjoints.md` §6 planned to work with simplicial groupoids. That is not needed: Span(C) is an object, by [`objects-from-homs.md`](objects-from-homs.md) with the repair in §2.2 of `reviews/objects-from-homs-check-2026-12-23.md`. Here Span(C) is its (∞,1)-core, so the homs are groupoids: a map x → y is an object with maps x ← w → y.

*Literature.* K(C) = Ω|Span(C)|, and statement 2 for stable C, are Definition 3.4 and Theorem 4.1 of Hebestreit, Lachmann and Steimle, [*The localisation theorem for the K-theory of stable ∞-categories*](https://www.cambridge.org/core/product/8F9AA0D32E2B048F2D4AF5D2FCF41640/core-reader). Their proof of 4.1 is another one: it replaces Span(Ar C) by the spans of the twisted arrow category, which uses that C is stable, and shows that (s, t) from there is cofinal. Here Theorem B is applied to Span(t), and C needs only finite limits.

## 1. Fibre sequences

> **Proposition 1.** Let p : E → B be both a covariant and a contravariant fibration. Then for every b in B, |E_b| → |E| → |B| is a fibre sequence.

*Proof.* E_b → p ↓ b, into the comma of arrows p(e) → b, has a left adjoint, transport along the arrow. So |E_b| ≃ |p ↓ b|. For v : b → b′ the functor p ↓ b → p ↓ b′ becomes the transport v_! : E_b → E_b′. It has a right adjoint, the contravariant transport, so |v_!| is invertible. Theorem B applies (`literature-rows-written-out.md` §5, Theorem 10). ∎

## 1a. Span as a functor

*Added after the reading (K-1), and rewritten the same day in the general form that §4 needs. **Read** (see the header): A-1 and A-2 there. The idea of gluing the two categories over ⟦D¹⟧ is the reader's (`reviews/k-theory-additivity-and-repairs-check-2026-12-23.md` §5). What is changed is the class of spans, "second leg vertical", which makes the fibres easy to find.*

For C with pullbacks, Span(C) is L_S for L := Fun(C, B), g x := (z ↦ C/(z, x)), and S the functors s ∘ – for spans s ([`objects-from-homs.md`](objects-from-homs.md) §2.2; Theorem 1b at T = ⊤ is that construction). Here C/(z, x) is the category of the spans z ← t → x, and B is the category of the fibres of this family. The object depends on L, so a functor C → D does not act on it directly.

> **Lemma R (change of L).** Let f : L′ → L be a map, g′ : K → Core(L′) and g := g′ ; f, with g monic. Let S′ and S be loci of arrows as in Theorem A of `objects-from-homs.md`, such that f restricts to an equivalence Hom_{S′}(k, k′) → Hom_S(k, k′) over K × K. Then f induces an equivalence L′_{S′} → L_S.

*Proof.* As g is monic, L_S → L is monic: on objects it is g, up to completion, and on homs it is a full inclusion. So a lift of L′_{S′} → L′ → L to L_S is a property, and by (cells) it holds if every cell lifts, which is the hypothesis. The lift is an equivalence on homs and merely surjective on objects. ∎

> **Theorem 1b.** Let T be a category whose homs are sets, and in which every invertible endomorphism is an identity (as in Δ, Δ × [1] and every poset). Let M → T a contravariant family of categories M_t with pullbacks, whose transports preserve pullbacks. Then there is a covariant family N → Tᵒᵖ with the fibres Span(M_t). For θ : t′ → t its transport Span(M_t) → Span(M_t′) sends x to θ\*x and x ← w → y to θ\*x ← θ\*w → θ\*y.

*Proof.*
1. *Vertical arrows and pullbacks.* Call an arrow of M vertical if it lies over an identity. Let v : w → x be vertical and u → x an arrow over θ. Then w ×_x u exists: it is the pullback θ\*w ×_{θ\*x} u in the fibre of u. Its map to u is vertical.
2. *The arrows of N.* An arrow from x to d is a span x ← u → d in M with **u → d vertical**. For x ← u → d ← u′ → d′ the composite has the apex u ×_d u′, which exists by 1, and its map to d′ is u ×_d u′ → u′ → d′, a composite of vertical arrows. The identities are of this kind.
3. *The object L.* For x in Core(M) and z in M let M/ᵛ(z, x) be the category of the z ← t → x with **t → x vertical**, covariant in z by composition. Put L := Fun(M, B) × Tᵒᵖ, with B the category of the fibres of this family, and g x := (z ↦ M/ᵛ(z, x), and the point under x). A span s as in 2, with x ← u over θ, gives s ∘ – : M/ᵛ(z, x) → M/ᵛ(z, d), t ↦ t ×_x u, by 1, together with θ.
4. *Its transformations are maps of spans.* The proof of the Proposition cited above applies: g x corresponds to the free covariant fibration on (M_t)/x → M, for x over t. So a transformation s ∘ – → s′ ∘ – is a family of maps t ×_x u → t ×_x u′ over t and d, natural in t in (M_t)/x. This category has the last object x, so it is a map u → u′ over x and d. As the homs of T are sets, θ adds no data: it is the arrow under u → x. So the spans of 2 are a locus S of arrows of L, and N := L_S has them as its arrows. It has a map to Tᵒᵖ.
5. *The fibres* (rewritten after A-1 of the reading, read: `reviews/mates-with-modifications-and-span-fibres-check-2026-12-23.md`, S-1 written in). The fibre of N at t is L′_{S′} for L′ := Fun(M, B), with the x over t, and with the spans in which both legs are vertical, that is, the spans in M_t. *Restriction along i : M_t → M is not the way to compare:* it sends M/ᵛ(–, x) to a sum over the endomorphisms σ of t, since the first leg of a span z ← u → x may lie over any σ. Use i_! instead.
   - *The functor i_!.* Let L″ be the full image in Fun(M_t, B) of the x ↦ M_t/(–, x). Over L″ × M_t there is the evaluation family. The free covariant family on it along 1 × i is a family over L″ × M. It takes M_t/(–, x), which is free on (M_t)/x → M_t, to the family free on (M_t)/x → M, and that is M/ᵛ(–, x) by 4. So its fibres are among those of B, and by Theorem 2 of `directed-classifier.md` it is a map i_! : L″ → Fun(M, B). It sends s ∘ – to s ∘ –, and by 4 and the Proposition the transformations are maps of spans on both sides.
   - *x ↦ M/ᵛ(–, x) is monic.* Let φ : M/ᵛ(–, x) ≃ M/ᵛ(–, x′) over M, with inverse ψ. Let e := (u = u → x), with u → x vertical, and let φ(e) be u ← b → x′ with first leg σ. It is the transport of e′ := (b = b → x′) along σ. Let ψ(e′) be b ← c → x with first leg τ. Then ψ φ(e) is u ← c → x with first leg τ ; σ, and it is e, so τ ; σ is invertible. Read through c ≅ u, φ ψ(e′) has first leg σ ; τ up to that isomorphism, and it is e′. So σ is invertible in M. The arrow of T under it is an invertible endomorphism of t, so an identity. So φ restricts to an equivalence M_t/x ≃ M_t/x′ over M_t, from which it arises. It takes the last object to the last object, so it is a path x ≡ x′. The loops of x are found in the same way.
   - By Lemma R, with f := i_!, the fibre is Span(M_t).
6. *Transport.* The lift of θ at x is ℓ := (x ← θ\*x = θ\*x). Composing with ℓ sends a span θ\*x ← u → d over an identity to x ← u → d, and every span over θ is of this form in one way, since u → x over θ is a vertical arrow u → θ\*x. The same holds with θ′ ; θ in place of θ. Maps of spans, the 2-cells of N, correspond in the same way: a map u → u′ over x and d lies over an identity, so it is one over θ\*x. So ℓ is cocartesian.
7. *On arrows.* x ← w → y in M_t followed by the lift at y has the apex w ×_y θ\*y = θ\*w. This is the lift at x followed by θ\*x ← θ\*w → θ\*y. ∎

> **Corollary 1c.** A functor F : C → D that preserves pullbacks gives Span(F) : Span(C) → Span(D). It respects composites, identities and invertible cells.

*Proof.* T = ⟦D¹⟧ with D over 0, C over 1 and the transport F. For composites T = [2]. An invertible cell is a path, and the construction respects paths. ∎

*Maps of families.* A map between two families over T that preserves pullbacks and transport is a family over T × [1]. So Theorem 1b over T × [1] gives a map between the two families of Spans.

*A shorter way that fails.* One would like to take L := Span(C) × Span(D) with the graph of s ↦ F s as the class of arrows. The graph of a map between groupoids is monic only if the target is a set, so Theorem A′ of `objects-from-homs.md` does not apply. If it did, a functor would need no coherence.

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

## 4. Localisation

*Added later the same day. **Read** (`reviews/k-theory-span-families-and-localisation-reading-2026-12-23.md`): Lemmas 7 to 9 and steps 3 and 4 hold, given A-1, A-3 and A-4 there.*

**Setting.** B is stable, W is a class of arrows of B, C := B[W⁻¹] is stable and p : B → C is exact. A is the full sub-category of the b with p b ≡ 0, and W is the class of the arrows whose cofibre is in A. So A → B → C is a Verdier sequence. *Input:* every object of C is merely some p b, and homs are computed by fractions on either side (`monads-and-fractions.md` §5):
```
Hom_C(p b, p b′)  ≃  colim over (b′ → x) in W of Hom_B(b, x)  ≃  colim over (x → b) in W of Hom_B(x, b′).
```

> **Theorem 6.** |Span(A)| → |Span(B)| → |Span(C)| is a fibre sequence. So K(A) → K(B) → K(C) is one.

**Step 1. Lifts of an object are a contractible choice.** For a finite category Z let B^Z_W be Fun(Z, B) with only the arrows that are in W at each point. For c in Core(C) let F_c be the fibre of B_W → Core(C) over c.

> **Lemma 7.** |F_c| ≃ ⊤.

*Proof.* F_c is merely inhabited. For b, b′ in F_c, the category of the objects x of F_c with b → x ← b′ is the family over (b′ → x) in W of the arrows b → x that lie over the given b ≅ b′ of C. By the first formula its |–| is the fibre of 1 : Hom_C(p b, p b′) over one arrow, so it is ⊤. So the diagonal of F_c is final, and |F_c| ≃ |F_c × F_c| ≃ |F_c| × |F_c| by the diagonal (`literature-rows-written-out.md` §5). So |F_c| is a proposition, and it is inhabited. ∎

> **Lemma 8.** Let Z be a zigzag x₀ ← x₀₁ → x₁ ← … → x_m. Then |B^Z_W| ≃ Core Fun(Z, C).

*Proof.* B^Z_W lies over the groupoid Core Fun(Z, C). So the claim is that the category F_d of lifts of a diagram d has |F_d| ≃ ⊤. Add the vertices of Z one at a time, from the left.
- |F_c| ≃ ⊤ by Lemma 7, and F_c is filtered (§1 of `filtered-colimits-finality-lax-adjoints.md`): completions of a span have a first one, the pushout, which stays over c. Dually it is cofiltered, by pullbacks.
- *A new vertex at the end of an arrow x → y.* The lifts of x ← … → x with the new arrow, over the lifts F′ of the old part, are a contravariant fibration in the old lift. Its fibre at a lift b of x is the total object of the family y′ ↦ {arrows b → y′ over d(x → y)} over y′ in F_{d y}. As F_{d y} is filtered, its |–| does not change along y₀ ↓ F_{d y} → F_{d y}, for any y₀ in F_{d y}. By the first formula it is the fibre of Hom_C(p b, d y) over one arrow, so ⊤.
- *A new vertex at the start of an arrow y → x.* The same with a covariant fibration and the second formula.
- A fibration of either variance whose fibres have |–| ≃ ⊤ is an equivalence after |–|, by Theorem A. ∎

**Step 2. A simplicial category.** Let B_n be the full sub-category of Fun([n], B) on the chains b₀ → … → b_n of arrows in W. It is stable. Restriction along maps of Δ is exact. So Span(B_•) is a family over Δᵒᵖ. This is Theorem 1b at T := Δ and the contravariant family of the B_n.

> **Lemma 9.** The colimit over Δᵒᵖ of |Span(B_n)| is |Span(C)|, by p.

*Proof.* For a category D, |D| is the colimit of the groupoids N_m D of chains of m arrows, as D is the localisation of the family of its chains with a chosen vertex (Theorem B of `reviews/objects-from-homs-check-2026-12-23.md` §3.2) and the vertices of a chain form a category with a last object. So the colimit in question is that over n and m of N_m Span(B_n), and the two may be exchanged.
- N_m Span(B_n) is the core of the diagrams of shape Z_m in B_n, with Z_m the zigzag with m spans. A diagram of shape Z_m in B_n is a chain of n arrows of B^{Z_m}_W. So the colimit over n is |B^{Z_m}_W|.
- By Lemma 8 this is Core Fun(Z_m, C) = N_m Span(C). It is natural in m: p preserves the pullbacks that compose spans, and arrows in W are stable under them.
- The colimit over m is |Span(C)|. ∎

**Step 3. Additivity at each n.** Put A_n := Fun([n−1], A), and A₀ := 0. The functors
```
B → B_n → A_n,       b ↦ the constant chain,        (b₀ → … → b_n) ↦ (b₁/b₀ → … → b_n/b₀)
```
form a split sequence, with r the evaluation at b₀ and j(a₁ → … → a_n) := (0 → a₁ → … → a_n). So by Corollary 5, |Span(B)| → |Span(B_n)| → |Span(A_n)| is a fibre sequence: it is one after Ω, the three are connected, and the second map is split. For the A_n to be a family whose transports are restrictions, take Waldhausen's form: S_n A is the category of the diagrams a on the pairs i ≤ j in [n] with a_{ii} = 0 and all squares bicartesian. It is equivalent to A_n by its first row. The map B_n → S_n A is b ↦ (b_j/b_i), which is natural in n. So B_• → S_• A and A_• → B_• are maps of families of Spans, by Theorem 1b over Δ × [1].

**Step 4. Colimits over Δᵒᵖ.** Let Y_A be the colimit of the |Span(A_n)|. For θ in Δ the map from |Span(B_n)| to |Span(B_m)| is the identity of |Span(B)| on the fibres over the base points, since restriction keeps constant chains. As the |Span(A_n)| are connected, it is an equivalence on all fibres. So the |Span(B_n)| form a family of groupoids over the total object of the |Span(A_n)| in which every arrow acts by an equivalence. By (effective) at ≡ it extends over |–|, and by (universal) its total object is the colimit. With Lemma 9, which identifies the colimit by p, the first map is |Span(p)|, and this is a fibre sequence
```
|Span(B)|  →  |Span(C)|  →  Y_A .                                                        (1)
```
Now take B := A, so that C = 0 and |Span(0)| = ⊤. Then (1) says that **|Span(A)| → ⊤ → Y_A is a fibre sequence, that is |Span(A)| ≃ ΩY_A.** The inclusion A → B gives a map from this sequence to (1), with the identity on Y_A. So the fibre of |Span(B)| → |Span(C)|, which is ΩY_A by (1), is |Span(A)|, by the inclusion. ∎

*Literature.* The use of the chains in W and the exchange of colimits are the route of the paper cited in §0. I saw its outline and not its details. Step 4 is written without it.

*Karoubi sequences.* If A → B → C is exact only up to retracts, C is not the localisation, and objects of C need not lift. Not covered.

## 4a. Waldhausen categories

*2026-12-23. **Read** (`reviews/waldhausen-additivity-check-2026-12-23.md`): it holds, with the hypotheses of Theorem 13 corrected by the reader (W-3, W-4). Also added by the reader: Corollary 10a (W-1), the cofibrations of S_n C and S_n(F) (W-2), and Lemma N (P-2). Corollary 10a and Lemma N are read too, and hold (`reviews/waldhausen-additions-reading-2026-12-23.md`).*

**Setting.** C is an (∞,1)-category with a zero object and a class of arrows, the *cofibrations*, written ↣. They contain the equivalences and all 0 → x, are closed under composition, and have pushouts along every arrow, which are cofibrations again. Every category with finite colimits and a zero object is an example, with all arrows as cofibrations. **S_n C** is the category of the diagrams a on the pairs i ≤ j in [n] with a_{ii} = 0, a_{ij} ↣ a_{ik}, and a_{jk} the quotient of a_{ik} by a_{ij}. Restriction along maps of Δ makes the cores Core(S_n C) a contravariant family of groupoids over Δ, written S_•C. For such a family X let |X| be its realisation, the free groupoid on the total object of the covariant form. Put **K(C) := Ω|S_•C|**.

**E(C)** has as objects the cofibre sequences a ↣ e ↠ c. An arrow is a cofibration if a → a′, c → c′ and e ∪_a a′ → e′ are cofibrations. It is a category of the same kind, with exact functors s, t, q to C, the values a, e, c. **S_n C** is one too: a ↣ a′ is a cofibration if all a_{0j} ∪_{a_{0i}} a′_{0i} → a′_{0j} are, for i ≤ j (with i = 0 this says that a_{0j} → a′_{0j} is one).

> **Theorem 10 (additivity).** (s, q) : |S_•E(C)| → |S_•C| × |S_•C| is an equivalence.

*Proof.*
1. *Pieces.* For a simplex a in S_m C let G_a be the simplicial groupoid with
   (G_a)_n = { θ : [n] → [m], e in S_n E(C), s(e) ≅ θ\*a },
   the pullback of S_•E(C) along a : Δ[m] → S_•C. So q gives a map G_a → S_•C.
2. *A push-out.* If θ ≤ θ′ : [n] → [m], there is a natural map θ\*a → θ′\*a in S_n C. Put e′ := e ∪_{θ\*a} θ′\*a, formed at each pair i ≤ j. It exists since a ↣ e at each place, and its quotient is q(e) again. It lies in S_n E(C):
   - quotients commute with pushouts;
   - for j ≤ k, along the first row, the arrow e′_j ∪_{a′_j} a′_k → e′_k is the pushout of e_j ∪_{a_j} a_k → e_k, so a cofibration. And e′_j → e′_j ∪_{a′_j} a′_k is a pushout of a′_j ↣ a′_k.
   Push-outs are functorial, on the family over Δ of the categories S_n C and not only of their cores, so this is natural in n.
3. *A homotopy.* For φ : [n] → [1] let θ^φ(j) be θ(j) if φ(j) = 0, and m if φ(j) = 1. Then θ ≤ θ^φ, and this is natural in n. So by 2, (φ, θ, e) ↦ (θ^φ, e ∪_{θ\*a} (θ^φ)\*a) is a map Δ[1] × G_a → G_a over q. At φ = 0 it is the identity. At φ = 1 the diagram (θ^φ)\*a is constant at the vertex m, so it is 0, and the result is q(e). So it is i ∘ q, with i : S_•C → G_a the inclusion of the sequences 0 ↣ c = c over the vertex m. Also q ∘ i ≡ 1. Hence
   **|q| : |G_a| → |S_•C| is an equivalence, for every a.**
4. *Gluing.* S_•C is the colimit of the Δ[m] over its simplices a, and colimits are universal. So S_•E(C) is the colimit of the G_a, and S_•C × S_•C that of the Δ[m] × S_•C. Realisation preserves colimits and finite products: for products, both sides preserve colimits in each variable, and |Δ[m] × Δ[n]| is |–| of the poset [m] × [n], which has a last object, so ⊤. As |Δ[m]| ≃ ⊤, the map |G_a| → |Δ[m] × S_•C| ≃ |S_•C| is |q|, which is an equivalence by 3. So the map of colimits is an equivalence. ∎

*What is not used:* Theorem B, Span, limits in C, or that C is stable. So for a stable C this is a second proof of additivity, as |S_•C| and |Span(C)| agree (Proposition 14).

*In terms of families* step 4 says this. Let T be the object of the (a, θ, e) as in 1, over all m and n. For fixed e the pairs (a, θ) with θ\*a ≅ s(e) have an initial one, (s(e), 1). So |T| ≃ |S_•E(C)|, by Quillen's Theorem A. For fixed a the realisation in n is |G_a|. That realisation preserves products is that Δᵒᵖ is sifted, for which see Lemma 7 for the same argument with the diagonal.

> **Corollary 10a (weak equivalences).** Let W be a class of arrows of C that contains the equivalences, is closed under composition, and satisfies the gluing axiom: a map of spans e ↢ a → x that is in W at the three places is in W on the push-outs. Let W_k S_n C be the groupoid of the chains of k arrows of S_n C that are in W at each place. Then (s, q) : |W_•S_•E(C)| → |W_•S_•C| × |W_•S_•C| is an equivalence.

*Proof.* Let C(k) be the category of the chains of k arrows of W, with all natural maps as arrows and with cofibrations taken at each place. By the gluing axiom it has push-outs along cofibrations, computed at each place, so it is as in the setting. W_k S_n C is Core(S_n C(k)), and W_k S_n E(C) is Core(S_n E(C(k))). So Theorem 10 for C(k) is the statement at each k. Realise in k, which preserves products. ∎

*This is Waldhausen's additivity theorem*, for a category with cofibrations and a class of weak equivalences that need not be invertible. Theorem 10 is the case where W is the equivalences.

> **Corollary 11.** For exact functors F′ ↣ F ↠ F″ : D → C that form a sequence in E(C), K(F) ≡ K(F′) + K(F″). A split sequence of exact functors A → B → C as in Corollary 5 gives K(B) ≃ K(A) × K(C).

*Proof.* As for Theorem 4 from its step 2 on, with (a, c) ↦ (a ↣ a ∨ c ↠ c) as the section of (s, q). ∎

> **Theorem 12 (localisation, general form).** Let F : A → B be exact. Let S_n(F) be the category of the chains b₀ ↣ … ↣ b_n in B with an object of S_n A whose image is their quotients b_j/b_i. That is S_n A ×_{S_n B} S_{n+1} B, and an arrow is a cofibration if its two components are. Then
> |S_•A| → |S_•B| → |S_•S_•(F)|
> is a fibre sequence, where the third term is realised in both variables. So K(A) → K(B) → Ω|S_•S_•(F)| is one too.

*Proof.* As steps 3 and 4 of §4.
- B → S_n(F) → S_n A, the constant chains and the quotients, is split by b₀ and by a ↦ (0 ↣ a₁ ↣ … ↣ a_n), with b₀ ↣ b_j ↠ b_j/b₀ as the sequence of functors. By Corollary 11 and since the three realisations are connected, |S_•B| → |S_•S_n(F)| → |S_•S_n A| is a fibre sequence.
- For θ in Δ the map on the fibres is the identity of |S_•B|. By (effective) at ≡ and (universal), the colimit over n gives a fibre sequence |S_•B| → |S_•S_•(F)| → |S_•S_•A|.
- For F = 1_A the chains b₀ ↣ … ↣ b_n with their quotients are S_{n+1} A, by adding 0 at the start, natural in n. This is a family with an extra degeneracy, so its realisation is S₀ A = 0. So |S_•A| ≃ Ω|S_•S_•A|.
- F gives a map from the sequence for 1_A to that for F, with the identity on |S_•S_•A|. So the fibre of |S_•B| → |S_•S_•(F)|, which is Ω|S_•S_•A|, is |S_•A|, by F. ∎

*For a Verdier sequence of stable categories* the third term is the one for C, by the argument of Lemmas 7 to 9. That is Theorem 6.

*Literature.* Additivity for Waldhausen categories is a theorem of Waldhausen, and the short simplicial proof is due to McCarthy. I wrote steps 2 and 3 from memory of the idea of a push-out homotopy, not from a source. The reader compared them: it is the homotopy of Fiore and Pieper, [arXiv:1207.6613](https://arxiv.org/abs/1207.6613), Lemmas 1.15 and 4.23, which they say is inspired by McCarthy's. Theorem 12 is Waldhausen's sequence for an exact functor.

**Weak equivalences.** Let W be a class of arrows of C that contains the equivalences and has the two-out-of-three property, and let A := C^W be the full sub-category of the c with 0 → c in W. Assume
- a cofibration is in W iff its quotient is in A;
- there are cylinders: a functor T : Ar C → C with natural arrows x ↣ T(f) ↢ y and p : T(f) → y, for f : x → y, which compose to f and to 1_y. **p is in W**, and f ↦ (x ∨ y ↣ T(f)) is exact, from Ar C with cofibrations at each place to the arrows x ↣ e in C with the cofibrations of E(C).

The cofibrations of A are those of C between objects of A whose quotient is in A. *Example:* if every arrow is a cofibration, T(f) := y will do.

*Consequences.*
- x → T(f) is in W if f is, and y → T(f) always, by two out of three.
- For x ↣ x′ in W over y, T(x → y) → T(x′ → y) is in W, since both have p to y. It is a cofibration by exactness.
- In S_m C the arrows x → T(f) ← y are cofibrations. *Proof.* Put T_j := T(f_j), and let i ≤ j. By exactness (x_j ∨ y_j) ∪_{x_i ∨ y_i} T_i → T_j is a cofibration. And x_j ∪_{x_i} T_i → (x_j ∨ y_j) ∪_{x_i ∨ y_i} T_i is a push-out of y_i ↣ y_j. Compose; the same for y.

Let W_n S_m C be the chains of n arrows of S_m C that are in W at each place.

> **Theorem 13 (fibration theorem).** |S_•A| → |S_•C| → |W_•S_•C| is a fibre sequence.

*Proof.* By Theorem 12 for A ⊂ C it is enough to compare the third terms. S_n(A ⊂ C) consists of the chains b₀ ↣ … ↣ b_n in C with quotients in A, which are the chains of cofibrations in W. So S_m S_n(A ⊂ C) consists of the chains of n arrows of D := S_m C that are cofibrations and in W. Let D_{cW} ⊂ D_W be the categories with these arrows, and with all arrows in W. The claim is that |D_{cW}| → |D_W| is an equivalence, for each m. By Quillen's Theorem A (Corollary 9 of `literature-rows-written-out.md`, the other variance) it is enough that the category of the x → y in W, with the arrows of D_{cW} over y, has |–| ≃ ⊤, for each y in D. T acts on S_m C place by place, as it is exact. T(x → y) → y is in W, so it is an object of this category, and T acts on the arrows x ↣ x′ by the consequences above. The arrows x ↣ T(x → y) ↢ y are over y and in D_{cW}, and natural. So the identity functor is joined to the functor T and T to the constant functor at y = y. Natural arrows are paths after |–|, so |–| ≃ ⊤. ∎

*For ordinary Waldhausen categories*, where S_n C has weak equivalences that are not invertible, this is Waldhausen's form: his K(C, W) is Ω|W_•S_•C|. That |W_•S_•C| is |S_•(C[W⁻¹])| is a separate statement. For stable C it is Lemma 9.

> **Lemma N (the nerve of Span).** Let N → Tᵒᵖ be as in Theorem 1b. Let P_n be the poset of the pairs i ≤ j in [n], with (i, j) → (i′, j′) if i ≤ i′ ≤ j′ ≤ j. The nerve of N at [n] is, naturally in n, the groupoid D_n of the diagrams x : P_n → M in which the arrows x_{ij} → x_{i′j} are vertical and the squares x_{il} = x_{ik} ×_{x_{jk}} x_{jl} are cartesian, for i ≤ j ≤ k ≤ l. For T = ⊤ this is the nerve of Span(C).

*Proof.* For x in D_n define a family E_x over M × [n] by its simplices. Over a chain z₀ → … → z_k and i₀ ≤ … ≤ i_k a simplex is a diagram w on P_k over the restriction of x to the i's, with an arrow w₀₀ → z₀, such that w₀₀ → x is vertical, each w_{ab} is w_{aa} ×_{x_{aa}} x_{ab}, and each w_{ab} → w_{bb} is invertible.
- *A simplex is determined by its vertex 0.* These conditions give w_{0b} = w₀₀ ×_{x₀₀} x_{0b} and w_{ab} ≅ w_{0b}. Such a w exists: w_{0a} ×_{x_{aa}} x_{ab} is w₀₀ ×_{x₀₀} x_{0b}, as the squares of x are cartesian. So E_x is a covariant family of groupoids over M × [n].
- Its fibre at (z, i) is M/ᵛ(z, x_{ii}), and along i ≤ j it is s ∘ – for the span x_{ii} ← x_{ij} → x_{jj}. So E_x is a functor [n] → L with objects g x_{ii} and arrows in S, that is, [n] → L_S. (The part in Tᵒᵖ is that under x.)
- This is natural in x and n, so D_• → nerve of N is a map of simplicial groupoids. It is an equivalence at n = 1 by the definition of L_S. At n = 0 it is j : Core(M) → Core(L_S), which merely hits every object and is monic, since g is (step 5 of Theorem 1b). Both sides satisfy the Segal condition, D_• because the other x_{ij} are iterated pullbacks. So it is an equivalence. ∎

> **Proposition 14 (the two constructions agree).** For a stable C, |S_•C| ≃ |Span(C)|.

*Proof.*
1. For every simplicial groupoid X let X^e_n be X at [n]ᵒᵖ ⋆ [n]. The map X^e → X from [n] ⊂ [n]ᵒᵖ ⋆ [n] is an equivalence after |–|. Both sides preserve colimits in X, so take X = Δ[m]. Then X^e is the nerve of the poset of the pairs i ≤ j in [m], and this has the extreme element (0, m). So both sides are ⊤.
2. Write n′ < … < 0′ < 0 < … < n for [n]ᵒᵖ ⋆ [n]. For a in S_{2n+1} C put x_{ij} := a_{j′i} for i ≤ j. For n = 1 this is the span a_{0′0} ← a_{1′0} → a_{1′1}. In general it is a chain of n spans with its composites, since the squares of a are bicartesian. This is natural in n. It is an equivalence, since a is determined by its first row, which can be read off from x: a_{n′i} = x_{in}, and a_{n′j′} is the fibre F_j of x_{0n} → x_{0j}. Every x arises: for the first row F_n = 0 → … → F_0 → x_{0n} → … → x_{nn} the quotient of x_{in} by F_j is x_{ij}, since the square of x_{0n}, x_{in}, x_{0j}, x_{ij} is cartesian. So (S_•C)^e is the nerve of Span(C) (Lemma N), whose realisation is |Span(C)|. ∎

**What is left.** Nothing in this row.

## 5. To be read

1. Lemma 2, the comparison of the two groupoids of spans.
2. Proposition 1, the use of Theorem B.
3. The input that Span(C) is an object for every C with pullbacks.

1 to 3 are read. §1a and §4 are read too (`reviews/k-theory-span-families-and-localisation-reading-2026-12-23.md`), with repairs A-1 to A-4. The repairs are made. Step 5 of Theorem 1b is read again and holds (`reviews/mates-with-modifications-and-span-fibres-check-2026-12-23.md`).

§4a is read (`reviews/waldhausen-additivity-check-2026-12-23.md`). Corollary 10a and Lemma N, which the reader added, are read in `reviews/waldhausen-additions-reading-2026-12-23.md`.
