# Check: `k-theory-additivity.md`, §3.1, Theorem 12 and part 3 of Theorem 9 of `filtered-colimits-finality-lax-adjoints.md`, and Lemma 2a of `blakers-massey-and-pi4.md`

*2026-12-23, "Rewrite the kernel summary sheet", at the coordinator's request (PRs 3706, 3708, 3713, 3701). Argument level. The statements about K-theory and about mates are compared with the text of Hebestreit, Lachmann and Steimle, arXiv:2205.06104 (HLS), and of Abellán, Gagna and Haugseng, arXiv:2404.03971 (AGH). Theorem B itself is read elsewhere.*

## Verdict

| Text | Result |
|---|---|
| Part 3 of Theorem 9, with the repairs A-1 to A-3, F-1, M-1, M-2, T-1, R-1 | **right**, all made as asked |
| Theorem 12, dualisable objects of the lax arrows at n = 1 | **holds**, and it is the case n = 1 of Theorem 7.6 of Johnson-Freyd and Scheimbauer. One wording point on Proposition 11 (T-3) |
| §3.1, Theorem 13, lax with right adjoints against oplax with left adjoints | **wrong as stated, right after a reversal** (O-1), which I made in the note |
| Lemma 2a, K(M, 1) ≃ ΩK(M, 2) | **holds** |
| `k-theory-additivity.md` §1, Theorem B on spans | **holds** |
| §2, Lemma 2 and Theorem 3 | **hold**, given that Span is a functor (K-1) |
| §3, additivity | **holds**, given K-1. The statements match HLS (K-2) |

**K-1 is the one gap left:** Span(C) is an object for each C, but the note also uses Span(F) for functors F, and nothing on file gives it. A repair is written out below. It has to be read.

## 1. Theorem 9, part 3

- *The step of Q′.* σ is a 2-cell of Z := ⟦Dⁿ⟧\C. Its mate has as components the mates over the arrows e ⊗ i, for e a point of ⟦Dⁿ⟧, and its other cells have dimension 3 or more in C. ✓ The ends of the cylinder are constant, and Q′(n) covers them. ✓
- *"Only if"* ✓.

## 2. Theorem 12

An arrow α : f → g of ⟦D¹⟧\C is α₀ ; g → f ; α₁. So
```
ev   : g ⊗ f → 1     is     ev_x → (g ⊗ f) ; ev_y          which is     1_x → f ; g′
coev : 1 → f ⊗ g     is     coev_x ; (f ⊗ g) → coev_y      which is     g′ ; f → 1_y
```
with g′ : y → x the transpose of g. So f ⊣ g′. ✓ The zigzag law for f has the mixed part f → f ; g′ ; f → f, and the one for g has the other triangle, transposed. ✓ *Converse:* an arrow of ⟦D¹⟧\C whose ends and whose mixed cell are invertible is invertible, and two invertible zigzag composites are enough for a duality. ✓

*Against the literature.* Lax transformations F → C are maps into C/⟦D¹⟧, and there f has to have a left adjoint. JFS 7.6 says "left adjunctible" for lax. ✓

**T-3.** Proposition 11 now has C "of any dimension". But §5 starts from a definition of symmetric monoidal N-categories by finitely many operations, *N fixed*. So say: C is a symmetric monoidal N-category, for a fixed N ≥ n + 1, and F is free among these. The proof does not change.

## 2a. Theorem 13 (§3.1), the mate correspondence

**O-1. The orientation was reversed.** By `conventions.md` §3.1 the Gray cell of f ⊗ α goes from α_x ; G f to F f ; α_y, that is, from "second factor first" to "first factor first". So
```
(I, W ▸ C) :   h ; l′ → l ; k         (the note had  l ; k → h ; l′)
(W, I ▸ C) :   r ; h → k ; r′         (the note had  k ; r′ → r ; h)
(I, I ▸ C), constant at i = 0 and j = 1 :   1 → l ; r      (the note had  l ; r → 1)
```
The square is a unit and not a counit, so l ⊣ r. As stated, "right adjoints in I\C, left adjoints in C/I" was false: with these squares neither kind has a mate. It also disagreed with part 3 of Theorem 9, where the arrows of A\C, the maps A → C/I, have mates when their components are *right* adjoints. §5 of the same note (Theorem 12) has the right orientation. The corrected statement is the one of row D9, lax with right adjoints, and of AGH.

*The rest, read in the corrected form:*
- *The object E* ✓. The two constant edges leave l at j = 0 and r at i = 1, and nothing else at a point but η. Over an arrow they leave σ, τ and the 3-cell (∗), and both sides of (∗) are cells h → l ; k ; r′.
- *Datum* ✓. E is a limit of objects made from C by I on either side.
- *Points* ✓. (r, η) with η a unit is unique for given l, and (l, η) for given r.
- *Arrows* ✓. – ; l′ is left adjoint to – ; r′ with unit η′, and r ; – is left adjoint to l ; – with unit η. So both transpositions are equivalences onto the cells h → l ; k ; r′.
- *2-cells* ✓. Transposition is natural in h and in k, and the equivalences act on paths.
- So **both maps are equivalences**, and only the interchange inside C is used. ✓

*Against AGH, Theorem 4.3.6.* The same correspondence. Theirs is an equivalence of (∞,2)-categories, with composition of transformations and the 2-cells between them. The note says that this part is not written.

## 3. Lemma 2a

- *n ≥ 2.* X → ΩΣX is 2(n−1)-connected and 2n − 2 ≥ n. ✓
- *n = 1.* μ exists because M is abelian. On the axes it is induced by the identity of M, and pointed maps BM → BM are the homomorphisms, so μ(y, ∗) ≡ y and μ(∗, z) ≡ z. ✓ The gluing (y, z) ↦ (y, μ(y, z)) is invertible on every fibre. ✓ Transport of ∗ along σ(y) is μ(y, ∗) moved back along the meridian of ∗, which acts as the identity. So τ ∘ σ ≡ 1. ✓
- A 0-connected map is surjective on π₁, and ΣX is 1-connected, so ‖ΩΣX‖₁ is connected. ✓ So σ is an equivalence after ‖–‖₁. ✓

## 4. Theorem B on the category of spans

**Proposition 1** ✓. For p a covariant fibration, E_b → p ↓ b has the left adjoint (e, v) ↦ v_! e. So |E_b| ≃ |p ↓ b|, and post-composition with v becomes v_!. As p is also contravariant, v_! ⊣ v\*, and |v_!| is invertible. This is the hypothesis of Theorem 10, for every arrow of B. Only the adjoints are used, so it is enough to have universal arrows at the objects.

**Lemma 2, recomputed** ✓. For b ← w → c and a → b let a′ := a ×_b w.
```
over b ← w ×_c c′ → d :     apexes x with x → a ×_b w ×_c c′  and  x → z over d
over c ← c′ → d       :     apexes y with y → a′ ×_c c′       and  y → z over d
```
and a′ ×_c c′ ≡ a ×_b w ×_c c′, as a′ → c goes through w. Composition with the lift pulls back along the identity of a′, so it is this identification. The two sides are groupoids of spans and the identification is one of groupoids, natural in all the data. ✓ In other words, t : Ar C → C has transport both ways, by composition and by pullback, and the two commute at pullback squares.

*Contravariant* ✓: exchanging the legs is an anti-equivalence of both categories over that of Span(C).

**Theorem 3** ✓. |Span(C)| is connected, the comparison is over |Span(C)|, and over ⊤ it is |Span(C/⊤)| ≃ |Span(C)|. The check with a strict first object is right too.

## 5. K-1: Span as a functor

*What is on file.* `objects-from-homs-check-2026-12-23.md` §2.2 gives Span(C) as an object L_S inside Fun(C, B), for each C with pullbacks. B and g depend on C. A functor F : C → D that preserves pullbacks does not induce a map Fun(C, B_C) → Fun(D, B_D) that restricts to spans. The note uses Span(t) and Span(s) in §2, and Span(q), Span(⊕) and their composites in §3.

*Repair.* Let M → ⟦D¹⟧ be the contravariant family with fibres D over 0 and C over 1 and transport F. So an arrow d → x of M, with d in D and x in C, is an arrow d → F x.
1. **M has pullbacks,** because F preserves them. For x → z ← y in C it is x ×_z y: maps from d are maps d → F(x ×_z y) ≡ F x ×_{F z} F y. For x → z ← d with d in D it is F x ×_{F z} d. The other cases are pullbacks in D.
2. So Span(M) is an object. There are no arrows from C to D in M, so a span x ← u → d has u in D, and it is a span F x ← u → d in D.
3. Take the locus S of the spans of these kinds: from x to y in C, those with apex in C; from x in C to d in D, all; from d to d′ in D, all; from D to C, none. It contains the identities and is closed under composition, by the pullbacks in 1. To have a map to ⟦D¹⟧, take it inside Fun(M, B) × ⟦D¹⟧, with C over 0 and D over 1. The homs of ⟦D¹⟧ are propositions, so S stays a full sub-groupoid. Let N → ⟦D¹⟧ be the result.
4. **N → ⟦D¹⟧ is a covariant family.** Its fibres are Span(C) and Span(D). The lift of 0 → 1 at x is x ← F x → F x, with both legs from the identity of F x. Composition with it is the identity on spans F x ← u → d. So it is cocartesian.
5. Its transport is the functor **Span(F) : Span(C) → Span(D)**. It sends x to F x, and x ← w → y to F x ← F w → F y.

For a composite F ; G take M over ⟦D¹ ∪ D¹⟧, the category [2], in the same way. Then N → [2] gives Span(F) ; Span(G) ≡ Span(F ; G). The proof of Theorem 4 uses this for t ∘ q = ⊕, (s, cof) ∘ q = 1 and the rotation of Ar C, and to pass from D to Ar C.

*Status:* argument level, by me, **unread**. The check of closure under composition in 3 is the step to press on.

## 6. K-2: against Hebestreit, Lachmann and Steimle

| Note | HLS | Same? |
|---|---|---|
| K(C) := Ω\|Span(C)\| at 0, all spans | Definition 3.4 | yes |
| Theorem 3, C with finite limits | Theorem 4.1, C stable | the same map (s, t). The note is **more general** |
| Theorem 4, K(F) ≡ K(F′) + K(F″) | Lemma 2.5 with Corollary 4.2 | yes, with the same splitting functor (a, c) ↦ (a → a ⊕ c) |
| Corollary 5, split sequences | "additive": every split Verdier **square** goes to a cartesian square (Definition 2.1 ii) | not quite, see below |

- *Squares.* In a split Verdier square the two vertical projections have the same kernel A. By Corollary 5 both K's split off K(A), compatibly, and all values are groups. So the square is cartesian. Add this sentence, and the note has their Corollary 4.2. Corollary 5 asks for one adjoint on each side, which is less than their "split".
- *The proof is a different one.* HLS replace Span(Ar C) by Span(TwAr C), using that C is stable, and show that (s, t) from there is cofinal (4.3, 4.4). The note uses Theorem B on Span(t) in place of this. The literature paragraph can now say so.
- *Naturality:* the note states the additivity formula at each fibre sequence of functors, as K(F) ≡ K(F′) + K(F″). HLS state it as an equivalence of functors on Seq(C). Theorem 4 at D = Seq(C) with the universal sequence is that statement, so nothing is missing.
- §4, localisation: the description of their route is right.

## Items

| Item | Owner |
|---|---|
| K-1: write Span(F) in `k-theory-additivity.md`, from §5 here or in another way. The author of the note is the second reader of §5 | "Check the strict inner interchange proof" |
| K-2: the sentence on squares, and the literature paragraph | the same |
| T-3: a fixed N in Proposition 11 | the same |
| O-1: done in the note. The author to look at the reversed text | the same |
| D9 as an equivalence of objects whose arrows are transformations | the same |
