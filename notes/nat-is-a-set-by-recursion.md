# ℕ is a set, by recursion

*Thread "Build truncation and groupoid closure constructions", 2026-12-30, ledger S94 and S74. Every step below is a checked term in `checker/vignettes/184-nat-from-two-families.ktt`, and the Rocq checker agrees on all of its items.*

The result is the datum of `trunc 0` at ℕ (sheet §9): s_ℕ : P₂(ℕ) → ℕ and ε_ℕ : s_ℕ ; δ₀ ≡ 1 (`sN`, `eN` in the vignette).

The earlier proofs (`descent-and-what-it-gives.md` §4.7, `groupoids-without-directed-descent.md` §3, `truncation-of-initial-models.md`) use (effective), the map objects of descent, or a locus with inverse data as entries. The proof below uses two families over ℕ, given by (lift) into ⋆, and otherwise only recursion, its uniqueness, and limits.

**The limits.** For p : T → ℕ and y : W → ℕ let T | y be the comma: its points are t : T, w : W and f : p t → y w. Let
```
Π(p, Z) := ∀(W ; y : W → ℕ ; v : T | y → Z)
```
It is `Pi` of vignette 104, for the arrows in the last gap. A map W → Π(p, Z) is a pair (y, v), and equal pairs give equal maps. Let y | T and Π′(p, Z) be the same with the arrow the other way, f : y w → p t (parts 1, 2 and 8). The arrow is needed: with f : p t ≡ y w the signature is refused, since pulling back along p need not preserve colimits.

**The families.** F has fibre ⊤ over 0 and ∅ over a successor. S has fibre ∅ over 0 and ⊤ over a successor. Each is (lift) of ℕ into a first signature (X over ⋆ ; z ; s) with constant values.

**Emptiness.** A map X → ∅ makes any two maps X → Z equal (part 3). A point of F | (y ; suc) has a transport in the fibre of F over a successor. So F | (y ; suc) → ∅, and in the same way S | (! ; 0) → ∅ (part 5).

> **Lemma 1.** Let b : F | 1 → ℕ and b : S | 1 → ℕ be the projections (t, y, f) ↦ y. Then b ≡ ! ; 0 on F | 1, and b ≡ b ; pred ; suc on S | 1.

*Proof (part 6).* For F: the pairs (1, b) and (1, ! ; 0) are two maps ℕ → Π(p_F, ℕ). Put on Π(p_F, ℕ) the structure with z₀ := (0, ! ; 0) and s₀ := (y ; suc, ! ; 0). The second map is a morphism at once. The first is one at 0, since b is ! ; 0 there, and at a successor, since the two maps out of F | suc are equal by emptiness. So the two maps are equal by the uniqueness of recursion. The cell lies over some loop of 1_ℕ, which changes neither b nor ! ; 0, so b ≡ ! ; 0. For S use (1, b), (1, b ; pred ; suc), z₀ := (0, ! ; 0) and s₀ := (y ; suc, b ; y ; suc). At 0 both agree by emptiness, and at a successor by suc ; pred ≡ 1. ∎

> **Lemma 2.** Let r : x → y be an arrow of ℕ. If F has a point t with an arrow p t → x, then r ≡ |c| for a c : x ≡ y. If S has one, then r is r ▹ (pred ; suc), moved along cells x ; pred ; suc ≡ x and y ; pred ; suc ≡ y.

*Proof (part 7).* Let D be the free arrow on the source V of x, π : D → V its projection, and r̂ : D → ℕ the map that r gives. There is an arrow π ; x → r̂, the connection of r: it is read off the arrow (x, x, 1) → (x, y, r) in the object of arrows of ℕ, which is Λ on cells. So (π ; t, r̂) is a map from D to F | 1, or to S | 1, and by Lemma 1 r̂ ≡ ! ; 0, or r̂ ≡ r̂ ; pred ; suc. Whisker with the generic arrow of D. In the first case the other side goes through ⊤, where every arrow is |c|. ∎

> **Lemma 3.** Every arrow of ℕ is an identity arrow. On the object K of arrows of ℕ, with q : K → ℕ the source and δ : ℕ → K the identity arrows, 1_K ≡ q ; δ.

*Proof (parts 9 to 14).* A map g acts on arrows, g_* : K → K. On (! ; 0) | K, a point k has an arrow 0 → q k, and by Lemma 2, k ≡ δ(q k), since F has a point over 0. On (y ; suc) | K, by Lemma 2 for S, k ≡ suc_*(pred_* k). Consider the maps (1, k) and (1, δ(q k)) from ℕ to Π′(q, K), and the structure on Π′(q, K) with z₀ := (0, δ(q k)) and s₀ := (y ; suc, suc_*(v(pred_* k))). Here pred_* on the comma takes f : y ; suc → q k to f ▹ pred, and it is natural in y. Both maps are morphisms, so they are equal, and at the identity arrows this is the claim. ∎

> **Lemma 4.** A loop at p t, for a point t of F or of S over 0 or over a successor, is the image of a loop at t. So a loop ℓ : x ≡ x is trivial if x ≡ 0, and it is ℓ ▹ (pred ; suc), moved, if x is a successor.

*Proof (parts 15 to 17).* Let x ≡ 0 by c. Then (t, c) and (t, ℓ ; c) are two points of the pullback of F along 0, which is ⊤, so they are equal. This gives a loop at t over ℓ, by the uniqueness of maps into a pullback and its value on the second leg. For S the pullback along suc is ⊤ × ℕ, and the two points have the same second part. By Lemma 1 at the points (t, p t, 1), p ≡ ! ; 0 on F and p ≡ p ; pred ; suc on S. The image of a loop under ! ; 0 is trivial. ∎

> **Theorem.** ℕ is a set.

*Proof (parts 18 to 21).* Take the object of loops (x, ℓ : x ≡ x) in place of K. With Lemma 4 in place of Lemma 2 the proof of Lemma 3 gives that every loop is trivial. (An arrow 0 → x is an equality by Lemma 3.) So two cells x ≡ y are equal. By Lemma 3 an arrow r is |c|, so two parallel arrows are equal. A map into P₂(ℕ) is then given by its two legs, and these agree for s ; δ₀ and 1, with s := x. ∎

**In the checker.** The directive `-- kcheck: trunc-datum sN eN` registers the pair as the datum of `trunc 0` at ℕ. Then a use of `Trunc(ℕ, 0)`, also at a limit of ℕ's, finds it.

## Other signatures, at every n [argued, not checked]

*2026-12-30. By hand. Read independently (`reviews/pr4601-trunc-schemes-2026-12-30.md`, `reviews/vignette186-truncations-2026-12-30.md`): step 7 was missing (G-1), was added, and holds given step 4. Two cells of step 4 have to be written out for n ≥ 1 (G-2, G-3, below), or avoided as for lists. For lists at n = 0 and n = 1 everything is a checked term (vignettes 185, 195 to 197, 200 and 201).*

Let X be the initial model with operations c_j : S_j(X) → X, where S_j(Y) = A_j × Y^{k_j} and each A_j is `trunc n`, n ≥ 0. The claim is that X is `trunc n`. The proof is the one above, with one recursion on parallel pairs in place of the two on arrows and on loops. It uses no (U-⊔), no order and no height, which the proof in `truncation-of-initial-models.md` §§2–3 needs.

1. *Families.* F_j has fibre ⊤ over c_j and ∅ over the other operations, by (lift). Its projection is p_j.
2. *Inverse images.* There is d : F_j | 1 → S_j(X) with d ≡ b ; pr on F_j | c_j, where pr is the identity of S_j(X). It is given by recursion into Π(p_j, A_j) and Π(p_j, X): at c_j take the projections, at the other operations emptiness. A loop of the base point changes only the arrow f, and the projections do not depend on f, so this holds without a loop.
3. *Lemma 1.* (1, b) and (1, d ; c_j) are both the map X → Π(p_j, X) for the structure with b at c_j and emptiness elsewhere. So b ≡ d′ ; c_j, where d′ is d after moving f along a loop of the base point. d′ agrees with d on F_j | c_j, by the same remark.
4. *p_j is a mono.* Restricting b ≡ d′ ; c_j to the identity arrows gives e : F_j → S_j(X) with p_j ≡ e ; c_j. Let t₁, t₂ : W → F_j lie over the same x. Then x ≡ z ; c_j with z := t₁ ; e, so both give points of the pullback of F_j along c_j with second part z. That pullback is ⊤ × S_j(X), so the two points are equal, by a cell that is the identity on z. So t₁ ≡ t₂ over x (this is part 16 of vignette 184).
   *Lemma 2.* Let P(C) be the object of parallel pairs (u, v) of (n+1)-cells of C, q : P(X) → X the 0-source, and k = (u, v) a point of P(X) with a point t of F_j and an arrow f : p_j t → q k. The cell u is a map û from the free (n+1)-cell. There is an arrow from the constant map at q k to û (the connection), so t can be moved along f and along it. This lifts û to F_j, and v̂ in the same way. The two lifts have the same boundary, since p_j is a mono. So they glue to a parallel pair k̃ of F_j over k, and k ≡ (c_j)_*(e_* k̃), where e_* k̃ lies in P(S_j(X)) = P(A_j) × P(X)^{k_j}. Write d′_* k for it.
   *Corrected 2026-12-30:* the first version used one arrow from the constant map at q k to the map of the whole pair. There is none, since the 0-source is not initial in the free parallel pair: already at n = 0 it would say u ≡ v.
5. *Recursion.* Let h : P(C) → P(C) be (u, v) ↦ (u, u). It is natural in C, and h ≡ 1 at A_j since A_j is `trunc n`. Compare (1, k) and (1, h k), two maps X → Π′(q, P(X)). Put on Π′(q, P(X)) the structure that takes (a, (y_i, v_i)) to c_j(a, y) with the value (c_j)_*((d′_* k)_A, v_i((d′_* k)_i)) at k. The first map is a morphism by step 4. The second is one by step 4, naturality of h and h ≡ 1 at A_j. So h ≡ 1 on P(X).
6. *The filler.* It follows from h ≡ 1 as in `truncation-of-initial-models.md` §3, step 4. At n = 0: the cell gives loops α and β with s ; β ≡ α ; r and r ; β ≡ α ; r, so r ≡ s.

7. *Every (n+1)-cell is an identity.* The datum also needs this, and steps 5 and 6 do not give it (G-1 of the review). It is a second recursion, in the form used for lists below. Let R be the last object of points y of X with a cell a ≡ a′ for every (n+1)-cell u : a → a′ whose 0-source has an arrow from y. Here a and a′ are parallel n-cells, and the cell fixes their boundary. R is a model over X: at c_j, lift u to ũ : ã → ã′ in F_j by step 4 and apply e. The parts of e_* ã and e_* ã′ in A_j are equal since A_j is `trunc n`, and the parts in X are equal by the property at y_i. So e_* ã ≡ e_* ã′, and c_j gives a ≡ a′, moved along p_j ≡ e ; c_j. (This uses two paddings, the cell β of (lift) and one that keeps the boundary fixed. Both are the lid lemma, as in the gluing below.) By recursion every point of X has the property. By step 6 the cell u is the underlying cell of a ≡ a′, since the two are parallel. So u is equal to an identity. For lists this is `eqL`. Cells of level ≤ n may stay directed.

**The two cells the review asked for at n ≥ 1** (G-2, the connection of step 4, and G-3, the gluing of the two lifts). They are not needed for lists at n = 1, as shown below: a 2-cell lifts as one arrow between arrows, and the lift has the right ends since its boundary was lifted first. For another signature at n = 1 the same lemmas are needed for its families F_j. For n ≥ 2 the lemma to add is the one for cells one dimension up. The original steps would need these two:
- *The connection in step 4* exists in the lax orientation only. Its component at the source point is the identity, and at the target point it is the 1-source of u. At the 1-target it is the 2-source of u, and so on up. In the other orientation it would need a cell from the 1-target to the 1-source, and there is none. So the arrow f of the comma has to be p_j t → q k, as it is above.
- *Gluing the two lifts.* p_j is a mono, so the two lifts of the boundary are equal by a cell of type ≡ over the identity, and not the same term. One lift has to be moved along that cell before the two form a pair k̃ (the lid lemma, `grpd-datum.md` §4.1 (b)).

*Also to check:* that v_i in step 5 may be used at (d′_* k)_i. For that, c_j has the lift S_j(X) → F_j by the points over c_j. Moving it along f gives an arrow of F_j, and e sends this arrow to one from (a, y) to the 0-source of d′_* k. Several sorts, nested sources and `inv` operations reduce to this as in `truncation-of-initial-models.md` §4.

**Lists at n = 0.** *Every step is a checked term in `checker/vignettes/185-lists-from-families.ktt`, for every A with a datum of `trunc 0`. The Rocq checker accepts 714 of its 715 items. It gave no answer in 400 seconds on the other one, `PLu`, the uniqueness of maps into P₂(List(A)).* Steps 1 to 4 are as above. Step 5 is simpler than above, and nothing in it is compared by uniqueness except an endomorphism of List(A):
- Let R be the last object of points y : W → List(A) with the property that u ≡ v for every parallel pair u, v : x → x′ with an arrow y → x. The property is a cell between maps out of the comma, so R is a signature of the sheet (`RR`).
- R is a model over List(A). At the empty list use the family F of the empty list: its projection goes through ⊤, where parallel arrows are equal. At cons(a, y) lift u and v to F by step 4 and compare their images under e in A × List(A). The parts in A agree since A is a set, and the parts in List(A) agree by the property at y.
- So recursion gives H : List(A) → R. H followed by the projection is an endomorphism of the model List(A), so it is 1. Hence every list has the property, and parallel arrows are equal (`parL`).
- The same recursion with x ≡ x′ for every arrow x → x′ in place of u ≡ v gives a cell of type ≡ for each arrow (`eqL`), and by `parL` the arrow is its underlying cell.
- s and ε follow as for ℕ (`sL`, `eL`). The checker registers them with their parameter A, so it finds the datum of List(A) from that of A.

This form should replace step 5 at every n: the property is u ≡ v for parallel (n+1)-cells, and no height and no pair object h is needed for it. It covers the filler, step 7 covers the identities, and both use the lifts of step 4.

**Lists at n = 1.** *Every step is a checked term in the vignettes 195 (`195-arrows-of-the-family-over-cons.ktt`, point 1 below), 196 (`196-2-cells-lift-along-the-family.ktt`, points 2 and 3), 197 (`197-lists-after-cons-and-nil.ktt`, the steps of the recursions), 200 (`200-recursion-for-lists-at-level-1.ktt`, the recursions, with those steps as entries) and 201 (`201-lists-of-a-1-truncated-object.ktt`, the theorem, by filling the entries of 200). The Rocq checker agrees on 195, 196, 197 and 200, except for the items listed as unanswered in [checker/README.md](../checker/README.md). The export of 201 is too large for it (more than 12 GB), so 201 is checked by `kcheck` only. No independent review yet.* The datum of `trunc 1` is the pair of cells c (the two ends of every 2-cell are equal) and m (parallel 2-cells are equal), see [truncations-as-first-structures.md](truncations-as-first-structures.md).

> **Theorem.** If A has c and m, so has List(A) (`cList`, `mList`), so List(A) has the datum of `trunc 1` (`dList`).

The route is that of lists at n = 0, with 2-cells in place of arrows. It needs neither the connection nor the gluing of step 4. Let p : F → List(A) be the family over cons, a mono, with its lifts of arrows (vignette 185).
1. *Arrows of F with equal images are equal* (`afa`), and the cell a ≡ b so obtained has the given cell p(a) ≡ p(b) as its image (`afav`). An arrow of F over V is a map from the free arrow VI(V) to F, and p is a mono at VI(V). The second part needs the values of the cells of type ≡ that the uniqueness of maps out of VI(V) gives, at both ends and at the arrow (`VJ0`, `VJ1`, `VJy`).
2. *A 2-cell is an arrow between arrows.* Let u : f → g be a 2-cell over V, and write f̂, ĝ : VI(V) → X for the maps of f and g. There is an arrow û : ĝ → f̂ over VI(V) that is an identity at both ends of VI(V), and its square with the generic arrow of VI(V) is u (`uh0`, `uh1`, `uhR`). It goes from ĝ to f̂ because of the direction of the interchanger. It is built as an arrow into the object of arrows of X, `rres(X, I)`.
3. *2-cells lift* (`L2`, `L2v`). Let f, g : a → b be arrows of F and u : p(f) → p(g). By 2, u is an arrow û over VI(V), which lifts to F, since arrows do. The lift is an identity at both ends by step 1. Its square is a 2-cell f → g, and its image is u. This uses the value in step 1.
4. *The recursions.* Let Q_c be the last object of points y : W → List(A) such that c holds for all 2-cells u : f → g, f, g : x → x′, with an arrow y → x, and Q_m the same for m. Both are models over List(A). At cons(a, y), lift f, g and the 2-cells by 3 and take their images in A × List(A). The parts in A are equal since A has c or m, and the parts in List(A) by the property at y. Two 2-cells of A × List(A) with equal parts are equal (`eqP`, as in vignette 188). At the empty list, f ≡ g is known from n = 0, and m follows in the same way, since 2-cells of ⊤ are equal (`m0L`). So every list has both properties.

**What is open.** Terms for the other signatures at n ≥ 1, and for lists at n ≥ 2. The checker reads `Trunc(C, 1)` since 2026-12-30, but does not find `dList` for it, since the datum is not registered at n = 1 yet (S94, thread "Add limits with 2-cells to checker"). The owner of the terms is this thread (S94).
