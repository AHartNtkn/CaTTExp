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

**What is open.** The same for the other initial models (T-init): the owner is this thread (S94). The proof for ℕ uses that ℕ has a predecessor and that its two operations are told apart by families. For a general signature the families over the operations are given by (lift) in the same way, and the predecessors have to be replaced by the inverse images of the operations.
