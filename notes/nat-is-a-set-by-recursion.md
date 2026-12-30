# ℕ is a set, by recursion

*Thread "Build truncation and groupoid closure constructions", 2026-12-30, ledger S94 and S74. Argument level, not read, not checked yet. It is meant for writing the datum (s_ℕ, ε_ℕ) of `trunc 0` as terms.*

The earlier proofs (`descent-and-what-it-gives.md` §4.7, `groupoids-without-directed-descent.md` §3, `truncation-of-initial-models.md`) use (effective), the map objects of descent, or a locus with inverse data as entries. The proof below uses two families over ℕ, given by (lift) into ⋆, and otherwise only recursion and its uniqueness. The equations it needs are between maps, so the limits in it have no cells of type ≡ as entries.

**The limit.** For p : T → ℕ and y : W → ℕ let T | y be the comma: its points are t : T, w : W and f : p t → y w. Let
```
Π(p, Z) := ∀(W ; y : W → ℕ ; v : T | y → Z)
```
It is `Pi` of vignette 104, for the arrows in the last gap. A map W → Π(p, Z) is a pair (y, v), and equal pairs give equal maps.

**The families.** F has fibre ⊤ over 0 and ∅ over a successor. S has fibre ∅ over 0 and ⊤ over a successor. Each is (lift) of ℕ into a first signature (X over ⋆ ; z ; s) with constant values.

**Emptiness.** A map X → ∅ makes any two maps X → Z equal. A point of F | (y ; suc) has a transport in the fibre of F over a successor. So F | (y ; suc) → ∅, and in the same way S | (! ; 0) → ∅.

> **Lemma 1.** Let b : F | 1 → ℕ and b : S | 1 → ℕ be the projections (t, y, f) ↦ y. Then b ≡ ! ; 0 on F | 1, and b ≡ b ; pred ; suc on S | 1.

*Proof.* For F: the pairs (1, b) and (1, ! ; 0) are two maps ℕ → Π(p_F, ℕ). Put on Π(p_F, ℕ) the structure with z₀ := (0, ! ; 0) and s₀ := (y ; suc, ! ; 0). The second map is a morphism at once. The first is one at 0, since b is ! ; 0 there, and at a successor, since the two maps out of F | suc are equal by emptiness. So the two maps are equal by the uniqueness of recursion. The cell lies over some loop of 1_ℕ, which changes neither b nor ! ; 0, so b ≡ ! ; 0. For S use (1, b), (1, b ; pred ; suc), z₀ := (0, ! ; 0) and s₀ := (y ; suc, b ; y ; suc). At 0 both agree by emptiness, and at a successor by suc ; pred ≡ 1. ∎

> **Lemma 2.** Every arrow r : 0 → y is |c| for a c : 0 ≡ y. Every arrow r : x ; suc → y is pred(r) ▹ suc, moved along cells of type ≡ at its ends.

*Proof.* F has a point ∗ over 0. In F | 1 there is an arrow (∗, 0, 1) → (∗, y, r) with second component r, the connection of r. The cell of Lemma 1 is natural in it. On one side it has r, on the other an arrow that factors through ⊤, which is trivial. For S, the point is ∗ over x ; suc, and the other side is pred(r) ▹ suc. ∎

> **Lemma 3.** 0 : ⊤ → ℕ is monic, and so is suc.

*Proof.* Let ℓ : 0 ≡ 0, with any parameter. The pullback of F along 0 is ⊤, so its two points (∗, w) and (∗, w · ℓ) are equal, for w the cell that says that ∗ lies over 0. This gives q : ∗ ≡ ∗ in the total object of F with p(q) ≡ ℓ, moved along w. By Lemma 1, p ≡ ! ; 0, so p(q) is trivial, and ℓ is. For ℓ : x ; suc ≡ x ; suc the same with S gives ℓ ≡ pred(ℓ) ▹ suc, moved, so ℓ comes from a loop of x. ∎

> **Theorem.** ℕ is a set.

*Proof.* Let K be the object of two parallel arrows r, r′ : x → y in ℕ, δ : ℕ → K the map n ↦ (1_n, 1_n), and q : K → ℕ the map to x. The claim is 1_K ≡ q ; δ, and then s := q. Consider Π(q, K). By Lemmas 2 and 3, a point k of K with an arrow q k → 0 is δ(0), and with an arrow q k → n ; suc it is suc_*(pred_*(k)). (An arrow into 0 or into a successor starts there: x is 0 or a successor, by the points of F and S and recursion on x, and the wrong case is empty by transport.) So the maps (1, k) and (1, k ; q ; δ) from ℕ to Π(q, K) are both morphisms for the structure z₀ := (0, ! ; 0 ; δ), s₀ := (y, v) ↦ (y ; suc, v(pred_* k) ; suc_*). By uniqueness they are equal, and at the identity arrows this is the claim. ∎

**What is open.** The structure s₀ in the theorem needs pred_* on the comma, which is direct. The sentence in brackets has to be written out. The terms: owner this thread (S94).
