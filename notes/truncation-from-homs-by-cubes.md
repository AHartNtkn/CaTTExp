# Truncation from homs at points, by cubes

*2026-12-30, ledger S94, thread "Build truncation and groupoid closure constructions". The step in §2 is a checked term at n = 1 (vignettes 202 and 203; the Rocq checker accepts all their items). The rest is argued, unread. What is left is in §4.*

(T-hom-pt): let n ≥ 1 and let Hom_C(x, y) be `trunc (n − 1)` for all points x, y of C. Then C is `trunc n`. The proofs so far (`wanted-rows-derivations.md` §4, `rule-replacements.md` Part B, `equivalences-without-directed-descent.md` §2) treat the homs as a family over C × C and use fibrations and transport, some also descent. Here is one that uses only (cubes), which follows from (fill), and (T-lim) at n − 1. "Point" means a map from a groupoid, as in (T-hom-pt) over the core.

## 1. The proof

Write I := ⟦D¹⟧, Q₀ := ⊤ and Q_{k+1} := Q_k ⊗ I. Let C_k be the object of maps Q_k → C, so C₀ = C and C_{k+1} = [I, C_k].

1. *Homs of C_k.* If the homs of C between points are `trunc (n − 1)`, so are those of [I, C] (§2). By induction on k this holds for every C_k.
2. *Cubes of parallel pairs.* C is `trunc n` if d : [⟦Dⁿ⟧, C] → [⟦∂Dⁿ⁺²⟧, C], f ↦ (1_f, 1_f), is an equivalence. By (cubes) it is enough that d is one on k-cubes for every k. A k-cube of [⟦∂Dⁿ⁺²⟧, C] is a point of [⟦∂Dⁿ⁺²⟧, C_k], so a parallel pair of (n + 1)-cells of C_k between points x, y : ⊤ → C_k. As n ≥ 1, this is a parallel pair of n-cells of Hom_{C_k}(x, y), an object that is `trunc (n − 1)` by 1. So d is an equivalence on k-cubes. ∎

## 2. The homs of an object of arrows

Let r : r₀ → r₁ and s : s₀ → s₁ be points of [I, C]. An arrow r → s is given by arrows a₀ : r₀ → s₀ and a₁ : r₁ → s₁ and a 2-cell between r ; a₁ and a₀ ; s ((arrow) at j = 1). So Hom(r, s) is a limit: two legs, Hom_C(r₀, s₀) and Hom_C(r₁, s₁), and one arrow between their two maps to Hom_C(r₀, s₁). By (T-lim) at n − 1 it is `trunc (n − 1)`.

*At n = 1, as terms.* For u, v : L → B let S(u, v) be the object of points h of L with an arrow h ; u → h ; v (`LI` of vignette 193). For L = ⊤ this is Hom_B(u, v).

> **Lemma 1** (`T1`, vignette 202). Let L and S(u, v) be `trunc 0`. Then parallel 2-cells α, β : F → G between arrows h ; u → h ; v are equal, for every h : V → L.

*Proof.* Read α as an arrow Φ(α) over V ⊗ I between the constant maps at h ; u and h ; v, with the values F and G at the two ends and the square α (`uk`, `ukR`). It names a map V ⊗ I → S(u, v). The maps for α and β are equal, because they agree at the ends and parallel arrows of S(u, v) are equal. So Φ(α) ≡ Φ(β) (`N1`, which uses that L is a set). This cell fits at the ends, since two cells of type ≡ between arrows h ; u → h ; v are equal, by Hedberg's argument (`hU`). So α ≡ β. ∎

> **Lemma 2** (`cK`, `mK`, `dK`, vignette 203). Let r, s : L → [I, C]. If L, S(r₀, s₀), S(r₁, s₁) and S(r₀, s₁) are `trunc 0`, so is S(r, s).

*Proof.* By Lemma 1 at (r₀, s₁) two arrows h ; r → h ; s with equal ends are equal (`fE`). So the maps from S(r, s) to S(r₀, s₀) and S(r₁, s₁) together are monic (`mo`). An object with two maps to sets that together are monic is a set (part 4 of the vignette): two of its parallel arrows give maps out of V ⊗ I that are equal after both maps, and cells of type ≡ in it are unique by Hedberg's argument. ∎

For L = ⊤ this is step 1 of §1 at n = 1, for points ⊤ → C (`homR`).

## 3. What the proof does not use

No fibration, no transport, no descent, no core of a product and no (img). It uses (cubes), (arrow), and limits at n − 1. The statement for all k at once is an induction over ℕ, with the cubes as one family Q → ℕ.

## 4. What is left

1. *Points with a parameter.* (T-hom-pt) is over the core, so a point is a map G → C from a groupoid G, and the hypothesis says that S(u, v) is truncated *over* L, for L = Core(C) × Core(C). Lemmas 1 and 2 ask that L is a set. The plan for any L: state the two cells of `trunc 0` in C, over one h. (c) Two arrows h ; u → h ; v with a 2-cell between them are equal. (m) Two parallel 2-cells between such arrows are equal. Then (c) for r, s follows as in `fE`: the ends are equal by (c), and the squares by (m) at (r₀, s₁). For (m), a 2-cell α of [I, C] is given by its two ends and a 3-cell of C between arrows h ; r₀ → h ; s₁. The ends of α and β are equal by (m). The 3-cells are parallel, and parallel 3-cells over h are equal by the proof of vignette 191, which uses (c) and (m) only at arrows over one h. This needs neither that L is a set nor maps into S(u, v). It is not written as a term yet.
2. *The induction over k,* for all k at once.
3. *(fill) in the native checker.* It has no rule (fill) or (cubes), nor the objects Q, S and Im of the sheet's §8 in its form. The Rocq kernel has (fill). So step 2 of §1 has no native term yet.
4. *The side of the cubes.* In Lemma 2 the new arrow stands before I, in (V, I′, I ▸ C). So step 2 gives the statement for cells in the gap before the cube. The definition of `trunc n` puts them after it. The two agree, because both say that C has unique fillers for the boundaries of disks of dimension above n + 1. This has to be written out.
5. *n ≥ 2,* which needs (T-lim) at n − 1 ≥ 1 for this one diagram.
