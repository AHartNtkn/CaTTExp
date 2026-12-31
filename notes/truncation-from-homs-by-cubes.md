# Truncation from homs at points, by cubes

*2026-12-30, ledger S94, thread "Build truncation and groupoid closure constructions". (T-hom-pt) at n = 1 is a checked term (`tr1D`, vignette 286, §4). It uses vignettes 202, 203, 205 to 207, 213, 229 to 234 and 280 to 285. For n ≥ 2 the proof in §1 is argued, unread. What is left is in §6.*

(T-hom-pt): let n ≥ 1 and let Hom_C(x, y) be `trunc (n − 1)` for all points x, y of C. Then C is `trunc n`. The proofs so far (`wanted-rows-derivations.md` §4, `rule-replacements.md` Part B, `equivalences-without-directed-descent.md` §2) treat the homs as a family over C × C and use fibrations and transport, some also descent. Here is one that uses only (cubes), which follows from (fill), and (T-lim) at n − 1. "Point" means a map from a groupoid, as in (T-hom-pt) over the core.

## 1. The proof

Write I := ⟦D¹⟧, Q₀ := ⊤ and Q_{k+1} := Q_k ⊗ I. Let C_k be the object of maps Q_k → C, so C₀ = C and C_{k+1} = [I, C]_k.

1. *Homs of C_k.* If the homs of C between points are `trunc (n − 1)`, so are those of [I, C] (§2). By induction on k, for all C at once, this holds for every C_k: the hypothesis for [I, C] at k is the one for C at k + 1.
2. *Cubes of parallel pairs.* C is `trunc n` if d : [⟦Dⁿ⟧, C] → [⟦∂Dⁿ⁺²⟧, C], f ↦ (1_f, 1_f), is an equivalence. By (cubes) it is enough that d is one on k-cubes for every k. A k-cube of [⟦∂Dⁿ⁺²⟧, C] is a point of [⟦∂Dⁿ⁺²⟧, C_k], so a parallel pair of (n + 1)-cells of C_k between points x and y. The rule (cubes) asks that Core([Q, d]) is invertible, so it reads these at every groupoid G, and x and y are maps G → C_k, not only ⊤ → C_k. As n ≥ 1, this is a parallel pair of n-cells of Hom_{C_k}(x, y), an object over G that is `trunc (n − 1)` over G by 1. So 1 is needed over a groupoid as base, which is §3. So d is an equivalence on k-cubes. ∎

## 2. The homs of an object of arrows

Let r : r₀ → r₁ and s : s₀ → s₁ be points of [I, C]. An arrow r → s is given by arrows a₀ : r₀ → s₀ and a₁ : r₁ → s₁ and a 2-cell between r ; a₁ and a₀ ; s ((arrow) at j = 1). So Hom(r, s) is a limit: two legs, Hom_C(r₀, s₀) and Hom_C(r₁, s₁), and one arrow between their two maps to Hom_C(r₀, s₁). By (T-lim) at n − 1 it is `trunc (n − 1)`.

*At n = 1, as terms, over a set* (the Rocq checker accepts all items of both vignettes). For u, v : L → B let S(u, v) be the object of points h of L with an arrow h ; u → h ; v (`LI` of vignette 193). For L = ⊤ this is Hom_B(u, v).

> **Lemma 1** (`T1`, vignette 202). Let L and S(u, v) be `trunc 0`. Then parallel 2-cells α, β : F → G between arrows h ; u → h ; v are equal, for every h : V → L.

*Proof.* Read α as an arrow Φ(α) over V ⊗ I between the constant maps at h ; u and h ; v, with the values F and G at the two ends and the square α (`uk`, `ukR`). It names a map V ⊗ I → S(u, v). The maps for α and β are equal, because they agree at the ends and parallel arrows of S(u, v) are equal. So Φ(α) ≡ Φ(β) (`N1`, which uses that L is a set). This cell fits at the ends, since two cells of type ≡ between arrows h ; u → h ; v are equal, by Hedberg's argument (`hU`). So α ≡ β. ∎

> **Lemma 2** (`cK_203`, `mK`, `dK_203`, vignette 203). Let r, s : L → [I, C]. If L, S(r₀, s₀), S(r₁, s₁) and S(r₀, s₁) are `trunc 0`, so is S(r, s).

*Proof.* By Lemma 1 at (r₀, s₁) two arrows h ; r → h ; s with equal ends are equal (`fE`). So the maps from S(r, s) to S(r₀, s₀) and S(r₁, s₁) together are monic (`mo`). An object with two maps to sets that together are monic is a set (part 4 of the vignette): two of its parallel arrows give maps out of V ⊗ I that are equal after both maps, and cells of type ≡ in it are unique by Hedberg's argument. ∎

For L = ⊤ this is step 1 of §1 at n = 1, for points ⊤ → C (`homR`).

## 3. The step over any base

*Checked terms, vignettes 205 to 207 and 213. The Rocq checker accepts all of their items. Reviewed ([PR 4625](reviews/pr4625-homs-over-a-base-2026-12-30.md)): it holds. Vignette 207 has been generalised since, from [I, T] to an object Z.*

(T-hom-pt) is over the core, so a point is a map G → C from a groupoid G, and the hypothesis says that the homs are truncated *over* Core(C) × Core(C). Lemmas 1 and 2 ask that the base is a set, which Core(C) is not. So the hypothesis is stated in C, for arrows over one point of the base.

> **Definition.** Let u, v : L → B. The hom from u to v is `trunc 0` over L if for every h : V → L and all arrows f, g : h ; u → h ; v
> (c) f ≡ g if there is a 2-cell f → g, and
> (m) parallel 2-cells f → g are equal.

There is a last diagram of this kind, so (c) and (m) are one cell each (`W3`, `kk_213`, vignette 213). For L = ⊤ they say that Hom_B(u, v) is `trunc 0`.

> **Lemma 3** (`g3p`, vignette 213). If the hom from u to v is `trunc 0` over L, parallel 3-cells between arrows h ; u → h ; v are equal.

*Proof.* The proof of vignette 191. It uses (c) and (m) of B at V and at V ⊗ I, only at arrows over one point of L. The point over V ⊗ I is h, constant along I. ∎

Now let q : K → W be a map, and let L be the object of pairs of points of K over one point of W (`LW`). For W = ⊤ this is K × K. A map e : K → C has *truncated homs over W* if the hom from pr₁ ; e to pr₂ ; e is `trunc 0` over L.

> **Theorem** (`cS1`, `mS1`, vignette 205). Let e : K → C have truncated homs over W. Let E : P → [I, C], s : P → S and n : S → W be maps, such that the two ends of E are k₀ ; e and k₁ ; e, with k₀ and k₁ both over s ; n. Then E has truncated homs over S.

*Proof.* Let x, y : V → [I, C] be two values of E over one point of S. Then their four ends are values of e over one point of W.
1. (c): an arrow x → y is given by its two ends and a 2-cell. A 2-cell f → g gives 2-cells between the ends, so f and g have equal ends by (c), and equal squares by (m) (`cRk`).
2. (m): a 2-cell of [I, C] is given by its two ends and a 3-cell of C. The ends of α and β are equal by (m), and the 3-cells by Lemma 3 (`mRk`). ∎

Here K, W, P and S are any objects. For W = S = ⊤, K = Core(C) and P = Core([I, C]) this is step 1 of §1 at n = 1: the ends of a point of [I, C] are points of C, by the universal property of the core. For W = ℕ it is a step for a family of objects C over ℕ. The conclusion for E has the form of the hypothesis for e, so the step can be repeated (vignette 206 does it twice).

### All levels at once

Let q : T → ℕ be a family of objects T_n, and e : K → T a map, the points. Write K₊ for the object of points of K over a successor (`KS`). The data of the *shift* say that T_{n+1} is [I, T_n]:
- an object Z with maps ψ : Z → [I, T] and φ back, with ψ ; φ ≡ 1_Z. It stands for [I, T];
- ρ : K₊ → Z, where the ends of ρ ; ψ are k₀ ; e and k₁ ; e, with k₀ and k₁ one level down in K;
- λ : Z → T with ρ ; λ ≡ e on K₊;
- λ is full and faithful on arrows and 2-cells (given once, for the last pair of parallel 2-cells between images of λ).

> **Theorem** (`cAll`, `mAll`, vignette 207). If (c) and (m) hold for the pairs of points of K over 0, they hold for the pairs over one n, for all n. So e has truncated homs over ℕ.

*Proof.* Let N′ be the last object with a map n to ℕ such that (c) and (m) hold for the pairs over n (`QI`). It is enough to give a point of N′ over 0 and a map N′ → N′ over the successor (`indC`, `indM`, by recursion on ℕ and its uniqueness). The first is the hypothesis. For the second, let x, y be values of e over n + 1, and F, G : x → y. By ρ and λ they are the images of arrows of Z between points with ends in K over n. After ψ the theorem above applies, with W = N′, and φ brings the result back (`stC`, `stM`). ∎

That ℕ is a set (vignette 184) is used once, to read an arrow of ℕ as a cell of type ≡.

### The family of the cubes

*Checked terms, vignettes 229 to 234. The Rocq checker accepts all of their items. Reviewed ([PR 4667](reviews/pr4667-family-of-the-cubes-2026-12-30.md)): it holds.*

The object [Q, C] := ∀(q : W → ℕ, Q ↓ W → C) of the sheet's §8 has the right points at groupoids W, but not the right arrows: an arrow of it over k is a map out of I × Q_k, and T needs maps out of I ⊗ Q_k. So the family is given by its values:

μ(X;  F : X → ⋆;  z : ⊤ → X over C;  d : Core(X) → X over x ↦ [I, F(x)]).

The value of d is a term U(X; Ψ) over Core(X) (sheet §8), and T (`TQ`, vignette 229) is the pullback along a map g : ℕ → X. That map comes from recursion into Core(X), since z and d lift to Core(X). So T₀ = C and T_{n+1} = [I, T_n].

> **Theorem** (`cCb`, `mCb`, vignette 234). If Core(C) → C has truncated homs over ⊤, then Core(T) → T has truncated homs over ℕ.

*Proof.* The data of the shift, for K = Core(T):
1. *Z.* The object of arrows of F(x) is the fibre over d(x), by (lift) at d. So the pullback Z of the object of arrows along g is T pulled back along the successor (`ZP`, vignette 233). This is two uses of the pasting of pullbacks (`paste`, vignette 230).
2. *ψ and φ.* An arrow of T is constant in ℕ, as ℕ is a set. So it is a point of ℕ with an arrow of the fibre over it, which is a point of Z (`RZ`, `ZR`, `ZZ`, vignette 231). The theorem above asks only for ψ ; φ ≡ 1_Z. The other composite is 1 too (`u_RZ`, vignettes 281 and 285), so Z is equal to [I, T] as an object, and §4 uses that.
3. *λ.* The leg of a pullback along a map s of sets with a retraction is full and faithful: a pair of parallel 2-cells is one map out of a free such pair, and that map lifts (`laf`, `laE`, vignette 230). The successor has the predecessor as retraction.
4. *k₀ and k₁.* A map to T lifts to Core(T) if it starts at a groupoid, so K₊ has to be one. A retract of a groupoid is a groupoid (`coL`, vignette 232). K₊ is a retract of Core(T): send a point over a successor to itself, and a point over 0 to the constant arrow at it. This map by cases on ℕ is a value of a map from ℕ to a Π-object (`cases`).
5. *Level 0.* T₀ is C, so the homs of T over 0 are those of C by 3 (`zeta`). The points over 0 come from points of C because every point of T has a first corner, by recursion on ℕ (`crn`, `crz`). ∎

## 4. From the cubes to C, at n = 1

*Checked terms, vignettes 280 to 286. The Rocq checker accepts all items of 280 to 284. Vignettes 285 and 286, which hold the induction and the conclusion, have no complete Rocq check: the runs were stopped when this work was paused. Reviewed ([PR 4735](reviews/pr4735-t-hom-pt-n1-and-imports-2026-12-30.md)): it holds.*

> **Theorem** (`tr1C`, `tr1M`, `tr1D`, vignette 286). Let Core(C) → C have truncated homs over ⊤. Then for all arrows f, g : x → y of C, over any object and not only at points,
> (c) f ≡ g if there is a 2-cell f → g, and
> (m) parallel 2-cells f → g are equal.
> So C has the datum (s, ε) of `trunc 1`.

The theorem of §3 is about points of T, and (cubes) is about maps out of Q. They have to be compared, but a term for Core(T) ≃ Core([Q, C]) is not needed. The induction is done on cubes of parallel pairs instead.

Let P₃(B) be the object of parallel pairs a, b : f → g of B. Say that B is *thin at E* if (c) and (m) hold for all such data of B over Core(Y) ⊗ E, for every Y. Write Q ×_ℕ n for the cubes over n : V → ℕ, with V a groupoid.

1. *From E to E ⊗ I* (vignette 282). Let B and [I, B] be thin at E. Then B is thin at E ⊗ I. An arrow of maps Core(Y) ⊗ E ⊗ I → B is an arrow of [I, B] over Core(Y) ⊗ E, given by its ends and its square. So (c) for B at the ends and (m) for the square give (c), and vignette 202 gives (m) in the same way.
2. *[I, T] is thin where T is.* [I, T] is the pullback of T along the successor (§3), and its map to T is monic, as the successor is. This is where the other composite ψ ; φ is needed.
3. *From n to n + 1* (vignettes 283 and 285, `gsc`, `gsm`). A cube of dimension n + 1 is r(n + 1, c), where c is the cube, and r is the retraction of ℕ × Q onto the cubes of one dimension (vignettes 215 to 224). It is computed from the last side of c: r(n + 1, c) comes from a map into (Q ×_ℕ n) ⊗ I (`sgmE`). So T is thin at Q ×_ℕ (n + 1) if it is thin at Q ×_ℕ n.
4. *Dimension 0* (`hc0`, `hm0`). A cube over 0 is a corner, so the data are data at points, and this is the theorem of §3.
5. *All dimensions* (`hQc`, `hQm`). The object of all n with (c) and (m) has a point over 0 and a map over the successor, so by recursion on ℕ and its uniqueness T is thin at every n. As c = r(p c, c) for every c in Q, T is thin at Q.
6. *C itself.* C → T is monic (`zeta_234`, §3), so C is thin at Q ×_ℕ n for every n.
7. *(cubes)* (vignette 286). Let e : P₃(C) → P₃(C) send (x, y, f, g, a, b) to (x, y, f, f, 1, 1). By 6 it fixes every cube of P₃(C), so Cube(e) ≡ 1, and by (cubes) e is an equality. The generic f and g are equal after e, and so are a and b. As e is an equality, f ≡ g and a ≡ b. ∎

So (cubes) is used once, for one endomap, and the tensor and the product differ only by a groupoid factor, where they agree.

*The side of the cubes.* The argument in §1 puts the cube before the cells and `trunc n` puts it after them. That needs no separate proof here: the conclusion is about data over any object, which is what the datum asks for.

## 5. What the proof does not use

No fibration, no transport, no core of a product and no (img). It uses (cubes), (arrow), and limits at n − 1. The statement for all k at once is an induction over ℕ (§3). It uses a first structure with a family over its carrier, for the family of the cubes, and recursion on ℕ. The step at one level uses neither.

## 6. What is left

*n ≥ 2.* The step of §2 needs (T-lim) at n − 1 ≥ 1 for one diagram, two legs with one arrow between them. It is a checked term at n − 1 = 1 (vignettes 190 to 193), so n = 2 is the next case. §4 then has to be redone with one more layer of cells. Paused by Anthony, 2026-12-31. The files that vignettes 285 and 286 need for Rocq are exported with `--rocq` (6 to 7 GB of memory each); the replay is what is left.
