# Which localisations keep the Gray tensor: a repair of Campion's Theorem 3.14

*2026-12-30, thread "Learn from paper's Gray product", ledger S191. Argument level, [read](reviews/gray-localisations-and-tensors-reading-2026-12-30.md): the results hold, and the proofs in §1 and §5 are repaired. Campion's paper is* The Gray tensor product of (∞,n)-categories, *[arXiv:2311.00205](https://arxiv.org/abs/2311.00205). C° is C with the cells of every dimension reversed. ⊗ is the Gray tensor in the orientation of `conventions.md` §2, □¹ is the arrow, and t_C : C → pt.*

## 0. Result

- **Theorem 3.14 of that paper is false as stated** (§2). It says that a set of maps {Σⁿ t_C | n ≥ N(C)}, for any objects C, gives a localisation that is compatible with ⊗. The error is in Lemma 3.8, which has the wrong side: the cylinder □¹ ⊗ C with its two ends collapsed is Σ(C°), not ΣC.
- **It holds exactly when the set also inverts the maps of the duals C°** (§3, Theorem 1).
- **Corollary 3.15 holds** (§4). This is what our notes use: Cat_n, truncation levels that decrease, Rezk completion and coinductive completion. In each case C° gives the same localisation as C. So no result of ours changes, and the notes now cite the corollary and this proof.

*Sources.* That the theorem fails was reported in an audit that comes with arXiv:2612.47110. That paper and its audits were written by AI and, as its author says, not checked line by line by a person. So nothing here relies on them. The counterexample in §2 is another one, with a complete proof. The argument in §4 for coinductive completion follows Lemma 25.6.26 of that paper, and is written out here.

*What is assumed.* The biclosed ⊗ on flagged (∞,ω)-categories, and that it is the strict one on finite strongly loop-free Steiner complexes (Campion, Theorem 3.4 and Corollary 3.5); that the cubes are dense (Campion, arXiv:2209.09376). The first two are proved in [`strict-equals-weak-steiner.md`](strict-equals-weak-steiner.md), Corollary 7, and so are the pushouts that attach cells (Theorem A there), because the printed proofs use a pasting theorem whose proof has a false lemma. That note is [read](reviews/strict-equals-weak-steiner-reading-2026-12-30.md), and holds.

## 1. The two cylinders

In the tensor of chain complexes, with i the arrow of □¹ and c a cell of C:
```
∂(c ⊗ i)  =  ∂c ⊗ i  ±  (c ⊗ 1 − c ⊗ 0)
∂(i ⊗ c)  =  (1 ⊗ c − 0 ⊗ c)  −  i ⊗ ∂c
```
Collapse the two ends. On the right cylinder the boundary of c ⊗ i is ∂c ⊗ i, so the result is ΣC. On the left cylinder it is −i ⊗ ∂c, so every cell of C is reversed, and the result is Σ(C°).

*Example.* Let C have the arrows 0 → 1 and 0 → 2. In □¹ ⊗ C collapsed there are 2-cells from i ⊗ 1 to i ⊗ 0 and from i ⊗ 2 to i ⊗ 0. In ΣC the 2-cells go from Σ0 to Σ1 and to Σ2. These are not isomorphic.
```
(R)   ΣC      =  (C ⊗ □¹) ⊔_{C ⊗ ∂□¹} ∂□¹
(L)   Σ(C°)   =  (□¹ ⊗ C) ⊔_{∂□¹ ⊗ C} ∂□¹
(5)   □¹ ⊗ ΣC  =  ((ΣC ∨ □¹) ⊔_{∂□¹} (□¹ ∨ ΣC)) ⊔_{Σ(∂□¹ ⊗ C)} Σ(□¹ ⊗ C)          and its mirror for ΣC ⊗ □¹, with the ends of the inner □¹ exchanged
```
In (5) there is no dual. For a cell c of dimension ≥ 1, Σ(i ⊗ c) and i ⊗ Σc have the same boundary formula. For a point c, with x and y the ends of ΣC, ∂(i ⊗ Σc) = (i ⊗ x + 1 ⊗ Σc) − (0 ⊗ Σc + i ⊗ y), which is the path through 1 ⊗ Σc minus the path through 0 ⊗ Σc.

*Proof that these hold for flagged categories.*
- *Reduction to globes.* All terms preserve weakly contractible colimits in C, and the maps are natural for strict C in Θ, so they extend to all C. (Connected colimits are not enough: a point glued to itself along a circle of identities is a circle.) Every C is the colimit of the objects of Θ and ∅ that map to it. The index category has the initial object ∅, so it is weakly contractible. Objects of Θ are glued from globes along trees. So it is enough to take C a globe or ∅.
- *(5).* All shapes are finite and strongly loop-free, and the pushouts attach cells along their boundaries. So they are the strict ones. (This is Campion's Lemma 3.6 and, in our kernel, Proposition 3 of `cubes-in-place-of-disks.md`.)
- *(L).* This pushout collapses the ends and does not attach cells, so it needs an argument of its own: induction on the dimension of the globe, as in Campion's proof. For C = ∅ and C = □⁰ it is clear. Let C = ΣG, with ends x and y. In (5), collapse 0 ⊗ ΣG and 1 ⊗ ΣG. The first part becomes the two arrows i ⊗ y and i ⊗ x, that is Σ(∂□¹). So the whole becomes
  ```
  Σ(∂□¹) ⊔_{Σ(∂□¹ ⊗ G)} Σ(□¹ ⊗ G)  =  Σ( ∂□¹ ⊔_{∂□¹ ⊗ G} (□¹ ⊗ G) )  =  Σ(Σ(G°))
  ```
  by induction. The end 0 of the inner suspension is i ⊗ y and the end 1 is i ⊗ x. So this is Σ((ΣG)°), with the ends of ΣG exchanged as the dual asks.
- *(R)* is the same with the mirror of (5). ∎

*The strict case is in the literature, with the dual.* Ara–Maltsiniotis (arXiv:1607.00668), B.6.5 and B.6.6, prove (L) for strict ω-categories. Their ΣC has the hom **C°** from 0 to 1, by definition. Campion's proof of Lemma 3.8 cites B.6.6 for his own ΣC, which has the hom C. That is where the dual was lost.

## 2. The counterexample

**The monoid.** M consists of the identity of ℕ and all injections f : ℕ → ℕ whose image has an infinite complement. Call the set of the latter B. B is closed under composition.

> **Lemma.** Every map φ : M → M with φ(1) = 1 and φ(g f) = φ(f) φ(g) is constant at 1.

*Proof.*
1. M is left cancellative: f a = f b gives a = b, since f is injective.
2. The only element of M with a right inverse is 1, since it has to be surjective.
3. For f in B there is g in B with g f = f. Let g be the identity on the image of f, and send the complement of that image injectively into a part of itself whose complement in it is infinite. Then φ(f) = φ(f) φ(g), so φ(g) = 1 by 1.
4. For every h in B there is k in B with g = k h: put k(h(n)) := g(n), and send the complement of the image of h injectively into the complement of the image of g, leaving infinitely many points out. Then 1 = φ(g) = φ(h) φ(k), so φ(h) = 1 by 2. ∎

**The localisation.** Let C := BM, the category with one object and the monoid M, and S := {Σⁿ t_C | n ≥ 0}. Then C° = B(M^op), and by the lemma every functor C → C° is constant.

> **Proposition.** The localisation at S is not compatible with ⊗.

*Proof.* Let Z := Σ(C°).
- *Z is local for S.* Z is a strict 2-category, so its maps from strict categories are the strict functors, a set.
  - n = 0: the endomorphisms of each object of Z are trivial, so a functor BM → Z is an object of Z.
  - n = 1: a functor ΣC → Z is two objects and a functor from C to the hom. The homs are ∅, a point and C°, and functors C → C° are constant.
  - n ≥ 2: it is two objects and a functor from Σⁿ⁻¹C to a hom, which is a 1-category. The 2-cells of Σⁿ⁻¹C and those above go to identities, so the functor factors through Σⁿ⁻¹ pt.
- *If the localisation were compatible,* □¹ ⊗ t_C would be inverted. So would Σ(t_C°) : Σ(C°) → □¹, since by (L) it is the map of pushouts with the parts □¹ ⊗ t_C, ∂□¹ ⊗ t_C and an identity. But Z is not local for this map: the identity of Σ(C°) does not factor through □¹, since M has more than one element. ∎

With the other orientation of ⊗ the same proof uses t_C ⊗ □¹. So the theorem fails in both.

## 3. The repaired theorem

For a set S of maps {Σⁿ t_C | n ≥ N(C)}, with C in some set of objects, let W be the class of maps that the localisation at S inverts. It is closed under composition, 2-out-of-3 and colimits of arrows.

> **Theorem 1.** The localisation at S is compatible with ⊗ if and only if Σⁿ⁺¹ t_{C°} is in W for every C and every n ≥ N(C). Then the reflected tensor is biclosed, the reflector is strong monoidal, and the local objects are closed under both residuals by any object.

*Proof.*
- *What has to be shown.* X ⊗ f and f ⊗ X are in W for f in S and every X. Since ⊗ preserves colimits and the cubes are dense, X may be a cube, and by associativity □¹.
- *Σ and W.* For a tail T_r := {Σⁿ t_C | n ≥ r} with class W(T_r), Σ W(T_r) ⊆ W(T_{r+1}). The suspension with its two end points preserves colimits, and it sends generators to generators.
- *On the right: Σⁿ t_C ⊗ □¹ is in W(T_n), for every C.* For n = 0, t_C ⊗ □¹ is C ⊗ □¹ → ΣC → □¹. By (R) the first map is a pushout of two copies of t_C, and the second is Σt_C. For the step, let f := Σⁿ t_C. By the mirror of (5), Σf ⊗ □¹ is a colimit of the arrows Σf ∨ □¹, □¹ ∨ Σf, Σ(f ⊗ ∂□¹), Σ(f ⊗ □¹) and identities. The first three are colimits of copies of Σf and identities. The last is in W(T_{n+1}) by the induction hypothesis.
- *On the left.* Let U_n be the class of the maps Σᵏ t_C and Σᵏ⁺¹ t_{C°} with k ≥ n. The same induction gives □¹ ⊗ Σⁿ t_C in U_n. For n = 0 the factorisation is □¹ ⊗ C → Σ(C°) → □¹ by (L), with second map Σt_{C°}. The step uses (5). If the condition holds, U_n ⊆ W for n ≥ N(C).
- *The condition is needed.* If □¹ ⊗ f is in W for f := Σⁿ t_C, then so is Σ(f°), by (L) as in §2. And Σ((Σⁿ C)°) ≅ Σⁿ⁺¹(C°), since reversing a suspension exchanges its two ends and reverses the cells.
- *The rest.* A localisation compatible with ⊗ has a reflected monoidal structure (Lurie, HA 4.1.7.4). A map f in W into a residual of a local Z is the map f ⊗ X or X ⊗ f into Z. ∎

## 4. Corollary 3.15

> **Corollary.** The following localisations are compatible with ⊗, and so are their intersections: (∞,n)-categories; for a weakly decreasing d, categories whose spaces of m-cells with given boundary are d(m)-truncated; Rezk completeness from any dimension R on; coinductive completeness from any dimension on.

*Proof.* Each is the localisation at a union of tails {Σᵏ t_C | k ≥ r} with the following C. W only grows when tails are joined, so it is enough to check Theorem 1 for each.
- *Dimension n:* C = □¹, from n on. C° ≅ C.
- *Truncation:* C = the sphere S^{d(m)+1}, a space, so C° ≃ C. The definition has only Σᵐ t_C, for each m, and not its suspensions. But for k ≥ m they are inverted too: Z is local for Σᵏ t_C if and only if the space of objects of every k-fold hom of Z is d(m)-truncated. For k ≤ n it is d(k)-truncated, and d(k) ≤ d(m). For k > n, the n-fold homs are spaces, which are d(n)-truncated, and the higher homs are path spaces of these.
- *Rezk:* C = the walking isomorphism, with C° ≅ C.
- *Coinductive:* C = J, a walking coinductive equivalence: □¹ → J is a cofibration and J → pt a trivial fibration in the folk model structure. J° is another one, since reversal preserves both classes and fixes □¹. So it is enough to prove the next lemma, for K := J°. ∎

> **Lemma.** Let J and K be walking coinductive equivalences, and W the class of the tail {Σᵏ t_J | k ≥ 0}. Then t_K is in W, and so Σᵏ t_K is in the class of the tail from k.

*Proof.*
1. The map K ⊔ K = ∂□¹ ⊗ K → J ⊗ K (strict tensor, along the two end points of the arrow of J) is a cofibration, by the pushout–product property of the folk model structure (Ara–Lucas, arXiv:1909.13564). K → pt is a trivial fibration. So there is a strict functor h : J ⊗ K → K which is the identity at one end and constant at a point s of K at the other.
2. For strict A and B there is a natural map N A ⊗ N B → N(A ⊗ B) from the tensor of the nerves, since N A and N B are colimits of objects of Θ, on which the two tensors agree. So h gives a map H : J ⊗ K → K of flagged categories with the same values at the ends.
3. t_J ⊗ K : J ⊗ K → K is in W, by the part *on the right* of Theorem 1, which has no condition. The two end inclusions K → J ⊗ K are sections of it, so after localisation they are equal. So 1_K and s ∘ t_K are equal after localisation. As t_K ∘ s = 1, t_K is inverted.
4. The rest is Σ W(T_r) ⊆ W(T_{r+1}). ∎

**What our notes use.** They cite Theorem 3.14 for Cat_{k−1} and for the coinductive completion only. Both are cases of the corollary. The one note that used it for an object C of its own, `reviews/marked-gluing-nu-coherence-second-reading-2026-12-22.md`, is treated in §5.

## 5. One use with other objects

The soundness of the clock rules (`kernel-soundness.md`, the parts on marked gluing) localises C at the maps Σⁿ t_E, where E is the walking reversal tower, the walking coinductive isomorphism of Ozornova–Rovelli–Walde (arXiv:2603.11005, Construction 5.35). It has an arrow f, **two** candidates g₋ and g₊ for its inverse, a cell between g₊ f and 1, a cell between f g₋ and 1, and for each of these two cells the same again, and so on. The second reading used "any object C" for S = {all Σⁿ t_I and Σⁿ t_E}, with I the walking isomorphism. Theorem 1 asks for more, and it holds.

*Two facts about E.* (a) It is glued from its two ends by attaching cells. (b) E → pt has lifts against every ∂Dⁿ → Dⁿ (Corollary 5.39 there; for the tower with both cells directed to the identities, `conjectures/answered/invertibility-certificates-r3-2026-11-23.md`).

> **Proposition.** The localisation at {Σⁿ t_I, Σⁿ t_E | n ≥ 0} is compatible with ⊗.

*Proof.* I° ≅ I, so by §4 we may work in complete categories. By Theorem 1 and Σ W ⊆ W it is enough that t_{E°} is in W. The proof is that of the lemma in §4, with cells attached in place of the folk model structure.
1. Reversal preserves the maps ∂Dⁿ → Dⁿ up to isomorphism. So (a) and (b) hold for E° too.
2. E ⊗ E° is obtained from ∂□¹ ⊗ E° by attaching one cell x ⊗ y for each cell x of E other than the ends and each cell y of E°, since the tensor of two attachments is an attachment (§1, *What is assumed*). So by (b) for E° there is a map h : E ⊗ E° → E° which is the identity at one end and constant at a point s at the other.
3. t_E ⊗ E° is in W, by the part *on the right* of Theorem 1. As in the lemma, 1 and s ∘ t_{E°} become equal after localisation, so t_{E°} is inverted. ∎

*Which completion this is.* It is the coinductive completion of Ozornova–Rovelli–Walde (their Proposition 5.29), which is the model D of our notes. So for D this proposition is enough, and no comparison of E with the strict J of §4 is needed.

> **Correction, 2026-12-30** (`reviews/gray-localisations-and-tensors-reading-2026-12-30.md`). The first version described E with one candidate g for both cells, and used that such an E becomes a point when all its cells are inverted. That is false. The cells α : g f → 1 and β : f g → 1 have the same boundary f + g in chains, and the only 3-cells over them have the boundaries ±(α + α′) and ±(β + β′), with α′ and β′ their reverses. So α − β gives H₂ = ℤ. The proof also used that the reverse of a root is a root, which is immediate only for one candidate. The proposition holds, by the proof above.

## 6. Where the notes use Lemma 3.8

Lemma 3.8 in the printed form gives ΣC for the left cylinder, and (L) gives Σ(C°). I went through every place in `notes/` outside `archive/` that cites it. None needs a change of result:
- `grpd-datum.md` (K2), `reviews/filler-half-k2-prime-check-2026-12-22.md` and the files `wide-invertible-subobjects-analysis` and `relative-groupoid-datum-analysis` in `conjectures/answered/` use it for globes and the collapses between them. A globe is isomorphic to its dual. The second formula in the last file, "Σf is the pushout of I ⊗ f", holds with f° for general f, and is used at the collapses σ_j only.
- `conjectures/answered/gray-cartesian-locality-classes-2026-12-15.md`, Theorem 1.2, uses it for any A: if κ_{I,A} is an equivalence, then so is ΣA → Στ₀A, so A is a space. With (L) this reads Σ(A°) → Στ₀(A°), so A° is a space, and then A is one.

Our own Σ_L V and Σ_R V (`cubes-in-place-of-disks.md`) are defined by the two cylinders and keep them apart, so nothing there depends on the lemma.
