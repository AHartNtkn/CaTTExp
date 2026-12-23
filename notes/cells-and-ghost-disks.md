# (cells), and disks of infinite dimension

*2026-12-23, ledger S109. By "Find what was smuggled into the kernel", at the coordinator's request. The question: does (cells) follow from the other rules of the sheet, now that (lift) covers arrows into a limit? Continues `one-comparison-principle.md` §4.1 and `conjectures/cells-detect-equivalences-fixed-points.md`. Argument level, **unread**. I = ⟦D¹⟧, ΣY is Y ⊗ I with its two ends collapsed.*

## 0. Outcome

1. **Not settled.** I have no proof and no full model. But (cells) does not follow from the rules other than descent and (img), and descent would have to be used in a proof (§2.5). There is also a model where descent at → holds and (cells) fails, and descent at ≡ fails there (§2.6). So a proof has to use descent at ≡, or (img).
2. **What a proof would have to exclude is one kind of object** (§1): an object X with X ≃ ΣX that is not the infinite sphere. Every other rule allows it, as far as I can see.
3. **There is a candidate for a model, and it has the Gray tensor** (§2): ω-categories with formal limits of finite ones added. It contains a disk of infinite dimension. It satisfies the rules for first and last structures, (shape), and (lift) at arrows. **So (cells) cannot follow from §§2 to 6 and ⊗ alone in the external sense of cells** (§2.3). (img), (prod), descent, and cells with parameters in the groupoids of the model itself are not checked, and one of the usual arguments for descent fails there (§2.4).

## 1. What (cells) excludes

> **Proposition.** Let f : X → Y be a map with an equivalence f ≃ Σf. Then Cell(f) is invertible. This uses descent and (img), and not (cells).

*Proof.* For every Z, Hom_{ΣZ}(0, 1) ≃ Z, Hom_{ΣZ}(1, 0) ≃ ∅, the endo-homs are ⊤ (`descent-and-what-it-gives.md` §4.4), and Core(ΣZ) ≃ ⊤ ⊔ ⊤ by the two ends, by (img). So
- the 0-cells of ΣX and of ΣY are both ⊤ ⊔ ⊤;
- the (n+1)-cells of ΣZ are the disjoint sum, over the four pairs of ends, of the n-cells of ⊤, ⊤, ∅ and Z.
The locus in ℕ where Cell(f) is an equivalence contains 0, as f ≃ Σf. If it contains n, then Σf is an equivalence on (n+1)-cells, and so is f. By induction it is all of ℕ. ∎

Let S := colim (∅ → Σ∅ → Σ²∅ → …), the infinite sphere. It has S ≃ ΣS. For any X with X ≃ ΣX, the maps Σⁿ∅ → ΣⁿX ≃ X give S → X, which is its own suspension.

> **Corollary.** (cells) implies: if X ≃ ΣX, then S → X is invertible.

Call an X that violates this a **ghost disk.** It has the same cells as S in every dimension, in families over groupoids, and is not S. In words: it has one more cell, whose dimension is above all numbers. *Conversely* a model of the other rules with a ghost disk refutes (cells). I do not know that every failure of (cells) gives a ghost disk.

**What (lift) at arrows adds.** It computes ⟦D¹⟧ ⊗ ⟦Dʲ⟧ for numbers j. A ghost disk G is ΣG, and G ⊗ I is a new object, on which the clause says nothing. The clause is about cells of an object, and G has no cells that S does not have. So it neither excludes G nor helps to build Y → X from values on cells.

## 2. A candidate with the Gray tensor

### 2.1 The disk of infinite dimension as a formal limit
Let δ : Dⁿ⁺¹ → Dⁿ collapse the top cell to an identity. Take the **formal** limit G := "lim" (… → D² → D¹ → D⁰), a pro-object. Then:
- ΣG = "lim" Dⁿ⁺¹ = G.
- Maps ⟦Dᵐ⟧ → G are lim_n Map(Dᵐ, Dⁿ). For n > m the cells of dimension ≤ m of Dⁿ do not depend on n. So these are the m-cells of S.
- The honest limit of the Dⁿ in Cat_ω is S. The formal one differs in the maps *out* of it: Map(G, Z) = colim_n Map(Dⁿ, Z) for an ω-category Z.
- *S → G has no section.* A map G → S is a map Dⁿ → S for some n. Its composite with G → Dⁿ⁺¹ does not depend on the top cell of Dⁿ⁺¹, and the projection G → Dⁿ⁺¹ does.

### 2.2 The category
Let 𝒞 be the compact objects of Cat_ω. It is closed under finite colimits, ⊗ and ×, up to the check for × on disks. Let 𝒫 ⊂ Pro(𝒞) be small, contain 𝒞 and G, and be closed under finite colimits, ⊗ and ×, where ⊗ and × are taken level by level. Put **𝒱 := Ind(𝒫).**
- 𝒱 is presentable, and Cat_ω = Ind(𝒞) → 𝒱 is fully faithful and preserves colimits, ⊗ and ⊤.
- *⊗ is closed.* On Pro(𝒞) finite colimits are computed level by level, so ⊗ preserves them in each variable. Its extension to Ind(𝒫) preserves all colimits in each variable. The same holds for ×, which is the product of 𝒱. So 𝒱 has A\C, C/A and A\ᵐC.
- G ⊗ I = "lim" (Dⁿ ⊗ I). **This answers question 3 of the conjecture for the tensor alone:** there is a closed Gray tensor that agrees with that of Cat_ω, in the presence of G ≃ ΣG.

### 2.3 What holds
Limits, first structures, and last structures with sources X in a list and A × X exist, since 𝒱 is presentable and these functors preserve colimits. (shape) and (lift) at arrows hold, since ⟦Dᵏ⟧, ⟦D¹ ⊗ Dʲ⟧ and the comparison between them come from Cat_ω and L ⊗ – ⊗ R preserves colimits. For a *space* K, S → G is an equivalence on Map(K × Dᵐ, –), by 2.1, and it is not an equivalence.

So no argument that uses only these rules, and cells in families over spaces, proves (cells).

### 2.4 What is not checked, and where it can fail
1. *Groupoids of 𝒱.* (cells) has Core inside 𝒱, so parameters in objects such as the free groupoid on W for W in 𝒫. The proposition of §1 would give this from descent and (img).
2. *(prod).* Both sides preserve colimits in each variable, so it can be tested on 𝒫. There one needs that a map out of A ⊗ B, for pro-objects, inverts the mixed cells at some finite level if it inverts them at all arrows of A and B in 𝒱. For general pro-objects this is a compactness statement that can fail. A small 𝒫 may avoid it.
3. *Descent and (img).* The expected route is 𝒱 ≃ 𝒱-Cat, and then straightening. *Here is the difficulty.* The homs of an object glued from cells are infinite colimits of words. In Pro(𝒞) a map from G into such an object is a compatible family of maps from finite levels, and the length of the words may grow with the level. Such a map does not factor through words of bounded length, as it would in 𝒱-Cat. So 𝒱 is probably **not** a fixed point, and should be replaced by one that has only the maps of bounded length. The tensor would then have to be constructed again.

4. *Literature* (searched 2026-12-23). I found no answer. Goldthorpe (arXiv:2307.00442, 2403.14827) treats the initial and terminal fixed points and has nothing on tensors. Work on the Gray tensor (Campion arXiv:2311.00205; arXiv:2510.10504, of which I had only part of the text) is about Cat_ω, not about a general 𝒱.

So the honest status: the tensor is not an obstacle to a ghost disk, as was feared. The obstacle is descent and the tensor at the same time.

### 2.5 A fixed point with a closed Gray tensor and a ghost disk
*Added later the same day, unread. It is better than 2.2: the equivalence with 𝒱-Cat holds, and what fails is descent.*

S has two parallel cells in each dimension. So a map S → X is an infinite sequence of parallel pairs in X; call it an **infinite sphere** of X. It is *degenerate* if it factors through a collapse S → Dⁿ.

**Definition.** An object of 𝒲 is an ω-category X with a set P of components of Map(S, X), the **marked** spheres. P contains the degenerate ones, and it is closed under composition of spheres along k-cells, for every k. Maps preserve marked spheres. A tensor: (X, P) ⊗ (Y, Q) is X ⊗ Y, with the marks generated by p ⊗ y and x ⊗ q, for p in P, q in Q and objects x, y.

1. *𝒲 ≃ 𝒲-Cat.* A sphere of X is a pair of objects x, y with a sphere of X(x, y). So P is the same as a set of marked spheres on each hom. The conditions at k ≥ 1, and on degenerate spheres of homs, say that the homs are in 𝒲. Those at k = 0, and on constant spheres, say that composition and units are maps of 𝒲. Here a sphere of a product is marked iff both components are.
2. *Ghost disk.* Let S have only the degenerate marks. These are closed under composition, since two spheres that factor through Dⁿ have a composite that does. The identity of S is not degenerate. Let G be S with all marks generated by the identity. Then ΣG = G, and S → G is not invertible. It is an equivalence on Map(K × Dⁿ, –), as K × Dⁿ has the least marks.
3. *Groupoids.* A groupoid object of 𝒲 is a space, and a sphere in a space is constant, since |S| is contractible. So its marks are the least ones, and 2 covers all parameters K inside 𝒲. **(cells) fails in 𝒲.** This settles item 1 of 2.4 here.
4. *The tensor is closed.* Colimits in 𝒲 are those of Cat_ω with the generated marks. Since – ⊗ y is a functor, (p₁ ∗ p₂) ⊗ y = (p₁ ⊗ y) ∗ (p₂ ⊗ y), and every object of a colimit comes from one of its parts. So ⊗ preserves colimits in each variable. It is associative with unit ⊤, and it agrees with that of Cat_ω on least marks. × is closed too.
5. *(prod) holds:* (p, q) = (p, id) ∗₀ (id, q), so the marks of X × Y are the generated ones.

So **(cells) does not follow from (shape), last structures, (lift) at arrows and (prod)**, all with a closed ⊗ and with 𝒲 ≃ 𝒲-Cat.

*Descent at → fails for this tensor.* A sphere of [I, X] is marked as soon as its two ends are. Take spheres σ₀, σ₁ of A that are marked, and an unmarked m with arrows u : σ₀ → m and v : m → σ₁ of spheres. In A ⊗ I the arrow (u, 0), (m, c), (v, 1) from (σ₀, 0) to (σ₁, 1) is marked. Let E₀ := A, E₁ := A × F and h := (1, f). The transport of σ₀ along it is (σ₁, f(m)), and f(m) need not be marked. So L(h) is not a fibration. ∎

*What a repair needs.* More marks on X ⊗ Y: the total spheres of p ⊗ q, whose n-cells are the boundaries of eₙ ⊗ eₙ. Then (p₁ ∗ p₂) ⊗ q has to be generated by the pᵢ ⊗ q. In Dⁿ that needs whiskers in all dimensions up to n, so an infinite nest of them. The marks would have to be closed under such nests, without the identity of S becoming marked. That is the remaining question, and it is much smaller than the one in 2.4.

### 2.6 A model with descent at → in which (cells) fails
*Added 2026-12-23, unread. This is the completed reduced power of `one-comparison-principle.md` §4.1, where it was given up because ΩS¹ is wrong in it. What is new is that descent at → holds.*

Let 𝒵 be the reduced power of Cat_ω: objects are sequences (X_n), and maps are sequences of maps, defined and compared for all large n. Let 𝒵₀ ⊂ 𝒵 be small, contain the constant sequences of disks and S := (S), G := (Dⁿ)_n, and be closed under finite limits and colimits, ⊗, ×, [I, –] and the core taken at each n. Put **𝔐 := Ind(𝒵₀).** So finite constructions are made at each n, and infinite colimits are formal.

1. *Structure.* ⊗ and × preserve finite colimits in each variable in 𝒵₀, so they are closed on 𝔐. (shape) and (lift) at arrows hold, since the disks are constant and ⊗ is taken at each n. (prod) holds: X × Y is X ⊗ Y with one universal family of mixed cells inverted, which is a finite colimit, and so it is taken at each n.
2. *The core.* For Y in 𝒵₀ the core at each n is the core in 𝔐. Let K be a groupoid of 𝔐 with a map to Y, and W → K a map from W in 𝒵₀. Then [I, W] → [I, Y] lands in the invertible arrows, so W → Y factors through the core at each n.
3. ***(cells) fails.*** ℕ is the formal sum of points, and D the formal sum of the Dᵏ. So Cell(f) is invertible iff Core([Dᵏ, S]) → Core([Dᵏ, G]) is, for each number k. At n > k, the ω-categories S and Dⁿ have the same k-cells. So this holds for each k, and S → G is not invertible at any n. ∎
4. ***Descent at → holds.***
   - *Fibrations of 𝔐 are filtered colimits of fibrations of 𝒵₀.* Let p : E → A be a fibration, and write p as a filtered colimit of p_i : Y_i → A_i in 𝒵₀. Then T E is the filtered colimit of the free fibrations T Y_i. Maps of fibrations out of T Y_i are maps out of Y_i, so T Y_i is compact among fibrations. E is T E with one 2-cell inverted, between the maps (e, f, g) ↦ (e, f ; g) and (α(e, f), g) from T T E to T E. Indeed inverting it is the same as inverting ρ : 1 → η α, and α ; η is a retraction. These two maps and the 2-cell are maps of fibrations. So this finite diagram comes from 𝒵₀ at a cofinal set of stages, and so does its colimit, by Proposition B at each n.
   - *A map h : E₀ → E₁ over A* is then a filtered colimit of maps h_k over A_k between fibrations of 𝒵₀: factor E₀,ₖ → E₁ through a stage E₁,ₗ and pull that back to A_k.
   - G_→(h) is made of finite limits, finite colimits and – ⊗ I. So it is the filtered colimit of the G_→(h_k), which are fibrations with the right ends at each n. Pullbacks commute with filtered colimits. So G_→(h) is a fibration with the right ends. ∎
5. *Descent at ≡ fails.* S¹ is a finite colimit, so it is the constant sequence, and ΩS¹ is the constant sequence (ℤ). That is not the formal sum of points ℤ of 𝔐: it has the element (n)_n. The step in 4 that fails at ≡ is the second one. If h is invertible, the h_k need not be.
6. *Not checked:* (img).

**So a proof of (cells) has to use descent at ≡, or (img).** This fits the obstacle of 2.4 and 2.5. In 𝔐 a word may have a length n that grows with the level, and descent at ≡ is the rule that says that words have finite length.

## 3. "m is a lift" follows

*A second result, on (effective) at →.* Its last clause says that the arrows m : e → h(e) of L(h) are lifts. In `what-could-still-go.md` §3a I left this open.

> **Proposition.** Given (universal) at → and the other clauses of (effective), m is a lift.

*Proof.* Let h : E₀ → E₁ be a map over A. L(h) is a fibration over A ⊗ I with ends E₀, E₁, by the first two clauses. Let t be its transport, ℓ : e → t(e) the lift, and v : t → h the vertical cell with m ≅ ℓ ; v. Let Z be any object and z₁ : E₁ → Z.
1. *Maps out of L(h) in two ways.* By its definition, a map L(h) → Z that is z₁ on E₁ is a cell m′ : z₀ → h ; z₁, for some z₀ : E₀ → Z, with invertible squares at vertical arrows. By (universal) for the fibration L(h), it is also a cell ℓ′ : z₀ → t ; z₁ of the same kind. The two are related by m′ ≅ ℓ′ ; (v ▹ z₁), since m ≅ ℓ ; v. So **composition with v ▹ z₁ is an equivalence** from cells z₀ → t ; z₁ to cells z₀ → h ; z₁, among those with invertible squares at vertical arrows. This holds for each z₀.
2. *v has invertible squares at vertical arrows.* m and ℓ do, the second by Lemma N of `reviews/descent-proof-with-lifts-check-2026-12-23.md`. So the square of v becomes invertible after ℓ, and by j it is invertible.
3. Take Z := E₁, z₁ := 1 and z₀ := h. The identity of h is w ; v for some w : h → t.
4. Take z₀ := t. The cells 1 and v ; w both go to v, since v ; w ; v ≅ v by 3. By 1 they are joined. So w is an inverse of v on both sides. ∎

*Since then:* (universal) at → is derived from (effective) with this clause (`descent-is-effectivity.md` §3). So the two are equivalent given the rest, and the clause stays. So the clause can go from the rule, **as long as (universal) at → is a rule.** If (universal) at → is derived one day, that derivation must not use this clause, or the clause has to stay. It is also what gives (DESC) its cell ζ, so it stays as a derived fact. The directed 2-cell that was left over in §3a disappears because 1 is used at z₀ := t, and not only the retraction.

*Check in the models of §3a.* In spaces (M5) the ends clause fails and this one holds, and here the ends clause is used. In (∞,1)-categories with × (M4) the first clause fails already.

## 4. Items

| Item | Owner |
|---|---|
| The question for researchers, `conjectures/cells-detect-equivalences-fixed-points.md`, revised with §§1, 2. Read for terms and claims on 2026-12-23 by "Ask researchers for the smallest kernel", and corrected. **It stays out of the outbox, at low priority:** a counterexample leaves (cells) on the sheet, and a proof for fixed points is a statement about models, so (cells) would stay until someone derives it from the rules. If it is ever sent, someone without project context should read it first | "Find what was smuggled into the kernel", low priority |
| A reading of §1 | requested from the coordinator |
| A reading of §3 | done, "Make the kernel uniform in CaTT style": right. In step 3 the identity cell of h, and in step 4 the identity of t, have invertible squares at vertical arrows, so both are among the cells of step 1 |
| §2.5: marks closed under infinite nests of whiskers, and descent with them; (img) in 𝒲 and in 𝔐 | this thread, low priority |
| A reading of §2.6 | requested from the coordinator |
| A reading of §2.5 | requested from the coordinator |
| The clause "m is a lift" of (effective) | gone from the sheet. The proof that does not use (universal) in the form with L is `descent-one-rule.md` §2 |
