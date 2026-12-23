# (cells), and disks of infinite dimension

*2026-12-23, ledger S109. By "Find what was smuggled into the kernel", at the coordinator's request. The question: does (cells) follow from the other rules of the sheet, now that (lift) covers arrows into a limit? Continues `one-comparison-principle.md` §4.1 and `conjectures/cells-detect-equivalences-fixed-points.md`. Argument level, **unread**. I = ⟦D¹⟧, ΣY is Y ⊗ I with its two ends collapsed.*

## 0. Outcome

1. **(cells) does not follow from the other rules: there is a full model** (§2.7, read). Its objects are ω-categories with a set of marked cells. The marks are respected by every construction, and no rule but (cells) sees them. (gen) fails in it as well. §§2.1 to 2.6 are earlier and weaker models, kept because each shows something else.
2. **Another kind of object that (cells) excludes** (§1): an object X with X ≃ ΣX that is not the infinite sphere. Every other rule allows it, as far as I can see.
3. **An earlier candidate, with the Gray tensor** (§§2.1 to 2.4): ω-categories with formal limits of finite ones added. It contains a disk of infinite dimension. It satisfies the rules for first and last structures, (shape), and (lift) at arrows. **So (cells) cannot follow from §§2 to 6 and ⊗ alone in the external sense of cells** (§2.3). (img), (prod), descent, and cells with parameters in the groupoids of the model itself are not checked, and one of the usual arguments for descent fails there (§2.4).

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
*Added later the same day, read (`reviews/cells-and-ghost-disks-check-2026-12-23.md`). It is better than 2.2: the equivalence with 𝒱-Cat holds, and what fails is descent.*

S has two parallel cells in each dimension. So a map S → X is an infinite sequence of parallel pairs in X; call it an **infinite sphere** of X. It is *degenerate* if it factors through a collapse S → Dⁿ.

**Definition.** An object of 𝒲 is an ω-category X with a set P of components of Map(S, X), the **marked** spheres. P contains the degenerate ones, and it is closed under composition of spheres along k-cells, for every k. Maps preserve marked spheres. A tensor: (X, P) ⊗ (Y, Q) is X ⊗ Y, with the marks generated by p ⊗ y and x ⊗ q, for p in P, q in Q and objects x, y.

1. *𝒲 ≃ 𝒲-Cat.* A sphere of X is a pair of objects x, y with a sphere of X(x, y). So P is the same as a set of marked spheres on each hom. The conditions at k ≥ 1, and on degenerate spheres of homs, say that the homs are in 𝒲. Those at k = 0, and on constant spheres, say that composition and units are maps of 𝒲. Here a sphere of a product is marked iff both components are.
2. *Ghost disk.* Let S have only the degenerate marks. These are closed under composition, since two spheres that factor through Dⁿ have a composite that does. The identity of S is not degenerate. Let G be S with all marks generated by the identity. Then G is its own enriched suspension, by 1, and S → G is not invertible. (With Σ defined by ⊗ this fails: ΣG = S, since the sphere 1_S ⊗ c is not marked. So G is not a ghost disk in the sense of §1, and Hom_{ΣG}(0, 1) = S ≠ G is a short proof that descent fails here. GD-1 of the check.) It is an equivalence on Map(K × Dⁿ, –), as K × Dⁿ has the least marks.
3. *Groupoids.* A groupoid object of 𝒲 is a space, and a sphere in a space is constant, since |S| is contractible. So its marks are the least ones, and 2 covers all parameters K inside 𝒲. **(cells) fails in 𝒲.** This settles item 1 of 2.4 here.
4. *The tensor is closed.* Colimits in 𝒲 are those of Cat_ω with the generated marks. Since – ⊗ y is a functor, (p₁ ∗ p₂) ⊗ y = (p₁ ⊗ y) ∗ (p₂ ⊗ y), and every object of a colimit comes from one of its parts. So ⊗ preserves colimits in each variable. It is associative with unit ⊤, and it agrees with that of Cat_ω on least marks. × is closed too. 𝒲 is presentable, being cocomplete and accessible (S is ℵ₁-compact), so the adjoints exist.
5. *(prod) holds:* (p, q) = (p, id) ∗₀ (id, q), so the marks of X × Y are the generated ones.

So **(cells) does not follow from (shape), last structures with the sources X and A × X, (lift) at arrows and (prod)** (the source N ×_P X is not checked, GD-2), all with a closed ⊗ and with 𝒲 ≃ 𝒲-Cat.

*Descent at → fails for this tensor.* A sphere of [I, X] is marked as soon as its two ends are. Take spheres σ₀, σ₁ of A that are marked, and an unmarked m with arrows u : σ₀ → m and v : m → σ₁ of spheres. In A ⊗ I the arrow (u, 0), (m, c), (v, 1) from (σ₀, 0) to (σ₁, 1) is marked. Let E₀ := A, E₁ := A × F and h := (1, f). The transport of σ₀ along it is (σ₁, f(m)), and f(m) need not be marked. So L(h) is not a fibration. ∎

*What a repair needs.* More marks on X ⊗ Y: the total spheres of p ⊗ q, whose n-cells are the boundaries of eₙ ⊗ eₙ. Then (p₁ ∗ p₂) ⊗ q has to be generated by the pᵢ ⊗ q. In Dⁿ that needs whiskers in all dimensions up to n, so an infinite nest of them. The marks would have to be closed under such nests, without the identity of S becoming marked. That is the remaining question, and it is much smaller than the one in 2.4.

### 2.6 A model with descent at → in which (cells) fails
*Added 2026-12-23, read, and it holds (`reviews/cells-and-ghost-disks-check-2026-12-23.md`, RP-1 to RP-4 written in). This is the completed reduced power of `one-comparison-principle.md` §4.1, where it was given up because ΩS¹ is wrong in it. What is new is that descent at → holds.*

Let 𝒵 be the reduced power of Cat_ω: objects are sequences (X_n), and maps are sequences of maps, defined and compared for all large n. Let 𝒵₀ ⊂ 𝒵 be small, contain the constant sequences of disks and S := (S), G := (Dⁿ)_n, and be closed under finite limits and colimits, ⊗, ×, [I, –] and the core taken at each n. Put **𝔐 := Ind(𝒵₀).** So finite constructions are made at each n, and infinite colimits are formal.

1. *Structure.* ⊗ and × preserve finite colimits in each variable in 𝒵₀, so they are closed on 𝔐. (shape) and (lift) at arrows hold, since the disks are constant and ⊗ is taken at each n. (prod) holds: X × Y is X ⊗ Y with one universal family of mixed cells inverted, which is a finite colimit, and so it is taken at each n.
2. *The core.* For Y in 𝒵₀ the core at each n is the core in 𝔐. Let K be a groupoid of 𝔐 with a map to Y, and W → K a map from W in 𝒵₀. Then [I, W] → [I, Y] lands in the invertible arrows, so W → Y factors through the core at each n.
3. ***(cells) fails.*** ℕ is the formal sum of points, and D the formal sum of the Dᵏ. So Cell(f) is invertible iff Core([Dᵏ, S]) → Core([Dᵏ, G]) is, for each number k. At n > k, the ω-categories S and Dⁿ have the same k-cells. So this holds for each k, and S → G is not invertible at any n. ∎
4. ***Descent at → holds.***
   - *Fibrations of 𝔐 are filtered colimits of fibrations of 𝒵₀.* Let p : E → A be a fibration, and write p as a filtered colimit of p_i : Y_i → A_i in 𝒵₀. Then T E is the filtered colimit of the free fibrations T Y_i. Maps of fibrations out of T Y_i are maps out of Y_i, so T Y_i is compact among fibrations over varying bases. (RP-1: filtered colimits of fibrations along maps of fibrations are fibrations, since T E, L, Q and Inv(P) commute with them.) E is T E with one 2-cell inverted, between the maps (e, f, g) ↦ (e, f ; g) and (α(e, f), g) from T T E to T E. Indeed inverting it is the same as inverting ρ : 1 → η α, and α ; η is a retraction. These two maps and the 2-cell are maps of fibrations. So this finite diagram comes from 𝒵₀ at a cofinal set of stages, and so does its colimit, by Proposition B at each n. (RP-2: the cell is vertical, so at a stage the colimit is the pushout T Y ⊔_{TTY × I} (TTY × J) of fibrations over one base.)
   - *A map h : E₀ → E₁ over A* is then a filtered colimit of maps h_k over A_k between fibrations of 𝒵₀: factor E₀,ₖ → E₁ through a stage E₁,ₗ and pull that back to A_k.
   - G_→(h) is made of finite limits, finite colimits and – ⊗ I. So it is the filtered colimit of the G_→(h_k), which are fibrations with the right ends at each n. The transitions are maps of fibrations, by `descent-single-rule-soundness.md` §2 (RP-3). Pullbacks commute with filtered colimits. So G_→(h) is a fibration with the right ends. ∎
5. *Descent at ≡ fails.* S¹ is a finite colimit, so it is the constant sequence, and ΩS¹ is the constant sequence (ℤ). That is not the formal sum of points ℤ of 𝔐: it has the element (n)_n. The step in 4 that fails at ≡ is the second one. If h is invertible, the h_k need not be.
6. *Last structures with the source N ×_P X* exist, since pullback along a fibration preserves finite colimits at each n, and filtered ones (RP-4).
7. *Not checked:* (img).

**So a proof of (cells) would have to use descent at ≡, or (img).** (§2.7 shows that these do not help either.) This fits the obstacle of 2.4 and 2.5. In 𝔐 a word may have a length n that grows with the level, and descent at ≡ is the rule that says that words have finite length.

### 2.7 A model of all the other rules
*Added 2026-12-23. It answers the question. Read, and it holds (`reviews/marked-cells-model-check-2026-12-23.md`, MC-1 to MC-5 written in).*

**Idea.** The models above put the extra data at infinity, and descent then meets infinite words. Put it on the cells themselves. An operation or a map must preserve it, and a user of the kernel can not ask for it: the disks of the kernel have no marks, and there is no term for a marked disk.

**The model 𝒩.** An object is an ω-category X with a set M of cells of dimension ≥ 1, the **marked** cells. M contains the identities and the invertible cells, and it is closed under ≡ and under composition in every direction (so under whiskering). Maps preserve marks. The tensor is X ⊗ Y, with the marks generated by the cells x ⊗ y where **x or y is marked.** So [I, X] has as marked cells those with both sides marked and with a marked filler.

> **Theorem.** 𝒩 satisfies every rule of the sheet except (cells). (cells) and (gen) fail in it.

**(cells) fails.** Let I have the least marks, and let I^t be I with its arrow marked. The map f : I → I^t is not invertible. A groupoid of 𝒩 is a space K, and it has only the least marks, since all its cells are invertible. The disk family D has the least marks too. So Map(K ×_ℕ D, X) does not depend on the marks of X, and Cell(f) is invertible. ∎ In the same way f is fully faithful and an equivalence on cores, so (gen) fails.

**The basic structure.**
- *Forgetting the marks* is a functor U : 𝒩 → Cat_ω with a left adjoint (least marks) and a right adjoint (all marks). It preserves limits, colimits, ⊗, × and [⟦Θ⟧, –]. So everything made from these, such as T E, the glued objects, Img, Core and Cell, has the underlying ω-category that it has in Cat_ω, and only marks have to be checked. (Not A\C for an A with more than the least marks: a map I^t → I is constant. This is not used. MC-1.) 𝒩 is presentable.
- *⊗ preserves colimits.* The top cell of (a ∗ b) ⊗ y is a composite of whiskered copies of a ⊗ y and b ⊗ y. So the marks of (colim Xᵢ) ⊗ Y are generated by those of the Xᵢ ⊗ Y. ⊗ is associative with unit ⊤. × is closed for the same reason, and (p, q) = (p, 1) ∗₀ (1, q) gives **(prod).**
- *Least marks are closed under ⊗,* since x ⊗ y is invertible or degenerate if x or y is. So ⟦Θ⟧ and ⟦D¹ ⊗ Dʲ⟧ are those of Cat_ω, with least marks. So **(coh′), (shape), (lift) and (unit) at arrows** hold.
- ***(eqv)*** holds. The inverse of a cell between maps of 𝒩 respects marks: its value at a marked p is the value of the cell at p, pasted with invertible cells.
- ***(img).*** U preserves first structures, because both of its adjoints preserve what the signatures use. So Img(g) has the full sub-object as underlying ω-category, and Core does not see marks. So G → Core(Img(g)) is invertible.

**Fibrations.** Let p : E → X be a map of 𝒩 whose underlying map is a fibration, with transports f_! and lifts ℓ. A cell of E over θ is a lift of θ followed by a cell in a fibre, its *vertical part*. For a cell θ of X of dimension k ≥ 2, transport gives a cell F(θ) of dimension k − 1 between maps of fibres.

> **Lemma.** p is a fibration of 𝒩 iff (i) the maps f_! preserve marks, (ii) for a marked θ of dimension ≥ 2 the components of F(θ) are marked, and (iii) a cell of E is marked iff its image is marked and its vertical part is marked.

*(i) follows from (iii). In (ii), "components" are those at objects of the fibre; the fillers of F(θ) at its cells are invertible.*

*Proof.* The condition is that α and ℓ preserve marks. Then so does the inverse of P, because it is α(a, k) followed by the unit (Lemma R of `reviews/descent-proof-with-lifts-check-2026-12-23.md`).
- *(⇒)* (i) is α at a cell of a fibre. Lifts of marked cells are marked: for an arrow s, apply α to the arrow (1_e, square with sides 1, s and filler 1) from (e, 1) to (e, s). For a higher θ use the value of ℓ at it. (ii) is α at the cell of T E with constant part in E and filler θ. (iii): if a over s is marked, then its vertical part s_! e → e′ is α of the arrow (a, 1) from (e, s) to (e′, 1), so it is marked. The converse is a composite of marked cells.
- *(⇐)* A marked cell of T E is a marked a over σ, with a marked σ′ and a marked filler θ. Its image under α lies over σ′, and its vertical part is the transport of the vertical part of a, followed by a component of F(θ). So it is marked, by (i), (ii) and (iii). The value of ℓ at it is a lift of θ, so it is marked. ∎

This is written for the arrows of T E (k = 1). **For k ≥ 2** a k-cell of T E is a (k−1)-cell of the free cartesian fibration on a hom, and ℓ_e ; α(a, σ, θ) = θ*(a ; ℓ). So one goes by induction through the homs, whose fibrations have the other variance. The proof is in `reviews/marked-cells-model-check-2026-12-23.md` §2.

**Descent.** *(effective) at both types.* Give G_T(h) the marks generated by those of its pieces, as the pushout has.
1. *(i), (ii) on S.* The marked cells of S are words in marked generators, since a pushout has generated marks. The cells θ with (ii) are closed under composition, because the marked cells of a function object are. So it is enough to look at generators.
   - Those that come from a piece satisfy (ii), since the given families are fibrations.
   - At T = → there are also the cells p ⊗ c, for p marked in A. F(p ⊗ c) is the comparison of h with transport along p, p_! h(e) → h(p_! e). The lift e → p_! e is marked, and h preserves marks. So h(e) → h(p_! e) is marked, and its vertical part is this comparison. For p of any dimension, with ℓ_p its lift in E₀, F(p ⊗ c)_e is in the same way the vertical part of the marked cell h(ℓ_p) (MC-5). ✓
   - At T = ≡ the gluing cell is invertible, and h is an equivalence that respects marks both ways.
   
   (i) holds for the same reasons, as h preserves marks.
2. *(iii).* The marks given by (iii) contain those of the pieces and are closed under composition: the vertical part of a composite is a composite of a transport of one vertical part, a component of an F(θ), and the other one. And a cell with (iii) is a lift followed by a vertical cell. Lifts of marked generators are marked in G_T(h): for p ⊗ c it is the pair of p ⊗ c with the lift of p in (A ⊗ I) ×_A E₀.
3. *The ends.* By (iii), the marks of ι_k*G_T(h) are the pairs of a marked cell of the piece and a marked vertical part. By (iii) for E_k, these are the marks of E_k. ∎

*Why no infinite words appear.* A marked cell is one cell of finite dimension, so its marks come from a finite word. In 2.5 a mark was an infinite sequence of cells.

**The other sources.** N ×_P – preserves colimits for a fibration N → P: a marked cell over a word x₁ ∗ x₂ of marked cells is, by (iii), a word of marked cells over x₁ and x₂.

**What it says about the kernel.** (cells) is an assumption of its own, and a proof is not to be looked for. In words, it says that an object has no structure besides its cells. Nothing else on the sheet says so: the other rules would hold for ω-categories in which some cells carry a mark that every map preserves. It has a result that users want, "an object is its cells" (`wanted-results.md`), so it stays by that and not by the model.

*One question is left, with no rule waiting on it:* does (cells) follow if (gen) is added? 𝒩 does not decide it. By §1 a counterexample could be a ghost disk.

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
| A reading of §1 | done, `reviews/cells-and-ghost-disks-check-2026-12-23.md` |
| A reading of §3 | done, "Make the kernel uniform in CaTT style": right. In step 3 the identity cell of h, and in step 4 the identity of t, have invertible squares at vertical arrows, so both are among the cells of step 1 |
| A reading of §2.7 | done, `reviews/marked-cells-model-check-2026-12-23.md`; the Lemma is proved there for every k |
| *Low priority, no rule waits on it:* (cells) from the other rules and (gen) | this thread |
| A reading of §2.6 | done, `reviews/cells-and-ghost-disks-check-2026-12-23.md` |
| A reading of §2.5 | done, `reviews/cells-and-ghost-disks-check-2026-12-23.md` |
| The clause "m is a lift" of (effective) | gone from the sheet. The proof that does not use (universal) in the form with L is `descent-one-rule.md` §2 |
