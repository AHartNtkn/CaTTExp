# (T-init) with several `inv` operations: false above sets

*Thread "Verify coherence for homwise Steiner diagrams", 2026-12-22. Ledger S82. Answers the gap found in `archive/reviews/t-init-several-inputs-check-2026-12-22.md`. By hand, argument level. Independently checked 2026-12-22, CORRECT WITH FIXES (`archive/reviews/t-init-inv-operations-check-2026-12-22.md`); fixes applied.*

## 0. Result

(T-init) says: if every operation of Δ goes into X from a source built from coproducts, finite products and parameters that are `trunc n`, with n ≥ 0 and `inv` marks allowed on operations, then μΔ is `trunc n`.

- **For every n ≥ 1 this is false** when Δ has two `inv` operations of two inputs each. Counterexample: Δ = (X, d₁ : X × X → X `inv`, d₂ : X × X → X `inv`, x : ⊤ → X, y : A → X), with A a groupoid of type n. For n = 1 take A = S¹ × S¹: then π₂(μΔ) ≠ 0 (§1).
- One `inv` operation with two inputs and one with a single input, g : X ≃ X, is no better: (d₁, g) and (d₁, d₂ := g ∘ d₁) are the same data.
- **True, with proofs in §2,** in three cases, when X has no object mark (§5 treats marks on X, a second fault in the rule):
  1. n = 0, any number of `inv` operations of any arity;
  2. at most one `inv` operation, any arity, any n ≥ 0;
  3. every `inv` operation has source X, any number, any n ≥ 0.

**Later the same day** (`truncation-of-initial-models.md`): (T-init) is derived when every `inv` operation has source X, and the rule is limited to that. Cases 1 and 2 with several inputs stay true but are no longer part of it. The rule was first restricted to these cases. In the old form it gave a filler that does not exist in spaces, so it was unsound. I found no use of the excluded case in the spec, the notes or the vignettes.

## 1. The counterexample

Work in spaces. Write d₁⁻¹ = (c₁₀, c₁₁) and d₂⁻¹ = (c₂₀, c₂₁), and let L = μΔ. Fix n ≥ 1.

**A map into L.** For points y, w of A put s(y) := d₂(x, y) and

    t(y, w) := c₂₀ d₁( c₁₀ s(y), c₁₁ s(w) ).

This is the reviewer's normal form with z := x. When w = y the inner d₁ contracts, so t(y, y) ≅ c₂₀ s(y) ≅ x, naturally in y. So t : A × A → L comes with a null-homotopy on the diagonal. A strong map of models carries t and this homotopy to those of the target.

**A model that sees it.** Let P = K(ℤ, 1), Q = K(ℤ, n) and N = K(ℤ, n+1), as topological abelian groups with a bilinear map P × Q → N, (p, q) ↦ p·q, that represents the product of the fundamental classes. (Take simplicial abelian groups P, Q with homotopy ℤ in degrees 1 and n. Their levelwise tensor product N is a K(ℤ, n+1) by the Eilenberg–Zilber theorem, and P × Q → P ⊗ Q is bilinear.) Put
- A = B′ := P × Q, which is of type n;
- c : B′ × B′ → N, c((p, q), (p′, q′)) := p·q′, bilinear;
- B := B′ × N, U₀ := B′ × N, U₁ := B′ (spaces), and Z := B × B′.

Define Ψ : U₀ × U₁ → Z by

    Ψ((a, h), r) := ( (a + r, h + c(a, r)), a ).

It is an equivalence, with inverse ((v, m), a) ↦ ((a, m − c(a, v − a)), v − a).

*The components.* A model M will have components labelled by a set E. Start with labels b, b′, u₀, u₁, s, whose spaces are B, B′, U₀, U₁, Z. Let d₂ send (b, b′) to s by the identity B × B′ = Z, and d₁ send (u₀, u₁) to s by Ψ. This is a partial model: each d_j is a bijection between some pairs of labels and some labels, with an equivalence over each. Complete it:
- if a label e with space Y_e is not yet in the image of d_j, add labels e₀, e₁ with spaces Y_e and a point, and let d_j send (e₀, e₁) to e by Y_e × pt = Y_e;
- if d_j is not yet defined at a pair (e, e′), add a label with space Y_e × Y_{e′}, and let d_j send (e, e′) to it by the identity.

Both steps keep each d_j a bijection from its domain onto its image. Repeating them countably often makes d₁ and d₂ equivalences M × M ≃ M, with M the disjoint union of the Y_e. Interpret x as the base point (0, 0) of B, and y as the identity A = B′.

**The value of t in M.** s(y) = ((0, 0), y) ∈ Z, and Ψ⁻¹ s(y) = ((y, c(y, y)), −y). So c₁₀ s(y) = (y, c(y, y)) and c₁₁ s(w) = −w. Therefore

    d₁(c₁₀ s(y), c₁₁ s(w)) = Ψ((y, c(y, y)), −w) = ( (y − w, c(y, y) + c(y, −w)), y ),
    t(y, w) = ( y − w, c(y, y − w) ) ∈ B.

At w = y this is the base point, and the homotopy is constant.

**The conclusion.** Restrict to y = (p, q), w = (p, 0), with p ∈ S¹ ⊂ P and q ∈ Sⁿ ⊂ Q. Then

    t = ( (0, q), p·q ) ∈ P × Q × N.

On S¹ × {0} we have w = y, so t is null there in L, and the map factors through (S¹ × Sⁿ)/(S¹ × pt) ≃ Sⁿ ∨ S^{n+1}. This gives S^{n+1} → L → B. Its component in N is p·q on the top cell, which is a generator of π_{n+1}(K(ℤ, n+1)) = ℤ. So **π_{n+1}(L, x) ≠ 0**, and L is not of type n, although ⊤ and A are. ∎

*Other arities.* For arities r₁, r₂ ≥ 2 use the same model with extra inputs that are points. So X² ≃ X with X³ ≃ X fails as well.

*Where the earlier argument broke.* The free model functor on sets does not preserve equalisers: t depends on y, but identifying variables makes it independent of y. This is what the reviewer found. The coequaliser-shaped gluing there does create new homotopy.

## 2. The cases that hold

**Reduction** (as in `reviews/spec-collapse-audit-2026-12-22.md` §7, checked in the second reading). The rule asks that the source S of an `inv` operation is a finite product of copies of X. For an unbased X this is no loss, up to contractible parameters: the base part S[⊤] → ⊤ must be `inv`. Over a base it is a restriction, since X ⊔ X → X over ℕ ⊔ ℕ ≅ ℕ is a legal `inv` operation. Such sources are excluded here; the check notes that a single one would still work fibrewise. A base does not matter otherwise: the models over the base model are a slice of the category of models, with the same initial object. If some S has no X, then X ≃ ⊤ in every model, and μΔ = ⊤. Otherwise let L(A) be the free model of the `inv` operations alone on A, and S′ the sum of the other sources. Then μΔ is the colimit of X₀ = L(∅), X_{k+1} = L(S′(X_k)). The objects `trunc n` (n ≥ 0) are closed under coproducts, finite products and filtered colimits, so S′ preserves them. It is enough that L does.

**Case 1, n = 0.** L of a set is a set, for any number of operations.

A *partial model* is a set E with, for each j, a bijection R_j between a subset of E^{r_j} and a subset of E. For a model M in spaces, let Map(E, M) be the space of maps f : E → M with a path d_j(f(p)) = f(e) for each pair (p, e) in R_j. Start with E₀ := A and all R_j empty, so Map(E₀, M) = Map(A, M). Extend E in two ways.
- *Splitting.* If e is not in the image of R_j, add new elements y₁, …, y_r and the pair ((y₁, …, y_r), e) to R_j. An extension of f is a point of M^r with a path from its image under d_j to f(e). This is a contractible choice, since d_j is an equivalence.
- *Joining.* If p is not in the domain of R_j, add a new element e and the pair (p, e). An extension of f is a point of M with a path to d_j(f(p)), again a contractible choice.

Both keep each R_j a bijection between subsets, and E a set. Iterate over all pending cases, countably many times, and let E_∞ be the union. Each R_j is now a bijection E_∞^{r_j} ≅ E_∞, so E_∞ is a model. Since Map(–, M) sends the union to a limit of equivalences, Map(E_∞, M) ≃ Map(A, M). So E_∞ is the free model in spaces, and it is a set.

**Case 2, one operation** d : X^r ≃ X. A model is a coalgebra c : Y → Y^r, that is, r endomaps of Y, for which c is an equivalence.
- The free coalgebra on A is W × A, with W the set of words in r letters.
- Making c an equivalence is the colimit of Y → Y^r → (Y^r)^r → …, since Y ↦ Y^r commutes with filtered colimits.

So L(A) = colim_k (W × A)^{r^k}. This is a sequential colimit of finite powers of a coproduct of copies of A, so it is `trunc n` when A is. The argument uses no groupoid hypothesis, so it also covers directed parameters. The second reading proves the same case for groupoids by normal forms.

**Case 3, all sources X.** A model of k operations is an object with k automorphisms, so L(A) = F_k × A, with F_k the free group on k letters, a set.

**Mixed signatures at n ≥ 1.** If the parameters are sets, use n = 0 and then `trunc 0 ⟹ trunc n`. So the restriction bites only when a parameter is not a set.

**Not used elsewhere.** (O-init-g) and the object marks declared on X ((O-init), `⋆^{≤n}`) are unaffected. To have an n-truncated initial model at an excluded Δ, declare X : ⋆^{≤n}.

## 3. Encodings

- **kcheck** accepted the false case. It now applies the restriction. `checker/vignettes/30-t-init-inv-operations.ktt` has four accepted cases and two rejected ones; the two rejected ones were accepted before the change.
- **Agda, `Kernel.agda`** (`tinitE`, `tinitA`) ignores the entries' marks, so it has the same fault. Owner: "Build one integrated Agda kernel".
- **`Uniform/ObjectMarks`** takes the shape condition as an input flag, so only its comment needs the restriction. `Descent/TInitInv` treats n = 0 with sources X, which is covered.

## 4. Open

1. An independent check of §1, §2 and §5: done, fixes applied. A second look at Case 1's written-out proof is welcome.
2. The Agda repairs in §3 and §5.
3. Which signatures at n ≥ 1 with parameters that are not sets still work is not characterised beyond cases 2 and 3. Two operations with at least one of several inputs always fail for a general parameter, so nothing more can be added at the level of arities.

## 5. A second fault: marks on X

(T-init) exempts the entries that an object mark on X unfolds to, because the mark is a property. That covers the extra operations, but not the effect of the mark. When a parameter lacks the mark, μΔ is a localisation, and localisations do not preserve `trunc n`.

- *Counterexample, `grpd_1`.* Δ = (X : ⋆^{grpd_1}, i : A → X), with A `trunc 1`. A may be any 1-category, and μΔ is its classifying space. For A the poset of proper non-empty subsets of a 4-element set, that is S², which is not `trunc 1`.
- *`linv_p`, p ≥ 2.* The same A works. A has no non-identity cells above dimension 1, so inverting its 1-cells gives S² again.

- *Nested sources* (found by the check). Δ = (X : ⋆^{grpd_1}, x : ⊤ → X, e : List(A × X) → X) has no direct parameter, but A is a parameter of the nested List(A × X) = μ(L, n : ⊤ → L, c : A × X × L → L). Its initial model has |A| as a retract.

**Repair.** If X carries `grpd_k` with k ≤ n, or `linv_p`, every parameter must carry the same mark, **including the parameters of nested sources** at every depth.
- If k ≥ n + 1, `trunc n` already includes the mark, so it is no restriction on the initial model of the unmarked context.
- If every parameter carries the mark, the unmarked initial model does too: the class is closed under coproducts, finite products and filtered colimits, and §2's three cases build L from these. So the marked and unmarked initial models agree, and §2 applies.

At n = 0 nothing changes, since sets satisfy every mark. If X itself carries `trunc m`, (O-init) still gives `trunc m`.

*Encodings.* kcheck accepted both bad cases and now rejects them (`checker/vignettes/30-t-init-inv-operations.ktt`, four more cases; all vignettes pass). `Kernel.agda`'s `tinitE` ignores the marks on X, so it has this fault too.
