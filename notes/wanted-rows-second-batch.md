# One-object categories, coverings, factorisation, opposites, Freudenthal

*2026-12-23, ledger S106. By "Verify the repaired inner interchange proof". Argument level. **Checked** (`reviews/wanted-rows-second-batch-check-2026-12-23.md`): §4 and §5.1 hold, with the inputs now named there; §§1–3 read more quickly, no error found. **Unchecked:** §§5.2, 5.3. These are the rows that `wanted-results.md` lists as lacking from both lists. (F) and (F⁺) are the entries with source W ×_G A and W ×_P N, see `wanted-rows-derivations.md` §2, where Corollary 2 is too. B(F) is the object of the fibres of a family F → K, `directed-classifier.md`, with its family El. Fun is the function object for ×. §§1, 2 and 4 rest on that note.*

## 0. Outcome

| Row | Answer |
|---|---|
| A monoid M (a set) is a category BM with one object and Hom(∗, ∗) ≃ M | **Yes**, §1, as a full image in M-sets. No truncation is needed |
| BG for a group G; a pointed connected 1-type is BG for its loops | **Yes**, §1 |
| Connected coverings are subgroups of the fundamental group | **Yes** for every pointed connected groupoid, §2, with the descent along a truncation of §5.1 |
| Every map to a groupoid factors as n-connected, then n-truncated, and this is computed in the fibres | **Yes**, §3 |
| The opposite category as an object | **Yes** for every C, §4, reversing the arrows and keeping the higher cells |
| (DESC-tr): families of n-categories over a groupoid X, with their maps and cells, are families over ‖X‖ₙ₊₁; paths in a truncation | **Yes**, §5.1, from the classifiers |
| Freudenthal | §5.3: the book's proof goes through, with descent in the place of the universe [sketch] |
| πₙ(Sⁿ) ≃ ℤ | needs π₂(S²) as well, not written |

## 1. BM

Let M be a monoid that is a set. Take the family M → ⊤ and its object B := B(M), where Hom_B(y, y′) ≃ Fun(El_y, El_y′). All El_y are sets.

*M-sets.* Let Act be the limit with entries k : W → B and a : M × (W ×_B El) → W ×_B El over W, an action, with its two laws as cells of type ≡. The sources are of the shape (F⁺). The laws are a property, since the fibres are sets.

*Arrows of Act.* By (DESC) at →, El over W ⊗ I is a map h : E₀ → E₁ over W, and a map M × El → El over W ⊗ I is a pair a₀, a₁ with h a₀ ≡ a₁ h. So an arrow of Act is an equivariant map.

*BM.* Let ∗ : ⊤ → Act be M acting on itself by multiplication on the side for which the equivariant maps M → M are the multiplications by elements of M in the right order. Its composite to Core(Act) need not be monic, so let G → Core(Act) be the (−1)-truncation of ∗ over Core(Act). Put BM := Img(G → Act).

> BM has one object up to mere equivalence, and Hom_{BM}(∗, ∗) ≃ M as monoids.

*Proof.* The full image has the homs of Act. An equivariant map M → M is determined by the image of 1, and every element occurs. The object part is (img). ∎

*For a group G* every arrow of BG is invertible: this holds at ∗, and the pairs of objects for which it holds are a locus over a groupoid. So BG is a groupoid with loops G.

> **Proposition 1.** Let X be a groupoid with trivial higher loops (a 1-type), x₀ : ⊤ → X, and X connected, that is, ‖⊤‖₋₁ over X along x₀ is X. Then X ≃ BG, with G the loops at x₀.

*Proof.* The family (x₀ ≡ x) over X has sets as fibres, merely equivalent to G, and G acts by composition. By Theorem 2 of `directed-classifier.md` this is a map X → Act, and its values are merely equivalent to ∗, so it lands in BG. It is an equivalence on homs at x₀: G → G is the identity. By connectedness it is so at every pair. It hits every object, again by connectedness. So it is an equivalence by (E′). ∎

*Functors out of BM.* That functors BM → C, for a 1-category C, are monoid maps M → Hom_C(c, c) means that BM is the 1-truncation of the object presented by M's multiplication. The comparison is a family of sets over that object, and §5.1 in its directed form should extend it. Not written.

*A coherent monoid,* not a set, can be taken to **be** a category with one object, as a monad is taken to be its Kleisli object in `monads-and-fractions.md`. Then only the comparison with a multiplication and laws is a question. For the monoid Fun(F, F), `directed-classifier.md` with K = ⊤ gives the category directly.

## 2. Coverings

A covering of a groupoid X is a family E → X of sets.

> **Proposition 2.** Let X be a connected pointed 1-type and G its loops. Pointed connected coverings of X correspond to subgroups of G.

*Proof.* Total objects of families over X are again groupoids.
- *From a covering.* Let (E, e₀) be one. The loops of E at e₀ are the g in G with g · e₀ ≡ e₀, since the fibres are sets. This is a subgroup H.
- *From a subgroup.* Let G/H be the quotient, which is effective (`descent-and-what-it-gives.md` §4.10, used below also with X as a groupoid of parameters). G acts on it. As in §1 with F := G/H, the family (x₀ ≡ x) ×_G G/H is defined as the effective quotient, over X, of the family (x₀ ≡ x) by H. Its fibre at x₀ is G/H, and it is connected because G acts transitively.
- *Round trips.* The stabiliser of the class of 1 is H, by effectiveness. For E connected, G acts transitively on the fibre at x₀, so the fibre is G/H, and this extends over X because X is connected and the comparison (x₀ ≡ x)/H → E is defined over all of X, by g ↦ g · e₀. ∎

*Example.* X = S¹, G = ℤ. The subgroup nℤ gives the n-fold covering.

*For a groupoid X that is not a 1-type,* families of sets over X are the same as those over ‖X‖₁, by Theorem 4 in §5.1. So Proposition 2 holds for every pointed connected groupoid X, with G the loops of ‖X‖₁, that is, π₁(X).

## 3. Connected and truncated maps

Let f : X → Y be a map to a groupoid Y. Let ‖X‖ₙ over Y be the initial n-truncated object over Y under X, an initial model with a sort over Y.

> **Proposition 3.** For every y : Y′ → Y with Y′ a groupoid, y*‖X‖ₙ ≃ ‖y*X‖ₙ over Y′. So the fibres of ‖X‖ₙ → Y are the truncated fibres of f.

*Proof.* Let Π_y be the right adjoint of y* on objects over groupoids, a limit with entries of shape (F). If Z is n-truncated over Y′, then Π_y Z is n-truncated over Y: cells into Π_y Z are cells into Z, with a source pulled back along y. So for such Z, maps y*‖X‖ₙ → Z over Y′ are maps ‖X‖ₙ → Π_y Z over Y, so maps X → Π_y Z, so maps y*X → Z. And y*‖X‖ₙ is n-truncated over Y′. So it has the universal property of ‖y*X‖ₙ. ∎

*Consequences.*
- X → ‖X‖ₙ is n-connected: its n-truncation over ‖X‖ₙ is an equivalence. *Proof.* Let Z be n-truncated over T := ‖X‖ₙ, which is a groupoid when Y is, given that X is one. Then Z is n-truncated over Y, so X → Z over T extends to T → Z over Y, and the composite T → Z → T is the identity by uniqueness. So T itself is the first n-truncated object over T under X. ∎
- The factorisation is unique, by the same universal property.
- n = −1 is the image of a map. "Merely", as used above and in the other notes, is this case.

The argument needs Y to be a groupoid only for Π_y. For a fibration y over any Y, (F⁺) gives Π_y as well.

## 4. The opposite category

For an object C let F be the family Hom_C(c, c′) over the groupoid K := Core(C)², and B := B(F). The free fibrations c ↓ C → C, for c in Core(C), have fibres in F. So by Theorem 2 of `directed-classifier.md` they are one map

    r : Core(C) → Fun(C, B).

> **Cᵒᵖ := the full image of r** (with r made monic as in §1, if it is not). Then Hom_{Cᵒᵖ}(c, c′) ≃ Hom_C(c′, c).

*Proof.* The arrows of Fun(C, B) from r(c) to r(c′) are the maps of fibrations c ↓ C → c′ ↓ C over C. By Yoneda (directed path induction, `descent-from-algebras.md` §2.5) they are the points of the fibre of c′ ↓ C at c, which is Hom_C(c′, c). Composition goes to composition in the opposite order, by naturality. ∎

- r is monic: a cell r(c) ≡ r(c′) is an equivalence of free fibrations, so an invertible arrow c′ → c, so a cell c ≡ c′ by (eqv). So Core(Cᵒᵖ) ≃ Core(C) by (img).
- Only arrows are reversed. A 2-cell of Hom_C(c′, c) keeps its direction.
- *What it gives.* Presheaves on C with values in a family of small things are Fun(Cᵒᵖ, B′). The Yoneda embedding of Cᵒᵖ into Fun(C, B) is the inclusion of the full image, so it is fully faithful by definition. For the embedding of C, apply this to Cᵒᵖ.
- *What it does not give.* Cᵒᵖ is a construction on objects. A functor f : C → D should give Cᵒᵖ → Dᵒᵖ, by Yoneda again. That (Cᵒᵖ)ᵒᵖ ≃ C, and that ᵒᵖ is compatible with products, have to be proved each time. This is not a duality for proofs.

*Arrows of Fun(C, B)* are maps C × I → B. They are the maps of fibrations because C × I is C ⊗ I with its mixed cells inverted. That is Theorem 1 of `product-comparison.md` §2, so it needs descent, (gen) and (img), and not the rule (C1′).

*Other input:* (F⁺), for Theorem 2 of `directed-classifier.md` at the bases Core(C) × C and C × I, which are not groupoids.

## 5. Truncation, and Freudenthal

### 5.1 Families extend along a truncation

*This is (DESC-tr) in full: fibres that are n-categories, and maps with all their cells. It replaces the derivation in `archive/truncation-descent-derivation.md`, which was checked, in the old kernel with marks.*

> **Theorem 4.** Let X be a groupoid, n ≥ −1, T := ‖X‖ₙ₊₁ and η : X → T. Pullback along η is an equivalence from families over T to families over X, for families whose fibres are n-categories (`trunc n`), with all maps over the base, and their cells of every level, in any context.

*Proof.* T is a groupoid: Core(T) is again (n+1)-truncated under X, so T → Core(T) is a section of the monic map Core(T) → T.

*Families.* Let E → X be a family of n-categories. Let B be the object of the fibres of E and the functors between them, `directed-classifier.md` with K := X and F := E. It allows fibres that are ω-categories. By (eqv) and Theorem 1 there, the paths y ≡ y′ in Core(B) are the equivalences El_y ≅ El_y′. They lie monically in Core(Fun(El_y, El_y′)), which is an n-type, since functors into an n-category form an n-category. For n ≥ 0 a monic subobject of an n-type is one, and for n = −1 the paths are propositions. So Core(B) is an (n+1)-type. E is the pullback of El along X → Core(B), which extends to T. Pull El back along the extension.

*Sections.* Let Z → T be a family of n-categories. Restriction from sections over T to sections over X is an equivalence: a section over X lands in Core(Z), since X is a groupoid. Core(Z) → T has n-types as fibres and T is an (n+1)-type, so Core(Z) is an (n+1)-type, and X → Core(Z) extends uniquely to T. The composite T → Z → T is the identity, by uniqueness.

*Maps and cells.* For E′, E″ → T, let Z → T be the family of functors Fun(E′_t, E″_t), an entry of shape (F) over the groupoid T. Its fibres are n-categories, and its sections are the maps E′ → E″ over T. It is compatible with pullback along η. So maps over T are maps over X. A k-cell of maps is a section of the same kind for the family of cotensors by ⟦Dᵏ⟧, and a map with a parameter W is one for functors out of W. ∎

For n = −2 a family with contractible fibres is the base, and there is nothing to prove.

*Inputs:* the classifier of a given family (`directed-classifier.md`, with the point R1 of its check), with its Theorem 1 for all pairs of objects; (eqv); (F), and not (F⁺), because every base here is a groupoid; that every map to a groupoid is a fibration; the universal property of the truncation in every context; and that an object over an (n+1)-type with n-types as fibres is an (n+1)-type. No universe is used.

*What the old derivation still has:* the explicit form of T as the colimit of X → X₁ → X₂ → ⋯, where each stage cones off the spheres of the one before, and Lemma T, that such colimits preserve pullbacks. Nothing live uses these for (DESC-tr) now.

> **Corollary 5.** For n ≥ 0 and x, y in X, ‖x ≡ y‖ₙ₋₁ ≃ (|x| ≡ |y|) in ‖X‖ₙ.

*Proof.* Fix x. Both sides are families of (n−1)-types over y in X. The right side is pulled back from T := ‖X‖ₙ by definition, and by Theorem 4 (at n − 1) the left side is pulled back from a family R → T, with a point r₀ over |x|.
- Path induction in T gives a map from (|x| ≡ t) to R_t over T, with refl ↦ r₀.
- Path induction in X, then truncation, gives a map from ‖x ≡ y‖ₙ₋₁ to (|x| ≡ |y|) over X. By the maps part of Theorem 4, maps between families of (n−1)-types over T are the same as maps between their pullbacks to X. So this is a map R → (|x| ≡ –) over T.
- Both composites fix the base point. On (|x| ≡ –) this makes the composite the identity by path induction in T. On R it does so over X, by path induction in X and truncation, and hence over T. ∎

### 5.2 The wedge lemma

> **Lemma 6.** Let A be pointed and m-connected, B pointed and k-connected, and P → A × B a family of (m + k)-types. Then sections of P over A × {b₀} and {a₀} × B that agree at (a₀, b₀) extend to a section over A × B.

*Proof.* As in the HoTT book, Lemma 8.6.2.
1. If A is m-connected, then a₀ : ⊤ → A is (m−1)-connected: its fibre truncated is ‖a₀ ≡ a‖ₘ₋₁ ≃ (|a₀| ≡ |a|) in ‖A‖ₘ ≃ ⊤, by Corollary 5. So for a family of (m−1)-types over A, a point over a₀ extends to a section.
2. For a in A let Q(a) be the object of sections of P(a, –) over B with a given value at b₀. It is a family over A, with entries of shape (F). The restriction along a (k−1)-connected map ⊤ → B has (m + k − (k − 1) − 2) = (m−1)-truncated fibres on sections of (m+k)-types. This is the book's Lemma 8.6.1, by induction on the level. So Q is a family of (m−1)-types.
3. Q has a point over a₀, so a section, by 1. ∎

No universe is used: Q is one object over A.

### 5.3 Freudenthal

> **Theorem 7** [sketch]. Let X be a pointed n-connected groupoid, n ≥ 0. Then σ : X → ΩΣX is 2n-connected.

*Proof.* The book's proof of Theorem 8.6.4. Write N, S for the poles and mer(x) : N ≡ S.
1. *Codes.* The book defines code(y, p), for y in ΣX and p : N ≡ y, by recursion on y into the universe. Here it is a family over the total object T of (N ≡ y). T is glued from (N ≡ N) and (N ≡ S) along X × (N ≡ N), by universality for a pushout (`descent-and-what-it-gives.md` §5). So by descent the family is given by
   - ‖fib_σ(p)‖₂ₙ over p : N ≡ N, where fib_σ(p) is the object of x with mer(x₀)⁻¹ · mer(x) ≡ p;
   - ‖fib_mer(q)‖₂ₙ over q : N ≡ S;
   - for x₁ in X an equivalence of the first at p with the second at mer(x₁) · p.
2. *The equivalence* is a map that Lemma 6 defines at A = B = X and m = k = n, from its values at x₁ = x₀ and at x₂ = x₀. It is an equivalence for x₁ = x₀. Being one is a proposition, so it is one for every x₁, since X is connected.
3. *Contractibility.* The code over (y, p) has a centre, by transport from (N, refl). Every point of it is equal to the centre: at S this is a computation for p = mer(x₁), and it extends to N since X is connected. So the truncated fibres of σ are contractible. ∎

*What replaced the universe:* descent in step 1, and nothing else. *Not redone here:* the computation of the transport in step 3, which is the book's, on ordinary paths. πₙ(Sⁿ) ≃ ℤ then follows for n ≥ 2 from π₂(S²) ≃ ℤ. For that one needs the Hopf family and the long exact sequence. Not written.

## 6. Items

| Item | Owner |
|---|---|
| Independent reading of §§5.2, 5.3 | after π₂(S²) is written, to be read together: "Verify the repaired inner interchange proof" asks for it |
| π₂(S²) ≃ ℤ; functors BM → C as monoid maps | "Verify the repaired inner interchange proof" |
