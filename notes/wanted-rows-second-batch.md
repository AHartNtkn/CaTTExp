# One-object categories, coverings, factorisation, opposites, Freudenthal, πₙ(Sⁿ)

*2026-12-23, ledger S106. By "Verify the repaired inner interchange proof". Argument level. **Checked** (`reviews/wanted-rows-second-batch-check-2026-12-23.md`): §4 and §5.1 hold, with the inputs now named there; §§1–3 read more quickly, no error found; its addenda read §§5.2–5.4 and Proposition 1a, which hold. The points of all three readings are applied. These are the rows that `wanted-results.md` lists as lacking from both lists. (F) and (F⁺) are the entries with source W ×_G A and W ×_P N, see `wanted-rows-derivations.md` §2, where Corollary 2 is too. B(F) is the object of the fibres of a family F → K, `directed-classifier.md`, with its family El. Fun is the function object for ×. §§1, 2 and 4 rest on that note.*

## 0. Outcome

| Row | Answer |
|---|---|
| A monoid M (a set) is a category BM with one object and Hom(∗, ∗) ≃ M | **Yes**, §1, as a full image in M-sets. No truncation is needed |
| BG for a group G; a pointed connected 1-type is BG for its loops | **Yes**, §1 |
| Connected coverings are subgroups of the fundamental group | **Yes** for every pointed groupoid, §2 |
| Every map to a groupoid factors as n-connected, then n-truncated, and this is computed in the fibres | **Yes**, §3 |
| The opposite category as an object | **Yes** for every C, §4, reversing the arrows and keeping the higher cells |
| (DESC-tr): families of n-categories over a groupoid X, with their maps and cells, are families over ‖X‖ₙ₊₁; paths in a truncation | **Yes**, §5.1, from the classifiers |
| Functors BM → C, for a 1-category C, are monoid maps M → Hom_C(c, c) | **Yes**, Proposition 1a in §1 |
| Freudenthal | **Yes**, §5.3: the book's proof, with descent in the place of the universe |
| π₂(S²) ≃ ℤ and πₙ(Sⁿ) ≃ ℤ | **Yes**, §5.4, without the Hopf fibration's total space and without a long exact sequence |

## 1. BM

Let M be a monoid that is a set. Take the family M → ⊤ and its object B := B(M), where Hom_B(y, y′) ≃ Fun(El_y, El_y′). All El_y are sets.

*M-sets.* Let Act be the limit with entries k : W → B and a : M × (W ×_B El) → W ×_B El over W, an action, with its two laws as cells of type ≡. The sources are of the shape (F⁺). The laws are a property, since the fibres are sets.

*Arrows of Act.* By (DESC) at →, El over W ⊗ I is a map h : E₀ → E₁ over W, and a map M × El → El over W ⊗ I is a pair a₀, a₁ with h a₀ ≡ a₁ h. ((DESC-maps) speaks of maps that preserve lifts. Between families of sets every map over W ⊗ I does, since the comparison is an arrow of a set.) So an arrow of Act is an equivariant map.

*BM.* Let ∗ : ⊤ → Act be M acting on itself by multiplication on the side for which the equivariant maps M → M are the multiplications by elements of M in the right order. Its composite to Core(Act) need not be monic, so let G → Core(Act) be the (−1)-truncation of ∗ over Core(Act). Put BM := Img(G → Act).

> BM has one object up to mere equivalence, and Hom_{BM}(∗, ∗) ≃ M as monoids.

*Proof.* The full image has the homs of Act. An equivariant map M → M is determined by the image of 1, and every element occurs. The object part is (img). ∎

*For a group G* every arrow of BG is invertible: this holds at ∗, and the pairs of objects for which it holds are a locus over a groupoid. So BG is a groupoid with loops G.

> **Proposition 1.** Let X be a groupoid with trivial higher loops (a 1-type), x₀ : ⊤ → X, and X connected, that is, ‖⊤‖₋₁ over X along x₀ is X. Then X ≃ BG, with G the loops at x₀.

*Proof.* The family (x₀ ≡ x) over X has sets as fibres, merely equivalent to G, and G acts by composition. By Theorem 2 of `directed-classifier.md` this is a map X → Act, and its values are merely equivalent to ∗, so it lands in BG. It is an equivalence on homs at x₀: G → G is the identity. By connectedness it is so at every pair. On cores it is fully faithful, and merely surjective by connectedness, so its fibres are propositions with a mere point and it is invertible on cores. That gives the section (E′) asks for. ∎

*Functors out of BM.* Let Q be the initial 1-category with an object ∗, arrows [m] : ∗ → ∗ for m in M, and cells [m] ; [n] ≡ [mn] and [1] ≡ 1. By its universal property, a map from Q to a 1-category C is an object c with a monoid map M → Hom_C(c, c).

> **Proposition 1a.** Q ≃ BM. So for a 1-category C, functors BM → C are pairs of an object c and a monoid map M → Hom_C(c, c), and transformations are the arrows c → c′ that commute with the two actions.

*Proof.*
1. *Codes.* B(M) is a 1-category, since its homs Fun(M, M) are sets. So M with its right multiplications is a map Q → B(M). Pulling El back gives a fibration E over Q with E_∗ = M, where transport along [m] is n ↦ nm.
2. *Encode.* ∗ ↓ Q → E is the map of fibrations that sends 1_∗ to 1. At ∗ it sends [m] to 1 · m = m.
3. *Decode.* Let G := ∗ ↓ Q, whose fibres are sets, and let B′ be the classifier of the fibres of E and G together. It is a 1-category, and so is Fun(I, B′). Here Fun(I, –) is the cotensor [⟦D¹⟧, –]; the 2-cells of B′ are invertible, so its lax squares commute. A map E → G over Q is a section over Q of the family P, the pullback of [⟦D¹⟧, B′] → B′ × B′ along the maps that classify E and G. P is a 1-category, and its homs over a fixed arrow of Q are propositions. So P is a model of Q's signature as soon as it has a point over ∗, that is a map h : M → Hom_Q(∗, ∗), and arrows over the [m], that is h(nm) ≡ h(n) ; [m]. The cells lift, since the homs are propositions. Take h(n) := [n]. Initiality gives Q → P, and Q → P → Q is the identity by uniqueness.
4. *Cancellation.* Decode after encode fixes 1_∗, so it is 1 by the freeness of ∗ ↓ Q. Encode after decode is the identity of M at ∗. So Hom_Q(∗, ∗) ≃ M, as monoids.
5. *Every object of Q is merely ∗.* Let G₀ → Core(Q) be the (−1)-truncation of ∗ over Core(Q). Img(G₀ → Q) is a 1-category that contains ∗ and its arrows, so it is a model, and Q maps to it by a section of its inclusion. So Core(Q) = G₀ by (img).
6. The map Q → Act given by ∗ with its left action lands in BM. It is an equivalence on homs at ∗, by 4, so on all homs, by 5. It hits every object merely. So it is invertible on cores, and an equivalence by (E′), as in Proposition 1.

For transformations apply the result to Fun(I, C), which is again a 1-category. ∎

*A coherent monoid,* not a set, can be taken to **be** a category with one object, as a monad is taken to be its Kleisli object in `monads-and-fractions.md`. Then only the comparison with a multiplication and laws is a question. For the monoid Fun(F, F), `directed-classifier.md` with K = ⊤ gives the category directly.

## 2. Coverings

*Checked: `reviews/coverings-and-connected-maps-check-2026-12-23.md`. The proof below is the shorter one of that review, §3, read in `reviews/lemma-2a-and-coverings-second-reading-2026-12-23.md`.*

A covering of a groupoid X is a family E → X of sets. Paths are composed in the order they are written, so transport acts on the right: e · (p ; q) = (e · p) · q.

> **Proposition 2.** Let X be a groupoid with a point x₀, and π₁ := ‖x₀ ≡ x₀‖₀. Pointed connected coverings of X correspond to subgroups of π₁, with their order.

*Proof.* Total objects of families of sets over X are again groupoids. Let A be the family (x₀ ≡ x) over X. Its total object is contractible: it is the free fibration on the point x₀, over a groupoid.
- *From a covering.* Let (E, e₀) be one. The map p ↦ e₀ · p from the loops to a fibre of E, which is a set, factors through π₁. Let H be the set of the α with e₀ · α ≡ e₀. It is a subgroup.
- *From a subgroup.* Let R(p, p′) say that |p ; p′⁻¹| is in H, for p, p′ in A over the same x. It is monic in A ×_X A and an equivalence relation. Let E_H be the effective quotient of A by R over X (`descent-and-what-it-gives.md` §4.10 with X as a groupoid of parameters. It needs that A is a groupoid and R monic). Its fibres are sets, also when those of A are not: A → E_H is surjective, and the paths between the images of p and p′ are the proposition R(p, p′). A → E_H is surjective and A is contractible, so E_H is connected. By effectiveness, the subgroup of (E_H, |refl|) is H.
- *Back.* Let (E, e₀) be connected, with subgroup H. The map A → E, p ↦ e₀ · p, respects R, so it gives E_H → E over X. It is monic, since e₀ · p ≡ e₀ · p′ iff p ; p′⁻¹ fixes e₀. It is surjective, since its image contains e₀ and E is connected. So it is an equivalence.
- *Order.* A pointed map E → E′ over X is unique, since the locus where two agree contains e₀. It exists iff H ⊂ H′. ∎

*Example.* X = S¹, π₁ = ℤ. The subgroup nℤ gives the n-fold covering.

## 3. Connected and truncated maps

*Checked: `reviews/coverings-and-connected-maps-check-2026-12-23.md` §1.*

Let f : X → Y be a map to a groupoid Y. X can be any object.

> **Lemma 2a.** Let y : Y′ → Y be a map of groupoids, and Π_y the right adjoint of y* on objects over them, a limit with entries of shape (F). If Z → Y′ is a map from a groupoid, then Π_y Z is a groupoid.

*Proof.* An arrow φ : W ⊗ I → Π_y Z lies over a map W ⊗ I → Y, which factors through W up to a cell κ, as Y is a groupoid. Let U := W ×_Y Y′ and M := (W ⊗ I) ×_Y Y′, with projection M → U and end s₀ : U → M. φ corresponds to ψ : M → Z. The connection cell of I gives an arrow from W ⊗ I → W → W ⊗ I (the end 0) to the identity, constant over W. With the identity on Y′ it gives an arrow into the pullback M (the compatibility over Y is a unit up to κ), from M → U → M to 1_M (sheet §6, "Arrows into a limit"). ψ sends it to an arrow of the groupoid Z, which is of type ≡. So ψ ≡ (M → U) ; s₀ ; ψ, that is, φ is the identity arrow of its start. At the universal arrow of Π_y Z this says that Π_y Z → [I, Π_y Z] is an equivalence, with inverse ev₀. This is the `grpd_1` datum. ∎

If only maps from groupoids matter, that is for X a groupoid, take the core of Π_y Z in place of this lemma, and no arrow into a limit is built.

**Truncated over Y.** For a groupoid Z over Y let δ⁰ be the map Z → Y and δᵏ⁺¹ the diagonal of δᵏ, into the pullback with a cell of type ≡. Z is *n-truncated over Y* if δⁿ⁺² is invertible. For Y = ⊤ this is `trunc n`, by the remark on levels in §5.1a. As a datum it is a section of δⁿ⁺² (at n = −2 an inverse), and its source is a limit of Z.

Let ‖X‖ₙ over Y be the first groupoid that is n-truncated over Y, under X. It is an initial model with a sort over Y. X → Y is *n-connected* if ‖X‖ₙ over Y is Y.

> **Proposition 3.** For every y : Y′ → Y with Y′ a groupoid, y*‖X‖ₙ ≃ ‖y*X‖ₙ over Y′. So the fibres of ‖X‖ₙ → Y are the truncated fibres of f.

*Proof.* Π_y preserves limits, so diagonals, and equivalences. So if a groupoid Z is n-truncated over Y′, then Π_y Z is n-truncated over Y, and it is a groupoid by Lemma 2a. So for such Z, maps y*‖X‖ₙ → Z over Y′ are maps ‖X‖ₙ → Π_y Z over Y, so maps X → Π_y Z, so maps y*X → Z. And y* preserves diagonals, so y*‖X‖ₙ is n-truncated over Y′. So it has the universal property of ‖y*X‖ₙ. ∎

*Consequences.*
- *Composites.* If Z is n-truncated over T, and T over Y, then Z is n-truncated over Y. The diagonal of Z over Y is Z → Z ×_T Z → Z ×_Y Z, that is the diagonal of Z over T followed by a pullback of the diagonal of T over Y. So the claim follows by induction from n = −2, where equivalences compose. ∎
- X → ‖X‖ₙ is n-connected. *Proof.* Let Z be n-truncated over T := ‖X‖ₙ. Then Z is n-truncated over Y, so X → Z over T extends to r : T → Z over Y, and the composite T → Z → T is the identity by uniqueness. Two such r are joined by a cell that extends the given one on X. Its image in T is trivial on X, so it is trivial, and the cell is over T. So T itself is the first n-truncated object over T under X. ∎
- *The factorisation is unique.* Let X → T′ be n-connected and T′ n-truncated over Y. For W n-truncated over Y, maps X → W over Y are maps X → T′ ×_Y W over T′, so sections of T′ ×_Y W over T′, so maps T′ → W over Y. So T′ ≃ ‖X‖ₙ. ∎
- *An n-connected map X → T′ is an equivalence on ‖–‖ₘ for every m ≤ n,* by the same argument with Y = ⊤.
- n = −1 is the image of a map. "Merely", as used above and in the other notes, is this case.

*Rules:* first, last, (eqv), and the clause for arrows into a limit only when X is not a groupoid. For a fibration y over a Y that is not a groupoid, Π_y exists as well, by (F⁺). Whether it preserves truncated objects in the sense of directed cells is not shown here, and nothing uses it.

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

### 5.1a The same over a connected groupoid, without the directed classifier

*2026-12-23, by the author. Argument level. **Checked** (`reviews/freudenthal-without-lax-square-check-2026-12-23.md`: holds; its three points are in the text). Theorem 4 uses `directed-classifier.md`, whose proof needs the clause for arrows into a limit (sheet §6) and descent at →. The uses in §§2, 5.2–5.4 need only the following case, which uses descent at ≡ and no lax square.*

> **Theorem 4a.** Let X be a pointed connected groupoid, n ≥ −1, T := ‖X‖ₙ₊₁ and η : X → T. Pullback along η is an equivalence from families of n-types over T to families of n-types over X, with maps over the base and their cells of type ≡.

An n-type is a groupoid that is `trunc n`. For groupoids this agrees with the definition by iterated paths: every cell of level ≥ 1 is of type ≡, and a cell p ≡ p′ between points of a path object is a cell between the two cells, by path induction. No ⟦D²⟧ as a collapsed square is used.

*Two meanings of connected.* §1 says that every x is merely equal to x₀, and §§3, 5 say ‖X‖₀ ≃ ⊤. They agree: for a groupoid X the paths of ‖X‖₀ are ‖x ≡ x′‖₋₁, by the last part of `descent-and-what-it-gives.md` §4.10, which uses descent at ≡ only. (Corollary 5a at n = 0 says the same, but its proof already needs this.)

*Proof.* T is a groupoid, as in Theorem 4.
- *Families.* Let E → X be a family of n-types and F := E at x₀. The locus of the x with ‖Iso(F, E_x)‖₋₁ contains x₀, and X is connected, so it is X. By Theorem 4 of `wanted-rows-derivations.md` §5, E is the pullback of El along a map X → BAut(F). The loops of BAut(F) at its point are the equivalences F ≅ F. They lie monically in Core(Fun(F, F)). A family of loops of that groupoid over a groupoid V is a family of loops of maps F × V → F, so Core(Fun(F, F)) is an n-type. BAut(F) is connected and its level is a locus, so it is an (n+1)-type, and X → BAut(F) extends to T. Pull El back along the extension.
- *Sections.* As in Theorem 4. Z → T is a family of groupoids, so Z is an (n+1)-type, and X → Z extends uniquely to T.
- *Maps.* For E′, E″ → T, let Z be the core of the family of the Fun(E′_t, E″_t), an entry of shape (F) over the groupoid T. Its fibres are n-types, as for Fun(F, F). Since T and X are groupoids, maps over T are its sections over T, and maps over X its sections over X. For cells of type ≡ use the family of paths between two sections. ∎

> **Corollary 5a.** For X pointed and connected, n ≥ 0 and y in X, ‖x₀ ≡ y‖ₙ₋₁ ≃ (|x₀| ≡ |y|) in ‖X‖ₙ.

*Proof.* That of Corollary 5, with Theorem 4a at n − 1 in place of Theorem 4. ∎

**The uses.**
- *Lemma 6* applies Corollary 5 to A and B, which are pointed, and connected since m, k ≥ 0.
- *Theorem 7* uses, besides Lemma 6, universality for ΣX and descent at ≡. Its bases ΣX, T, P_N, P_S are groupoids, so Lemmas G and G′ of `wanted-results.md` §3.2a apply.
- *Corollary 8.* "Corollary 5 used k times" would apply it to loop objects, which need not be connected. Use the fibres instead. *If g : Y → Z is an m-connected pointed map of groupoids, m ≥ 0, then Ωg is (m−1)-connected.* The fibre of Ωg over p is an object of paths in the fibre of g over the base point, between two of its points. That fibre is pointed and connected, and its m-truncation is ⊤. So by Corollary 5a, with either point as base point, ‖path object‖ₘ₋₁ is a path object of ⊤. Hence Ωᵏσ is (2n−k)-connected for k ≤ 2n, and so an equivalence on 0-truncations.
- *§5.4* uses Theorem 7, Corollary 8, and families over the groupoid S².
- *Coverings (§2).* A covering of a pointed connected groupoid X is a family of sets, so it is the pullback of a family E over ‖X‖₁ by Theorem 4a. E is connected iff its pullback is: η is 1-connected, so by Proposition 3 the map between the two total objects is 1-connected too. The rest of Proposition 2 is about groupoids only. *(The present proof of Proposition 2 does not use this.)*

So these rows need the rules first, last, (eqv) and descent at ≡, and not (cells), (img), descent at → or its cartesian images.

### 5.2 The wedge lemma

> **Lemma 6.** Let m, k ≥ 0. Let A and B be pointed groupoids, A m-connected and B k-connected, and P → A × B a family of (m + k)-types. Then sections f of P over A × {b₀} and g over {a₀} × B that agree at (a₀, b₀) extend to a section h over A × B, with paths h(a, b₀) ≡ f(a) and h(a₀, b) ≡ g(b).

*Proof.* As in the HoTT book, Lemma 8.6.2.
1. If A is m-connected, then a₀ : ⊤ → A is (m−1)-connected: its fibre truncated is ‖a₀ ≡ a‖ₘ₋₁ ≃ (|a₀| ≡ |a|) in ‖A‖ₘ ≃ ⊤, by Corollary 5. So for a family of (m−1)-types over A, a point over a₀ extends to a section, by transport along a₀ ≡ a and the universal property of ‖a₀ ≡ a‖ₘ₋₁ in context a. The value at a₀ is the given point.
2. For a in A let Q(a) be the object of sections of P(a, –) over B with a path from their value at b₀ to f(a). It is a family over A, with entries of shape (F). The restriction along a (k−1)-connected map ⊤ → B has (m + k − (k − 1) − 2) = (m−1)-truncated fibres on sections of (m+k)-types. This is the book's Lemma 8.6.1 in context a, by induction on the level: the base case is step 1 for B, and for the step, paths in a fibre of the restriction are a fibre of the restriction for the family of path objects, because paths between sections are pointwise. So Q is a family of (m−1)-types.
3. Q has the point g over a₀, so a section, by 1. Its first component is h. Its second component is the path h(a, b₀) ≡ f(a), and its value at a₀ gives h(a₀, –) ≡ g. ∎

No universe is used: Q is one object over A.

### 5.3 Freudenthal

> **Lemma 6a.** If X is a groupoid, so is ΣX, the pseudo pushout ⊤ ⊔_X ⊤. S¹ is a groupoid.

*Proof.* The cocone of ΣX consists of maps from groupoids and cells of type ≡, so it factors through Core(ΣX) → ΣX. By initiality this map has a section, and it is monic, so it is invertible. The same holds for S¹, with its point and its cell x ≡ x. ∎

So the path families over ΣX below are families over a groupoid, and truncations and connectedness make sense for it.

Write N, S for the poles of ΣX, the pseudo pushout ⊤ ⊔_X ⊤, and mer(x) : N ≡ S. Paths are composed in the order they are written. Fix a base point x₀ of X, and let σ(x) := mer(x) · mer(x₀)⁻¹.

> **Theorem 7.** Let X be a pointed n-connected groupoid, n ≥ 0. Then mer : X → (N ≡ S) is 2n-connected, and so is σ : X → ΩΣX.

*Proof.* After the book's Theorem 8.6.4. The two statements are equivalent, since σ is mer followed by an equivalence. Write P_N := (N ≡ N) and P_S := (N ≡ S).
1. *Where the codes live.* Let T be the total object of the family (N ≡ y) over y in ΣX. It is contractible. By universality for a pseudo pushout (`descent-and-what-it-gives.md` §5) it is glued from P_N and P_S along X × P_N, by the maps (x, p) ↦ p and (x, p) ↦ p · mer(x).
2. *The codes.* By (DESC) at ≡, a family over T is given by a family over P_N, one over P_S, and an equivalence over X × P_N. Take
   - code_N(p) := ‖{x₂ : σ(x₂) ≡ p}‖₂ₙ over P_N;
   - code_S(q) := ‖{x : mer(x) ≡ q}‖₂ₙ over P_S;
   - e_{x₁,p} : code_N(p) → code_S(p · mer(x₁)), defined in step 3.
3. *The map e.* Its target is a 2n-type, so it is enough to define it at (x₂, r), with r : σ(x₂) ≡ p, and by path induction on r at p = σ(x₂). So we need, for x₁ and x₂ in X, a point of

       D(x₁, x₂) := ‖{x : mer(x) ≡ mer(x₂) · mer(x₀)⁻¹ · mer(x₁)}‖₂ₙ.

   By Lemma 6 at A = B = X and m = k = n it is enough to give it at x₁ = x₀, where we take x := x₂, and at x₂ = x₀, where we take x := x₁. In both the path is a cancellation. At x₁ = x₂ = x₀ the two choices agree, because the two ways to cancel q · q⁻¹ · q to q are joined by a coherence.
4. *e is an equivalence.* At x₁ = x₀, by the restriction clause of Lemma 6, it is the truncation of the equivalence between {x : σ(x) ≡ p} and {x : mer(x) ≡ p · mer(x₀)}. Being an equivalence is a proposition, and X is connected, so it holds for every x₁.
5. *The centre.* T is contractible, so the family code has a section z with z(N, refl) = |x₀, –|, the cancellation of σ(x₀). A section over a glued object commutes with the glue, so z(S, p · mer(x₁)) = e_{x₁,p}(z(N, p)). This is the level for maps in (DESC), for the map from the family with fibres ⊤ to code. At p = refl, the clause of Lemma 6 at x₂ = x₀ gives, up to a coherence between cancellations,

       z(S, mer(x₁)) = |x₁, refl|.

6. *Contractibility.* Every point of code_S(q) is z(S, q): the claim is a family of (2n−1)-types over code_S(q), so it is enough at |x₁, r|, and by path induction on r at q = mer(x₁), which is step 5. So the fibres of mer are 2n-connected. ∎

*What replaced the universe:* descent, for the family in step 2 and for its section in step 5. *What is shorter than in the book:* the transport in the family of codes is not computed. The section z exists because T is contractible, and its value at S is read off from the glue.

> **Corollary 8.** ‖X‖₂ₙ ≃ ‖ΩΣX‖₂ₙ. So π_k(X) ≃ π_{k+1}(ΣX) for k ≤ 2n, as groups for k ≥ 1.

*Proof.* A 2n-connected map becomes an equivalence on 2n-truncations, by §3 and its universal property. For k ≤ 2n the group π_k is computed in ‖–‖₂ₙ, by Corollary 5 used k times. σ is a pointed map, up to the cancellation of σ(x₀), so it respects composition of loops. ∎

### 5.4 πₙ(Sⁿ)

S^{n+1} := ΣSⁿ, starting from the circle. For n = 1 this is the object with a point and a cell 1 ≡ 1 of that point: a map ΣS¹ → Z is a pair of points, a path q between them, and a loop of q, so a point and a loop of its identity path.

**Connectedness.** *If X is m-connected, then ΣX is (m+1)-connected.* For an (m+1)-type Z, a map ΣX → Z is a pair of points y, y′ with a map X → (y ≡ y′). The target is an m-type, so the map is a constant. What is left is a point y with a path out of it, so a point of Z. The same holds in every context. ∎ S¹ is 0-connected, by recursion into the locus of its points merely equal to x. So Sⁿ is (n−1)-connected, and π_k(Sⁿ) is trivial for k < n.

> **Proposition 9.** σ : S¹ → ΩS² induces an isomorphism ℤ ≃ π₁(S¹) → π₂(S²).

*Proof.*
1. *Surjective.* S¹ is 0-connected, so by Theorem 7 at n = 0 the fibres of σ are 0-connected. Let u be a loop of ΩS² at σ(x). Then (x, refl) and (x, u) are points of the fibre over σ(x), so they are merely equal. That means that u is merely σ of a loop of x.
2. *A multiplication on the circle.* Let λ : 1 ≡ 1 be the cell between maps S¹ → S¹ that is ℓ at x, and at ℓ the identity cell of ℓ · ℓ. By recursion there is a map S¹ → [S¹, S¹], y ↦ (y · –), that sends x to 1 and ℓ to λ. Then
   - y · x ≡ y for every y: both sides send x to x and ℓ to ℓ;
   - y · – is an equivalence for every y: it is at y = x, and S¹ is connected.
3. *A family of circles over S².* By (DESC) at ≡, glue H from S¹ over N, S¹ over S, and the map (y, z) ↦ (y, y · z) over S¹. It is invertible, because it is so on every fibre and S¹ is a groupoid. Transport of the point x in H along loops is a map τ : ΩS² → S¹. Along mer(y) it is the gluing map, by (DESC), so it sends x to y · x ≡ y, and mer(x)⁻¹ acts as the identity. So **τ ∘ σ ≡ 1**.
4. *Injective.* By 3, π₁(τ) ∘ π₁(σ) is conjugation by a path from τσ(x) to x, so π₁(σ) is injective. An injective and surjective map of sets is an equivalence, and σ respects composition. π₁(S¹) ≃ ℤ is `descent-and-what-it-gives.md` §4.1. ∎

> **Theorem 10.** πₙ(Sⁿ) ≃ ℤ for every n ≥ 1, generated by the identity of Sⁿ.

*Proof.* A map Sⁿ → Y that preserves base points is a point of ΩⁿY, by the universal property of the pushout ΣX used n − 1 times (Σ ⊣ Ω). So the identity of Sⁿ has a class in πₙ(Sⁿ). n = 1 is §4.1 there, and n = 2 is Proposition 9. For n ≥ 2, Sⁿ is (n−1)-connected and n ≤ 2(n−1), so Corollary 8 gives πₙ(Sⁿ) ≃ π_{n+1}(S^{n+1}). The isomorphism is σ, which sends the class of f to the class of Σf, up to the choice of base points. So it sends the class of the identity to the class of the identity. ∎

*Remark.* H is the Hopf family. Neither its total object, which is S³, nor the long exact sequence of a family is used: the section x of H at N and the equation τ ∘ σ ≡ 1 are enough.

## 6. Items

The readings are in `reviews/freudenthal-without-lax-square-check-2026-12-23.md` for §5.1a, and for the rest in `reviews/wanted-rows-second-batch-check-2026-12-23.md`.
