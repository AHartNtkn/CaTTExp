# One-object categories, coverings, factorisation, opposites, Freudenthal

*2026-12-23, ledger S106. By "Verify the repaired inner interchange proof". Argument level, **unchecked**. These are the rows that `wanted-results.md` lists as lacking from both lists. (F) and (F⁺) are the entries with source W ×_G A and W ×_P N, see `wanted-rows-derivations.md` §2, where Corollary 2 is too. B(F) is the object of the fibres of a family F → K, `directed-classifier.md`, with its family El. Fun is the function object for ×. §§1, 2 and 4 rest on that note, which is unread.*

## 0. Outcome

| Row | Answer |
|---|---|
| A monoid M (a set) is a category BM with one object and Hom(∗, ∗) ≃ M | **Yes**, §1, as a full image in M-sets. No truncation is needed |
| BG for a group G; a pointed connected 1-type is BG for its loops | **Yes**, §1 |
| Connected coverings are subgroups of the fundamental group | **Yes** for a pointed connected 1-type, §2. For other groupoids one passes to the 1-truncation, which is open |
| Every map to a groupoid factors as n-connected, then n-truncated, and this is computed in the fibres | **Yes**, §3 |
| The opposite category as an object | **Yes** for every C, §4, reversing the arrows and keeping the higher cells |
| Freudenthal, πₙ(Sⁿ) ≃ ℤ | Expected, not written, §5 |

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

*Not claimed:* that functors BM → C are the same as monoid maps M → Hom_C(c, c). It is true for a 1-category C, and BM is then also the 1-truncation of the object presented by M's multiplication. To show it one has to extend a family of sets along that truncation.

## 2. Coverings

A covering of a groupoid X is a family E → X of sets.

> **Proposition 2.** Let X be a connected pointed 1-type and G its loops. Pointed connected coverings of X correspond to subgroups of G.

*Proof.* Total objects of families over X are again groupoids.
- *From a covering.* Let (E, e₀) be one. The loops of E at e₀ are the g in G with g · e₀ ≡ e₀, since the fibres are sets. This is a subgroup H.
- *From a subgroup.* Let G/H be the quotient, which is effective (`descent-and-what-it-gives.md` §4.10). G acts on it. As in §1 with F := G/H, the family (x₀ ≡ x) ×_G G/H is defined as the effective quotient, over X, of the family (x₀ ≡ x) by H. Its fibre at x₀ is G/H, and it is connected because G acts transitively.
- *Round trips.* The stabiliser of the class of 1 is H, by effectiveness. For E connected, G acts transitively on the fibre at x₀, so the fibre is G/H, and this extends over X because X is connected and the comparison (x₀ ≡ x)/H → E is defined over all of X, by g ↦ g · e₀. ∎

*Example.* X = S¹, G = ℤ. The subgroup nℤ gives the n-fold covering.

*For a groupoid X that is not a 1-type,* families of sets over X should be the same as those over ‖X‖₁. That is descent along a truncation. `wanted-rows-derivations.md` §6 says that no row uses it. **This is a row that uses it.** For X given by gluing, the coverings are given directly by descent, so the examples do not need it.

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

*To check first:* arrows of Fun(C, B) are pseudo-natural, and so are the maps of fibrations here, by the condition Inv in the definition of a map of fibrations. The two should be the same for families with ω-categories as fibres.

## 5. Freudenthal

The proof in the HoTT book (§8.6) has three ingredients:
1. *Families over ΣX defined by a recursion into the universe.* Descent at ≡ replaces this: a family over ΣX is two families and an equivalence over X.
2. *Connectivity.* §3 gives it, for maps between groupoids.
3. *The wedge lemma,* which extends a section over A ∨ B to A × B, for A and B connected. Its proof eliminates into the family over A of the extensions B → P(a, –). This is a function object with entries of shape (F), so it exists here.

I see no obstruction. πₙ(Sⁿ) ≃ ℤ follows for n ≥ 2 from Freudenthal, n = 1, and π₂(S²) ≃ ℤ, which uses the Hopf fibration, a family over S² glued by descent. **Not written.** The connectivity estimate for joins (`universe-classifiers-higher.md` §3.4) uses the same lemma, so the wedge lemma is the first thing to write.

## 6. Items

| Item | Owner |
|---|---|
| Independent reading. Weak points: §1 (arrows of Act), §4 (first check), §2 (the family (x₀ ≡ x)/H) | requested from the coordinator |
| Descent along the 1-truncation, for coverings of a general groupoid | "Verify the repaired inner interchange proof" |
| The wedge lemma, then Freudenthal | "Verify the repaired inner interchange proof" |
| A signature with functors BM → C as monoid maps | the same, with the descent item |
