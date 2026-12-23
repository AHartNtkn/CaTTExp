# From opetopic types to Segal families, in the kernel

*2026-12-23, ledger S125 item H, row H3. Thread "Check the strict inner interchange proof". Argument level, by hand. **Read**: `reviews/opetopic-types-in-the-kernel-check-2026-12-23.md`. Proposition 2, the recursion and the absence of a universe hold. Its one open input, P-1 (the free operad F(f̂_J) as an object), and the converse are in [`free-operads-and-slices.md`](free-operads-and-slices.md), unread. It carries out the recursion proposed in §5 of [`opetopic-structures-are-algebras.md`](opetopic-structures-are-algebras.md), and uses Theorem B of [`objects-from-homs.md`](objects-from-homs.md). No new rule.*

## 0. Outcome

The step missing in H3 was to make a Segal family from an opetopic one, with all faces, degeneracies and coherences at once.

> **Theorem 1.** Let X be a category-like opetopic type: a groupoid X₀, arrows X₁(x, y), composites X₂, and so on, fibrant from X₁ on. If the X₁(x, y) are k-truncated for some k in ℕ, there is a Segal family of groupoids over Δ with the objects X₀ and the arrows X₁, whose composition is the one given by X₂. By Theorem B it is the nerve of a category with these homs.

k is a variable, and X₀ is any groupoid. So the definition of categories by opetopic types gives categories, when the homs are truncated.

*The idea.* A composite of a chain uses each arrow of the chain at most once. So a chain of arrows is itself an object of the next slice, and faces and degeneracies of chains are operations of that slice. They do not have to be chosen.

*The converse* is in `free-operads-and-slices.md` §6. *Not done:* homs that are not truncated (§5).

## 1. Operads and their slices

An **operad** is here an (∞,1)-category M over Fin\_\* with cocartesian lifts of the inert maps, such that M over ⟨n⟩ is the n-th power of M₁, the part over ⟨1⟩, and arrows into a tuple are tuples of arrows (row E12, `remaining-literature-rows.md`). Its colours are Core(M₁) and its operations f the active arrows into M₁. An **M-algebra** on a family X₀ of groupoids over the colours is a covariant family A over M with groupoid fibres and A(m) ≃ ∏_j X₀(m_j), by the inert maps. For M = Id, that is the inert maps of Fin\_\*, an algebra is a groupoid.

**Decorated operations.** Let f have a decoration x of its inputs and y of its output in X₀. Write f̂ for (y, f, x). For a finite family f̂_J let F(f̂_J) be the free operad over M on the colours X₀ and these operations (`free-operads-and-slices.md`, Theorem 1). F is a family over the groupoid K of all finite families f̂_J.

**The slice M/X₀.** Let B be the category of fibres of the family F, over M (`directed-classifier.md`, and Fun over M as in `segal-families-by-modules.md` §3). In Bᵒᵖ keep the objects F(f̂_J), and as arrows f̂_J → ĝ_I the maps of operads F(ĝ_I) → F(f̂_J) that are the identity on X₀ and *use each f̂_j at most once*. This is a class of arrows as in Theorem A of `objects-from-homs.md`:
- "at most once" is said by the map from F(f̂_J) to the commutative monoid ℕ^J that counts the generators, which exists as F is free. The count of all ĝ_i together has to be ≤ 1 in each j;
- the class contains the identities and is closed under composition.

Sending j to the i in which it is used gives the map to Fin\_\*. An active arrow f̂_J → ĝ is a tree with the nodes f̂_J and the composite ĝ, so this is the slice of Baez and Dolan. Its algebras Y have Y(f̂_J) ≃ ∏_j Y(f̂_j).

**Opetopic types.** An opetopic type over M is X₀ with an opetopic type over M/X₀. It is fibrant if, for all f and x, Σ_y X₁(y, f, x) ≃ ⊤, and so on over M/X₀. Write M₀ := M and M_{n+1} := M_n/X_n.

## 2. The main step

> **Proposition 2.** Let Y be an algebra of M/X₀ with Σ_y Y(y, f, x) ≃ ⊤ for all f and x. Then there is an M-algebra A on X₀, in which y is the value of f at x iff Y(y, f, x) is inhabited, and more precisely the arrows of the total object of A over f from x to y are Y(y, f, x).

*Proof.*
1. *Chains.* Let S be the category whose objects are a [n] with a chain m₀ → … → m_n in M and an x_i in ∏_j X₀(m_{ij}) for each i, and whose arrows are the maps of Δ with cartesian restriction. For s in S let F(s) be the free operad over M on the colours X₀ and a lift of the chain with the vertices x_i. It is F(f̂_J), for J the set of all components of all arrows m_{i−1} → m_i.
2. *A functor D : Sᵒᵖ → M/X₀, s ↦ F(s).* For φ : [k] → [n] the universal lift of the chain over [n] restricts along φ to a lift of the restricted chain. That is a map F(φ\*s) → F(s), functorial in φ by the universal property. It uses each component at most once: an operation has one output, which is an input of at most one operation at the next stage. Components that φ skips, or whose output an inert map drops, are not used. A degenerate step gives an identity, which uses none.
3. *A Segal family.* Restrict Y along D, and let Z_n be the groupoid of the (s, z) with s over [n] and z in Y(D s). So Z is a family over Δ. As Y sends a tuple to a product, z is one element of Y for each component of each arrow. So Z_n ≃ Z₁ ×_{Z₀} … ×_{Z₀} Z₁, and Z₀ is the groupoid of the (m, x).
4. *The category.* By Theorem B there is a category A with the nerve Z, up to completion, and a map A → M by the chains. Its arrows over a : m → m′ from x to x′ are ∏_j Y(x′_j, a_j, x). By the hypothesis Σ_{x′} of this is contractible. So every a has exactly one lift from each x. So A → M is a covariant family with groupoid fibres.
5. *The fibres.* Over m, the arrows from x over 1_m are contractible with the end x′ free, and 1_x is one of them. So the fibre is ∏_j X₀(m_j), and Z is complete over M. The inert maps have the projections as lifts. So A is an M-algebra on X₀. ∎

*Compared with Lemma 3 of the note on spaces:* there the operad with operations Y is found by the monadicity of operads. Here only its category of operators is needed, and Theorem B gives it.

## 3. The recursion

> **Lemma 3.** If X is fibrant over M and X₀ is k-truncated, k ≥ 0, then X_n is (k − n)-truncated, and X_{k+2} is contractible.

*Proof.* X_{n+1}(y, f, x) is the groupoid of paths from the composite of x along f to y, since Σ_y of it is contractible. ∎

> **Theorem 4.** Let X be fibrant over M, with X₀ k-truncated. Then X₀ carries an M-algebra whose structure is given by X₁ as in Proposition 2.

*Proof.* X_{k+2} is contractible, so it is an algebra of M_{k+2}, the constant family ⊤. If X_{n+1} carries an algebra of M_{n+1} = M_n/X_n, then Proposition 2, with the fibrancy of X_{n+1}, gives one of M_n on X_n. Go down to n = 0.

*As one recursion over ℕ.* X₀, X₁, … and M₀, M₁, … are families over ℕ, given by X. Let B′ be the category of fibres of the family of the groupoids ∏_j X_n(m_j), over all n and m. Algebras of M_n on X_n are points of a fixed object, a full part of Fun(M_n, B′), which is a family over n. So the recursion is into a family, with k a variable, and no quantifier over objects occurs. ∎

*Proof of Theorem 1.* X₁ with the rest of X is a fibrant opetopic type over Id/X₀. By Theorem 4, X₁ carries an algebra Y of Id/X₀. Now use steps 1 to 3 of Proposition 2 for M = Id, over the one colour: for [n] with x₀, …, x_n in X₀ let D(x) be the free category on X₀ and arrows x_{i−1} → x_i. This gives Z_n = Σ_{x₀ … x_n} ∏ X₁(x_{i−1}, x_i), a Segal family over Δ. Here fibrancy of X₁ is not assumed and not used. The inner face of Z₂ is the operation of Id/X₀ that composes two arrows, so it is the composite given by X₂. ∎

## 4. A check: sets of arrows

Let the X₁(x, y) be sets, k = 0. Then X₂(h; f₁ … f_n) is the proposition that h is the composite of f₁ … f_n, and X₃ is contractible where it can be inhabited: its fibrancy says that a composite of composites is the composite of the whole list. So the data are a unit and a composition with the unit and associativity laws. That is the category from its sets of arrows, Theorem 6 of `literature-rows-written-out.md`.

## 5. What is left

| Item | State | Owner |
|---|---|---|
| *The converse.* A category C gives an opetopic type: X₀ with X₁ := the homs, and at each stage the maps of operads F(f̂_J) → A over M as the next algebra. The two passages are inverse, as operads on X₀ over M are the algebras of M/X₀ (`free-operads-and-slices.md`, Theorems 2 and 9) | done, unread. The tower as one object over ℕ is in `opetopic-tower-of-a-category.md`, unread | "Check the strict inner interchange proof" |
| *Homs that are not truncated.* The recursion has no start. The statement is true in every model from an ∞-topos, and needs neither Postnikov towers nor Whitehead's theorem. In the kernel it is equivalent to one statement about fixed countable data (`opetopic-types-without-truncation.md`, unread) | open | "Check the strict inner interchange proof" |
| *The object of all opetopic types* needs a universe, and is not wanted | closed | |

## 6. To be read

1. §1: that F(f̂_J) exists as an operad. This is now Theorem 1 of `free-operads-and-slices.md`.
2. Proposition 2, step 2 (at most once, and that D is a functor), and step 5.
3. Theorem 4, the recursion into a family.

*From the reading:* **P-1** (closed, `free-operads-and-slices.md`, unread): F(f̂_J) with the Segal condition, as a sub-object of the algebras of its operations. **P-2**: D is the parametrised free operad F_S over S, generated by the family Ch of chains, turned into D : S → B by `directed-classifier.md` Theorem 2. Or more shortly, D exists since the lifts of a chain are representable at each object of S (§4 there). **P-3**: the tower is two objects 𝕄 and 𝕏 over ℕ with suc*𝕄 ≃ Slice(𝕄, 𝕏), where Slice is one construction parametrised by n.
