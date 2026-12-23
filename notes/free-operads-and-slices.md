# Free operads by their algebras, and slices of operads

*2026-12-23, ledger S125-H3. Thread "Check the strict inner interchange proof". Argument level, by hand, **read** (`reviews/free-operads-and-slices-check-2026-12-23.md`): it holds, and F-1 to F-3 there are written in. It supplies the input P-1 of [`opetopic-types-in-the-kernel.md`](opetopic-types-in-the-kernel.md) (the free operad as an object), and the converse asked for in §5 there. Theorem R below is Theorem A of [`pointwise-kan-extension.md`](pointwise-kan-extension.md). Theorems A, A′ and B are those of [`objects-from-homs.md`](objects-from-homs.md). No new rule.*

## 0. Outcome

> **Theorem 1 (free operads).** Let X₀ be a groupoid and P = (J; x_j : E_j → X₀; y_j) a family of operations: E_j is a finite set, x_j the colours of the inputs, y_j the colour of the output. There is an operad F(P) with the colours X₀, whose operations are the trees with nodes in J. For every operad N with a map h : X₀ → Col(N), maps of operads F(P) → N that are h on colours are the families n_j in N(h x_j; h y_j).

> **Theorem 2 (slices).** For an operad M and a groupoid X₀ over its colours, operads on X₀ over M are the same as algebras of M/X₀. The two passages are inverse to each other.

> **Corollary 3.** M-algebras on X₀ are the same as algebras Y of M/X₀ with Σ_y Y(y, f, x) ≃ ⊤ for all f and x.

Nothing is assumed to be truncated in these three. Theorem 2 is Lemma 3a of [`opetopic-structures-are-algebras.md`](opetopic-structures-are-algebras.md) for this notion of operad.

*The idea.* The Segal condition "a tuple of colours is a product" cannot be an entry of a first signature. But an algebra of P is a family Z over X₀ with maps ∏_p Z(x_j p) → Z(y_j) and *no law at all*. So the category of P-algebras is a last structure. The free algebras in it are first structures, whose elements are trees. An operation of F(P) is an element of a free algebra, that is, a map of free algebras. So F(P) is a sub-object of the opposite of the category of P-algebras, and all its coherences are there from the start.

## 1. Conventions

- An **operad** N is a category N^⊗ over Fin\_\* as in §1 of `opetopic-types-in-the-kernel.md`. An object is a finite family c = (c_s) of colours, s in S. An arrow c → d is, for each d_k, an operation from a part of the c_s, where the parts for different k are disjoint. N(c; y) is the groupoid of the operations from *all* of c to y.
- An **operad on X₀** is an operad N with a map h : X₀ → Col(N) that hits every colour merely. N(x; y) is then read along h. This is needed since N, being a category, is complete, and an algebra Y of a slice can have more invertible unary operations than X₀ has paths. For F(P), h is an equivalence.
- An **N-algebra** is a covariant family A over N^⊗ with groupoid fibres and A(c) ≃ ∏_s A(c_s), by the inert maps.
- *Which values.* 𝔹 is the category of fibres (`directed-classifier.md`) of one family of groupoids that contains the finitely many families named in the argument at hand, and is closed under finite products: index the family by finite families of indices. No universe is meant. Alg(N) is the full sub-object of Fun(N^⊗, 𝔹) on the N-algebras. Its condition is Inv of a map, a property.
- **Theorem R.** A family over 𝒳 × 𝒴, contravariant in 𝒳 and covariant in 𝒴, that is representable at each object of 𝒳 is represented by a functor 𝒳 → 𝒴, and that functor is unique.
- Fam(S), for a finite set S, is the groupoid of finite sets E with a map u : E → S. Fam(S) is the free algebra on S of the commutative operad Com = Fin\_\*.

## 2. Every operad is a sub-object of its algebras

> **Lemma 4.** Let c = (c_s), s in S, be an object of N^⊗. There is an N-algebra N⟨c⟩ with N⟨c⟩(d) the groupoid of the finite sets u : E → S over S with an active arrow (c_{u e})_e → d. For every algebra A, maps N⟨c⟩ → A are the elements of A(c).

*Proof.*
1. *The family.* Let Q be the category of the (E, u) in Fam(S), with the inert maps, that is, the restrictions to a part of E. (E, u) ↦ c_u := (c_{u e})_e is a functor Q → N^⊗, by the cocartesian lifts of the inert maps. Let W be the full part of the comma object Q ↓ N^⊗ on the active arrows c_u → d. It is covariant over N^⊗: for g : d → d′, the composite c_u → d′ factors in one way as an inert map followed by an active one, and the inert map goes to some c_{u′} with u′ a restriction of u. The fibre over d is a groupoid, since an inert map between two active arrows over 1_d is invertible. So W is N⟨c⟩.
2. *Algebra.* An active arrow to d = (d_k) splits E into the parts E_k, so N⟨c⟩(d) ≃ ∏_k N⟨c⟩(d_k).
3. *Free.* W_d ⊂ (Q ↓ N^⊗)_d has a reflection, by the same factorisation. A has groupoid fibres, so a map Q ↓ N^⊗ → A inverts the arrows in the fibres. The reflection onto W_d is a localisation at the arrows it inverts, and it commutes with transport by the same factorisation. So maps W → A are maps Q ↓ N^⊗ → A. The comma object is the free covariant family on Q → N^⊗, so these are the sections of A over Q. A(c_u) ≃ ∏_e A(c_{u e}) by restriction to the one-element parts of E. So a section is determined by its values at the one-element sets, and each choice of these values extends. They are elements of ∏_s A(c_s) ≃ A(c). ∎

A(c) is covariant in c and in A. So by Theorem R, c ↦ N⟨c⟩ is a functor (N^⊗)ᵒᵖ → Alg(N). Maps N⟨d⟩ → N⟨c⟩ are the elements of N⟨c⟩(d) = ∏_k N⟨c⟩(d_k), that is, a set u : E → S with an active arrow c_u → d.

> **Lemma 5.** On arrows, (N^⊗)ᵒᵖ → Alg(N) is the inclusion of the maps N⟨d⟩ → N⟨c⟩ with u : E → S **injective**. So a functor into N^⊗ is the same as a functor into Alg(N)ᵒᵖ with values among the N⟨c⟩, as a map to Core(N^⊗) on objects, all of whose arrows have u injective.

*Proof.* An arrow c → d is an inert map c → c_E, for a part E of S, followed by an active one. "Injective" is a property. The second sentence is that a factorisation through a monic map that is given on objects is a property (Lemma F of `objects-from-homs.md`). ∎

*The labels.* The map N → Com gives u : N⟨c⟩(d) → Fam(S), a map of N-algebras, where Com acts on Fam(S) by disjoint unions.

## 3. Algebras of a family of operations

**The category Alg(P).** For Z in Fun(X₀, 𝔹) let P Z be the family ∏_{p ∈ E_j} Z(x_j p) over j in J. P is a functor Fun(X₀, 𝔹) → Fun(J, 𝔹), as 𝔹 has finite products. A **P-algebra** is a Z with an arrow a : P Z → y\*Z of Fun(J, 𝔹). So
```
Alg(P)  :=  Fun(X₀, 𝔹)  ×_{Fun(J, 𝔹)²}  Fun(I, Fun(J, 𝔹))
```
A map of P-algebras is a map k : Z → Z′ over X₀ with a cell of type ≡ in the square of a and a′. There is no other datum.

**Trees.** For a finite family x : S → X₀ let Tr_S be the first structure over X₀ with
```
leaf : S → Tr_S over x            node : { (j, t) : j in J,  t a section of x_j* Tr_S over E_j }  →  Tr_S over y_j
```
The source of node has Tr_S only as the target of a function object from the fixed E_j, so this is a first signature (sheet §6, the table of places). Tr_S is a groupoid, and leaf and node together are an equivalence onto it (Theorem 1 of `recursive-families-and-sequential-colimits.md`). By its universal property, maps of P-algebras Tr_S → Z are the elements of ∏_s Z(x_s).

**Labels of the leaves.** Fam(S), constant over X₀, is a P-algebra by disjoint unions over E_j. So there is one map of P-algebras lv : Tr_S → Fam(S) with leaf(s) ↦ {s}. It is the set of the leaves with their labels.

A map Tr_K → Tr_S is a family (t_k) of trees in Tr_S(y_k). Composition is substitution at the leaves. The label of a substituted tree is the union of the labels, over the leaves: both sides are maps of P-algebras out of a free one, with the same values at the leaves.

## 4. The free operad

> **Definition.** F(P)^⊗ is the opposite of the sub-object of Alg(P) given by Theorem A, with the objects Tr_S, for (S, x) in Fam(X₀), and as arrows Tr_K → Tr_S the families (t_k) for which ⊔_k lv(t_k) → S is injective.

The condition is a property. It holds for identities, and is closed under composition by the rule for labels: if s occurs once in all, and each t_k uses each of its leaves once, then so does the composite.

> **Lemma 6.** F(P)^⊗ is an operad with the colours X₀, and its operations from x to y are the trees t in Tr_S(y) with lv(t) ≃ S.

*Proof.*
- *Over Fin\_\*.* For Com = Fin\_\* the N⟨c⟩ of §2 is Fam(S). Restriction along unions is a functor U : Alg(Com) → Alg(P), and Hom(Tr_S, U A) ≃ A(1)^S. So by Theorem R there is a functor Tr_S ↦ Fam(S), and it sends (t_k) to its labels. Labels that are injective stay so. By Lemma 5 for Com this is a functor F(P)^⊗ → Fin\_\*.
- *Objects.* Substituting trees at the leaves of t does not remove nodes of t. So if a composite is an identity, which has no nodes, the outer factor has none. An invertible arrow is the outer factor of such a composite, so it has no nodes. It is a bijection of the leaves with paths in X₀. The argument is about all maps Tr_K → Tr_S of P-algebras, since substitution removes no nodes whether or not the labels are injective. So the invertible arrows of Alg(P) between the Tr_S are these bijections, and g : Fam(X₀) → Core(Alg(P)) is monic, as Theorem A′ needs. Hence Core(F(P)^⊗) ≃ Fam(X₀), and over a set S of size n it is X₀ⁿ.
- *Arrows into a tuple* are tuples of trees with disjoint labels, by definition.
- *Inert maps.* For a part S′ of S, the leaves s′ give an arrow (x_s)_S → (x_s)_{S′}. Tr_{S′} → Tr_S is the part of the trees with labels in S′, by recursion on trees. So this arrow is cocartesian. ∎

> **Lemma 7.** Alg(F(P)) ≃ Alg(P), over the families on X₀, by restriction to the trees with one node.

*Proof.* Let ρ : Alg(F(P)) → Alg(P) be the restriction. Write F := F(P).
- *Back.* For Q in Alg(P) put (σQ)(S) := Hom_{Alg(P)}(Tr_S, Q). It is covariant over F^⊗, as F^⊗ is a sub-object of Alg(P)ᵒᵖ, and it is ∏_s Q(x_s). So it is an algebra, natural in Q. The one-node tree of j acts by the operation of j, so ρσ ≡ 1.
- *F⟨S⟩ is σ(Tr_S).* The inclusion F^⊗(S, K) ⊂ Hom(Tr_K, Tr_S) = σ(Tr_S)(K) is natural in S and K. It gives an element of σ(Tr_S)(S), natural in S, and so by Lemma 4 a map F⟨S⟩ → σ(Tr_S), natural in S. At a colour y the left side has the E → S with a tree t of Tr_E(y) with lv(t) ≃ E. The right side is Tr_S(y). A tree with leaves labelled in S is the same as its set of leaves E, with a map to S, and the tree with the labels E, by recursion on trees. So this is an equivalence.
- *Forth and back.* By Lemma 4, Z(S) ≃ Hom(F⟨S⟩, Z). Apply ρ and F⟨S⟩ ≃ σ(Tr_S), ρσ ≡ 1. This gives Z(S) → Hom(Tr_S, ρZ) = (σρZ)(S), natural in S and Z. At one colour x it is the identity of Z(x), and both sides are algebras. So σρ ≡ 1. ∎

*Proof of Theorem 1.* Let N be an operad with h : X₀ → Col(N).
1. *From operations to a map.* Let n = (n_j). For an N-algebra A let U_n A be the family A(h x) with the operations A(n_j). This is a functor U_n : Alg(N) → Alg(P), since the target is a last structure and only the n_j have to be given. Hom(Tr_S, U_n A) ≃ ∏_s A(h x_s) = A(h S), and N⟨h S⟩ represents this. So by Theorem R there is a functor λ_n : Tr_S ↦ N⟨h S⟩, from the free P-algebras to Alg(N), left adjoint to U_n on these objects.
   - λ_n keeps labels: Tr_S → U_n N⟨h S⟩ → Fam(S) is a map of P-algebras with leaf(s) ↦ {s}, so it is lv.
   - So λ_n sends the arrows of F^⊗ to arrows with injective labels. By Lemma 5 this is a functor G_n : F^⊗ → N^⊗ over Fin\_\*. It sends leaves to the generators, so it keeps the inert maps.
   - The one-node tree of j goes to n_j.
2. *From a map to operations.* Let G : F → N be a map of operads that is h on colours, and n_j the image of the one-node tree of j. For an N-algebra A, G\*A is an F-algebra and ρ G\*A ≡ U_n A. By Lemma 7, A(G S) = (G\*A)(S) ≃ Hom(Tr_S, U_n A), natural in S in F^⊗ and in A. N⟨G S⟩ represents the left side and λ_n(Tr_S) the right one. By the uniqueness in Theorem R, N⟨G –⟩ ≡ λ_n on F^⊗. By Lemma 5, G ≡ G_n.
3. Both steps are for n and G over any groupoid of parameters. So they are equivalences of groupoids. ∎

*Over M.* Let N → M be a map of operads, and let the operations of P be given in M. Then F(P) is over M, by Theorem 1. Maps F(P) → N over M are the fibre of ∏_j N(h x_j; h y_j) → ∏_j M(x_j; y_j), so they are the families of n_j over the given operations.

*Parameters.* All of this is for a family of P's over a groupoid. So **P-1 is closed**: F(f̂_J) is an operad over M, as one family over the groupoid of all finite families f̂_J of decorated operations.

*The functor D of Proposition 2* (P-2 of the review) follows from Theorem R too. The lifts of the chain of s, with the given vertices, to an operad N on X₀ over M form a family contravariant in s in S and covariant in N. It is represented by F(s) at each s. So s ↦ F(s) is a functor, and no free operad over M × S is needed.

## 5. The slice

M/X₀ is built as in §1 of the other note: by Theorem A, in the opposite of the category of the operads F(f̂_J) on X₀ over M. An arrow f̂_J → ĝ_I is a map F(ĝ_I) → F(f̂_J) over M that uses each j at most once. By Theorem 1 it is a family of trees t_i with nodes labelled in J and with the composite g_i. The proof of Lemma 6 applies with nodes in place of leaves, except for the objects. There, an invertible arrow is a bijection J ≃ I with trees t_i that use at most the one node. A tree t_i with no node stays without nodes under substitution, so no composite with it is the one-node tree. So each t_i has exactly one node, and a tree with one node is a path f̂ ≡ ĝ. So M/X₀ is an operad whose colours are the f̂ = (y, f, x).

> **Lemma 8.** For J finite let R_J(ĝ) be the groupoid of maps F(ĝ) → F(f̂_J) over M, without a condition on use. R_J is the free algebra (M/X₀)⟨f̂_J⟩ of Lemma 4.

*Proof.* R_J is an algebra of M/X₀: it sends a tuple to a product, by Theorem 1. The identity of F(f̂_J) is an element of R_J(f̂_J), natural in J, and gives a map (M/X₀)⟨f̂_J⟩ → R_J. At ĝ the left side is a set u : E → J with a tree of composite g, whose nodes are labelled by E, each used once. The right side is a tree of composite g with nodes labelled in J. As for leaves, these are the same. ∎

*Proof of Theorem 2.*
- **Φ, from operads to algebras.** For an operad N on X₀ over M let Φ(N)(f̂_J) be the groupoid of maps F(f̂_J) → N over M, on X₀. It is covariant over M/X₀, and it is ∏_j N(f̂_j) by Theorem 1. So it is an algebra, natural in N.
- **Ψ, from algebras to operads.** For an algebra Y let Z := Y ∘ D, over the chains of M with decorated vertices. By steps 1 to 3 of Proposition 2 there, which do not use its hypothesis, Z is a Segal family with Z₀ the groupoid of the (m, x). By Theorem B it is the nerve, with these vertices, of a category Ψ(Y) over M^⊗. Its arrows from x to x′ over a : m → m′ are ∏_j Y(x′_j, a_j, x). It is an operad on X₀:
  - arrows into a tuple are tuples of arrows, by the formula;
  - the identities of the x′_j are a lift of an inert map a : m → m′. Here the identity in Y(x, 1, x) is the image of Y(∅) = ⊤ along the arrow ∅ → (x, 1, x) given by the tree with no node. It is cocartesian, since for b : m′ → m″ the components of b ∘ a are those of b, with the same decorations. On elements: the composite is Y of the tree b_k over the identity nodes, applied to the identities, and that tree precomposed with the nodeless arrows is the one-node tree b_k, so by functoriality of Y the composite is the given element over b;
  - every object is merely some (m, x), so the part over ⟨n⟩ is the n-th power of the part over ⟨1⟩.

  Ψ is a functor, since the realisation is one.
- **ΨΦ ≡ 1.** Φ(N)(D s) is the groupoid of maps F(s) → N over M, and D was defined by the property that these are the lifts of the chain s to N with the given vertices. So Φ(N) ∘ D is the nerve of N with the vertices X₀, naturally in s. By Theorem B, Ψ(Φ(N)) ≃ N, over M and naturally in N.
- **ΦΨ ≡ 1.** By Lemmas 4 and 8, Y(f̂_J) ≃ Hom(R_J, Y). R_J is Φ(F(f̂_J)), so Ψ(R_J) ≃ F(f̂_J), naturally in J. So Ψ on arrows gives
  ```
  Y(f̂_J)  ≃  Hom(R_J, Y)  →  Hom_M(F(f̂_J), Ψ(Y))  =  Φ(Ψ(Y))(f̂_J),
  ```
  natural in f̂_J in M/X₀. Both sides are algebras, so it is enough to look at one f̂. An element z of Y(f̂) goes to the map that sends the node f̂ of F(f̂) to the value of R(f̂) → Y at the identity, and that is z. Maps F(f̂) → Ψ(Y) are the elements of Ψ(Y)(f̂) = Y(f̂). So the arrow is the identity of Y(f̂). ∎

*Proof of Corollary 3.* An M-algebra A on X₀ is a covariant family over M^⊗. Its total category is an operad on X₀ over M, in which every (f, x) has exactly one lift. So Φ(A) satisfies the condition. If Y satisfies it, Ψ(Y) → M^⊗ is a covariant family with the fibres X₀, by steps 4 and 5 of Proposition 2. The two passages are those of Theorem 2, so they are inverse. ∎

## 6. The converse for opetopic types

An opetopic type over M is a tower: M₀ = M, families X_n over the colours of M_n, and M_{n+1} = M_n/X_n (P-3 of the review).

**From an algebra to a tower.** Let A be an M-algebra on X₀. Put A₀ := A, A_{n+1} := Φ(A_n), and let X_{n+1} be the family of A_{n+1}. By Corollary 3, A_{n+1} is an algebra of M_{n+1} = M_n/X_n with the condition, so the tower is fibrant. For a category C with objects X₀ → Core(C), start with M = Id, the operad C on X₀, and A₁ := Φ(C). Then X₁(x, y) is Hom_C(x, y), and the tower is fibrant from X₁ on.

> **Theorem 9.** Suppose X₀ is k-truncated, or for categories that the homs are.
> 1. The algebra that Theorem 4 of `opetopic-types-in-the-kernel.md` makes from the tower of A is A.
> 2. The tower of the algebra that it makes from a fibrant X is X.

*Proof.* That theorem starts with the only algebra on the contractible family X_{k+2}, and goes down by Ψ.
1. A_{k+2} is an algebra on a contractible family, so it is that one. Going down gives Ψ(A_{n+1}) = Ψ(Φ(A_n)) ≡ A_n.
2. Let A_n := Ψ(A_{n+1}) be the algebras made from X. Then Φ(A_n) ≡ A_{n+1}, with the family X_{n+1}. So the tower of A₀ has the X_n and M_n of X, for n ≤ k + 2. Above that all families are contractible, in both. ∎

*What this is a statement about.* For each external n the first n levels of the tower of A are built by using §5 n times. **For n a variable (T-1),** the levels should be one object over ℕ, and I have not built it: this is a recursion whose values are operads. So in part 1 the tower of A, with its algebras A_n and Φ(A_n) ≡ A_{n+1} as families over ℕ, is a hypothesis if k is a variable. Part 2 needs no such thing, since X gives the tower. For each numeral k both parts are without it.

*T-1 is done for categories* in [`opetopic-tower-of-a-category.md`](opetopic-tower-of-a-category.md), unread: the nerve of each A_n is the nerve of C pulled back along a map from a fixed category of finite trees to Δ. So for categories k can be a variable in both parts.

## 7. What is left

| Item | State | Owner |
|---|---|---|
| T-1: the tower of an algebra as one object over ℕ | done for categories (`opetopic-tower-of-a-category.md`, unread). Open for algebras of other operads, low priority | "Check the strict inner interchange proof" |
| Homs that are not truncated, from the tower to the algebra | done for categories (`opetopic-types-without-truncation.md`, unread) | the same |

## 8. Read

Read on 2026-12-23 (`reviews/free-operads-and-slices-check-2026-12-23.md`). Lemma 4 step 3, Lemma 5, the naturality in Lemma 7, that Ψ(Y) is an operad, and ΦΨ ≡ 1 all hold, with F-1 to F-3 written in above.
