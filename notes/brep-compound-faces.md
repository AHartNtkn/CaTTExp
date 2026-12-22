# BREP cone transport at generators with compound faces (ledger S52(b2′))

*Thread "Encode BREP at general diagrams and its inverse laws", 2026-12-22. Builds on `r222-full-kernel.md` §3.5 and its independent check `reviews/brep-transport-2026-12-22.md` (cited below as "the review"). Orientations follow `specified-cones.md` §2: p_f : p_y ⇒ p_x ; f and f̃ : f⁰ ; ỹ ⇒ x̃ ; f¹.*

**Level.** This note is a sketch. The steps are named and checked for consistency, but not written out. The new coherence input, Lemma J, has a paper proof for every n and a finite test for n ≤ 4. Nothing here is formalized. An independent check is requested.

## 0. Summary

| Claim | Status |
|---|---|
| Lemma J: J_n(Q), the n-transfor cone shape on a pasting context Q glued to the forward cylinder on Q, is strong Steiner for every Q and n | proved for every n, as a subcomplex of a collapsed join (§2). Tested on all Q with ≤ 7 edges and n ≤ 4 (`tools/researcher-checks/brep-compound-faces-2026-12-22/jq_steiner.py`) |
| Lemma N: transport commutes with the cone operations P(coh) up to an `inv` comparison ν_s, at every term s of Θ | sketch (§3), from Lemma J and RC |
| (Nᴸ_inv), i.e. transport along an `inv` cylinder is essentially bijective, for **every finite context Θ**, compound faces included | sketch (§4): the review's steps 2–4, with ν as extra `inv` whiskers |
| Proposition 3.5 (c := Λ(T π_θ) is `inv`) for every finite Θ | follows as in the review §4 |

This closes the part of S52(b2′) that the review §3 left open ("generators with compound faces need T on composite cones, which is naturality of the operations P(coh)"). Two items stay open, and neither is new here: invariance of T under `inv` modifications of cylinders on diagrams of dimension ≥ 2, and changes of the bound context Δ (the review §5, §6). Both are owned by "Settle what the surface may identify".

## 1. Where compound faces enter

**Setting.** Θ is a finite context whose generators may have compound faces, that is, coherence terms. A cone q over a diagram θ : Θ → 𝒞 with apex c has a component q_x for each variable x. It is extended to every term s of Θ by spec §5.4.2:
- P_q(x) := q_x;
- P_q(coh_{Q,B}[γ]) := Π(Q, B)[Cone(γ)].

An `inv` cylinder C from θ to θ′ has a component x̃ at each variable. It extends to terms by the decorated heads, Cyl(coh_{Q,B}[γ]) := H_{Q,B}[Cyl(γ)] (spec §5.4.3, `unified-engine.md` §5.3). Both extensions commute with substitution.

**The disk formula.** The review's step 1 gives, for each k and n, a term T_k over J_n(D^k) with prescribed faces. Examples are T(p)_x = p_x ; x̃ and T(p)_f = (p_f ◁ ỹ) ; (p_x ▷ f̃). Let h : s ⇒ t be a generator of Θ of dimension k. Its classifying map extends to a substitution χ̂_h : J_n(D^k) → J_n(Θ). The extension sends:
- each disk variable z to χ_h(z);
- p_z to P_q(χ_h z);
- z̃ to Cyl(χ_h z);
- z¹ to θ′(χ_h z).

For each term u of Θ, write T̂(u) for this transport formula evaluated at u. When u is a variable, T̂(u) is the transported component, so T̂(u) = T(q)_u.

**The gap.** χ̂_h(T_k) is a cell whose faces are T̂(s) and T̂(t). A cone over θ′ needs, at h, a cell whose faces are P_{Tq}(s) and P_{Tq}(t). These are Π applied to the transported components. When s and t are variables, the two kinds of face coincide, and the review's argument goes through. When they are compound, a comparison is needed. That comparison is Lemma N.

## 2. Lemma J: the comparison context is strong Steiner

Let Q be a pasting context. **J_n(Q)** glues the n-transfor cone shape Tr_n(Q; c) to the forward cylinder on Q along end 0. Its basis has five kinds of element:
- x⁰ and x¹ for each variable x of Q;
- x̃ in dimension |x| + 1, with d x̃ = x¹ − x⁰ − (dx)~;
- the apex c;
- e ⊗ p_x in dimension |e| + |x| + 1, for each cell e of Dⁿ.

The cone part has d p_x = x⁰ − p(dx), and d p_x = x⁰ − c at vertices. This is the join (spec §5.4.1). The transfor part is Dⁿ ⊗ Cone(Q; c), with Dⁿ ⊗ (c ⊔ Q⁰) collapsed onto c ⊔ Q⁰. This matches the relative cylinder of `tools/partial_cylinder_steiner.py`, iterated, with the transfor index first (spec §5.4.3). With Q = D^k, J_n(Q) is the review's J_n(k).

**Lemma J.** J_n(Q) is strong Steiner, that is, strongly loop-free and unital.

*Proof at n = 0.* The forward cylinder on Q is D¹ ⊗ Q: its formula d([01] ⊗ x) = 1 ⊗ x − 0 ⊗ x − [01] ⊗ dx is the one above. The join c ⋆ (D¹ ⊗ Q) is strong Steiner, since tensors and joins of strong Steiner complexes are strong Steiner (Steiner; Ara–Maltsiniotis, *Joint et tranches*, Cor. 6.21). Its basis is:
- c;
- the elements of D¹ ⊗ Q;
- c ⋆ b, with d(c ⋆ b) = b − c ⋆ db, for every element b of D¹ ⊗ Q.

J_0(Q) is the part spanned by c, D¹ ⊗ Q and the c ⋆ (0 ⊗ x). That span is closed under d, so it is a subcomplex. Strong loop-freeness restricts to any sub-basis. The atoms of an element are computed from d alone, and d stays inside the subcomplex, so unitality also passes to it. ∎

*Every n.* The transfor part is a collapsed join: Tr_n(Q; c) = (Dⁿ ⋆ Q)/Dⁿ, the join of Dⁿ with Q, with Dⁿ collapsed onto the point c. Here e ⊗ p_x is e ⋆ x. The join differential d(e ⋆ b) = de ⋆ b + (−1)^{|e|+1} e ⋆ db (with e ⋆ ∅ = e, ∅ ⋆ b = b and d(vertex) = ∅) becomes the formula above once Dⁿ's positive-dimensional cells are sent to 0 and its two vertices to c. So J_n(Q) is the subcomplex of (Dⁿ ⋆ (D¹ ⊗ Q))/Dⁿ spanned by c, D¹ ⊗ Q and the e ⋆ (0 ⊗ x). As at n = 0, that span is closed under d. It remains to show that the collapse of a strong Steiner join K ⋆ L along K is strong Steiner.
- *Loop-free.* The collapse only deletes terms of differentials and renames K's vertices to c. In every differential c occurs with a negative sign: d(v ⋆ x) = x − c for K-vertices v and L-vertices x, and the positive-dimensional cells of K are gone. So c has no incoming edge in the relation a ≺ b ⇔ a ∈ (db)⁻ or b ∈ (da)⁺, and no loop passes through it. Every other edge is an edge of K ⋆ L, which is strongly loop-free.
- *Unital.* The collapse map π sends basis elements of degree ≥ 1 to distinct basis elements or to 0, so π(z^±) = π(z)^± in degree ≥ 1. The tables of an element are therefore the images of its tables in K ⋆ L. In degree 0, π is a chain map and the degree-1 rows of a table are chains from one vertex to one vertex, so their boundary images are v − c or w − v′. Each 0-row is a single vertex.

`jq_steiner.py` checks this identification of the transfor part with the collapsed join, and checks Lemma J directly, on every Batanin tree with at most 7 edges and every n ≤ 4, which is 3130 complexes. The direct check covers dd = 0, strong loop-freeness and unitality, and a control complex containing a loop is rejected. Q = D^k is among the trees, so J_n(k) of the review is strong Steiner as a whole, and not only homwise.

**Consequence.** J_n(Q) is a finite strong-Steiner context. So RC (spec §5.1) applies: two parallel terms over J_n(Q) with the same strict image are joined by an invertible coherence K(T, T′) (Benjamin–Markakis–Sarti).

## 3. Lemma N: transport is natural in P(coh)

**Lemma N.** For every term s of Θ there is an `inv` cell ν_s from T̂(s) to P_{Tq}(s). Its faces are those of a 1-transfor component, built from the ν's of the faces of s. At a variable, ν_x = id.

*Proof sketch*, by induction on s: first on its dimension, then on its size.

**(a) The generic comparison, over J_n(Q).** Take s = coh_{Q,B}[γ], and let c₀ = coh_{Q,B}[id] be the generic coherence over Q. The generators of Q have variable faces, so the transport T_Q of the review is defined over Q, at every generator, as χ̂ of the disk formula. Two terms of J_n(Q) need comparing:
- L₀ = T̂_Q(c₀), the transport formula at c₀;
- R₀ = Π(Q, B)[T_Q(p)], the cone operation applied to the transported generic cone.

The faces of c₀ are lower terms over Q. By induction they carry generic comparisons ν⁰. Whiskering L₀ by ν⁰ at its faces makes it parallel to R₀.

*Same strict image.* In F(J_n(Q)) every operation involved is strictly functorial in the strict image π(c₀): the join c ⋆ −, the cylinder, and the transport, which is the strict functor of the cylinder glued to the cone. At chain level, both sides have top chain p(π c₀) + π(c₀)~. The disk formula has top chain p_h + h̃, and Π is linear in its arguments' top chains. Their lower rows agree by induction on the faces. Strong Steiner cells are determined by their tableaux, so the two strict images are equal.

So RC gives an invertible coherence ν⁰_{Q,B} between them.

**(b) Substitution along γ.** Extend γ to γ̂ : J_n(Q) → J_n(Θ) in the same way as χ̂_h in §1:
- q ↦ γ(q);
- p_q ↦ P_q(γ q);
- q̃ ↦ Cyl(γ q);
- q¹ ↦ θ′(γ q).

γ̂ is well typed because P and Cyl commute with substitution.
- γ̂(L₀) = T̂(s), since T̂ is given by terms.
- γ̂(R₀) = Π(Q, B)[x ↦ T̂(γ x)].
- P_{Tq}(s) = Π(Q, B)[x ↦ P_{Tq}(γ x)].

The last two are Π applied to two cones over Q, and the cells ν_{γ(x)} join those cones. The γ(x) are proper subterms of s, so the induction hypothesis supplies the ν_{γ(x)}. Their faces are transfor-shaped and Q has variable faces, so together they form a 1-transfor ν∘γ between the two cones over Q. The transfor version of the cone operation, Π⁽¹⁾(Q, B) over Tr_1(Q; c) (spec §5.4.3), gives a cell Π⁽¹⁾(Q, B)[ν∘γ] from γ̂(R₀) to P_{Tq}(s).

*It is `inv`.* Its strict image in the free model of Tr_1(Q; c) is a composite of whiskered top generators. Every top generator of that degree is a transfor component ν_{γ(x)} with x of top dimension in Q: dim Q ≤ dim B, and no other element of Tr_1(Q; c) reaches that degree. Each ν_{γ(x)} is `inv`, so the composite is invertible. This is U1 (`unified-engine.md`), and in rule form (COH-inv) with (INV-fac).

**(c) Composite.** Put ν_s := γ̂(ν⁰_{Q,B}) followed by Π⁽¹⁾(Q, B)[ν∘γ]. This is a vertical composite of two `inv` transfor components. The composite exists, and matches the faces, by coherence on two stacked transfor shapes, as in the review §5 item 1 with [0,3] for [0,2]. ∎

**Independence of choices.** ν⁰_{Q,B} is chosen once for each head (Q, B), and every ν_s is a substitution instance of these choices. So ν is stable under substitution in Θ, in the same way as the decorated heads. Different choices are joined by `inv` cells, by RC on J_n(Q) one level up.

## 4. Transport for every finite Θ

Define T(q)_h for a generator h : s ⇒ t as χ̂_h(T_k), whiskered at its faces by ν_s and ν_t. Its faces are then P_{Tq}(s) and P_{Tq}(t), so T(q) is a cone over θ′. The review's steps 2–4 now go through with one change each.

- **Step 2, one component.** The whiskers around p_h ◁ h̃ are those of the review, which are `inv` by (INV-fac), together with the ν's, which are `inv` by Lemma N. So T on the hom of possible q_h is still − ◁ ỹ followed by whiskering with `inv` cells. It is essentially bijective by Lemma G and FHM 3.2.7, 3.2.14.
- **Step 3, changing faces.** Let e be an `inv` (n+1)-transfor between cones. In its component e_h, the unknown component is whiskered by the values of e at the faces of h. When those faces are compound, these values are the extensions P⁽ⁿ⁺¹⁾_e(s) = Π⁽ⁿ⁺¹⁾(Q, B)[e∘γ]. By the same top-generator argument as in §3(b), they are `inv` whenever the components of e are. So FHM 3.2.14 still solves for the unknown component.
- **Step 4, induction.** The induction is over the cells of Θ in order of dimension, with T a map of towers of isofibrations, and needs no further change. Injectivity follows from the same argument at level n + 1, which uses Lemma J at n + 1.

So (Nᴸ_inv) holds at sketch level for every finite Θ, with no restriction on faces. Proposition 3.5 follows by the review §4. Put c := Λ(T π_θ). Then β gives P_{θ′}(c ∘ −) ~ T ∘ P_θ. T and both P are essentially bijective on every hom, so c is `inv`. With a nonempty bound context Δ, the same argument runs in Γ, Δ.

## 5. Open items

| Item | Owner |
|---|---|
| Independent check of §§2–4 | requested via the coordinator |
| T_C ~ T_{C′} for an `inv` modification of cylinders on diagrams of dimension ≥ 2, and the higher forms | "Settle what the surface may identify" (the review §5) |
| Changes of the bound context Δ | same thread |
| Agda: `BrepCoh`'s cone comparisons at Θ of dimension ≥ 2. This needs P on composite faces, `ConeT` beyond its current boundaries (B19), and ν as a term | this thread (S52(b2′) formal side) |
