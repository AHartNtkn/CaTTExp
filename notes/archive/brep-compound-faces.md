# BREP cone transport at generators with compound faces (ledger S52(b2′))

*Thread "Encode BREP at general diagrams and its inverse laws", 2026-12-22. Builds on `r222-full-kernel.md` §3.5 and its independent check `archive/reviews/brep-transport-2026-12-22.md` (cited below as "the review"). Orientations follow `specified-cones.md` §2: p_f : p_y ⇒ p_x ; f and f̃ : f⁰ ; ỹ ⇒ x̃ ; f¹.*

**Level.** This note is a sketch. The steps are named and checked for consistency, but not written out. Nothing here is formalized.

**Checked 2026-12-22 (`reviews/brep-compound-faces-2026-12-22.md`, second reading `archive/reviews/brep-compound-faces-second-reading-2026-12-22.md`), repaired here.** The conclusions hold. Lemma J holds, and so does its hom version, which is what the Gray kernel needs (Theorem HSS, not RC). Step (a) of the first proof of Lemma N was **false**. It claimed that L₀ and R₀ have the same image, and over the Gray kernel they differ by interchangers of cone cells with cylinder cells. §3 now gives the repaired proof, through the contraction of the `inv` cylinder (review §4). The second reading confirms the review's §§4–5 at sketch level, for every finite Θ and every depth, and its precisions R1–R4 are included in §3. Relative coherence is used only over the pasting contexts of the heads of compound faces.

## 0. Summary

| Claim | Status |
|---|---|
| Lemma J: J_n(Q), the n-transfor cone shape on a pasting context Q glued to the forward cylinder on Q, is strong Steiner for every Q and n, and so is every hom of it | proved for every n (§2, and review §2 for the homs). Tested on all Q with ≤ 7 edges and n ≤ 4 (`tools/researcher-checks/brep-compound-faces-2026-12-22/jq_steiner.py`; homs: `tools/researcher-checks/brep-compound-faces-check-2026-12-22/gray_homs.py`) |
| Lemma N: transport commutes with the cone operations P(coh) up to an `inv` comparison ν_s, at every term s of Θ | sketch (§3), through the retraction of the `inv` cylinder (review §4). The first proof, by equal images, was wrong |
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

**Consequence, corrected.** Over the Gray kernel, a strong Steiner strict complex is not enough for coherence. What Theorem HSS needs is that every hom of J_n(Q) is strong Steiner. The review §2 proves this for every n: every word out of c contains exactly one p letter, so those homs are Dⁿ ⊗ (the hom at n = 0), and the hom at n = 0 has an explicit total order. So FULL and ELid hold on J_n(Q). The first version of this paragraph applied RC here instead, which is the wrong tool.

## 3. Lemma N: transport is natural in P(coh)

**Lemma N.** For every term s of Θ there is an `inv` cell ν_s from T̂(s) to P_{Tq}(s). Its faces are those of a 1-transfor component, built from the ν's of the faces of s. At a variable, ν_x = id.

**Why equal images fail.** The first version of this proof compared, over J_n(Q), the transport formula L₀ = T̂_Q(c₀) at the generic coherence c₀ = coh_{Q,B}[id] with R₀ = Π(Q, B)[T_Q(p)], and joined them by coherence, claiming they have the same image. Over the Gray kernel they do not. Take Q = (f : x → y, g : y → z) and c₀ = f ∗ g. In the hom c → z¹ the two sides are:
- L₀ = p_g z̃ + p_f g z̃ + p_x f g̃ + p_x f̃ g¹;
- R₀ = p_g z̃ + p_y g̃ + p_f ỹ g¹ + p_x f̃ g¹.

They differ by the two sides of the Gray square of p_f with g̃. In general L − R = dN − Nd, where every term of N contains a cylinder cell (review §3). So ν_s is a composite of interchangers of cone cells with cylinder cells. Each of these is `inv`, because the cylinder is, but in higher dimensions ν_s is not one directed coherence, and it needs inverses. The square above is the smallest case where ν is not trivial.

*Proof sketch (review §4).* Let J = J(Θ) be the cone on Θ glued at end 0 to the **`inv`** cylinder.
1. *The cylinder contracts.* Add the pairs (h¹, h̃) in order of dimension. In the face of h̃ that contains h¹, the other factors are `inv`. At a compound face e that factor is Cyl(e), a composite of whiskered cylinder cells and of interchangers of cylinder cells with directed cells of Θ. It is `inv` by two kernel facts: whiskering preserves `inv`, and an interchanger with an `inv` factor is `inv` (the kernel rule recorded in `LemmaGLevel1`'s Scope). So each pair is added by a deformation retract (`brep-modification-2026-12-22.md` §3), and the inclusion of the cone context into J is a weak equivalence of free algebras, with a retraction r.
   - r sends h¹ to h and the cylinder to reflexivities.
   - At a compound face s = head[σ], r(Cyl(s)) is a decorated head on reflexivities. ELid over the pasting context Q_s of that head gives an `inv` cell κ_s from it to the identity.
   - r(h̃) itself is not a coherence, because {Q_s, Q_t, h} is in general not a pasting context. It is the composite of κ_s and κ_t, whiskered with h, and unitors.

   No coherence over Θ, over Cone(Θ; c), over a stack of cylinders, or over any context containing h is used.
2. *The comparison.* Two comparisons are needed.
   - P_{Tq}(s) goes to P_q(s) under r, up to `inv` cells. This is the transfor ω of review §4 step 2.
   - r T̂(s) is joined to P_q(s). This is the comparison that the first proof got wrong, so it has to be made in the right place. T̂(s) is the head's transport formula substituted along σ : Q_s → Θ. After r the cylinder cells are reflexivities, so the discrepancy N above consists of interchangers with identities, which have identity Gray image. So r T̂(s) and P(s) have equal image over Cone(Q_s; c). That shape is homwise strong Steiner by Lemma J, so ELid there gives an `inv` comparison, which is then substituted along σ.

   r is a weak equivalence, so it is essentially injective. So an `inv` cell ν_s joins T̂(s) and P_{Tq}(s), compatibly with the ν's of the faces of s. At a variable, ν_x = id. ∎

*Model-structure inputs.* Step 4 of §4 and the composites of cylinders use the following facts in place of ELid on J (second reading R4, `archive/reviews/brep-compound-faces-second-reading-2026-12-22.md`). They come from the transferred model structure of `unified-engine.md` §5, in which all algebras are fibrant because fibrations are created by α_C*.
- Free algebras are cofibrant.
- A weak equivalence between cofibrant algebras under A(Cyl) induces an equivalence of relative mapping spaces into a fibrant X.
- Postcomposition with a weak equivalence of fibrant algebras is an equivalence of mapping spaces from a cofibrant source.

The second reading (R5) also checks that the argument covers every depth, that is, modifications and all their higher forms, for every finite Θ.

The cell ν_s exists for every term s, and it is `inv`. So the definition of T in §4, the disk formula whiskered by ν, is correct. The review §4 also builds T directly through r, with its faces right from the start. That construction may use the inverse data of the cylinder. The form used here keeps the disk formula, which uses the cylinder forward only, and puts all the inverses into ν. That is the form to formalize.

## 4. Transport for every finite Θ

Define T(q)_h for a generator h : s ⇒ t as χ̂_h(T_k), whiskered at its faces by ν_s and ν_t. Its faces are then P_{Tq}(s) and P_{Tq}(t), so T(q) is a cone over θ′. The review's steps 2–4 now go through with one change each.

- **Step 2, one component.** The whiskers around p_h ◁ h̃ are those of the review, which are `inv` by (INV-fac), together with the ν's, which are `inv` by Lemma N. So T on the hom of possible q_h is still − ◁ ỹ followed by whiskering with `inv` cells. It is essentially bijective by Lemma G and FHM 3.2.7, 3.2.14.
- **Step 3, changing faces.** Let e be an `inv` (n+1)-transfor between cones. In its component e_h, the unknown component is whiskered by the values of e at the faces of h. When those faces are compound, these values are the extensions P⁽ⁿ⁺¹⁾_e(s) = Π⁽ⁿ⁺¹⁾(Q, B)[e∘γ]. They are `inv` whenever the components of e are. In the free model of Tr_{n+1}(Q; c), the image of Π⁽ⁿ⁺¹⁾(Q, B) is a composite of whiskered top generators, and every generator of that degree is a component of e at a top cell of Q, since dim Q ≤ dim B. This is U1 (`unified-engine.md`), and in rule form (COH-inv) with (INV-fac). So FHM 3.2.14 still solves for the unknown component.
- **Step 4, induction.** The induction is over the cells of Θ in order of dimension, with T a map of towers of isofibrations, and needs no further change. Injectivity follows from the same argument at level n + 1, which uses Lemma J at n + 1.

So (Nᴸ_inv) holds at sketch level for every finite Θ, with no restriction on faces. Proposition 3.5 follows by the review §4. Put c := Λ(T π_θ). Then β gives P_{θ′}(c ∘ −) ~ T ∘ P_θ. T and both P are essentially bijective on every hom, so c is `inv`. With a nonempty bound context Δ, the same argument runs in Γ, Δ.

## 5. Open items

| Item | Owner |
|---|---|
| T_C ~ T_{C′} for an `inv` modification of cylinders on diagrams of dimension ≥ 2, and the higher forms | "Settle what the surface may identify" (the review §5) |
| Changes of the bound context Δ | same thread |
| Agda: `BrepCoh`'s cone comparisons at Θ of dimension ≥ 2. This needs P on composite faces, `ConeT` beyond its current boundaries (B19), and ν as a term. The core of the smallest ν is done: `Binder/BrepNuSquare` checks the interchanger of p_f with g̃ in J(Q), with Q = (f, g), using the certified Gray checker. It shows the cell is `inv` once g̃ is. The full L₀ ⇒ R₀ with whiskers and associators is still open | this thread (S52(b2′) formal side) |
