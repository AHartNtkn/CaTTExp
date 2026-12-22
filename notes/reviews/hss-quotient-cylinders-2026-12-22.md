# Quotients of Gray cylinders, marked transversals, and (G) for Desc^μ

*2026-12-22, ledger S66(c), thread "Verify coherence for homwise Steiner diagrams", at the coordinator's request. Subject: the last open step of `conservativity-reduction.md` §11 (step 7, second attempt), and (HSS^μ) of `reviews/shape-unifier-reduction-check-2026-12-22.md` §4 (PR 2315). Argument level, by hand, with one script. Not read by anyone else.*

## 0. Verdict

1. **"Any quotient" is false.** Collapsing cells of a Gray cylinder can produce a scalar 1 ⇒ 1, where coherence fails (§1).
2. **The quotients in the reduction are not of that kind.** A collapse of index cells collapses the whole prism over them, so the shape is the cylinder over R/π. If R/π is pasting, the unmarked cylinder meets the hypotheses of Theorem HSS, by the existing check.
3. **For the marked transversals there is a stronger statement, over every finite index** (Theorem P, §3): the hom of the marked cylinder from (x, 0) to (y, 1) is the hom from x to y of the index itself. It needs no pasting scheme, no unifier and no acyclicity. Over a pasting index it gives (HSS^μ).
4. **So the unifier route is not needed for Desc^μ.** Setting every transversal to an identity moves each mixed loop to a loop of word conversions in the index, which follow-up §3.1 makes null (§4). This covers chains of steps, non-pasting quotients and the scalar case, so it replaces (Cut) and items 1–4 of PR 2315 §5.
5. **It rests on four things that are not yet settled** (§5). The main one is (T): the datum E_v is a map out of a pullback, and the argument is about cells of a cylinder. At index dimension 1 the two agree. In higher dimension (T) holds in the models (§5.1), but the theorem needs a cell in the kernel. §5.2 gives a route to that cell.

## 1. Arbitrary quotients fail

Take Q = D¹. The square Q ⊗ D¹ has edges f₀, f₁, e_x, e_y and a 2-cell s : e_x ; f₁ ⇒ f₀ ; e_y. The script of §6 lists all 16 sets of edges to collapse.

| Collapsed | Result |
|---|---|
| nothing, any one edge, or {f₀, f₁}, {e_x, e_y}, {f₀, e_x}, {f₁, e_y} | the endpoint graph stays acyclic |
| {f₀, e_y}, {f₁, e_x}, or any three edges | a loop edge; Theorem HSS does not apply. I have not decided whether coherence itself fails |
| all four edges | s : 1 ⇒ 1. **Coherence fails**: this is the scalar context, where the self-braiding ℓ has identity strict image and is not joined to an identity |

So a positive statement must say which cells are collapsed. The two natural ones are:
- *index cells*, in both copies and together with their prisms. The result is the cylinder over the smaller index;
- *one whole end*. This gives the cone.

## 2. The reduction as stated

I agree with PR 2315, which was written at the same time. In addition:

- **More marks than b_v.** E_f is a map *over* γ(f), so the shape contains an `inv` cell Φ_f : E_f ; p_y ≅ p_x ; γ(f), and likewise Φ_v at every v. These are the transversals of the cylinder. Their marks cannot be removed as the b_v can, since p is not invertible. So Theorem HSS for the unmarked R ⊗ D¹ is not the right target even at μ = ∅.
- **The b_v can be removed.** (E_v, b_v) with b_v : E_v|_{∂B_v} ≅ E_{∂v} is equivalent to an E_v with boundary E_{∂v}. So "the boundary identification" adds no condition. This is the argument of PR 2315 §4, and I agree with it.
- **The marks on κ_v only help.** Neither p_κ nor q uses a destructor of κ_v or the lift data of a fibration. If the two are joined in the shape without those marks and data, they are joined after adding them, by weakening. So μ plays no part, and the failure of discrete cores at μ ≠ ∅ does no harm.

## 3. Theorem P

**Notation.** Γ is any finite pure two-tier L-context, and A_Γ its raw algebra. **S(Γ)** is Γ ⊗ D¹ with Φ_v := v ⊗ e marked `inv` for every v of dimension ≥ 1. The 1-cells p_x := x ⊗ e are not marked. A_{S(Γ)} is its free algebra, with inverses adjoined at the marked cells. D¹ is the walking arrow, so A_Γ × D¹ has the hom A_Γ(x, y) from (x, i) to (y, j) if i ≤ j, and the empty hom otherwise.

> **Theorem P [argued].** For every finite Γ, the map A_{S(Γ)} → A_Γ × D¹ that sends every Φ_v to an identity is a weak equivalence. So
>
> - A_{S(Γ)}((x, 0), (y, 1)) ≃ A_Γ(x, y),
> - and this equivalence is given by r : S(Γ) → Γ with r(v₀) = r(v₁) = v, r(p_x) = 1_x and r(Φ_v) the unit coherence.

*Proof.*
1. *Cells.* A marked map S(Dᵏ) → B is two k-cells of B and an invertible square between them in every dimension. For k ≥ 1 with endpoints (x, y) and (x′, y′), this is a map from Dᵏ⁻¹ to the homotopy pullback of B(x, y) → B(x, y′) ← B(x′, y′), because the tensor of Dᵏ⁻¹ with an interval whose positive cells are all inverted is a cylinder object for Dᵏ⁻¹. That homotopy pullback is the hom of the category of arrows and invertible squares of B. So S(Dᵏ) and Dᵏ × D¹ corepresent the same functor.
2. *Attaching.* S(–) sends the attachment of v along ∂v to a pushout along S(∂Dᵏ) → S(Dᵏ), for any attaching terms, since the cylinder is functorial in substitutions. The functor – × D¹ preserves the corresponding homotopy pushouts, because it is left adjoint to B ↦ (arrows and invertible squares of B). That uses only pullbacks of homs, so it makes sense when homs compose by the Gray tensor.
3. *Induction* over the variables of Γ gives the equivalence. The formula for r is read off from the projection to A_Γ. ∎

No step uses acyclic endpoints, loop-freeness, atom tables or variable boundaries. The index may contain loops and scalars.

**Version with γ.** Let Δ be the context in which γ : Γ → Δ lives, and let W be S(Γ) glued to Δ along the end 1 by γ. The same argument gives W((x, 0), z) ≃ A_Δ(γ(x), z) for z in Δ, and W((x, 0), (y, 0)) ≃ A_Γ(x, y). The first equivalence is r with E_x ↦ γ(x), E_v ↦ γ(v) and p ↦ 1.

**Direct proof over a pasting index.** For R = ΣΘ₁ ∨ … ∨ ΣΘ_m this can be checked from Theorem HSS, without step 2.
- Let L be the hom of R ⊗ D¹ from (a₀, 0) to (a_m, 1), and T := T₁ ⊗ … ⊗ T_m the hom of R. By HSS the raw hom is νL.
- L is covered by face-closed pieces C₁, …, C_m. C_i is T with its i-th factor replaced by T_i ⊗ I. C_i ∩ C_{i+1} is the copy A_i ≅ T of words through e_i, and non-adjacent pieces are disjoint. By Lemma G, νL is the homotopy colimit of the chain.
- Every word outside the A_i has exactly one letter θ ⊗ e, so it is inverted. Inverting those cells turns each C_i into T, and the chain contracts to νT.
- **νT is a polygraph on a strong Steiner complex, so its invertible cells are identities.** So any two parallel invertible comparisons in this hom are joined, in every dimension.

> **Corollary (HSS^μ).** For pasting R′ and any μ, two parallel comparisons between values of Shape(R′) that use no destructor of a κ_v are joined, in every dimension. Inverses of the transversals are allowed. (The restriction on κ_v is needed: with destructors of two parallel marked cells, scalars appear, `shape-unifier-reduction-second-reading-2026-12-22.md` §4.) *Proof.* They live in the shape without the κ-marks, where the hom is νT for the transversal parts and the hom of R′ for the parts at end 0. Then weaken (§2).

## 4. (G) for the cylinder shape, over every index

Let λ be a mixed loop: out along the shape's actions p_κ for a chain of index steps from w to w′, and back by a word conversion q from P(w′) to P(w).

1. **At end 0**, the parts E_w are words in Γ. The loop there consists of conversions of words of Γ, so it is null by follow-up §3.1.
2. **At the transversals**, λ is an invertible loop at P(w) in W((x, 0), γ(y)). By Theorem P it is null exactly when r(λ) is null in Δ.
3. **r(p_κ).** Under r, P(w) becomes a cell X_w : w ; 1 → 1 ; w. Over the scheme of w, all homs are coherent, so there is one trivialisation u_w of X_w, that is, a cell from X_w to the comparison given by unit laws. By naturality in the cylinder κ, r(p_κ) is κ conjugated by u_w and u_{w′}. For a generic κ this is an ind term: both sides agree at κ = 1.
4. **r(q) (Lemma F).** *The trivialisations are natural along word conversions.*
   - *Definition (added after the reading in `hss-cylinders-and-cocone-gap-check-2026-12-22.md`).* The list of factors is read in D₀-normal form: lower-dimensional whiskers are pushed into composites at every dimension, then the factors ≈ 1 are dropped. A factor's trivialisation is taken over its own scheme, with θ generic, and substituted afterwards.
   - A conversion by (A), (U), (D₀) or (ii) keeps the ordered list of top-dimensional factors that are not ≈ 1. It changes their arguments only by ≈.
   - Each factor of P(w) is a Φ or an interchanger of a p or a Φ with another cell. At p = 1 it is an instance of a coherence over a pasting scheme on which it has a unique trivialisation. So the trivialisation of X_w is assembled factor by factor.
   - The factor's arguments change along decorated comparisons, and these form contractible spaces (follow-up §3.1). The square that carries a trivialisation along such a change is not a square of word conversions, because I(1, θ) is not ≈ 1. It is the action of the trivialisation, a term in θ, along the change of θ, by (CYL-ind) (`lemma-f-scalars-check-2026-12-22.md`, F1). And I(1, θ)[σ] is never ≈ 1 for any σ, since clause (ii) in instance form asks for ≈ over the head's own context. So each such factor stays in the list and has one trivialisation, which keeps ℓ out (F2 there). So the trivialisation of the factor before a step is carried to the one after it.
   - Hence r(q) is a word conversion K between w′ and w, conjugated by the same u's.
5. **So r(λ) is, up to conjugation, a loop of word conversions of γ(w)**, namely the κ's followed by K. It is null by follow-up §3.1, which holds over every finite pure context, scalars included. Hence λ is null.

*Why the scalar case does not break this.* An interchanger I(p, θ) does not become ≈ 1 at p = 1 (PR 2315 §2), so X_w is not literally trivial. A loop could be nonzero if q compared two trivialisations of one factor that differ by ℓ. Lemma F excludes this, because the trivialisation depends only on the factor's head and arguments, and word conversion never reorders factors.

*Compared with G1.* This is the same idea with a different contraction. G1 contracts the cone to its apex. Here the end 0 of the cylinder is pushed to the end 1 along the transversals. The second reading of G1 (§4 there) said that marks block the argument, because the support lemma fails. That lemma is not used here, and the marks are what makes the contraction an equivalence.

## 5. What it rests on

| | Statement | Status |
|---|---|---|
| (T) | *Transposition.* The spec's datum is E_v : B_v ×_{γ(x)} E_x → E_y, and the cylinder's transversal is E_v precomposed with c_v : E_x ⊗ Dᵈ⁻¹ → B_v ×_{γ(x)} E_x. Joins in the cylinder form give joins in the pullback form if c_v is an epimorphism, for example if it is the localisation at the cells e ⊗ t with e vertical | empty at d = 1. **Argued in the models, for every d** (§5.1). In the kernel: open, with a route that avoids it (§5.2) |
| (E) | Raw L-algebras, as categories enriched by the lifted multitensor E′, have the homotopy theory of enriched ∞-categories, so that cell attachments and the pullback formula for homs in §3 step 2 are the derived ones | expected from (3.1) and D6 of the round-5 answer with Gepner–Haugseng and Haugseng; not written. The direct proof in §3 does not use it, but it covers only pasting indices |
| (H) | The hom formula of the cartesian collage, W((x, 0), z) ≃ Δ(γ(x), z), used in the version of Theorem P with γ | cited (Loubaton, Ex. 4.2.3.12); in house it is the open part of F10g |
| (F) | Lemma F, in particular that conversion keeps the list of factors in every dimension, inside whiskers too | argued above, and confirmed by a second reading (`hss-cylinders-and-cocone-gap-check-2026-12-22.md` §1) |
| (C) | The chosen terms Π consist of Φ's, interchangers of a p or Φ, and cells ≈ 1. The usual choice does. An arbitrary admissible Π might contain an interchanger of two cells of Γ and its inverse as separate factors | convention to state in spec §9.2 |

Conversions under a former inside the shape (kind (b)) are step 4 of the note, as before. Changes of the presentation of the index (kind (a)) are also as before.

**A general question for outside researchers, if (E) resists.** *Let E be a category enriched in (∞, ω)-categories with the Gray tensor, presented by finitely many cells. Is the free such category on two copies of E and a transformation between them, invertible on all cells of positive dimension, equivalent to E × [1]?* I would not send it yet: the route of §5.2 has not been tried, and it would make the question unnecessary.

### 5.1 (T) holds in the models [argued]

> **Proposition T.** Let p : E → X be a cocartesian fibration and T := Dᵐ. Then c : E ⊗ T → Q := (X ⊗ T) ×_X E is the localisation at the cells e ⊗ t with e vertical, e and t of positive dimension.

*Proof.* Every such e ⊗ t becomes invertible in Q, since e ⊗ t lies over a degenerate cell of X ⊗ T.
1. *Products.* Let E = A × Y → Y, any A and Y. By C1′, A × Y is A ⊗ Y with the mixed cells inverted, and – ⊗ T preserves localisations. So (A × Y) ⊗ T is A ⊗ Y ⊗ T with the cells a ⊗ y ⊗ t, t of any dimension, inverted. Inverting the a ⊗ t as well inverts all mixed cells between A and Y ⊗ T. By C1′ again, the result is A × (Y ⊗ T) = Q.
2. *Reduction to X = Dⁿ.* X is a colimit of globes. Pullback along a cocartesian fibration preserves colimits of the base (DESC-univ), and – ⊗ T preserves colimits. So both sides are colimits of their restrictions to the globes, and localisations are closed under colimits.
3. *X = Dⁿ, n ≥ 1.* Put B := Dⁿ⁻¹ and G := B ⊗ I, so that Dⁿ is G with its ends collapsed. As in 2, both sides are colimits of the parts over G, over the two ends B, and over the two poles. Over a pole or an end, E is a product, so 1 applies. Over G, E is the collage of an action B × E₀ → B × E₁, that is, the pushout of G × E₀ and B × E₁ along B × E₀. This is the one-arrow clause, on which DESC's soundness already rests. It needs straightening over B ⊗ I with the cartesian enrichment (Gepner–Heine). With the Gray enrichment the action would be a map out of B ⊗ E₀, and step 1 would not apply. All three pieces are products over G or over its end 1, which is a cosieve, so 1 applies to each. ∎

So c is an epimorphism, and in the models joins pass from the cylinder form to the pullback form. **This is a statement about models.** The theorem of §11 asks for a cell in the kernel, and Proposition T does not give one, because a generic γ(x) is not a colimit of globes there.

### 5.2 A route to the kernel that uses neither (T) nor (E) [plan]

For §4 only one direction of Theorem P is needed: *λ is joined to r(λ) whiskered with p_x*. That is naturality of λ along a cylinder h from the shape's data to the data (γ, 1), with component p_x at E_x and Φ_v at E_v. It can be asked directly in the pullback form, since B_v ×_{γ(x)} – acts on maps over γ(x) by limit functoriality.
- What has to be built is the component of h at each Φ_v. In the pullback form it compares 2-cells between maps out of B_v ×_{γ(x)} E_x, in every index dimension.
- When ∂v is a nested composite, the components at its faces are computed and not chosen. This is the problem that `looped-index-gluing-k-mark-2026-12-22.md` §4, Proposition 3 solves for cones, by induction on the index: two parallel candidates differ by a loop at a smaller index, and r sends that loop to a trivial one. I expect the same induction to work here. It is not written out.

## 6. Machine check

`tools/pseudo_cylinder_homs.py`, over all 65 pasting contexts with at most 5 edges (1,953 words, 765 of them inverted), confirms at the level of chain complexes:
- the cover C_i is face-closed and meets as stated in §3;
- each A_i is isomorphic to T;
- every other word has exactly one letter θ ⊗ e;
- the projection L → T that kills those words is a chain map, and both sides have the homology of a point.

It also produces the table of §1. It does not check localisations, Theorem P for non-pasting indices, or §4.

## 7. Open items

| Item | Owner |
|---|---|
| The cylinder h of §5.2 in the kernel, or else (E) and a kernel form of (T) | this thread |
| A reading of Proposition T (§5.1) | the coordinator to assign, with §§3–4 |
| A reading of §§3–4 by someone else, Lemma F first | the coordinator to assign |
| (C) in spec §9.2, and the text of §11 step 7 | "Settle what the surface may identify" |
