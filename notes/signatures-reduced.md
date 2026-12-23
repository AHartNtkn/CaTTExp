# Two parts of BREP that the kernel does not need

*2026-12-23, ledger E34. By "Rewrite the kernel summary sheet". Argument level. Checked in `reviews/signatures-reduced-check-2026-12-23.md`: §1 holds with the repairs A1 and B1, which are made below. §2 and §3 hold, except that (T-init) with the new entries and the shapes of §3.1 at k ≥ 3 are not checked. Rule names are those of the kernel sheet. The table of all rules is `why-primitive.md`.*

## 0. Result

1. **BREP with a binder and a diagram together is derivable** (§1). It is enough to have the two pure cases: limits (Δ empty) and initial models (Φ a sort). Then the second line of (BREP-cone), with its cells u and w, leaves the kernel, and so do these cells in the witness `cmp`. The spec says that the mixed case follows through the span translation. That is a statement about derivations. Here it is a term.
2. **Of the labels on entries of a signature only `inv` on a (CELL) is needed** (§2). `ps`, `mix` and `inv` on an operation stand for further entries, as `grpd_k` and `linv_p` do already.
3. **Sources.** Entries out of colimits and ⊗ unfold into entries out of `lim` objects, for all boundaries (§3.1). Nested signatures, (PAR), and homs of colimits are derivable by adding sorts, if the boundaries use the nested object through its recursor (§3.2). Two small cases stay: P × (U ⊗ V), and other boundaries.

## 1. BREP at a general Φ

Let L be the carriers ∀Δ.X_i, G the generic model on them, and rec_σ : L → A the leg at a model σ. Used: BREP at Φ = X_i with (higher), limits with (higher), and INIT, which is derived from the first (`binder-representability.md` Proposition B.1). B.1 does not use BREP at other Φ.

> **Lemma A (fixed objects).** Let C be an object over Γ, W over Γ, and c a map W → C over Γ, Δ. There is c₀ : W → C over Γ with c ≅ c₀ over Γ, Δ. The same holds for k-cells whose ends are over Γ, with the ends kept, and the lift of an invertible cell is invertible. So the restriction 𝒦(W, C) over Γ → 𝒦(W, C) over Γ, Δ satisfies (LIFT).

*Proof.* Let Δ⁺ := Δ, Y : ⋆, y : C → Y, with Y unbased. It is positive. Write (L⁺, C′, y_L) for its generic model.
1. *y_L : C → C′ is invertible.* (G, C, 1_C) is a model of Δ⁺ over Γ. Let r : C′ → C be the leg at it, so r ∘ y_L ≅ 1. The leg L⁺ → L at the Δ-part, followed by the leg L → L⁺, together with y_L ∘ r, is a morphism from the generic model of Δ⁺ to itself. By INIT it is ≅ 1, so y_L ∘ r ≅ 1. The witness `data` gives Inv(y_L).
2. *At the variable model.* In Γ, Δ the triple (X, C, 1_C) is a model of Δ⁺. Let r_X : C′ → C be the leg at it. Then r_X ∘ y_L ≅ 1, so r_X ≅ y_L⁻¹, which is over Γ.
3. The map y ∘ c : W → Y over Γ, Δ⁺ has a sort as its target. Put d := Λ(y ∘ c) : W → C′. By β at (X, C, 1_C), r_X ∘ d ≅ 1_C ∘ c. So c ≅ y_L⁻¹ ∘ d =: c₀.

For cells use Λ on cells in step 3. The ends are over Γ, and they must be corrected over Γ. For c over Γ, the map y_L ∘ c satisfies the equation that determines Λ(y ∘ c), so Λ(y ∘ c) ≅ y_L ∘ c over Γ by uniqueness. Hence c ≅ y_L⁻¹ ∘ Λ(y ∘ c) over Γ. At level k the same is used for the ends, by induction. The lift of an invertible cell is Λ of an invertible cell, whiskered. ∎

In words: a term over a signature with values in a fixed object does not depend on the signature. *Example:* over (X, x : ⊤ → X), a point c of ℕ is joined to a point over Γ.

> **Lemma B.** For every `lim` object expression F over Δ, the map R_F : 𝒦(W, F(L)) over Γ → 𝒦(W, F(X)) over Γ, Δ, f ↦ F(rec_X) ∘ f, satisfies (LIFT) at every k.

*Proof.* By induction on the size of F, together with the Theorem: at a limit, the Theorem is used for the vertices.
- *Sorts:* BREP at Φ = X_i. *Fixed objects:* Lemma A.
- *Finite limits, cotensors by objects over Γ:* maps and cells into F are families of maps and cells into the parts, by the row for limits. Lift them in the order of the diagram. An arrow of the diagram is any term over Δ between vertices, which are smaller expressions. The cells u and w of the Theorem at these vertices make rec_X commute with it up to an invertible cell. The cells of the diagram are treated in the same way.
- *Homs at points:* the points x, y : ⊤ → F(X) lift by the hypothesis at W = ⊤. A map into the hom is then a cell with these ends.
- *V_d(F):* lift the underlying map. (FULL-uni) asks for an element of Inv at a generic point w, for a cell of F(L) over Γ, w. Its image is invertible, and lifts of invertible cells are invertible. Cells lift by (FULL-lift). ∎

> **Theorem.** Let Φ = (Θ, θ) be a cone target over Γ, Δ. Put T := lim_Θ[θ], a `lim` expression over Δ, and
> - ∀Δ.Φ := T(L) = lim_Θ[θ[G]], with its limit cone λ;
> - π_σ := Φ(rec_σ) · λ;
> - Λ_Δ c := the lift, by Lemma B, of the map W → T(X) that c names.
>
> These satisfy (BREP-leg), (BREP-intro), (BREP-β), (higher) and both lines of (BREP-cone).

*Proof.* Legs and Λ have the right types. For β, Lemma B gives T(rec_X) ∘ Λc ≅ c over Γ, Δ. Substitute σ for Δ: T(rec_X) becomes T(rec_σ), since rec_X is the leg at the variable model. This is β_σ. (higher) is Lemma B at k ≥ 1. A label of Θ asks for invertible components in cells of cones. They lift to invertible ones. For h : σ → τ a model morphism, Φ(h) · π_σ = Φ(h) · Φ(rec_σ) · λ ≅ Φ(rec_τ) · λ, by h ∘ rec_σ ≅ rec_τ. The cell u is an identity up to a coherence, and w is Φ(κ) on λ. ∎

*For the former ∀Δ.Φ itself.* Suppose BREP is kept at every Φ, without the second line of (BREP-cone). Then u and w are derived for it. Lemma B at W := ∀Δ.Φ lifts the leg π_{X,Δ} to g : ∀Δ.Φ → T(L) with T(rec_X) ∘ g ≅ π_{X,Δ}. Substitute the generic model for the variable model: π_G ≅ T(rec_G) ∘ g ≅ g, by κ : rec_G ≅ 1. So T(rec_X) ∘ π_G ≅ π_{X,Δ}, which is u. At the generic model this cell is T(κ) ∘ π_G up to the uniqueness of g, which is w. This is the form that the spec now has.

*Entries that are multimaps.* The apex may be a list. In a multimap entry of Θ the sorts occur only in the output, so the entry is a map into a sort from a list over Γ. That is BREP at Φ = X_i with a list as its apex. Nothing changes.

*Consequence for `generic-model-labels.md`.* Lemma 0 there has a hypothesis: the image in the base is joined to a cell over Γ. By Lemma B it always holds. It cannot be dropped there, because that lemma is used inside the construction of G, before INIT.

*No circle.* The order is: BREP at sorts and limits; the generic model, with `generic-model-labels.md`; INIT for all Δ; Lemma A; then, for each Φ in order of size, Lemma B at Φ with the theorem at its vertices, and the theorem at Φ.

## 2. Labels

A label on an entry adds the entries of Inv(…) to Γ, Δ. A type ≡ cannot be written as an entry of a signature. But invertibility can be given by data that use the label `inv` on cells only. Call two signatures *equivalent* if each model of one gives a model of the other on the same carriers, up to a choice from a contractible space, and the same for model morphisms. They then have the same initial model, by INIT.

- **`inv` on an operation d : S → T, S `lim`.** Replace the label by the entries

      s, s′ : T → S,     l : d ; s ⇒ 1_S  labelled `inv`,     r : s′ ; d ⇒ 1_T  labelled `inv`.

  They are allowed: T is `lim`, hence `acc`, and S is `lim`. By (DATA) the entries say Inv(d), and they are unique up to a contractible choice. Their base parts say that d♭ is invertible. So the two conditions in the table of labels, "S `lim`" and "only if its base part does", are no longer separate conditions.
- **`ps` on a cell r : u ⇒ v between maps S → T.** □_r = ev_S ⊗ r is a cell between maps [⟦D¹⟧, S] → T, and [⟦D¹⟧, S] is `acc`. Replace the label by

      y : ∂⁻□_r ⇒ ∂⁺□_r  labelled `inv`,     z : y ⇒ □_r  labelled `inv`.

  The pair (y, z) says that □_r is invertible, and is unique up to a contractible choice. The base parts are □_{r♭} and an identity.
- **`mix(P|Q)` on a multimap m, with Q over Γ.** The same with □_m, which has the target T/(⟦D¹⟧\Q), a lax cotensor by a fixed object.
- **`mix(P|Q)` on a multimap, with sorts in Q.** By (×-out), a multimap (…, P, Q, … ▸ T) with this label is an operation out of … ⊗ (P × Q) ⊗ …. Declare that operation. × is in the class `acc`. (×-out) rests on (C1′), and in (C1′) the block W is over Γ, so its label is of the kind before.

So one label is left, `inv` on a (CELL), which is an entry of type ≡. How the kernel states invertible cells is being redesigned ("Make the kernel uniform in CaTT style"). This note needs only that a signature may have an invertible cell as an entry, in whatever form is chosen.

The labels of indexes, the label `mix` in A\ᵐC and the label `inv` in planar contexts are not touched. In A\ᵐC the block Q contains the apex, and the replacement would put the apex in a contravariant place.

*Cost.* A model must now give s, s′, l, r in place of one element of Inv. The elaborator can do this, by (DATA). The other labels stay as notation in the surface language.

## 3. Sources: which operations out of a source S are needed

A source may lie in the class `acc`: besides the `lim` objects it allows colimits, ⊗, ×, homs and cotensors of such objects, and nested initial models μΔ′(X). There are two reductions. The first is complete, and covers colimits and ⊗. The second covers the rest under a condition on the boundaries.

### 3.1 Colimits and ⊗ can be unfolded

> **Proposition.** Every entry whose source is built from `lim` objects by colimits, ⊗ and products P × (–) with P `lim`, with no ⊗ under a product, can be replaced by finitely many entries whose sources are `lim` objects or lists of them (multimap entries). The new signature is equivalent to the old one in the sense of §2, with the same carriers. There is no condition on the boundaries u, v.

*Proof.* Recursion on the source, outermost former first.
- *S = L ⊗ (U ⊗ V) ⊗ R.* An operation or a cell out of S is a multimap, or a cell of multimaps, on the longer list. Boundaries are composed with the universal multimap.
- *S = L ⊗ colim_Γ[γ] ⊗ R.* ⊗ preserves colimits on each side, by the closed structure. So a map S → T is a cocone under Γ with vertices L ⊗ γ_i ⊗ R: one operation for each object of Γ, and one cell for each cell of Γ, labelled `inv` where Γ has a label. A k-cell between u, v : S → T is a transfor of cocones. It has one k-cell for each object of Γ, between the composites of u and v with the legs, and one (k+n)-cell for each n-cell of Γ, whose boundary is given by the transfor shape. This is (higher) for the colimit. The boundaries of later entries mention only u, v and earlier entries.
- *S = P × colim_Γ[γ].* The same, since P × (–) preserves colimits (by (C1′), as for (×-out)). Then P × γ_i is `lim`, or is treated again.

A term in a boundary may still mention the colimit or the ⊗ as an intermediate object. That is allowed, since a boundary is any term over the earlier entries. Base parts are treated in the same way: d♭ and β♭ are composed with the legs over the base model.

The two signatures have equivalent models because β and the statement for cells ((higher), or the theorem of `brep-without-higher-cells.md` §2 at μ when (higher) is dropped) say that a map out of S is the same as its restriction to the legs. The same holds for model morphisms. ∎

*Example.* An operation d : X + (X ⊗ X) → X is the pair of entries X → X and (X, X ▸ X). A 1-cell d ; e ⇒ d′ is a pair of cells.

*What stays:* S = P × (U ⊗ V) with sorts in U ⊗ V. A map out of it is a multimap (P, U, V ▸ T) with the label mix(P|U, V). Here either × stays in the class `acc`, or this label stays.

### 3.2 Homs of colimits, and nested signatures

Let S contain E(X), an initial model μΔ′(X), a colimit or a ⊗, in a place where 3.1 does not reach: under a hom or a cotensor, or because Δ′ is recursive, as in node : List(X) → X. Let Δ♯ be Δ with new sorts L, the entries of Δ′ on L, and L in place of E(X) in the sources.

*The boundaries.* A boundary u : S[E(X)] → T must become a term with source S[L]. An operation of Δ composed with a map into its source causes no difficulty. A recursor out of E(X) does not extend to L by itself. *Example:* fold : List(X) → X. The repair is to add it to Δ♯:

    f : L → F,      for each entry e of Δ′ a cell labelled `inv` that says that f commutes with e,

where F is the carrier of the recursor, and in F every E(X) is replaced by L. If the recursor has parameters, f is a multimap (W, L ▸ F). F must be `lim`, as a target. The boundaries of the new cells may be any terms, so the model of Δ′ on F need not be `lim` in any sense.

> **Proposition.** Suppose that the boundaries of Δ use E(X) only through the operations of Δ′, recursors into `lim` objects with their cells of (INIT), and the action of S on maps. Then μΔ is given by μΔ♯, on the carriers X.

*Proof.* 
1. *From Δ to Δ♯.* Put L := E(A), and for f the recursor with its own cells.
2. *From Δ♯ to Δ, same carriers A.* Let rec : E(A) → L be the leg at the Δ′-structure of L. An operation is precomposed with S[rec]. A cell r♯ between u♯ and v♯ is whiskered by S[rec]. This has the right boundary, because rec ; f is a model morphism E(A) → F, and so is joined to the recursor by (INIT).
3. *Δ → Δ♯ → Δ* is the identity up to an isomorphism of models, since rec ≅ 1 for L = E(A).
4. *Δ♯ → Δ → Δ♯.* The pair (1_A, rec) is a model morphism from the result (A, E(A)) to (A, L). The cell for f is the one in step 2.
5. *The initial model.* Let (A₀, L₀) be the generic model of Δ♯. The leg k from it to (A₀, E(A₀)), followed by (1, rec), is an endomorphism, so it is ≅ 1. Hence k is ≅ 1 on A₀. The other composite is a model morphism of Δ′-models out of E(A₀) over k ≅ 1, so it is ≅ 1 too. So L₀ ≃ E(A₀).
6. *The rules for Δ.* Put ∀Δ.X := ∀Δ♯.X. The leg at σ is the leg at σ♯ of step 1. For c over Γ, Δ let c♯ be c at the model of step 2, and Λc := Λc♯. β at σ follows from 3 by (ind) along the isomorphism. The cone rule is the action of step 1 on model morphisms, which is E(h) on the new sort. ∎

*What stays open:* a boundary that uses E(X) in another way, for example through descent over E(X), or a map u : E(X) → T that is not given as a recursor, for a recursive Δ′. For a Δ′ that is not recursive every map out of E(X) is a recursor up to ≅, so the only open case there is a map out of a hom of E(X) that is not of the form described. If (PAR) is restricted to boundaries as in the proposition, it is no rule at all but a notation.

## 4. What to check

1. Lemma A, step 1: that the composite is a model morphism at the entry y, and that Y unbased is allowed beside sorts of Δ with bases.
2. Lemma A for cells: the correction of the ends, at every k.
3. Lemma B at limits: naturality of rec_X at the higher cells of a diagram, and at a filler table.
4. §2, `ps`: that ∂^±□_r are parallel (k−1)-cells of the form that (CELL) asks for, when u and v are themselves entries.
5. §2: that every rule that reads a label can read the replacement. FULL and (CYL-ind) can. **(T-init)** is open: its recursion on heights then sees two more entries for a `ps`, one dimension up.
6. §3.1: the transfor shape for a k-cell out of a colimit at every k, in the presence of parameters L and R on both sides.
7. §3.2, step 5: that k is ≅ 1 on A₀ as a morphism of Δ-models, and step 6, β at the variable model.
