# DESC over marked index cells of dimension ≥ 2 (ledger S59 (D), 2026-12-22, T1M)

*Independently checked: PASS WITH FIXES, fixes applied (`archive/reviews/desc-marked-higher-cells-check-2026-12-22.md`).*

## 1. The hole

Spec §9.2's Desc^μ(Γ; γ) marks inv:
- the transversal cells over the positive-dimensional variables;
- for each marked 1-cell variable f : x → y, the comparison E_x → γ(x) ×_{γ(y)} E_y.

It puts no constraint on the cell E_α : E_f ⇒ E_g over a marked variable α of dimension ≥ 2. So DESC₀ glues data that are restrictions of nothing.

**Counterexample.** Found independently by "Verify the repaired inner interchange proof" and "Get the groupoid core by comprehension".
- Take Γ = (x, y, f, g : x → y, α : f ⇒ g), all marked, with γ constant at ⊤. Then S = colim^μ γ ≃ ⊤.
- Take E_x = E_y = BN, the free category on one loop l, with E_f = E_g = 1 and E_α : 1 ⇒ 1 the natural transformation with component l.
- The transversal cells land in ⊤, and the 1-cell comparisons are identities, so every stated mark holds.
- The component over α of a restriction R_μ(F) is the transport along the cocone cell at α. That cell is invertible because α is marked. So the component is invertible.
- DESC₀'s R_μ glue(e) ≅ e would therefore make l invertible in BN, which it is not.
- So the rule proves false things in Cat_ω: in the kernel, a derivably inv cell (the image of l) that is not invertible in the model. (That this further gives a point of ∅ by (DES) was suggested but has not been checked.)

The variant with fibres ⊤ ⊔ ⊤, E_f = 1 and E_g = swap is already excluded by the spec. Γ ⊗ D¹ carries the cell E_α, and no cell 1 ⇒ swap exists. A prompt that omits E_α altogether (the cores r4 draft) has that hole too.

The 1-truncated shadow is **Agda-checked** in `archive/agda/src/CaTTExp/Descent/DescMarkedTwoCell.agda`:
- the old marks accept the datum (`bad-old`);
- every restriction meets the new clause (`restr-new`);
- an isomorphism of descent data carries the new mark (`inv-transport`). Here an isomorphism has invertible square components c_f, c_g, is natural, and is compatible at α;
- the datum fails it (`bad-new`);
- no restriction is isomorphic to it (`no-glue`).

## 2. The repair

For each marked variable v : w ⇒ w′ of dimension d ≥ 2, mark inv its comparison κ_v. This is the vertical part of E_v once E_v is factored through the distinguished lift of γ(v) at its source.
- **d = 2**, v = α : f ⇒ g. κ_α : γ(α)_! ∘ Ē_f ⇒ Ē_g over γ(x). Here Ē_f : E_x → γ(f)*E_y is E_f read over γ(x), and γ(α)_! is the transport along γ(α) by ℓ^♮.
- **d ≥ 3.** The same construction from the boundary comparisons κ_w, κ_{w′}, with the transport given by the CF-hom tower's lift structure at that level. The orientation alternates by parity: CF-hom's hom maps are cartesian, so at odd d the transport sits at the target. At d = 3, κ_v : κ_w ⇛ κ_{w′} ∘ (γ(v)_! ▹ Ē_f) (review F1).
- **d = 1.** This is the existing pullback comparison.

At unmarked variables E_v is unrestricted, as before.

## 3. Soundness

> **Superseded in part (2026-12-22, `desc-by-construction.md`).** §§3 and 5 below read the component of the partially lax limit at a higher variable as any cell over γ(v) in the directed hom out of E_x. That reading is wrong at unmarked variables: the component is a map (γ(x) ⊗ Dᵈ⁻¹) ×_{γ(x)} E_x → E_y (spec §9.2, as restated). The κ_v clause at marked variables stands. Use the wording of `desc-by-construction.md` for prompts, not §5.


**Necessity.** For F ∈ Fib(S), the component of R_μ F over v is the transport along the cocone cell at v. That cell is invertible when v is marked, so κ_v is inv.

**Sufficiency** holds relative to the citations of DESC's soundness and the cell-match assumption (spec §9.2; `marks-soundness.md` §11.2).
- Straightening identifies Fib(colim^μ γ) with the partially lax limit of Fib(γ(−)). That limit is lax at the unmarked variables and pseudo at the marked ones (Gepner–Heine 2608.02592, Def. 3.3.6, Thms 1.8.1–1.8.2, Cor. 1.8.4; round 2 Q3).
- A point of this limit, unstraightened, consists of:
  - an object E_x for each object variable;
  - for each 1-cell f, a map over γ(f) (lax), which is a pullback square when f is marked;
  - for each variable v of dimension ≥ 2, a cell over γ(v) whose comparison is invertible exactly where the limit is pseudo, i.e. at the marked v.
- The repaired Desc^μ lists exactly these data and marks.

**Maps over unmarked 1-cells are arbitrary** (review F4). They need not preserve cocartesian edges. Take γ(x) = [1] and γ(y) = ⊤. The Gray cocone has a non-invertible cell σ, and unstraightened E_f sends a cocartesian edge to F(σ)_e. Every functor arises in this way. So the vertices of the lax limit are fibrations over γ(x) with *all* maps over γ(x). Only cartesian (×) cylinders would give cocartesian maps.

**Higher cells of Desc^μ** (review Q1, and the DESC₁ example from "Get the groupoid core by comprehension"). A k-cell θ must have inv components at every inv-marked entry: the 1-cell comparisons and every κ_v. Otherwise DESC_{k+1} has the same hole:
- at μ = all, θ = (0, 1, 0 → 1) from ⊤ to D¹ over a marked f;
- θ_α = z in B²N over the walking marked 2-cell.

This is the pseudo half of the limit, and it is now stated in spec §9.2. At a partial μ, the side condition of DESC_{k+1} also asks for it along the unmarked variables.

## 4. Encodings

- **Agda `Binder/Desc0`** is DESC₀ over a *discrete* colimit, S = μ(X, i_j : A_j → X). Its index has no positive-dimensional variables, so it is not affected. `Descent/EffectiveGroupoidQuotient`'s SetDescent is a 1-truncated Desc^{all} with relation cells. Its fibres are sets, so every κ is automatically inv, and it is not affected (review F6). No other Agda module encodes Desc^μ at a general index.
- **The native checker** implements only the same discrete first slice (checker/README.md, "DESC₀, first slice"). It is not affected.

## 5. Wording for prompts

> **Superseded in part (2026-12-22, `desc-by-construction.md`).** §§3 and 5 below read the component of the partially lax limit at a higher variable as any cell over γ(v) in the directed hom out of E_x. That reading is wrong at unmarked variables: the component is a map (γ(x) ⊗ Dᵈ⁻¹) ×_{γ(x)} E_x → E_y (spec §9.2, as restated). The κ_v clause at marked variables stands. Use the wording of `desc-by-construction.md` for prompts, not §5.


> For each marked variable v : w ⇒ w′ of Γ of dimension d ≥ 2, the descent datum includes a cell E_v : E_w ⇒ E_{w′} over γ(v). Its comparison is required to be invertible. The comparison is the vertical cell κ_v obtained by factoring E_v through the cocartesian (distinguished) lift of γ(v). At d = 2, for v = α : f ⇒ g, it is κ_α : γ(α)_! ∘ Ē_f ⇒ Ē_g over γ(x), where Ē_f : E_x → γ(f)*E_y and γ(α)_! is transport along γ(α). At d ≥ 3 it is defined in the same way from the comparisons of its boundary; the transport alternates between source and target by the parity of d (target at odd d). Over unmarked variables of any dimension, the cells E_v are arbitrary cells over γ(v); in particular the maps over unmarked 1-cells need not preserve cocartesian edges. A morphism of descent data (a higher cell, as used for gluing maps) has invertible components at every marked variable, at the 1-cell comparisons and at every κ_v.
