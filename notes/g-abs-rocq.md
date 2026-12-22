# (G-abs) in Rocq: the former side

Spec §6.10, ledger E28. Files: `rocq/Kernel/GAbs.v` (heads), `GAbsNatural.v`, `GAbsResults.v`, `GAbsFuel.v` (the obligations), `GAbsExamples.v` (a kit with examples and both Registry theorems). The split agreed with "Settle the kernel mark judgment" (E28 (2)): this thread owns the former (formation and typing, the LIFT statement and its laws, the R2 side condition, substitution and weakening). That thread owns the mark side (the R3 route through [D¹, E]^♮ and (INV-pt), the mark and evidence clauses, and the collapse test of the standing constraint), built on these heads.

## 1. What is encoded

Over parameters P with marks ns, the index is `d_ctx P ns (d_tm G (d_tm Y (d_tm q (d_tm Z rest))))`. G, Y, q and Z are items judged over P, so none of them can mention g. P_g is P ▸ (g : ⊤ → G), F = Y_g and I = ι_g : F → Y.

| head | type | context | rest | verdict |
|---|---|---|---|---|
| abs u | Y → Z | P | u : F → Z over P_g | none |
| β_u | I ; abs u ⇒ u | P_g | u | inv |
| lift ᾱ | f ⇒ f′ at level k ≥ 1 | P | bnds, α : I ◃ s_k ⇒ I ◃ t_k over P_g | inv when α is (a lift) |
| E_α | I ◃ ᾱ ⇒ α | P_g | bnds, α | inv |

- The premise G grpd_1 is a required mark `grpd 1` on item 0. `abs_needs_grpd` checks that abs is refused without it.
- At k = 1, the lift is LIFT₁: two maps with a common restriction are joined. At k ≥ 2 it is LIFT_k.
- η is not a primitive. η_f : abs(I ; f) ⇒ f is the lift of β_{I ; f}, and its triangle is that lift's E (`eta_of` and `eta_triangle_of`; `eta_typed` and `eta_triangle_exact`).
- `I ◃ –` is a new coherence, left whiskering, over the pasting context c, a, h : c → a, b, s₁, t₁, …, x (`ldisk`, `lwty`). At level 1 it is comp.

**Substitution and weakening.** The heads are closed: the index is data over the generic P, and an instance is the argument substitution. So substitution and weakening are the kernel's generic ones (`Kernel/Substitution.v`). The g bound in the premises of abs and the lift is never substituted; β and E have g as a parameter (their arity is P_g), so they hold at any point.

**Obligations.** All are proved, with no axioms (`Print Assumptions`, closed). Natural (rules commute with unfolding) assumes that ⊤, the fibre and its leg commute with unfolding. Results are typed through plain_rule's last premise. Ranked assumes that ⊤, the fibre and the leg cost at most a fixed `extra` above their arguments. The example kit discharges all of these and gets `registered_conservative` and `registered_type`.

## 2. The map form instead of sections

The spec states LIFT for R : Sect(P → Y) → Sect_{Γ,g}(P_g → Y_g). The heads here state it for maps:

  R : 𝒦(Y, Z) → 𝒦_{Γ,g}(Y_g, Z),  f ↦ ι_g ; f,

with Z not mentioning g. A map Y → Z is a section of the projection Y × Z → Y, so semantically this is an instance of the spec's rule. Its soundness is the same argument (§6.10, `kernel-soundness.md` §44): Y ≃ colim_g Y_g over the groupoid G, so 𝒦(Y, Z) ≃ lim_g 𝒦(Y_g, Z).

**Sections from maps.** A section of r : P → Y is a map s : Y → P with an inv cell σ : s ; r ⇒ 1_Y. Take a fibre section (u, σ_u) over P_g, where u : Y_g → P and σ_u : u ; r ⇒ ι_g.
- At Z := P, abs u : Y → P and β_u : ι_g ; abs u ⇒ u.
- The composite ι_g ; (abs u ; r) ⇒ (ι_g ; abs u) ; r ⇒ u ; r ⇒ ι_g ⇐ ι_g ; 1_Y is made from β_u ▹ r, σ_u and coherences. It is inv.
- At Z := Y, LIFT₁ applied to that composite gives an inv cell abs u ; r ⇒ 1_Y, so abs u is a section.
- The comparison of β_u with σ_u, which makes β_u a cell of sections, is the E of that LIFT₁ lift θ : abs u ; r ⇒ 1_Y (`a_lift_cmp` at k = 1), with coherences. LIFT₂ and higher enter only for the higher cells, below.
- Higher cells of the section ω-category are handled the same way, at Z := P and Z := Y. Restriction commutes with – ; r, and Sect is the fibre of 𝒦(Y, P) → 𝒦(Y, Y) over 1_Y. An equivalence of two cospans gives an equivalence of their fibres.

So the section form is derivable from the map form at every level, in the sense that the restriction on sections is an equivalence; no kernel terms abs(G, q, r; g. t : A) of the section form are built. Passing from a section t of P_g → Y_g to the pair (u, σ_u) uses the pullback property of P_g = Y_g ×_Y P, which the kernel does not have yet. This derivation is at argument level, in house. It is listed in E28 for the independent check.

**Independent check** (`reviews/g-abs-map-form-check-2026-12-22.md`, PR 2222): §2 is right, and the converse holds (P := Y × Z), so the two forms are equivalent at every level, relative to the kernel's pullbacks and binary products. Its three refinements:
- in a pair (cell, comparison), the comparison is inv at every level;
- a k-cell of sections uses the map form at two adjacent levels, k at Z := P and k + 1 at Z := Y, which the heads provide;
- the derivation uses P_g ≃ Y_g ×_Y P, so the Names.v join needs the pullback's universal property on cells as well as on maps.

**Why the map form.** A cell between sections is a pair (a cell and a 2-cell comparing the σ's) at every level. The map form keeps LIFT the same shape as FULL's and BREP's lifts, with cell_ty and one whiskering coherence, and needs no pairs.

## 3. Parameters and what joins them later

- **⊤.** A closed term [top]. It is now on main as `BrepPhi.top_tm Names.brep_phi` (R3, PR 2132).
- **The fibre Y_g and its leg ι_g.** [fibre G Y q g] and [leg G Y q g]. The kernel has no pullback head at a parameter-dependent cospan yet. BrepPhi's θ sends Θ's objects to sort variables or closed terms, and here G, Y and q are terms over P. The example kit names placeholder formers Fb and Lg, and claims nothing about their universal property. Joining Names.v needs the pullback of q along g, as a head, with:
  - its leg;
  - commutation with unfolding;
  - a rank bound.
  The heads are sound only when ⊤ is terminal and (F, I) is the pullback of q along g; no obligation checks this, and the placeholders establish nothing. So the join also needs the pullback square and its universal property. This is an open item for "Encode BREP at general diagrams and its inverse laws" (R3). The (G-abs) join itself stays with this thread.

## 4. Not here

- The section form as derived terms. §2 is the argument; it is not written as kernel terms.
- The mark side: (INV-pt) through the marked cotensor, and the collapse test. That belongs to "Settle the kernel mark judgment".
- An abs whose Z mentions g is refused (`abs_refuses_g`). The spec's side condition is exactly that.
