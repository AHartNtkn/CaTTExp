# (G-abs): the map form and the section form (2026-12-22, ledger E28)

*Checked: `notes/g-abs-rocq.md` §2, against spec §6.10, the schema (LIFT) of spec §7.1, and `rocq/Kernel/GAbs.v` (statement only). By hand; the first-level cells are checked in kcheck (`tools/researcher-checks/g-abs-sections-2026-12-22/sections.ktt`, 0 failed).*

## Verdict

**The two forms are equivalent at every level, relative to the kernel's pullbacks and binary products.** The Rocq rule is neither weaker nor stronger than the spec's, and needs no change on this account. §2's derivation is right. It needs three points spelled out (§3). The reverse direction, which §2 mentions only semantically, also holds inside the kernel (§2 below).

Write R_Z : 𝒦(Y, Z) → 𝒦_g(Y_g, Z) for restriction along ι_g.

## 1. Map form ⇒ section form

- Sect(P → Y) is the fibre of (– ; r) : 𝒦(Y, P) → 𝒦(Y, Y) over 1_Y. By the pullback property, Sect(P_g → Y_g) is the fibre of (– ; r) : 𝒦_g(Y_g, P) → 𝒦_g(Y_g, Y) over ι_g.
- R_P and R_Y commute with (– ; r) up to associators, and R_Y sends 1_Y to ι_g up to a unitor. Both are equivalences by the map form, at Z := P and Z := Y. So they induce an equivalence of the fibres, which is the section form.

*In terms, at every level.* A k-cell of sections is a pair (α, μ): a k-cell α of 𝒦(Y, P), and an `inv` cell μ one level up that compares α ; r with the structure cells of its ends. Given such a pair (α, μ) over Y_g, between restrictions of sections:
1. Lift α at Z := P to ᾱ, with comparison E : I ◃ ᾱ ≅ α.
2. The boundary that μ̄ needs lies over P. Its restriction is joined to μ's boundary by E ▹ r and coherences that distribute I ◃ over composites. So μ, conjugated by these, is a cell θ between restrictions. Lift θ at Z := Y to μ̄. It is `inv` because θ is.
3. The comparison of μ̄, together with E, is the comparison cell of sections (E, E′).

Level 0 is §2's text, with σ_u in the role of μ. Step 2 uses the map form one level above step 1, so one level of the section form needs two adjacent levels of the map form. The Rocq heads have all k ≥ 1, so this is available.

## 2. Section form ⇒ map form

Take P := Y × Z and r := the first projection. P doesn't mention g, because Y and Z don't.
- Sect(Y × Z → Y) ≃ 𝒦(Y, Z), by the universal property of the product: the first component of a section is joined to 1_Y, and the pair (first component, that cell) is contractible data. This holds at every level, since the product is a limit in the kernel's lax homs.
- (Y × Z)_g ≃ Y_g × Z over Y_g, so Sect_g((Y × Z)_g → Y_g) ≃ 𝒦_g(Y_g, Z) in the same way.
- Restriction of sections corresponds to f ↦ ι_g ; f. So the section form at this P is the map form at Z, level by level. In terms, abs(u) is the second component of the section that extends ⟨ι_g, u⟩, and β_u is made from that section's β and the product's β.

## 3. When P, Y or q use the groupoid non-trivially

This is where the map form could have lost something, since its target Z is constant in g. It loses nothing: the dependence on g sits in Y_g and in the structure cell σ_u.

- *P with monodromy.* Let G be connected and P → Y = G a cover on which loops act. A map u : Y_g → P goes to the total P, not to a fibre. The condition σ_u : u ; r ≅ ι_g puts it in the fibre over g. As a term over Γ, g, the pair (u, σ_u) is functorial along the paths of G, so it moves by the monodromy. That is the same data as a section of P_g → Y_g.
- *No collapse.* Take G = Y = BZ, q the identity, and P = ⊤ → BZ, the point. At Z := P the map form gives only the map Y → ⊤. A section would need σ_u, a path from b to g at a generic g. No rule gives one, by the standing constraint of §6.10. So the map form doesn't extend anything that the section form refuses. The constraint is needed in the same place for both forms.
- *Y or q non-trivial.* Both forms use the same Y_g and ι_g, and both rest on Y ≃ colim_g Y_g.

## 4. Points to add to §2

1. **The cell μ of a pair must be `inv` at every level.** §2 says "a 2-cell comparing the σ's". If it could be lax, Sect would not be the fibre over 1_Y, and the lift in step 2 of §1 would not have to be `inv`.
2. **P_g.** The spec's P_g is the pullback of r ; q along g. The derivation uses P_g ≃ Y_g ×_Y P, which is the pasting lemma for pullbacks. So the join with the name table needs the pullback's universal property for cells as well as for maps.
3. **The equivalence is relative to limits.** §1 uses the two pullbacks and §2 uses the product. Both are kernel limits in the spec. In Rocq the fibre is still a parameter, so there the statement is about the intended fibre only, as `g-abs-rocq.md` §3 already says.

*Not machine-checked:* the higher levels of §1, and the equivalences of §2 beyond the first level. In kcheck I checked that the cell to be lifted at level 0 is well typed and `inv`, and the first-level cells of §2, with the outputs of (G-abs) taken as hypotheses.
