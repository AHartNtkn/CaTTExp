# Check of the contradiction from descent at a lax index 2-cell

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger S59 and E11. Subject: `archive/conjectures/answered/invertibility-cores-definability-r4-analysis-2026-12-22.md` ("R4"). Questions from the coordinator: is the derivation right, does it apply to spec §9.2 after PR 1605, and does the marked-gluing answer depend on the bad clause? By argument, with one finite count that I recomputed.*

## 0. Verdict

| Question | Answer |
|---|---|
| Is R4's derivation of ∅ ≃ ⊤ right? | **Yes.** I rechecked each step (§1) |
| Does it apply to spec §9.2 after PR 1605? | **Yes. DESC₀ is unsound in Cat_ω as written,** at an *unmarked* index variable of dimension ≥ 2. PR 1605 repaired only the marked ones (§2) |
| Does the marked-gluing answer depend on it? | **The proof does not, the statement does.** Part III's proof uses the pseudo-natural data. The rule it is stated for (former 5) has the bad clause. So the answer holds for the theory with former 5 read as in (R4′) below, and not for the prompt as worded (§3) |
| What should the clause be? | The cell over v is a map out of (Dᵈ⁻¹ ⊗ γ(x)) ×_{γ(x)} E_x. Over a point this is the cartesian cylinder (§4) |

**My earlier check was wrong on this point.** `marked-gluing-response-analysis-check-2026-12-22.md` §0 says "holds under all of them" for the corrected rules. The sentence of the correction that allows any cell over an index cell of dimension ≥ 2 is also mine (PR 1567). It asked for a condition at marked index cells and missed that unmarked ones need one as well.

## 1. The derivation

Let A, Z be objects, seen as fibrations over the point, and F(A, Z) the components of the space of fibrations over D² with pole fibres identified with A and Z.

1. *First presentation.* D² is the all-lax colimit of the point over (x, y, f, g, v : f ⇒ g). With "any cell over γ(v)", a family is two maps A → Z and a lax cell between them, that is, a map A ⊗ I → Z. So F(A, Z) = [A ⊗ I, Z]₀.
2. *Second presentation.* D² = (J ⊗ I) ⊔_{J ⊔ J} (⊤ ⊔ ⊤), and J ⊗ I is the lax colimit of J over one arrow. A family over J ⊗ I that is constant on both ends is any map J × A → J × Z over J, that is, a map A × I → Z. So F(A, Z) = [A × I, Z]₀. Only maps over an unmarked *1-cell* enter here. They are arbitrary, and rightly so.
3. *Naturality of the comparison T.* Postcomposition with k : Z → Z′ and precomposition with l : A′ → A are maps of families with identity comparisons. Every functor over a point preserves lifts, so they are cocartesian, and DESC₁ applies at a partial marking. Restriction to the second presentation gives (3) of R4.
4. *The equivalence.* T is a natural bijection, so u_A := T(1_{A ⊗ I}) : A × I → A ⊗ I is an equivalence. With T(pr_A) = pr_A, from the product fibration, pr_A u_A = pr_A. By naturality at A → ⊤, pr_I u_A = u_⊤ pr_I. So c_A u_A = 1 × u_⊤, and the canonical map c_A : A ⊗ I → A × I is an equivalence.
5. *Collapse.* At A = I the mixed 2-cell of I ⊗ I becomes invertible. Its image in ΣI = D² is the generating 2-cell, so D² ≃ D¹. Then marking v changes nothing in the colimit, so the glued family restricts with κ_v invertible. With A = ⊤, Z = I and E_v the arrow of I, this gives I ≃ ⊤. Gluing ∅ → ⊤ over I then gives ∅ ≃ ⊤.

I looked for a hidden use of descent for maps that do not preserve lifts, and for a quotient by automorphisms of the pole fibres. There is neither: step 3 uses only cocartesian maps, and the poles are framed.

## 2. Spec §9.2

The spec allows "any cells over unmarked higher cells" and says "At an unmarked variable E_v is unrestricted". The cells between maps are lax (§9.0). So step 1 applies word for word. Steps 2 to 5 use only DESC₀, DESC₁ for cocartesian θ, the 1-cell clause, and PR 1605's mark on κ_v, all of which the spec has.

**A semantic counterexample that needs none of steps 3 to 5.** Take all variables unmarked and γ = ⊤, so S = D². Take E_x = I, E_y = D² with generating cell β : r ⇒ s, and E_f, E_g : I → D² the arrows r and s. Let E_v be the lax square with identity components and filler β.
- DESC₀ gives a fibration over D² whose restriction is isomorphic to this family.
- The component over v of any restriction is transport along a cell of the base. Transport is a functor in the fibre, so its squares at arrows of the fibre commute up to an invertible cell.
- Here the square at the arrow of I is filled by β, which is not invertible. So the family is the restriction of nothing.

*Count.* The maps I ⊗ I → D² number 14 and the maps I × I → D² number 10. I recomputed both. D² has no non-identity equivalences, so these are also the numbers of components. The two presentations of one colimit would have to give the same number.

**Scope.** The defect needs an index variable of dimension ≥ 2 that is unmarked, and a fibre with a non-invertible arrow. Discrete indices, single arrows, groupoid fibres and set fibres are not affected. So `Binder/Desc0`, the checker's first slice and the set-fibred uses in chapter 9 are not affected. The prompt heads r5 has the same sentence, so **it must be held**.

*In higher dimension* the clause has the same defect. Over Dᵈ with point fibres' bases it allows A ⊗ Dᵈ⁻¹ → Z (with the ends in the parameter free), while transport gives A × Dᵈ⁻¹ → Z. These differ already at A = I, Z = I ⊗ Dᵈ⁻¹, for the identity.

## 3. The marked-gluing answer

- **Part III, §2 (the semantic half) uses the pseudo-natural data.** It says that the data over S₀ "are exactly a strong arrow into the restriction of P", by straightening to diagrams "in the cartesian-enriched category 𝒰". A functor S₀ → 𝒰 sends an index 2-cell to a cell of Fun(A, Z), that is, to A × I → Z over a point. The family of §2 is classified by no functor to 𝒰. So III §2 proves the rule with the right clause, and is false for the clause as worded.
- **Part III, §1 (the syntactic half)** builds transitions of given families by conjugation with marked cells. It never uses that every lax cell is allowed. With the right clause, the family at the apex has to meet it. The mixed components of the apex cell are translations of marked ones, so they are marked.
- **Reading (R1)** is about marked index cells only. It is still needed. It neither uses the bad clause nor excludes it.
- **Everything else is unaffected.** Parts I and II, Full, the single carrier, the match with β_σ, rectification and the coherence of ν do not use descent at an index cell of dimension ≥ 2. The single carrier uses descent at discrete indices only.

So one more reading is needed:

> **(R4′)** In former 5, the cell of a family over an index cell of dimension ≥ 2, marked or not, is pseudo-natural in the fibre: its naturality cells at the vertical cells of E_x are inv.

With the prompt's own wording, T proves ∅ ≃ ⊤. A canonicity statement about it then has no content.

## 4. A clause that is right by construction

Let v be an index variable of dimension d ≥ 1 with 0-source x and 0-target y. The cocone component at v is a cell over γ(x) with parameter Dᵈ⁻¹. **Reduce it to the 1-cell clause over the base Dᵈ⁻¹ ⊗ γ(x)**, as in step 2 of §1:

  E_v : (Dᵈ⁻¹ ⊗ γ(x)) ×_{γ(x)} E_x → E_y over γ(v) : Dᵈ⁻¹ ⊗ γ(x) → γ(y),

with its restriction to ∂Dᵈ⁻¹ given by the cells over the boundary of v, and no further condition when v is unmarked. (The order of ⊗ is the one of the cocone convention.)

- *d = 1:* any map E_x → E_y over γ(f). This is the present clause.
- *γ = ⊤:* maps Dᵈ⁻¹ × E_x → E_y, i.e. cells of the cartesian Fun(E_x, E_y). At d = 2 this is R4's repair.
- *General γ:* the naturality cell of E_v at a vertical cell of E_x is automatically invertible, because it is the image of a cell that lies over a degenerate one. At a cocartesian lift of an arrow b of γ(x) it lies over the mixed cell of v and b and is **not** required to be invertible. So "pseudo-natural everywhere" would be too strong, and "lax" is too weak. (This is the higher form of the fact that a map over an unmarked 1-cell need not preserve cocartesian edges, `desc-marked-higher-cells.md` §3.)
- *Why it does not depend on the presentation.* These data are the unstraightened form of a cocone from γ to the cartesian-enriched 𝒰, component by component: a cell of the cocone at v is a lax arrow over Dᵈ⁻¹ ⊗ γ(x) between the pullback of F_x and γ(v)^*F_y, which is any map of fibrations over that base. So a family is the same as a functor S → 𝒰, and S does not mention the presentation. *Relative to the straightening citation, at sketch level.*
- *Marked v:* κ_v inv, as in PR 1605.

The domain of E_v is a pullback of a Gray cylinder, which the kernel has. It is the same "mixed" shape as the collage in G⁺ (spec §9.0, row G⁺).

## 5. Open

| Item | Owner |
|---|---|
| Restate Desc^μ at unmarked variables of dimension ≥ 2 | "Settle the kernel mark judgment" |
| Check of the new statement in every dimension, and that two presentations of a colimit give the same data | this thread, once it is stated |
| Hold and correct heads r5; file R4 with the defect of the prompt recorded | coordinator, with "Settle what the surface may identify" and "Get the groupoid core by comprehension" |
| Record (R4′) in the kernel's descent row | "Prove the whole kernel sound" |
| Machine-check the 14 / 10 example against the old clause (standard 9) | "Settle the kernel mark judgment", next to `Descent/DescMarkedTwoCell` |
