# Check: DESC's action at changes of γ and of Γ (`r222-full-kernel.md` §4.9)

*Thread "Check the DJ over L derivation", 2026-12-22. Argument level. Text as of PR 1756. It goes with `reviews/brep-change-of-theta-check-2026-12-22.md`, the check of §4.8.*

**Verdict: correct in outline, with one misattribution.**
- The DESC part is right. The action is a lift with its comparison (DESC_{k+1} at an `inv` θ, which is legitimate at every μ), and (C3)–(C5) follow by lifting one dimension up.
- The base part is misattributed. S = colim^μ_Γ[γ] is BREP at Φ = X with **Δ = Cocone(Γ; X)[γ]** (spec ch. 6, "colim_Γ[γ] := μ(Cocone(Γ; X)[γ])"). So γ and Γ sit in the *bound context* Δ, not in the cone target Θ. Changes of γ and of Γ are therefore changes of Δ. That is item 6's other open piece, where (C3)–(C5) "are not established". They are neither §3.5's transport (step 1) nor §4.8's action at a change of Θ ("Change of Γ"). The conclusion's list of what everything reduces to is incomplete without it.
- The missing piece has a short proof at Φ = X (K1), which closes it for colimits and initial models.

## Findings

**K1 (the base is a change of Δ; and a proof for it at Φ = X).**
- *Why it fails as written.* §3.5 transports along a change of θ, and §4.8 handles a change of Θ. Neither covers γ and Γ, which occur in the types of Δ's operations q_x : γ(x) → X, and in the cocone context computed from Γ.
- *A proof at Φ = X, every level.*
  - Let C : γ ⇒ γ′ be an `inv` cylinder. For a change of Γ, use Cocone(σ) for a weak identity σ, which is literal by the computation of H4 in the §4.8 check, done for Cocone = O ∘ Cone ∘ O. Either one translates models of Δ′ into models of Δ, compatibly with model morphisms, and back.
  - Put s := rec of the translated generic model, and s′ in the other direction.
  - s′ ∘ s and 1 are model morphisms out of the initial model μΔ. So they are joined by INIT-J2, and two such joins are joined by the lemma of `chosen-cells.md` §3.1 (INIT-J2 at τ^{Sᵏ}), at every level.
  - Every cell of (C3)–(C5) for this action is a cell between model morphisms out of μΔ with the same ends. So the same lemma joins any two such cells. That gives (C3)–(C5) at changes of Δ for Φ = X, with no new contractibility.
- *The fix.* Replace "by §3.5" in step 1 and "by BREP's action at a change of Θ (§4.8)" under "Change of Γ" with this argument, and add it to the conclusion's list. For a general Φ at a change of Δ, combine it with the cells u and w of (cone_Φ). That case is not needed here.

**K2 (step 2's assumption: holds).** The pullback of half-adjoint Fib data along a map is derivable:
- the marked cotensor and the marked comma of a pullback are pullbacks of the same, because limits commute with limits, and the comparison is a BREP lift;
- the adjoint ℓ′ is the pair (f′, ℓ(…, s f′)), lifted through the pullback's universal property, with η′ from the `inv` η;
- ε′ and τ′ are lifts with comparisons (F), and only one triangle is carried, so the result is again half-adjoint;
- CF-hom at the generic pair of E′ is the pullback of the generic data along E′ × E′ → E × E, level by level.

No chosen cell is added, so the `chosen-cells.md` test passes. Base change only along equivalences is needed here, so citing (DESC-tr) in its LIFT form (spec §9.2, `chosen-cells.md` §3.4) is an alternative, if its statement covers that case.

**K3 (step 3: what transports the descent data).** Transporting e along C at the end Γ × {1} uses the actions, on cylinders, of the formers that build Desc^μ's types: the pullbacks, the pseudo cotensor [D¹, –]^♮, and the marked comma. For the limits this is §3.5. The pseudo cotensor is a lifting rule, so it acts by the lift of the transported map, as FULL and SUB do (item 6). State this. The marks, including the κ_v marks and the single boundary identification at d ≥ 2, are kept because they are `inv`.

**K4 (change of Γ over lids: correct, and it needs §4.8's H7 fix).** Over σ(v), the datum is the pasting of E_{v′} with the data over the coherences in the lid. Those data exist, as chosen terms on Q ⊗ D¹, only because the lids use *coherence* inverses rather than (DES) destructors: Desc^μ has no data over a destructor. At a marked v the comparison is a pasting of `inv` cells, so it is `inv`.

**Step 4 (correct).** R_μ of the base change of glue(e) is joined to e_C. This needs s_C to commute with the legs up to the cone cells (β), so that the pullback of glue(e) along s_C⁻ˡ ∘ q′_x is the transport of e's component. With K3 that is how e_C is defined.

## Owner

K1–K4 go to "Settle what the surface may identify" (SID). With K1, the item-6 gaps reduce to §3.5, lifts with comparisons, K2, INIT-J2 at every level, and §4.6's general-context contractibility for the choice of weak identity.
