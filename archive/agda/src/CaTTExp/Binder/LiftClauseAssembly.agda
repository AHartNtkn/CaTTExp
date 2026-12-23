------------------------------------------------------------------------
-- κ assembled from clauses (ledger S79 (c′), (b′); notes/
-- catt-aesthetic-audit.md §3.7). Every statement is `refl`.
--
-- CaTTExp.Binder.LiftNestedRepair builds the comparison κ : c₁ ⇒ c₂
-- between the two forced closures of
--   c = comp (A, U, g, X, π^U_{(X, id_X)})
-- by hand. Here it is assembled from the clauses of the comparison
-- translation of §3.7, with no hand-built cell:
--  * U (an object): the ∀-comparison φ : U₁ → U₂ (CaTTExp.Binder.
--    LiftForallCmp, `φ`);
--  * g (a 1-cell A → U): the Λ-clause θ : g₁ ; φ ⇒ g₂ (`LamClause`);
--  * π (a 1-cell U → X, a leg at the model (X, id_X)): the leg clause
--    β⁻_φ : π₁ ⇒ φ ; π₂ (`βOfI` at that model);
--  * A, X: untouched (the same in both closures);
--  * comp itself (a coherence): the coh clause, i.e. the naturality
--    cylinder of the coherence with these arguments' cylinders, which
--    is the filler K₁ (CaTTExp.Naturality.DimOne, coherences of
--    dimension 1) of the coherence's pasting context and type at the
--    selection {U, g, π}, substituted with (A, U₁, U₂, φ, g₁, g₂, θ, X,
--    π₁, π₂, β⁻_φ) (`fillK`, `liftOne` of CaTTExp.Binder.Cyl).
-- The orientation is the cylinder's (Naturality.Raw): for x selected,
-- x↑ : x⁻ → x⁺; for f : x → y, f↑ : f⁻ ; y↑ ⇒ x↑ ; f⁺, a factor
-- omitted when its variable is untouched. With ⁻ = the first closure
-- and ⁺ = the second, U↑ = φ, g↑ : g₁ ; φ ⇒ g₂ = θ (A untouched) and
-- π↑ : π₁ ⇒ φ ; π₂ = β⁻_φ (X untouched) are exactly the clauses above,
-- and comp↑ : c₁ ⇒ c₂.
--
-- Checked: the assembled κᵃ has exactly the type c₁ ⇒ c₂ over the
-- generic model; the repaired composite β ∗ κᵃ ∗ β⁻″ is accepted, and
-- so is its instance over ΓA (where β ∗ β⁻″ is rejected); unclosed,
-- κᵃ is typable openly. The leg clause β⁻_φ and θ have their stated
-- types. κᵃ is a different term from the hand-built κ (a K₁ filler,
-- not LiftNestedRepair's associator composite); both are checked.
--
-- What this shows: on this instance the comparison translation is
-- the clause-by-clause induction of §3.7, with the coh clause given by
-- the naturality construction in dimension 1. It is one instance; the
-- assembly for every term is (b′).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep
import CaTTExp.Binder.BrepExamples as BE
import CaTTExp.Naturality.DimOne as D1
open import CaTTExp.Naturality.Raw using (Sel; ◇; _◂_)
open import CaTTExp.Binder.LiftExamples using (module O; module C; ΓA)
open import CaTTExp.Binder.LiftNestedExamples using (module TwoC)
import CaTTExp.Binder.LiftNestedRepair as NR
open import CaTTExp.Binder.LiftForallCmp

module CaTTExp.Binder.LiftClauseAssembly where

import CaTTExp.Binder.Lift as Lift
open Lift BE.𝕊 using (liftSig; uTm; fromMaybe)
open import CaTTExp.Binder.LiftClose BE.𝕊 using (closeCtx)
import CaTTExp.Binder.Cyl liftSig D1.K₁ as Cy

open NR.K using (c₁; c₂; U₁; U₂; g₁; g₂; π₁; π₂; idX; AX; Γgᶜ; σi; eqTy; tyβ; ty″; src; tgt; βgᶜ; β″gᶜ; vc)

module E = Cmp NR.Γg U₁ U₂
module Eθ = E.LamClause (C.var 0) g₁ g₂

-- The clauses.
φ θ legCl : C.Tm
φ     = E.φ
θ     = Eθ.θ
legCl = E.βOfI U₁ U₂ (C.⟨⟩ C.,ₛ C.var 2 C.,ₛ idX)

-- The coh clause for c = coh Q B (A, U, g, X, π).
cohOf : C.Tm → C.Ctx × C.Ty
cohOf (C.coh Q B _) = Q , B
cohOf _             = C.ε , C.⋆

Q : C.Ctx
Q = fst (cohOf c₁)

B : C.Ty
B = snd (cohOf c₁)

Y : Sel
Y = ◇ ◂ false ◂ true ◂ true ◂ false ◂ true

γ↑ : C.Sub
γ↑ = Cy.liftOne (Cy.liftOne (Cy.liftOne (Cy.liftOne (Cy.liftOne C.⟨⟩
        (C.var 0) (C.var 0) (C.var 0) false)
        U₁ U₂ φ true)
        g₁ g₂ θ true)
        (C.var 2) (C.var 2) (C.var 2) false)
        π₁ π₂ legCl true

κᵃ : C.Tm
κᵃ = Cy.fillK Q B Y C.[ γ↑ ]tm

repᵃ : C.Tm
repᵃ = vc (vc βgᶜ tyβ c₂ κᵃ) (C.arr AX (src tyβ) c₂) (tgt ty″) β″gᶜ

-- c₁ and c₂ are the same coherence (Q, B) on different arguments.
_ : (c₁ C.==Tm C.coh Q B (C.⟨⟩ C.,ₛ C.var 0 C.,ₛ U₁ C.,ₛ g₁ C.,ₛ C.var 2 C.,ₛ π₁))
  ∷ (c₂ C.==Tm C.coh Q B (C.⟨⟩ C.,ₛ C.var 0 C.,ₛ U₂ C.,ₛ g₂ C.,ₛ C.var 2 C.,ₛ π₂)) ∷ []
    ≡ true ∷ true ∷ []
_ = refl

-- The clauses have their stated types (U↑ = φ, g↑ = θ, π↑ = β⁻_φ).
_ : eqTy (C.tyOf Γgᶜ φ) (C.arr C.⋆ U₁ U₂)
  ∷ eqTy (C.tyOf Γgᶜ θ) (C.arr (C.arr C.⋆ (C.var 0) U₂) (E.cmpC g₁ (C.arr C.⋆ (C.var 0) U₁) U₂ φ) g₂)
  ∷ eqTy (C.tyOf Γgᶜ legCl) (C.arr (C.arr C.⋆ U₁ (C.var 2)) π₁ (E.cmpC φ (C.arr C.⋆ U₁ U₂) (C.var 2) π₂)) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl

-- The assembled κ : c₁ ⇒ c₂, and the repaired composite, generically
-- and at the instance (where the unrepaired composite is rejected).
_ : eqTy (C.tyOf Γgᶜ κᵃ) (C.arr AX c₁ c₂)
  ∷ eqTy (C.tyOf Γgᶜ repᵃ) (C.arr AX (src tyβ) (tgt ty″))
  ∷ is-just (C.tyOf (closeCtx ΓA) (repᵃ C.[ σi ]tm))
  ∷ is-just (C.tyOf (closeCtx ΓA) TwoC.vc2ᶜ)
  ∷ is-just (O.tyOf NR.Γg (uTm κᵃ))
  ∷ (κᵃ C.==Tm NR.K.κ) ∷ []
    ≡ true ∷ true ∷ true ∷ false ∷ true ∷ false ∷ []
_ = refl
