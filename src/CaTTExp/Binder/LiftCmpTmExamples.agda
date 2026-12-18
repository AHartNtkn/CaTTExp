------------------------------------------------------------------------
-- Examples for the comparison translation prototype
-- CaTTExp.Binder.LiftCmpTm (ledger S79 (c′), (b′)). Every statement is
-- `refl`.
--
--  1. The two forced closures c₁, c₂ of LiftNestedRepair: the
--     translation returns exactly the clause-assembled κ of
--     LiftClauseAssembly, of type c₁ ⇒ c₂.
--  2. A pair with a touched endpoint: over ΓA, t_i := g_i ; id_{S_i},
--     with S₁, S₂ the two closures of the two-sort ∀ and g₁, g₂ the two
--     closures of Λ(a ; f) (LiftForallCmpExamples, instance 3). The
--     translation's cell has the cylinder type t₁ ; φ ⇒ t₂ (the target
--     S is touched, the source A is not); by construction it is built
--     from the Λ-clause, the ∀-comparison, and K₁ for comp and for the
--     identity.
--  3. The function's model guard: legs of the two closures at the same
--     model (X, id_X) give a cell; at different models the function
--     fails (no clause for a touched model yet). The second model used
--     here is ill-typed, so this tests only the guard of the function,
--     not an out-of-scope well-typed pair.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep
import CaTTExp.Binder.BrepExamples as BE
open import CaTTExp.Binder.LiftExamples using (module O; module C; ΓA)
import CaTTExp.Binder.LiftNestedRepair as NR
import CaTTExp.Binder.LiftClauseAssembly as CA
open import CaTTExp.Binder.LiftForallCmpExamples using (Sc₂; S′c₂; gc₂; g′c₂)
open import CaTTExp.Binder.LiftForallCmp
open import CaTTExp.Binder.LiftCmpTm

module CaTTExp.Binder.LiftCmpTmExamples where

import CaTTExp.Binder.Lift as Lift
open Lift BE.𝕊 using (uTm)
open import CaTTExp.Binder.LiftClose BE.𝕊 using (closeCtx)

eqTy : Maybe C.Ty → C.Ty → Bool
eqTy (just A) B = A C.==Ty B
eqTy nothing  _ = false

cellOf : Res → C.Tm
cellOf (cell c) = c
cellOf _        = C.var 0

isCell : Res → Bool
isCell (cell _) = true
isCell _        = false

------------------------------------------------------------------------
-- 1.

module T1 = Translate NR.Γg

r1 : Res
r1 = T1.cmpTm NR.K.c₁ NR.K.c₂

_ : isCell r1 ∷ (cellOf r1 C.==Tm CA.κᵃ) ∷ eqTy (C.tyOf T1.Γᶜ (cellOf r1)) (C.arr NR.K.AX NR.K.c₁ NR.K.c₂) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- 2.

module T2 = Translate ΓA
module E3 = Cmp ΓA Sc₂ S′c₂

idOf : C.Tm → C.Tm
idOf S = C.coh (C.ε C.▸ C.⋆) (C.arr C.⋆ (C.var 0) (C.var 0)) (C.⟨⟩ C.,ₛ S)

t₁ t₂ : C.Tm
t₁ = E3.cmpC gc₂ (C.arr C.⋆ (C.var 0) Sc₂) Sc₂ (idOf Sc₂)
t₂ = E3.cmpC g′c₂ (C.arr C.⋆ (C.var 0) S′c₂) S′c₂ (idOf S′c₂)

r2 : Res
r2 = T2.cmpTm t₁ t₂

_ : (t₁ C.==Tm t₂) ∷ (uTm t₁ O.==Tm uTm t₂)
  ∷ is-just (C.tyOf T2.Γᶜ t₁) ∷ is-just (C.tyOf T2.Γᶜ t₂) ∷ []
    ≡ false ∷ true ∷ true ∷ true ∷ []
_ = refl

_ : isCell r2
  ∷ eqTy (C.tyOf T2.Γᶜ (cellOf r2))
         (C.arr (C.arr C.⋆ (C.var 0) S′c₂) (E3.cmpC t₁ (C.arr C.⋆ (C.var 0) Sc₂) S′c₂ E3.φ) t₂)
  ∷ is-just (O.tyOf ΓA (uTm (cellOf r2))) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- 3. Legs of the two closures at different models: no clause.

legAt : C.Tm → C.Sub → C.Tm
legAt (C.bnd (brep _ φ′ , p , _) y Δ ts) σ = C.bnd (brep kLeg φ′ , p , 0) y Δ (ts C.++ₛ σ)
legAt t _ = t

_ : (legAt NR.K.U₁ (C.⟨⟩ C.,ₛ C.var 2 C.,ₛ NR.K.idX) C.==Tm NR.K.π₁)
  ∷ isCell (T1.cmpTm NR.K.π₁ NR.K.π₂)
  ∷ isCell (T1.cmpTm (legAt NR.K.U₁ (C.⟨⟩ C.,ₛ C.var 2 C.,ₛ NR.K.idX))
                     (legAt NR.K.U₂ (C.⟨⟩ C.,ₛ C.var 1 C.,ₛ NR.K.idX))) ∷ []
    ≡ true ∷ true ∷ false ∷ []
_ = refl
