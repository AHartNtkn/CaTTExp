{-# OPTIONS --erasure #-}
-- LiftPRForallCmpExamples: `LiftForallCmpExamples` re-run under closed binders with positional
-- outputs and checked declarations (`Binder/LiftPD`; ledger S79,
-- notes/conjectures/closed-binder-translation-verification.md §10a).
-- Identical to `LiftForallCmpExamples` except for the signature (and the imports of
-- sibling suites, which point at their LiftPR copies). Library modules
-- it imports (term constructions) still name `Lift`'s signature; only
-- the syntax they build is used here. The header below is `LiftForallCmpExamples`'s.
------------------------------------------------------------------------
-- Examples for CaTTExp.Binder.LiftForallCmp (ledger S79 (c′)): the
-- ∀-comparison, its four composite cells and the Λ-clause, built by the
-- one generic construction for three different pairs of closures, and
-- checked by `refl` with the certified checker of `liftSigD` (Binder/LiftPD).
--
--  1. LiftCompositeExamples' pair (∀(X, g : A → X, k : B → X).X over
--     (A, B), B := A): the generic construction gives exactly the
--     hand-built comparison maps and cells of that module.
--  2. LiftNestedRepair's pair (the two closures U₁, U₂ of
--     ∀(Y, y : X → Y).Y over (A, W, X, x)): φ and the four cells, and
--     the Λ-clause θ : g₁ ; φ ⇒ g₂ between the two closures of the Λ
--     into U, which is exactly the hand-built θ of that module.
--  3. A new pair with two sorts: S₂ := ∀(X, Y, f : X → Y, a : A → X,
--     b : B → Y).Y over (A, B), B := A, and the Λ-clause for the two
--     closures of g := Λ_{S₂}(a ; f) : A → S₂.
-- Each: the pieces have exactly their intended types, and unclosed,
-- the four cells and θ are typable by BREP (`is-just`; for instance 1
-- also via LiftCompositeExamples, whose terms these are). The Λ-clause
-- is exercised with W a variable only.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
import CaTTExp.Binder.BrepExamples as BE
open import CaTTExp.Binder.LiftPRExamples using (module O; module C; ΓA; ΓAB)
import CaTTExp.Binder.LiftPRCompositeExamples as LC
import CaTTExp.Binder.LiftNestedRepair as NR
open import CaTTExp.Binder.LiftForallCmp

module CaTTExp.Binder.LiftPRForallCmpExamples where

import CaTTExp.Binder.LiftP as Lift
open Lift BE.𝕊 using (uTm; fromMaybe)
open import CaTTExp.Binder.LiftClose BE.𝕊 using (closeIn; closeCtx)

open BrepConstruction BE.NK BF (λ _ _ → true) (λ { BE.⊤c BE.⊤c _ → refl }) _==BF_ ==BF-sound
       (λ x → x) (λ _ → true) coneShape (limSrcO (λ x → x) limBF)
  using (comp; tag)

eqTy : Maybe C.Ty → C.Ty → Bool
eqTy (just A) B = A C.==Ty B
eqTy nothing  _ = false

-- The four composite cells of a comparison, at their intended types.
cells : (Γ : O.Ctx) (T₁ T₂ : C.Tm) → List Bool
cells Γ T₁ T₂ =
    eqTy (C.tyOf Γᶜ φ) (C.arr C.⋆ T₁ T₂) ∷ eqTy (C.tyOf Γᶜ ψ) (C.arr C.⋆ T₂ T₁)
  ∷ eqTy (C.tyOf Γᶜ S12.cmp) (C.arr S12.WW S12.hk S12.idW) ∷ eqTy (C.tyOf Γᶜ S12.cmpI) (C.arr S12.WW S12.idW S12.hk)
  ∷ eqTy (C.tyOf Γᶜ S21.cmp) (C.arr S21.WW S21.hk S21.idW) ∷ eqTy (C.tyOf Γᶜ S21.cmpI) (C.arr S21.WW S21.idW S21.hk)
  ∷ []
  where open Cmp Γ T₁ T₂

-- Unclosed, the cells are open cells (typed by BREP).
openCells : (Γ : O.Ctx) (T₁ T₂ : C.Tm) → List Bool
openCells Γ T₁ T₂ = ok S12.cmp ∷ ok S12.cmpI ∷ ok S21.cmp ∷ ok S21.cmpI ∷ []
  where
  open Cmp Γ T₁ T₂
  ok : C.Tm → Bool
  ok t = is-just (O.tyOf Γ (uTm t))

------------------------------------------------------------------------
-- 1. LiftCompositeExamples' pair.

module E1 = Cmp ΓA LC.Closed.Sc LC.Closed.S′c

_ : cells ΓA LC.Closed.Sc LC.Closed.S′c ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

_ : openCells ΓA LC.Closed.Sc LC.Closed.S′c ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- The generic construction gives exactly the hand-built terms.
_ : (E1.φ C.==Tm LC.Closed.fc) ∷ (E1.ψ C.==Tm LC.Closed.gc)
  ∷ (E1.S12.cmp C.==Tm LC.SA.cmp) ∷ (E1.S12.cmpI C.==Tm LC.SA.cmpI)
  ∷ (E1.S21.cmp C.==Tm LC.SB.cmp) ∷ (E1.S21.cmpI C.==Tm LC.SB.cmpI) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- 2. LiftNestedRepair's pair, and the Λ-clause there.

module E2 = Cmp NR.Γg NR.K.U₁ NR.K.U₂
module E2θ = E2.LamClause (C.var 0) NR.K.g₁ NR.K.g₂

_ : cells NR.Γg NR.K.U₁ NR.K.U₂ ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

_ : openCells NR.Γg NR.K.U₁ NR.K.U₂ ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- θ : g₁ ; φ ⇒ g₂, at the type of the hand-built θ.
_ : eqTy (C.tyOf E2.Γᶜ E2θ.θ) (C.arr (C.arr C.⋆ (C.var 0) NR.K.U₂) E2θ.hc NR.K.g₂)
  ∷ (E2θ.hc C.==Tm NR.K.D12.hc) ∷ eqTy (C.tyOf E2.Γᶜ NR.K.D12.θ) (C.arr (C.arr C.⋆ (C.var 0) NR.K.U₂) E2θ.hc NR.K.g₂)
  ∷ is-just (O.tyOf NR.Γg (uTm E2θ.θ)) ∷ (E2θ.θ C.==Tm NR.K.D12.θ) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- 3. Two sorts: S₂ := ∀(X, Y, f : X → Y, a : A → X, b : B → Y).Y over
-- (A, B), B := A; g := Λ_{S₂}(a ; f) : A → S₂.

module Two where
  open O

  TS₂ : Ctx
  TS₂ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (bvar 0 0) (bvar 0 1) ▸ arr ⋆ (var 0) (bvar 0 0)
          ▸ arr ⋆ (var 1) (bvar 0 1) ▸ tag ⋆ (bvar 0 1)

  S₂ : Tm
  S₂ = bnd (brep kAll pt) 0 TS₂ ⟨⟩

  g : Tm
  g = bnd (brep kLam pt) 0
        (TS₂ ▸ tag ⋆ (var 0) ▸ tag (arr ⋆ (var 0) (bvar 0 1))
                 (comp (bvar 0 3) (arr ⋆ (var 0) (bvar 0 0)) (bvar 0 1) (bvar 0 2))) ⟨⟩

  AA : Sub
  AA = ⟨⟩ ,ₛ var 0 ,ₛ var 0

-- The open terms are typed over (A, B).
_ : O.tyOf ΓAB Two.S₂ ∷ O.tyOf ΓAB Two.g ∷ []
    ≡ just O.⋆ ∷ just (O.arr O.⋆ (O.var 0) Two.S₂) ∷ []
_ = refl

-- Close-then-substitute and substitute-then-close.
Sc₂ S′c₂ gc₂ g′c₂ : C.Tm
Sc₂  = closeIn ΓAB Two.S₂ C.[ C.⟨⟩ C.,ₛ C.var 0 C.,ₛ C.var 0 ]tm
S′c₂ = closeIn ΓA (Two.S₂ O.[ Two.AA ]tm)
gc₂  = closeIn ΓAB Two.g C.[ C.⟨⟩ C.,ₛ C.var 0 C.,ₛ C.var 0 ]tm
g′c₂ = closeIn ΓA (Two.g O.[ Two.AA ]tm)

_ : (Sc₂ C.==Tm S′c₂) ∷ (uTm Sc₂ O.==Tm uTm S′c₂) ∷ (gc₂ C.==Tm g′c₂) ∷ (uTm gc₂ O.==Tm uTm g′c₂) ∷ []
    ≡ false ∷ true ∷ false ∷ true ∷ []
_ = refl

_ : C.tyOf (closeCtx ΓA) gc₂ ∷ C.tyOf (closeCtx ΓA) g′c₂ ∷ []
    ≡ just (C.arr C.⋆ (C.var 0) Sc₂) ∷ just (C.arr C.⋆ (C.var 0) S′c₂) ∷ []
_ = refl

module E3 = Cmp ΓA Sc₂ S′c₂
module E3θ = E3.LamClause (C.var 0) gc₂ g′c₂

_ : cells ΓA Sc₂ S′c₂ ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

_ : openCells ΓA Sc₂ S′c₂ ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- θ : gc₂ ; φ ⇒ g′c₂.
_ : eqTy (C.tyOf E3.Γᶜ E3θ.θ) (C.arr (C.arr C.⋆ (C.var 0) S′c₂) E3θ.hc g′c₂)
  ∷ is-just (O.tyOf ΓA (uTm E3θ.θ)) ∷ []
    ≡ true ∷ true ∷ []
_ = refl
