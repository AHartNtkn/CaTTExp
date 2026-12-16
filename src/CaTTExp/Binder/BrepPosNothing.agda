------------------------------------------------------------------------
-- BREP's widened positivity (`positiveK`, ledger S77(k), seam K-I16) is
-- INIT's `positive` when `lim?` proposes no diagram (PR 1077 review,
-- nit N2). So the instances that pass `λ _ → nothing` (BrepCoh, Full,
-- BrepInit, Desc0) keep exactly INIT's operation sources.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Brep

module CaTTExp.Binder.BrepPosNothing (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c)
  (inj : BF → B) (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx) where

open Syntax K B
open BrepConstruction K B _==K_ ==K-sound _==B_ ==B-sound inj top? shape (λ _ → nothing)
open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT K B (λ _ → inj (brep kAll badΘ)) top? (λ _ → false)
  using (srcOK; okBase; posFrom; isSort; srt; positive; sorts; base; mTm)

private
  ∨-false : ∀ b → (b ∨ false) ≡ b
  ∨-false true  = refl
  ∨-false false = refl

  sort-same : ∀ m S → isSortAt 0 m S ≡ isSort m S
  sort-same m (bvar zero j) with j <ℕ m
  ... | true  = refl
  ... | false = refl
  sort-same m (bvar (suc e) j) = refl
  sort-same m (var _)          = refl
  sort-same m (coh _ _ _)      = refl
  sort-same m (cst _)          = refl
  sort-same m (bnd _ _ _ _)    = refl

  lim-none : ∀ d m S → limSrc d m S ≡ false
  lim-none d m (bnd b zero Tel ⟨⟩)       = refl
  lim-none d m (bnd b zero Tel (_ ,ₛ _)) = refl
  lim-none d m (bnd b (suc _) Tel _)     = refl
  lim-none d m (var _)                   = refl
  lim-none d m (bvar _ _)                = refl
  lim-none d m (coh _ _ _)               = refl
  lim-none d m (cst _)                   = refl

srcK-none : ∀ m S → srcK 0 m S ≡ srcOK m S
srcK-none m S rewrite lim-none 0 m S | sort-same m S = ∨-false (isSort m S ∨ not (mTm 0 S))

okBaseK-none : ∀ m b → okBaseK m b ≡ okBase m b
okBaseK-none m nothing        = refl
okBaseK-none m (just (S , T)) rewrite srcK-none m S = refl

posFromK-none : ∀ m Δ → posFromK m Δ ≡ posFrom m Δ
posFromK-none m ε             = refl
posFromK-none m (Δ ▸[ ms ] A) rewrite posFromK-none m Δ | okBaseK-none m (base A) = refl

positiveK-none : ∀ Δ → positiveK Δ ≡ positive Δ
positiveK-none Δ rewrite posFromK-none (sorts Δ) Δ = refl
