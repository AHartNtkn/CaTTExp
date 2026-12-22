------------------------------------------------------------------------
-- BREP's widened positivity (`positiveK`, ledger S77(k), S77(m), seam K-I16) is
-- INIT's `positive` when the source oracle proposes nothing (`noSrcO`; PR 1077 review,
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
open BrepConstruction K B _==K_ ==K-sound _==B_ ==B-sound inj top? shape (noSrcO inj)
open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT K B (λ _ → inj (brep kAll badΘ)) top? (λ _ → false)
  using (srcOK; okBase; posFrom; isSort; srt; positive; sorts; base; mTm; freeSort; invEnd; invSrc)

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

  mu-none : ∀ d m S → muSrc d m S ≡ false
  mu-none d m (bnd b zero Tel ⟨⟩)       = refl
  mu-none d m (bnd b zero Tel (_ ,ₛ _)) = refl
  mu-none d m (bnd b (suc _) Tel _)     = refl
  mu-none d m (var _)                   = refl
  mu-none d m (bvar _ _)                = refl
  mu-none d m (coh _ _ _)               = refl
  mu-none d m (cst _)                   = refl

  lst-none : ∀ d m S → lstSrc d m S ≡ false
  lst-none d m (bnd b zero Tel ts)  = refl
  lst-none d m (bnd b (suc _) _ _)  = refl
  lst-none d m (var _)              = refl
  lst-none d m (bvar _ _)           = refl
  lst-none d m (coh _ _ _)          = refl
  lst-none d m (cst _)              = refl

  res-none : ∀ d m S → resSrc d m S ≡ false
  res-none d m (bnd b zero Tel ts)  = refl
  res-none d m (bnd b (suc _) _ _)  = refl
  res-none d m (var _)              = refl
  res-none d m (bvar _ _)           = refl
  res-none d m (coh _ _ _)          = refl
  res-none d m (cst _)              = refl

  limInv-none : ∀ d m Δ S → limInvK d m Δ S ≡ false
  limInv-none d m Δ (bnd b zero Tel ⟨⟩)       = refl
  limInv-none d m Δ (bnd b zero Tel (_ ,ₛ _)) = refl
  limInv-none d m Δ (bnd b (suc _) Tel _)     = refl
  limInv-none d m Δ (var _)                   = refl
  limInv-none d m Δ (bvar _ _)                = refl
  limInv-none d m Δ (coh _ _ _)               = refl
  limInv-none d m Δ (cst _)                   = refl

  free-same : ∀ m Δ S → sortFreeK 0 m Δ S ≡ freeSort m Δ (srt m S)
  free-same m Δ (bvar zero j) with j <ℕ m
  ... | true  = refl
  ... | false = refl
  free-same m Δ (bvar (suc e) j) = refl
  free-same m Δ (var _)          = refl
  free-same m Δ (coh _ _ _)      = refl
  free-same m Δ (cst _)          = refl
  free-same m Δ (bnd _ _ _ _)    = refl

-- With no extra sources, the inv-operation check is INIT's: limInvK
-- (finite limits as inv ends) needs `lim?`, which proposes nothing.
invSrcK-none : ∀ m Δ S → invSrcK 0 m Δ S ≡ invEnd m Δ S
invSrcK-none m Δ S rewrite limInv-none 0 m Δ S | free-same m Δ S = ∨-false _

invTyK-none : ∀ m Δ A → invTyK m Δ A ≡ invSrc m Δ A
invTyK-none m Δ ⋆ = refl
invTyK-none m Δ (arr ⋆ S T₀) rewrite invSrcK-none m Δ S | invSrcK-none m Δ T₀ = refl
invTyK-none m Δ (arr (arr _ _ _) _ _) = refl

srcK-none : ∀ m S → srcK 0 m S ≡ srcOK m S
srcK-none m S rewrite lim-none 0 m S | mu-none 0 m S | lst-none 0 m S | res-none 0 m S | sort-same m S =
  ∨-false (isSort m S ∨ not (mTm 0 S))

okBaseK-none : ∀ m b → okBaseK m b ≡ okBase m b
okBaseK-none m nothing        = refl
okBaseK-none m (just (S , T)) rewrite srcK-none m S = refl

posFromK-none : ∀ m Δ → posFromK m Δ ≡ posFrom m Δ
posFromK-none m ε             = refl
posFromK-none m (Δ ▸[ ms ] A) rewrite posFromK-none m Δ | okBaseK-none m (base A) | invTyK-none m Δ A = refl

positiveK-none : ∀ Δ → positiveK Δ ≡ positive Δ
positiveK-none Δ rewrite posFromK-none (sorts Δ) Δ = refl
