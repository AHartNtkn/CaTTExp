------------------------------------------------------------------------
-- A prototype of the comparison translation (ledger S79 (c′), (b′);
-- notes/catt-aesthetic-audit.md §3.7): one function that, for two
-- closed terms t₁, t₂ over (closeCtx Γ), builds the comparison t↑
-- from t₁ to t₂ by recursion on the pair, clause by clause:
--
--   t₁ = t₂ syntactically          untouched (no cell: `same`)
--   coh Q B γ₁ / coh Q B γ₂        the coh clause: the naturality
--                                  filler K₁ of (Q, B) at the selection
--                                  of touched arguments, substituted
--                                  with (γ₁(q), γ₂(q), γ(q)↑)
--                                  (CaTTExp.Binder.Cyl's fillK, liftOne)
--   two closures of a ∀ (Φ = pt)   φ := Λ_{T₂}(π^{T₁})   (LiftForallCmp)
--   two closures of a Λ            θ : g₁ ; φ ⇒ g₂        (LamClause)
--   two legs at one model σ        β⁻_φ : π₁_σ ⇒ φ ; π₂_σ
--   anything else                  `fail`
--
-- The output is a *term*; nothing here is trusted. The examples
-- (CaTTExp.Binder.LiftCmpTmExamples) check its types with the certified
-- checker of `liftSig`. Scope, inherited from the clauses: K₁ covers
-- coherences of dimension 1 only; the ∀ and Λ clauses need binder-free
-- telescope entry closures, Φ = pt and (for Λ) a weight that is a
-- variable; legs must be at the same model. There is no clause yet for
-- β, η, cone or Λ on cells, nor for a leg at a touched model (those
-- fail). The scope conditions are not tested by the function: outside
-- them it may return an ill-typed `cell`, which only the checker
-- catches. The orientation is Naturality.Raw's: x↑ : x⁻ → x⁺ for an
-- object, f↑ : f⁻ ; y↑ ⇒ x↑ ; f⁺ for f : x → y (untouched factors
-- omitted), with ⁻ = t₁ and ⁺ = t₂.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep
import CaTTExp.Binder.BrepExamples as BE
import CaTTExp.Naturality.DimOne as D1
open import CaTTExp.Naturality.Raw using (Sel; ◇; _◂_)
open import CaTTExp.Binder.LiftExamples using (module O; module C)
open import CaTTExp.Binder.LiftForallCmp

module CaTTExp.Binder.LiftCmpTm where

import CaTTExp.Binder.Lift as Lift
open Lift BE.𝕊 using (liftSig; fromMaybe)
open import CaTTExp.Binder.LiftClose BE.𝕊 using (closeCtx)
import CaTTExp.Binder.Cyl liftSig D1.K₁ as Cy

data Res : Set where
  same : Res
  cell : C.Tm → Res
  fail : Res

module Translate (Γ : O.Ctx) where
  open C

  Γᶜ : Ctx
  Γᶜ = closeCtx Γ

  data K3 : Set where
    isAll isLam isLeg other : K3

  kindOf : Tm → K3
  kindOf (bnd (brep kAll _ , _ , _) _ _ _) = isAll
  kindOf (bnd (brep kLam _ , _ , _) _ _ _) = isLam
  kindOf (bnd (brep kLeg _ , _ , _) _ _ _) = isLeg
  kindOf _                                  = other

  isVar : Tm → Bool
  isVar (var _) = true
  isVar _       = false

  takeA dropA : Nat → Sub → Sub
  takeA p ⟨⟩       = ⟨⟩
  takeA p (σ ,ₛ t) = if lenₛ σ <ℕ p then (takeA p σ ,ₛ t) else takeA p σ
  dropA p ⟨⟩       = ⟨⟩
  dropA p (σ ,ₛ t) = if lenₛ σ <ℕ p then ⟨⟩ else (dropA p σ ,ₛ t)

  -- The ∀ a leg is about, and the leg's model.
  allOf : Tm → Tm
  allOf (bnd (brep _ φ′ , p , _) y Δ ts) = bnd (brep kAll φ′ , p , 0) y Δ (takeA p ts)
  allOf t                               = t

  modelOf : Tm → Sub
  modelOf (bnd (_ , p , _) _ _ ts) = dropA p ts
  modelOf _                        = ⟨⟩

  -- A Λ's weight and target, read off its checked type.
  wtOf tgOf : Tm → Tm
  wtOf t = go (fromMaybe ⋆ (tyOf Γᶜ t))
    where
    go : Ty → Tm
    go (arr _ w _) = w
    go ⋆           = var 0
  tgOf t = go (fromMaybe ⋆ (tyOf Γᶜ t))
    where
    go : Ty → Tm
    go (arr _ _ u) = u
    go ⋆           = var 0

  binder : K3 → K3 → Tm → Tm → Res
  binder isAll isAll t₁ t₂ = cell (Cmp.φ Γ t₁ t₂)
  binder isLam isLam t₁ t₂ =
    if (wtOf t₁ ==Tm wtOf t₂) ∧ isVar (wtOf t₁)
    then cell (Cmp.LamClause.θ Γ (tgOf t₁) (tgOf t₂) (wtOf t₁) t₁ t₂)
    else fail
  binder isLeg isLeg t₁ t₂ =
    if modelOf t₁ ==Sub modelOf t₂
    then cell (Cmp.βOfI Γ (allOf t₁) (allOf t₂) (allOf t₁) (allOf t₂) (modelOf t₁))
    else fail
  binder _ _ _ _ = fail

  step : Maybe (Sel × Sub) → Tm → Tm → Res → Maybe (Sel × Sub)
  step (just (Y , ρ)) a b same     = just (Y ◂ false , Cy.liftOne ρ a a a false)
  step (just (Y , ρ)) a b (cell c) = just (Y ◂ true , Cy.liftOne ρ a b c true)
  step _              _ _ _        = nothing

  cohRes : Ctx → Ty → Maybe (Sel × Sub) → Res
  cohRes Q B (just (Y , ρ)) = cell (Cy.fillK Q B Y [ ρ ]tm)
  cohRes Q B nothing        = fail

  mutual
    cmpTm : Tm → Tm → Res
    cmpTm t₁ t₂ = if t₁ ==Tm t₂ then same else go t₁ t₂

    go : Tm → Tm → Res
    go (coh Q B γ₁) (coh Q′ B′ γ₂) =
      if (Q ==Ctx Q′) ∧ (B ==Ty B′) then cohRes Q B (cmpArgs γ₁ γ₂) else fail
    go (bnd b₁ y₁ Δ₁ ts₁) (bnd b₂ y₂ Δ₂ ts₂) =
      binder (kindOf (bnd b₁ y₁ Δ₁ ts₁)) (kindOf (bnd b₂ y₂ Δ₂ ts₂)) (bnd b₁ y₁ Δ₁ ts₁) (bnd b₂ y₂ Δ₂ ts₂)
    go _ _ = fail

    cmpArgs : Sub → Sub → Maybe (Sel × Sub)
    cmpArgs ⟨⟩         ⟨⟩         = just (◇ , ⟨⟩)
    cmpArgs (γ₁ ,ₛ a)  (γ₂ ,ₛ b)  = step (cmpArgs γ₁ γ₂) a b (cmpTm a b)
    cmpArgs _          _          = nothing
