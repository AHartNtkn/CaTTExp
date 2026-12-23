------------------------------------------------------------------------
-- Plain CaTT's side condition (Finster–Mimram) on the syntax with
-- binders, as in CaTTExp.Typing: the instance of
-- CaTTExp.Binder.TypingWith used by the examples.
--
-- The variable check alone is only meaningful for head-free types: a
-- head (a binder occurrence, HonestHeads) is a former of the
-- signature, not a cell of the pasting context, so the coherence rule
-- says nothing about it. Without a further premise the variable check
-- accepts, over (x : ⋆), the "coherence" π₁ → π₂ : lim[x,x] → x
-- between the two projections, which has no interpretation in Set
-- (ledger S69; CaTTExp.Binder.CohHeadFree records the defect and the
-- repair). So `cattSide` also asks that the coherence's own context
-- and type contain no binder occurrence and no bound variable
-- (spec §1.4, "Head-free types"). This is stricter than the spec's
-- wording: every binder occurrence is rejected, heads of empty arity
-- (e.g. lim over the empty diagram) included. A constant `cst k` is
-- accepted only if its type is closed (`scTy? 0 (ty k)`): the spec
-- makes every constant's type closed, but the Signature record does
-- not enforce it, so the check is made here, where it matters (ledger
-- S70). With that, constants never occur in a typable coherence type
-- at all (CaTTExp.Binder.CohConstFree), so allowing them adds
-- nothing.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature

module CaTTExp.Binder.Typing (𝕊 : Signature) where

open Signature 𝕊

-- No binder occurrence, no bound variable and no constant with an open
-- type, anywhere (the context and type of a nested coherence included).
mutual
  bfTy : Ty → Bool
  bfTy ⋆           = true
  bfTy (arr A t u) = bfTy A ∧ bfTm t ∧ bfTm u

  bfTm : Tm → Bool
  bfTm (var _)       = true
  bfTm (bvar _ _)    = false
  bfTm (coh Δ A σ)   = bfCtx Δ ∧ bfTy A ∧ bfSub σ
  bfTm (cst k)       = scTy? 0 (ty k)
  bfTm (bnd _ _ _ _) = false

  bfCtx : Ctx → Bool
  bfCtx ε             = true
  bfCtx (Δ ▸[ _ ] A)  = bfCtx Δ ∧ bfTy A

  bfSub : Sub → Bool
  bfSub ⟨⟩       = true
  bfSub (σ ,ₛ t) = bfSub σ ∧ bfTm t

-- The coherence's own data (context and type) is head-free.
headFree : Ctx → Ty → Tm → Tm → Bool
headFree Δ A t u = bfCtx Δ ∧ bfTy (arr A t u)

isCoh : Ctx → Ty → Tm → Tm → Bool
isCoh Γ A t u = ≈? (fvTmTy t A) (varsCtx Γ) ∧ ≈? (fvTmTy u A) (varsCtx Γ)

isOp : Ctx → Ty → Tm → Tm → Bool
isOp Γ A t u = ≈? (fvTmTy t A) (∂⁻ Γ) ∧ ≈? (fvTmTy u A) (∂⁺ Γ)

-- The variable check alone (the side condition before S69's repair).
-- Not a side condition of any kernel instance; kept so that the defect
-- can be stated (CaTTExp.Binder.CohHeadFree).
varSide : Ctx → Ty → Tm → Tm → Bool
varSide Δ A t u = isCoh Δ A t u ∨ isOp Δ A t u

cattSide : Ctx → Ty → Tm → Tm → Bool
cattSide Δ A t u = headFree Δ A t u ∧ varSide Δ A t u

-- Marks are judged by rule (MARK) alone (CaTTExp.Binder.VarMark): only
-- a variable with that mark has it.
open import CaTTExp.Binder.TypingWith 𝕊 cattSide varMark public
