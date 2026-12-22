------------------------------------------------------------------------
-- S52(b4), uni_y item (ii), hypothesis (2): BrepUniYTr's image of
-- uni_y commutes with opening in its arguments,
--
--   opTm d τ (uniYB y D σ) ≡ uniYB y D (opSub d τ σ),
--
-- wherever the generic cell G = UG.uniYTm D y (ΓB D) is locally closed
-- and shallow (no context variable inside a binder telescope:
-- CaTTExp.Binder.SubstOpen). That is the decidable `uYok`, which
-- BrepInitTPAtomsU/UniYRes take (instantiated with uY = uniYB′). Both conditions are syntactic facts
-- about G; at the example telescopes the compiled run
-- tools/agda-run/BrepUniYOpRun.agda evaluates them.
------------------------------------------------------------------------

open import CaTTExp.Prelude
open import CaTTExp.Binder.BrepInitCohExamples using (𝕊)
open import CaTTExp.Binder.Signature

module CaTTExp.Binder.BrepUniYOp where

open Signature 𝕊
open import CaTTExp.Binder.SubstOpen (Signature.K 𝕊) (Signature.B 𝕊) using (shlTm; op-[]tm)
open import CaTTExp.Binder.BrepUniYTr using (ΓB; memoOf)
import CaTTExp.Binder.BrepUniYGen as UG

-- uni_y's generic cell at y over D.
genCell : Ctx → Nat → Tm
genCell D y = UG.uniYTm D y (ΓB D) (memoOf D y)

uYok : Nat → Ctx → Bool
uYok y D = lcTm? 0 (genCell D y) ∧ shlTm (genCell D y)

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt
  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} p = p

  op-++ : ∀ d ts σ τ → opSub d ts (σ ++ₛ τ) ≡ opSub d ts σ ++ₛ opSub d ts τ
  op-++ d ts σ ⟨⟩       = refl
  op-++ d ts σ (τ ,ₛ t) = cong (_,ₛ opTm d ts t) (op-++ d ts σ τ)

-- The image, written through `genCell`: definitionally BrepUniYTr's
-- `uniYB` (uniYB y D σ = genCell D y [ fresh 0 0 ++ₛ σ ]tm by
-- unfolding), stated this way because checking that conversion would
-- make Agda evaluate the generic cell at a symbolic D.
uniYB′ : Nat → Ctx → Sub → Tm
uniYB′ y D σ = genCell D y [ fresh 0 0 ++ₛ σ ]tm

uniYB-op : ∀ y D → T (uYok y D) → ∀ d τ σ → opTm d τ (uniYB′ y D σ) ≡ uniYB′ y D (opSub d τ σ)
uniYB-op y D p d τ σ =
  trans (op-[]tm d τ (fresh 0 0 ++ₛ σ) (genCell D y) (∧-l {lcTm? 0 (genCell D y)} p) (∧-r {lcTm? 0 (genCell D y)} p))
        (cong (λ s → genCell D y [ s ]tm) (op-++ d τ ⟨⟩ σ))
