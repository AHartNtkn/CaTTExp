------------------------------------------------------------------------
-- The top-reversed naturality component of a coherence, in binder
-- syntax (for SUB, ledger S64(c⁗)(ii⁗)(1), components at 1-cells).
--
-- CaTTExp.Naturality.LaxSideExamples evaluates the lax kernel's side
-- condition on a whisker's cylinder context Q↑Y: the pseudo cylinder
-- a_c ⇛ b_c (C1d's direction) is not formable there, while the
-- reverse b_c ⇛ a_c is, as an operation (opCaseC), so it is
-- invertible only through (OP-inv). This module provides that reverse
-- cell as a family of single coherences,
--
--   K₁T Q B Y  =  coh (Q↑Y) (b_c ⇛ a_c) id          (c = coh Q B id),
--
-- over the cylinder context of CaTTExp.Naturality.DimOne (variable
-- cylinders forward, x↑ : a_x → b_x), and in binder syntax
--
--   cylT D (coh Q B γ)  =  K₁T Q B (mask D γ) [ γ↑ ],
--
-- where γ↑ is Binder.Cyl's forward lift of the arguments (with K₁).
-- Only the top cell is reversed; the arguments' components keep their
-- direction. The type is cylTyT D t A = b_t → a_t, Binder.Cyl's cylTy
-- with its ends swapped.
--
-- The intended reading is j = 1: c a coherence whose relevant
-- components are at 1-cells. For components at higher cells the ends
-- contain lower lax components and this family is not the right one;
-- that case goes through CaTTExp.GrayCtx.Natural (ledger D13).
--
-- The coherence's context and type are read as pure syntax by
-- Binder.PastingFull (every pure term, composites included), not by
-- Binder.Pasting's toPureTy, which accepts only variables in term
-- position and so would send every whisker of dimension ≥ 2 to junk.
--
-- Proved here: substitution by a locally closed σ commutes with cylT
-- and cylTyT, and both are scoped when the datum and the input are
-- (from CaTTExp.Binder.CylLaws). No typing proof is given: the side
-- condition is checked on the example in LaxSideExamples, by
-- evaluation.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
open import CaTTExp.Naturality.Raw using (Sel; cnt)
open import CaTTExp.Naturality.DimOne using (K₁; clean-sc; sc-complete)
open import CaTTExp.Naturality.DimOneTop using (K₁T; K₁Traw)

module CaTTExp.Binder.CylTop (𝕊 : Signature) where

------------------------------------------------------------------------
-- Binder syntax.

open Signature 𝕊
open import CaTTExp.Binder.SyntaxLemmas K B
open import CaTTExp.Binder.Pasting 𝕊 using (embTm)
open import CaTTExp.Binder.PastingFull 𝕊 using (toPureF; toPureTyF)
open import CaTTExp.Binder.Cyl 𝕊 K₁
  using (Datum; mm; mp; th; touched; mask; liftS; junk; cylTy; TP; aT)
open import CaTTExp.Binder.CylLaws 𝕊 K₁
  using (lenₛ-liftS; module Subst; module Scope)
open import CaTTExp.Binder.CylOne 𝕊 using (K₁-scB; sc-embTm)

swapTy : Ty → Ty
swapTy ⋆           = ⋆
swapTy (arr A a b) = arr A b a

fillT : Ctx → Ty → Sel → Tm
fillT Q B Y with toPureF Q | toPureTyF B
... | just Q₀ | just B₀ = embTm (K₁T Q₀ B₀ Y)
... | _       | _       = junk

-- The component of a coherence (other terms: junk).
cylT : Datum → Tm → Tm
cylT D (coh Q B γ) = fillT Q B (mask D γ) [ liftS D γ ]tm
cylT D _           = junk

-- Its type, b_t → a_t.
cylTyT : Datum → Tm → Ty → Ty
cylTyT D t A = swapTy (cylTy D t A)

------------------------------------------------------------------------
-- The family is scoped in the cylinder context.

K₁T-sc : ∀ Q B Y → T (scTm? (cnt Y) (embTm (K₁T Q B Y)))
K₁T-sc Q B Y =
  subst T (sym (trans (sc-embTm _ (K₁T Q B Y))
                      (sc-complete _ (K₁T Q B Y) (clean-sc (cnt Y) (K₁Traw Q B Y))))) tt

fillT-sc : ∀ Q B Y → T (scTm? (cnt Y) (fillT Q B Y))
fillT-sc Q B Y with toPureF Q | toPureTyF B
... | just Q₀  | just B₀  = K₁T-sc Q₀ B₀ Y
... | just _   | nothing  = tt
... | nothing  | _        = tt

fillT-sc′ : ∀ D Q B γ → T (scTm? (lenₛ (liftS D γ)) (fillT Q B (mask D γ)))
fillT-sc′ D Q B γ =
  subst (λ m → T (scTm? m (fillT Q B (mask D γ)))) (sym (lenₛ-liftS D γ)) (fillT-sc Q B (mask D γ))

------------------------------------------------------------------------
-- Substitution (σ locally closed; D′ is D with σ applied, Subst.Rel).

module SubstT (σ : Sub) (l : LC σ) where
  open Subst σ l using (Rel; mask-[]; liftS-[]; cylTy-[])

  module _ {D D′ : Datum} (R : Rel D D′) where

    cylT-[] : ∀ Q B γ → cylT D (coh Q B γ) [ σ ]tm ≡ cylT D′ (coh Q B γ [ σ ]tm)
    cylT-[] Q B γ =
      trans (assoc-tm (fillT Q B (mask D γ)) (liftS D γ) σ (fillT-sc′ D Q B γ))
            (cong₂ (λ Y τ → fillT Q B Y [ τ ]tm) (sym (mask-[] R γ)) (liftS-[] K₁-scB R γ))

    cylTyT-[] : ∀ t A → cylTyT D t A [ σ ]ty ≡ cylTyT D′ (t [ σ ]tm) (A [ σ ]ty)
    cylTyT-[] t A = cong swapTy (cylTy-[] K₁-scB R t A)

------------------------------------------------------------------------
-- Scoping.

module ScopeT (n : Nat) (D : Datum) (pmm : T (scSub? n (mm D))) (pmp : T (scSub? n (mp D)))
              (pth : ∀ i → T (scTm? n (th D i))) where
  open Scope n K₁-scB using (liftS-sc; cylTy-sc)

  cylT-sc : ∀ t → T (scTm? n t) → T (scTm? n (cylT D t))
  cylT-sc (coh Q B γ)   p = sc-tm[] (fillT Q B (mask D γ)) (liftS D γ) (fillT-sc′ D Q B γ)
                                    (liftS-sc D pmm pmp pth γ p)
  cylT-sc (var _)       _ = tt
  cylT-sc (bvar _ _)    _ = tt
  cylT-sc (cst _)       _ = tt
  cylT-sc (bnd _ _ _ _) _ = tt

  cylTyT-sc : ∀ t A → T (scTm? n t) → T (scTy? n A) → T (scTy? n (cylTyT D t A))
  cylTyT-sc t A pt pA =
    let (pX , q) = T∧ {scTy? n (TP D (dim A) A)} (cylTy-sc D pmm pmp pth t A pt pA)
        (pa , pb) = T∧ {scTm? n (aT D t A)} q
    in ∧T pX (∧T pb pa)
