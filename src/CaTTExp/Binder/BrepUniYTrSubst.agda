------------------------------------------------------------------------
-- S52(b4) step 1 for uni_y (notes/brep-type-preservation.md):
-- BrepUniYTr's image of uni_y commutes with substituting the
-- parameters, for a closed telescope Δ (no parameters) and a generic
-- cell scoped in its argument context. The generic context ΓB Δ is
-- openTel 0 (Δ ⧺ …): it has no room for parameters of Δ, so the image
-- is only meant for closed telescopes (see the note).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.BrepInitCohExamples using (𝕊)
open import CaTTExp.Binder.Signature

module CaTTExp.Binder.BrepUniYTrSubst where

open Signature 𝕊
open import CaTTExp.Binder.SyntaxLemmas K B

closed-tel : ∀ Δ σ → T (scTel? 0 Δ) → Δ [ σ ]tel ≡ Δ
closed-tel ε             σ _ = refl
closed-tel (Δ ▸[ ms ] A) σ p =
  let (a , b) = T∧ {scTel? 0 Δ} p in cong₂ (λ Δ′ A′ → Δ′ ▸[ ms ] A′) (closed-tel Δ σ a) (closed-ty A σ b)

-- uni_y's image (BrepUniYTr.uniYB y Δ ts) is by definition G [ ts ]tm
-- for the generic cell G := UG.uniYTm Δ y (ΓB Δ) (memoOf Δ y), which
-- depends on Δ only. So at a closed Δ (where Δ [ σ ]tel ≡ Δ, by
-- closed-tel) the image commutes with σ exactly when G is scoped in
-- lenₛ ts, by assoc-tm. Stated for an arbitrary G: Agda's conversion
-- check unfolds the generic cell when the statement names it (it
-- exhausts 9 GB), so the instance at BrepUniYTr's G is by definition,
-- not type-checked here. For a Δ with parameters, scoping alone does
-- not make the image correct (ledger S52 (b4)(i)).
inst-[] : ∀ σ (G : Tm) ts → T (scTm? (lenₛ ts) G) → G [ ts ∘ σ ]tm ≡ G [ ts ]tm [ σ ]tm
inst-[] σ G ts p = sym (assoc-tm G ts σ p)
