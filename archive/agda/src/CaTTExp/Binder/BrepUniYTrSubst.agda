------------------------------------------------------------------------
-- S52(b4) step 1 for uni_y (notes/archive/brep-type-preservation.md):
-- BrepUniYTr's image of uni_y commutes with substituting the
-- parameters, for a closed telescope Δ (no parameters) and a generic
-- cell scoped in its argument context. A Δ with parameters uses
-- BrepUniYTr's `uniYBp Γp`, whose generic context starts with the
-- ambient context Γp; substituting Γp's variables changes Γp and Δ, so
-- that case is not covered by this lemma (see the note).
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
-- not type-checked here. The parameter case (`uniYBp Γp`) is not
-- covered: there σ also acts on Γp and Δ (ledger S52 (b4)(i)).
inst-[] : ∀ σ (G : Tm) ts → T (scTm? (lenₛ ts) G) → G [ ts ∘ σ ]tm ≡ G [ ts ]tm [ σ ]tm
inst-[] σ G ts p = sym (assoc-tm G ts σ p)
