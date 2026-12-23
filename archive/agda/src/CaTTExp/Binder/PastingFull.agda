------------------------------------------------------------------------
-- The full partial inverse of the embedding of pure syntax.
--
-- CaTTExp.Binder.Pasting's toPure/toPureTy accept only variables in
-- term position. That is enough for pasting contexts, but not for the
-- type of a coherence such as the whisker wK 0 1, whose ends are
-- composites. This module accepts every term of pure CaTT syntax
-- (variables and coherences over unmarked contexts, recursively), and
-- proves it sound: a successful result embeds back to the input.
-- CaTTExp.Binder.CylTop uses it to read a coherence's context and type
-- as pure syntax.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
import CaTTExp.Pure as P

module CaTTExp.Binder.PastingFull (𝕊 : Signature) where

open Signature 𝕊
open import CaTTExp.Binder.Pasting 𝕊 using (embTy; embTm; embCtx; embSub)

mutual
  toPureTmF : Tm → Maybe P.Tm
  toPureTmF (var i)       = just (P.var i)
  toPureTmF (coh Q B γ)   =
    toPureF Q >>= λ Q₀ → toPureTyF B >>= λ B₀ → toPureSubF γ >>= λ γ₀ → just (P.coh Q₀ B₀ γ₀)
  toPureTmF (bvar _ _)    = nothing
  toPureTmF (cst _)       = nothing
  toPureTmF (bnd _ _ _ _) = nothing

  toPureTyF : Ty → Maybe P.Ty
  toPureTyF ⋆           = just P.⋆
  toPureTyF (arr A t u) =
    toPureTyF A >>= λ A₀ → toPureTmF t >>= λ t₀ → toPureTmF u >>= λ u₀ → just (P.arr A₀ t₀ u₀)

  toPureF : Ctx → Maybe P.Ctx
  toPureF ε                 = just P.ε
  toPureF (Γ ▸[ [] ] A)     = toPureF Γ >>= λ Γ₀ → toPureTyF A >>= λ A₀ → just (Γ₀ P.▸ A₀)
  toPureF (Γ ▸[ _ ∷ _ ] A)  = nothing

  toPureSubF : Sub → Maybe P.Sub
  toPureSubF ⟨⟩       = just P.⟨⟩
  toPureSubF (γ ,ₛ t) = toPureSubF γ >>= λ γ₀ → toPureTmF t >>= λ t₀ → just (γ₀ P.,ₛ t₀)

private
  bind-just : ∀ {a b} {A : Set a} {Z : Set b} (m : Maybe A) (f : A → Maybe Z) {z} →
              (m >>= f) ≡ just z → Σ A λ x → (m ≡ just x) × (f x ≡ just z)
  bind-just (just x) f e = x , refl , e

mutual
  toPureTmF-sound : ∀ t {t₀} → toPureTmF t ≡ just t₀ → embTm t₀ ≡ t
  toPureTmF-sound (var i) refl = refl
  toPureTmF-sound (coh Q B γ) e with bind-just (toPureF Q) _ e
  ... | Q₀ , eQ , e₁ with bind-just (toPureTyF B) _ e₁
  ... | B₀ , eB , e₂ with bind-just (toPureSubF γ) _ e₂
  ... | γ₀ , eγ , refl
    rewrite toPureF-sound Q eQ | toPureTyF-sound B eB | toPureSubF-sound γ eγ = refl
  toPureTmF-sound (bvar _ _) ()
  toPureTmF-sound (cst _) ()
  toPureTmF-sound (bnd _ _ _ _) ()

  toPureTyF-sound : ∀ A {A₀} → toPureTyF A ≡ just A₀ → embTy A₀ ≡ A
  toPureTyF-sound ⋆ refl = refl
  toPureTyF-sound (arr A t u) e with bind-just (toPureTyF A) _ e
  ... | A₀ , eA , e₁ with bind-just (toPureTmF t) _ e₁
  ... | t₀ , et , e₂ with bind-just (toPureTmF u) _ e₂
  ... | u₀ , eu , refl
    rewrite toPureTyF-sound A eA | toPureTmF-sound t et | toPureTmF-sound u eu = refl

  toPureF-sound : ∀ Γ {Γ₀} → toPureF Γ ≡ just Γ₀ → embCtx Γ₀ ≡ Γ
  toPureF-sound ε refl = refl
  toPureF-sound (Γ ▸[ [] ] A) e with bind-just (toPureF Γ) _ e
  ... | Γ₀ , eΓ , e₁ with bind-just (toPureTyF A) _ e₁
  ... | A₀ , eA , refl rewrite toPureF-sound Γ eΓ | toPureTyF-sound A eA = refl
  toPureF-sound (Γ ▸[ _ ∷ _ ] A) ()

  toPureSubF-sound : ∀ γ {γ₀} → toPureSubF γ ≡ just γ₀ → embSub γ₀ ≡ γ
  toPureSubF-sound ⟨⟩ refl = refl
  toPureSubF-sound (γ ,ₛ t) e with bind-just (toPureSubF γ) _ e
  ... | γ₀ , eγ , e₁ with bind-just (toPureTmF t) _ e₁
  ... | t₀ , et , refl rewrite toPureSubF-sound γ eγ | toPureTmF-sound t et = refl
