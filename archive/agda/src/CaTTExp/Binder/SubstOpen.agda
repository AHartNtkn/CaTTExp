------------------------------------------------------------------------
-- Opening commutes with substitution into "shallow" syntax.
--
-- Substitution `t [ σ ]tm` does not shift bound variables: it places
-- σ's terms unchanged wherever t has a context variable, also inside
-- binder telescopes. A bound variable in σ that lands under a binder
-- of t would therefore be captured. A term is *shallow* when its
-- context variables occur only outside binder telescopes (every
-- telescope of a binder occurrence in it is variable-free). For a
-- shallow, locally closed t, σ's terms stay at depth 0, and opening at
-- any depth commutes with substituting:
--
--   opTm d τ (t [ σ ]tm) ≡ t [ opSub d τ σ ]tm.
--
-- Used for uni_y's image G[σ] (ledger S52 (b4), notes/
-- notes/archive/brep-type-preservation.md, uni_y item (ii)).
------------------------------------------------------------------------

open import CaTTExp.Prelude

module CaTTExp.Binder.SubstOpen (K : Set) (B : Set) where

open import CaTTExp.Binder.Syntax K B
open import CaTTExp.Binder.SyntaxLemmas K B using (T∧; lcTel-suc; opTel-lc)

------------------------------------------------------------------------
-- Variable-free and shallow syntax.

mutual
  vfTy : Ty → Bool
  vfTy ⋆           = true
  vfTy (arr A t u) = vfTy A ∧ vfTm t ∧ vfTm u

  vfTm : Tm → Bool
  vfTm (var _)       = false
  vfTm (bvar _ _)    = true
  vfTm (coh _ _ σ)   = vfSub σ
  vfTm (cst _)       = true
  vfTm (bnd _ _ Δ σ) = vfTel Δ ∧ vfSub σ

  vfTel : Ctx → Bool
  vfTel ε            = true
  vfTel (Δ ▸[ _ ] A) = vfTel Δ ∧ vfTy A

  vfSub : Sub → Bool
  vfSub ⟨⟩       = true
  vfSub (σ ,ₛ t) = vfSub σ ∧ vfTm t

mutual
  shlTm : Tm → Bool
  shlTm (var _)       = true
  shlTm (bvar _ _)    = true
  shlTm (coh _ _ σ)   = shlSub σ
  shlTm (cst _)       = true
  shlTm (bnd _ _ Δ σ) = vfTel Δ ∧ shlSub σ

  shlSub : Sub → Bool
  shlSub ⟨⟩       = true
  shlSub (σ ,ₛ t) = shlSub σ ∧ shlTm t

------------------------------------------------------------------------
-- Substitution fixes variable-free syntax.

mutual
  vf-[]ty : ∀ A σ → T (vfTy A) → A [ σ ]ty ≡ A
  vf-[]ty ⋆           σ _ = refl
  vf-[]ty (arr A t u) σ p =
    let (a , q) = T∧ {vfTy A} p ; (b , c) = T∧ {vfTm t} q in
    trans (cong (λ z → arr z (t [ σ ]tm) (u [ σ ]tm)) (vf-[]ty A σ a)) (cong₂ (arr A) (vf-[]tm t σ b) (vf-[]tm u σ c))

  vf-[]tm : ∀ t σ → T (vfTm t) → t [ σ ]tm ≡ t
  vf-[]tm (var _)       σ ()
  vf-[]tm (bvar _ _)    σ _ = refl
  vf-[]tm (coh Γ A τ)   σ p = cong (coh Γ A) (vf-∘ τ σ p)
  vf-[]tm (cst _)       σ _ = refl
  vf-[]tm (bnd b y Δ τ) σ p =
    let (a , q) = T∧ {vfTel Δ} p in cong₂ (bnd b y) (vf-[]tel Δ σ a) (vf-∘ τ σ q)

  vf-[]tel : ∀ Δ σ → T (vfTel Δ) → Δ [ σ ]tel ≡ Δ
  vf-[]tel ε             σ _ = refl
  vf-[]tel (Δ ▸[ ms ] A) σ p =
    let (a , q) = T∧ {vfTel Δ} p in cong₂ (_▸[ ms ]_) (vf-[]tel Δ σ a) (vf-[]ty A σ q)

  vf-∘ : ∀ τ σ → T (vfSub τ) → τ ∘ σ ≡ τ
  vf-∘ ⟨⟩       σ _ = refl
  vf-∘ (τ ,ₛ t) σ p =
    let (a , q) = T∧ {vfSub τ} p in cong₂ _,ₛ_ (vf-∘ τ σ a) (vf-[]tm t σ q)

------------------------------------------------------------------------
-- Opening and lookup.

lenₛ-op : ∀ d ts σ → lenₛ (opSub d ts σ) ≡ lenₛ σ
lenₛ-op d ts ⟨⟩       = refl
lenₛ-op d ts (σ ,ₛ _) = cong suc (lenₛ-op d ts σ)

lookup-op : ∀ d τ σ i → opTm d τ (lookupₛ σ i) ≡ lookupₛ (opSub d τ σ) i
lookup-op d τ ⟨⟩       i = refl
lookup-op d τ (σ ,ₛ t) i rewrite lenₛ-op d τ σ with i ==ℕ lenₛ σ
... | true  = refl
... | false = lookup-op d τ σ i

private
  lcTel-at : ∀ d Δ → T (lcTel? 1 Δ) → T (lcTel? (suc d) Δ)
  lcTel-at zero    Δ p = p
  lcTel-at (suc d) Δ p = lcTel-suc Δ (lcTel-at d Δ p)

------------------------------------------------------------------------
-- The commutation.

mutual
  op-[]tm : ∀ d τ σ t → T (lcTm? 0 t) → T (shlTm t) → opTm d τ (t [ σ ]tm) ≡ t [ opSub d τ σ ]tm
  op-[]tm d τ σ (var i)       _ _ = lookup-op d τ σ i
  op-[]tm d τ σ (bvar _ _)    () _
  op-[]tm d τ σ (coh Γ A ρ)   l s = cong (coh Γ A) (op-∘ d τ σ ρ l s)
  op-[]tm d τ σ (cst _)       _ _ = refl
  op-[]tm d τ σ (bnd b y Δ ρ) l s =
    let (lΔ , lρ) = T∧ {lcTel? 1 Δ} l ; (vΔ , sρ) = T∧ {vfTel Δ} s in
    cong₂ (bnd b y)
      (trans (cong (opTel (suc d) (shSub 0 τ)) (vf-[]tel Δ σ vΔ))
             (trans (opTel-lc (suc d) (shSub 0 τ) Δ (lcTel-at d Δ lΔ)) (sym (vf-[]tel Δ (opSub d τ σ) vΔ))))
      (op-∘ d τ σ ρ lρ sρ)

  op-∘ : ∀ d τ σ ρ → T (lcSub? 0 ρ) → T (shlSub ρ) → opSub d τ (ρ ∘ σ) ≡ ρ ∘ opSub d τ σ
  op-∘ d τ σ ⟨⟩       _ _ = refl
  op-∘ d τ σ (ρ ,ₛ t) l s =
    let (lρ , lt) = T∧ {lcSub? 0 ρ} l ; (sρ , st) = T∧ {shlSub ρ} s in
    cong₂ _,ₛ_ (op-∘ d τ σ ρ lρ sρ) (op-[]tm d τ σ t lt st)
