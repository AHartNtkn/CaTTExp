------------------------------------------------------------------------
-- Typing for CaTT with heads (notes/opaque-definitions.md §3).
--
-- Parameters: the pasting predicate `ps`, the side condition `side` of
-- the coh rule, a mark judgment `mark` (as in CaTTExp.Binder.TypingWith:
-- a substitution into a marked entry needs the marks), and the list I
-- of head interfaces (Δⱼ, Bⱼ). The head rule is
--
--      lookupI I j ≡ just (Δ , B)     Γ ⊢ σ ∶ Δ
--      ───────────────────────────────────────── (hd)
--                Γ ⊢ hd j σ ∶ B[σ]
--
-- which is CaTTExp.Ops.Typing's op-wf with heads named by index. A
-- sealed definition is an entry of I whose body was checked once; the
-- rules never read the body, so a client derivation depends on I only.
-- The coh rule requires its context and type head-free (spec §1.4, S69;
-- here also free of empty-arity heads, see Syntax.hfTy).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Opaque.Syntax as S

module CaTTExp.Opaque.Typing
  (Mark : Set)
  (ps   : S.Ctx Mark → Bool)
  (side : S.Ctx Mark → S.Ty Mark → S.Tm Mark → S.Tm Mark → Bool)
  (mark : S.Ctx Mark → Mark → S.Tm Mark → Bool)
  (I    : List (S.Ctx Mark × S.Ty Mark))
  where

open S Mark

marksOK : Ctx → List Mark → Tm → Bool
marksOK Γ ms t = all (λ m → mark Γ m t) ms

infix 4 _⊢ctx _⊢ty_ _⊢tm_∶_ _⊢sub_∶_

mutual
  data _⊢ctx : Ctx → Set where
    ε-wf : ε ⊢ctx
    ▸-wf : ∀ {Γ ms A} → Γ ⊢ctx → Γ ⊢ty A → Γ ▸[ ms ] A ⊢ctx

  data _⊢ty_ (Γ : Ctx) : Ty → Set where
    ⋆-wf   : Γ ⊢ctx → Γ ⊢ty ⋆
    arr-wf : ∀ {A t u} → Γ ⊢tm t ∶ A → Γ ⊢tm u ∶ A → Γ ⊢ty arr A t u

  data _⊢tm_∶_ (Γ : Ctx) : Tm → Ty → Set where
    var-wf : ∀ {i A} → Γ ⊢ctx → lookup Γ i ≡ just A → Γ ⊢tm var i ∶ A
    coh-wf : ∀ {Δ A t u σ} →
             T (ps Δ) → T (hfCtx Δ) → T (hfTy (arr A t u)) →
             Δ ⊢ctx → Δ ⊢ty arr A t u →
             T (side Δ A t u) →
             Γ ⊢sub σ ∶ Δ →
             Γ ⊢tm coh Δ (arr A t u) σ ∶ (arr A t u) [ σ ]ty
    hd-wf  : ∀ {j Δ B σ} → lookupI I j ≡ just (Δ , B) → Γ ⊢sub σ ∶ Δ →
             Γ ⊢tm hd j σ ∶ B [ σ ]ty

  data _⊢sub_∶_ (Γ : Ctx) : Sub → Ctx → Set where
    ⟨⟩-wf : Γ ⊢ctx → Γ ⊢sub ⟨⟩ ∶ ε
    ,-wf  : ∀ {σ Δ t ms A} → Γ ⊢sub σ ∶ Δ → Γ ⊢tm t ∶ A [ σ ]ty →
            T (marksOK Γ ms t) →
            Γ ⊢sub σ ,ₛ t ∶ Δ ▸[ ms ] A
