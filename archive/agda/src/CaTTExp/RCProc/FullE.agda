------------------------------------------------------------------------
-- Two full parallel terms over a pasting context are connected both
-- ways, along any substitution (ledger C1d, Theorem A pieces A1 (b),
-- (c), (d); notes/rc-generator.md stage 3c plan).
--
-- If Δ ⊢ps and u, v : A over Δ each use every variable of Δ (with A),
-- the coherence rule gives coh Δ (arr A u v) and coh Δ (arr A v u),
-- and pulling back along Γ ⊢ σ : Δ gives
--
--   fullE : Eqv Γ (A[σ]) (u[σ]) (v[σ]).
--
-- `fullE-cov` takes the covering condition (every level of Δ occurs in
-- u or A) in place of the decided fullness, via LemmaGCoh.full-intro.
------------------------------------------------------------------------
module CaTTExp.RCProc.FullE where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.GraphFillerTotal.Chains using (_<_; _∈_)
open import CaTTExp.RCProc.Glue3Eqv using (Eqv)
open import CaTTExp.RCProc.LemmaGCoh using (full-intro)

private
  ∨-inl : ∀ {a b} → T a → T (a ∨ b)
  ∨-inl {true} _ = tt

  ∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-intro {true} {true} _ _ = tt

Full : Ctx → Tm → Ty → Bool
Full Δ u A = ≈? (fvTmTy u A) (varsCtx Δ)

-- The coherence u ⇛ v over Δ, pulled back along σ.
fullCell : Ctx → Ty → Tm → Tm → Sub → Tm
fullCell Δ A u v σ = coh Δ (arr A u v) σ

fullCell-wf : ∀ {Δ A u v Γ σ} → Δ ⊢ps → Δ ⊢ctx → Δ ⊢tm u ∶ A → Δ ⊢tm v ∶ A →
              T (Full Δ u A) → T (Full Δ v A) → Γ ⊢sub σ ∶ Δ →
              Γ ⊢tm fullCell Δ A u v σ ∶ arr (A [ σ ]ty) (u [ σ ]tm) (v [ σ ]tm)
fullCell-wf p w du dv fu fv s = coh-wf p w (arr-wf du dv) (∨-inl (∧-intro fu fv)) s

fullE : ∀ {Δ A u v Γ σ} → Δ ⊢ps → Δ ⊢ctx → Δ ⊢tm u ∶ A → Δ ⊢tm v ∶ A →
        T (Full Δ u A) → T (Full Δ v A) → Γ ⊢sub σ ∶ Δ →
        Eqv Γ (A [ σ ]ty) (u [ σ ]tm) (v [ σ ]tm)
fullE {Δ} {A} {u} {v} {σ = σ} p w du dv fu fv s =
  (fullCell Δ A u v σ , fullCell-wf p w du dv fu fv s) ,
  (fullCell Δ A v u σ , fullCell-wf p w dv du fv fu s)

fullE-cov : ∀ {Δ A u v Γ σ} → Δ ⊢ps → Δ ⊢ctx → (du : Δ ⊢tm u ∶ A) → (dv : Δ ⊢tm v ∶ A) →
            (∀ i → i < len Δ → i ∈ fvTmTy u A) → (∀ i → i < len Δ → i ∈ fvTmTy v A) →
            Γ ⊢sub σ ∶ Δ → Eqv Γ (A [ σ ]ty) (u [ σ ]tm) (v [ σ ]tm)
fullE-cov p w du dv cu cv s = fullE p w du dv (full-intro du cu) (full-intro dv cv) s
