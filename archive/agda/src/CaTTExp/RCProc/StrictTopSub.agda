------------------------------------------------------------------------
-- The syntactic top chain under substitution (ledger C1d).
--
-- `topT-sub`: topT (t [ σ ]tm) ≡ cmT σ (topT t) for t scoped in σ:
-- the top chain of t[σ] replaces each variable v of t's top chain by
-- the top chain of σ's entry at v.
------------------------------------------------------------------------
module CaTTExp.RCProc.StrictTopSub where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Strict.Bag using (Bag; ++-assocL)
open import CaTTExp.RCProc.StrictTop using (topT; topAt; cmT)
import CaTTExp.Subst ∅ cattSide as Sb
open import CaTTExp.Strict.PsFacts ∅ using (Wb)

cmT-++ : ∀ σ X Y → cmT σ (X ++ Y) ≡ cmT σ X ++ cmT σ Y
cmT-++ σ []                  Y = refl
cmT-++ σ ((v ∷ []) ∷ X)      Y = trans (cong (topAt σ v ++_) (cmT-++ σ X Y)) (sym (++-assocL (topAt σ v) (cmT σ X) (cmT σ Y)))
cmT-++ σ ([] ∷ X)            Y = cmT-++ σ X Y
cmT-++ σ ((v ∷ w ∷ ws) ∷ X)  Y = cmT-++ σ X Y

lenₛ-∘ : ∀ τ σ → lenₛ (τ ∘ σ) ≡ lenₛ τ
lenₛ-∘ ⟨⟩       σ = refl
lenₛ-∘ (τ ,ₛ t) σ = cong suc (lenₛ-∘ τ σ)

topAt-lk : ∀ σ v → T (v <ℕ lenₛ σ) → topAt σ v ≡ topT (lookupₛ σ v)
topAt-lk (σ ,ₛ t) v p with v ==ℕ lenₛ σ in e
... | true  = refl
... | false = topAt-lk σ v (lt v (lenₛ σ) p e)
  where
  lt : ∀ v n → T (v <ℕ suc n) → (v ==ℕ n) ≡ false → T (v <ℕ n)
  lt zero    zero    _ ()
  lt zero    (suc n) _ _ = tt
  lt (suc v) (suc n) p e′ = lt v n p e′

mutual
  topT-sub : ∀ σ t → Sb.ScTm (lenₛ σ) t → topT (t [ σ ]tm) ≡ cmT σ (topT t)
  topT-sub σ (var i)             p = sym (trans (cong (topAt σ i ++_) refl) (trans (++-[] (topAt σ i)) (topAt-lk σ i p)))
    where
    ++-[] : ∀ (X : Bag) → X ++ [] ≡ X
    ++-[] []      = refl
    ++-[] (x ∷ X) = cong (x ∷_) (++-[] X)
  topT-sub σ (coh Δ ⋆ τ)         p = refl
  topT-sub σ (coh Δ (arr A _ _) τ) p with suc (dim A) ==ℕ dimCtx Δ
  ... | true  = cmT-∘ τ σ (Wb Δ (dimCtx Δ)) p
  ... | false = refl
  topT-sub σ (cst ()) p

  -- cmT (τ ∘ σ) W ≡ cmT σ (cmT τ W).
  cmT-∘ : ∀ τ σ W → Sb.ScSub (lenₛ σ) τ → cmT (τ ∘ σ) W ≡ cmT σ (cmT τ W)
  cmT-∘ τ σ []                 p = refl
  cmT-∘ τ σ ((v ∷ []) ∷ W)     p =
    trans (cong₂ _++_ (topAt-∘ τ σ v p) (cmT-∘ τ σ W p)) (sym (cmT-++ σ (topAt τ v) (cmT τ W)))
  cmT-∘ τ σ ([] ∷ W)           p = cmT-∘ τ σ W p
  cmT-∘ τ σ ((v ∷ w ∷ ws) ∷ W) p = cmT-∘ τ σ W p

  topAt-∘ : ∀ τ σ v → Sb.ScSub (lenₛ σ) τ → topAt (τ ∘ σ) v ≡ cmT σ (topAt τ v)
  topAt-∘ ⟨⟩       σ v p       = refl
  topAt-∘ (τ ,ₛ t) σ v (p , q) rewrite lenₛ-∘ τ σ with v ==ℕ lenₛ τ
  ... | true  = topT-sub σ t q
  ... | false = topAt-∘ τ σ v p
