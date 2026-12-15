------------------------------------------------------------------------
-- presP5ω plus the whole unary family (S50 (b), step 3): every left and
-- right variation varOp side k (n+1) of the top-cut square, at every
-- cut k and every number of variations, i.e. in every degree. The
-- strict chain tables are a model (chainModelU), by the all-degree
-- lemmas of UnaryRaiseChain, so ≐ in F_presUω(Γ) implies equal chain
-- tables (sound≗U).
------------------------------------------------------------------------
module CaTTExp.Uniform.UnaryRaisePres where

open import CaTTExp.Prelude
open import CaTTExp.Join.Finite using (_∈L_; here; there)
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂)
import CaTTExp.Uniform.SigP as S
open import CaTTExp.Uniform.FreeAll
open import CaTTExp.Uniform.FreeChain
open import CaTTExp.Uniform.FreeChainP4 using (module ChainP5)
open import CaTTExp.Uniform.UnaryRaiseChain using (module LeftFamily; module RightFamily)

-- the n-th variation for n ≥ 1 (n = 0 is the square itself, in IsSquare)
IsVar : S.OpSpec → Set
IsVar o = Σ Bool (λ b → Σ Nat (λ k → Σ Nat (λ n → o ≡ S.varOp b k (suc n))))

presUω : Pres
presUω = record
  { Op = λ o → Pres.Op presP5ω o ⊎ IsVar o
  ; Eq = Pres.Eq presP5ω
  }

module ChainU (GS : GenSet) (genTab : Nat → Nat → Tab)
  (gsrc-ok : ∀ {n i} → GenSet.G GS (suc n) i →
             Eval.ev genTab (sF (suc n) (gen (suc n) i)) ≗ Eval.ev genTab (GenSet.gs GS i))
  (gtgt-ok : ∀ {n i} → GenSet.G GS (suc n) i →
             Eval.ev genTab (tF (suc n) (gen (suc n) i)) ≗ Eval.ev genTab (GenSet.gt GS i))
  where
  open Eval genTab
  open Chain GS genTab gsrc-ok gtgt-ok using (cellV; ρ[_]; evM; toS)
  open ChainP5 GS genTab gsrc-ok gtgt-ok using (chainModelP5)
  module M5 = Models presP5ω GS
  open Models presUω GS
  open Free presUω GS

  chainModelU : Model
  chainModelU = record
    { M = Tab ; _≈_ = _≗_ ; ≈-refl = ≗-refl ; ≈-sym = ≗-sym ; ≈-trans = ≗-trans ; ev = evM
    ; def-gen = λ _ → tt ; def-s = λ _ _ → tt ; def-t = λ _ _ → tt ; def-op = λ _ _ _ _ → tt
    ; cong-s = λ {n} e → trunc-≗ (n ∸ 1) false e
    ; cong-t = λ {n} e → trunc-≗ (n ∸ 1) true e
    ; cong-op = λ { (inj₁ m) h → M5.Model.cong-op chainModelP5 m h
                  ; (inj₂ (false , k , n , refl)) h →
                      trunc-≗ (suc (suc (k + suc n))) false (along-≗ k (h here) (h (there here)))
                  ; (inj₂ (true , k , n , refl)) h →
                      trunc-≗ (suc (suc (k + suc n))) false (along-≗ k (h here) (h (there here))) }
    ; sat-eq = λ m ha hg → M5.Model.sat-eq chainModelP5 m ha hg
    ; sat-src = λ { (inj₁ m) ns ha hg → M5.Model.sat-src chainModelP5 m ns ha hg
                  ; {_} {σ} (inj₂ (false , k , n , refl)) _ ha _ →
                      toS σ (S.sF (S.dim (S.OpSpec.applied (S.varOp false k (suc n)))) (S.OpSpec.applied (S.varOp false k (suc n)))) (S.OpSpec.srcO (S.varOp false k (suc n))) (LeftFamily.varL-sat-src genTab ρ[ σ ] k (cellV σ "G" (snd (ha (there here))))
                                   (suc n) (cellV σ "X" (snd (ha here))))
                  ; {_} {σ} (inj₂ (true , k , n , refl)) _ ha _ →
                      toS σ (S.sF (S.dim (S.OpSpec.applied (S.varOp true k (suc n)))) (S.OpSpec.applied (S.varOp true k (suc n)))) (S.OpSpec.srcO (S.varOp true k (suc n))) (RightFamily.varR-sat-src genTab ρ[ σ ] k (cellV σ "F" (snd (ha here)))
                                   (suc n) (cellV σ "Y" (snd (ha (there here))))) }
    ; sat-tgt = λ { (inj₁ m) ns ha hg → M5.Model.sat-tgt chainModelP5 m ns ha hg
                  ; {_} {σ} (inj₂ (false , k , n , refl)) _ ha _ →
                      toS σ (S.tF (S.dim (S.OpSpec.applied (S.varOp false k (suc n)))) (S.OpSpec.applied (S.varOp false k (suc n)))) (S.OpSpec.tgtO (S.varOp false k (suc n))) (LeftFamily.varL-sat-tgt genTab ρ[ σ ] k (cellV σ "G" (snd (ha (there here))))
                                   (suc n) (cellV σ "X" (snd (ha here))))
                  ; {_} {σ} (inj₂ (true , k , n , refl)) _ ha _ →
                      toS σ (S.tF (S.dim (S.OpSpec.applied (S.varOp true k (suc n)))) (S.OpSpec.applied (S.varOp true k (suc n)))) (S.OpSpec.tgtO (S.varOp true k (suc n))) (RightFamily.varR-sat-tgt genTab ρ[ σ ] k (cellV σ "F" (snd (ha here)))
                                   (suc n) (cellV σ "Y" (snd (ha (there here))))) }
    ; sat-gsrc = M5.Model.sat-gsrc chainModelP5
    ; sat-gtgt = M5.Model.sat-gtgt chainModelP5
    }

  open Soundness chainModelU using (sound)

  -- ≐ in F_presUω(Γ) implies equal chain tables.
  sound≗U : ∀ {x y} → x ≐ y → ev x ≗ ev y
  sound≗U = sound
