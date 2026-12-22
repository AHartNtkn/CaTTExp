{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- The pure part of CaTTExp.Binder.LiftLoopCancel: the 3-cell
-- J ∗ J′ ⇛ id over a context of placeholders, by
-- CaTTExp.Naturality.DimOneInv's list cancellation.
------------------------------------------------------------------------
module CaTTExp.Binder.LiftLoopCancelPure where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.DerivedBoundary using () renaming (rwT to rwTP)
open import CaTTExp.Naturality.DimOneInv using (hT; id2; vcV; vcR; v3; VCc; CL; cl; lawOf; rnC)
------------------------------------------------------------------------
-- The pure chain over placeholders.
a b R N hp βI_R β_N βI_N β_R Mn Mr : Tm
a = var 0
b = var 1
R = var 2
N = var 3
hp = var 4
βI_R = var 5
β_N = var 6
βI_N = var 7
β_R = var 8
Mn = var 9
Mr = var 10

hab : Ty
hab = arr ⋆ a b

one : Tm → Tm
one f = rwTP 0 0 f hab b (coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ b))

Ξ : Ctx
Ξ = ε ▸ ⋆ ▸ ⋆ ▸ hab ▸ hab ▸ hab
      ▸ arr hab (one R) hp ▸ arr hab hp (one N) ▸ arr hab (one N) hp ▸ arr hab hp (one R)
      ▸ arr (arr hab hp hp) (vcV a b hp (one N) β_N hp βI_N) (id2 a b hp)
      ▸ arr (arr hab (one R) (one R)) (vcV a b (one R) hp βI_R (one R) β_R) (id2 a b (one R))

Q₁ : Ctx
Q₁ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)

-- over Q₁ = (x, y, f)
f1 : Tm
f1 = rwTP 0 0 (var 2) (arr ⋆ (var 0) (var 1)) (var 1) (coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ var 1))
ρIq ρq : Tm
ρIq = coh Q₁ (arr (arr ⋆ (var 0) (var 1)) (var 2) f1) (⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2)
ρq  = coh Q₁ (arr (arr ⋆ (var 0) (var 1)) f1 (var 2)) (⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2)

at : Tm → Tm → Tm
at f t = t [ ⟨⟩ ,ₛ a ,ₛ b ,ₛ f ]tm

ρI_R ρ_R ρI_N ρ_N : Tm
ρI_R = at R ρIq
ρ_R  = at R ρq
ρI_N = at N ρIq
ρ_N  = at N ρq

-- ρ ∗ ρ⁻¹ ⇛ id and ρ⁻¹ ∗ ρ ⇛ id, coherences over Q₁.
θρρI θρIρ : Tm → Tm
θρρI f = at f (coh Q₁ (arr (arr (arr ⋆ (var 0) (var 1)) f1 f1) (vcR (var 0) (var 1) f1 (var 2) f1 ρq ρIq) (id2 (var 0) (var 1) f1))
                   (⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2))
θρIρ f = at f (coh Q₁ (arr (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 2)) (vcR (var 0) (var 1) (var 2) f1 (var 2) ρIq ρq) (id2 (var 0) (var 1) (var 2)))
                   (⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2))

-- a law in Des form turned into the form lawOf takes: c ; c′ (rwT)
-- ⇛ dcomp(c, c′) (coherence over VCc) ⇛ id.
conv : Tm → Tm → Tm → Tm → Tm → Tm → Tm
conv S T c c′ M′ _ =
  v3 a b S S (vcR a b S T S c c′) (vcV a b S T c S c′) (id2 a b S)
     (coh VCc (arr (arr hT (var 2) (var 5)) (vcR (var 0) (var 1) (var 2) (var 3) (var 5) (var 4) (var 6))
                                            (vcV (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)))
          (⟨⟩ ,ₛ a ,ₛ b ,ₛ S ,ₛ T ,ₛ c ,ₛ S ,ₛ c′))
     M′

L₁ L₂ : CL
L₁ = cl a b R ((ρI_R , one R) ∷ (βI_R , hp) ∷ (β_N , one N) ∷ (ρ_N , N) ∷ [])
L₂ = cl a b N ((ρI_N , one N) ∷ (βI_N , hp) ∷ (β_R , one R) ∷ (ρ_R , R) ∷ [])

loop : Tm
loop = lawOf L₁ L₂
  ((3 , θρρI N) ∷ (2 , conv hp (one N) β_N βI_N Mn a) ∷ (1 , conv (one R) hp βI_R β_R Mr a) ∷ (0 , θρIρ R) ∷ [])

loopTy : Ty
loopTy = arr (arr hab R R) (vcR a b R N R (rnC L₁) (rnC L₂)) (id2 a b R)

okP : Bool
okP = chk (infer Ξ loop)
  where
  chk : {D : Ty → Set} → Maybe (Σ Ty D) → Bool
  chk (just (B , _)) = B ==Ty loopTy
  chk nothing        = false
