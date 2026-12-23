------------------------------------------------------------------------
-- The kernel's side condition (variable form, Gray.SupportG) does not
-- see the signature on pure syntax. For every signature 𝕊₀, every pair
-- of coherence-case clauses cc₀ (over 𝕊₀) and cc (over pure syntax)
-- that agree along the inclusion ι of pure syntax, and in particular
-- for the Var-shaped clause ccV (Gray.CcV) on both sides:
--
--   sideG-ι : sideG_𝕊₀,cc₀ (ι Θ) (ι A) (ι t) (ι u) ≡ sideG_∅,cc Θ A t u
--   ccV-ι   : ccV_𝕊₀ (ι Θ) (ι A) X Y ≡ ccV_∅ Θ A X Y
--
-- The counterpart of Gray.SupportIota for SupportG, built on its
-- lemmas. New here: the closures (`down`, by closeN over facesT), the
-- closure comparison, and var-fullness commute with ι.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature
import CaTTExp.Pure as P

module CaTTExp.Gray.SupportGIota (𝕊₀ : Signature) where

open Signature 𝕊₀
import CaTTExp.Gray.Support 𝕊₀ as S
import CaTTExp.Gray.Support P.∅ as Z
open import CaTTExp.Gray.SupportIota 𝕊₀
import CaTTExp.Gray.SupportG
import CaTTExp.Gray.VarFull
import CaTTExp.Gray.CcV

------------------------------------------------------------------------
-- Closures.

==T-ι : ∀ x y → (x S.==T y) ≡ (x Z.==T y)
==T-ι []       []       = refl
==T-ι []       (_ ∷ _)  = refl
==T-ι (_ ∷ _)  []       = refl
==T-ι (x ∷ xs) (y ∷ ys) = cong ((x ==ℕ y) ∧_) (==T-ι xs ys)

memT-ι : ∀ x X → S.memT x X ≡ Z.memT x X
memT-ι x X = L.any _ _ (==T-ι x) X

⊆T-ι : ∀ X Y → S.⊆T X Y ≡ Z.⊆T X Y
⊆T-ι X Y = L.all-ext _ _ (λ x → memT-ι x Y) X

≈T-ι : ∀ X Y → S.≈T X Y ≡ Z.≈T X Y
≈T-ι X Y = cong₂ _∧_ (⊆T-ι X Y) (⊆T-ι Y X)

nubT-ι : ∀ X → S.nubT X ≡ Z.nubT X
nubT-ι []       = refl
nubT-ι (x ∷ xs) rewrite memT-ι x xs | nubT-ι xs = refl

facesT-ι : ∀ cs x → S.facesT (cEs cs) x ≡ Z.facesT cs x
facesT-ι cs []       = refl
facesT-ι cs (w ∷ ws) =
  cong₂ _++_ (trans (cong (S.map (_∷ ws)) (bdEl-ι cs w)) (L.map (_∷ ws) (Z.bdEl cs w)))
             (trans (cong (S.map (w ∷_)) (facesT-ι cs ws)) (L.map (w ∷_) (Z.facesT cs ws)))

closeN-ι : ∀ n cs X → S.closeN n (cEs cs) X ≡ Z.closeN n cs X
closeN-ι zero    cs X = refl
closeN-ι (suc n) cs X =
  trans (cong (S.closeN n (cEs cs))
              (trans (cong (λ F → S.nubT (X ++ F)) (L.cm _ _ (facesT-ι cs) X))
                     (nubT-ι (X ++ Z.concatMap (Z.facesT cs) X))))
        (closeN-ι n cs _)

down-ι : ∀ Γ X → S.down (ιCtx Γ) X ≡ Z.down Γ X
down-ι Γ X =
  trans (cong₂ (λ N cs → S.closeN N cs (S.nubT X)) (dimKΓ Γ) (cells-ι Γ))
        (trans (cong (S.closeN (Z.dimK (Z.homs Γ)) (cEs (Z.cells Γ))) (nubT-ι X))
               (closeN-ι (Z.dimK (Z.homs Γ)) (Z.cells Γ) (Z.nubT X)))

sameDownClosure-ι : ∀ Γ X Y → S.sameDownClosure (ιCtx Γ) X Y ≡ Z.sameDownClosure Γ X Y
sameDownClosure-ι Γ X Y = trans (cong₂ S.≈T (down-ι Γ X) (down-ι Γ Y)) (≈T-ι (Z.down Γ X) (Z.down Γ Y))

------------------------------------------------------------------------
-- Var-fullness and the Var-shaped clause.

private
  module VS = CaTTExp.Gray.VarFull 𝕊₀
  module VZ = CaTTExp.Gray.VarFull P.∅
  module CS = CaTTExp.Gray.CcV 𝕊₀
  module CZ = CaTTExp.Gray.CcV P.∅

usesVar-ι : ∀ i X → VS.usesVar i X ≡ VZ.usesVar i X
usesVar-ι i X = L.any _ _ (λ tup → L.any _ _ (λ j → refl) tup) X

isObj-ι : ∀ Γ i → VS.isObj (ιCtx Γ) i ≡ VZ.isObj Γ i
isObj-ι Γ i = trans (cong (S.any (λ j → i ==ℕ j)) (objs-ι Γ)) (L.any _ _ (λ j → refl) (Z.objs Γ))

varFull-ι : ∀ Γ X → VS.varFull (ιCtx Γ) X ≡ VZ.varFull Γ X
varFull-ι Γ X =
  trans (cong (λ n → all (λ i → VS.isObj (ιCtx Γ) i ∨ VS.usesVar i (S.down (ιCtx Γ) X)) (S.upto (n ∸ 1))) (len-ι Γ))
        (trans (cong (all (λ i → VS.isObj (ιCtx Γ) i ∨ VS.usesVar i (S.down (ιCtx Γ) X))) (L.upto (P.len Γ ∸ 1)))
               (L.all-ext _ _ (λ i → cong₂ _∨_ (isObj-ι Γ i)
                                        (trans (cong (VS.usesVar i) (down-ι Γ X)) (usesVar-ι i (Z.down Γ X))))
                          (Z.upto (P.len Γ ∸ 1))))

ccV-ι : ∀ Θ A X Y → CS.ccV (ιCtx Θ) (ιTy A) X Y ≡ CZ.ccV Θ A X Y
ccV-ι Θ A X Y =
  cong₂ _∧_ (endsOK-ι Θ A)
            (cong₂ _∧_ (sameDownClosure-ι Θ X Y) (cong₂ _∧_ (varFull-ι Θ X) (varFull-ι Θ Y)))

------------------------------------------------------------------------
-- Supports and the side condition, for clauses that agree along ι.

module Along
  (cc₀ : Ctx → Ty → List (List Nat) → List (List Nat) → Bool)
  (cc  : P.Ctx → P.Ty → List (List Nat) → List (List Nat) → Bool)
  (cc-ι : ∀ Θ A X Y → cc₀ (ιCtx Θ) (ιTy A) X Y ≡ cc Θ A X Y)
  where

  private
    module G = CaTTExp.Gray.SupportG 𝕊₀ cc₀
    module H = CaTTExp.Gray.SupportG P.∅ cc

  mutual
    topS-ιG : ∀ t → G.topS (ιTm t) ≡ H.topS t
    topS-ιG (P.var v)                 = refl
    topS-ιG (P.cst ())
    topS-ιG (P.coh Θ P.⋆ ρ)           = refl
    topS-ιG (P.coh Θ (P.arr A t u) ρ) =
      trans (cong₂ (λ tops b → S.applyF tops (if b then [] else S.topT (S.homs (ιCtx Θ))))
                   (topsSub-ιG ρ) (cohG-ι Θ A t u))
            (trans (cong (λ C → S.applyF (H.topsSub ρ) (if H.cohG Θ A t u then [] else C)) (topTΓ Θ))
                   (L.applyF (H.topsSub ρ) (if H.cohG Θ A t u then [] else Z.topT (Z.homs Θ))))

    topsSub-ιG : ∀ ρ → G.topsSub (ιSub ρ) ≡ H.topsSub ρ
    topsSub-ιG P.⟨⟩       = refl
    topsSub-ιG (ρ P.,ₛ t) = cong₂ (λ a b → a ++ (b ∷ [])) (topsSub-ιG ρ) (topS-ιG t)

    suppTy-ιG : ∀ A → G.suppTy (ιTy A) ≡ H.suppTy A
    suppTy-ιG P.⋆                         = refl
    suppTy-ιG (P.arr P.⋆ _ _)             = refl
    suppTy-ιG (P.arr (P.arr B s s′) t u) =
      cong₂ _++_ (suppTy-ιG (P.arr B s s′)) (cong₂ _++_ (topS-ιG t) (topS-ιG u))

    supp-ιG : ∀ t A → G.supp (ιTm t) (ιTy A) ≡ H.supp t A
    supp-ιG t A = cong₂ _++_ (topS-ιG t) (suppTy-ιG A)

    cohG-ι : ∀ Θ A t u → G.cohG (ιCtx Θ) (ιTy A) (ιTm t) (ιTm u) ≡ H.cohG Θ A t u
    cohG-ι Θ P.⋆ t u = refl
    cohG-ι Θ (P.arr B a b) t u =
      trans (cong₂ (cc₀ (ιCtx Θ) (ιTy (P.arr B a b))) (supp-ιG t (P.arr B a b)) (supp-ιG u (P.arr B a b)))
            (cc-ι Θ (P.arr B a b) (H.supp t (P.arr B a b)) (H.supp u (P.arr B a b)))

  private
    sdB′ : ∀ sg Θ {X X′} → X ≡ X′ →
           S.sameDownClosure (ιCtx Θ) X (S.bdryT sg (S.homs (ιCtx Θ))) ≡ Z.sameDownClosure Θ X′ (Z.bdryT sg (Z.homs Θ))
    sdB′ sg Θ {X′ = X′} e =
      trans (cong₂ (S.sameDownClosure (ιCtx Θ)) e (trans (cong (S.bdryT sg) (homs-ι Θ)) (bdryT-ι sg (Z.homs Θ))))
            (sameDownClosure-ι Θ X′ (Z.bdryT sg (Z.homs Θ)))

  opCaseC-ι : ∀ Θ A t u → G.opCaseC (ιCtx Θ) (ιTy A) (ιTm t) (ιTm u) ≡ H.opCaseC Θ A t u
  opCaseC-ι Θ P.⋆ t u =
    cong₂ _∧_ (cong (_==ℕ 0) (dimKΓ Θ))
              (cong₂ _∧_ (objι S.firstL Z.firstL L.firstL Θ t) (objι S.lastL Z.lastL L.lastL Θ u))
  opCaseC-ι Θ (P.arr B a b) t u =
    cong₂ _∧_ (endsOK-ι Θ A)
              (cong₂ _∧_ (cong₂ _==ℕ_ (dim-ι A) (dimKΓ Θ))
                         (cong₂ _∧_ (sdB′ false Θ (supp-ιG t A)) (sdB′ true Θ (supp-ιG u A))))
    where A = P.arr B a b

  sideG-ι : ∀ Θ A t u → G.sideG (ιCtx Θ) (ιTy A) (ιTm t) (ιTm u) ≡ H.sideG Θ A t u
  sideG-ι Θ A t u = cong₂ _∨_ (cohG-ι Θ A t u) (opCaseC-ι Θ A t u)

-- The kernel's clause.
module V = Along CS.ccV CZ.ccV ccV-ι
