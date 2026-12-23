------------------------------------------------------------------------
-- Products of setoid ω-categories (ledger E16, increment 4).
--
-- `𝒜 ×≈ ℬ`: cells are pairs, ≈, boundaries and composites are
-- componentwise; every law holds componentwise. `pairF G H` is the
-- functor into the product.
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Prod where

open import CaTTExp.Prelude
open import CaTTExp.Strict.GrayTensor.OmegaS

infixr 6 _×≈_
_×≈_ : ωCat≈ → ωCat≈ → ωCat≈
𝒜 ×≈ ℬ = record
  { C = A.C × B.C
  ; _≈_ = λ x y → (fst x A.≈ fst y) × (snd x B.≈ snd y)
  ; ≈-refl = A.≈-refl , B.≈-refl
  ; ≈-sym = λ e → A.≈-sym (fst e) , B.≈-sym (snd e)
  ; ≈-trans = λ e e′ → A.≈-trans (fst e) (fst e′) , B.≈-trans (snd e) (snd e′)
  ; src = λ n x → A.src n (fst x) , B.src n (snd x)
  ; tgt = λ n x → A.tgt n (fst x) , B.tgt n (snd x)
  ; comp = λ n x y p → A.comp n (fst x) (fst y) (fst p) , B.comp n (snd x) (snd y) (snd p)
  ; src-cong = λ n e → A.src-cong n (fst e) , B.src-cong n (snd e)
  ; tgt-cong = λ n e → A.tgt-cong n (fst e) , B.tgt-cong n (snd e)
  ; comp-cong = λ n p p′ ex ey → A.comp-cong n (fst p) (fst p′) (fst ex) (fst ey) , B.comp-cong n (snd p) (snd p′) (snd ex) (snd ey)
  ; src-src-< = λ x l → A.src-src-< (fst x) l , B.src-src-< (snd x) l
  ; src-tgt-< = λ x l → A.src-tgt-< (fst x) l , B.src-tgt-< (snd x) l
  ; tgt-src-< = λ x l → A.tgt-src-< (fst x) l , B.tgt-src-< (snd x) l
  ; tgt-tgt-< = λ x l → A.tgt-tgt-< (fst x) l , B.tgt-tgt-< (snd x) l
  ; src-src-≥ = λ x l → A.src-src-≥ (fst x) l , B.src-src-≥ (snd x) l
  ; tgt-src-≥ = λ x l → A.tgt-src-≥ (fst x) l , B.tgt-src-≥ (snd x) l
  ; src-tgt-≥ = λ x l → A.src-tgt-≥ (fst x) l , B.src-tgt-≥ (snd x) l
  ; tgt-tgt-≥ = λ x l → A.tgt-tgt-≥ (fst x) l , B.tgt-tgt-≥ (snd x) l
  ; src-comp = λ n x y p → A.src-comp n (fst x) (fst y) (fst p) , B.src-comp n (snd x) (snd y) (snd p)
  ; tgt-comp = λ n x y p → A.tgt-comp n (fst x) (fst y) (fst p) , B.tgt-comp n (snd x) (snd y) (snd p)
  ; src-comp-< = λ x y p l → A.src-comp-< (fst x) (fst y) (fst p) l , B.src-comp-< (snd x) (snd y) (snd p) l
  ; tgt-comp-< = λ x y p l → A.tgt-comp-< (fst x) (fst y) (fst p) l , B.tgt-comp-< (snd x) (snd y) (snd p) l
  ; src-comp-> = λ x y p l q → A.src-comp-> (fst x) (fst y) (fst p) l (fst q) , B.src-comp-> (snd x) (snd y) (snd p) l (snd q)
  ; tgt-comp-> = λ x y p l q → A.tgt-comp-> (fst x) (fst y) (fst p) l (fst q) , B.tgt-comp-> (snd x) (snd y) (snd p) l (snd q)
  ; unit-l = λ n x p → A.unit-l n (fst x) (fst p) , B.unit-l n (snd x) (snd p)
  ; unit-r = λ n x p → A.unit-r n (fst x) (fst p) , B.unit-r n (snd x) (snd p)
  ; assoc = λ n x y z p q p′ q′ → A.assoc n (fst x) (fst y) (fst z) (fst p) (fst q) (fst p′) (fst q′)
                                , B.assoc n (snd x) (snd y) (snd z) (snd p) (snd q) (snd p′) (snd q′)
  ; interchange = λ x y z w l p q r r₁ r₂ r₃ →
      A.interchange (fst x) (fst y) (fst z) (fst w) l (fst p) (fst q) (fst r) (fst r₁) (fst r₂) (fst r₃)
    , B.interchange (snd x) (snd y) (snd z) (snd w) l (snd p) (snd q) (snd r) (snd r₁) (snd r₂) (snd r₃)
  }
  where
  module A = ωCat≈ 𝒜
  module B = ωCat≈ ℬ

pairF : ∀ {𝒳 𝒜 ℬ} → Functor≈ 𝒳 𝒜 → Functor≈ 𝒳 ℬ → Functor≈ 𝒳 (𝒜 ×≈ ℬ)
pairF G H = record
  { F = λ x → F G x , F H x
  ; F-cong = λ e → F-cong G e , F-cong H e
  ; F-src = λ n x → F-src G n x , F-src H n x
  ; F-tgt = λ n x → F-tgt G n x , F-tgt H n x
  ; F-comp = λ n x y p q → F-comp G n x y p (fst q) , F-comp H n x y p (snd q)
  }
