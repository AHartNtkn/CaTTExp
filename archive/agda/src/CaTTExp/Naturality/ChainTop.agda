------------------------------------------------------------------------
-- Top chains of the cylinders of 1-cells over chains (ledger C1d, G3).
--
-- Proved: chain contexts have dimension ≤ 1 (`dimCtx-chain`), so each
-- gap filler fillA of the 1-dimensional filler fill1 (DimOne.Raw1) has
-- empty top chain (`fillA-top`). `hs` is the intended top chain of
-- fill1, the bag of the cylinders e↑ of the selected edges. That fill1's
-- top chain is hs (`fill1-top`) is NOT proved here: open (C1d, G3).
------------------------------------------------------------------------
module CaTTExp.Naturality.ChainTop where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Strict.Bag using (Bag; _≈_; ≈-refl; ≈-sym; ≈-trans; ≡→≈; ++-cong; ++-comm; ++-assocL; ++-[]L)
open import CaTTExp.GraphFillerTotal using (path; fill₁; ∣_∣)
open import CaTTExp.GraphFillerTotal.Chains using (chainC)
open import CaTTExp.Naturality.Raw
open import CaTTExp.Naturality.DimOne using (module Raw1)
open import CaTTExp.RCProc.StrictTop using (topT)

data Either′ (A B : Set) : Set where
  l : A → Either′ A B
  r : B → Either′ A B

-- Chains have dimension ≤ 1.
dimCtx-chain : ∀ n → (2 ==ℕ dimCtx (chainC n)) ≡ false
dimCtx-chain n = go n
  where
  d01 : ∀ n → Either′ (dimCtx (chainC n) ≡ 0) (dimCtx (chainC n) ≡ 1)
  d01 zero    = l refl
  d01 (suc n) with d01 n
  ... | l e rewrite e = r refl
  ... | r e rewrite e = r refl
  go : ∀ n → (2 ==ℕ dimCtx (chainC n)) ≡ false
  go n with d01 n
  ... | l e rewrite e = refl
  ... | r e rewrite e = refl

module Top (Δ : Ctx) (D : Datum) (a : Nat) (hx : lookupₛ (Datum.mm D) 0 ≡ var a) where
  open Raw1 Δ D

  fillA-top : ∀ j u v → topT (fillA j u v) ≡ []
  fillA-top j u v rewrite hx | dimCtx-chain ∣ path u ∣ = refl

  hs : Nat → Bag
  hs zero    = []
  hs (suc j) = (if es j then topT (et j) else []) ++ hs j
