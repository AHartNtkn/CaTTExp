------------------------------------------------------------------------
-- The rule (OBJ-seg) (notes/uniform-marks.md §9.5, spec §3.3; ledger
-- S11 (j′)), at the level of a Gray cell's factor data, by evaluation.
--
-- A Gray cell g = x₁ ⊗ … ⊗ xₙ is given by its factor list: for each
-- factor its hom-dimension dₕ, whether xₕ[γ] is inv, and the grpd level
-- of the 0-target of xₕ[γ] (nothing if unmarked).
--
--   oldInv : the factor rules (INV-fac) ∨ (INV-obj) of spec §3.3.
--   objSeg : some m whose 0-target is grpd_k and a segment (p, m] with
--            Σ dₕ ≥ k.  Since dimensions are ≥ 0, the best segment
--            starts at the first factor, so the test is on prefix sums.
--   newInv : oldInv ∨ objSeg.
--
-- Checked by evaluation:
--   * cor94-old : the Corollary 9.4 shape (1, 1, 1) with the middle
--     target grpd_2 is rejected by the old factor rules;
--   * cor94-new : it is accepted with (OBJ-seg);
--   * single-objk : with one factor of hom-dimension 2 into a grpd_2
--     target, (OBJ-seg) fires; this is the case m = p + 1, i.e.
--     (OBJ-k) on that factor followed by (INV-fac).
-- Soundness of (OBJ-seg) is the paper argument of §9.5 (block (p, m]
-- inv by (OBJ-k), then Lemma 2.1); it is not encoded here.
------------------------------------------------------------------------
module CaTTExp.Gray.ObjSeg where

open import CaTTExp.Prelude

record Fac : Set where
  constructor fac
  field
    dimF : Nat
    invF : Bool
    grpd : Maybe Nat
open Fac public

pos : Nat → Bool
pos zero    = false
pos (suc _) = true

anyL allL : (Fac → Bool) → List Fac → Bool
anyL p []       = false
anyL p (x ∷ xs) = p x ∨ anyL p xs
allL p []       = true
allL p (x ∷ xs) = p x ∧ allL p xs

oldInv : List Fac → Bool
oldInv xs = anyL (λ x → pos (dimF x) ∧ invF x) xs
          ∨ allL (λ x → not (pos (dimF x)) ∧ invF x) xs

hit : Nat → Maybe Nat → Bool
hit s nothing  = false
hit s (just k) = k <ℕ suc s

objSegFrom : Nat → List Fac → Bool
objSegFrom acc []       = false
objSegFrom acc (x ∷ xs) = hit (acc + dimF x) (grpd x) ∨ objSegFrom (acc + dimF x) xs

objSeg newInv : List Fac → Bool
objSeg xs = objSegFrom 0 xs
newInv xs = oldInv xs ∨ objSeg xs

cor94 : List Fac
cor94 = fac 1 false nothing ∷ fac 1 false (just 2) ∷ fac 1 false nothing ∷ []

cor94-old : oldInv cor94 ≡ false
cor94-old = refl

cor94-new : newInv cor94 ≡ true
cor94-new = refl

single-objk : objSeg (fac 2 false (just 2) ∷ []) ≡ true
single-objk = refl

-- A target that is grpd_3 is not reached by (1, 1, 1) up to the middle.
cor94-k3 : newInv (fac 1 false nothing ∷ fac 1 false (just 3) ∷ fac 1 false nothing ∷ []) ≡ false
cor94-k3 = refl
