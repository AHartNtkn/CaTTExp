------------------------------------------------------------------------
-- A faithful instance of GrayHom.SquareOps: the top-cut elementary
-- squares of SigP (`squareOp m`, applied as `opT (sqT m) F G`), one per
-- degree, in the concrete presentation presP5ω (open-issues S50(b),
-- step 1; GrayHom/InnerTrivial are owned by the thread "Machine-check
-- the (PW) counterexample in Agda", E15).
--
--   squareOps     : SquareOps IsSquare, with sq n = squareOp (3 + n).
--                   Every field holds by refl: the square's boundary
--                   terms ARE GrayHom's sqSrc/sqTgt, and its raw term
--                   has dimension suc (3 + n) in SigP and in FreeAll.
--   hom-strict    : in every model of trivialize presP5ω IsSquare
--                   (squares set to identities on their sources), the
--                   top-cut interchange law holds in every degree ≥ 3
--                   (GrayHom.HomStrict applied to this instance).
--   hom-strict-chain : the same for the strict chain-table model
--                   FreeChainP4.ChainP5.chainModelSq, which exists for
--                   every generator set with a table assignment
--                   (so the theory is not degenerate: see
--                   Surface/FreeChainSep, module Sq, where f ≠ id f).
--
-- Scope, stated honestly: only the top cut, as in GrayHom. Squares at
-- lower cuts (square-in-rectangle placements) and the rest of the V
-- presentation are later steps of S50(b).
------------------------------------------------------------------------
module CaTTExp.Uniform.GraySquares where

open import CaTTExp.Prelude
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂)
import CaTTExp.Uniform.SigP as S
open S using (OpSpec)
open import CaTTExp.Uniform.FreeAll
open import CaTTExp.Uniform.InnerTrivial using (trivialize)
open import CaTTExp.Uniform.GrayHom
open import CaTTExp.Uniform.FreeChain using (Tab; _≗_)
open import CaTTExp.Uniform.FreeChainP4 using (module ChainP5)
import CaTTExp.Uniform.FreeChain as FC

squareOps : SquareOps IsSquare
squareOps = record
  { sq        = λ n → S.squareOp (3 + n)
  ; sq-in     = λ n → suc n , refl
  ; sq-args   = λ n → refl
  ; sq-guards = λ n → refl
  ; sq-src    = λ n → refl
  ; sq-tgt    = λ n → refl
  ; sq-dim    = λ n → refl
  ; sq-dimF   = λ n σ → refl
  }

private
  inP : ∀ {o} → IsSquare o → Pres.Op presP5ω o
  inP s = inj₂ (inj₂ s)

  notSel : ∀ {o} → IsSquare o → isSelector o ≡ false
  notSel (_ , refl) = refl

module _ (GS : GenSet) where
  open HomStrict presP5ω IsSquare GS presP5ω-sesqui inP notSel squareOps public
    using (hom-strict)

-- The interchange law, in every degree ≥ 3, in the strict chain model.
module _ (GS : GenSet) (genTab : Nat → Nat → Tab)
  (gsrc-ok : ∀ {n i} → GenSet.G GS (suc n) i →
             FC.Eval.ev genTab (sF (suc n) (gen (suc n) i)) ≗ FC.Eval.ev genTab (GenSet.gs GS i))
  (gtgt-ok : ∀ {n i} → GenSet.G GS (suc n) i →
             FC.Eval.ev genTab (tF (suc n) (gen (suc n) i)) ≗ FC.Eval.ev genTab (GenSet.gt GS i))
  where
  open ChainP5 GS genTab gsrc-ok gtgt-ok using (chainModelSq)

  hom-strict-chain : Statement.HomStrictTop (trivialize presP5ω IsSquare) GS chainModelSq
  hom-strict-chain = hom-strict GS chainModelSq
