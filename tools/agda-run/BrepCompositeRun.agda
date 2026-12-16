------------------------------------------------------------------------
-- Compiled checks of η/J1/J2 at cells with composite boundaries over
-- BREP with BrepCoh (ledger S52 (b3)), the list
-- CaTTExp.Binder.BrepInitCohComposite.checks, which a `refl` proof
-- cannot afford in 15 GB. Each entry is `agree`: INIT's checker types the INIT term at
-- A, and BrepCoh's certified checker types its translation at exactly
-- tr A; the program evaluates these Bools compiled by the GHC backend.
-- The postulates below are only the GHC bindings for printing; the
-- program proves nothing in Agda.
--
--   cd tools/agda-run
--   agda --compile --compile-dir=/tmp/cattexp-run BrepCompositeRun.agda
--   /tmp/cattexp-run/BrepCompositeRun
--
-- One letter per check, in the order of `checks` (z ⇒ z;s: J1 J2;
-- z;s ⇒ z: J2; f;g ⇒ f: η J1 J2; f ⇒ f;g: η J1 J2; f;g ⇒ g;f: η, J1 at
-- f, J1 at the cell, J2; id_X ⇒ f, f ⇒ id_X, f ⇒ f;g;h,
-- (f;g);h ⇒ f, z ⇒ id_⊤;z: η J1 J2 each; then η at cells of
-- dimension ≥ 3 over corrected 2-cells: d : c ⇛ c over z;s ⇒ z, a
-- 4-cell on it, d : c ⇛ c′, and d : a ⇛ a over f;g ⇒ f, f;g ⇒ g;f,
-- f ⇒ f;g, with a 4-cell on the last).
-- Compiling takes about 20 minutes, running a few; it prints
-- TTTTTTTTTTTTTTTTTTTTTTTTTTTTTTTTTTT, 35 checks (2026-12-16).
------------------------------------------------------------------------
module BrepCompositeRun where
open import CaTTExp.Prelude
open import CaTTExp.Binder.BrepInitCohComposite using (checks)
open import Agda.Builtin.String
open import Agda.Builtin.IO

postulate
  putStrLn : String → IO ⊤
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
{-# COMPILE GHC putStrLn = T.putStrLn #-}

b2s : List Bool → String
b2s []          = ""
b2s (true ∷ bs)  = primStringAppend "T" (b2s bs)
b2s (false ∷ bs) = primStringAppend "F" (b2s bs)

main : IO ⊤
main = putStrLn (b2s checks)
