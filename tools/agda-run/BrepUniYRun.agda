------------------------------------------------------------------------
-- Compiled checks of uni_y at ℕ's successor over BREP with BrepCoh
-- (ledger S52 (b3), B.1 step 5): CaTTExp.Binder.BrepUniY.checks, which
-- a `refl` proof cannot afford. The certified checker with the head
-- mark judgment types: the uni_y cell at its recorded type; that type
-- equals the translation of INIT's uni_y type; the two end
-- conversions (that they type; check 1 covers their exact use); E_o and E⁻_o (each with its reverse); the squares S2
-- and S5. The postulates below are only the GHC bindings for
-- printing; the program proves nothing in Agda.
--
--   cd tools/agda-run
--   agda +RTS -M8G -RTS --compile --compile-dir=/tmp/cattexp-run BrepUniYRun.agda
--   /tmp/cattexp-run/BrepUniYRun
--
-- It prints TTTTTTTT, 8 checks (2026-12-16).
------------------------------------------------------------------------
module BrepUniYRun where
open import CaTTExp.Prelude
open import CaTTExp.Binder.BrepUniY using (checks)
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
