{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- Compiled checks of the Λ-clause cell θ and its laws (at ℕ and at a ∀ over a parameter) (ledger S79 (c″)):
-- CaTTExp.Binder.LiftLamLawParExamples.checks, which a `refl` proof cannot
-- afford. The postulates below are only the GHC bindings for printing;
-- the program proves nothing in Agda.
--
--   cd tools/agda-run
--   agda +RTS -M8G -RTS --compile --compile-dir=/tmp/cattexp-run LiftLamLawRun.agda
--   LC_ALL=C.UTF-8 /tmp/cattexp-run/LiftLamLawRun
--
-- Expected output: TTTTTTTTFFFFTTTTTTTTFFFF
------------------------------------------------------------------------
module LiftLamLawRun where
open import CaTTExp.Prelude
open import CaTTExp.Binder.LiftLamLawParExamples using (checks)
open import Agda.Builtin.String
open import Agda.Builtin.IO

postulate
  putStr : String → IO ⊤
  _>>_ : IO ⊤ → IO ⊤ → IO ⊤
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
{-# FOREIGN GHC import qualified System.IO as SIO #-}
{-# COMPILE GHC putStr = \s -> T.putStr s >> SIO.hFlush SIO.stdout #-}
{-# COMPILE GHC _>>_ = (>>) #-}

go : List Bool → IO ⊤
go []          = putStr "\n"
go (true ∷ bs)  = putStr "T" >> go bs
go (false ∷ bs) = putStr "F" >> go bs

main : IO ⊤
main = go checks
