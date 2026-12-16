{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- Compiled checks of J1 and J2 at 3-cells over corrected 2-cells
-- (ledger S52 (b3)), the list CaTTExp.Binder.BrepInitJ1Cell.checks.
-- Each entry is `agreeE`: INIT's checker types the INIT term at A, and
-- BrepCoh's certified checker (CheckErased: CheckWith with derivations
-- erased at run time) types its translation at exactly tr A; the
-- program evaluates these Bools compiled by the GHC backend. The
-- postulates below are only the GHC bindings for printing; the program
-- proves nothing in Agda. One letter per check, printed as each is done.
--
--   cd tools/agda-run
--   agda --compile --compile-dir=/tmp/cattexp-run BrepJ1CellRun.agda
--   /tmp/cattexp-run/BrepJ1CellRun
--
-- Order: J1 J2 at d : c ⇛ c and at d : c ⇛ c′ over z ; s ⇒ z, and at
-- d : a ⇛ a over f ; g ⇒ f; then J1 at d : a ⇛ a over f ⇒ f ; g and
-- f ; g ⇒ g ; f. Prints TTTTTTTT, 8 checks (2026-12-16; 99 min, peak
-- residency 12.2 GB with +RTS -M13G -c).
------------------------------------------------------------------------
module BrepJ1CellRun where
open import CaTTExp.Prelude
open import CaTTExp.Binder.BrepInitJ1Cell using (checks)
open import Agda.Builtin.String
open import Agda.Builtin.IO

postulate
  putStr : String → IO ⊤
  _>>_   : IO ⊤ → IO ⊤ → IO ⊤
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
