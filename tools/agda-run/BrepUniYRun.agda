------------------------------------------------------------------------
-- Compiled checks of uni_y over BREP with BrepCoh (ledger S52 (b3),
-- B.1 step 5): CaTTExp.Binder.BrepUniYExamples, which a `refl` proof
-- cannot afford. For each operation of ℕ (z : ⊤ → X, s : X → X) and of
-- the even/odd naturals (z : ⊤ → E, s : E → O, t : O → E), the
-- certified checker with the head mark judgment types the translation
-- of INIT's uni_y at exactly the translation of INIT's type; see that
-- module for the list. The postulates below are only the GHC bindings
-- for printing; the program proves nothing in Agda.
--
--   cd tools/agda-run
--   agda +RTS -M8G -RTS --compile --compile-dir=/tmp/cattexp-run BrepUniYRun.agda
--   LC_ALL=C.UTF-8 /tmp/cattexp-run/BrepUniYRun
--
-- It prints one line per case (about 25–30 minutes in all, 2026-12-16):
--   ℕ z: TTTTTTTTT   ℕ s: TTTTTTTTTT
--   E/O z: TTTTTTTTT  E/O s: TTTTTTTTTT  E/O t: TTTTTTTTTT
-- Re-run 2026-12-22 after BrepUniYGen switched to TyRead: the same,
-- and the four parameter cases all T.
------------------------------------------------------------------------
module BrepUniYRun where
open import CaTTExp.Prelude
open import CaTTExp.Binder.BrepUniYExamples
open import Agda.Builtin.String
open import Agda.Builtin.IO

postulate
  putStrLn : String → IO ⊤
  _>>_ : IO ⊤ → IO ⊤ → IO ⊤
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
{-# FOREIGN GHC import qualified System.IO #-}
{-# COMPILE GHC putStrLn = \s -> T.hPutStrLn System.IO.stderr s #-}
{-# COMPILE GHC _>>_ = (>>) #-}
infixr 0 _>>_

b2s : List Bool → String
b2s []          = ""
b2s (true ∷ bs)  = primStringAppend "T" (b2s bs)
b2s (false ∷ bs) = primStringAppend "F" (b2s bs)

line : String → List Bool → IO ⊤
line n bs = putStrLn (primStringAppend n (b2s bs))

main : IO ⊤
main = line "ℕ z: " checksℕz >> (line "ℕ s: " checksℕs >> (line "E/O z: " checksEOz >>
       (line "E/O s: " checksEOs >> (line "E/O t: " checksEOt >>
       (line "param a: " checksPa >> line "param s: " checksPs >> line "param2 a: " checksQa >> line "param2 f: " checksQf)))))
