------------------------------------------------------------------------
-- Compiled check of CaTTExp.Binder.BrepUniYOp.uYok at the example
-- telescopes (ledger S52 (b4), uni_y item (ii), hypothesis (2)):
-- uni_y's generic cell G is locally closed and shallow (no context
-- variable inside a binder telescope), so uniYB′ (= BrepUniYTr's uniYB by unfolding) commutes with opening
-- (BrepUniYOp.uniYB-op), at the operation indices and at some non-operation ones.
-- A `refl` proof cannot afford computing G. The postulates are only
-- the GHC bindings for printing; the program proves nothing in Agda.
--
--   cd tools/agda-run
--   agda +RTS -M8G -RTS --compile --compile-dir=/tmp/cattexp-run BrepUniYOpRun.agda
--   LC_ALL=C.UTF-8 /tmp/cattexp-run/BrepUniYOpRun
--
-- Output (2026-12-22, about 2 minutes): T on every line, the five
-- operation indices and the non-operation ones ℕ 0, 3, 9; E/O 0, 5, 7.
------------------------------------------------------------------------
module BrepUniYOpRun where
open import CaTTExp.Prelude
open import CaTTExp.Binder.InitExamples using (Δℕ; Δeo)
open import CaTTExp.Binder.BrepUniYTr using (trCtx)
open import CaTTExp.Binder.BrepUniYOp using (uYok)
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

b2s : Bool → String
b2s true  = "T"
b2s false = "F"

line : String → Bool → IO ⊤
line n x = putStrLn (primStringAppend n (b2s x))

main : IO ⊤
main = line "ℕ z: " (uYok 1 (trCtx Δℕ))
    >> line "ℕ s: " (uYok 2 (trCtx Δℕ))
    >> line "E/O z: " (uYok 2 (trCtx Δeo))
    >> line "E/O s: " (uYok 3 (trCtx Δeo))
    >> line "E/O t: " (uYok 4 (trCtx Δeo))
    -- not operations: a sort, or past Δ
    >> line "ℕ 0: " (uYok 0 (trCtx Δℕ))
    >> line "ℕ 3: " (uYok 3 (trCtx Δℕ))
    >> line "ℕ 9: " (uYok 9 (trCtx Δℕ))
    >> line "E/O 0: " (uYok 0 (trCtx Δeo))
    >> line "E/O 5: " (uYok 5 (trCtx Δeo))
    >> line "E/O 7: " (uYok 7 (trCtx Δeo))
