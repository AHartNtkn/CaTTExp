module AssocRun where
open import CaTTExp.Prelude
open import AssocB
open import Agda.Builtin.String
open import Agda.Builtin.IO
postulate putStrLn : String → IO ⊤
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
{-# COMPILE GHC putStrLn = T.putStrLn #-}
out : Bool → String
out true = "accepted"
out false = "REJECTED"
main : IO ⊤
main = putStrLn (out (ok 128))
