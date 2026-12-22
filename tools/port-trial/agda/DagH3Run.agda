module DagH3Run where
open import CaTTExp.Prelude
open import CaTTExp.Dag.Run
open import Agda.Builtin.String
open import Agda.Builtin.IO
postulate
  putStrLn : String → IO ⊤
  readL : String → IO (List String)
  _>>>_ : ∀ {A B : Set} → IO A → (A → IO B) → IO B
{-# FOREIGN GHC import qualified Data.Text as T #-}
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
{-# COMPILE GHC putStrLn = T.putStrLn #-}
{-# COMPILE GHC readL = \f -> fmap T.lines (T.readFile (T.unpack f)) #-}
{-# COMPILE GHC _>>>_ = \_ _ -> (>>=) #-}
out : Bool → String
out true = "accepted"
out false = "REJECTED"
main : IO ⊤
main = readL "is.txt" >>> λ is → readL "cs.txt" >>> λ cs → readL "fs.txt" >>> λ fs → readL "qs.txt" >>> λ qs →
  putStrLn (out (runCertQ 256 is cs fs qs 276 779078
    (4 ∷ 9 ∷ 5 ∷ 13 ∷ 293 ∷ 1552 ∷ 318 ∷ 778792 ∷ 1553 ∷ []) 276
    (4 ∷ 9 ∷ 5 ∷ 13 ∷ 278 ∷ 307 ∷ 317 ∷ 2319 ∷ 2699 ∷ [])))
