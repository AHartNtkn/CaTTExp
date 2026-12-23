------------------------------------------------------------------------
-- The 8 + 8 factor K against Lemma 6.1 (ledger D3).
--
-- K (the named basis of `LoopFree`) is loop-free but not strongly
-- loop-free, and K ⊗ K is not loop-free (`KK-not-loopFree`).  By
-- `LoopFreeTensor.code-loopFree`, every globe tensor Dⁿ ⊗ K is
-- loop-free (`DK-loopFree`), as is Dⁿ ⊗ Dᵐ ⊗ K.  This is the input
-- shape Dⁿ ⊗ M of spec §5.3.2 for M = K.
-- No postulates.
------------------------------------------------------------------------
module CaTTExp.Gray.Biclosed.Steiner.LoopFreeExamples where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Steiner.Sum
open import CaTTExp.Gray.Biclosed.Steiner.Codes
open import CaTTExp.Gray.Biclosed.Steiner.StrongSteiner
open import CaTTExp.Gray.Biclosed.Steiner.GlobeSteiner using (globes-all)
open import CaTTExp.Gray.Biclosed.Steiner.LoopFree
  using (module LF; KFB; K-steiner; K-loopFree; KK-not-loopFree)
open import CaTTExp.Gray.Biclosed.Steiner.TensorSteiner (λ _ → KFB) using (codeFB)
open import CaTTExp.Gray.Biclosed.Steiner.TensorUnital (λ _ → KFB) using (AtomOK)
open import CaTTExp.Gray.Biclosed.Steiner.LoopFreeTensor (λ _ → KFB)
  using (AllSL; lastL; consL; code-loopFree)

private
  module SK = SS KFB
  cs8 = els (enumFin 8)

  all2E : (p : Fin 8 → Fin 8 → Bool) → T (SK.all2 p) → ∀ x y → T (p x y)
  all2E p h x y = allE (enumFin 8) (p x) (allE (enumFin 8) (λ x → allb cs8 (p x)) h x) y

  okK : AtomOK (named 0)
  okK = record
    { degs   = all2E SK.degAt (∧-fst K-steiner)
    ; chain  = all2E SK.chainAt (∧-fst (∧-snd {SK.all2 SK.disjAt} (∧-snd {SK.all2 SK.degAt} K-steiner)))
    ; unital = un
    }
    where
      rest : T (allb cs8 (SK.unitAt true) ∧ allb cs8 (SK.unitAt false))
      rest = ∧-snd {allb cs8 SK.augAt}
               (∧-snd {SK.all2 SK.chainAt} (∧-snd {SK.all2 SK.disjAt} (∧-snd {SK.all2 SK.degAt} K-steiner)))
      un : ∀ α x → T (SK.unitAt α x)
      un true  = allE (enumFin 8) (SK.unitAt true) (∧-fst rest)
      un false = allE (enumFin 8) (SK.unitAt false) (∧-snd {allb cs8 (SK.unitAt true)} rest)

  okG : ∀ n → AtomOK (globe n)
  okG n = record { degs = SS.StrongSteiner.degs (globes-all n)
                 ; chain = SS.StrongSteiner.chain (globes-all n)
                 ; unital = SS.StrongSteiner.unital (globes-all n) }

  hG : ∀ n → SS.Height (globeFB n)
  hG n = SS.StrongSteiner.height (globes-all n)

-- Dⁿ ⊗ K is loop-free for every n
DK-loopFree : ∀ n → LF.LoopFree (codeFB (globe n ∷ named 0 ∷ []))
DK-loopFree n = code-loopFree (globe n ∷ named 0 ∷ []) (consL (okG n) (hG n) (lastL okK K-loopFree))

-- and Dⁿ ⊗ Dᵐ ⊗ K
DDK-loopFree : ∀ n m → LF.LoopFree (codeFB (globe n ∷ globe m ∷ named 0 ∷ []))
DDK-loopFree n m =
  code-loopFree (globe n ∷ globe m ∷ named 0 ∷ [])
    (consL (okG n) (hG n) (consL (okG m) (hG m) (lastL okK K-loopFree)))

-- while K ⊗ K is not (LoopFree.KK-not-loopFree)
KK-contrast : LF.LoopFree (codeFB (named 0 ∷ named 0 ∷ [])) → ⊥
KK-contrast = KK-not-loopFree
