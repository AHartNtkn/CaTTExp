------------------------------------------------------------------------
-- CaTT + SUB alone over a binder-free signature 𝕊₀, under the kernel's
-- mark judgment on binder syntax (CaTTExp.Gray.MarksBG), with
-- (SUB-grpd) and the head marks of ε, ε⁻, η, η⁻ as former marks and
-- (SUB-mark) with the tail's use rule as the term hook (ledger
-- S64(c⁗)(ii′); CaTTExp.Binder.Sub).
--
-- Not here (unlike CaTTExp.Binder.FullOnly): BinderLaws for SUB's
-- interface and TermStable for its term hook, hence MarkSub/MarkRen
-- for this kernel. `top?` must hold only of terminal objects. The examples (SubOnlyExamples) use the certified
-- checker, which is sound for any interface and mark function.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Signature as Old
import CaTTExp.Binder.Syntax as NSyn
open import CaTTExp.Binder.Embed
open import CaTTExp.Binder.Signature using (Signature)
open import CaTTExp.Binder.Sub
import CaTTExp.Gray.MarksBG
import CaTTExp.Gray.MarksG
import CaTTExp.Gray.SupportG

module CaTTExp.Binder.SubOnly
  (𝕊₀ : Old.Signature)
  (top? : Old.Signature.K 𝕊₀ → Bool)
  (cc : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → List (List Nat) → List (List Nat) → Bool)
  where

private
  K = Old.Signature.K 𝕊₀
  _==K_ = Old.Signature._==K_ 𝕊₀
  ==K-sound = Old.Signature.==K-sound 𝕊₀

module SC = SubConstruction K SKind _==K_ ==K-sound _==S_ ==S-sound (λ k → k) top?

bi : Binders K
bi = record
  { B         = SKind
  ; _==B_     = _==S_
  ; ==B-sound = ==S-sound
  ; bside     = SC.side
  ; bargs     = SC.args
  ; bres      = SC.res
  }

𝕊 : Signature
𝕊 = extend 𝕊₀ bi

private
  module N = NSyn K SKind

formerInv : N.Ctx → SKind → Nat → N.Ctx → N.Sub → List (CaTTExp.Gray.MarksG.IP 𝕊₀ cc) → Bool
formerInv _ _ _ _ _ _ = false

termMarks : N.Ctx → N.Tm → List N.Mark
termMarks _ t = SC.subMarksOf t

cellArg : SKind → Maybe Nat
cellArg _ = nothing

open CaTTExp.Gray.MarksBG 𝕊₀ cc bi cellArg SC.subFormerMarks formerInv termMarks public using (mark; judge; module Kernel)
open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) bi cellArg public using (sideD)
