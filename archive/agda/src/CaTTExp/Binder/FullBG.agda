------------------------------------------------------------------------
-- FULL (CaTTExp.Binder.Full) under the kernel's mark judgment on binder
-- syntax (CaTTExp.Gray.MarksBG) and the kernel's variable-form side
-- condition (SupportG's sideG, destructors erased: Gray.DesSideWith),
-- ledger S64(c⁗)(i), notes/full-any-mark.md §4.
--
-- Binder.Full's own instance (`fullMark`) has (MARK), (FULL-mark) and
-- the head marks of ε, E and the inv lift and nothing else, so a FULL-uni
-- premise needing chapter 3's coherence clauses was rejected. Here the
-- mark parameter of the kernel is MarksBG's `mark`, with
--
--   formerMarks   ε (on maps and cells) and E are inv, and the lift at
--                 its premise variant (premise α inv; LIFT-inv), as
--                 Binder.Full's head-mark clause;
--   formerInv     none (no clause reads a former's arguments);
--   termMarks     (FULL-mark): t gets the marks ms of every c^ms such
--                 that t is c(s) for a point s through that c's ι
--                 (`FC.fullMarksOf`). Its subject c(p) is an arbitrary
--                 term, not a former occurrence, which is why MarksBG
--                 needed the term hook.
--
-- Every other clause of the kernel's judgment (the coh rules of §3.3 on
-- the erased head, (OBJ-k), (OBJ-seg), (INV⇒PS), the object-atom
-- entailments) is MarksBG's, and reads FULL-mark's marks like any
-- other: e.g. a whisker of c(p) by an invertible cell, or c(p) composed
-- with an inv-marked variable, is judged inv through the coh rule.
--
-- The binder interface is Binder.Full's (BREP's formers and FULL's),
-- unchanged; the coh side condition of the typing rules is DesSideWith's
-- sideD at SupportG's sideG (cellArg: no former is a destructor).
--
-- Parameters: a binder-free signature 𝕊₀ (constants), the predicate
-- top? naming the terminal object among its constants, BREP's cone
-- shape, and the coherence-case predicate cc of SupportG.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Signature as Old
import CaTTExp.Binder.Syntax as NSyn
open import CaTTExp.Binder.Embed
open import CaTTExp.Binder.Brep using (BF; Base)
open import CaTTExp.Binder.Full
import CaTTExp.Gray.MarksBG
import CaTTExp.Gray.MarksG
import CaTTExp.Gray.SupportG

module CaTTExp.Binder.FullBG
  (𝕊₀ : Old.Signature)
  (top? : Old.Signature.K 𝕊₀ → Bool)
  (shape : P.Ctx → Maybe P.Ctx)
  (cc : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → List (List Nat) → List (List Nat) → Bool)
  where

private
  K = Old.Signature.K 𝕊₀

base : Base
base = record
  { K         = K
  ; _==K_     = Old.Signature._==K_ 𝕊₀
  ; ==K-sound = Old.Signature.==K-sound 𝕊₀
  ; ty        = λ k → Emb.eTy K BF (Old.Signature.ty 𝕊₀ k)
  ; Valid     = Old.Signature.Valid 𝕊₀
  ; valid?    = Old.Signature.valid? 𝕊₀
  ; top?      = top?
  }

open Sig base shape public using (bside; bargs; bres; epsEta; module FC; module BC)

bi : Binders K
bi = record
  { B         = FB
  ; _==B_     = _==FB_
  ; ==B-sound = ==FB-sound
  ; bside     = bside
  ; bargs     = bargs
  ; bres      = bres
  }

private
  module N = NSyn K FB

-- ε, E and the inv lift are inv.
formerMarks : FB → Nat → N.Ctx → List N.Mark
formerMarks b y Δ = if epsEta b y then N.minv ∷ [] else []

formerInv : N.Ctx → FB → Nat → N.Ctx → N.Sub → List (CaTTExp.Gray.MarksG.IP 𝕊₀ cc) → Bool
formerInv _ _ _ _ _ _ = false

-- (FULL-mark), as a clause on arbitrary terms.
termMarks : N.Ctx → N.Tm → List N.Mark
termMarks _ t = FC.fullMarksOf t

cellArg : FB → Maybe Nat
cellArg _ = nothing

module MBG = CaTTExp.Gray.MarksBG 𝕊₀ cc bi cellArg formerMarks formerInv termMarks
open MBG public using (mark; judge; module Kernel)
open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) bi cellArg public using (sideD)

𝕊 = extend 𝕊₀ bi
