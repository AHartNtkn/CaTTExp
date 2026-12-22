------------------------------------------------------------------------
-- Limit heads over marked diagrams (spec §6.1, the cone-cell choice per
-- cell; ledger S64(c⁗)(vii) step 1).
--
-- CaTTExp.Binder.LimHeads gives lim_Γ and its cone legs for an unmarked
-- pure diagram base Γ: every cone cell is lax. Here a head also carries
-- a list ms of diagram entries, each a cell (an `arr` entry of Γ),
-- read as marked inv:
--
--   * the argument telescope is Γ with [minv] on each entry in ms, so
--     an instance must certify the diagram arrow it substitutes there
--     as inv (the kernel's mark premise on arguments, TypingWith ,-a);
--   * the cone has the same shape as the lax one (one leg per diagram
--     entry, LimConstruction over the given shape), and the leg over a
--     marked entry is judged inv (`legMarks`, read by the mark judgment
--     through MarksBG's formerMarks): the limit is the one whose cone
--     cells over the marked arrows are pseudo.
--
-- With ms = [] the head is LimHeads' lax head under another name.
-- A pseudo pullback is the cospan base with both arrows in ms
-- (CaTTExp.Binder.LimHeadsMExamples).
--
-- ms is required strictly increasing, so each marked diagram has one
-- head, and every entry in it must be a cell of Γ.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syn
open import CaTTExp.Binder.HeadSpec using (HeadSpec)
open import CaTTExp.Binder.LimHeads using (LimF; limF; legF; module PureEmb; module LimConstruction)

module CaTTExp.Binder.LimHeadsM where

data LimMF : Set where
  limMF : P.Ctx → List Nat → LimMF
  legMF : P.Ctx → List Nat → LimMF

eqNs : List Nat → List Nat → Bool
eqNs []       []       = true
eqNs (a ∷ as) (b ∷ bs) = (a ==ℕ b) ∧ eqNs as bs
eqNs _        _        = false

eqNs-sound : ∀ as bs → T (eqNs as bs) → as ≡ bs
eqNs-sound []       []       _ = refl
eqNs-sound (a ∷ as) (b ∷ bs) p with a ==ℕ b | ==ℕ-sound a b
... | true  | s = cong₂ _∷_ (s tt) (eqNs-sound as bs p)
eqNs-sound (a ∷ as) []       ()
eqNs-sound []       (b ∷ bs) ()

_==LM_ : LimMF → LimMF → Bool
limMF Γ ms ==LM limMF Δ ns = (Γ P.==Ctx Δ) ∧ eqNs ms ns
legMF Γ ms ==LM legMF Δ ns = (Γ P.==Ctx Δ) ∧ eqNs ms ns
_          ==LM _          = false

==LM-sound : ∀ a b → T (a ==LM b) → a ≡ b
==LM-sound (limMF Γ ms) (limMF Δ ns) p with Γ P.==Ctx Δ | P.==Ctx-sound Γ Δ
... | true | s = cong₂ limMF (s tt) (eqNs-sound ms ns p)
==LM-sound (legMF Γ ms) (legMF Δ ns) p with Γ P.==Ctx Δ | P.==Ctx-sound Γ Δ
... | true | s = cong₂ legMF (s tt) (eqNs-sound ms ns p)

-- The base of a head and its marked entries.
baseM : LimMF → P.Ctx
baseM (limMF Γ _) = Γ
baseM (legMF Γ _) = Γ

marksM : LimMF → List Nat
marksM (limMF _ ms) = ms
marksM (legMF _ ms) = ms

-- The lax heads, renamed into LimMF at a fixed list of marks.
injM : List Nat → LimF → LimMF
injM ms (limF Γ) = limMF Γ ms
injM ms (legF Γ) = legMF Γ ms

-- ms strictly increasing.
incr : List Nat → Bool
incr []           = true
incr (a ∷ [])     = true
incr (a ∷ b ∷ ms) = (a <ℕ b) ∧ incr (b ∷ ms)

isArr : Maybe P.Ty → Bool
isArr (just (P.arr _ _ _)) = true
isArr _                    = false

marksOKM : P.Ctx → List Nat → Bool
marksOKM Γ ms = incr ms ∧ all (λ i → isArr (P.lookup Γ i)) ms

-- The leg's marks: inv on the leg over a marked entry.
legMarksAt : List Nat → Nat → List Syn.Mark
legMarksAt ms g = if elem g ms then Syn.minv ∷ [] else []

module LimMConstruction (K : Set) (shape : P.Ctx → Maybe P.Ctx) where
  open Syn K LimMF
  open PureEmb K LimMF

  -- Γ's embedding with [minv] on the entries in ms.
  markAt : List Nat → Ctx → Ctx
  markAt ms ε             = ε
  markAt ms (Γ ▸[ m ] A)  = markAt ms Γ ▸[ (if elem (len Γ) ms then minv ∷ m else m) ] A

  hctx : LimMF → Nat → Ctx
  hctx h _ = markAt (marksM h) (peCtx (baseM h))

  hty : LimMF → Nat → Ty
  hty (limMF Γ ms) y = LimConstruction.hty K LimMF (injM ms) shape (limF Γ) y
  hty (legMF Γ ms) y = LimConstruction.hty K LimMF (injM ms) shape (legF Γ) y

  hok : LimMF → Nat → Bool
  hok (limMF Γ ms) y = marksOKM Γ ms ∧ LimConstruction.hok K LimMF (injM ms) shape (limF Γ) y
  hok (legMF Γ ms) y = marksOKM Γ ms ∧ LimConstruction.hok K LimMF (injM ms) shape (legF Γ) y

  -- MarksBG's formerMarks for these heads (Δ is always ε here).
  legMarks : LimMF → Nat → Ctx → List Mark
  legMarks (limMF _ _)  _ _ = []
  legMarks (legMF _ ms) g _ = legMarksAt ms g

limMSpec : (K : Set) (shape : P.Ctx → Maybe P.Ctx) → HeadSpec K
limMSpec K shape = record
  { H         = LimMF
  ; _==H_     = _==LM_
  ; ==H-sound = ==LM-sound
  ; hctx      = hctx
  ; hty       = hty
  ; hok       = hok
  }
  where open LimMConstruction K shape
