------------------------------------------------------------------------
-- (SUB-tail) in place of (SUB-grpd) (ledger S78(b); notes/grpd-datum.md
-- §2, §6; spec §6.9).
--
-- Since S78 the object mark grpd_k is DEFINED from SUB (the retract
-- datum over the k-core), so SUB's own rule may not conclude the atom
-- "Sub(L; π) grpd_{n+1}".  It is restated as the cell clause
--
--   (SUB-tail)  τ = inv,  θ a cell of 𝒦(W, Sub(L; π)) of level > n
--               ⟹  θ inv.
--
-- Encoding.  CaTTExp.Binder.SubOnly gives an occurrence of sub with an
-- inv tail the former mark grpd_{n+1} (subFormerMarks).  In MarksBG that
-- former mark is read in two places:
--   (a) by the cell clauses (OBJ-k) (objRule, on the 0-target of a cell)
--       and (OBJ-seg) (on the objects of a Gray generator) -- this is
--       exactly (SUB-tail), and its (OBJ-seg) analogue;
--   (b) by the kernel's object-mark judgment `mark Γ (mgrpd k)`, which is
--       what a substitution into a grpd-marked entry asks of its image --
--       this is the atom (SUB-grpd).
-- This module keeps (a) and removes (b): `markT` is SubOnly's mark with
-- the grpd atom withheld from sub occurrences.  The cell judgment
-- `judge` is SubOnly's, unchanged (cellT-same, by refl), so every cell
-- of 𝒦(W, Sub) above level n is inv by (SUB-tail) as before, while Sub
-- is no longer accepted where a grpd atom is required.  The datum
-- ⟨1⟩, ε_1 that replaces the atom is typable by SubOnly's SUB-uni
-- (note §2; not checked here).
--
-- PROVED: cellT-same (the cell marks are SubOnly's), markT-⊆ (every
-- markT judgment is a SubOnly judgment; since marks occur only
-- positively in TypingWith's marksOK, this kernel is informally a
-- restriction of SubOnly's, not proved as a statement on derivations), no-atom (no sub occurrence carries a grpd atom).
-- Examples (SubTailExamples): SUB-tail on a 2-cell into Core(L) with
-- the atom absent; negative controls.
-- NOT PROVED here: MarkRen / MarkSub for the kernel built from markT
-- (they need SubOnly's typing derivations to embed into it in the
-- other direction, or a direct proof; ledger S78(b), open).  Soundness
-- of (SUB-tail) is on paper (note §2).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Signature as Old
import CaTTExp.Binder.Syntax as NSyn
open import CaTTExp.Binder.Sub using (SKind; sSub; _==S_)
import CaTTExp.Binder.SubOnly
import CaTTExp.Binder.TypingWith
import CaTTExp.Binder.Signature

module CaTTExp.Binder.SubTail
  (𝕊₀ : Old.Signature)
  (==K-refl : ∀ k → T (Old.Signature._==K_ 𝕊₀ k k))
  (top? : Old.Signature.K 𝕊₀ → Bool)
  (cc : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → List (List Nat) → List (List Nat) → Bool)
  where

module SO = CaTTExp.Binder.SubOnly 𝕊₀ ==K-refl top? cc
open SO using (𝕊; sideD; judge; module SC) public

private
  K = Old.Signature.K 𝕊₀
  module N = NSyn K SKind
open N

-- a sub occurrence (the former whose atom (SUB-grpd) concluded)
isSubOcc : Tm → Bool
isSubOcc (bnd b _ _ _) = b ==S sSub
isSubOcc _             = false

-- the kernel's mark parameter with (SUB-tail) and without (SUB-grpd)
markT : Ctx → Mark → Tm → Bool
markT Γ (mgrpd k) t = SO.mark Γ (mgrpd k) t ∧ not (isSubOcc t)
markT Γ m         t = SO.mark Γ m t

module KernelT = CaTTExp.Binder.TypingWith 𝕊 sideD markT

-- the cell marks (inv, ps) are SubOnly's: (SUB-tail) is objRule at a
-- sub 0-target, unchanged
cellT-same : ∀ Γ t → (markT Γ minv t ≡ SO.mark Γ minv t) × (markT Γ mps t ≡ SO.mark Γ mps t)
cellT-same Γ t = refl , refl

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} p = tt

-- this kernel's marks are SubOnly's marks
markT-⊆ : ∀ Γ m t → T (markT Γ m t) → T (SO.mark Γ m t)
markT-⊆ Γ minv       t p = p
markT-⊆ Γ mps        t p = p
markT-⊆ Γ (mgrpd k)  t p = ∧-l {SO.mark Γ (mgrpd k) t} p
markT-⊆ Γ (mtrunc k) t p = p

private
  not-true : ∀ {a} → T a → T (not a) → ⊥
  not-true {true} _ ()

  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} p = p

-- no sub occurrence carries the grpd atom
no-atom : ∀ Γ k t → T (isSubOcc t) → T (markT Γ (mgrpd k) t) → ⊥
no-atom Γ k t s p = not-true s (∧-r {SO.mark Γ (mgrpd k) t} p)
