------------------------------------------------------------------------
-- The kernel's mark judgment with (LAM-inv) (ledger S77(a), seam K-I4;
-- spec §3.3, §9.3).
--
-- This is CaTTExp.Gray.MarksBG with one more clause:
--
--   (LAM-inv)  a Λ-on-cells occurrence bnd b y Tel ts is inv when every
--              body cell is inv, judged over Γ and the bound telescope.
--
-- Which occurrences are Λ on cells, and how many body cells they have,
-- is a parameter `lamBodies b y Tel` (0: not Λ on cells), as in
-- CaTTExp.Binder.LamInvMark. The body cells are the terms of the last
-- `lamBodies b y Tel` tag entries t →_A t of Tel, after dropping its
-- last `lamSkip b y Tel` entries (0 for Λ; (LIFT-inv) for FULL's ⟨α⟩ and
-- SUB's ⟨β⟩, whose lifted cell is followed by other entries). Body cell j (the
-- entry at index i of Tel) is judged by this whole judgment, in the
-- context the kernel's typing gives it: Γ ⧺ openTel (len Γ) Tel↾i (the
-- entries before it, opened at fresh variables, with their marks), the
-- term opened the same way. Unlike LamInvMark (which judges bodies by
-- (MARK) and (HEAD-inv) only, in a binder environment), every rule of
-- MarksBG applies inside a body: coh rules, (OBJ-k), head marks,
-- nested (LAM-inv).
--
-- The recursion into an opened body is not structural, so the judgment
-- is defined with fuel: `judgeN n` unfolds n times, and `judge Γ t`
-- runs with fuel 1 + sizeTm t. Opening replaces bound variables by
-- variables (size 1 each), so a body's opened term is smaller than the
-- occurrence, and this fuel is never exhausted on a subterm of t or of
-- an opened body (MarksBGLSubst, `fuel`). With lamBodies = λ _ _ _ → 0
-- the clauses are MarksBG's, clause for clause (by inspection; no lemma
-- states this equivalence).
--
-- The other parameters are MarksBG's; the helpers that do not depend on
-- the judgment (typeOf, objRule, cohRules, isGrpd, truncOK) are MarksBG's.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Signature as Old
import CaTTExp.Binder.Syntax as NSyn
open import CaTTExp.Binder.Embed
import CaTTExp.Binder.TypingWith
import CaTTExp.Gray.MarksG
import CaTTExp.Gray.MarksBG
import CaTTExp.Gray.SupportG

module CaTTExp.Gray.MarksBGL
  (𝕊₀ : Old.Signature)
  (cc : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → List (List Nat) → List (List Nat) → Bool)
  (bi : Binders (Old.Signature.K 𝕊₀))
  (cellArg : Binders.B bi → Maybe Nat)
  (formerMarks : Binders.B bi → Nat → NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → List NSyn.Mark)
  (formerInv : NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → Binders.B bi → Nat →
               NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → NSyn.Sub (Old.Signature.K 𝕊₀) (Binders.B bi) →
               List (CaTTExp.Gray.MarksG.IP 𝕊₀ cc) → Bool)
  (termMarks : NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → NSyn.Tm (Old.Signature.K 𝕊₀) (Binders.B bi) → List NSyn.Mark)
  (lamBodies : Binders.B bi → Nat → NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → Nat)
  (lamSkip : Binders.B bi → Nat → NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → Nat)
  where

private
  K = Old.Signature.K 𝕊₀
  B = Binders.B bi
  module N = NSyn K B
  module MG = CaTTExp.Gray.MarksG 𝕊₀ cc
open N
open MG using (IP; ip; jinv; jps)

open CaTTExp.Gray.MarksBG 𝕊₀ cc bi cellArg formerMarks formerInv termMarks public
  using (typeOf; hdAtLeast; endsTy; grpdLe; anyM; isGrpd₀; isGrpd; objRule; subL; nthT;
         objAtT; facOf; cohRules; hookIP; _⊔IP_; truncAt; truncOK₀; truncOK)
open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) bi cellArg using (sideD)

------------------------------------------------------------------------
-- Body cells: the last k entries of a telescope, each with the
-- telescope before it.

untagT : Ty → Maybe Tm
untagT (arr _ t _) = just t
untagT ⋆           = nothing

-- (Tel↾i, t_i) for the last k entries, left to right.
bodiesOf : Nat → Ctx → List (Ctx × Tm)
bodiesOf zero    Tel           = []
bodiesOf (suc k) ε             = []
bodiesOf (suc k) (Tel ▸[ _ ] A) with untagT A
... | just t  = bodiesOf k Tel ++ ((Tel , t) ∷ [])
... | nothing = bodiesOf k Tel

-- Drop the last s entries of a telescope.
dropT : Nat → Ctx → Ctx
dropT zero    Tel            = Tel
dropT (suc s) ε              = ε
dropT (suc s) (Tel ▸[ _ ] _) = dropT s Tel

-- The selected body cells of an occurrence: skip its last
-- lamSkip b y Δ entries, then the last lamBodies b y Δ of the rest.
selBodies : B → Nat → Ctx → List (Ctx × Tm)
selBodies b y Δ = bodiesOf (lamBodies b y Δ) (dropT (lamSkip b y Δ) Δ)

-- A body cell's context and term, opened at fresh variables after Γ.
bodyCtx : Ctx → Ctx → Ctx
bodyCtx Γ Tel = Γ ⧺ openTel (len Γ) Tel

bodyTm : Ctx → Ctx → Tm → Tm
bodyTm Γ Tel t = opTm 0 (fresh (len Γ) (len Tel)) t

------------------------------------------------------------------------
-- The judgment with fuel.

mutual
  judgeN : Nat → Ctx → Tm → IP
  judgeN zero    Γ t = ip false false
  judgeN (suc n) Γ t = hookIP Γ t ⊔IP judgeCN n Γ t

  judgeCN : Nat → Ctx → Tm → IP
  judgeCN n Γ (var x) =
    let i = (minv ∈M marksAt Γ x) ∨ objRule Γ (lookup Γ x)
        p = (mps ∈M marksAt Γ x) ∨ (i ∧ hdAtLeast 1 (lookup Γ x))
    in ip i p
  judgeCN n Γ (bvar _ _) = ip false false
  judgeCN n Γ (cst k) =
    let A = typeOf Γ (cst k)
        i = objRule Γ A
    in ip i (i ∧ hdAtLeast 1 A)
  judgeCN n Γ (coh Θ ⋆ γ) = ip false false
  judgeCN n Γ (coh Θ (arr A t u) γ) =
    let comps = judgeSubN n Γ γ
        rs    = cohRules Γ Θ A t u comps (subL γ)
        ty'   = just (arr A t u [ γ ]ty)
        i     = fst rs ∨ objRule Γ ty'
    in ip i (hdAtLeast 1 ty' ∧ (snd rs ∨ i))
  judgeCN n Γ (bnd b y Δ ts) =
    let A  = typeOf Γ (bnd b y Δ ts)
        ms = formerMarks b y Δ
        i  = ((minv ∈M ms) ∨ formerInv Γ b y Δ ts (judgeSubN n Γ ts) ∨ objRule Γ A) ∨
             lamInvN n Γ b y Δ
    in ip i ((mps ∈M ms) ∨ (i ∧ hdAtLeast 1 A))

  judgeSubN : Nat → Ctx → Sub → List IP
  judgeSubN n Γ ⟨⟩       = []
  judgeSubN n Γ (γ ,ₛ t) = judgeSubN n Γ γ ++ (judgeN n Γ t ∷ [])

  -- (LAM-inv): k ≥ 1 body cells, each inv.
  lamInvN : Nat → Ctx → B → Nat → Ctx → Bool
  lamInvN n Γ b y Δ = (0 <ℕ lamBodies b y Δ) ∧ bodiesInvN n Γ (selBodies b y Δ)

  bodiesInvN : Nat → Ctx → List (Ctx × Tm) → Bool
  bodiesInvN n Γ []               = true
  bodiesInvN n Γ ((Tel , t) ∷ bs) =
    jinv (judgeN n (bodyCtx Γ Tel) (bodyTm Γ Tel t)) ∧ bodiesInvN n Γ bs

judge : Ctx → Tm → IP
judge Γ t = judgeN (suc (sizeTm t)) Γ t

------------------------------------------------------------------------
-- The kernel's mark parameter.

mark : Ctx → Mark → Tm → Bool
mark Γ minv       t = jinv (judge Γ t)
mark Γ mps        t = jps (judge Γ t)
mark Γ (mgrpd k)  t = isGrpd Γ k t
mark Γ (mtrunc k) t = truncOK Γ k t
-- The gap mark has rule (MARK) only: this kernel has no multimaps.
mark Γ (mmix g)   t = varMark Γ (mmix g) t

module Kernel = CaTTExp.Binder.TypingWith (extend 𝕊₀ bi) sideD mark
