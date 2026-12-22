------------------------------------------------------------------------
-- The kernel's mark judgment (CaTTExp.Gray.MarksG, spec §3.2–3.3) on
-- binder syntax, with former clauses (ledger S62(a) step 3).
--
-- This is CaTTExp.Gray.MarksB with MarksG in place of Gray.Marks:
--
--   * the coh rules read SupportG 𝕊₀ cc's cohG and opCaseC on the coh's
--     pasting context, type and boundary *erased* to binder-free syntax
--     (CaTTExp.Gray.DesSideWith; destructors erased to their cell, other
--     formers fail, so a coh over them gets no coh-rule mark);
--   * (OBJ-seg) reads the objects of the head through γ, unerased: a
--     variable or a former occurrence whose marks entail grpd_k′, k′ ≤ h
--     (`isGrpd`, for (OBJ-k) as well);
--   * the object atoms are read with the entailment trunc n ⇒ grpd_k for
--     k ≥ max(1, n + 1) (MarksG's `grpdLe`); MarksB reads grpd and trunc
--     separately;
--   * (OP-ps) concludes at hd ≥ 1 only, and there is no ps* component.
--
-- Former occurrences bnd b y Δ ts get
--   * the marks `formerMarks b y Δ` (as in MarksB: (DES), (DES-inv),
--     head marks such as β, η and cone cells, π at a marked diagram
--     entry, μ_k's sort marks), and
--   * inv when `formerInv Γ b y Δ ts js` holds, where js are the
--     judgments of the arguments ts. This is where (LAM-inv) on a limit
--     (body cells among the arguments) and (BREP-mark) (the generic
--     operation) live; their soundness is that of the clause chosen.
--     A clause that needs judgments under a binder (Λ on cells over an
--     initial model) is not expressible through js.
--   Object marks of a former occurrence come from formerMarks b y Δ
--   alone, which does not see the arguments ts: (T-lim)'s marks on a
--   limit whose diagram vertices are among the arguments are not
--   expressible (they are when the vertices are in the telescope Δ, as
--   for BREP's θ-tags).
--
-- Every term t (of any shape: a variable, a coh, a constant, a former
-- occurrence) also gets the marks `termMarks Γ t`, read as the marks of
-- a variable entry are read: inv and ps directly (with (INV⇒PS) at
-- hom-dimension ≥ 1), and grpd_k / trunc through the same entailments
-- (`isGrpd`, `truncOK`). This is the hook for a clause of the mark
-- judgment on arbitrary terms, such as FULL's (FULL-mark): c(p) ms for
-- every point p through ι, whose subject c(p) is not a former
-- occurrence (CaTTExp.Binder.FullBG; ledger S64(c⁗)(i)). The marks a
-- term gets this way feed every other clause (the coh rules read them
-- through γ's judgments, (OBJ-seg) through isGrpd). Its soundness is
-- that of the clause chosen; MarksBGSubst asks it to be stable under
-- substitution (TermStable). With termMarks = λ _ _ → [] the judgment
-- is the one without the hook.
--
-- `mark` is the kernel's mark parameter, `Kernel` the binder kernel
-- at the variable-form side condition with these marks.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Signature as Old
import CaTTExp.Binder.Syntax as NSyn
open import CaTTExp.Binder.Embed
import CaTTExp.Binder.Mark
import CaTTExp.Binder.TypingWith
import CaTTExp.Gray.MarksG
import CaTTExp.Gray.SupportG

module CaTTExp.Gray.MarksBG
  (𝕊₀ : Old.Signature)
  (cc : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → List (List Nat) → List (List Nat) → Bool)
  (bi : Binders (Old.Signature.K 𝕊₀))
  (cellArg : Binders.B bi → Maybe Nat)
  (formerMarks : Binders.B bi → Nat → NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → List NSyn.Mark)
  (formerInv : NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → Binders.B bi → Nat →
               NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → NSyn.Sub (Old.Signature.K 𝕊₀) (Binders.B bi) →
               List (CaTTExp.Gray.MarksG.IP 𝕊₀ cc) → Bool)
  (termMarks : NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → NSyn.Tm (Old.Signature.K 𝕊₀) (Binders.B bi) → List NSyn.Mark)
  where

private
  K = Old.Signature.K 𝕊₀
  B = Binders.B bi
  module N = NSyn K B
  module MG = CaTTExp.Gray.MarksG 𝕊₀ cc
  module SG = CaTTExp.Gray.SupportG 𝕊₀ cc
open N
open MG using (IP; ip; jinv; jps; Fac; fac; nthIP; dimOf; grayInv; grayPs; tailN)
open SG using (cohG; opCaseC; sideG; cells; homs; topT; objs; Tuple; El)
open import CaTTExp.Gray.DesSideWith 𝕊₀ sideG bi cellArg using (dCtx; dTy; dTm; sideD)

------------------------------------------------------------------------
-- Types and object marks on binder syntax.

typeOf : Ctx → Tm → Maybe Ty
typeOf Γ (var i)        = lookup Γ i
typeOf Γ (bvar _ _)     = nothing
typeOf Γ (coh Θ A γ)    = just (A [ γ ]ty)
typeOf Γ (cst k)        = just (Emb.eTy K B (Old.Signature.ty 𝕊₀ k))
typeOf Γ (bnd b y Δ ts) = just (opTy 0 ts (Binders.bres bi b y Δ))

hdAtLeast : Nat → Maybe Ty → Bool
hdAtLeast n (just A) = n <ℕ dim A
hdAtLeast n nothing  = false

endsTy : Ty → Maybe (Tm × Tm)
endsTy ⋆                     = nothing
endsTy (arr ⋆ s t)           = just (s , t)
endsTy (arr (arr A a b) _ _) = endsTy (arr A a b)

-- The atom entails grpd_k for some k ≤ h (MarksG.grpdLe on the binder
-- kernel's marks).
grpdLe : Nat → Mark → Bool
grpdLe h (mgrpd k)  = k <ℕ suc h
grpdLe h (mtrunc m) = (0 <ℕ h) ∧ ((m ∸ 1) <ℕ suc h)
grpdLe h _          = false

anyM : (Mark → Bool) → List Mark → Bool
anyM p []       = false
anyM p (m ∷ ms) = p m ∨ anyM p ms

-- An object term entails grpd_k for some k ≤ h: a variable through its
-- entry, a former occurrence through formerMarks, any term through
-- termMarks.
isGrpd₀ : Ctx → Nat → Tm → Bool
isGrpd₀ Γ h (var C)        = anyM (grpdLe h) (marksAt Γ C)
isGrpd₀ Γ h (bnd b y Δ ts) = anyM (grpdLe h) (formerMarks b y Δ)
isGrpd₀ Γ h _              = false

isGrpd : Ctx → Nat → Tm → Bool
isGrpd Γ h t = isGrpd₀ Γ h t ∨ anyM (grpdLe h) (termMarks Γ t)

objRule : Ctx → Maybe Ty → Bool
objRule Γ nothing  = false
objRule Γ (just A) with endsTy A
... | just (_ , c) = isGrpd Γ (dim A ∸ 1) c ∧ (1 <ℕ dim A)
... | nothing      = false

------------------------------------------------------------------------
-- The coh rules on the erased head, with γ's judgments and terms.

subL : Sub → List Tm
subL ⟨⟩       = []
subL (γ ,ₛ t) = subL γ ++ (t ∷ [])

nthT : Nat → List Tm → Maybe Tm
nthT _       []       = nothing
nthT zero    (x ∷ _)  = just x
nthT (suc n) (_ ∷ xs) = nthT n xs

objAtT : Ctx → Maybe Tm → Nat → Bool
objAtT Γ (just t) h = isGrpd Γ h t
objAtT Γ nothing  h = false

facOf : Ctx → List El → List IP → List Tm → List Nat → Tuple → List Fac
facOf Γ cs comps ts (o ∷ os) (w ∷ g) =
  fac (dimOf cs w) (nthIP w comps) (objAtT Γ (nthT o ts)) ∷ facOf Γ cs comps ts os g
facOf Γ cs comps ts _ _ = []

cohRules : Ctx → Ctx → Ty → Tm → Tm → List IP → List Tm → Bool × Bool
cohRules Γ Θ A t u comps ts with dCtx Θ | dTy A | dTm t | dTm u
... | just Θ₀ | just A₀ | just t₀ | just u₀ =
  let fs = λ g → facOf Γ (cells Θ₀) comps ts (tailN (objs Θ₀)) g
  in (cohG Θ₀ A₀ t₀ u₀ ∨ (opCaseC Θ₀ A₀ t₀ u₀ ∧ all (λ g → grayInv (fs g)) (topT (homs Θ₀))))
     , (opCaseC Θ₀ A₀ t₀ u₀ ∧ all (λ g → grayPs (fs g)) (topT (homs Θ₀)))
... | _ | _ | _ | _ = false , false

------------------------------------------------------------------------
-- The judgments.

-- The hook: inv and ps from termMarks, with (INV⇒PS) at hom-dimension
-- ≥ 1 as for a variable.
hookIP : Ctx → Tm → IP
hookIP Γ t =
  let i = minv ∈M termMarks Γ t
  in ip i ((mps ∈M termMarks Γ t) ∨ (i ∧ hdAtLeast 1 (typeOf Γ t)))

_⊔IP_ : IP → IP → IP
a ⊔IP b = ip (jinv a ∨ jinv b) (jps a ∨ jps b)

mutual
  judge : Ctx → Tm → IP
  judge Γ t = hookIP Γ t ⊔IP judgeC Γ t

  -- The clauses of MarksB(G) proper.
  judgeC : Ctx → Tm → IP
  judgeC Γ (var x) =
    let i = (minv ∈M marksAt Γ x) ∨ objRule Γ (lookup Γ x)
        p = (mps ∈M marksAt Γ x) ∨ (i ∧ hdAtLeast 1 (lookup Γ x))
    in ip i p
  judgeC Γ (bvar _ _) = ip false false
  judgeC Γ (cst k) =
    let A = typeOf Γ (cst k)
        i = objRule Γ A
    in ip i (i ∧ hdAtLeast 1 A)
  judgeC Γ (coh Θ ⋆ γ) = ip false false
  judgeC Γ (coh Θ (arr A t u) γ) =
    let comps = judgeSub Γ γ
        rs    = cohRules Γ Θ A t u comps (subL γ)
        ty'   = just (arr A t u [ γ ]ty)
        i     = fst rs ∨ objRule Γ ty'
    in ip i (hdAtLeast 1 ty' ∧ (snd rs ∨ i))
  judgeC Γ (bnd b y Δ ts) =
    let A  = typeOf Γ (bnd b y Δ ts)
        ms = formerMarks b y Δ
        i  = (minv ∈M ms) ∨ formerInv Γ b y Δ ts (judgeSub Γ ts) ∨ objRule Γ A
    in ip i ((mps ∈M ms) ∨ (i ∧ hdAtLeast 1 A))

  judgeSub : Ctx → Sub → List IP
  judgeSub Γ ⟨⟩       = []
  judgeSub Γ (γ ,ₛ t) = judgeSub Γ γ ++ (judge Γ t ∷ [])

------------------------------------------------------------------------
-- The kernel's mark parameter.

-- trunc (k − 2) asked of an object term: a variable or former
-- occurrence carrying trunc (k′ − 2) with k′ ≤ k.
truncAt : Nat → Mark → Bool
truncAt k (mtrunc j) = j <ℕ suc k
truncAt k _          = false

truncOK₀ : Ctx → Nat → Tm → Bool
truncOK₀ Γ k (var C)        = anyM (truncAt k) (marksAt Γ C)
truncOK₀ Γ k (bnd b y Δ ts) = anyM (truncAt k) (formerMarks b y Δ)
truncOK₀ Γ k _              = false

truncOK : Ctx → Nat → Tm → Bool
truncOK Γ k t = truncOK₀ Γ k t ∨ anyM (truncAt k) (termMarks Γ t)

mark : Ctx → Mark → Tm → Bool
mark Γ minv       t = jinv (judge Γ t)
mark Γ mps        t = jps (judge Γ t)
mark Γ (mgrpd k)  t = isGrpd Γ k t
mark Γ (mtrunc k) t = truncOK Γ k t
-- The gap mark has rule (MARK) only: this kernel has no multimaps.
mark Γ (mmix g)   t = varMark Γ (mmix g) t

module Kernel = CaTTExp.Binder.TypingWith (extend 𝕊₀ bi) sideD mark
