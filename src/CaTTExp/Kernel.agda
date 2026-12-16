------------------------------------------------------------------------
-- The integrated kernel (review blind spot 5, ledger S77): one binder
-- signature with every binding former the Agda development encodes for
-- the spec's kernel, at the spec's side condition and mark judgment,
-- with one certified checker. This is the module the native checker
-- (checker/) is cross-checked against for binder terms
-- (checker/cross-check.sh, notes/integrated-kernel.md).
--
-- Base. No constants (𝕊₀ = ∅): ⊤ is lim_ε, BREP's ∀ over the empty
-- diagram, as in the native checker (`top := Lim{ | }`).
--
-- Formers (`KF`), each family's interface its own generic construction
-- at this former set (no copy of any rule is made here):
--
--   kb  BREP (CaTTExp.Binder.Brep): ∀, π, Λ (maps, and cells at pt),
--       β/β⁻ (maps and cells), η/η⁻, cone/cone⁻. Δ empty gives limits
--       (lim_Θ, the universal cone, Λ into it); Φ = X gives initial
--       models μΔ (INIT is derived from it, spec §6).
--   kl, ka, kr  S1′, chapter 8 read as BREP in the multimap judgment
--       (CaTTExp.Binder.BrepMM): input lists ⟪–⟫, the slot action, and
--       residual BREP with list apices (A\C, C/A and their legs).
--       U ⊗ V and I are kb's own ∀ at pt.
--   kd  DES (CaTTExp.Binder.Des): t⁻ˡ, t⁻ʳ, λ_t, ρ_t of an inv cell.
--   kg  DESC₀ over a discrete colimit with grpd₁ pieces
--       (CaTTExp.Binder.Desc0): glue, gp, gin_j, gsq_j, and the grpd₁
--       ascription device.
--
-- Side condition. The variable-form side condition of spec ch. 2
-- (`SupportG ∅ ccV`'s sideG), read on the coh's erased pasting context
-- (CaTTExp.Gray.DesSideWith: destructors erase to their cell, other
-- formers fail, so coherence types stay head-free, S69).
--
-- Marks. The kernel's mark judgment on binder syntax
-- (CaTTExp.Gray.MarksBG at ∅, ccV), with these former clauses:
--
--   formerMarks  kd _                  inv   (DES), (DES-inv)
--                kb β, β⁻, η, η⁻,     inv   BREP's comparison cells
--                   cone, cone⁻              (head marks, spec §4)
--                kr β, β⁻, η, η⁻       inv   residual BREP's (K-I5)
--                kg gsq_j              inv   (DESC₀)
--                kb ∀ at pt with θ = X_k     the marks of the sort X_k
--                                            (BREP-mark at an object:
--                                            T-init's grpd)
--                kb Λ at pt whose body is    inv   (BREP-mark at the
--                   an operation o of Δ             generic operation)
--                   marked inv, with Δ-free source
--                kb ∀ at pt, θ = X, Δ an     trunc n  (T-init; n from
--                   algebra signature with          the sources' levels,
--                   targets X                       K-I3)
--                kb ∀ at a non-pt diagram    trunc n  (T-lim, lim only:
--                   with Δ empty                    n from the vertices;
--                                                   ⊤ = lim_ε is trunc 0,
--                                                   i.e. contractible)
--   formerInv    kb Λ at pt whose body is the generic operation
--                π_{X,Δ} ; o with o marked inv (BREP-mark at an
--                operation with source X, K-I2).
--   termMarks    none (FULL-mark's hook: S77(f)).
--
-- Truncation is defined (spec §9, S74): `C : ⋆^{≤n}` is the telescope
-- (C : ⋆)^{grpd}, fill_C : u₀ → v₀ over a finite limit; the kernel has
-- no truncation mark of its own. The mtrunc marks above feed (OBJ-k)
-- only; the cross-check claims typing and inv verdicts, so (T-init) and
-- (T-lim) are checked there only through their inv consequences.
--
-- What is NOT in this signature, and why (each an open ledger item):
--   * FULL and SUB (CaTTExp.Binder.Full, CaTTExp.Binder.Sub): merged in
--     their own modules, wiring here is S77(f);
--   * pseudo limits — BREP's diagrams are unmarked pure contexts, so
--     inv-marked diagram arrows (the native checker's pseudo limits,
--     DESC₀'s comparison into the pseudo pullback) have no encoding;
--   * the clauses (LAM-inv) (K-I4: the judgment does not see bodies
--     under binders), (FULL-mark), chapter 8's A1/C1′/(a′) and the
--     evidence layer (§3.7);
--   * T-init / T-lim at variable sources and products (K8, S77(b)).
--
-- Admissibility. The checker (`infer`) is certified for this signature
-- as is: every `just` carries a derivation of Kernel's typing judgment
-- (CaTTExp.Binder.CheckWith is sound for any interface). Substitution
-- and renaming (CaTTExp.Gray.MarksBGKernel) need BinderLaws for the
-- whole interface; BREP's are open (S52(b1)), so `Admissible` below
-- takes them as an explicit module parameter (not a postulate) and
-- proves everything else it needs (FormerStable, FormerInvStable).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Signature as Old
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature using (Signature)
open import CaTTExp.Binder.Embed using (Binders; extend)
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepMM using (RKind; Shape; _==Sh_; ==Sh-sound; rcode; module MMConstructionG)
import CaTTExp.Binder.Des as Des
open import CaTTExp.Binder.Desc0 using (GF; gGlue; gGp; gAsc; gGin; gGsq; _==GF_; ==GF-sound; module Desc0Construction)
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
import CaTTExp.Binder.Laws
import CaTTExp.Binder.CheckWith
import CaTTExp.Gray.MarksG
import CaTTExp.Gray.MarksBG
import CaTTExp.Gray.MarksBGSubst
import CaTTExp.Gray.MarksBGKernel
import CaTTExp.Gray.SupportG
import CaTTExp.Gray.CcV
import CaTTExp.Binder.Rename
import CaTTExp.Binder.Subst
import CaTTExp.Completeness
import CaTTExp.Binder.Completeness

module CaTTExp.Kernel where

------------------------------------------------------------------------
-- Formers.

data KF : Set where
  kb : BF → KF                          -- BREP
  kl : Nat → KF                         -- ⟪S₁ … S_k⟫          (S1′)
  ka : Nat → Nat → Nat → KF             -- ⟪L, –, R⟫            (S1′)
  kr : RKind → Shape → Nat → KF         -- residual BREP        (S1′)
  kd : Des.DesF → KF                    -- DES
  kg : GF → KF                          -- DESC₀

private
  T∧ : ∀ {a b} → T (a ∧ b) → T a × T b
  T∧ {true} p = tt , p

  rdecode : Nat → RKind
  rdecode 0 = RKind.rAll
  rdecode 1 = RKind.rLeg
  rdecode 2 = RKind.rLam
  rdecode 3 = RKind.rBeta
  rdecode 4 = RKind.rBetaI
  rdecode 5 = RKind.rEta
  rdecode _ = RKind.rEtaI

  rdc : ∀ k → rdecode (rcode k) ≡ k
  rdc RKind.rAll   = refl
  rdc RKind.rLeg   = refl
  rdc RKind.rLam   = refl
  rdc RKind.rBeta  = refl
  rdc RKind.rBetaI = refl
  rdc RKind.rEta   = refl
  rdc RKind.rEtaI  = refl

  rinj : ∀ k l → T (rcode k ==ℕ rcode l) → k ≡ l
  rinj k l h = trans (sym (rdc k)) (trans (cong rdecode (==ℕ-sound _ _ h)) (rdc l))

_==KF_ : KF → KF → Bool
kb a      ==KF kb b      = a ==BF b
kl k      ==KF kl l      = k ==ℕ l
ka a n b  ==KF ka c m d  = (a ==ℕ c) ∧ ((n ==ℕ m) ∧ (b ==ℕ d))
kr k s n  ==KF kr l t m  = (rcode k ==ℕ rcode l) ∧ ((s ==Sh t) ∧ (n ==ℕ m))
kd a      ==KF kd b      = a Des.==D b
kg a      ==KF kg b      = a ==GF b
_         ==KF _         = false

==KF-sound : ∀ x y → T (x ==KF y) → x ≡ y
==KF-sound (kb a) (kb b) h = cong kb (==BF-sound a b h)
==KF-sound (kl k) (kl l) h = cong kl (==ℕ-sound k l h)
==KF-sound (ka a n b) (ka c m d) h =
  let (h₁ , h₂) = T∧ {a ==ℕ c} h
      (h₃ , h₄) = T∧ {n ==ℕ m} h₂ in
  trans (cong (λ z → ka z n b) (==ℕ-sound a c h₁))
        (cong₂ (ka c) (==ℕ-sound n m h₃) (==ℕ-sound b d h₄))
==KF-sound (kr k s n) (kr l t m) h =
  let (h₁ , h₂) = T∧ {rcode k ==ℕ rcode l} h
      (h₃ , h₄) = T∧ {s ==Sh t} h₂ in
  trans (cong (λ z → kr z s n) (rinj k l h₁))
        (cong₂ (kr l) (==Sh-sound s t h₃) (==ℕ-sound n m h₄))
==KF-sound (kd a) (kd b) h = cong kd (Des.==D-sound a b h)
==KF-sound (kg a) (kg b) h = cong kg (==GF-sound a b h)

------------------------------------------------------------------------
-- The interface.

𝕊₀ : Old.Signature
𝕊₀ = P.∅

K : Set
K = Old.Signature.K 𝕊₀

private
  eqK : K → K → Bool
  eqK = Old.Signature._==K_ 𝕊₀
  eqK-sound : ∀ k l → T (eqK k l) → k ≡ l
  eqK-sound = Old.Signature.==K-sound 𝕊₀
  noTop : K → Bool
  noTop ()

-- The cone shape of BREP's diagrams (CaTTExp.Binder.LimHeads' cone).
shape : P.Ctx → Maybe P.Ctx
shape = coneShape

open Syntax K KF
open Equality eqK eqK-sound _==KF_ ==KF-sound using (_==Ty_; ==Ty-sound; _==Tm_; ==Tm-sound) public

module MMC = MMConstructionG K KF eqK eqK-sound _==KF_ ==KF-sound kb kl ka kr noTop shape
module DC  = Des.DesConstruction K KF kd
module GC  = Desc0Construction K KF eqK eqK-sound _==KF_ ==KF-sound kb kg kd noTop shape

kside : KF → Nat → Ctx → Bool
kside (kb b)      = MMC.side b
kside (kl k)      = MMC.lstSide k
kside (ka a n b)  = MMC.actSide a n b
kside (kr k s n)  = MMC.rside k s n
kside (kd b)      = DC.side b
kside (kg g)      = GC.side g

kargs : KF → Nat → Ctx → Ctx
kargs (kb b)      = MMC.args b
kargs (kl k)      = λ _ _ → MMC.objs k
kargs (ka a n b)  = λ _ _ → MMC.actArgs a n b
kargs (kr k s n)  = MMC.rargs k s n
kargs (kd b)      = DC.args b
kargs (kg g)      = GC.args g

kres : KF → Nat → Ctx → Ty
kres (kb b)      = MMC.res b
kres (kl k)      = λ _ _ → ⋆
kres (ka a n b)  = λ _ _ → MMC.actRes a n b
kres (kr k s n)  = MMC.rres k s n
kres (kd b)      = DC.res b
kres (kg g)      = GC.res g

bi : Binders K
bi = record
  { B = KF ; _==B_ = _==KF_ ; ==B-sound = ==KF-sound
  ; bside = kside ; bargs = kargs ; bres = kres }

𝕊 : Signature
𝕊 = extend 𝕊₀ bi

------------------------------------------------------------------------
-- Marks.

cellArg : KF → Maybe Nat
cellArg (kd b) = Des.cellArgD b
cellArg _      = nothing

-- The last entry of a telescope.
lastEntry : Ctx → Maybe (List Mark × Ty)
lastEntry ε             = nothing
lastEntry (Δ ▸[ ms ] A) = just (ms , A)

-- The entry bvar 0 k of a binder's own telescope, read off a term.
endBV : Tm → Maybe Nat
endBV (bvar zero k) = just k
endBV _             = nothing

sameBV : Maybe Nat → Maybe Nat → Maybe Nat
sameBV (just k) (just k′) = if k ==ℕ k′ then just k else nothing
sameBV _        _         = nothing

pickMarks : Ctx → Maybe Nat → List Mark
pickMarks Δ (just k) = marksAt Δ k
pickMarks Δ nothing  = []

-- ∀ at pt with θ = X_k (a sort of Δ): the telescope ends in the
-- θ-tag tag ⋆ X_k; the sort's marks.
allMarks : Ctx → List Mark
allMarks (Δ ▸[ [] ] arr ⋆ s t) = pickMarks Δ (sameBV (endBV s) (endBV t))
allMarks _                     = []

-- Λ at pt whose body is an operation o = bvar 0 j of Δ marked inv,
-- with Δ-free source: the telescope ends in the body tag tag A o.
invAt : Ctx → Maybe Nat → List Mark
invAt Δ (just j) = if minv ∈M marksAt Δ j then minv ∷ [] else []
invAt Δ nothing  = []

lamMarks : Ctx → List Mark
lamMarks (Δ ▸[ [] ] arr A s t) = invAt Δ (sameBV (endBV s) (endBV t))
lamMarks _                     = []

-- Marks that do not depend on the telescope's terms beyond its bound
-- variables (equal under a locally closed substitution).
baseMarks : KF → Nat → Ctx → List Mark
baseMarks (kd _)                 y Δ = minv ∷ []
baseMarks (kb (brep kBeta  _))   y Δ = minv ∷ []
baseMarks (kb (brep kBetaI _))   y Δ = minv ∷ []
baseMarks (kb (brep kEta   _))   y Δ = minv ∷ []
baseMarks (kb (brep kEtaI  _))   y Δ = minv ∷ []
baseMarks (kb (brep kCone  _))   y Δ = minv ∷ []
baseMarks (kb (brep kConeI _))   y Δ = minv ∷ []
baseMarks (kg (gGsq _))          y Δ = minv ∷ []
baseMarks (kr RKind.rBeta  _ _)   y Δ = minv ∷ []
baseMarks (kr RKind.rBetaI _ _)   y Δ = minv ∷ []
baseMarks (kr RKind.rEta   _ _)   y Δ = minv ∷ []
baseMarks (kr RKind.rEtaI  _ _)   y Δ = minv ∷ []
baseMarks (kb (brep kAll Θ))     y Δ = if isPt Θ then allMarks Δ else []
baseMarks (kb (brep kLam Θ))     y Δ = if isPt Θ then lamMarks Δ else []
baseMarks _                      y Δ = []

-- Truncation levels (the index k of mtrunc k, n = k − 2): nothing
-- when no level is established.
maxM : Maybe Nat → Maybe Nat → Maybe Nat
maxM (just a) (just b) = just (max a b)
maxM _        _        = nothing

minM : Maybe Nat → Maybe Nat → Maybe Nat
minM (just a) (just b) = just (if a <ℕ b then a else b)
minM (just a) nothing  = just a
minM nothing  m        = m

minT : List Mark → Maybe Nat
minT []              = nothing
minT (mtrunc k ∷ ms) = minM (just k) (minT ms)
minT (minv ∷ ms)     = minT ms
minT (mps ∷ ms)      = minT ms
minT (mgrpd _ ∷ ms)  = minT ms

toM : Maybe Nat → List Mark
toM (just k) = mtrunc k ∷ []
toM nothing  = []

-- Variable-free terms (no `var`): a substitution leaves them unchanged.
mutual
  vfTy : Ty → Bool
  vfTy ⋆           = true
  vfTy (arr A t u) = vfTy A ∧ vfTm t ∧ vfTm u

  vfTm : Tm → Bool
  vfTm (var _)       = false
  vfTm (bvar _ _)    = true
  vfTm (coh Θ A τ)   = vfSub τ
  vfTm (cst _)       = true
  vfTm (bnd _ _ Δ τ) = vfTel Δ ∧ vfSub τ

  vfTel : Ctx → Bool
  vfTel ε            = true
  vfTel (Δ ▸[ _ ] A) = vfTel Δ ∧ vfTy A

  vfSub : Sub → Bool
  vfSub ⟨⟩       = true
  vfSub (τ ,ₛ t) = vfSub τ ∧ vfTm t

isBV00 : Tm → Bool
isBV00 (bvar zero zero) = true
isBV00 _                = false

bv00-eq : ∀ t → T (isBV00 t) → t ≡ bvar zero zero
bv00-eq (bvar zero zero) _ = refl

isZ : Maybe Nat → Bool
isZ (just zero) = true
isZ _           = false

-- (T-init) and (T-lim) on the part of a telescope the kernel can read
-- without the context: a source or vertex counts when it is a
-- variable-free, Δ-free former occurrence whose own marks give a
-- truncation level. Variables (whose marks are in Γ, which former
-- marks do not see) and other terms give no level, so the clause
-- then concludes nothing. The native checker also reads variables'
-- marks and finite products (K8): a recorded seam.
mutual
  formerMarks : KF → Nat → Ctx → List Mark
  formerMarks b y Δ = baseMarks b y Δ ++ tMarks b y Δ

  tMarks : KF → Nat → Ctx → List Mark
  -- (T-lim) is a clause on lim (Δ empty): the telescope is exactly
  -- the θ-tags.
  tMarks (kb (brep kAll Θ)) y Δ =
    if isPt Θ then tinitM Δ else (if len Δ ==ℕ P.len Θ then toM (tlim Δ) else [])
  tMarks _                  y Δ = []

  truncTm : Tm → Maybe Nat
  truncTm (bnd b y Δ _) = minT (formerMarks b y Δ)
  truncTm _             = nothing

  -- A source X (bvar 0 0) contributes nothing (level 0 is neutral).
  srcT : Tm → Maybe Nat
  srcT s = if vfTm s then (if isBV00 s then just zero
                           else (if lcTm? 0 s then truncTm s else nothing))
           else nothing

  vtxT : Tm → Maybe Nat
  vtxT a = if vfTm a ∧ lcTm? 0 a then truncTm a else nothing

  -- (T-init) at the carrier X = bvar 0 0: entries X : ⋆, then
  -- operations s → t with s X or a level; n = max(0, levels).
  tinitE : Ctx → Maybe Nat
  tinitE ε            = nothing
  tinitE (Δ ▸[ _ ] A) = tinitA Δ A

  tinitA : Ctx → Ty → Maybe Nat
  tinitA Δ             (arr ⋆ s t)         = if isBV00 t then maxM (tinitE Δ) (srcT s) else nothing
  tinitA Δ             (arr (arr _ _ _) _ _) = nothing
  tinitA ε             ⋆                   = just 2
  tinitA (_ ▸[ _ ] _)  ⋆                   = nothing

  tinitM : Ctx → List Mark
  tinitM (Δ ▸[ [] ] arr ⋆ s t) = if isZ (sameBV (endBV s) (endBV t)) then toM (tinitE Δ) else []
  tinitM _                     = []

  -- (T-lim) over the θ-tags: every object vertex (tag ⋆ a) has a
  -- level; n = max(−2, levels).
  tlim : Ctx → Maybe Nat
  tlim ε                              = just 0
  tlim (Δ ▸[ _ ] ⋆)                   = tlim Δ
  tlim (Δ ▸[ _ ] arr ⋆ a _)           = maxM (tlim Δ) (vtxT a)
  tlim (Δ ▸[ _ ] arr (arr _ _ _) _ _) = tlim Δ

cc : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → List (List Nat) → List (List Nat) → Bool
cc = CaTTExp.Gray.CcV.ccV 𝕊₀

-- (BREP-mark) at an operation o = X_j of Δ with source X: the generic
-- model's operation is Λ(π_{X,Δ} ; o), and it is inv when o is. The
-- body is compared with the canonical π_{X,Δ} ; o built from the
-- telescope itself (the variable model, bvar 0 0 … bvar 0 (m-1)).
bvPreK : Nat → Sub
bvPreK zero    = ⟨⟩
bvPreK (suc k) = bvPreK k ,ₛ bvar 0 k

canonOp : Ctx → Nat → Tm
canonOp Tθ j =
  DC.comp 0 ⟨⟩ (MMC.allTm pt Tθ) (bvar 0 0)
               (MMC.legTm pt Tθ 0 (bvPreK (len Tθ ∸ 1))) (bvar 0 0) (bvar 0 j)

opIdx : Tm → Maybe Nat
opIdx (coh _ _ (_ ,ₛ bvar zero j)) = just j
opIdx _                            = nothing

genAt : Ctx → Tm → Maybe Nat → Bool
genAt Tθ c (just j) = (c ==Tm canonOp Tθ j) ∧ (minv ∈M marksAt Tθ j)
genAt Tθ c nothing  = false

-- The kernel's own premises for Λ at pt fix the shape of the rest of
-- the telescope (a tag W and the body cell); only the body is read.
genOp : Ctx → Bool
genOp (Tθ ▸[ _ ] _ ▸[ _ ] arr _ c _) = genAt Tθ c (opIdx c)
genOp _ = false

formerInv : Ctx → KF → Nat → Ctx → Sub → List (CaTTExp.Gray.MarksG.IP 𝕊₀ cc) → Bool
formerInv _ (kb (brep kLam Θ)) y Tel _ _ = isPt Θ ∧ genOp Tel
formerInv _ _                  _ _   _ _ = false

-- No clause on arbitrary terms yet (FULL-mark's hook: ledger S77(f)).
noTermMarks : Ctx → Tm → List Mark
noTermMarks _ _ = []

open CaTTExp.Gray.MarksBG 𝕊₀ cc bi cellArg formerMarks formerInv noTermMarks public using (mark; judge; anyM)
open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) bi cellArg public using (sideD)

-- The typing judgment of the integrated kernel.
module Kernel = CaTTExp.Gray.MarksBG.Kernel 𝕊₀ cc bi cellArg formerMarks formerInv noTermMarks

-- Its certified checker.
module Check = CaTTExp.Binder.CheckWith 𝕊 sideD mark
open Check public using (infer; ctx?)


tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = infer Γ t >>= λ r → just (fst r)

-- Does Γ ⊢ t : A hold, by the checker (a `true` carries a derivation:
-- `sound` below).
checks : Ctx → Tm → Ty → Bool
checks Γ t A with tyOf Γ t
... | just B  = B ==Ty A
... | nothing = false

sound : ∀ Γ t A → T (checks Γ t A) → Γ Kernel.⊢tm t ∶ A
sound Γ t A p with infer Γ t
... | just (B , d) = subst (Γ Kernel.⊢tm t ∶_) (==Ty-sound B A p) d

------------------------------------------------------------------------
-- Admissibility of substitution, relative to the binder laws.

open CaTTExp.Binder.Laws 𝕊 using (Closed; BinderLaws)

private
  module MS = CaTTExp.Gray.MarksBGSubst 𝕊₀ cc bi cellArg formerMarks formerInv noTermMarks
  module MK = CaTTExp.Gray.MarksBGKernel 𝕊₀ cc bi cellArg formerMarks formerInv noTermMarks
  module RS = CaTTExp.Binder.Subst 𝕊 sideD mark
  module RR = CaTTExp.Binder.Rename 𝕊 sideD mark

closed : Closed
closed ()

open import CaTTExp.Binder.SyntaxLemmas K KF using (len-tel[]; LC; lc-lookup)

private
  marksAt-[] : ∀ Δ σ j → marksAt (Δ [ σ ]tel) j ≡ marksAt Δ j
  marksAt-[] ε             σ j = refl
  marksAt-[] (Δ ▸[ ms ] A) σ j rewrite len-tel[] Δ σ with j ==ℕ len Δ
  ... | true  = refl
  ... | false = marksAt-[] Δ σ j

  -- A locally closed substitution creates no bound variable.
  endBV-[] : ∀ t σ → LC σ → endBV (t [ σ ]tm) ≡ endBV t
  endBV-[] (var x) σ l with lookupₛ σ x | lc-lookup σ x l
  ... | var _       | _ = refl
  ... | bvar _ _    | ()
  ... | coh _ _ _   | _ = refl
  ... | cst ()      | _
  ... | bnd _ _ _ _ | _ = refl
  endBV-[] (bvar zero k)    σ l = refl
  endBV-[] (bvar (suc _) _) σ l = refl
  endBV-[] (coh _ _ _)      σ l = refl
  endBV-[] (cst ())         σ l
  endBV-[] (bnd _ _ _ _)    σ l = refl

  pick-[] : ∀ Δ σ m → pickMarks (Δ [ σ ]tel) m ≡ pickMarks Δ m
  pick-[] Δ σ (just k) = marksAt-[] Δ σ k
  pick-[] Δ σ nothing  = refl

  invAt-[] : ∀ Δ σ m → invAt (Δ [ σ ]tel) m ≡ invAt Δ m
  invAt-[] Δ σ (just j) rewrite marksAt-[] Δ σ j = refl
  invAt-[] Δ σ nothing  = refl

  allMarks-[] : ∀ Δ σ → LC σ → allMarks (Δ [ σ ]tel) ≡ allMarks Δ
  allMarks-[] ε σ l = refl
  allMarks-[] (Δ ▸[ [] ] ⋆) σ l = refl
  allMarks-[] (Δ ▸[ [] ] arr ⋆ s t) σ l
    rewrite endBV-[] s σ l | endBV-[] t σ l = pick-[] Δ σ (sameBV (endBV s) (endBV t))
  allMarks-[] (Δ ▸[ [] ] arr (arr _ _ _) _ _) σ l = refl
  allMarks-[] (Δ ▸[ _ ∷ _ ] _) σ l = refl

  lamMarks-[] : ∀ Δ σ → LC σ → lamMarks (Δ [ σ ]tel) ≡ lamMarks Δ
  lamMarks-[] ε σ l = refl
  lamMarks-[] (Δ ▸[ [] ] ⋆) σ l = refl
  lamMarks-[] (Δ ▸[ [] ] arr A s t) σ l
    rewrite endBV-[] s σ l | endBV-[] t σ l = invAt-[] Δ σ (sameBV (endBV s) (endBV t))
  lamMarks-[] (Δ ▸[ _ ∷ _ ] _) σ l = refl

-- baseMarks does not see a substitution of the telescope.
fstabEq : ∀ b y Δ σ → LC σ → baseMarks b y (Δ [ σ ]tel) ≡ baseMarks b y Δ
fstabEq (kd _)               y Δ σ l = refl
fstabEq (kb (brep kBeta  _)) y Δ σ l = refl
fstabEq (kb (brep kBetaI _)) y Δ σ l = refl
fstabEq (kb (brep kEta   _)) y Δ σ l = refl
fstabEq (kb (brep kEtaI  _)) y Δ σ l = refl
fstabEq (kb (brep kCone  _)) y Δ σ l = refl
fstabEq (kb (brep kConeI _)) y Δ σ l = refl
fstabEq (kb (brep kLeg   _)) y Δ σ l = refl
fstabEq (kb (brep kAll   Θ)) y Δ σ l with isPt Θ
... | true  = allMarks-[] Δ σ l
... | false = refl
fstabEq (kb (brep kLam   Θ)) y Δ σ l with isPt Θ
... | true  = lamMarks-[] Δ σ l
... | false = refl
fstabEq (kg gGlue)    y Δ σ l = refl
fstabEq (kg gGp)      y Δ σ l = refl
fstabEq (kg gAsc)     y Δ σ l = refl
fstabEq (kg (gGin _)) y Δ σ l = refl
fstabEq (kg (gGsq _)) y Δ σ l = refl
fstabEq (kl _)        y Δ σ l = refl
fstabEq (ka _ _ _)    y Δ σ l = refl
fstabEq (kr RKind.rAll   _ _) y Δ σ l = refl
fstabEq (kr RKind.rLeg   _ _) y Δ σ l = refl
fstabEq (kr RKind.rLam   _ _) y Δ σ l = refl
fstabEq (kr RKind.rBeta  _ _) y Δ σ l = refl
fstabEq (kr RKind.rBetaI _ _) y Δ σ l = refl
fstabEq (kr RKind.rEta   _ _) y Δ σ l = refl
fstabEq (kr RKind.rEtaI  _ _) y Δ σ l = refl

-- Reflexivity of syntactic equality for this interface (for fistab).
private
  module PC = CaTTExp.Completeness P.∅ (λ _ _ _ _ → true) (λ ()) (λ ())

  ∧T′ : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧T′ {true} _ q = q

  ==Sh-refl : ∀ s → T (s ==Sh s)
  ==Sh-refl []            = tt
  ==Sh-refl ((a , b) ∷ s) = ∧T′ (==ℕ-refl a) (∧T′ (==ℕ-refl b) (==Sh-refl s))

  ==GF-refl : ∀ g → T (g ==GF g)
  ==GF-refl gGlue    = tt
  ==GF-refl gGp      = tt
  ==GF-refl gAsc     = tt
  ==GF-refl (gGin i) = ==ℕ-refl i
  ==GF-refl (gGsq i) = ==ℕ-refl i

  ==KF-refl : ∀ b → T (b ==KF b)
  ==KF-refl (kb (brep k Θ)) = ∧T′ (==ℕ-refl (kcode k)) (PC.==Ctx-refl Θ)
  ==KF-refl (kl k)          = ==ℕ-refl k
  ==KF-refl (ka a n b)      = ∧T′ (==ℕ-refl a) (∧T′ (==ℕ-refl n) (==ℕ-refl b))
  ==KF-refl (kr k s n)      = ∧T′ (==ℕ-refl (rcode k)) (∧T′ (==Sh-refl s) (==ℕ-refl n))
  ==KF-refl (kd a)          = Des.==D-refl a
  ==KF-refl (kg g)          = ==GF-refl g

  module BC = CaTTExp.Binder.Completeness 𝕊 sideD mark (λ ()) ==KF-refl (λ ())

  bvPreK-∘ : ∀ k σ → bvPreK k ∘ σ ≡ bvPreK k
  bvPreK-∘ zero    σ = refl
  bvPreK-∘ (suc k) σ = cong (_,ₛ bvar 0 k) (bvPreK-∘ k σ)

  canonOp-[] : ∀ Tθ j σ → canonOp Tθ j [ σ ]tm ≡ canonOp (Tθ [ σ ]tel) j
  canonOp-[] Tθ j σ rewrite bvPreK-∘ (len Tθ ∸ 1) σ | len-tel[] Tθ σ = refl

  genAt-[] : ∀ Tθ j σ → T (minv ∈M marksAt Tθ j) →
             T (genAt (Tθ [ σ ]tel) (canonOp (Tθ [ σ ]tel) j) (just j))
  genAt-[] Tθ j σ h =
    ∧T′ (BC.==Tm-refl (canonOp (Tθ [ σ ]tel) j))
        (subst (λ ms → T (minv ∈M ms)) (sym (marksAt-[] Tθ σ j)) h)

  genOp-[] : ∀ Tel σ → T (genOp Tel) → T (genOp (Tel [ σ ]tel))
  genOp-[] ε                               σ ()
  genOp-[] (ε ▸[ _ ] _)                    σ ()
  genOp-[] (_ ▸[ _ ] _ ▸[ _ ] ⋆)           σ ()
  genOp-[] (Tθ ▸[ _ ] _ ▸[ _ ] arr _ c _)  σ h with opIdx c
  ... | nothing = ⊥-elim h
  ... | just j
    with c ==Tm canonOp Tθ j in e
  ... | false = ⊥-elim h
  ... | true
    rewrite ==Tm-sound c (canonOp Tθ j) (subst T (sym e) tt) =
    subst (λ x → T (genAt (Tθ [ σ ]tel) x (opIdx x))) (sym (canonOp-[] Tθ j σ))
          (genAt-[] Tθ j σ h)

-- The truncation clauses only grow under a substitution: a level
-- read from a variable-free term is unchanged, and a missing level may
-- appear (a variable instantiated by a former).
private
  mutual
    vf-ty : ∀ A σ → T (vfTy A) → A [ σ ]ty ≡ A
    vf-ty ⋆           σ h = refl
    vf-ty (arr A t u) σ h =
      cong₃ arr (vf-ty A σ (∧-fst {vfTy A} h))
                (vf-tm t σ (∧-fst {vfTm t} (∧-snd {vfTy A} h)))
                (vf-tm u σ (∧-snd {vfTm t} (∧-snd {vfTy A} h)))

    vf-tm : ∀ t σ → T (vfTm t) → t [ σ ]tm ≡ t
    vf-tm (var _)       σ ()
    vf-tm (bvar _ _)    σ h = refl
    vf-tm (coh Θ A τ)   σ h = cong (coh Θ A) (vf-sub τ σ h)
    vf-tm (cst _)       σ h = refl
    vf-tm (bnd b y Δ τ) σ h =
      cong₂ (bnd b y) (vf-tel Δ σ (∧-fst {vfTel Δ} h)) (vf-sub τ σ (∧-snd {vfTel Δ} h))

    vf-tel : ∀ Δ σ → T (vfTel Δ) → Δ [ σ ]tel ≡ Δ
    vf-tel ε            σ h = refl
    vf-tel (Δ ▸[ m ] A) σ h =
      cong₂ (_▸[ m ]_) (vf-tel Δ σ (∧-fst {vfTel Δ} h)) (vf-ty A σ (∧-snd {vfTel Δ} h))

    vf-sub : ∀ τ σ → T (vfSub τ) → τ ∘ σ ≡ τ
    vf-sub ⟨⟩       σ h = refl
    vf-sub (τ ,ₛ t) σ h =
      cong₂ _,ₛ_ (vf-sub τ σ (∧-fst {vfSub τ} h)) (vf-tm t σ (∧-snd {vfSub τ} h))

    cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′} →
            a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
    cong₃ f refl refl refl = refl

  -- x grows to y: x has nothing, or y is x.
  data Grows {A : Set} : Maybe A → Maybe A → Set where
    from-nothing : ∀ {y} → Grows nothing y
    unchanged    : ∀ {x} → Grows x x

  maxM-grows : ∀ {a a′ b b′} → Grows a a′ → Grows b b′ → Grows (maxM a b) (maxM a′ b′)
  maxM-grows {b = b} from-nothing _ = from-nothing
  maxM-grows {a = nothing}  unchanged _ = from-nothing
  maxM-grows {a = just _}   unchanged from-nothing = from-nothing
  maxM-grows {a = just _}   unchanged unchanged    = unchanged

  srcT-[] : ∀ s σ → Grows (srcT s) (srcT (s [ σ ]tm))
  srcT-[] s σ with vfTm s in e
  ... | false = from-nothing
  ... | true rewrite vf-tm s σ (subst T (sym e) tt) | e = unchanged

  vtxT-[] : ∀ a σ → Grows (vtxT a) (vtxT (a [ σ ]tm))
  vtxT-[] a σ with vfTm a in e
  ... | false = from-nothing
  ... | true rewrite vf-tm a σ (subst T (sym e) tt) | e = unchanged

  tinitE-[] : ∀ Δ σ → Grows (tinitE Δ) (tinitE (Δ [ σ ]tel))
  tinitE-[] ε                               σ = from-nothing
  tinitE-[] (ε ▸[ _ ] ⋆)                    σ = unchanged
  tinitE-[] ((_ ▸[ _ ] _) ▸[ _ ] ⋆)         σ = from-nothing
  tinitE-[] (Δ ▸[ _ ] arr ⋆ s t)            σ with isBV00 t in e
  ... | false = from-nothing
  ... | true rewrite bv00-eq t (subst T (sym e) tt) = maxM-grows (tinitE-[] Δ σ) (srcT-[] s σ)
  tinitE-[] (Δ ▸[ _ ] arr (arr _ _ _) _ _)  σ = from-nothing

  tlim-[] : ∀ Δ σ → Grows (tlim Δ) (tlim (Δ [ σ ]tel))
  tlim-[] ε                              σ = unchanged
  tlim-[] (Δ ▸[ _ ] ⋆)                   σ = tlim-[] Δ σ
  tlim-[] (Δ ▸[ _ ] arr ⋆ a _)           σ = maxM-grows (tlim-[] Δ σ) (vtxT-[] a σ)
  tlim-[] (Δ ▸[ _ ] arr (arr _ _ _) _ _) σ = tlim-[] Δ σ

  -- The truncation marks: empty before, or unchanged.
  data GrowsL : List Mark → List Mark → Set where
    from-[]  : ∀ {y} → GrowsL [] y
    same     : ∀ {x} → GrowsL x x

  toM-grows : ∀ {a b} → Grows a b → GrowsL (toM a) (toM b)
  toM-grows from-nothing = from-[]
  toM-grows unchanged    = same

  tinitM-[] : ∀ Δ σ → LC σ → GrowsL (tinitM Δ) (tinitM (Δ [ σ ]tel))
  tinitM-[] ε σ l = same
  tinitM-[] (Δ ▸[ [] ] ⋆) σ l = same
  tinitM-[] (Δ ▸[ [] ] arr ⋆ s t) σ l
    rewrite endBV-[] s σ l | endBV-[] t σ l
    with isZ (sameBV (endBV s) (endBV t))
  ... | true  = toM-grows (tinitE-[] Δ σ)
  ... | false = same
  tinitM-[] (Δ ▸[ [] ] arr (arr _ _ _) _ _) σ l = same
  tinitM-[] (Δ ▸[ _ ∷ _ ] _) σ l = same

  tMarks-[] : ∀ b y Δ σ → LC σ → GrowsL (tMarks b y Δ) (tMarks b y (Δ [ σ ]tel))
  tMarks-[] (kb (brep kAll Θ)) y Δ σ l with isPt Θ
  ... | true  = tinitM-[] Δ σ l
  ... | false rewrite len-tel[] Δ σ with len Δ ==ℕ P.len Θ
  ...   | true  = toM-grows (tlim-[] Δ σ)
  ...   | false = same
  tMarks-[] (kb (brep kLeg   _)) y Δ σ l = same
  tMarks-[] (kb (brep kLam   _)) y Δ σ l = same
  tMarks-[] (kb (brep kBeta  _)) y Δ σ l = same
  tMarks-[] (kb (brep kBetaI _)) y Δ σ l = same
  tMarks-[] (kb (brep kEta   _)) y Δ σ l = same
  tMarks-[] (kb (brep kEtaI  _)) y Δ σ l = same
  tMarks-[] (kb (brep kCone  _)) y Δ σ l = same
  tMarks-[] (kb (brep kConeI _)) y Δ σ l = same
  tMarks-[] (kl _)       y Δ σ l = same
  tMarks-[] (ka _ _ _)   y Δ σ l = same
  tMarks-[] (kr _ _ _)   y Δ σ l = same
  tMarks-[] (kd _)       y Δ σ l = same
  tMarks-[] (kg _)       y Δ σ l = same

  anyM-++ : ∀ p xs ys → anyM p (xs ++ ys) ≡ (anyM p xs ∨ anyM p ys)
  anyM-++ p []       ys = refl
  anyM-++ p (x ∷ xs) ys with p x
  ... | true  = refl
  ... | false = anyM-++ p xs ys

  grow-any : ∀ p a {xs ys} → GrowsL xs ys → T (a ∨ anyM p xs) → T (a ∨ anyM p ys)
  grow-any p true  _       _ = tt
  grow-any p false from-[] ()
  grow-any p false same    h = h

fstab : MS.FormerStable
fstab b y Δ σ l p q
  rewrite anyM-++ p (baseMarks b y (Δ [ σ ]tel)) (tMarks b y (Δ [ σ ]tel))
        | fstabEq b y Δ σ l =
  grow-any p (anyM p (baseMarks b y Δ)) (tMarks-[] b y Δ σ l)
           (subst T (anyM-++ p (baseMarks b y Δ) (tMarks b y Δ)) q)

tstab : MS.TermStable
tstab _ _ _ _ ()

fistab : MS.FormerInvStable
fistab {σ = σ} {b = kb (brep kLam D)} {Θ = Tel} _ h =
  ∧T′ (∧-fst {isPt D} h) (genOp-[] Tel σ (∧-snd {isPt D} h))
fistab {b = kb (brep kAll   _)} _ ()
fistab {b = kb (brep kLeg   _)} _ ()
fistab {b = kb (brep kBeta  _)} _ ()
fistab {b = kb (brep kBetaI _)} _ ()
fistab {b = kb (brep kEta   _)} _ ()
fistab {b = kb (brep kEtaI  _)} _ ()
fistab {b = kb (brep kCone  _)} _ ()
fistab {b = kb (brep kConeI _)} _ ()
fistab {b = kl _}       _ ()
fistab {b = ka _ _ _}   _ ()
fistab {b = kr _ _ _}   _ ()
fistab {b = kd _}       _ ()
fistab {b = kg _}       _ ()

-- Given the binder laws of this interface (open for BREP: S52(b1);
-- for BrepMM, DESC₀: not proved either), substitution and renaming
-- are admissible in the integrated kernel with its marks.
module Admissible (laws : BinderLaws) where

  markVar : RS.MarkVar
  markVar = MK.markVar

  markSub : RS.MarkSub
  markSub {Γ} {Δ} {σ} {t} {A} {m} =
    MK.markSub closed laws fstab (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) tstab {Γ} {Δ} {σ} {t} {A} {m}

  markRen : RR.MarkRen
  markRen {Γ} {Γ′} {ρ} {t} {A} {m} =
    MK.markRen closed laws fstab (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) tstab {Γ} {Γ′} {ρ} {t} {A} {m}

  tm[] : ∀ {Γ Δ t A σ} → Γ Kernel.⊢tm t ∶ A → Δ Kernel.⊢sub σ ∶ Γ → Δ Kernel.⊢tm t [ σ ]tm ∶ A [ σ ]ty
  tm[] = RS.tm[] closed laws (λ {Γ} {Γ′} {ρ} {t} {A} {m} → markRen {Γ} {Γ′} {ρ} {t} {A} {m})
                             (λ {Γ} {Δ} {σ} {t} {A} {m} → markSub {Γ} {Δ} {σ} {t} {A} {m}) markVar
