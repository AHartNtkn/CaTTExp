------------------------------------------------------------------------
-- The integrated kernel (review blind spot 5, ledger S75): one binder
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
--                kg gsq_j              inv   (DESC₀)
--                kb ∀ at pt with θ = X_k     the marks of the sort X_k
--                                            (BREP-mark at an object:
--                                            T-init's grpd)
--                kb Λ at pt whose body is    inv   (BREP-mark at the
--                   an operation o of Δ             generic operation)
--                   marked inv, with Δ-free source
--   formerInv    none (constantly false).
--
-- Truncation is defined (spec §9, S74): `C : ⋆^{≤n}` is the telescope
-- (C : ⋆)^{grpd}, fill_C : u₀ → v₀ over a finite limit; the kernel has
-- no truncation mark of its own. MarksBG still reads an `mtrunc` mark
-- if one is declared; the cross-check's exported contexts carry none
-- (checker/src/agda.rs refuses to export one).
--
-- What is NOT in this signature, and why (each an open ledger item):
--   * FULL (CaTTExp.Binder.Full) — waits on FullConstruction accepting
--     ⊤ = lim_ε (a topB? parameter, being added by the FULL thread);
--   * SUB — its binder syntax is not encoded in Agda (S64(c⁗)(ii′));
--   * pseudo limits — BREP's diagrams are unmarked pure contexts, so
--     inv-marked diagram arrows (the native checker's pseudo limits,
--     DESC₀'s comparison into the pseudo pullback) have no encoding;
--   * the clauses (LAM-inv), (FULL-mark), chapter 8's A1/C1′/(a′) and
--     the evidence layer (§3.7); and BREP-mark at operations with
--     source X (whose body is π_{X,Δ} ; o).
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

formerMarks : KF → Nat → Ctx → List Mark
formerMarks (kd _)                 y Δ = minv ∷ []
formerMarks (kb (brep kBeta  _))   y Δ = minv ∷ []
formerMarks (kb (brep kBetaI _))   y Δ = minv ∷ []
formerMarks (kb (brep kEta   _))   y Δ = minv ∷ []
formerMarks (kb (brep kEtaI  _))   y Δ = minv ∷ []
formerMarks (kb (brep kCone  _))   y Δ = minv ∷ []
formerMarks (kb (brep kConeI _))   y Δ = minv ∷ []
formerMarks (kg (gGsq _))          y Δ = minv ∷ []
formerMarks (kb (brep kAll Θ))     y Δ =
  if isPt Θ then allMarks Δ else (if Θ P.==Ctx P.ε then mgrpd 1 ∷ [] else [])
formerMarks (kb (brep kLam Θ))     y Δ = if isPt Θ then lamMarks Δ else []
formerMarks _                      y Δ = []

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

open CaTTExp.Gray.MarksBG 𝕊₀ cc bi cellArg formerMarks formerInv public using (mark; judge)
open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) bi cellArg public using (sideD)

-- The typing judgment of the integrated kernel.
module Kernel = CaTTExp.Gray.MarksBG.Kernel 𝕊₀ cc bi cellArg formerMarks formerInv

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
  module MS = CaTTExp.Gray.MarksBGSubst 𝕊₀ cc bi cellArg formerMarks formerInv
  module MK = CaTTExp.Gray.MarksBGKernel 𝕊₀ cc bi cellArg formerMarks formerInv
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

-- formerMarks does not see a substitution of the telescope.
fstab : MS.FormerStable
fstab (kd _)               y Δ σ l = refl
fstab (kb (brep kBeta  _)) y Δ σ l = refl
fstab (kb (brep kBetaI _)) y Δ σ l = refl
fstab (kb (brep kEta   _)) y Δ σ l = refl
fstab (kb (brep kEtaI  _)) y Δ σ l = refl
fstab (kb (brep kCone  _)) y Δ σ l = refl
fstab (kb (brep kConeI _)) y Δ σ l = refl
fstab (kb (brep kLeg   _)) y Δ σ l = refl
fstab (kb (brep kAll   Θ)) y Δ σ l with isPt Θ
... | true  = allMarks-[] Δ σ l
... | false = refl
fstab (kb (brep kLam   Θ)) y Δ σ l with isPt Θ
... | true  = lamMarks-[] Δ σ l
... | false = refl
fstab (kg gGlue)    y Δ σ l = refl
fstab (kg gGp)      y Δ σ l = refl
fstab (kg gAsc)     y Δ σ l = refl
fstab (kg (gGin _)) y Δ σ l = refl
fstab (kg (gGsq _)) y Δ σ l = refl
fstab (kl _)        y Δ σ l = refl
fstab (ka _ _ _)    y Δ σ l = refl
fstab (kr _ _ _)    y Δ σ l = refl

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
    MK.markSub closed laws fstab (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) {Γ} {Δ} {σ} {t} {A} {m}

  markRen : RR.MarkRen
  markRen {Γ} {Γ′} {ρ} {t} {A} {m} =
    MK.markRen closed laws fstab (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) {Γ} {Γ′} {ρ} {t} {A} {m}

  tm[] : ∀ {Γ Δ t A σ} → Γ Kernel.⊢tm t ∶ A → Δ Kernel.⊢sub σ ∶ Γ → Δ Kernel.⊢tm t [ σ ]tm ∶ A [ σ ]ty
  tm[] = RS.tm[] closed laws (λ {Γ} {Γ′} {ρ} {t} {A} {m} → markRen {Γ} {Γ′} {ρ} {t} {A} {m})
                             (λ {Γ} {Δ} {σ} {t} {A} {m} → markSub {Γ} {Δ} {σ} {t} {A} {m}) markVar
