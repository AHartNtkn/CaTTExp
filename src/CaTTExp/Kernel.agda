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
--   kp  BREP over a diagram with inv-marked arrows (pseudo limits,
--       CaTTExp.Binder.BrepPseudo).
--   kb  BREP (CaTTExp.Binder.Brep): ∀, π, Λ (maps, and cells at pt),
--       β/β⁻ (maps and cells), η/η⁻, cone/cone⁻. Δ empty gives limits
--       (lim_Θ, the universal cone, Λ into it); Φ = X gives initial
--       models μΔ (INIT is derived from it, spec §6).
--   kl, ka, kr  S1′, chapter 8 read as BREP in the multimap judgment
--       (CaTTExp.Binder.BrepMM): input lists ⟪–⟫, the slot action, and
--       residual BREP with list apices (A\C, C/A and their legs).
--       U ⊗ V and I are kb's own ∀ at pt.
--   kh  (SLOT-coh), coh for planar substitution (CaTTExp.Binder.
--       SlotCohSide, notes/slot-coherence.md): planar pasting
--       contexts with inv cells in every slot; nest, unit, swap, their
--       higher coherences and ⟪L, α, R⟫ for inv α are its instances. Its heads are inv (all are coherence-case).
--   kd  DES (CaTTExp.Binder.Des): t⁻ˡ, t⁻ʳ, λ_t, ρ_t of an inv cell.
--   kg  DESC₀ over a discrete colimit with grpd₁ pieces
--       (CaTTExp.Binder.Desc0): glue, gp, gin_j, gsq_j, and the grpd₁
--       ascription device.
--   kf  FULL (CaTTExp.Binder.Full, spec §6.8): Full, ι, intro, ε, the
--       lift and its comparison E (η derived as the lift of ε), and mk,
--       with ⊤ = lim_ε (topB).
--   ks  SUB (CaTTExp.Binder.Sub, spec §6.9): Sub, ι, intro, ε, η, their
--       inverses and laws, and mk, with the same ⊤.
--
-- Side condition. The variable-form side condition of spec ch. 2
-- (`SupportG ∅ ccV`'s sideG), read on the coh's erased pasting context
-- (CaTTExp.Gray.DesSideWith: destructors erase to their cell, other
-- formers fail, so coherence types stay head-free, S69).
--
-- Marks. The kernel's mark judgment on binder syntax
-- (CaTTExp.Gray.MarksBGL at ∅, ccV: MarksBG plus (LAM-inv), S77(a)),
-- with these former clauses:
--
--   formerMarks  kd _                  inv   (DES), (DES-inv)
--                kh                    inv   (SLOT-coh) heads (coherence case)
--                kb β, β⁻, η, η⁻,     inv   BREP's comparison cells
--                   cone, cone⁻              (head marks, spec §4)
--                kr β, β⁻, η, η⁻       inv   residual BREP's (K-I5)
--                kg gsq_j              inv   (DESC₀)
--                kp π at a marked arrow  inv   (pseudo limits)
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
--                kf ε, E, the lift at y ≥ 1 inv  FULL's head marks
--                ks (SUB-grpd), SUB's ε, η, … inv   SUB's (SC.subFormerMarks)
--   termMarks    (FULL-mark) and (SUB-mark) with the tail's use rule
--                (FC.fullMarksOf, SC.subMarksOf).
--   lamBodies    kb Λ at pt with a cell body: one body cell, so
--                (LAM-inv) makes the Λ-cell inv when its body cell,
--                judged in the body's context, is inv.
--   lamBodies,   (LIFT-inv) (spec §3.3): FULL's ⟨α⟩ (kf kIntro) and
--   lamSkip      SUB's ⟨β⟩ (ks sIntroC) on cells: one selected body,
--                the entry followed by lamSkip entries, so
--                ⟨α⟩, ⟨β⟩ are inv when α, β are
--                (CaTTExp.KernelLiftExamples).
--
-- Truncation is defined (spec §9, S74): `C : ⋆^{≤n}` is the telescope
-- (C : ⋆)^{grpd}, fill_C : u₀ → v₀ over a finite limit; the kernel has
-- no truncation mark of its own. The mtrunc marks above feed (OBJ-k)
-- only; the cross-check claims typing and inv verdicts, so (T-init) and
-- (T-lim) are checked there only through their inv consequences.
--
-- What is NOT in this signature, and why (each an open ledger item):
--   * pseudo limits in part: `kp ms b` (CaTTExp.Binder.BrepPseudo,
--     S77(d)) gives ∀, π, Λ, β, β⁻, η, η⁻ over a diagram of dimension
--     ≤ 1 with inv-marked arrows ms (π over a marked arrow inv, Λ's
--     components over marked arrows inv-marked arguments). Λ and β on
--     cells and the cone rule over a pseudo limit, and DESC₀'s
--     comparison into the pseudo pullback as an inv clause, are not in;
--   * chapter 8's A1/C1′/(a′) and the evidence layer (§3.7) ((LAM-inv),
--     K-I4, is in since S77(a); (FULL-mark) since S77(f));
--   * T-init / T-lim at variable sources and products (K8, S77(b)).
--
-- Admissibility. The checker (`infer`) is certified for this signature
-- as is: every `just` carries a derivation of Kernel's typing judgment
-- (CaTTExp.Binder.CheckWith is sound for any interface). Substitution
-- and renaming (CaTTExp.Gray.MarksBGLKernel) need BinderLaws for the
-- whole interface; BREP's are open (S52(b1)), so `Admissible` below
-- takes them as an explicit module parameter (not a postulate) and
-- proves everything else it needs (FormerStable, FormerInvStable,
-- TermLC/TermCtx: FULL's and SUB's hooks by Binder.FullMarkStable and
-- Binder.SubMarkStable, generic in the former set; LamStable). FULL's and SUB's
-- own binder laws are proved (Binder.FullLaws, Binder.SubLaws); the
-- whole interface's wait on BREP's.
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
import CaTTExp.Binder.SlotCohSide as SlotCohSide
open import CaTTExp.Binder.Desc0 using (GF; gGlue; gGp; gAsc; gGin; gGsq; _==GF_; ==GF-sound; module Desc0Construction)
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
open import CaTTExp.Binder.LimHeadsM using (eqNs; eqNs-sound)
import CaTTExp.Binder.BrepPseudo as BP
import CaTTExp.Binder.Laws
import CaTTExp.Binder.CheckWith
import CaTTExp.Gray.MarksG
import CaTTExp.Gray.MarksBG
import CaTTExp.Gray.MarksBGL
import CaTTExp.Gray.MarksBGSubst
import CaTTExp.Gray.MarksBGLSubst
import CaTTExp.Gray.MarksBGLKernel
import CaTTExp.Gray.SupportG
import CaTTExp.Gray.CcV
import CaTTExp.Binder.Rename
import CaTTExp.Binder.Subst
import CaTTExp.Completeness
import CaTTExp.Binder.Full as Fu
import CaTTExp.Binder.FullMarkStable as FMS
import CaTTExp.Binder.Sub as Su
import CaTTExp.Binder.SubMarkStable as SMS
import CaTTExp.Binder.Completeness

module CaTTExp.Kernel where

------------------------------------------------------------------------
-- Formers.

-- Chapter 8's cut rows at any slot (spec §8.3), as the native checker
-- has them: for a ball b : ⟪L, U, V, R⟫ → Z the pair row's
-- c : ⟪L, U ⊗ V, R⟫ → Z and ε : ⟪L, pair, R⟫ ; c ⇒ b; for
-- b : ⟪L, R⟫ → Z the unit row's c : ⟪L, ⊤, R⟫ → Z and
-- ε : ⟪L, tt, R⟫ ; c ⇒ b (the unit of ⊗ is ⊤ = lim_ε, spec §8.1).
data CutK : Set where
  cPair cPairE cUnit cUnitE : CutK

ccode : CutK → Nat
ccode cPair  = 0
ccode cPairE = 1
ccode cUnit  = 2
ccode cUnitE = 3

data KF : Set where
  kb : BF → KF                          -- BREP
  kp : List Nat → BF → KF               -- BREP over a marked diagram (pseudo limits)
  kl : Nat → KF                         -- ⟪S₁ … S_k⟫          (S1′)
  ka : Nat → Nat → Nat → KF             -- ⟪L, –, R⟫            (S1′)
  kr : RKind → Shape → Nat → KF         -- residual BREP        (S1′)
  kd : Des.DesF → KF                    -- DES
  kg : GF → KF                          -- DESC₀
  kf : Fu.FKind → KF                    -- FULL
  ks : Su.SKind → KF                    -- SUB
  kc : CutK → Nat → Nat → KF            -- cut rows: kind, |L|, |R|
  kh : KF                               -- (SLOT-coh)          (S40(e1))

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

  cdecode : Nat → CutK
  cdecode 0 = cPair
  cdecode 1 = cPairE
  cdecode 2 = cUnit
  cdecode _ = cUnitE

  cdc : ∀ k → cdecode (ccode k) ≡ k
  cdc cPair  = refl
  cdc cPairE = refl
  cdc cUnit  = refl
  cdc cUnitE = refl

  cinj : ∀ k l → T (ccode k ==ℕ ccode l) → k ≡ l
  cinj k l h = trans (sym (cdc k)) (trans (cong cdecode (==ℕ-sound _ _ h)) (cdc l))

_==KF_ : KF → KF → Bool
kb a      ==KF kb b      = a ==BF b
kp ms a   ==KF kp ns b   = eqNs ms ns ∧ (a ==BF b)
kl k      ==KF kl l      = k ==ℕ l
ka a n b  ==KF ka c m d  = (a ==ℕ c) ∧ ((n ==ℕ m) ∧ (b ==ℕ d))
kr k s n  ==KF kr l t m  = (rcode k ==ℕ rcode l) ∧ ((s ==Sh t) ∧ (n ==ℕ m))
kd a      ==KF kd b      = a Des.==D b
kg a      ==KF kg b      = a ==GF b
kf a      ==KF kf b      = a Fu.==F b
ks a      ==KF ks b      = a Su.==S b
kc k a b  ==KF kc l c d  = (ccode k ==ℕ ccode l) ∧ ((a ==ℕ c) ∧ (b ==ℕ d))
kh        ==KF kh        = true
_         ==KF _         = false

==KF-sound : ∀ x y → T (x ==KF y) → x ≡ y
==KF-sound (kb a) (kb b) h = cong kb (==BF-sound a b h)
==KF-sound (kp ms a) (kp ns b) h =
  let (h₁ , h₂) = T∧ {eqNs ms ns} h in cong₂ kp (eqNs-sound ms ns h₁) (==BF-sound a b h₂)
==KF-sound (kl k) (kl l) h = cong kl (==ℕ-sound k l h)
==KF-sound kh kh _ = refl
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
==KF-sound (kf a) (kf b) h = cong kf (Fu.==F-sound a b h)
==KF-sound (ks a) (ks b) h = cong ks (Su.==S-sound a b h)
==KF-sound (kc k a b) (kc l c d) h =
  let (h₁ , h₂) = T∧ {ccode k ==ℕ ccode l} h
      (h₃ , h₄) = T∧ {a ==ℕ c} h₂ in
  trans (cong (λ z → kc z a b) (cinj k l h₁))
        (cong₂ (kc l) (==ℕ-sound a c h₃) (==ℕ-sound b d h₄))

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

-- `lim?` (BREP's operation sources may be finite limits, S77(k)).
limKF : KF → Maybe P.Ctx
limKF (kb b) = limBF b
limKF _      = nothing

-- Lists and cotensors as operation sources (S77(m)).
lstKF : KF → Maybe Nat
lstKF (kl k) = just k
lstKF _      = nothing

resKF : KF → Maybe Bool
resKF (kr RKind.rAll ((1 , 0) ∷ []) 0) = just true
resKF (kr RKind.rAll ((0 , 1) ∷ []) 0) = just false
resKF _                                = nothing

actKF? : KF → Maybe (Nat × (Nat × Nat))
actKF? (ka a n b) = just (a , (n , b))
actKF? _          = nothing

pcKF? : KF → Bool
pcKF? kh = true
pcKF? _  = false

desKF? : KF → Bool
desKF? (kd _) = true
desKF? _      = false

module SCoh = SlotCohSide K KF lstKF actKF? pcKF? desKF?

module MMC = MMConstructionG K KF eqK eqK-sound _==KF_ ==KF-sound kb kl ka kr noTop shape limKF lstKF resKF
module DC  = Des.DesConstruction K KF kd
-- BREP over a marked diagram (S77(d)): BREP's construction at the
-- pseudo injection kp ms, with Λ's components over marked arrows as
-- inv-marked arguments (CaTTExp.Binder.BrepPseudo).
module PS  = BP K KF eqK eqK-sound _==KF_ ==KF-sound kp kl ka kr noTop shape limKF lstKF resKF
module GC  = Desc0Construction K KF eqK eqK-sound _==KF_ ==KF-sound kb kg kd noTop shape

-- FULL (CaTTExp.Binder.Full), with ⊤ = lim_ε (∀ at the empty diagram,
-- no telescope, no arguments) as its terminal object (topB?).
isPε : P.Ctx → Bool
isPε P.ε = true
isPε _   = false

topB : KF → Bool
topB (kb (brep kAll Θ)) = isPε Θ
topB _                  = false

-- FULL: ε, E and the lift at its premise variant y ≥ 1 (α inv; LIFT-inv)
-- are inv (head-mark clause). η is the derived lift of ε (Binder.Full).
invF : Fu.FKind → Nat → Bool
invF Fu.kEps   _ = true
invF Fu.kLift  y = not (y ==ℕ 0)
invF Fu.kLiftE _ = true
invF _        _ = false

invHK : KF → Nat → Bool
invHK (kf k) y = invF k y
invHK _      _ = false

module FC  = Fu.FullConstruction K KF eqK eqK-sound _==KF_ ==KF-sound kf noTop topB invHK

-- SUB (CaTTExp.Binder.Sub, spec §6.9), with the same ⊤.
module SC  = Su.SubConstruction K KF eqK eqK-sound _==KF_ ==KF-sound ks noTop topB

-- The occurrences of FULL's intro, ε and SUB's intro, ε, ε⁻ (telescope
-- T, L, π, W, h, and the premise entries the construction prescribes
-- for h), SUB's η, η⁻ (T, L, π, W, f), and FULL's derived η (below),
-- built from the base telescope Tb and the parts W, B (h's or f's
-- type), h. Pure syntax: the translation of the native checker's ⟨h⟩,
-- ε_h, η_f (checker/src/kexport.rs, which skips FULL's ε⁻, η⁻: they
-- are (DES)'s, ledger S83). When Tb is not a
-- base telescope the occurrence keeps Tb alone, which no rule types.
fullIntroK : Fu.FKind → Ctx → Tm → Ty → Tm → Tm
fullIntroK k Tb W B h with FC.base4 Tb
... | just b  = bnd (kf k) 0 (FC.introTelOf Tb b W B h) ⟨⟩
... | nothing = bnd (kf k) 0 Tb ⟨⟩

-- FULL's η is derived (spec §6.8, ledger S83): η_f is the lift of
-- ε_{ι∘f} (FC.etaOf, at maps f : W → Full), and its triangle is the
-- lift's comparison E (FC.etaTriOf). The lift itself, at the premise
-- variant y (0: none; ≥ 1: α inv), between parallel u, u′ : Bu with
-- α : ι·u ⇒ ι·u′, is fullLiftK (kLift for ᾱ, kLiftE for E_α).
fullEtaK fullEtaTriK : Ctx → Tm → Tm → Tm
fullEtaK Tb W f with FC.base4 Tb
... | just b  = FC.etaOf Tb b W f
... | nothing = bnd (kf Fu.kLift) 1 Tb ⟨⟩
fullEtaTriK Tb W f with FC.base4 Tb
... | just b  = FC.etaTriOf Tb b W f
... | nothing = bnd (kf Fu.kLiftE) 1 Tb ⟨⟩

fullLiftK : Fu.FKind → Nat → Ctx → Tm → Ty → Tm → Tm → Tm → Tm
fullLiftK k y Tb W Bu u u′ α with FC.base4 Tb
... | nothing = bnd (kf k) y Tb ⟨⟩
... | just b  = bnd (kf k) y (FC.addAll (Tb ▸ FC.tag ⋆ W ▸ FC.tag Bu u ▸ FC.tag Bu u′ ▸ FC.tag Bα α)
                                        (FC.liftPrem y Bα α)) ⟨⟩
  where Bα = FC.whTy Tb b (arr Bu u u′)

subIntroK : Su.SKind → Nat → Ctx → Tm → Tm → Tm
subIntroK k n Tb W h with SC.baseOf n Tb
... | just b  = bnd (ks k) n (SC.introTelOf Tb b W h) ⟨⟩
... | nothing = bnd (ks k) n Tb ⟨⟩

subEtaK : Su.SKind → Nat → Ctx → Tm → Ty → Tm → Tm
subEtaK k n Tb W B f = bnd (ks k) n (Tb ▸ SC.tag ⋆ W ▸ SC.tag B f) ⟨⟩

-- The cut rows. Arguments, as bound variables of the occurrence:
-- pair  L₀ … L_{a−1}, U, V, R₀ … R_{b−1}, Z : ⋆, and b : ⟪L, U, V, R⟫ → Z;
-- unit  L₀ … L_{a−1}, R₀ … R_{b−1}, Z : ⋆,       and b : ⟪L, R⟫ → Z.
-- U ⊗ V, pair, ⊤ and tt are chapter 8's (BREP at pt and at ε), written
-- as the S1′ translation writes them (CaTTExp.Binder.BrepGB, kexport).
topT : Tm
topT = bnd (kb (brep kAll P.ε)) 0 ε ⟨⟩

-- (X : ⋆, m : W → X) ▸ tag ⋆ X, for W one binder deeper.
twTel : Tm → Ctx
twTel W = ε ▸ ⋆ ▸ arr ⋆ W (bvar 0 0) ▸ arr ⋆ (bvar 0 0) (bvar 0 0)

-- ⟪U, V⟫ seen from inside a telescope over the occurrence.
uvIn : Nat → Tm
uvIn a = MMC.lstT (bvar 1 a ∷ bvar 1 (suc a) ∷ [])

tensT : Nat → Tm
tensT a = bnd (kb (brep kAll pt)) 0 (twTel (uvIn a)) ⟨⟩

pairT : Nat → Tm
pairT a = bnd (kb (brep kLam pt)) 0
  (twTel (uvIn a) ▸ arr ⋆ (uvIn a) (uvIn a) ▸ arr (arr ⋆ (uvIn a) (bvar 0 0)) (bvar 0 1) (bvar 0 1)) ⟨⟩

ttT : Tm
ttT = bnd (kb (brep kLam P.ε)) 0 (ε ▸ arr ⋆ (MMC.lstT []) (MMC.lstT [])) ⟨⟩

-- ⟪t₁ … t_n⟫ as a substitution (⟨⟩ ,ₛ t₁ … ,ₛ t_n).
lsub : List Tm → Sub
lsub ts = go ⟨⟩ ts
  where
  go : Sub → List Tm → Sub
  go σ []       = σ
  go σ (t ∷ ts) = go (σ ,ₛ t) ts

cutN : CutK → Nat → Nat → Nat       -- the number of object arguments but Z
cutN cPair  a b = a + 2 + b
cutN cPairE a b = a + 2 + b
cutN cUnit  a b = a + b
cutN cUnitE a b = a + b

cutArgs : CutK → Nat → Nat → Ctx
cutArgs k a b = MMC.objs (suc (cutN k a b)) ▸ arr ⋆ (MMC.lstT (MMC.bvRange 0 (cutN k a b))) (bvar 0 (cutN k a b))

-- the inputs of c
cutIns : CutK → Nat → Nat → List Tm
cutIns cPair  a b = MMC.bvRange 0 a ++ tensT a ∷ MMC.bvRange (a + 2) b
cutIns cPairE a b = cutIns cPair a b
cutIns cUnit  a b = MMC.bvRange 0 a ++ topT ∷ MMC.bvRange a b
cutIns cUnitE a b = cutIns cUnit a b

-- the slot action ⟪L, g, R⟫ with g pair or tt
cutAct : CutK → Nat → Nat → Tm
cutAct cPair  a b = MMC.actT (MMC.bvRange 0 a) (bvar 0 a ∷ bvar 0 (suc a) ∷ []) (tensT a) (MMC.bvRange (a + 2) b) (pairT a)
cutAct cPairE a b = cutAct cPair a b
cutAct cUnit  a b = MMC.actT (MMC.bvRange 0 a) [] topT (MMC.bvRange a b) ttT
cutAct cUnitE a b = cutAct cUnit a b

cutC : CutK → CutK
cutC cPairE = cPair
cutC cUnitE = cUnit
cutC k      = k

cutRes : CutK → Nat → Nat → Ty
cutRes cPair a b = arr ⋆ (MMC.lstT (cutIns cPair a b)) (bvar 0 (cutN cPair a b))
cutRes cUnit a b = arr ⋆ (MMC.lstT (cutIns cUnit a b)) (bvar 0 (cutN cUnit a b))
cutRes k     a b =
  let n   = cutN k a b
      src = MMC.lstT (MMC.bvRange 0 n)
      c   = bnd (kc (cutC k) a b) 0 ε (lsub (MMC.bvRange 0 (suc (suc n))))
  in arr (arr ⋆ src (bvar 0 n))
         (MMC.comp (cutAct k a b) (arr ⋆ src (MMC.lstT (cutIns k a b))) (bvar 0 n) c)
         (bvar 0 (suc n))

kside : KF → Nat → Ctx → Bool
kside (kb b)      = MMC.side b
kside (kp ms b)   = PS.side ms b
kside (kl k)      = MMC.lstSide k
kside kh          = λ y Tel → (y ==ℕ 0) ∧ SCoh.shSide Tel
kside (ka a n b)  = MMC.actSide a n b
kside (kr k s n)  = MMC.rside k s n
kside (kd b)      = DC.side b
kside (kg g)      = GC.side g
kside (kf k)      = FC.side k
kside (ks k)      = SC.side k
kside (kc _ _ _)  = λ y Tel → (y ==ℕ 0) ∧ MMC.isε Tel

kargs : KF → Nat → Ctx → Ctx
kargs (kb b)      = MMC.argsS b   -- the cone rule along strong morphisms (K-I22)
kargs (kp ms b)   = PS.args ms b
kargs (kl k)      = λ _ _ → MMC.objs k
kargs kh          = λ _ Tel → SCoh.shArgs Tel
kargs (ka a n b)  = λ _ _ → MMC.actArgs a n b
kargs (kr k s n)  = MMC.rargs k s n
kargs (kd b)      = DC.args b
kargs (kg g)      = GC.args g
kargs (kf k)      = FC.args k
kargs (ks k)      = SC.args k
kargs (kc k a b)  = λ _ _ → cutArgs k a b

kres : KF → Nat → Ctx → Ty
kres (kb b)      = MMC.res b
kres (kp ms b)   = PS.res ms b
kres (kl k)      = λ _ _ → ⋆
kres kh          = λ _ Tel → SCoh.shRes Tel
kres (ka a n b)  = λ _ _ → MMC.actRes a n b
kres (kr k s n)  = MMC.rres k s n
kres (kd b)      = DC.res b
kres (kg g)      = GC.res g
kres (kf k)      = FC.res k
kres (ks k)      = SC.res k
kres (kc k a b)  = λ _ _ → cutRes k a b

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

-- π at a marked entry of a pseudo limit is inv (spec §6.1: the limit's
-- cone cells over the marked arrows are pseudo).
legInv : List Nat → BF → Nat → List Mark
legInv ms (brep kLeg _) y = if elem y ms then minv ∷ [] else []
legInv ms (brep _    _) y = []

-- Marks that do not depend on the telescope's terms beyond its bound
-- variables (equal under a locally closed substitution).
brepMarks : BF → Nat → Ctx → List Mark
brepMarks (brep kBeta  _)      y Δ = minv ∷ []
brepMarks (brep kBetaI _)      y Δ = minv ∷ []
brepMarks (brep kEta   _)      y Δ = minv ∷ []
brepMarks (brep kEtaI  _)      y Δ = minv ∷ []
brepMarks (brep kCone  _)      y Δ = minv ∷ []
brepMarks (brep kConeI _)      y Δ = minv ∷ []
brepMarks (brep kBetaC  _)     y Δ = minv ∷ []
brepMarks (brep kBetaCI _)     y Δ = minv ∷ []
brepMarks (brep kBetaU  _)     y Δ = minv ∷ []
brepMarks (brep kAll Θ)        y Δ = if isPt Θ then allMarks Δ else []
brepMarks (brep kLam Θ)        y Δ = if isPt Θ then lamMarks Δ else []
brepMarks _                    y Δ = []

baseMarks : KF → Nat → Ctx → List Mark
baseMarks (kb b)                 y Δ = brepMarks b y Δ
baseMarks (kp ms b)              y Δ = brepMarks b y Δ ++ legInv ms b y
baseMarks (kd _)                 y Δ = minv ∷ []
baseMarks (kg (gGsq _))          y Δ = minv ∷ []
baseMarks (kr RKind.rBeta  _ _)   y Δ = minv ∷ []
baseMarks (kr RKind.rBetaI _ _)   y Δ = minv ∷ []
baseMarks (kr RKind.rEta   _ _)   y Δ = minv ∷ []
baseMarks (kr RKind.rEtaI  _ _)   y Δ = minv ∷ []
baseMarks (kf k)                 y Δ = if invF k y then minv ∷ [] else []
baseMarks (kc cPairE _ _)         y Δ = minv ∷ []
baseMarks (kc cUnitE _ _)         y Δ = minv ∷ []
baseMarks kh                     y Δ = minv ∷ []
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
minT (mmix _ ∷ ms)   = minT ms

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

allObjP : P.Ctx → Bool
allObjP P.ε             = true
allObjP (Θ P.▸ P.⋆)     = allObjP Θ
allObjP (Θ P.▸ P.arr _ _ _) = false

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
  formerMarks b y Δ = sMarks b y Δ ++ (baseMarks b y Δ ++ tMarks b y Δ)

  -- (SUB-grpd) and SUB's head marks (SC.subFormerMarks).
  sMarks : KF → Nat → Ctx → List Mark
  sMarks (ks k) y Δ = SC.subFormerMarks k y Δ
  sMarks _      y Δ = []

  tMarks : KF → Nat → Ctx → List Mark
  -- (T-lim) is a clause on lim (Δ empty): the telescope is exactly
  -- the θ-tags.
  tMarks (kb (brep kAll Θ)) y Δ =
    if isPt Θ then tinitM Δ else (if len Δ ==ℕ P.len Θ then toM (tlim Δ) else [])
  tMarks (kp _ (brep kAll Θ)) y Δ =
    if isPt Θ then tinitM Δ else (if len Δ ==ℕ P.len Θ then toM (tlim Δ) else [])
  tMarks _                  y Δ = []

  truncTm : Tm → Maybe Nat
  truncTm (bnd b y Δ _) = minT (formerMarks b y Δ)
  truncTm _             = nothing

  -- A source X (bvar 0 0) contributes nothing (level 0 is neutral).
  srcT : Tm → Maybe Nat
  srcT s = if vfTm s then (if isBV00 s then just zero
                           else (if lcTm? 0 s then truncTm s else prodT 1 s))
           else nothing

  -- K8 (S77(k)): a finite product lim_{Θ′}(θ′) (Θ′ objects only) of X
  -- and closed former occurrences with a level counts its components'
  -- levels, X contributing 0 (as the native checker's (T-init)). Inside
  -- the product's telescope X is bvar d 0.
  prodT : Nat → Tm → Maybe Nat
  prodT d (bnd (kb (brep kAll Θ′)) zero Tel ⟨⟩) =
    if allObjP Θ′ ∧ (len Tel ==ℕ P.len Θ′) then prodTel d Tel else nothing
  prodT d _ = nothing

  prodTel : Nat → Ctx → Maybe Nat
  prodTel d ε                     = just zero
  prodTel d (Tel ▸[ _ ] arr ⋆ t _) = maxM (prodTel d Tel) (prodC d t)
  prodTel d (Tel ▸[ _ ] _)        = nothing

  prodC : Nat → Tm → Maybe Nat
  prodC d (bvar e j) = if (e ==ℕ d) ∧ (j ==ℕ 0) then just zero else nothing
  prodC d t          = if lcTm? 0 t then truncTm t else prodT (suc d) t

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

-- (FULL-mark), as MarksBG's clause on arbitrary terms: t gets the
-- marks ms of every c^ms of which t is c(p) through that c's ι.
termMarks : Ctx → Tm → List Mark
-- (SUB-mark) and the tail's use rule likewise (SC.subMarksOf).
termMarks _ t = FC.fullMarksOf t ++ SC.subMarksOf t

-- (LAM-inv) (S77(a), seam K-I4): Λ at pt with a cell body (its last
-- tag t →_A t with A a cell type) has one body cell, and is inv when
-- that cell is (CaTTExp.Gray.MarksBGL judges it in the body's context).
-- (Λ on cells: kLamC over limits and kLamU at pt are listed below.)

-- The entry s from the end has dimension ≥ 3 (on a well-typed
-- occurrence that entry is a tag, so this says it tags a cell).
cellAtK : Nat → Ctx → Bool
cellAtK _       ε            = false
cellAtK zero    (_ ▸[ _ ] A) = 2 <ℕ dim A
cellAtK (suc s) (Δ ▸[ _ ] _) = cellAtK s Δ

lamBodies : KF → Nat → Ctx → Nat
lamBodies (kb (brep kLam Θ)) y (Tel ▸[ _ ] arr (arr (arr _ _ _) _ _) _ _) = if isPt Θ then 1 else 0
-- Λ on cells over a limit (kLamC, S77(e)): its last P.len Θ tags are
-- the components m_j, one per cell of Θ; inv when they all are, as in
-- native's (LAM-inv) over limits.
lamBodies (kb (brep kLamC Θ)) y Tel = P.len Θ
-- Λ on cells at pt for arbitrary parallel maps (kLamU): its one body α,
-- the last tag; inv when α is.
lamBodies (kb (brep kLamU Θ)) y Tel = 1
-- (LIFT-inv) (spec §3.3; notes/marks-soundness.md §11): FULL's ⟨α⟩
-- (kIntro, 9 entries for a cell body, α the entry 3 from the end) and
-- SUB's ⟨β⟩ (sIntroC: 3 + y base entries, W, s, t, β, then β's premise
-- entries), each with one body cell, the lifted cell, which must be a
-- cell (a tag of dimension ≥ 3), not a map. With lamSkip below.
lamBodies (kf Fu.kIntro) y Tel =
  if (y ==ℕ 0) ∧ (len Tel ==ℕ 9) ∧ cellAtK 3 Tel then 1 else 0
lamBodies (ks Su.sIntroC) y Tel =
  if ((y + 6) <ℕ len Tel) ∧ cellAtK (len Tel ∸ (y + 7)) Tel then 1 else 0
lamBodies _ _ _ = 0

-- How many entries after the body cells (0 for Λ).
lamSkip : KF → Nat → Ctx → Nat
lamSkip (kf Fu.kIntro)  y Tel = 3
lamSkip (ks Su.sIntroC) y Tel = len Tel ∸ (y + 7)
lamSkip _ _ _ = 0

open CaTTExp.Gray.MarksBGL 𝕊₀ cc bi cellArg formerMarks formerInv termMarks lamBodies lamSkip public using (mark; judge; anyM)
open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) bi cellArg public using (sideD)

-- The typing judgment of the integrated kernel.
module Kernel = CaTTExp.Gray.MarksBGL.Kernel 𝕊₀ cc bi cellArg formerMarks formerInv termMarks lamBodies lamSkip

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
  module MS = CaTTExp.Gray.MarksBGSubst 𝕊₀ cc bi cellArg formerMarks formerInv termMarks
  module MLS = CaTTExp.Gray.MarksBGLSubst 𝕊₀ cc bi cellArg formerMarks formerInv termMarks lamBodies lamSkip
  module MK = CaTTExp.Gray.MarksBGLKernel 𝕊₀ cc bi cellArg formerMarks formerInv termMarks lamBodies lamSkip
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

fstabB : ∀ b y Δ σ → LC σ → brepMarks b y (Δ [ σ ]tel) ≡ brepMarks b y Δ
fstabB (brep kBeta  _) y Δ σ l = refl
fstabB (brep kBetaI _) y Δ σ l = refl
fstabB (brep kEta   _) y Δ σ l = refl
fstabB (brep kEtaI  _) y Δ σ l = refl
fstabB (brep kCone  _) y Δ σ l = refl
fstabB (brep kConeI _) y Δ σ l = refl
fstabB (brep kLamC  _) y Δ σ l = refl
fstabB (brep kBetaC  _) y Δ σ l = refl
fstabB (brep kBetaCI _) y Δ σ l = refl
fstabB (brep kLamU  _) y Δ σ l = refl
fstabB (brep kBetaU  _) y Δ σ l = refl
fstabB (brep kLeg   _) y Δ σ l = refl
fstabB (brep kAll   Θ) y Δ σ l with isPt Θ
... | true  = allMarks-[] Δ σ l
... | false = refl
fstabB (brep kLam   Θ) y Δ σ l with isPt Θ
... | true  = lamMarks-[] Δ σ l
... | false = refl

-- baseMarks does not see a substitution of the telescope.
fstabEq : ∀ b y Δ σ → LC σ → baseMarks b y (Δ [ σ ]tel) ≡ baseMarks b y Δ
fstabEq (kb b)               y Δ σ l = fstabB b y Δ σ l
fstabEq (kp ms b)            y Δ σ l = cong (_++ legInv ms b y) (fstabB b y Δ σ l)
fstabEq (kd _)               y Δ σ l = refl
fstabEq (kg gGlue)    y Δ σ l = refl
fstabEq (kg gGp)      y Δ σ l = refl
fstabEq (kg gAsc)     y Δ σ l = refl
fstabEq (kg (gGin _)) y Δ σ l = refl
fstabEq (kg (gGsq _)) y Δ σ l = refl
fstabEq (kf _)        y Δ σ l = refl
fstabEq (ks _)        y Δ σ l = refl
fstabEq (kc cPair  _ _) y Δ σ l = refl
fstabEq (kc cPairE _ _) y Δ σ l = refl
fstabEq (kc cUnit  _ _) y Δ σ l = refl
fstabEq (kc cUnitE _ _) y Δ σ l = refl
fstabEq (kl _)        y Δ σ l = refl
fstabEq kh            y Δ σ l = refl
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

  eqNs-refl : ∀ ms → T (eqNs ms ms)
  eqNs-refl []       = tt
  eqNs-refl (a ∷ ms) = ∧T′ (==ℕ-refl a) (eqNs-refl ms)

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
  ==KF-refl (kp ms (brep k Θ)) = ∧T′ (eqNs-refl ms) (∧T′ (==ℕ-refl (kcode k)) (PC.==Ctx-refl Θ))
  ==KF-refl (kl k)          = ==ℕ-refl k
  ==KF-refl kh              = tt
  ==KF-refl (ka a n b)      = ∧T′ (==ℕ-refl a) (∧T′ (==ℕ-refl n) (==ℕ-refl b))
  ==KF-refl (kr k s n)      = ∧T′ (==ℕ-refl (rcode k)) (∧T′ (==Sh-refl s) (==ℕ-refl n))
  ==KF-refl (kd a)          = Des.==D-refl a
  ==KF-refl (kg g)          = ==GF-refl g
  ==KF-refl (kf k)          = ==ℕ-refl (Fu.fcode k)
  ==KF-refl (ks k)          = ==ℕ-refl (Su.scode k)
  ==KF-refl (kc k a b)      = ∧T′ (==ℕ-refl (ccode k)) (∧T′ (==ℕ-refl a) (==ℕ-refl b))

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
  tMarks-[] (kb (brep kLamC  _)) y Δ σ l = same
  tMarks-[] (kb (brep kBetaC  _)) y Δ σ l = same
  tMarks-[] (kb (brep kBetaCI _)) y Δ σ l = same
  tMarks-[] (kb (brep kLamU  _)) y Δ σ l = same
  tMarks-[] (kb (brep kBetaU  _)) y Δ σ l = same
  tMarks-[] (kp _ (brep kAll Θ)) y Δ σ l with isPt Θ
  ... | true  = tinitM-[] Δ σ l
  ... | false rewrite len-tel[] Δ σ with len Δ ==ℕ P.len Θ
  ...   | true  = toM-grows (tlim-[] Δ σ)
  ...   | false = same
  tMarks-[] (kp _ (brep kLeg   _)) y Δ σ l = same
  tMarks-[] (kp _ (brep kLam   _)) y Δ σ l = same
  tMarks-[] (kp _ (brep kBeta  _)) y Δ σ l = same
  tMarks-[] (kp _ (brep kBetaI _)) y Δ σ l = same
  tMarks-[] (kp _ (brep kEta   _)) y Δ σ l = same
  tMarks-[] (kp _ (brep kEtaI  _)) y Δ σ l = same
  tMarks-[] (kp _ (brep kCone  _)) y Δ σ l = same
  tMarks-[] (kp _ (brep kConeI _)) y Δ σ l = same
  tMarks-[] (kp _ (brep kLamC  _)) y Δ σ l = same
  tMarks-[] (kp _ (brep kBetaC  _)) y Δ σ l = same
  tMarks-[] (kp _ (brep kBetaCI _)) y Δ σ l = same
  tMarks-[] (kp _ (brep kLamU  _)) y Δ σ l = same
  tMarks-[] (kp _ (brep kBetaU  _)) y Δ σ l = same
  tMarks-[] (kl _)       y Δ σ l = same
  tMarks-[] kh           y Δ σ l = same
  tMarks-[] (ka _ _ _)   y Δ σ l = same
  tMarks-[] (kr _ _ _)   y Δ σ l = same
  tMarks-[] (kd _)       y Δ σ l = same
  tMarks-[] (kg _)       y Δ σ l = same
  tMarks-[] (kf _)       y Δ σ l = same
  tMarks-[] (ks _)       y Δ σ l = same
  tMarks-[] (kc _ _ _)   y Δ σ l = same

  anyM-++ : ∀ p xs ys → anyM p (xs ++ ys) ≡ (anyM p xs ∨ anyM p ys)
  anyM-++ p []       ys = refl
  anyM-++ p (x ∷ xs) ys with p x
  ... | true  = refl
  ... | false = anyM-++ p xs ys

  grow-any : ∀ p a {xs ys} → GrowsL xs ys → T (a ∨ anyM p xs) → T (a ∨ anyM p ys)
  grow-any p true  _       _ = tt
  grow-any p false from-[] ()
  grow-any p false same    h = h

-- Every former but SUB's: the marks other than sMarks.
fstab₀ : ∀ b y Δ σ → LC σ → ∀ p →
         T (anyM p (baseMarks b y Δ ++ tMarks b y Δ)) →
         T (anyM p (baseMarks b y (Δ [ σ ]tel) ++ tMarks b y (Δ [ σ ]tel)))
fstab₀ b y Δ σ l p q
  rewrite anyM-++ p (baseMarks b y (Δ [ σ ]tel)) (tMarks b y (Δ [ σ ]tel))
        | fstabEq b y Δ σ l =
  grow-any p (anyM p (baseMarks b y Δ)) (tMarks-[] b y Δ σ l)
           (subst T (anyM-++ p (baseMarks b y Δ) (tMarks b y Δ)) q)

-- SUB's stability under locally closed substitutions: (SUB-grpd)
-- reads the telescope (Sub.baseOf), and (SUB-mark) reads the term.
-- Proved generically in the former set by CaTTExp.Binder.SubMarkStable
-- (`subStable` below); the record names what the proofs here use.
record SubStable : Set where
  field
    sub-fstab : ∀ k y Δ σ → LC σ → ∀ p →
                T (anyM p (SC.subFormerMarks k y Δ)) → T (anyM p (SC.subFormerMarks k y (Δ [ σ ]tel)))
    sub-tstab : ∀ σ → LC σ → ∀ t m →
                T (m ∈M SC.subMarksOf t) → T (m ∈M SC.subMarksOf (t [ σ ]tm))
open SubStable public

private
  ∨-caseK : ∀ {a b} {C : Set} → T (a ∨ b) → (T a → C) → (T b → C) → C
  ∨-caseK {true}  p f g = f tt
  ∨-caseK {false} p f g = g p

  ∨-lK : ∀ {a b} → T a → T (a ∨ b)
  ∨-lK {true} _ = tt

  ∨-rK : ∀ {a b} → T b → T (a ∨ b)
  ∨-rK {true}  _ = tt
  ∨-rK {false} p = p

  sMarks-[] : SubStable → ∀ b y Δ σ → LC σ → ∀ p →
              T (anyM p (sMarks b y Δ)) → T (anyM p (sMarks b y (Δ [ σ ]tel)))
  sMarks-[] h (ks k) y Δ σ l p q = sub-fstab h k y Δ σ l p q
  sMarks-[] h (kb _)       y Δ σ l p ()
  sMarks-[] h (kp _ _)     y Δ σ l p ()
  sMarks-[] h (kl _)       y Δ σ l p ()
  sMarks-[] h kh           y Δ σ l p ()
  sMarks-[] h (ka _ _ _)   y Δ σ l p ()
  sMarks-[] h (kr _ _ _)   y Δ σ l p ()
  sMarks-[] h (kd _)       y Δ σ l p ()
  sMarks-[] h (kg _)       y Δ σ l p ()
  sMarks-[] h (kf _)       y Δ σ l p ()
  sMarks-[] h (kc _ _ _)   y Δ σ l p ()

  ∈M-++ : ∀ m xs ys → (m ∈M (xs ++ ys)) ≡ ((m ∈M xs) ∨ (m ∈M ys))
  ∈M-++ m []       ys = refl
  ∈M-++ m (x ∷ xs) ys with m ==M x
  ... | true  = refl
  ... | false = ∈M-++ m xs ys

fstab : SubStable → MS.FormerStable
fstab h b y Δ σ l p q
  rewrite anyM-++ p (sMarks b y (Δ [ σ ]tel)) (baseMarks b y (Δ [ σ ]tel) ++ tMarks b y (Δ [ σ ]tel)) =
  ∨-caseK {anyM p (sMarks b y Δ)} (subst T (anyM-++ p (sMarks b y Δ) (baseMarks b y Δ ++ tMarks b y Δ)) q)
    (λ a → ∨-lK (sMarks-[] h b y Δ σ l p a))
    (λ r → ∨-rK {anyM p (sMarks b y (Δ [ σ ]tel))} (fstab₀ b y Δ σ l p r))

-- FULL-mark is stable under locally closed substitutions
-- (CaTTExp.Binder.FullMarkStable, generic in the former set).
module SMK = SMS.SubMarkStableGen K KF eqK eqK-sound (λ ()) _==KF_ ==KF-sound ==KF-refl ks noTop topB

subStable : SubStable
subStable = record
  { sub-fstab = λ k y Δ σ l p q → subst (λ ms → T (anyM p ms)) (sym (SMK.formerMarks-[] k y Δ σ)) q
  ; sub-tstab = λ σ l t m q → SMK.subMarks-[] σ l t m q
  }

module FM = FMS.FullMarkStableGen K KF eqK eqK-sound (λ ()) _==KF_ ==KF-sound ==KF-refl kf noTop topB invHK

tstab : SubStable → MS.TermStable
tstab h {σ = σ} sd r t m p
  rewrite ∈M-++ m (FC.fullMarksOf (t [ σ ]tm)) (SC.subMarksOf (t [ σ ]tm)) =
  ∨-caseK {m ∈M FC.fullMarksOf t} (subst T (∈M-++ m (FC.fullMarksOf t) (SC.subMarksOf t)) p)
    (λ a → ∨-lK (FM.fullMarks-[] _ (MS.SubD.lc sd) t m a))
    (λ b → ∨-rK {m ∈M FC.fullMarksOf (t [ σ ]tm)} (sub-tstab h σ (MS.SubD.lc sd) t m b))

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
fistab {b = kp _ _}     _ ()
fistab {b = kl _}       _ ()
fistab {b = kh}         _ ()
fistab {b = ka _ _ _}   _ ()
fistab {b = kr _ _ _}   _ ()
fistab {b = kd _}       _ ()
fistab {b = kg _}       _ ()
fistab {b = kf _}       _ ()
fistab {b = ks _}       _ ()
fistab {b = kc _ _ _}   _ ()

-- The term hook at locally closed substitutions, and it does not read
-- the context.
termLC : MLS.TermLC
termLC Γ σ l t m p
  rewrite ∈M-++ m (FC.fullMarksOf (t [ σ ]tm)) (SC.subMarksOf (t [ σ ]tm)) =
  ∨-caseK {m ∈M FC.fullMarksOf t} (subst T (∈M-++ m (FC.fullMarksOf t) (SC.subMarksOf t)) p)
    (λ a → ∨-lK (FM.fullMarks-[] _ l t m a))
    (λ b → ∨-rK {m ∈M FC.fullMarksOf (t [ σ ]tm)} (sub-tstab subStable σ l t m b))

termCtx : MLS.TermCtx
termCtx Γ Δ t = refl

-- lamBodies reads the shape of the telescope's last type, its length and
-- the dimension of one entry; lamSkip reads the length. A substitution
-- keeps all of these (len-tel[], cellAtK-sub).
cellAtK-sub : ∀ s Tel σ → cellAtK s (Tel [ σ ]tel) ≡ cellAtK s Tel
cellAtK-sub _       ε            σ = refl
cellAtK-sub zero    (_ ▸[ _ ] A) σ = cong (2 <ℕ_) (dimK-sub′ A σ)
  where
  dimK-sub′ : ∀ A σ → dim (A [ σ ]ty) ≡ dim A
  dimK-sub′ ⋆           σ = refl
  dimK-sub′ (arr A _ _) σ = cong suc (dimK-sub′ A σ)
cellAtK-sub (suc s) (Δ ▸[ _ ] _) σ = cellAtK-sub s Δ σ

lamStable₀ : ∀ b y Θ σ → LC σ → lamBodies b y (Θ [ σ ]tel) ≡ lamBodies b y Θ
lamStable₀ (kb (brep kLam D)) y ε σ l = refl
lamStable₀ (kb (brep kLam D)) y (Tel ▸[ ms ] ⋆) σ l = refl
lamStable₀ (kb (brep kLam D)) y (Tel ▸[ ms ] arr ⋆ _ _) σ l = refl
lamStable₀ (kb (brep kLam D)) y (Tel ▸[ ms ] arr (arr ⋆ _ _) _ _) σ l = refl
lamStable₀ (kb (brep kLam D)) y (Tel ▸[ ms ] arr (arr (arr _ _ _) _ _) _ _) σ l = refl
lamStable₀ (kb (brep kAll   _)) y Θ σ l = refl
lamStable₀ (kb (brep kLeg   _)) y Θ σ l = refl
lamStable₀ (kb (brep kBeta  _)) y Θ σ l = refl
lamStable₀ (kb (brep kBetaI _)) y Θ σ l = refl
lamStable₀ (kb (brep kEta   _)) y Θ σ l = refl
lamStable₀ (kb (brep kEtaI  _)) y Θ σ l = refl
lamStable₀ (kb (brep kCone  _)) y Θ σ l = refl
lamStable₀ (kb (brep kConeI _)) y Θ σ l = refl
lamStable₀ (kb (brep kLamC  _)) y Θ σ l = refl
lamStable₀ (kb (brep kBetaC  _)) y Θ σ l = refl
lamStable₀ (kb (brep kBetaCI _)) y Θ σ l = refl
lamStable₀ (kb (brep kLamU  _)) y Θ σ l = refl
lamStable₀ (kb (brep kBetaU  _)) y Θ σ l = refl
lamStable₀ (kp _ _)     y Θ σ l = refl
lamStable₀ (kl _)       y Θ σ l = refl
lamStable₀ kh           y Θ σ l = refl
lamStable₀ (ka _ _ _)   y Θ σ l = refl
lamStable₀ (kr _ _ _)   y Θ σ l = refl
lamStable₀ (kd _)       y Θ σ l = refl
lamStable₀ (kg _)       y Θ σ l = refl
lamStable₀ (kf Fu.kIntro) y Θ σ l rewrite len-tel[] Θ σ | cellAtK-sub 3 Θ σ = refl
lamStable₀ (kf Fu.kFull) y Θ σ l = refl
lamStable₀ (kf Fu.kIota) y Θ σ l = refl
lamStable₀ (kf Fu.kEps) y Θ σ l = refl
lamStable₀ (kf Fu.kMk) y Θ σ l = refl
lamStable₀ (kf Fu.kLift) y Θ σ l = refl
lamStable₀ (kf Fu.kLiftE) y Θ σ l = refl
lamStable₀ (ks Su.sIntroC) y Θ σ l
  rewrite len-tel[] Θ σ | cellAtK-sub (len Θ ∸ (y + 7)) Θ σ = refl
lamStable₀ (ks Su.sSub) y Θ σ l = refl
lamStable₀ (ks Su.sIota) y Θ σ l = refl
lamStable₀ (ks Su.sIntro) y Θ σ l = refl
lamStable₀ (ks Su.sEps) y Θ σ l = refl
lamStable₀ (ks Su.sEpsI) y Θ σ l = refl
lamStable₀ (ks Su.sEta) y Θ σ l = refl
lamStable₀ (ks Su.sEtaI) y Θ σ l = refl
lamStable₀ (ks Su.sMk) y Θ σ l = refl
lamStable₀ (ks Su.sEpsL) y Θ σ l = refl
lamStable₀ (ks Su.sEpsR) y Θ σ l = refl
lamStable₀ (ks Su.sEtaL) y Θ σ l = refl
lamStable₀ (ks Su.sEtaR) y Θ σ l = refl
lamStable₀ (ks Su.sEpsC) y Θ σ l = refl
lamStable₀ (ks Su.sEpsCI) y Θ σ l = refl
lamStable₀ (ks Su.sEtaC) y Θ σ l = refl
lamStable₀ (ks Su.sEtaCI) y Θ σ l = refl
lamStable₀ (ks Su.sEpsCL) y Θ σ l = refl
lamStable₀ (ks Su.sEpsCR) y Θ σ l = refl
lamStable₀ (ks Su.sEtaCL) y Θ σ l = refl
lamStable₀ (ks Su.sEtaCR) y Θ σ l = refl
lamStable₀ (kc _ _ _)   y Θ σ l = refl

skipStable : ∀ b y Θ σ → LC σ → lamSkip b y (Θ [ σ ]tel) ≡ lamSkip b y Θ
skipStable (kf Fu.kIntro)  y Θ σ l = refl
skipStable (ks Su.sIntroC) y Θ σ l rewrite len-tel[] Θ σ = refl
skipStable (kb _)          y Θ σ l = refl
skipStable (kp _ _)        y Θ σ l = refl
skipStable (kl _)          y Θ σ l = refl
skipStable kh              y Θ σ l = refl
skipStable (ka _ _ _)      y Θ σ l = refl
skipStable (kr _ _ _)      y Θ σ l = refl
skipStable (kd _)          y Θ σ l = refl
skipStable (kg _)          y Θ σ l = refl
skipStable (kf Fu.kFull) y Θ σ l = refl
skipStable (kf Fu.kIota) y Θ σ l = refl
skipStable (kf Fu.kEps) y Θ σ l = refl
skipStable (kf Fu.kMk) y Θ σ l = refl
skipStable (kf Fu.kLift) y Θ σ l = refl
skipStable (kf Fu.kLiftE) y Θ σ l = refl
skipStable (ks Su.sSub) y Θ σ l = refl
skipStable (ks Su.sIota) y Θ σ l = refl
skipStable (ks Su.sIntro) y Θ σ l = refl
skipStable (ks Su.sEps) y Θ σ l = refl
skipStable (ks Su.sEpsI) y Θ σ l = refl
skipStable (ks Su.sEta) y Θ σ l = refl
skipStable (ks Su.sEtaI) y Θ σ l = refl
skipStable (ks Su.sMk) y Θ σ l = refl
skipStable (ks Su.sEpsL) y Θ σ l = refl
skipStable (ks Su.sEpsR) y Θ σ l = refl
skipStable (ks Su.sEtaL) y Θ σ l = refl
skipStable (ks Su.sEtaR) y Θ σ l = refl
skipStable (ks Su.sEpsC) y Θ σ l = refl
skipStable (ks Su.sEpsCI) y Θ σ l = refl
skipStable (ks Su.sEtaC) y Θ σ l = refl
skipStable (ks Su.sEtaCI) y Θ σ l = refl
skipStable (ks Su.sEpsCL) y Θ σ l = refl
skipStable (ks Su.sEpsCR) y Θ σ l = refl
skipStable (ks Su.sEtaCL) y Θ σ l = refl
skipStable (ks Su.sEtaCR) y Θ σ l = refl
skipStable (kc _ _ _)      y Θ σ l = refl

lamStable : MLS.LamStable
lamStable = lamStable₀ , skipStable

-- Given the binder laws of this interface (open for BREP: S52(b1);
-- for BrepMM, DESC₀: not proved either), substitution and renaming
-- are admissible in the integrated kernel with its marks, (LAM-inv)
-- included (CaTTExp.Gray.MarksBGLKernel).
module Admissible (laws : BinderLaws) where

  markVar : RS.MarkVar
  markVar = MK.markVar

  markSub : RS.MarkSub
  markSub {Γ} {Δ} {σ} {t} {A} {m} =
    MK.markSub closed laws (fstab subStable) (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) termLC termCtx lamStable {Γ} {Δ} {σ} {t} {A} {m}

  markRen : RR.MarkRen
  markRen {Γ} {Γ′} {ρ} {t} {A} {m} =
    MK.markRen closed laws (fstab subStable) (λ {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'} → fistab {Γ} {Δ} {σ} {b} {y} {Θ} {ts} {js} {js'}) termLC termCtx lamStable {Γ} {Γ′} {ρ} {t} {A} {m}

  tm[] : ∀ {Γ Δ t A σ} → Γ Kernel.⊢tm t ∶ A → Δ Kernel.⊢sub σ ∶ Γ → Δ Kernel.⊢tm t [ σ ]tm ∶ A [ σ ]ty
  tm[] = RS.tm[] closed laws (λ {Γ} {Γ′} {ρ} {t} {A} {m} → markRen {Γ} {Γ′} {ρ} {t} {A} {m})
                             (λ {Γ} {Δ} {σ} {t} {A} {m} → markSub {Γ} {Δ} {σ} {t} {A} {m}) markVar
