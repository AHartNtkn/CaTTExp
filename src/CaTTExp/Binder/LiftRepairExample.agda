{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- The repair of the closed-binder failure example, in closed BrepCoh
-- (ledger S79 (b′); notes/conjectures/closed-binder-comparison-
-- verification.md §1, Q2's "check on the proposed counterexample").
--
-- Over (A : ⋆), S := ∀(X, x : A → X).X, U_X := ∀(Y, y : X → Y).Y and
-- c := Λ_{U_X}(x ; y) ; π^{U_X}_{(X, 1)} : A → X. The open composite
-- β_{(S, Λ_S c)} ∗ β⁻″, with β⁻″ for the same body over
-- ∀(W, X, x : A → X).X at (S, S, Λ_S c), has no closed counterpart:
-- the middle 1-cell c[S, Λ_S c] is forced as R₁ (U_S's head closed
-- with parameters (A, S)) on one side and R₂ (parameters (A, S, S)) on
-- the other. Checked by refl below:
--
--  * β and β⁻″ close (plain `closeIn`) and type; R₁, R₂ and the minimal
--    closure N of their common erasure are three different closed
--    terms of one type A → S;
--  * the unrepaired composite β ∗ β⁻″ is rejected;
--  * the repaired composite β ∗ J(R₁, N) ∗ J(N, R₂) ∗ β⁻″, with the ∀
--    branch J := η⁻ ∗ η (η⁻ resp. η with its f-occurrences declared to
--    R₁'s resp. R₂'s heads; Binder/LiftParallelJAll), is typed at
--    exactly src(β) ⇒ tgt(β⁻″). (η⁻ here is the kernel's f ⇒ Λ(f ; π),
--    so the labels are swapped relative to the response's chain.)
--  * the middle Λ is one closed term throughout (`lift` recloses its
--    body minimally), so the detour through N is not needed: the
--    four-cell β ∗ η⁻_{R₁} ∗ η_{R₂} ∗ β⁻″ is typed at the same type.
--
-- The certified checker of closed BrepCoh (erased derivations, marks
-- through unclose) does the typing. One example; the translation that
-- places these insertions in general is the external response's Q2,
-- checked at argument level for the map-level signature only.
------------------------------------------------------------------------
module CaTTExp.Binder.LiftRepairExample where
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep using (brep; kAll; kLeg; kLam; kBeta; kBetaI; kEta; kEtaI; pt)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Binder.BrepCohExamples using (𝕊)
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepLamFun using (tg; cmp)
import CaTTExp.Binder.Paste3 𝕊 as P3
open P3 using (lf; vR; ev; trm)
import CaTTExp.Binder.Lift as Lift
open import CaTTExp.Binder.LiftClose 𝕊 using (closeIn; closeCtx; asIdx; vars; markᶜ)
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.HeadMark 𝕊 cattSide cohInv? using (headMark)
module LC = Lift 𝕊
module CS = Signature LC.liftSig
import CaTTExp.Binder.Typing LC.liftSig as CT
import CaTTExp.Binder.CheckErased LC.liftSig CT.cattSide (markᶜ headMark) as CE
open CS using () renaming (Tm to Tmᶜ; Ty to Tyᶜ; Ctx to Ctxᶜ; Sub to Subᶜ)

Γ : Ctx
Γ = ε ▸ ⋆

A : Tm
A = var 0

TS : Ctx
TS = ε ▸ ⋆ ▸ arr ⋆ (var 0) (bvar 0 0) ▸ tg ⋆ (bvar 0 0)

S : Tm
S = bnd (old (brep kAll pt)) 0 TS ⟨⟩

-- Inside S's telescope (X = bvar 0 0, x = bvar 0 1): U_X and c.
-- c over a telescope whose sort X and arrow x are bound entries ix, ixx.
mkc : Nat → Nat → Tm
mkc ix ixx = cmp ΛU (arr ⋆ A UX) (bvar 0 ix) πU
  where
  TU′ : Ctx
  TU′ = ε ▸ ⋆ ▸ arr ⋆ (bvar 1 ix) (bvar 0 0) ▸ tg ⋆ (bvar 0 0)
  UX ΛU πU : Tm
  UX = bnd (old (brep kAll pt)) 0 TU′ ⟨⟩
  ΛU = bnd (old (brep kLam pt)) 0 (TU′ ▸ tg ⋆ A ▸ tg (arr ⋆ A (bvar 0 0)) (cmp (bvar 1 ixx) (arr ⋆ A (bvar 1 ix)) (bvar 0 0) (bvar 0 1))) ⟨⟩
  πU = bnd (old (brep kLeg pt)) 0 TU′ (⟨⟩ ,ₛ bvar 0 ix ,ₛ coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ bvar 0 ix))

c : Tm
c = mkc 0 1

TelΛ : Ctx
TelΛ = TS ▸ tg ⋆ A ▸ tg (arr ⋆ A (bvar 0 0)) c

ΛSc β₁ : Tm
ΛSc = bnd (old (brep kLam pt)) 0 TelΛ ⟨⟩
β₁  = bnd (old (brep kBeta pt)) 0 TelΛ (⟨⟩ ,ₛ S ,ₛ ΛSc)

Γᶜ : Ctxᶜ
Γᶜ = closeCtx Γ

tyc : Tmᶜ → Maybe Tyᶜ
tyc = CE.tyE Γᶜ

isJ : {B : Set} → Maybe B → Bool
isJ (just _) = true
isJ nothing = false

eqM : Maybe Tyᶜ → Maybe Tyᶜ → Bool
eqM (just a) (just b) = a CS.==Ty b
eqM _ _ = false

srcT tgtT : Maybe Tyᶜ → Tmᶜ
srcT (just (CS.arr _ s _)) = s
srcT _ = CS.var 0
tgtT (just (CS.arr _ _ t)) = t
tgtT _ = CS.var 0

β₁c R₁ N : Tmᶜ
β₁c = closeIn Γ β₁
R₁  = tgtT (tyc β₁c)
N   = closeIn Γ (LC.uTm R₁)

probe : List Bool
probe = isJ (tyc (closeIn Γ ΛSc)) ∷ isJ (tyc β₁c) ∷ isJ (tyc R₁) ∷ isJ (tyc N) ∷ eqM (tyc R₁) (tyc N) ∷ (R₁ CS.==Tm N) ∷ []

-- Closed occurrences of a term in lift's order (a head's parameter
-- arguments are not met by lift: only its own arguments are, the last
-- len - p entries).
mutual
  occT : Tmᶜ → List Tmᶜ
  occT (CS.coh _ _ σ) = occS σ
  occT (CS.bnd (b , p , m) y Δ ts) = CS.bnd (b , p , m) y Δ ts ∷ occK (CS.lenₛ ts ∸ p) ts
  occT _ = []
  occS : Subᶜ → List Tmᶜ
  occS CS.⟨⟩ = []
  occS (σ CS.,ₛ t) = occS σ ++ occT t
  occK : Nat → Subᶜ → List Tmᶜ
  occK zero _ = []
  occK (suc k) CS.⟨⟩ = []
  occK (suc k) (σ CS.,ₛ t) = occK k σ ++ occT t

n₀ : Nat
n₀ = 1

Pᶜ : Ctxᶜ
Pᶜ = asIdx 1 Γᶜ

Pn : Subᶜ
Pn = LC.refsP 0 1

tyOr : Maybe Tyᶜ → Tyᶜ
tyOr (just a) = a
tyOr nothing = CS.⋆

entry : Tmᶜ → Tyᶜ
entry t = CS.arr (tyOr (tyc t) CS.[ Pn ]ty) (t CS.[ Pn ]tm) (t CS.[ Pn ]tm)

tgtsOf : List (Maybe Tmᶜ) → Ctxᶜ
tgtsOf = go CS.ε
  where
  go : Ctxᶜ → List (Maybe Tmᶜ) → Ctxᶜ
  go Δ [] = Δ
  go Δ (nothing ∷ ts) = go (Δ CS.▸ CS.⋆) ts
  go Δ (just t ∷ ts) = go (Δ CS.▸ entry t) ts

lenL : {B : Set} → List B → Nat
lenL [] = 0
lenL (_ ∷ xs) = suc (lenL xs)

mapJ : List Tmᶜ → List (Maybe Tmᶜ)
mapJ [] = []
mapJ (t ∷ ts) = just t ∷ mapJ ts

mutual
  upTy : Nat → Tyᶜ → Tyᶜ
  upTy m CS.⋆ = CS.⋆
  upTy m (CS.arr B t u) = CS.arr (upTy m B) (upTm m t) (upTm m u)
  upTm : Nat → Tmᶜ → Tmᶜ
  upTm m (CS.var i) = CS.var i
  upTm m (CS.bvar d i) = if (d ==ℕ 0) ∧ not (i <ℕ 1) then CS.bvar d (i + m) else CS.bvar d i
  upTm m (CS.coh Θ B σ) = CS.coh Θ B (upSub m σ)
  upTm m (CS.cst k) = CS.cst k
  upTm m (CS.bnd b y Δ σ) = CS.bnd b y Δ (upSub m σ)
  upSub : Nat → Subᶜ → Subᶜ
  upSub m CS.⟨⟩ = CS.⟨⟩
  upSub m (σ CS.,ₛ t) = upSub m σ CS.,ₛ upTm m t
  upTel : Nat → Ctxᶜ → Ctxᶜ
  upTel m CS.ε = CS.ε
  upTel m (Δ CS.▸[ ms ] B) = upTel m Δ CS.▸[ ms ] upTy m B

-- η and η⁻ at the open map f := U R₁ : A → S.
f : Tm
f = LC.uTm R₁

TelE : Ctx
TelE = TS ▸ tg ⋆ A ▸ tg (arr ⋆ A S) f

TelLE : Ctxᶜ
TelLE = LC.fromMaybe CS.ε (LC.liftTel₀ 1 Pᶜ TelE)

declI : List (Maybe Tmᶜ)
declI = nothing ∷ mapJ (occT R₁)

ηN ηIR : Tmᶜ
ηN  = closeIn Γ (bnd (old (brep kEta pt)) 0 TelE ⟨⟩)
ηIR = CS.bnd (old (brep kEtaI pt) , 1 , lenL declI) 0 (Pᶜ CS.⧺ tgtsOf declI CS.⧺ upTel (lenL declI) TelLE) (vars 1)

probe2 : List Bool
probe2 = isJ (tyc ηN) ∷ isJ (tyc ηIR)
  ∷ (srcT (tyc ηIR) CS.==Tm R₁) ∷ (tgtT (tyc ηIR) CS.==Tm srcT (tyc ηN)) ∷ (tgtT (tyc ηN) CS.==Tm N)
  ∷ []

------------------------------------------------------------------------
-- The other side: β⁻ for the same body over T″ := ∀(W, X, x : A → X).X
-- at (S, S, Λ_S c).
T″ : Ctx
T″ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (bvar 0 1) ▸ tg ⋆ (bvar 0 1)

TelΛ″ : Ctx
TelΛ″ = T″ ▸ tg ⋆ A ▸ tg (arr ⋆ A (bvar 0 1)) (mkc 1 2)

βI″ : Tm
βI″ = bnd (old (brep kBetaI pt)) 0 TelΛ″ (⟨⟩ ,ₛ S ,ₛ S ,ₛ ΛSc)

βI″c R₂ : Tmᶜ
βI″c = closeIn Γ βI″
R₂   = srcT (tyc βI″c)

-- J(N, R₂) := η⁻_N ∗ η_{R₂}, η's f-occurrences declared R₂'s heads
-- (η's output occurrences: ∀_S, Λ(f ; π), then f's).
declE : List (Maybe Tmᶜ)
declE = nothing ∷ nothing ∷ mapJ (occT R₂)

ηIN ηR₂ : Tmᶜ
ηIN = closeIn Γ (bnd (old (brep kEtaI pt)) 0 TelE ⟨⟩)
ηR₂ = CS.bnd (old (brep kEta pt) , 1 , lenL declE) 0 (Pᶜ CS.⧺ tgtsOf declE CS.⧺ upTel (lenL declE) TelLE) (vars 1)

probe3 : List Bool
probe3 = isJ (tyc βI″c) ∷ eqM (tyc R₂) (tyc N) ∷ (R₂ CS.==Tm N) ∷ (R₂ CS.==Tm R₁) ∷ (LC.uTm R₂ ==Tm LC.uTm N)
  ∷ isJ (tyc ηIN) ∷ isJ (tyc ηR₂)
  ∷ (srcT (tyc ηIN) CS.==Tm N) ∷ (tgtT (tyc ηIN) CS.==Tm srcT (tyc ηR₂)) ∷ (tgtT (tyc ηR₂) CS.==Tm R₂)
  ∷ []

------------------------------------------------------------------------
-- The repaired composite m₁ ⇒ R₁ ⇒ Λ ⇒ N ⇒ Λ ⇒ R₂ ⇒ m₂ (β, η⁻, η, η⁻, η,
-- β⁻), and the unrepaired β ∗ β⁻ (R₁ ≠ R₂, expected untypable).
chainOf : (n : Nat) → List Tmᶜ → Tmᶜ
chainOf n cells = closeIn (P3.Qn n) (trm (ev (var 0) (var 1) (P3.varLeaves n) (tree n))) CS.[ σ ]tm
  where
  tree : Nat → P3.E
  tree zero = lf 0
  tree (suc zero) = lf 0
  tree (suc (suc k)) = vR (tree (suc k)) (lf (suc k))
  go : Subᶜ → List Tmᶜ → Subᶜ
  go τ [] = τ
  go τ (e ∷ es) = go (τ CS.,ₛ tgtT (tyc e) CS.,ₛ e) es
  first : List Tmᶜ → Tmᶜ
  first [] = CS.var 0
  first (e ∷ _) = srcT (tyc e)
  σ : Subᶜ
  σ = go (CS.⟨⟩ CS.,ₛ CS.var 0 CS.,ₛ closeIn Γ S CS.,ₛ first cells) cells

repaired short naive : Tmᶜ
short    = chainOf 4 (β₁c ∷ ηIR ∷ ηR₂ ∷ βI″c ∷ [])
repaired = chainOf 6 (β₁c ∷ ηIR ∷ ηN ∷ ηIN ∷ ηR₂ ∷ βI″c ∷ [])
naive    = chainOf 2 (β₁c ∷ βI″c ∷ [])

AS : Tyᶜ
AS = CS.arr CS.⋆ (CS.var 0) (closeIn Γ S)

probe4 : List Bool
probe4 = eqM (tyc repaired) (just (CS.arr AS (srcT (tyc β₁c)) (tgtT (tyc βI″c))))
  ∷ isJ (tyc naive)
  ∷ eqM (tyc short) (just (CS.arr AS (srcT (tyc β₁c)) (tgtT (tyc βI″c)))) ∷ []

------------------------------------------------------------------------
-- Checks.

_ : probe ≡ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ []
_ = refl

_ : probe2 ≡ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- β⁻″ typed; R₂ has N's type; R₂ ≠ N, R₂ ≠ R₁, same erasure as N; the
-- η's of the second J typed and matching end to end.
_ : probe3 ≡ true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

_ : probe4 ≡ true ∷ false ∷ true ∷ []
_ = refl
