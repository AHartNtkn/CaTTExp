------------------------------------------------------------------------
-- One point object ⊤, and ⊤ as lim_ε (ledger S26m; spec §6.6).
--
-- One signature holds INIT's formers (CaTTExp.Binder.Init) and the limit
-- heads lim, λ and uni of chapter 6 (CaTTExp.Binder.UniHeads, over the
-- specified cone of CaTTExp.Binder.LimHeadsExamples and the general
-- horns of CaTTExp.Lim.HornGen). There are no base constants. ⊤ is
--
--   ⊤ := lim_ε[⟨⟩]      the limit head over the empty base,
--
-- and INIT's positivity test recognises exactly that head as ⊤
-- (`topB?`, through Init.ConstructionT). So the ⊤ in INIT's contexts,
-- in particular in Δ_Γ of the free object (CaTTExp.Binder.FreeAsInit),
-- is lim_ε itself, not a look-alike head or a constant.
--
-- Terminality is lim_ε's own uni at the empty base:
--   uni^w_{ε,0}[c]          : c → ⊤          (the map !_c, J1 at n = 0)
--   uni^w_{ε,1}[c, u, u′]   : u ⇒ u′         (any two maps c → ⊤ are
--                                              connected, J1 at n = 1)
-- with no J2 components (the empty base has no cone cells to compare).
--
-- Checked here by `refl` with the certified checker and plain CaTT's
-- side condition:
--   * ⊤ has type ⋆; uni^w over ε at n = 0 and n = 1 have the types above;
--   * ℕ := μ(X, z : ⊤ → X, s : X → X) with ⊤ = lim_ε is accepted, and
--     rec is typed at a model;
--   * Δ_{D¹} (the free object on the arrow) with ⊤ = lim_ε is accepted;
--   * negative: an X-free target lim over a one-point base (not ⊤) is
--     rejected by positivity, where the same entry with target ⊤ passes.
--
-- Not here: the closed-structure heads (mm/mmc, the Gray formers of
-- MultimapCells) in the same signature. Under the one-sort reading of
-- chapter 8 (notes/one-sort-closed-structure.md, S40) their unit is
-- this ⊤ too; that merge waits on S40's decision.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syn
import CaTTExp.Binder.Close as Cl
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Embed using (Binders; extend)
open import CaTTExp.Binder.Init
open import CaTTExp.Binder.LimHeads
open import CaTTExp.Binder.UniHeads
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
import CaTTExp.Lim.HornGen as HG

module CaTTExp.Binder.OneTop where

hornShape : P.Ctx → Nat → Maybe UShape
hornShape Γ n = HG.hornData Γ n >>= λ d → just (ush (HG.HornData.J2 d) (HG.HornData.horn d) (HG.HornData.marked d))

------------------------------------------------------------------------
-- The formers: INIT's and the limit family's, side by side.

data OTF : Set where
  ini : Former → OTF
  lu  : LUF → OTF

_==O_ : OTF → OTF → Bool
ini b ==O ini c = b ==F c
lu a  ==O lu b  = a ==U b
_     ==O _     = false

==O-sound : ∀ a b → T (a ==O b) → a ≡ b
==O-sound (ini b) (ini c) p = cong ini (==F-sound b c p)
==O-sound (lu a)  (lu b)  p = cong lu (==U-sound a b p)
==O-sound (ini _) (lu _)  ()
==O-sound (lu _)  (ini _) ()

-- ⊤ is the limit head over the empty base, and nothing else.
isεP : P.Ctx → Bool
isεP P.ε = true
isεP _   = false

topB? : OTF → Bool
topB? (lu (base (limF Γ))) = isεP Γ
topB? _                    = false

noTop : P.K → Bool
noTop ()

------------------------------------------------------------------------
-- The interface.

module IC = ConstructionT P.K OTF ini noTop topB?
module UC = UniConstruction P.K OTF lu coneShape hornShape

open Syn P.K OTF
open Cl P.K OTF

isεC : Ctx → Bool
isεC ε = true
isεC _ = false

side : OTF → Nat → Ctx → Bool
side (ini b) = IC.side b
side (lu h) y Δ =
  isεC Δ ∧ UC.hok h y ∧ honest? (UC.hctx h y) ∧ scTy? (len (UC.hctx h y)) (UC.hty h y) ∧ lcTy? 0 (UC.hty h y)

args : OTF → Nat → Ctx → Ctx
args (ini b)  = IC.args b
args (lu h) y _ = clTel 0 (UC.hctx h y)

res : OTF → Nat → Ctx → Ty
res (ini b)  = IC.res b
res (lu h) y _ = clTy 0 (UC.hty h y)

oneTopBinders : Binders P.K
oneTopBinders = record
  { B = OTF ; _==B_ = _==O_ ; ==B-sound = ==O-sound
  ; bside = side ; bargs = args ; bres = res }

𝕊 : Signature
𝕊 = extend P.∅ oneTopBinders

------------------------------------------------------------------------
-- Checks.

open import CaTTExp.Binder.Typing 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = infer Γ t >>= λ r → just (fst r)

ok : Maybe Ty → Bool
ok = is-just

sideOf : OTF → Nat → Ctx → Bool
sideOf = side

-- ⊤ := lim_ε[⟨⟩].
one : Tm
one = bnd (lu (base (limF P.ε))) 0 ε ⟨⟩

X : Tm
X = bvar 0 0

top-type : tyOf ε one ≡ just ⋆
top-type = refl

-- Terminality: uni over the empty base.
uni0 : Tm
uni0 = bnd (lu (uniF P.ε 0)) 0 ε (⟨⟩ ,ₛ var 0)

bang : tyOf (ε ▸ ⋆) uni0 ≡ just (arr ⋆ (var 0) one)
bang = refl

uni1-valid : sideOf (lu (uniF P.ε 1)) 0 ε ≡ true
uni1-valid = refl

-- n = 1: any two maps u, u′ : c → ⊤ are connected by u ⇒ u′.
uni1 : Tm
uni1 = bnd (lu (uniF P.ε 1)) 0 ε (⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2)

conn : tyOf (ε ▸ ⋆ ▸ arr ⋆ (var 0) one ▸ arr ⋆ (var 0) one) uni1
     ≡ just (arr (arr ⋆ (var 0) one) (var 1) (var 2))
conn = refl

-- ℕ := μ(X, z : ⊤ → X, s : X → X) with ⊤ = lim_ε.
Δℕ : Ctx
Δℕ = ε ▸ ⋆ ▸ arr ⋆ one X ▸ arr ⋆ X X

ℕ-side : sideOf (ini μ) 0 Δℕ ≡ true
ℕ-side = refl

ℕ-form : tyOf ε (bnd (ini μ) 0 Δℕ ⟨⟩) ≡ just ⋆
ℕ-form = refl

-- A model in context (A, z : ⊤ → A, s : A → A), and rec at it.
Γm : Ctx
Γm = ε ▸ ⋆ ▸ arr ⋆ one (var 0) ▸ arr ⋆ (var 0) (var 0)

ℕ-rec : tyOf Γm (bnd (ini rec) 0 Δℕ (fresh 0 3)) ≡ just (arr ⋆ (bnd (ini μ) 0 Δℕ ⟨⟩) (var 0))
ℕ-rec = refl

-- Δ_{D¹}: the free object on the arrow, with ⊤ = lim_ε.
el : Ty
el = arr ⋆ one X

ΔD1 : Ctx
ΔD1 = ε ▸ ⋆ ▸ el ▸ el ▸ arr el (bvar 0 1) (bvar 0 2)

D1-free : tyOf ε (bnd (ini μ) 0 ΔD1 ⟨⟩) ≡ just ⋆
D1-free = refl

-- Negative: lim over a one-point base is not ⊤, so it is not an
-- allowed X-free target.
pt : P.Ctx
pt = P.ε P.▸ P.⋆

notTop : Tm
notTop = bnd (lu (base (limF pt))) 0 ε (⟨⟩ ,ₛ one)

-- The same entry with target ⊤ is accepted; with target lim_pt[⊤] it is
-- rejected (an X-free target must be ⊤ or a companion).
top-vs-lim-pt : ( sideOf (ini μ) 0 (ε ▸ ⋆ ▸ arr ⋆ one X ▸ arr ⋆ X one)
                ∷ sideOf (ini μ) 0 (ε ▸ ⋆ ▸ arr ⋆ one X ▸ arr ⋆ X notTop)
                ∷ []) ≡ (true ∷ false ∷ [])
top-vs-lim-pt = refl
