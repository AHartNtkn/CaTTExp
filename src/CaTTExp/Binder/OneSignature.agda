------------------------------------------------------------------------
-- One signature for INIT, the limit heads and the closed-structure heads,
-- with one point object ⊤ = lim_ε (ledger S26m (1); spec §6.6, §8.1).
--
-- CaTTExp.Binder.OneTop put INIT's formers and the limit heads lim, λ,
-- uni in one signature with ⊤ := lim_ε[⟨⟩]. This module adds the
-- closed-structure heads of CaTTExp.Binder.MultimapCells: the Gray
-- object formers ⊗, \, / and the mmc heads (multimap cells over atoms).
-- MultimapCells' construction is parametric in its point object
-- (`CellsConstruction … unitB`); here unitB is lim_ε itself, so the
-- source of a nullary multimap is the same ⊤ that INIT's positivity
-- recognises and that has lim_ε's uni. Chapter 8's unit is chapter 6's
-- ⊤ (one sort, spec §8.1, amendment A1: the unit is terminal, which is
-- uni over the empty base).
--
-- Every head's side condition is the honest one of spec §1.6 (the
-- arity scoped entry by entry, the type scoped and locally closed),
-- as in CaTTExp.Binder.HeadSpec.
--
-- Checked by `refl` (the first four):
--   * the curry head and the curried 2-cell of MultimapCellsExamples
--     are accepted here, with the same types;
--   * a point x : ( ▸ A) is a kernel map lim_ε → A, and f ∘ x has
--     type lim_ε → B;
--   * the zero of ℕ = μ(X, z : ⊤ → X, s : X → X), an INIT generator of
--     type lim_ε → ℕ, is a point of ℕ for the mmc head f ∘ x;
--   * terminality, existence: uni^w_{ε,0} : c → lim_ε is typed (`bang`);
--     uniqueness is uni_{ε,1}, checked in OneTop.
-- By inspection: no separate unit head exists (`OSF` has no such
-- constructor). `point-map`, `zero-point`, `curry-ty` check `infer`
-- (which runs the side conditions); `curry-cell-wf`, `zero-point-wf`
-- also check well-formedness of the type.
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
open import CaTTExp.Binder.OneTop using (hornShape)
open import CaTTExp.Binder.GrayForm using (GBF; _==G_; ==G-sound)
open import CaTTExp.Binder.Multimap using (MMI; mmi; _==MM_; ==MM-sound)
open import CaTTExp.Binder.MultimapCells using (module CellsConstruction; mmcTy)
import CaTTExp.Gray.Biclosed.Syntax as GB

module CaTTExp.Binder.OneSignature where

------------------------------------------------------------------------
-- The formers.

data OSF : Set where
  ini : Former → OSF
  lu  : LUF → OSF
  gf  : GBF → OSF
  mc  : MMI → OSF

_==S_ : OSF → OSF → Bool
ini b ==S ini c = b ==F c
lu a  ==S lu b  = a ==U b
gf a  ==S gf b  = a ==G b
mc a  ==S mc b  = a ==MM b
_     ==S _     = false

==S-sound : ∀ a b → T (a ==S b) → a ≡ b
==S-sound (ini b) (ini c) p = cong ini (==F-sound b c p)
==S-sound (lu a)  (lu b)  p = cong lu (==U-sound a b p)
==S-sound (gf a)  (gf b)  p = cong gf (==G-sound a b p)
==S-sound (mc a)  (mc b)  p = cong mc (==MM-sound a b p)
==S-sound (ini _) (lu _)  ()
==S-sound (ini _) (gf _)  ()
==S-sound (ini _) (mc _)  ()
==S-sound (lu _)  (ini _) ()
==S-sound (lu _)  (gf _)  ()
==S-sound (lu _)  (mc _)  ()
==S-sound (gf _)  (ini _) ()
==S-sound (gf _)  (lu _)  ()
==S-sound (gf _)  (mc _)  ()
==S-sound (mc _)  (ini _) ()
==S-sound (mc _)  (lu _)  ()
==S-sound (mc _)  (gf _)  ()

-- the point object: the limit head over the empty base
topF : OSF
topF = lu (base (limF P.ε))

isεP : P.Ctx → Bool
isεP P.ε = true
isεP _   = false

topB? : OSF → Bool
topB? (lu (base (limF Γ))) = isεP Γ
topB? _                    = false

noTop : P.K → Bool
noTop ()

------------------------------------------------------------------------
-- The interface.

module IC = ConstructionT P.K OSF ini noTop topB?
module UC = UniConstruction P.K OSF lu coneShape hornShape
module CC = CellsConstruction P.K OSF gf mc topF

open Syn P.K OSF
open Cl P.K OSF

isεC : Ctx → Bool
isεC ε = true
isεC _ = false

-- the closed-structure heads' arity, type and own test (MultimapCells'
-- GCInterface, with its unit head replaced by lim_ε)
hctxM : OSF → Nat → Ctx
hctxM (gf _) _ = ε ▸ ⋆ ▸ ⋆
hctxM (mc b) _ = CC.arity (MMI.atoms b) (MMI.mctx b)
hctxM _      _ = ε

htyM : OSF → Nat → Ty
htyM (mc b) _ = CC.resC b
htyM _      _ = ⋆

hokM : OSF → Nat → Bool
hokM (gf _) y = y ==ℕ 0
hokM (mc b) y = (y ==ℕ 0) ∧ is-just (mmcTy b)
hokM _      _ = false

honestSide : Ctx → Ty → Bool → Ctx → Bool
honestSide Γ A ok Δ = isεC Δ ∧ ok ∧ honest? Γ ∧ scTy? (len Γ) A ∧ lcTy? 0 A

side : OSF → Nat → Ctx → Bool
side (ini b)  = IC.side b
side (lu h) y = honestSide (UC.hctx h y) (UC.hty h y) (UC.hok h y)
side h@(gf _) y = honestSide (hctxM h y) (htyM h y) (hokM h y)
side h@(mc _) y = honestSide (hctxM h y) (htyM h y) (hokM h y)

args : OSF → Nat → Ctx → Ctx
args (ini b)    = IC.args b
args (lu h) y _ = clTel 0 (UC.hctx h y)
args h@(gf _) y _ = clTel 0 (hctxM h y)
args h@(mc _) y _ = clTel 0 (hctxM h y)

res : OSF → Nat → Ctx → Ty
res (ini b)    = IC.res b
res (lu h) y _ = clTy 0 (UC.hty h y)
res h@(gf _) y _ = clTy 0 (htyM h y)
res h@(mc _) y _ = clTy 0 (htyM h y)

oneSigBinders : Binders P.K
oneSigBinders = record
  { B = OSF ; _==B_ = _==S_ ; ==B-sound = ==S-sound
  ; bside = side ; bargs = args ; bres = res }

𝕊 : Signature
𝕊 = extend P.∅ oneSigBinders

------------------------------------------------------------------------
-- Checks.

open import CaTTExp.Binder.Typing 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = infer Γ t >>= λ r → just (fst r)

wellTyped : Ctx → Tm → Bool
wellTyped Γ t with ctx? Γ | tyOf Γ t
... | just w | just A = is-just (checkTy (sizeTy A) Γ w A)
... | _      | _      = false

-- ⊤ := lim_ε[⟨⟩], and it is MultimapCells' point object here.
one : Tm
one = bnd topF 0 ε ⟨⟩

one-is-topT : CC.topT ≡ one
one-is-topT = refl

top-type : tyOf ε one ≡ just ⋆
top-type = refl

v : Nat → Tm
v = var

a b c : Tm
a = v 0
b = v 1
c = v 2

_⊗ᵗ_ _\\ᵗ_ : Tm → Tm → Tm
_⊗ᵗ_  = CC._⊗ᵗ_
_\\ᵗ_ = CC._\\ᵗ_

------------------------------------------------------------------------
-- The curry head and the curried 2-cell (as in MultimapCellsExamples).

o0 o1 o2 : GB.Fm
o0 = GB.obj 0
o1 = GB.obj 1
o2 = GB.obj 2

φ : List GB.Fm
φ = o0 ∷ o1 ∷ o2 ∷ []

F : GB.CTy
F = GB.op (((o0 GB.⊗ o1) ∷ []) GB.▸ o2)

evL : GB.Row
evL = GB.evLR (o1 ∷ []) o0 o2

fm : Nat → GB.Tm
fm i = GB.comp (GB.var i) (GB.mP o0 o1 ∷ [])

curryT ε-T : Nat → GB.Tm
curryT i = GB.here (GB.tmpl evL 1 GB.inv 0) GB.gc φ (fm i ∷ [])
ε-T    i = GB.here (GB.tmpl evL 1 GB.inv 0) GB.gε φ (fm i ∷ [])

curry : MMI
curry = mmi 3 (F ∷ []) (curryT 0)

Γβ : Ctx
Γβ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (a ⊗ᵗ b) c ▸ arr ⋆ (a ⊗ᵗ b) c
       ▸ arr (arr ⋆ (a ⊗ᵗ b) c) (v 3) (v 4)

curry-on : Tm → Tm
curry-on h = CC.mmcApp curry (⟨⟩ ,ₛ a ,ₛ b ,ₛ c ,ₛ h)

curry-ty : (tyOf Γβ (curry-on (v 3)) ∷ tyOf Γβ (curry-on (v 4)) ∷ [])
         ≡ (just (arr ⋆ b (a \\ᵗ c)) ∷ just (arr ⋆ b (a \\ᵗ c)) ∷ [])
curry-ty = refl

Φβ : GB.Ctx
Φβ = F ∷ F ∷ GB.hom GB.dir 1 F (GB.var 0) (GB.var 1) ∷ []

curryCell : GB.Tm
curryCell = GB.here (GB.tmpl evL 1 GB.dir 1) GB.gc φ
  ( curryT 0 ∷ curryT 1 ∷ fm 0 ∷ fm 1 ∷ ε-T 0 ∷ ε-T 1
  ∷ GB.comp (GB.var 2) (GB.mP o0 o1 ∷ []) ∷ [])

argsβ : Sub
argsβ = ⟨⟩ ,ₛ a ,ₛ b ,ₛ c ,ₛ v 3 ,ₛ v 4 ,ₛ v 5

curry-boundary : tyOf Γβ (CC.mmcApp (mmi 3 Φβ curryCell) argsβ)
               ≡ just (arr (arr ⋆ b (a \\ᵗ c)) (curry-on (v 3)) (curry-on (v 4)))
curry-boundary = refl

curry-cell-wf : wellTyped Γβ (CC.mmcApp (mmi 3 Φβ curryCell) argsβ) ≡ true
curry-cell-wf = refl

------------------------------------------------------------------------
-- Points are maps out of lim_ε.

Pt : GB.Fm → GB.CTy
Pt z = GB.op ([] GB.▸ z)

-- f ∘ x, on its canonical support (A, B; x, f).
fx : MMI
fx = mmi 2 (Pt o0 ∷ GB.op ((o0 ∷ []) GB.▸ o1) ∷ []) (GB.comp (GB.var 1) (GB.var 0 ∷ []))

-- Context: A B : ⋆, x : ⊤ → A, f : A → B.
Γpt : Ctx
Γpt = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ one a ▸ arr ⋆ a b

point-map : tyOf Γpt (CC.mmcApp fx (⟨⟩ ,ₛ a ,ₛ b ,ₛ v 2 ,ₛ v 3)) ≡ just (arr ⋆ one b)
point-map = refl

-- ℕ := μ(X, z : ⊤ → X, s : X → X), and its zero as a point.
X : Tm
X = bvar 0 0

Δℕ : Ctx
Δℕ = ε ▸ ⋆ ▸ arr ⋆ one X ▸ arr ⋆ X X

ℕ : Tm
ℕ = bnd (ini μ) 0 Δℕ ⟨⟩

zero-gen : Tm
zero-gen = bnd (ini η) 1 Δℕ ⟨⟩

zero-type : tyOf ε zero-gen ≡ just (arr ⋆ one ℕ)
zero-type = refl

-- Context: B : ⋆, f : ℕ → B.  f ∘ zero is a point of B.
Γℕ : Ctx
Γℕ = ε ▸ ⋆ ▸ arr ⋆ ℕ a

zero-point : tyOf Γℕ (CC.mmcApp fx (⟨⟩ ,ₛ ℕ ,ₛ a ,ₛ zero-gen ,ₛ v 1)) ≡ just (arr ⋆ one a)
zero-point = refl

zero-point-wf : wellTyped Γℕ (CC.mmcApp fx (⟨⟩ ,ₛ ℕ ,ₛ a ,ₛ zero-gen ,ₛ v 1)) ≡ true
zero-point-wf = refl

-- Terminality: the source of every point has the map uni^w_{ε,0} into it.
uni0 : Tm
uni0 = bnd (lu (uniF P.ε 0)) 0 ε (⟨⟩ ,ₛ var 0)

bang : tyOf (ε ▸ ⋆) uni0 ≡ just (arr ⋆ (var 0) one)
bang = refl
