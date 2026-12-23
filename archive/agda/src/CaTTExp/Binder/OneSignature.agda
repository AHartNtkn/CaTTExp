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
--   * shapes (ledger S26m (3)): ⟦Θ⟧ := μ(Δ_⟨Θ⟩) (`shpT`, INIT's free
--     object, as in FreeAsInit but with ⊤ = lim_ε) for the shapes generated
--     from the disks by Θ ⊠ D⁰, D⁰ ⊠ Θ, Θ ⊠ D¹, D¹ ⊠ Θ (iterated), whenever
--     the cylinder construction returns a context (`shapeCtx`); μ(Δ_{D⁰}), μ(Δ_{D¹}),
--     μ(Δ_{D²}), ⟦D¹ ⊠ D¹⟧, ⟦D¹ ⊠ D²⟧, ⟦D² ⊠ D¹⟧ are well typed; an mmc head
--     g ∘ f with g : ⟦D¹⟧ → A is accepted with type ⟦D¹⟧ → B, and one
--     with g : ⟦D¹ ⊠ D¹⟧ → A too; g ∘ η_x is a point of A; the biclosed
--     point pt : ( ▸ ⟦D⁰⟧) is a head of type ⊤ → ⟦D⁰⟧; D² ⊠ D², named
--     shapes and the retired ⟦Θ⟧♭ are rejected;
--   * ⟦D⁰⟧ ≃ ⊤ (amendment A1): e = η_1 : ⊤ → ⟦D⁰⟧, ! : ⟦D⁰⟧ → ⊤,
--     e ; ! ⇒ id by uni^w_{ε,1} and id ⇒ ! ; e by INIT's uni_0, all
--     well typed (`counit-wf`, `unit-wf`); the 2-cells carry no inv
--     mark, so this is the data of the equivalence, not its
--     invertibility (ledger S26e).
-- shpT satisfies the hypotheses of MultimapCellsScope and
-- MultimapCellsComm (`lc-shp`, `sc-shp`, `sub-shp`, proved for every
-- shape), so their lemmas apply here (`lc-trTyOS`, `sc-trTyOS`,
-- `CommOS`). Not proved: that shpT Θ is typed ⋆ at every admitted Θ
-- (checked on the instances above by `refl`; iterated tensors such as
-- (D¹ ⊠ D¹) ⊠ D¹ are admitted but no instance of them is checked); that is part of this
-- signature's presupposition law, which waits on INIT's (ledger S26i).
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
open import CaTTExp.Binder.MultimapCells using (module CellsConstruction; mmcTyS)
import CaTTExp.Gray.Biclosed.Syntax as GB
open import CaTTExp.Suspension P.∅ using (Σty)
open import CaTTExp.Cones using (Disk)
import CaTTExp.GrayCtx.Cylinder as GC
import CaTTExp.Binder.MultimapCellsScope as SC
import CaTTExp.Binder.MultimapCellsComm as CM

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

open Syn P.K OSF
open Cl P.K OSF
open PureEmb P.K OSF using (peTy; peTm; peCtx)

-- ⊤ := lim_ε[⟨⟩], the point object.
one : Tm
one = bnd topF 0 ε ⟨⟩

------------------------------------------------------------------------
-- Shapes as free objects (ledger S26m (3); spec §8.1, §8.8 under one
-- sort, §7.1; U4.2 of notes/unified-engine.md).
--
-- ⟦Θ⟧ := μ(Δ_Θ), INIT's initial algebra on "X with Θ placed in
-- 𝒦(⊤, X)" (`Binder.FreeAsInit`, there over a base constant ⊤; here
-- ⊤ = lim_ε), for the shapes Θ whose pure context ⟨Θ⟩ is built
-- (`shapeCtx`):
--   ⟨Dⁿ⟩      = Dⁿ                  (`Cones.Disk`)
--   ⟨Θ ⊠ D⁰⟩  = ⟨D⁰ ⊠ Θ⟩ = ⟨Θ⟩      (D⁰ is the unit of the Gray tensor:
--                                  presented by ⟨Θ⟩ itself)
--   ⟨Θ ⊠ D¹⟩  = ⟨Θ⟩ ⊗ D¹            (`GrayCtx.Cylinder`, cyl right 1)
--   ⟨D¹ ⊠ Θ⟩  = D¹ ⊗ ⟨Θ⟩            (cyl left 1)
-- in the Steiner orientation of notes/archive/gray-cylinders.md §1 (maps out
-- of Γ ⊗ D¹ are lax transformations). These are the shapes admitted in
-- head types (shapeSh?); the clauses recurse, so iterated tensors such
-- as (D¹ ⊠ D¹) ⊠ D¹ are admitted when `cyl` returns a context. Not
-- built, so not admitted: any Θ ⊠ Θ′ in which neither factor is D⁰ or
-- D¹, e.g. D² ⊠ D² (the cylinder construction tensors with paths only), and
-- the abstract named shapes, which GB.Syntax gives no content.

-- (⊤, X, e_0, …, e_{j−1}) for ΣΓ's first 2 + j entries.
genArgs : Nat → Sub
genArgs zero    = ⟨⟩ ,ₛ one ,ₛ var 0
genArgs (suc j) = genArgs j ,ₛ var (suc j)

-- Δ_Γ with free variables (X = var 0, e_i = var (i + 1)), then closed.
ΞΓ : P.Ctx → Ctx
ΞΓ P.ε       = ε ▸ ⋆
ΞΓ (Γ P.▸ A) = ΞΓ Γ ▸ peTy (Σty A) [ genArgs (P.len Γ) ]ty

ΔΓ : P.Ctx → Ctx
ΔΓ Γ = clTel 0 (ΞΓ Γ)

-- ⟦Γ⟧ = μ(Δ_Γ).
freeOn : P.Ctx → Tm
freeOn Γ = bnd (ini μ) 0 (ΔΓ Γ) ⟨⟩

isDisk : Nat → GB.Shape → Bool
isDisk n (GB.disk m) = n ==ℕ m
isDisk n _           = false

shapeCtx : GB.Shape → Maybe P.Ctx
shapeCtx (GB.disk n)  = just (Disk n)
shapeCtx (GB.named _) = nothing
shapeCtx (Θ GB.⊠ Θ′)  =
  if isDisk 0 Θ′ then shapeCtx Θ
  else if isDisk 0 Θ then shapeCtx Θ′
  else if isDisk 1 Θ′ then (shapeCtx Θ >>= GC.cyl GC.right 1)
  else if isDisk 1 Θ then (shapeCtx Θ′ >>= GC.cyl GC.left 1)
  else nothing

shapeSh? : GB.Shape → Bool
shapeSh? Θ = is-just (shapeCtx Θ)

-- shpT Θ = ⟦Θ⟧ = μ(Δ_⟨Θ⟩). At the shapes shapeSh? rejects, which no
-- admitted head type mentions, the value is never read (⊤ is written
-- there only so that shpT is total).
shpT : GB.Shape → Tm
shpT Θ with shapeCtx Θ
... | just Γ  = freeOn Γ
... | nothing = one

module CC = CellsConstruction P.K OSF gf mc topF shapeSh? shpT

-- shpT's hypotheses for MultimapCellsScope and MultimapCellsComm: every
-- shpT Θ is locally closed, and (at every shape, in particular the
-- admitted ones) scoped at every n and fixed by every substitution,
-- because Δ_Γ is a closed telescope.
private
  open import CaTTExp.Binder.SyntaxLemmas P.K OSF using (T∧; ∧T; LC; lc-ty[]; scTel-suc; closed-ty)

  mutual
    lc-peTy : ∀ d A → T (lcTy? d (peTy A))
    lc-peTy d P.⋆           = tt
    lc-peTy d (P.arr A t u) = ∧T (lc-peTy d A) (∧T (lc-peTm d t) (lc-peTm d u))

    lc-peTm : ∀ d t → T (lcTm? d (peTm t))
    lc-peTm d (P.var _)     = tt
    lc-peTm d (P.coh _ _ τ) = lc-peSub d τ
    lc-peTm d (P.cst ())

    lc-peSub : ∀ d τ → T (lcSub? d (PureEmb.peSub P.K OSF τ))
    lc-peSub d P.⟨⟩       = tt
    lc-peSub d (τ P.,ₛ t) = ∧T (lc-peSub d τ) (lc-peTm d t)

  lc-genArgs : ∀ j → LC (genArgs j)
  lc-genArgs zero    = tt
  lc-genArgs (suc j) = ∧T (lc-genArgs j) tt

  lc-Ξ : ∀ Γ → T (lcTel? 0 (ΞΓ Γ))
  lc-Ξ P.ε       = tt
  lc-Ξ (Γ P.▸ A) = ∧T (lc-Ξ Γ) (lc-ty[] 0 (peTy (Σty A)) (genArgs (P.len Γ)) (lc-peTy 0 (Σty A)) (lc-genArgs (P.len Γ)))

  scTel-mono : ∀ n Δ → T (scTel? 0 Δ) → T (scTel? n Δ)
  scTel-mono zero    Δ p = p
  scTel-mono (suc n) Δ p = scTel-suc Δ (scTel-mono n Δ p)

  closed-tel : ∀ Δ σ → T (scTel? 0 Δ) → Δ [ σ ]tel ≡ Δ
  closed-tel ε             σ _ = refl
  closed-tel (Δ ▸[ ms ] A) σ p =
    let (a , b) = T∧ {scTel? 0 Δ} p in cong₂ (_▸[ ms ]_) (closed-tel Δ σ a) (closed-ty A σ b)

-- For every pure Γ, μ(Δ_Γ) is locally closed, scoped at every n, and
-- fixed by every substitution.
lc-free : ∀ Γ → T (lcTm? 0 (freeOn Γ))
lc-free Γ = ∧T (lc-clTel 0 (ΞΓ Γ) (lc-Ξ Γ)) tt

sc-free : ∀ n Γ → T (scTm? n (freeOn Γ))
sc-free n Γ = ∧T (scTel-mono n (ΔΓ Γ) (sc-clTel 0 (ΞΓ Γ))) tt

sub-free : ∀ Γ σ → freeOn Γ [ σ ]tm ≡ freeOn Γ
sub-free Γ σ = cong (λ Δ → bnd (ini μ) 0 Δ ⟨⟩) (closed-tel (ΔΓ Γ) σ (sc-clTel 0 (ΞΓ Γ)))

-- ⊤ = lim_ε[⟨⟩] too.
lc-shp : ∀ Θ → T (lcTm? 0 (shpT Θ))
lc-shp Θ with shapeCtx Θ
... | just Γ  = lc-free Γ
... | nothing = tt

sc-shp : ∀ n Θ → T (shapeSh? Θ) → T (scTm? n (shpT Θ))
sc-shp n Θ _ with shapeCtx Θ
... | just Γ  = sc-free n Γ
... | nothing = tt

sub-shp : ∀ Θ → T (shapeSh? Θ) → ∀ σ → shpT Θ [ σ ]tm ≡ shpT Θ
sub-shp Θ _ σ with shapeCtx Θ
... | just Γ  = sub-free Γ σ
... | nothing = refl

-- So MultimapCellsScope's and MultimapCellsComm's lemmas hold for this
-- signature's kernel images, shapes included: images of types are
-- locally closed and scoped (`lc-trTyOS`, `sc-trTyOS`) and commute
-- with the renaming onto a canonical support (`CommOS.commTy`).
lc-trTyOS = SC.lc-trTy P.K OSF gf mc topF shapeSh? shpT lc-shp sc-shp
sc-trTyOS = SC.Sc.sc-trTy P.K OSF gf mc topF shapeSh? shpT lc-shp sc-shp
module CommOS = CM.At P.K OSF gf mc topF shapeSh? shpT sub-shp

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
hokM (mc b) y = (y ==ℕ 0) ∧ is-just (mmcTyS shapeSh? b)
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

-- ⊤ = lim_ε[⟨⟩] is MultimapCells' point object here.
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

------------------------------------------------------------------------
-- Shapes in head types: ⟦Θ⟧ = μ(Δ_⟨Θ⟩) (ledger S26m (3)).

D0 D1 : P.Ctx
D0 = Disk 0
D1 = Disk 1

μD0 μD1 : Tm
μD0 = freeOn D0
μD1 = freeOn D1

-- ⟦D⁰⟧ = μ(X, e : ⊤ → X) and ⟦D¹⟧ = μ(X, e_x, e_y : ⊤ → X, e_f : e_x ⇒ e_y),
-- both well typed objects.
X′ : Tm
X′ = bvar 0 0

d0-tel : ΔΓ D0 ≡ (ε ▸ ⋆ ▸ arr ⋆ one X′)
d0-tel = refl

d1-tel : ΔΓ D1 ≡ (ε ▸ ⋆ ▸ arr ⋆ one X′ ▸ arr ⋆ one X′ ▸ arr (arr ⋆ one X′) (bvar 0 1) (bvar 0 2))
d1-tel = refl

shapes-typed : (wellTyped ε μD0 ∷ wellTyped ε μD1 ∷ wellTyped ε (freeOn (Disk 2)) ∷ [])
             ≡ (true ∷ true ∷ true ∷ [])
shapes-typed = refl

D1f : GB.Fm
D1f = GB.rep (GB.disk 1)

-- g ∘ f for g : ⟦D¹⟧ → A, f : A → B, on its canonical support (A, B; g, f):
-- an mmc head whose type mentions ⟦D¹⟧.
gD1 : MMI
gD1 = mmi 2 (GB.op ((D1f ∷ []) GB.▸ o0) ∷ GB.op ((o0 ∷ []) GB.▸ o1) ∷ [])
            (GB.comp (GB.var 1) (GB.var 0 ∷ []))

-- Context: A B : ⋆, g : ⟦D¹⟧ → A, f : A → B.
ΓD1 : Ctx
ΓD1 = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ μD1 a ▸ arr ⋆ a b

shape-head : tyOf ΓD1 (CC.mmcApp gD1 (⟨⟩ ,ₛ a ,ₛ b ,ₛ v 2 ,ₛ v 3)) ≡ just (arr ⋆ μD1 b)
shape-head = refl

shape-head-wf : wellTyped ΓD1 (CC.mmcApp gD1 (⟨⟩ ,ₛ a ,ₛ b ,ₛ v 2 ,ₛ v 3)) ≡ true
shape-head-wf = refl

-- The generator η_x : ⊤ → ⟦D¹⟧ composed with g is a point of A.
ηx : Tm
ηx = bnd (ini η) 1 (ΔΓ D1) ⟨⟩

ηx-type : tyOf ε ηx ≡ just (arr ⋆ one μD1)
ηx-type = refl

-- (x ; g for x : ( ▸ ⟦D¹⟧), g : ⟦D¹⟧ → A, on the support (A; x, g).)
xg : MMI
xg = mmi 1 (Pt D1f ∷ GB.op ((D1f ∷ []) GB.▸ o0) ∷ []) (GB.comp (GB.var 1) (GB.var 0 ∷ []))

ΓD1′ : Ctx
ΓD1′ = ε ▸ ⋆ ▸ arr ⋆ μD1 a

shape-point : wellTyped ΓD1′ (CC.mmcApp xg (⟨⟩ ,ₛ a ,ₛ ηx ,ₛ v 1)) ≡ true
shape-point = refl

-- The biclosed calculus's own point pt : ( ▸ ⟦D⁰⟧) is a head of type
-- ⊤ → ⟦D⁰⟧.
ptH : MMI
ptH = mmi 0 [] GB.pt

pt-head : tyOf ε (CC.mmcApp ptH ⟨⟩) ≡ just (arr ⋆ one μD0)
pt-head = refl

-- Gray tensors with D⁰ and D¹: D⁰ ⊠ Θ is Θ on the nose; the square
-- D¹ ⊠ D¹ = D¹ ⊗ D¹ and the cylinder D¹ ⊠ D² = D¹ ⊗ D² give well-typed
-- free objects, and a head g ∘ f with g : ⟦D¹ ⊠ D¹⟧ → A is accepted.
Sq : GB.Shape
Sq = GB.disk 1 GB.⊠ GB.disk 1

unit-shape : (shpT (GB.disk 0 GB.⊠ GB.disk 1) ∷ shpT (GB.disk 1 GB.⊠ GB.disk 0) ∷ [])
           ≡ (μD1 ∷ μD1 ∷ [])
unit-shape = refl

tensor-typed : ( wellTyped ε (shpT Sq) ∷ wellTyped ε (shpT (GB.disk 1 GB.⊠ GB.disk 2))
               ∷ wellTyped ε (shpT (GB.disk 2 GB.⊠ GB.disk 1)) ∷ [])
             ≡ (true ∷ true ∷ true ∷ [])
tensor-typed = refl

gSq : MMI
gSq = mmi 2 (GB.op ((GB.rep Sq ∷ []) GB.▸ o0) ∷ GB.op ((o0 ∷ []) GB.▸ o1) ∷ [])
            (GB.comp (GB.var 1) (GB.var 0 ∷ []))

ΓSq : Ctx
ΓSq = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (shpT Sq) a ▸ arr ⋆ a b

square-head : wellTyped ΓSq (CC.mmcApp gSq (⟨⟩ ,ₛ a ,ₛ b ,ₛ v 2 ,ₛ v 3)) ≡ true
square-head = refl

-- Rejections: a shape outside shapeSh? (D² ⊠ D², named), and the retired data
-- atom ⟦Θ⟧♭ = shp Θ, are not admitted.
rejected : ( hokM (mc (mmi 1 (GB.op ((GB.rep (GB.disk 2 GB.⊠ GB.disk 2) ∷ []) GB.▸ o0) ∷ []) (GB.var 0))) 0
           ∷ hokM (mc (mmi 1 (GB.op ((GB.rep (GB.named 0) ∷ []) GB.▸ o0) ∷ []) (GB.var 0))) 0
           ∷ hokM (mc (mmi 1 (GB.op ((GB.shp (GB.disk 1) ∷ []) GB.▸ o0) ∷ []) (GB.var 0))) 0
           ∷ hokM (mc (mmi 1 (GB.op ((D1f ∷ []) GB.▸ o0) ∷ []) (GB.var 0))) 0 ∷ [])
         ≡ (false ∷ false ∷ false ∷ true ∷ [])
rejected = refl

------------------------------------------------------------------------
-- ⟦D⁰⟧ ≃ ⊤, by INIT and terminality (spec §8.1, amendment A1: S1
-- identifies ⟦D⁰⟧ with ⊤).
--
--   e  = η_1 : ⊤ → ⟦D⁰⟧        the generator
--   !  = uni^w_{ε,0}[⟦D⁰⟧] : ⟦D⁰⟧ → ⊤
--   e ; ! ⇒ id_⊤               uni^w_{ε,1} (terminality)
--   id ⇒ ! ; e                 INIT's uni_0 at the model (⟦D⁰⟧, e),
--                              between the morphisms (id, ρ) and
--                              (! ; e, θ′) from the generic model
--
-- with the composites, units, associator, whiskering and vertical
-- composition as coherences over their pasting contexts. The two
-- 2-cells are typed but carry no inv mark: that INIT's and uni's cells
-- are invertible belongs to the kernel's mark judgment (ledger S26e),
-- so this checks the data of the equivalence, not its invertibility.

open import CaTTExp.Examples using (D₀; D₁; Comp₂; Comp₃; VComp; compTy; idTy; fg-h; f-gh)
import CaTTExp.Examples as Ex

pv : Nat → P.Tm
pv = P.var

compB : Tm → Tm → Tm → Tm → Tm → Tm
compB x y f z g = coh (peCtx Comp₂) (peTy compTy) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ z ,ₛ g)

idB : Tm → Tm
idB x = coh (peCtx D₀) (peTy idTy) (⟨⟩ ,ₛ x)

-- f ; id ⇒ f and id ; f ⇒ f over D¹.
unitRTy unitLTy : P.Ty
unitRTy = P.arr (P.arr P.⋆ (pv 0) (pv 1)) (Ex.comp (pv 0) (pv 1) (pv 2) (pv 1) (Ex.id (pv 1))) (pv 2)
unitLTy = P.arr (P.arr P.⋆ (pv 0) (pv 1)) (Ex.comp (pv 0) (pv 0) (Ex.id (pv 0)) (pv 1) (pv 2)) (pv 2)

unitRB unitLB : Tm → Tm → Tm → Tm
unitRB x y f = coh (peCtx D₁) (peTy unitRTy) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f)
unitLB x y f = coh (peCtx D₁) (peTy unitLTy) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f)

-- f ; (g ; h) ⇒ (f ; g) ; h over Comp₃.
assoc⁻B : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
assoc⁻B x y f z g w h =
  coh (peCtx Comp₃) (peTy (P.arr (P.arr P.⋆ (pv 0) (pv 5)) f-gh fg-h)) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ z ,ₛ g ,ₛ w ,ₛ h)

-- Right whiskering α ; k : f ; k ⇒ g ; k for α : f ⇒ g, k : y → z.
Wh : P.Ctx
Wh = P.ctxOf (P.node (P.node (P.leaf ∷ []) ∷ P.leaf ∷ []))

whiskRB : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
whiskRB x y f g α z k =
  coh (peCtx Wh)
      (peTy (P.arr (P.arr P.⋆ (pv 0) (pv 5)) (Ex.comp (pv 0) (pv 1) (pv 2) (pv 5) (pv 6))
                                              (Ex.comp (pv 0) (pv 1) (pv 3) (pv 5) (pv 6))))
      (⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ g ,ₛ α ,ₛ z ,ₛ k)

vcompB : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
vcompB x y f g α h β =
  coh (peCtx VComp) (peTy (P.arr (P.arr P.⋆ (pv 0) (pv 1)) (pv 2) (pv 5))) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ g ,ₛ α ,ₛ h ,ₛ β)

-- The two maps.
e₀ bang₀ : Tm
e₀    = bnd (ini η) 1 (ΔΓ D0) ⟨⟩
bang₀ = bnd (lu (uniF P.ε 0)) 0 ε (⟨⟩ ,ₛ μD0)

maps-typed : (tyOf ε e₀ ∷ tyOf ε bang₀ ∷ [])
           ≡ (just (arr ⋆ one μD0) ∷ just (arr ⋆ μD0 one) ∷ [])
maps-typed = refl

-- e ; ! ⇒ id_⊤.
e! : Tm
e! = compB one μD0 e₀ one bang₀

counit : Tm
counit = bnd (lu (uniF P.ε 1)) 0 ε (⟨⟩ ,ₛ one ,ₛ e! ,ₛ idB one)

counit-type : tyOf ε counit ≡ just (arr (arr ⋆ one one) e! (idB one))
counit-type = refl

counit-wf : wellTyped ε counit ≡ true
counit-wf = refl

-- id_{⟦D⁰⟧} ⇒ ! ; e.
!e : Tm
!e = compB μD0 one bang₀ μD0 e₀

-- (id, ρ): ρ : e ; id ⇒ e.
ρ₀ : Tm
ρ₀ = unitRB one μD0 e₀

-- (! ; e, θ′): θ′ : e ; (! ; e) ⇒ (e ; !) ; e ⇒ id ; e ⇒ e.
θ′ : Tm
θ′ = vcompB one μD0 (compB one μD0 e₀ μD0 !e) (compB one one e! μD0 e₀)
       (assoc⁻B one μD0 e₀ one bang₀ μD0 e₀) e₀
       (vcompB one μD0 (compB one one e! μD0 e₀) (compB one one (idB one) μD0 e₀)
          (whiskRB one one e! (idB one) counit μD0 e₀) e₀
          (unitLB one μD0 e₀))

unit₀ : Tm
unit₀ = bnd (ini uni) 0 (ΔΓ D0) (⟨⟩ ,ₛ μD0 ,ₛ e₀ ,ₛ idB μD0 ,ₛ ρ₀ ,ₛ !e ,ₛ θ′)

unit-type : tyOf ε unit₀ ≡ just (arr (arr ⋆ μD0 μD0) (idB μD0) !e)
unit-type = refl

unit-wf : wellTyped ε unit₀ ≡ true
unit-wf = refl
