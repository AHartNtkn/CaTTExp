------------------------------------------------------------------------
-- The INIT instance of the truncation, with its filler constructor
-- (ledger S74(d); notes/trunc-definable.md §2, §4; spec §9.1, §9.3).
--
-- Since S74, `C trunc n` is the telescope (C : ⋆)^{grpd_{max(n+1,1)}},
-- fill_C : u₀ → v₀ over P_{n+2}(C), and the truncation is
--
--   ‖A‖_n := μ Δ_n(A),
--   Δ_n(A) := (X : ⋆)^{grpd_{max(n+1,1)}}, g : A → X, sq : u₀ → v₀,
--
-- with u₀, v₀ the legs of the finite lax limit P_{n+2}(X) at its two top
-- generators. At n = −1, P_1(X) = X × X and sq : π₁ ⇒ π₂ (Theorem C of
-- notes/higher-inductive.md).
--
-- The binder kernel's INIT (CaTTExp.Binder.Init) admits sources that
-- are a sort or free of the telescope. sq's source P_{n+2}(X) is
-- neither: it is a finite limit of the sort. This module extends the
-- positivity check of the one-signature kernel with INIT and the limit
-- heads (CaTTExp.Binder.OneTop) by one clause, and states Δ_n(A) in it.
--
--   (lim source) a source may be lim_Θ[γ] (the limit head of
--     CaTTExp.Binder.LimHeads) whose diagram arguments γ are each a
--     sort, free of the telescope, or the identity map on a sort.
--
-- That is spec §9.3's "in sources, any accessible covariant operation"
-- for finite limits of the sorts with identity or X-free arrows, the
-- case the native checker also admits (checker/README.md, "BREP, Φ = X").
-- Everything else is OneTop's side condition unchanged.
--
-- Scope (honest gates). The model-morphism components (Init's
-- cylinders, CaTTExp.Binder.Cyl) are defined on variables and
-- coherences; the cylinder of a limit leg needs the action of P_m on a
-- model morphism (lim's functoriality, a `uni` term), which Cyl does not
-- build. So, when an entry has a limit source:
--   * μ, η_y and rec are stated (their types need only substitution);
--   * rec_y is stated only at entries before the first such entry;
--   * uni and uni_y are not stated (rejected by the side condition).
-- These rejections already follow from Init's own `sel` (its `okBelow`
-- uses CylOK.goodTy, which refuses any binder term touching the
-- telescope, as every limit source with a sort argument does). `gate`
-- states them explicitly, so that they do not depend on that detail of
-- goodTy; the tests recY-sq and uni-gated would pass without it.
-- The binder laws (stability of the side condition under substitution,
-- CaTTExp.Binder.InitLawsGen) are not re-proved for the new clause.
--
-- Checked below by `refl` with the certified checker (CheckWith at
-- plain CaTT's side condition and the variable-mark judgment):
--   * n = −1: Δ₋₁(A) = (X : ⋆)^{grpd₁}, g : A → X, sq : π₁ ⇒ π₂ over
--     X × X is accepted; ‖A‖₋₁ : ⋆; the generic constructor η_sq has
--     type π₁[‖A‖,‖A‖] ⇒ π₂[‖A‖,‖A‖]; rec into a model (B grpd₁, b, s)
--     has type ‖A‖₋₁ → B; rec_y at g is stated, at sq and uni rejected;
--     a model whose carrier lacks the grpd mark is rejected by the mark
--     premise;
--   * n = 0: P_2(X), the limit of the constant diagram over ∂D²
--     (objects x, y, arrows f, g ↦ id_X); Δ₀(A) with sq : λ_f ⇛ λ_g, a
--     3-cell over P_2(X), X grpd₁, is accepted, and η_sq and rec are
--     typed;
--   * negative: without the new clause (OneTop's side condition) both
--     telescopes are rejected; a lim source with an argument that is a
--     non-identity map of the sort is rejected.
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
open import CaTTExp.Binder.OneTop using (OTF; ini; lu; _==O_; ==O-sound; topB?; noTop; hornShape; module IC; module UC)
  renaming (side to sideOT; args to argsOT; res to resOT)
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)

module CaTTExp.Binder.TruncInit where

open Syn P.K OTF
open Cl P.K OTF

------------------------------------------------------------------------
-- The new clause.

-- The pasting context of the identity on an object, and the identity.
PC0 : Ctx
PC0 = ε ▸ ⋆

isIdOn : Nat → Tm → Bool
isIdOn m (coh (ε ▸[ [] ] ⋆) (arr ⋆ (var zero) (var zero)) (⟨⟩ ,ₛ s)) = IC.isSort m s
isIdOn m _ = false

argOK : Nat → Tm → Bool
argOK m t = IC.isSort m t ∨ (not (IC.mTm 0 t) ∨ isIdOn m t)

allArgs : Nat → Sub → Bool
allArgs m ⟨⟩       = true
allArgs m (σ ,ₛ t) = allArgs m σ ∧ argOK m t

-- lim_Θ[γ] with every argument of γ a sort, X-free, or an identity on
-- a sort.
limSrc : Nat → Tm → Bool
limSrc m (bnd (lu (base (limF Θ))) zero ε σ) = allArgs m σ
limSrc m _ = false

srcOK′ : Nat → Tm → Bool
srcOK′ m S = IC.srcOK m S ∨ limSrc m S

okBase′ : Nat → Maybe (Tm × Tm) → Bool
okBase′ m nothing        = false
okBase′ m (just (S , T₀)) = srcOK′ m S ∧ IC.tgtOK m T₀

entryOK′ : Nat → Ty → Bool
entryOK′ m A = okBase′ m (IC.base A)

-- An operation marked inv needs a source satisfying the target
-- condition (kernel-soundness.md §34.5; Init's `invOK`): ⊤ or a sort
-- over no base, or here also a limit source whose arguments are each
-- such, or the identity on such a sort (a finite limit of sorts; no
-- X-free object other than ⊤). The target is ⊤ or a sort over no base.
-- Cells and sort marks over bases: as in Init (`invSrc`, `hdrOK`).
isIdFree : Nat → Ctx → Tm → Bool
isIdFree m Δ (coh (ε ▸[ [] ] ⋆) (arr ⋆ (var zero) (var zero)) (⟨⟩ ,ₛ s)) = IC.freeSort m Δ (IC.srt m s)
isIdFree m Δ _ = false

argInv : Nat → Ctx → Tm → Bool
argInv m Δ t = IC.invEnd m Δ t ∨ isIdFree m Δ t

allArgsInv : Nat → Ctx → Sub → Bool
allArgsInv m Δ ⟨⟩       = true
allArgsInv m Δ (σ ,ₛ t) = allArgsInv m Δ σ ∧ argInv m Δ t

limInvSrc : Nat → Ctx → Tm → Bool
limInvSrc m Δ (bnd (lu (base (limF Θ))) zero ε σ) = allArgsInv m Δ σ
limInvSrc m Δ _ = false

invSrc′ : Nat → Ctx → Ty → Bool
invSrc′ m Δ (arr ⋆ S T₀) = (IC.invEnd m Δ S ∨ limInvSrc m Δ S) ∧ IC.invEnd m Δ T₀
invSrc′ m Δ A            = IC.invSrc m Δ A

invOK′ : Nat → Ctx → List Mark → Ty → Bool
invOK′ m Δ ms A = not (IC.hasInv ms) ∨ invSrc′ m Δ A

posFrom′ : Nat → Ctx → Bool
posFrom′ m ε             = true
posFrom′ m (Δ ▸[ ms ] A) = posFrom′ m Δ ∧ IC.marksOKAt m (len Δ) ms ∧ (invOK′ m Δ ms A ∧ IC.hdrOK m Δ A) ∧ ((len Δ <ℕ m) ∨ entryOK′ m A)

positive′ : Ctx → Bool
positive′ Δ = ((0 <ℕ IC.sorts Δ) ∧ posFrom′ (IC.sorts Δ) Δ) ∧ IC.basedOK Δ

-- Does an entry with index < k have a limit source?
limEntry : Nat → Ty → Bool
limEntry m A with IC.base A
... | nothing      = false
... | just (S , _) = limSrc m S

limBelow : Nat → Ctx → Bool
limBelow k ε = false
limBelow k (Δ ▸[ _ ] A) = limBelow k Δ ∨ ((len Δ <ℕ k) ∧ limEntry (IC.sorts (Δ ▸ A)) A)

-- The gates: no cylinder at or below a limit-sourced entry.
gate : Former → Nat → Ctx → Bool
gate μ    y Δ = true
gate η    y Δ = true
gate rec  y Δ = true
gate recY y Δ = not (limBelow (suc y) Δ)
gate uni  y Δ = not (limBelow (len Δ) Δ)
gate uniY y Δ = not (limBelow (len Δ) Δ)

side : OTF → Nat → Ctx → Bool
side (ini b) y Δ = (positive′ Δ ∧ IC.sel b y Δ) ∧ gate b y Δ
side (lu h)  y Δ = sideOT (lu h) y Δ

truncBinders : Binders P.K
truncBinders = record
  { B = OTF ; _==B_ = _==O_ ; ==B-sound = ==O-sound
  ; bside = side ; bargs = argsOT ; bres = resOT }

𝕊 : Signature
𝕊 = extend P.∅ truncBinders

------------------------------------------------------------------------
-- Checks.

open import CaTTExp.Binder.Typing 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = infer Γ t >>= λ r → just (fst r)

one : Tm
one = bnd (lu (base (limF P.ε))) 0 ε ⟨⟩

X : Tm
X = bvar 0 0

-- P_1(Z) = Z × Z: the limit over the discrete diagram on two objects.
two : P.Ctx
two = P.ε P.▸ P.⋆ P.▸ P.⋆

prod : Tm → Tm → Tm
prod a b = bnd (lu (base (limF two))) 0 ε (⟨⟩ ,ₛ a ,ₛ b)

leg : Nat → Tm → Tm → Tm
leg j a b = bnd (lu (base (legF two))) j ε (⟨⟩ ,ₛ a ,ₛ b)

-- In context A : ⋆ (var 0), the telescope Δ₋₁(A), entries bvar 0 0 (X),
-- bvar 0 1 (g), bvar 0 2 (sq).
Δm1 : Ctx
Δm1 = ε ▸[ mgrpd 1 ∷ [] ] ⋆
        ▸ arr ⋆ (var 0) X
        ▸ arr (arr ⋆ (prod X X) X) (leg 0 X X) (leg 1 X X)

ΓA : Ctx
ΓA = ε ▸ ⋆

side-m1 : side (ini μ) 0 Δm1 ≡ true
side-m1 = refl

-- without the new clause (OneTop's side condition) it is rejected
side-m1-OT : sideOT (ini μ) 0 Δm1 ≡ false
side-m1-OT = refl

squash : Tm
squash = bnd (ini μ) 0 Δm1 ⟨⟩

squash-form : tyOf ΓA squash ≡ just ⋆
squash-form = refl

-- the generic constructors
g-gen : tyOf ΓA (bnd (ini η) 1 Δm1 ⟨⟩) ≡ just (arr ⋆ (var 0) squash)
g-gen = refl

sq-gen : tyOf ΓA (bnd (ini η) 2 Δm1 ⟨⟩)
       ≡ just (arr (arr ⋆ (prod squash squash) squash) (leg 0 squash squash) (leg 1 squash squash))
sq-gen = refl

-- A model: B grpd₁, b : A → B, s : π₁ ⇒ π₂ over B × B (in context
-- A, B, b, s = var 0 … var 3).
Γmod : Ctx
Γmod = ε ▸ ⋆ ▸[ mgrpd 1 ∷ [] ] ⋆ ▸ arr ⋆ (var 0) (var 1)
         ▸ arr (arr ⋆ (prod (var 1) (var 1)) (var 1)) (leg 0 (var 1) (var 1)) (leg 1 (var 1) (var 1))

recm1 : tyOf Γmod (bnd (ini rec) 0 Δm1 (⟨⟩ ,ₛ var 1 ,ₛ var 2 ,ₛ var 3))
      ≡ just (arr ⋆ squash (var 1))
recm1 = refl

-- rec_y at g (before the limit-sourced entry) is stated; at sq it is not
recY-g : side (ini recY) 1 Δm1 ≡ true
recY-g = refl

recY-sq : side (ini recY) 2 Δm1 ≡ false
recY-sq = refl

uni-gated : side (ini uni) 0 Δm1 ≡ false
uni-gated = refl

-- the mark premise: a carrier without grpd₁ is not a model
Γbad : Ctx
Γbad = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)
         ▸ arr (arr ⋆ (prod (var 1) (var 1)) (var 1)) (leg 0 (var 1) (var 1)) (leg 1 (var 1) (var 1))

rec-unmarked : tyOf Γbad (bnd (ini rec) 0 Δm1 (⟨⟩ ,ₛ var 1 ,ₛ var 2 ,ₛ var 3)) ≡ nothing
rec-unmarked = refl

------------------------------------------------------------------------
-- n = 0: P_2(Z), the lax limit of the constant diagram over ∂D²
-- (objects x, y; arrows f, g : x → y, both sent to id_Z).

dD2 : P.Ctx
dD2 = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (P.var 0) (P.var 1) P.▸ P.arr P.⋆ (P.var 0) (P.var 1)

idOn : Tm → Tm
idOn z = coh PC0 (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ z)

P2 : Tm → Tm
P2 z = bnd (lu (base (limF dD2))) 0 ε (⟨⟩ ,ₛ z ,ₛ z ,ₛ idOn z ,ₛ idOn z)

leg2 : Nat → Tm → Tm
leg2 j z = bnd (lu (base (legF dD2))) j ε (⟨⟩ ,ₛ z ,ₛ z ,ₛ idOn z ,ₛ idOn z)

P2-type : tyOf (ε ▸ ⋆) (P2 (var 0)) ≡ just ⋆
P2-type = refl

-- the type of the cone cell at f: the universal pair's legs u₀, v₀
-- (computed by the checker, not written by hand)
u0Ty : Maybe Ty
u0Ty = tyOf (ε ▸ ⋆) (leg2 2 (var 0))

v0-parallel : tyOf (ε ▸ ⋆) (leg2 3 (var 0)) ≡ u0Ty
v0-parallel = refl

-- its value: λ_f : λ_y ⇒ λ_x ; id_Z (the cone cell of ConeT, c_y ⇒ c_x ; θf)
legTy2 : Tm → Ty
legTy2 z = arr (arr ⋆ (P2 z) z) (leg2 1 z) (IC.cmp (P2 z) z z (leg2 0 z) (idOn z))

u0-value : u0Ty ≡ just (legTy2 (var 0))
u0-value = refl

-- Δ₀(A) = (X : ⋆)^{grpd₁}, g : A → X, sq : λ_f ⇛ λ_g, a 3-cell over P_2(X)
Δ0 : Ctx
Δ0 = ε ▸[ mgrpd 1 ∷ [] ] ⋆
       ▸ arr ⋆ (var 0) X
       ▸ arr (legTy2 X) (leg2 2 X) (leg2 3 X)

side-0 : side (ini μ) 0 Δ0 ≡ true
side-0 = refl

side-0-OT : sideOT (ini μ) 0 Δ0 ≡ false
side-0-OT = refl

trunc0 : Tm
trunc0 = bnd (ini μ) 0 Δ0 ⟨⟩

trunc0-form : tyOf ΓA trunc0 ≡ just ⋆
trunc0-form = refl

sq0-gen : tyOf ΓA (bnd (ini η) 2 Δ0 ⟨⟩) ≡ just (arr (legTy2 trunc0) (leg2 2 trunc0) (leg2 3 trunc0))
sq0-gen = refl

Γmod0 : Ctx
Γmod0 = ε ▸ ⋆ ▸[ mgrpd 1 ∷ [] ] ⋆ ▸ arr ⋆ (var 0) (var 1)
          ▸ arr (legTy2 (var 1)) (leg2 2 (var 1)) (leg2 3 (var 1))

rec0 : tyOf Γmod0 (bnd (ini rec) 0 Δ0 (⟨⟩ ,ₛ var 1 ,ₛ var 2 ,ₛ var 3)) ≡ just (arr ⋆ trunc0 (var 1))
rec0 = refl

------------------------------------------------------------------------
-- Negative: a lim source whose argument is a non-identity map of the
-- sort (here g's own variable, an operation of the telescope) is not
-- admitted by the clause.

Δbad : Ctx
Δbad = ε ▸ ⋆ ▸ arr ⋆ X X
         ▸ arr ⋆ (bnd (lu (base (limF dD2))) 0 ε (⟨⟩ ,ₛ X ,ₛ X ,ₛ bvar 0 1 ,ₛ idOn X)) X

side-bad : side (ini μ) 0 Δbad ≡ false
side-bad = refl
