------------------------------------------------------------------------
-- (c″) first step (ledger S79; notes/catt-aesthetic-audit.md §3.7):
-- closed BrepCoh, and the inverse laws of the comparison translation's
-- leg and cone clauses as closed law formers.
--
-- The comparison translation (CaTTExp.Binder.LiftCmpTm) builds closed
-- BREP terms (Lift.liftSig over BrepExamples.𝕊). BrepCoh extends
-- Brep's interface (its formers are `old b`) with, among others, the
-- inverse laws lawL : t⁻ ; t ⇒ id, lawR : t ; t⁻ ⇒ id of every pair
-- (β, β⁻), (η, η⁻), (cone, cone⁻). Closed BrepCoh is Lift.liftSig over
-- BrepCohExamples.𝕊 (its laws by `liftSig-laws`, for every signature).
--
--  * `eTm`: closed BREP embeds into closed BrepCoh (b ↦ old b,
--    everything else unchanged). Checked: the translation's cells of
--    LiftCmpTmExamples 1 (κᵃ) and 4 (the cone clause) are still typed,
--    with the embedded types.
--  * The law of a closed pair occurrence at a declared-target index.
--    The translation's cells carry declared targets (the ∀'s and Λ's
--    they are about), so the law must declare them too: its result
--    type t⁻ ; t ⇒ id mentions t and t⁻, and each closed occurrence in
--    it is declared, in the order `lift` meets them (`occsTy`: depth
--    0, left to right, an occurrence before its own arguments). With
--    that list as targets, the closed law has exactly the intended
--    type, built from the translation's cell and its reverse (each
--    checked to have the reversed type).
--  * Checked: the leg clause (legs of the two forced closures U₁, U₂
--    at one model over Γg, cell β⁻_φ, LiftCmpTmExamples 3) with its
--    reverse β_φ, both laws; and the cone clause (LiftCmpTmExamples 4)
--    with its reverse cone⁻, both laws.
--
-- Not covered here (the rest of (c″)): laws of the ∀-clause cells and
-- of θ (η⁻ ∗ Λ(α) ∗ η: the direct route needs Λ on cells to respect
-- composition and identities up to a cell, which no Brep or BrepCoh
-- former states; derivability not yet checked), laws of
-- the coh clause (CaTTExp.Binder.CylInv gives them from the laws of
-- the touched arguments; not connected to the translation here), and
-- inv marks.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
  using (CF; old; law; lawL; lawR; LawSide; Pair; pBeta; pCone)
import CaTTExp.Binder.BrepExamples as BE
import CaTTExp.Binder.BrepCohExamples as CE
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.LiftExamples using (module O; module C)
import CaTTExp.Binder.Lift as Lift
import CaTTExp.Binder.LiftForallCmp as FC
import CaTTExp.Binder.LiftNestedRepair as NR
import CaTTExp.Binder.LiftClauseAssembly as CA
import CaTTExp.Binder.LiftCmpTm as LT
import CaTTExp.Binder.LiftCmpTmExamples as X
open import CaTTExp.Binder.Des using (module DesConstruction)

module CaTTExp.Binder.LiftCmpLaws where

module LB = Lift BE.𝕊
module LC = Lift CE.𝕊
open LB using (fromMaybe)
open import CaTTExp.Binder.LiftClose BE.𝕊 using (closeCtx; vars)

-- Closed BrepCoh and its certified checker.
module D where
  open Signature LC.liftSig public
  open import CaTTExp.Binder.Typing LC.liftSig public using (cattSide)
  open import CaTTExp.Binder.CheckWith LC.liftSig cattSide varMark public using (infer)

  tyOf : Ctx → Tm → Maybe Ty
  tyOf Γ t = infer Γ t >>= λ r → just (fst r)

------------------------------------------------------------------------
-- The embedding.

eK : BE.NK → CE.NK
eK BE.⊤c = CE.⊤c

mutual
  eTy : C.Ty → D.Ty
  eTy C.⋆           = D.⋆
  eTy (C.arr A t u) = D.arr (eTy A) (eTm t) (eTm u)

  eTm : C.Tm → D.Tm
  eTm (C.var i)               = D.var i
  eTm (C.bvar d i)            = D.bvar d i
  eTm (C.coh Θ A σ)           = D.coh (eCtx Θ) (eTy A) (eSub σ)
  eTm (C.cst k)               = D.cst (eK k)
  eTm (C.bnd (b , p , m) y Δ σ) = D.bnd (old b , p , m) y (eCtx Δ) (eSub σ)

  eCtx : C.Ctx → D.Ctx
  eCtx C.ε             = D.ε
  eCtx (Γ C.▸[ ms ] A) = eCtx Γ D.▸[ ms ] eTy A

  eSub : C.Sub → D.Sub
  eSub C.⟨⟩       = D.⟨⟩
  eSub (σ C.,ₛ t) = eSub σ D.,ₛ eTm t

-- Swap an occurrence's former (for the law formers, which closed BREP
-- does not have). A non-occurrence is returned unchanged (not used).
setB : CF → D.Tm → D.Tm
setB b (D.bnd (_ , p , m) y Δ σ) = D.bnd (b , p , m) y Δ σ
setB _ t                         = t

eqTy : Maybe D.Ty → D.Ty → Bool
eqTy (just A) B = A D.==Ty B
eqTy nothing  _ = false

------------------------------------------------------------------------
-- Conservativity on the translation's cells.

_ : eqTy (D.tyOf (eCtx X.T1.Γᶜ) (eTm CA.κᵃ)) (eTy (fromMaybe C.⋆ (C.tyOf X.T1.Γᶜ CA.κᵃ)))
  ∷ is-just (C.tyOf X.T1.Γᶜ CA.κᵃ)
  ∷ eqTy (D.tyOf (eCtx X.T2.Γᶜ) (eTm X.coneH)) (eTy (fromMaybe C.⋆ (C.tyOf X.T2.Γᶜ X.coneH)))
  ∷ is-just (C.tyOf X.T2.Γᶜ X.coneH) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- Closed occurrences of a closed type, in the order `lift` meets them
-- (an occurrence before its own, non-parameter, arguments).

mutual
  occsTy : C.Ty → List C.Tm
  occsTy C.⋆           = []
  occsTy (C.arr A t u) = occsTy A ++ (occsTm t ++ occsTm u)

  occsTm : C.Tm → List C.Tm
  occsTm (C.coh _ _ σ)               = occsSub 0 σ
  occsTm (C.bnd (b , p , m) y Δ σ)   = C.bnd (b , p , m) y Δ σ ∷ occsSub p σ
  occsTm _                           = []

  -- The entries of σ from position p on.
  occsSub : Nat → C.Sub → List C.Tm
  occsSub p C.⟨⟩       = []
  occsSub p (σ C.,ₛ t) = occsSub p σ ++ (if C.lenₛ σ <ℕ p then [] else occsTm t)

------------------------------------------------------------------------
-- The vertical composite and identity of (DES), in closed BREP syntax.

open DesConstruction BE.NK LB.BL (λ _ → (brep kAll pt , 0 , 0)) using (comp; idc)

-- The intended law types for a pair occurrence t : u → v (t⁻ : v → u),
-- 1-cells u, v : a → b. Only for pairs of 2-cells (k = 1, boundary
-- (a, b)); BrepCoh's law type is general in the dimension.
module Laws (Γᶜ : C.Ctx) (t t⁻ : C.Tm) where

  Tt : C.Ty
  Tt = fromMaybe C.⋆ (C.tyOf Γᶜ t)

  a b u v : C.Tm
  a = go Tt
    where
    go : C.Ty → C.Tm
    go (C.arr (C.arr _ x _) _ _) = x
    go _                         = C.var 0
  b = go Tt
    where
    go : C.Ty → C.Tm
    go (C.arr (C.arr _ _ y) _ _) = y
    go _                         = C.var 0
  u = go Tt
    where
    go : C.Ty → C.Tm
    go (C.arr _ x _) = x
    go _             = C.var 0
  v = go Tt
    where
    go : C.Ty → C.Tm
    go (C.arr _ _ y) = y
    go _             = C.var 0

  bd : C.Sub
  bd = C.⟨⟩ C.,ₛ a C.,ₛ b

  Aab : C.Ty
  Aab = C.arr C.⋆ a b

  RL RR : C.Ty
  RL = C.arr (C.arr Aab v v) (comp 1 bd v u t⁻ v t) (idc 1 bd v)
  RR = C.arr (C.arr Aab u u) (comp 1 bd u v t u t⁻) (idc 1 bd u)

  RoL : LawSide → C.Ty
  RoL lawL = RL
  RoL lawR = RR

------------------------------------------------------------------------
-- The leg clause: legs of the two forced closures U₁, U₂ at the model
-- (X, id_X) over Γg. The translation's cell is β⁻_φ; its reverse is
-- β_φ (same telescope, model and targets, in β's order).

module Leg where
  module K = FC.Cmp NR.Γg NR.K.U₁ NR.K.U₂

  σ : C.Sub
  σ = C.⟨⟩ C.,ₛ C.var 2 C.,ₛ NR.K.idX

  b bI : C.Tm
  b  = K.βOf  NR.K.U₁ NR.K.U₂ σ
  bI = K.βOfI NR.K.U₁ NR.K.U₂ σ

  module L = Laws K.Γᶜ b bI

  -- The law at index P ⧺ (its declared targets) ⧺ β's telescope.
  lawOcc : LawSide → D.Tm
  lawOcc s = setB (law s pBeta pt)
    (eTm (C.bnd (brep kBeta pt , K.n , K.lenL ts) 0
                (K.Pᶜ C.⧺ K.tgtsE ts C.⧺ K.lamTel NR.K.U₁ (K.n + K.lenL ts))
                (vars K.n C.++ₛ σ)))
    where
    ts : List C.Tm
    ts = occsTy (L.RoL s)

  -- The same law with no declared targets: typed, but at a type other
  -- than RL (its occurrences are closed again by `lift`; only the
  -- inequality is checked), so it is not the law of the translation's
  -- cells.
  lawOcc₀ : LawSide → D.Tm
  lawOcc₀ s = setB (law s pBeta pt)
    (eTm (C.bnd (brep kBeta pt , K.n , 0) 0 (K.Pᶜ C.⧺ K.lamTel NR.K.U₁ K.n) (vars K.n C.++ₛ σ)))

Γgᶜ : D.Ctx
Γgᶜ = eCtx Leg.K.Γᶜ

_ : (Leg.bI C.==Tm X.cellOf (X.T1.cmpTm NR.K.π₁ NR.K.π₂))
  ∷ is-just (C.tyOf Leg.K.Γᶜ Leg.b)
  ∷ eqTy (D.tyOf Γgᶜ (eTm Leg.bI)) (eTy (C.arr Leg.L.Aab Leg.L.v Leg.L.u))
  ∷ eqTy (D.tyOf Γgᶜ (Leg.lawOcc lawL)) (eTy Leg.L.RL)
  ∷ eqTy (D.tyOf Γgᶜ (Leg.lawOcc lawR)) (eTy Leg.L.RR)
  ∷ is-just (D.tyOf Γgᶜ (Leg.lawOcc₀ lawL))
  ∷ eqTy (D.tyOf Γgᶜ (Leg.lawOcc₀ lawL)) (eTy Leg.L.RL) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- The cone clause (LiftCmpTmExamples 4): cone and cone⁻ at the same
-- arguments, and their laws. The cone's output legs are closed again
-- (no declared targets), so the laws need none either.

module Cone where
  swapK : Kind → C.Tm → C.Tm
  swapK k (C.bnd (brep _ φ′ , p , m) y Δ σ) = C.bnd (brep k φ′ , p , m) y Δ σ
  swapK k t                                 = t

  c cI : C.Tm
  c  = X.coneH
  cI = swapK kConeI X.coneH

  module L = Laws X.T2.Γᶜ c cI

  lawOcc : LawSide → D.Tm
  lawOcc s = setB (law s pCone pt) (eTm c)

ΓAᶜ : D.Ctx
ΓAᶜ = eCtx X.T2.Γᶜ

_ : is-just (C.tyOf X.T2.Γᶜ Cone.cI)
  ∷ eqTy (D.tyOf ΓAᶜ (eTm Cone.cI)) (eTy (C.arr Cone.L.Aab Cone.L.v Cone.L.u))
  ∷ eqTy (D.tyOf ΓAᶜ (Cone.lawOcc lawL)) (eTy Cone.L.RL)
  ∷ eqTy (D.tyOf ΓAᶜ (Cone.lawOcc lawR)) (eTy Cone.L.RR) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- The law types are not degenerate: the two 1-cells differ, and the
-- leg law declares targets.
_ : (Leg.L.u C.==Tm Leg.L.v) ∷ (Cone.L.u C.==Tm Cone.L.v)
  ∷ (0 <ℕ Leg.K.lenL (occsTy Leg.L.RL)) ∷ []
    ≡ false ∷ false ∷ true ∷ []
_ = refl
