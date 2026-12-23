{-# OPTIONS --erasure #-}
------------------------------------------------------------------------
-- The 2-cell β/η example (ledger S79; notes/conjectures/closed-binder-
-- translation-verification.md §1, §5, §9) under closed binders with
-- positional outputs and checked declarations (`Binder/LiftPD`). The terms and the checks are
-- those of `Binder/LiftBExamples` (stored-subterm outputs, `LiftB`),
-- with the checker (CheckWith, as there) over `liftSigD`; the verdicts
-- are the same. The guard inside `liftSigD` runs CheckErased.
--
-- The closed term is the one of LiftBetaCellObs.Patch: minimal closure
-- with the stored body's declared type set to the body's actual closed
-- type R (erasure unchanged). Checked (refl, ok₁ … ok₆; no declarations, so the guard does not fire
-- and these are `LiftP`'s verdicts):
--  * Λ_Δ(d), the 3-cell β^Δ on the 2-cell body d, and id on it are
--    accepted; T's two faces are typed and meet (same 1-cell ends);
--    the control c₀ = x ; y also passes;
--  * η and η⁻ on the 2-cell Λ_Δ(d) (index repaired the same way), and
--    id on each, are accepted; under `Lift` they are rejected; the
--    control passes under both;
--  * the plain minimal closure of T is still rejected (its stored index
--    is ill-typed).
-- The other closed examples under `LiftP`: `Binder/LiftPChecks`.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Binder.BrepExamples as BE
open import CaTTExp.Binder.LiftExamples using (module O; module C; ΓA)
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.LiftClose BE.𝕊 using (closeIn; closeCtx)
open import CaTTExp.Binder.LiftBetaCellObs hiding (checks; checks-ok)
import CaTTExp.Binder.LiftPD as LiftPD
import CaTTExp.Binder.LiftP as LiftP
module CaTTExp.Binder.LiftPDExamples where

module LDT = LiftPD.Tower BE.𝕊 (Signature.varMark (LiftP.liftSigP BE.𝕊))

module CB where
  open Signature (LDT.liftSigD) public
  open import CaTTExp.Binder.Typing (LDT.liftSigD) public using (cattSide)
  open import CaTTExp.Binder.CheckWith (LDT.liftSigD) cattSide varMark public using (infer)
  tyOf : Ctx → Tm → Maybe Ty
  tyOf Γ t = infer Γ t >>= λ r → just (fst r)

module ICB = Id (LDT.liftSigD)

probe : O.Tm → O.Tm → List Bool
probe c b = is-just (CB.tyOf Γᶜ (Patch.lamᶜ c b)) ∷ is-just ty ∷ is-just idT ∷ []
  where
  Γᶜ = closeCtx ΓA
  t = Patch.Tᶜ c b
  ty = CB.tyOf Γᶜ t
  idT = ty >>= λ B → CB.tyOf Γᶜ (ICB.idOn B t)

faces : O.Tm → O.Tm → List Bool
faces c b = go (CB.tyOf Γᶜ (Patch.Tᶜ c b))
  where
  Γᶜ = closeCtx ΓA
  tg : Maybe CB.Ty → Maybe CB.Tm
  tg (just (CB.arr _ _ u)) = just u
  tg _ = nothing
  sr : Maybe CB.Ty → Maybe CB.Tm
  sr (just (CB.arr _ s _)) = just s
  sr _ = nothing
  eq : Maybe CB.Tm → Maybe CB.Tm → Bool
  eq (just x) (just y) = x CB.==Tm y
  eq _ _ = false
  go : Maybe CB.Ty → List Bool
  go (just (CB.arr B s t)) = is-just (CB.tyOf Γᶜ s) ∷ is-just (CB.tyOf Γᶜ t)
    ∷ eq (tg (CB.tyOf Γᶜ s)) (tg (CB.tyOf Γᶜ t)) ∷ eq (sr (CB.tyOf Γᶜ s)) (sr (CB.tyOf Γᶜ t)) ∷ []
  go _ = []

------------------------------------------------------------------------
-- η and η⁻ on the 2-cell γ := Λ_Δ(d) : Λ_Δ a ⇒ Λ_Δ b (into ∀_Δ).
open import CaTTExp.Binder.Brep using (brep; kEta; kEtaI; kLam; pt)
module EtaCell (c b : O.Tm) where
  open Patch c b using (lamᶜ; vb)
  Γᶜ = closeCtx ΓA
  γO : O.Tm
  γO = O.bnd (brep kLam pt) 0 (Open.TelO c b) O.⟨⟩
  BγO : Maybe O.Ty
  BγO = O.tyOf ΓA γO
  ty! : Maybe O.Ty → O.Ty
  ty! (just B) = B
  ty! nothing = O.⋆
  TelE : O.Ctx
  TelE = Open.Tθ (O.var 0) O.▸ O.arr O.⋆ (O.var 0) (O.var 0) O.▸ O.arr (ty! BγO) γO γO
  ηO ηIO : O.Tm
  ηO  = O.bnd (brep kEta pt) 0 TelE O.⟨⟩
  ηIO = O.bnd (brep kEtaI pt) 0 TelE O.⟨⟩
  Bᶜ : Maybe CB.Ty
  Bᶜ = CB.tyOf Γᶜ lamᶜ
  vbY : CB.Ty → CB.Ty
  vbY CB.⋆ = CB.⋆
  vbY (CB.arr B s t) = CB.arr (vbY B) (vb s) (vb t)
  patch : CB.Ctx → CB.Ctx
  patch (Δ CB.▸[ ms ] CB.arr _ _ _) with Bᶜ
  ... | just B = Δ CB.▸[ ms ] CB.arr (vbY B) (vb lamᶜ) (vb lamᶜ)
  ... | nothing = Δ
  patch Δ = Δ
  re : CB.Tm → CB.Tm
  re (CB.bnd f y Δ σ) = CB.bnd f y (patch Δ) σ
  re t = t
  ηᶜ ηIᶜ : CB.Tm
  ηᶜ  = re (closeIn ΓA ηO)
  ηIᶜ = re (closeIn ΓA ηIO)
  okB okC : CB.Tm → List Bool
  okB t = is-just (CB.tyOf Γᶜ t) ∷ is-just (CB.tyOf Γᶜ t >>= λ B → CB.tyOf Γᶜ (ICB.idOn B t)) ∷ []
  okC t = is-just (C.tyOf Γᶜ t) ∷ is-just (C.tyOf Γᶜ t >>= λ B → C.tyOf Γᶜ (IC.idOn B t)) ∷ []
  probeE : List Bool
  probeE = is-just BγO ∷ is-just (O.tyOf ΓA ηO) ∷ is-just (O.tyOf ΓA ηIO) ∷ is-just Bᶜ
    ∷ okB ηᶜ ++ okB ηIᶜ ++ okC ηᶜ ++ okC ηIᶜ

checks : List Bool
checks = probe Open.cN Open.bN ++ probe Open.c0 Open.b0 ++ faces Open.cN Open.bN
  ++ (is-just (CB.tyOf (closeCtx ΓA) (closeIn ΓA (Open.T3 Open.cN Open.bN))) ∷ [])
  ++ EtaCell.probeE Open.cN Open.bN ++ EtaCell.probeE Open.c0 Open.b0


-- The same 35 verdicts as `LiftBExamples.checks-ok`, checked in parts
-- (one refl over the whole list exhausts the heap under the guard).
T₃ : List Bool
T₃ = true ∷ true ∷ true ∷ []

ok₁ : probe Open.cN Open.bN ≡ T₃
ok₁ = refl
ok₂ : probe Open.c0 Open.b0 ≡ T₃
ok₂ = refl
ok₃ : faces Open.cN Open.bN ≡ true ∷ true ∷ true ∷ true ∷ []
ok₃ = refl
ok₄ : is-just (CB.tyOf (closeCtx ΓA) (closeIn ΓA (Open.T3 Open.cN Open.bN))) ≡ false
ok₄ = refl
ok₅ : EtaCell.probeE Open.cN Open.bN ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []
ok₅ = refl
ok₆ : EtaCell.probeE Open.c0 Open.b0 ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
ok₆ = refl
