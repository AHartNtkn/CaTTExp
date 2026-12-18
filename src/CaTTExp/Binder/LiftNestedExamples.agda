------------------------------------------------------------------------
-- Nested binders whose telescopes mention the enclosing former's own
-- entries or arguments (ledger S79 (e), notes/catt-aesthetic-audit.md
-- §3.4.1). Every statement is `refl`.
--
-- The instance, over ΓA = (A : ⋆). Take S := ∀(X, x : A → X). X and,
-- over the generic model (X, x) of S, the ∀ that mentions X:
--   U_X := ∀(Y, y : X → Y). Y,
--   g   := Λ_{U_X}(x ; y) : A → U_X       (body over U_X's model (Y, y)),
--   c   := g ; π^{U_X}_{(X, id_X)} : A → X.
-- Then Λ_S(c) : A → S, and over a model (Z, z) in context,
-- β_S(c) at (Z, z) : Λ_S(c) ; π^S_{(Z,z)} ⇒ c[Z, z].
--
-- Two places where a nested telescope mentions more than the
-- parameters:
--  * In Λ_S(c)'s index, c contains U_X (twice: in g and in the leg),
--    whose telescope mentions X, an entry of the enclosing index.
--  * In β's output, c[Z, z] contains U_Z, whose telescope mentions β's
--    own argument Z (in the open result type, bvar 1 0 inside U's
--    telescope is β's argument 0).
-- In both cases the nested occurrence is closed over the enclosing
-- scope (parameters, then the enclosing entries or the former's
-- arguments, as far as needed), and its parameter arguments are the
-- references to that scope (CaTTExp.Binder.Lift, the `lift`
-- section).
--
-- Checked: the open terms are typed by BREP; closed (`closeIn`), they
-- are accepted by the checker of `liftSig`, unclose gives back the
-- open terms, and the closed types unclose to the open types.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
import CaTTExp.Binder.BrepExamples as BE
open import CaTTExp.Binder.LiftExamples using (module O; module C; ΓA)

module CaTTExp.Binder.LiftNestedExamples where

open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Lift as Lift
open Lift BE.𝕊 using (uTm; uTy; uTel)
open import CaTTExp.Binder.LiftClose BE.𝕊 using (closeIn; closeCtx)

open BrepConstruction BE.NK BF (λ _ _ → true) (λ { BE.⊤c BE.⊤c _ → refl }) _==BF_ ==BF-sound
       (λ x → x) (λ _ → true) coneShape (limSrcO (λ x → x) limBF)
  using (comp; tag)

module Open where
  open O

  -- S over (A) = (var 0).
  TθS : Ctx
  TθS = ε ▸ ⋆ ▸ arr ⋆ (var 0) (bvar 0 0) ▸ tag ⋆ (bvar 0 0)

  S : Tm
  S = bnd (brep kAll pt) 0 TθS ⟨⟩

  -- U_X, with X at bvar (suc d) 0 seen from inside U's telescope (d
  -- binders between U's telescope and S's index).
  TU : Tm → Ctx
  TU X = ε ▸ ⋆ ▸ arr ⋆ X (bvar 0 0) ▸ tag ⋆ (bvar 0 0)

  -- Inside Λ_S's index: X = bvar 0 0, x = bvar 0 1.
  U : Tm
  U = bnd (brep kAll pt) 0 (TU (bvar 1 0)) ⟨⟩

  -- g = Λ_{U}(x ; y), its index one binder further in.
  gBody : Tm
  gBody = comp (bvar 1 1) (arr ⋆ (var 0) (bvar 1 0)) (bvar 0 0) (bvar 0 1)

  g : Tm
  g = bnd (brep kLam pt) 0
        (TU (bvar 1 0) ▸ tag ⋆ (var 0) ▸ tag (arr ⋆ (var 0) (bvar 0 0)) gBody) ⟨⟩

  idX : Tm
  idX = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ bvar 0 0)

  legU : Tm
  legU = bnd (brep kLeg pt) 0 (TU (bvar 1 0)) (⟨⟩ ,ₛ bvar 0 0 ,ₛ idX)

  c : Tm
  c = comp g (arr ⋆ (var 0) U) (bvar 0 0) legU

  lamTel : Ctx
  lamTel = TθS ▸ tag ⋆ (var 0) ▸ tag (arr ⋆ (var 0) (bvar 0 0)) c

  lam : Tm
  lam = bnd (brep kLam pt) 0 lamTel ⟨⟩

  -- A model (Z, z) in context.
  Γβ : Ctx
  Γβ = ΓA ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)

  β βI : Tm
  β  = bnd (brep kBeta pt) 0 lamTel (⟨⟩ ,ₛ var 1 ,ₛ var 2)
  βI = bnd (brep kBetaI pt) 0 lamTel (⟨⟩ ,ₛ var 1 ,ₛ var 2)

  -- c on its own, over the model in context.
  UZ : Tm
  UZ = bnd (brep kAll pt) 0 (TU (var 1)) ⟨⟩

-- The open terms are typed.
_ : O.tyOf ΓA Open.S ∷ O.tyOf ΓA Open.lam ∷ []
    ≡ just O.⋆ ∷ just (O.arr O.⋆ (O.var 0) Open.S) ∷ []
_ = refl

_ : is-just (O.tyOf Open.Γβ Open.β) ∷ is-just (O.tyOf Open.Γβ Open.βI) ∷ is-just (O.tyOf Open.Γβ Open.UZ) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl

-- Closed.
closedTy : O.Ctx → O.Tm → Maybe O.Ty
closedTy Γ t = C.tyOf (closeCtx Γ) (closeIn Γ t) >>= λ A → just (uTy A)

-- Accepted in closed form, unclose gives back t, and the closed type
-- unclosed is t's open type.
agrees : O.Ctx → O.Tm → Bool
agrees Γ t = (uTm (closeIn Γ t) O.==Tm t) ∧ eqM (closedTy Γ t) (O.tyOf Γ t)
  where
  eqM : Maybe O.Ty → Maybe O.Ty → Bool
  eqM (just A) (just B) = A O.==Ty B
  eqM _        _        = false

_ : agrees ΓA Open.S ∷ agrees ΓA Open.lam ∷ agrees Open.Γβ Open.UZ
  ∷ agrees Open.Γβ Open.β ∷ agrees Open.Γβ Open.βI ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl
