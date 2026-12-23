{-# OPTIONS --erasure #-}
-- LiftPRNestedExamples: `LiftNestedExamples` re-run under closed binders with positional
-- outputs and checked declarations (`Binder/LiftPD`; ledger S79,
-- notes/conjectures/closed-binder-translation-verification.md §10a).
-- Identical to `LiftNestedExamples` except for the signature (and the imports of
-- sibling suites, which point at their LiftPR copies). Library modules
-- it imports (term constructions) still name `Lift`'s signature; only
-- the syntax they build is used here. The header below is `LiftNestedExamples`'s.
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
-- are accepted by the checker of `liftSigD` (Binder/LiftPD), unclose gives back the
-- open terms, and the closed types unclose to the open types.
--
-- At the end, a finding about S79 (b): closing does not preserve
-- typing. β ∗ id_{c[σ]} is typed openly and its closure is rejected,
-- although a closed counterpart read off the derivation exists. β ∗ β⁻″,
-- where both middle 1-cells are forced closed outputs that differ, is
-- typed openly and its closed counterpart is rejected.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
import CaTTExp.Binder.BrepExamples as BE
import CaTTExp.Naturality.DimOne as D1
open import CaTTExp.Binder.LiftPRExamples using (module O; module C; ΓA)

module CaTTExp.Binder.LiftPRNestedExamples where

open import CaTTExp.Binder.Signature
import CaTTExp.Binder.LiftP as Lift
open Lift BE.𝕊 using (uTm; uTy; uTel; fromMaybe)
open import CaTTExp.Binder.LiftClose BE.𝕊 using (closeIn; closeCtx; closeTyIn)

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

------------------------------------------------------------------------
-- The term translation `closeIn` does not preserve typing (finding,
-- 2026-12-18; notes/catt-aesthetic-audit.md §3.4.1, ledger S79 (b)).
--
-- Take β at the model (S, Λ_S(c)) over ΓA. Its type is
-- Λ_S(c) ; π_{(S, Λ_S(c))} ⇒ c[S, Λ_S(c)], and c[S, Λ_S(c)] contains
-- U_S. In the closed type the checker computes (β's closed result
-- type, instantiated), U_S is closed over β's scope (A, X) with
-- parameter arguments (A, S): close-then-substitute. In `closeIn` of
-- the same open type, U_S is closed over the prefix of ΓA it needs:
-- substitute-then-close. The two are different closed types with the
-- same unclosed form. So a term that uses β's target as the source of
-- another cell written directly, here β ∗ id_{c[S, Λ_S(c)]} (vertical
-- composite), is typed openly, but its closure is rejected: the closed
-- conversion is syntactic.

module Counter where
  open O
  import CaTTExp.Binder.Cyl BE.𝕊 D1.K₁ as Cy

  σ : Sub
  σ = ⟨⟩ ,ₛ Open.S ,ₛ Open.lam

  β2 : Tm
  β2 = bnd (brep kBeta pt) 0 Open.lamTel σ

  tyβ2 : Ty
  tyβ2 = fromMaybe ⋆ (O.tyOf ΓA β2)

  tgt : Ty → Tm
  tgt (arr _ _ u) = u
  tgt ⋆           = var 0

  cσ : Tm
  cσ = tgt tyβ2

  idc : Tm
  idc = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)) (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 2))
            (⟨⟩ ,ₛ var 0 ,ₛ Open.S ,ₛ cσ)

  vcm : Tm
  vcm = Cy.rwT 1 0 β2 tyβ2 cσ idc

-- β at (S, Λ_S(c)) and id_{c[σ]} are typed openly and in closed form
-- (with the open types); their vertical composite is typed openly,
-- unclose gives it back, but the closed checker rejects it.
_ : agrees ΓA Counter.β2 ∷ agrees ΓA Counter.idc
  ∷ is-just (O.tyOf ΓA Counter.vcm) ∷ (uTm (closeIn ΓA Counter.vcm) O.==Tm Counter.vcm)
  ∷ is-just (closedTy ΓA Counter.vcm) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ false ∷ []
_ = refl

-- The reason: β's closed type is not the closure of its open type.
_ : (C.tyOf (closeCtx ΓA) (closeIn ΓA Counter.β2) >>= λ B → just (B C.==Ty closeTyIn ΓA Counter.tyβ2))
    ≡ just false
_ = refl

-- A closed counterpart of the composite does exist: build id from
-- β's closed target instead of from `closeIn` of the open one (the
-- closure is read off the derivation, not off the term). It is
-- accepted, and unclose gives the open composite.
module Directed where
  open Lift BE.𝕊 using (liftSigP)
  open C
  import CaTTExp.Binder.Cyl liftSigP D1.K₁ as Cy

  β2ᶜ Sᶜ : Tm
  β2ᶜ = closeIn ΓA Counter.β2
  Sᶜ  = closeIn ΓA Open.S

  tyᶜ : Ty
  tyᶜ = fromMaybe ⋆ (C.tyOf (closeCtx ΓA) β2ᶜ)

  tgtᶜ : Ty → Tm
  tgtᶜ (arr _ _ u) = u
  tgtᶜ ⋆           = var 0

  cσᶜ idcᶜ vcmᶜ : Tm
  cσᶜ  = tgtᶜ tyᶜ
  idcᶜ = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)) (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 2))
             (⟨⟩ ,ₛ var 0 ,ₛ Sᶜ ,ₛ cσᶜ)
  vcmᶜ = Cy.rwT 1 0 β2ᶜ tyᶜ cσᶜ idcᶜ

_ : is-just (C.tyOf (closeCtx ΓA) Directed.vcmᶜ) ∷ (uTm Directed.vcmᶜ O.==Tm Counter.vcm) ∷ []
    ≡ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- A composite with no closed counterpart of this shape. Over
-- S″ := ∀(W, X, x : A → X). X take c″, the same body as c with the
-- model's X at entry 1, so c″[S, S, Λ_S(c)] is c[S, Λ_S(c)] again, as
-- an open term. In β⁻″'s closed output U_S is closed over β⁻″'s scope
-- (A, W, X) with parameters (A, S, S); in β's, over (A, X) with
-- (A, S). Both are forced: U's telescope mentions an argument, so lift
-- closes it and no declared target can name it (targets mention only
-- the parameters; argued, not checked: only these closures are checked,
-- audit §3.4.1).

module Two where
  open O
  import CaTTExp.Binder.Cyl BE.𝕊 D1.K₁ as Cy
  -- S″ = ∀(W, X, x : A → X). X
  TθS″ : Ctx
  TθS″ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (bvar 0 1) ▸ tag ⋆ (bvar 0 1)
  S″ : Tm
  S″ = bnd (brep kAll pt) 0 TθS″ ⟨⟩
  U″ g″ legU″ c″ idX″ : Tm
  U″ = bnd (brep kAll pt) 0 (Open.TU (bvar 1 1)) ⟨⟩
  g″ = bnd (brep kLam pt) 0
        (Open.TU (bvar 1 1) ▸ tag ⋆ (var 0) ▸ tag (arr ⋆ (var 0) (bvar 0 0))
           (comp (bvar 1 2) (arr ⋆ (var 0) (bvar 1 1)) (bvar 0 0) (bvar 0 1))) ⟨⟩
  idX″ = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ bvar 0 1)
  legU″ = bnd (brep kLeg pt) 0 (Open.TU (bvar 1 1)) (⟨⟩ ,ₛ bvar 0 1 ,ₛ idX″)
  c″ = comp g″ (arr ⋆ (var 0) U″) (bvar 0 1) legU″
  lamTel″ : Ctx
  lamTel″ = TθS″ ▸ tag ⋆ (var 0) ▸ tag (arr ⋆ (var 0) (bvar 0 1)) c″
  σ″ : Sub
  σ″ = ⟨⟩ ,ₛ Open.S ,ₛ Open.S ,ₛ Open.lam
  β3I : Tm
  β3I = bnd (brep kBetaI pt) 0 lamTel″ σ″
  ty3 : Ty
  ty3 = fromMaybe ⋆ (O.tyOf ΓA β3I)
  tgt : Ty → Tm
  tgt (arr _ _ u) = u
  tgt ⋆ = var 0
  src : Ty → Tm
  src (arr _ t _) = t
  src ⋆ = var 0
  vc2 : Tm
  vc2 = Cy.rwT 1 0 Counter.β2 Counter.tyβ2 (tgt ty3) β3I

-- β⁻ for Λ_{S″}(c″) at (S, S, Λ_S(c)) is typed openly and in closed
-- form, its source is c[S, Λ_S(c)] again, and β ∗ β⁻″ is typed openly
-- but its closure is rejected.
_ : is-just (O.tyOf ΓA Two.β3I) ∷ (Two.src Two.ty3 O.==Tm Counter.cσ) ∷ is-just (O.tyOf ΓA Two.vc2)
  ∷ agrees ΓA Two.β3I ∷ is-just (closedTy ΓA Two.vc2) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ false ∷ []
_ = refl

module TwoC where
  open Lift BE.𝕊 using (liftSigP)
  open C
  import CaTTExp.Binder.Cyl liftSigP D1.K₁ as Cy
  β3ᶜ : Tm
  β3ᶜ = closeIn ΓA Two.β3I
  ty3ᶜ : Ty
  ty3ᶜ = fromMaybe ⋆ (C.tyOf (closeCtx ΓA) β3ᶜ)
  src3 : Ty → Tm
  src3 (arr _ t _) = t
  src3 ⋆ = var 0
  tgt3 : Ty → Tm
  tgt3 (arr _ _ u) = u
  tgt3 ⋆ = var 0
  sameMid : Bool
  sameMid = src3 ty3ᶜ ==Tm Directed.cσᶜ
  vc2ᶜ : Tm
  vc2ᶜ = Cy.rwT 1 0 Directed.β2ᶜ Directed.tyᶜ (tgt3 ty3ᶜ) β3ᶜ

-- And the derivation-directed choice does not help here: the middle
-- 1-cell is forced on both sides (β's target, β⁻″'s source, each
-- computed by the closed checker), the two forced closed terms differ,
-- and the composite of the closed β and β⁻″ is rejected.
_ : TwoC.sameMid ∷ is-just (C.tyOf (closeCtx ΓA) TwoC.vc2ᶜ) ∷ []
    ≡ false ∷ false ∷ []
_ = refl
