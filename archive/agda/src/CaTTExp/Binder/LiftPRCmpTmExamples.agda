{-# OPTIONS --erasure #-}
-- LiftPRCmpTmExamples: `LiftCmpTmExamples` re-run under closed binders with positional
-- outputs and checked declarations (`Binder/LiftPD`; ledger S79,
-- notes/conjectures/closed-binder-translation-verification.md §10a).
-- Identical to `LiftCmpTmExamples` except for the signature (and the imports of
-- sibling suites, which point at their LiftPR copies). Library modules
-- it imports (term constructions) still name `Lift`'s signature; only
-- the syntax they build is used here. The header below is `LiftCmpTmExamples`'s.
------------------------------------------------------------------------
-- Examples for the comparison translation prototype
-- CaTTExp.Binder.LiftCmpTm (ledger S79 (c′), (b′)). Every statement is
-- `refl`.
--
--  1. The two forced closures c₁, c₂ of LiftNestedRepair: the
--     translation returns exactly the clause-assembled κ of
--     LiftClauseAssembly, of type c₁ ⇒ c₂.
--  2. A pair with a touched endpoint: over ΓA, t_i := g_i ; id_{S_i},
--     with S₁, S₂ the two closures of the two-sort ∀ and g₁, g₂ the two
--     closures of Λ(a ; f) (LiftForallCmpExamples, instance 3). The
--     translation's cell has the cylinder type t₁ ; φ ⇒ t₂ (the target
--     S is touched, the source A is not); by construction it is built
--     from the Λ-clause, the ∀-comparison, and K₁ for comp and for the
--     identity.
--  3. Legs of the two closures U₁, U₂ at the same model (X, id_X) give a
--     cell (β⁻_φ); legs of the two closures at two different models
--     make the function fail (two closures at two models: not built;
--     here also the entries var 1 / var 2 have no comparison). The
--     second model used is ill-typed, so this tests only the function.
--  4. The cone clause (legs at a touched model): over ΓA,
--     U := ∀(Y, y : A → Y).Y and its legs at the models (S₁, g₁) and
--     (S₂, g₂) (the two closures of instance 2). The translation
--     returns BREP's cone rule at (σ₁, σ₂, h) with h = (φ, θ), the
--     comparisons of the model's entries, of the cylinder type
--     π_{σ₁} ; φ ⇒ π_{σ₂}; and, inside a composite k ; π_{σᵢ} with
--     k := Λ_U(y) : A → U, the coh clause around it, of type
--     (k ; π_{σ₁}) ; φ ⇒ k ; π_{σ₂}.
--  5. A partly touched model: over LiftNestedRepair's Γg, the legs of
--     U′ := ∀(Y, y : A → Y).Y at (X, c₁) and (X, c₂), the two forced
--     closures of c. The sort X is untouched and y is touched (by κᵃ).
--     The translation returns the reverse right unitor followed by the
--     cone rule at h = (id_X, ρ_{c₁} ∗ κᵃ), of the cylinder type
--     π_{(X,c₁)} ⇒ π_{(X,c₂)} (the result sort X is untouched, so the
--     factor is omitted).
--  6. Models with a map between two sorts: F := ∀(Y, Z, f : Y → Z).Z,
--     whose cone rule needs the component f₁ ; h_Z ⇒ h_Y ; f₂ (a factor
--     at both sorts, h = id at an untouched one), while f's comparison
--     has a factor only at a touched sort. Three cases:
--     (a) over ΓA, models (A, S₁, g₁) and (A, S₂, g₂): Y untouched, Z
--         touched; the component is θ followed by the reverse left
--         unitor g₂ ⇒ id_A ; g₂ (and the cone without it is rejected);
--     (b) over ΓA, models (S₁, S₁, id) and (S₂, S₂, id): both sorts
--         touched; the component is the coh clause's cylinder of id;
--     (c) over Γg, models (A, X, c₁) and (A, X, c₂): neither sort
--         touched; the component is ρ_{c₁} ∗ κᵃ ∗ λ⁻_{c₂}, and the leg's
--         cell starts with the reverse right unitor (Z = X untouched).
--     In each case the translation's cell has the cylinder type
--     (π_{σ₁} ; φ ⇒ π_{σ₂}, or π_{σ₁} ⇒ π_{σ₂} in (c)). Not covered by
--     an example: a map from a touched sort to an untouched one, maps
--     from a sort to a parameter, and maps between parameters.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep
import CaTTExp.Binder.BrepExamples as BE
open import CaTTExp.Binder.LiftPRExamples using (module O; module C; ΓA)
import CaTTExp.Binder.LiftNestedRepair as NR
import CaTTExp.Binder.LiftClauseAssembly as CA
open import CaTTExp.Binder.LiftPRForallCmpExamples using (Sc₂; S′c₂; gc₂; g′c₂)
open import CaTTExp.Binder.LiftForallCmp
open import CaTTExp.Binder.LiftCmpTm

module CaTTExp.Binder.LiftPRCmpTmExamples where

import CaTTExp.Binder.LiftP as Lift
open Lift BE.𝕊 using (uTm)
open import CaTTExp.Binder.LiftClose BE.𝕊 using (closeCtx; closeIn)
import CaTTExp.Naturality.DimOne as D1
import CaTTExp.Binder.Cyl (Lift.liftSigP BE.𝕊) D1.K₁ as Cy′
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)

open BrepConstruction BE.NK BF (λ _ _ → true) (λ { BE.⊤c BE.⊤c _ → refl }) _==BF_ ==BF-sound
       (λ x → x) (λ _ → true) coneShape (limSrcO (λ x → x) limBF)
  using (tag)

_≡M_ : Maybe C.Tm → C.Tm → Bool
just a ≡M b = a C.==Tm b
nothing ≡M _ = false

eqTy : Maybe C.Ty → C.Ty → Bool
eqTy (just A) B = A C.==Ty B
eqTy nothing  _ = false

cellOf : Res → C.Tm
cellOf (cell c) = c
cellOf _        = C.var 0

isCell : Res → Bool
isCell (cell _) = true
isCell _        = false

------------------------------------------------------------------------
-- 1.

module T1 = Translate NR.Γg

r1 : Res
r1 = T1.cmpTm NR.K.c₁ NR.K.c₂

_ : isCell r1 ∷ (cellOf r1 C.==Tm CA.κᵃ) ∷ eqTy (C.tyOf T1.Γᶜ (cellOf r1)) (C.arr NR.K.AX NR.K.c₁ NR.K.c₂) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- 2.

module T2 = Translate ΓA
module E3 = Cmp ΓA Sc₂ S′c₂

idOf : C.Tm → C.Tm
idOf S = C.coh (C.ε C.▸ C.⋆) (C.arr C.⋆ (C.var 0) (C.var 0)) (C.⟨⟩ C.,ₛ S)

t₁ t₂ : C.Tm
t₁ = E3.cmpC gc₂ (C.arr C.⋆ (C.var 0) Sc₂) Sc₂ (idOf Sc₂)
t₂ = E3.cmpC g′c₂ (C.arr C.⋆ (C.var 0) S′c₂) S′c₂ (idOf S′c₂)

r2 : Res
r2 = T2.cmpTm t₁ t₂

_ : (t₁ C.==Tm t₂) ∷ (uTm t₁ O.==Tm uTm t₂)
  ∷ is-just (C.tyOf T2.Γᶜ t₁) ∷ is-just (C.tyOf T2.Γᶜ t₂) ∷ []
    ≡ false ∷ true ∷ true ∷ true ∷ []
_ = refl

_ : isCell r2
  ∷ eqTy (C.tyOf T2.Γᶜ (cellOf r2))
         (C.arr (C.arr C.⋆ (C.var 0) S′c₂) (E3.cmpC t₁ (C.arr C.⋆ (C.var 0) Sc₂) S′c₂ E3.φ) t₂)
  ∷ is-just (O.tyOf ΓA (uTm (cellOf r2))) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- 3. Legs of two closures at two models: not built.

legAt : C.Tm → C.Sub → C.Tm
legAt (C.bnd (brep _ φ′ , p , _) y Δ ts) σ = C.bnd (brep kLeg φ′ , p , 0) y Δ (ts C.++ₛ σ)
legAt t _ = t

_ : (legAt NR.K.U₁ (C.⟨⟩ C.,ₛ C.var 2 C.,ₛ NR.K.idX) C.==Tm NR.K.π₁)
  ∷ isCell (T1.cmpTm NR.K.π₁ NR.K.π₂)
  ∷ isCell (T1.cmpTm (legAt NR.K.U₁ (C.⟨⟩ C.,ₛ C.var 2 C.,ₛ NR.K.idX))
                     (legAt NR.K.U₂ (C.⟨⟩ C.,ₛ C.var 1 C.,ₛ NR.K.idX))) ∷ []
    ≡ true ∷ true ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- 4. The cone clause.

module Four where
  open O

  TU : Ctx
  TU = ε ▸ ⋆ ▸ arr ⋆ (var 0) (bvar 0 0) ▸ tag ⋆ (bvar 0 0)

  U k : Tm
  U = bnd (brep kAll pt) 0 TU ⟨⟩
  k = bnd (brep kLam pt) 0 (TU ▸ tag ⋆ (var 0) ▸ tag (arr ⋆ (var 0) (bvar 0 0)) (bvar 0 1)) ⟨⟩

Uc kc : C.Tm
Uc = closeIn ΓA Four.U
kc = closeIn ΓA Four.k

module E3θ = E3.LamClause (C.var 0) gc₂ g′c₂

π₁ π₂ coneH : C.Tm
π₁ = legAt Uc (C.⟨⟩ C.,ₛ Sc₂ C.,ₛ gc₂)
π₂ = legAt Uc (C.⟨⟩ C.,ₛ S′c₂ C.,ₛ g′c₂)
coneH = coneOf Uc
  where
  coneOf : C.Tm → C.Tm
  coneOf (C.bnd (brep _ φ′ , p , _) y Δ ts) =
    C.bnd (brep kCone φ′ , p , 0) y Δ (ts C.++ₛ (C.⟨⟩ C.,ₛ Sc₂ C.,ₛ gc₂ C.,ₛ S′c₂ C.,ₛ g′c₂ C.,ₛ E3.φ C.,ₛ E3θ.θ))
  coneOf t = t

r4 : Res
r4 = T2.cmpTm π₁ π₂

_ : is-just (C.tyOf T2.Γᶜ π₁) ∷ is-just (C.tyOf T2.Γᶜ π₂) ∷ isCell r4 ∷ (cellOf r4 C.==Tm coneH)
  ∷ eqTy (C.tyOf T2.Γᶜ (cellOf r4)) (C.arr (C.arr C.⋆ Uc S′c₂) (E3.cmpC π₁ (C.arr C.⋆ Uc Sc₂) S′c₂ E3.φ) π₂)
  ∷ is-just (O.tyOf ΓA (uTm (cellOf r4))) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- Inside a composite: k ; π_{σ₁} against k ; π_{σ₂}.
u₁ u₂ : C.Tm
u₁ = E3.cmpC kc (C.arr C.⋆ (C.var 0) Uc) Sc₂ π₁
u₂ = E3.cmpC kc (C.arr C.⋆ (C.var 0) Uc) S′c₂ π₂

r5 : Res
r5 = T2.cmpTm u₁ u₂

_ : eqTy (C.tyOf T2.Γᶜ kc) (C.arr C.⋆ (C.var 0) Uc) ∷ is-just (C.tyOf T2.Γᶜ u₁) ∷ is-just (C.tyOf T2.Γᶜ u₂)
  ∷ isCell r5
  ∷ eqTy (C.tyOf T2.Γᶜ (cellOf r5)) (C.arr (C.arr C.⋆ (C.var 0) S′c₂) (E3.cmpC u₁ (C.arr C.⋆ (C.var 0) Sc₂) S′c₂ E3.φ) u₂)
  ∷ is-just (O.tyOf ΓA (uTm (cellOf r5))) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- 5. A partly touched model.

module Five where
  open O

  U′ : Tm
  U′ = bnd (brep kAll pt) 0 (ε ▸ ⋆ ▸ arr ⋆ (var 0) (bvar 0 0) ▸ tag ⋆ (bvar 0 0)) ⟨⟩

U′c : C.Tm
U′c = closeIn NR.Γg Five.U′

ρ₁ ρ₂ : C.Tm
ρ₁ = legAt U′c (C.⟨⟩ C.,ₛ C.var 2 C.,ₛ NR.K.c₁)
ρ₂ = legAt U′c (C.⟨⟩ C.,ₛ C.var 2 C.,ₛ NR.K.c₂)

r6 : Res
r6 = T1.cmpTm ρ₁ ρ₂

isCoh : C.Tm → Bool
isCoh (C.coh _ _ _) = true
isCoh _             = false

-- The cell's form, assembled by hand from the pieces: the reverse
-- right unitor at ρ₁, then the cone at h = (id_X, ρ_{c₁} ∗ κᵃ).
module Five′ where
  open C
  AX X c₁id : Ty
  AX  = arr ⋆ (var 0) (var 2)
  X   = arr ⋆ U′c (var 2)
  c₁id = arr AX (Cy′.rwT 0 0 NR.K.c₁ AX (var 2) (T1.idC (var 2))) NR.K.c₁
  X′ : Ty
  X′ = arr X ρ₁ ρ₂
  hy hand : Tm
  hy   = Cy′.rwT 1 0 (T1.ruC NR.K.c₁) c₁id NR.K.c₂ CA.κᵃ
  hand = Cy′.rwT 1 0 (T1.ruIC ρ₁) (arr X ρ₁ (Cy′.rwT 0 0 ρ₁ X (var 2) (T1.idC (var 2)))) ρ₂
           (T1.coneAt ρ₁ (T1.modelOf ρ₁) (T1.modelOf ρ₂) (⟨⟩ ,ₛ T1.idC (var 2) ,ₛ hy))

-- The unitors are needed: the bare cone does not have the cylinder type.
_ : (cellOf r6 C.==Tm Five′.hand)
  ∷ eqTy (C.tyOf T1.Γᶜ (T1.coneAt ρ₁ (T1.modelOf ρ₁) (T1.modelOf ρ₂) (C.⟨⟩ C.,ₛ T1.idC (C.var 2) C.,ₛ Five′.hy))) Five′.X′ ∷ []
    ≡ true ∷ false ∷ []
_ = refl

_ : is-just (C.tyOf T1.Γᶜ ρ₁) ∷ is-just (C.tyOf T1.Γᶜ ρ₂) ∷ (ρ₁ C.==Tm ρ₂) ∷ isCell r6
  ∷ eqTy (C.tyOf T1.Γᶜ (cellOf r6)) (C.arr (C.arr C.⋆ U′c (C.var 2)) ρ₁ ρ₂)
  ∷ is-just (O.tyOf NR.Γg (uTm (cellOf r6))) ∷ isCoh (cellOf r6) ∷ []
    ≡ true ∷ true ∷ false ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- 6. Models with a map between two sorts.

module Six where
  open O

  TF : Ctx
  TF = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (bvar 0 0) (bvar 0 1) ▸ tag ⋆ (bvar 0 1)

  F : Tm
  F = bnd (brep kAll pt) 0 TF ⟨⟩

FcA Fcg : C.Tm
FcA = closeIn ΓA Six.F
Fcg = closeIn NR.Γg Six.F

-- (a)
πa₁ πa₂ : C.Tm
πa₁ = legAt FcA (C.⟨⟩ C.,ₛ C.var 0 C.,ₛ Sc₂ C.,ₛ gc₂)
πa₂ = legAt FcA (C.⟨⟩ C.,ₛ C.var 0 C.,ₛ S′c₂ C.,ₛ g′c₂)

ra : Res
ra = T2.cmpTm πa₁ πa₂

-- The cone at h = (id_A, φ, θ), without the unitor.
bareA : C.Tm
bareA = T2.coneAt πa₁ (T2.modelOf πa₁) (T2.modelOf πa₂) (C.⟨⟩ C.,ₛ T2.idC (C.var 0) C.,ₛ E3.φ C.,ₛ E3θ.θ)

_ : is-just (C.tyOf T2.Γᶜ πa₁) ∷ is-just (C.tyOf T2.Γᶜ πa₂) ∷ isCell ra
  ∷ eqTy (C.tyOf T2.Γᶜ (cellOf ra)) (C.arr (C.arr C.⋆ FcA S′c₂) (E3.cmpC πa₁ (C.arr C.⋆ FcA Sc₂) S′c₂ E3.φ) πa₂)
  ∷ (cellOf ra C.==Tm T2.coneAt πa₁ (T2.modelOf πa₁) (T2.modelOf πa₂)
                        (C.⟨⟩ C.,ₛ T2.idC (C.var 0) C.,ₛ E3.φ C.,ₛ T2.comp2 E3θ.θ (T2.luIC g′c₂)))
  ∷ is-just (C.tyOf T2.Γᶜ bareA)
  ∷ is-just (O.tyOf ΓA (uTm (cellOf ra))) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ []
_ = refl

-- (b). The `==Tm` check below only confirms that the component is f's
-- own comparison (the translation's recursive call on id); the evidence
-- is the type check.
πb₁ πb₂ : C.Tm
πb₁ = legAt FcA (C.⟨⟩ C.,ₛ Sc₂ C.,ₛ Sc₂ C.,ₛ idOf Sc₂)
πb₂ = legAt FcA (C.⟨⟩ C.,ₛ S′c₂ C.,ₛ S′c₂ C.,ₛ idOf S′c₂)

rb : Res
rb = T2.cmpTm πb₁ πb₂

_ : is-just (C.tyOf T2.Γᶜ πb₁) ∷ is-just (C.tyOf T2.Γᶜ πb₂) ∷ isCell rb
  ∷ eqTy (C.tyOf T2.Γᶜ (cellOf rb)) (C.arr (C.arr C.⋆ FcA S′c₂) (E3.cmpC πb₁ (C.arr C.⋆ FcA Sc₂) S′c₂ E3.φ) πb₂)
  ∷ (cellOf rb C.==Tm T2.coneAt πb₁ (T2.modelOf πb₁) (T2.modelOf πb₂)
                        (C.⟨⟩ C.,ₛ E3.φ C.,ₛ E3.φ C.,ₛ cellOf (T2.cmpTm (idOf Sc₂) (idOf S′c₂))))
  ∷ is-just (O.tyOf ΓA (uTm (cellOf rb))) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- (c)
πc₁ πc₂ : C.Tm
πc₁ = legAt Fcg (C.⟨⟩ C.,ₛ C.var 0 C.,ₛ C.var 2 C.,ₛ NR.K.c₁)
πc₂ = legAt Fcg (C.⟨⟩ C.,ₛ C.var 0 C.,ₛ C.var 2 C.,ₛ NR.K.c₂)

rc : Res
rc = T1.cmpTm πc₁ πc₂

-- The component at f is ρ_{c₁} ∗ κᵃ ∗ λ⁻¹_{c₂}; with bare κᵃ the cone
-- is rejected.
hc : C.Tm → C.Sub
hc k = C.⟨⟩ C.,ₛ T1.idC (C.var 0) C.,ₛ T1.idC (C.var 2) C.,ₛ k

_ : is-just (C.tyOf T1.Γᶜ (T1.coneAt πc₁ (T1.modelOf πc₁) (T1.modelOf πc₂)
                (hc (T1.comp2 (T1.ruC NR.K.c₁) (T1.comp2 CA.κᵃ (T1.luIC NR.K.c₂))))))
  ∷ is-just (C.tyOf T1.Γᶜ (T1.coneAt πc₁ (T1.modelOf πc₁) (T1.modelOf πc₂) (hc CA.κᵃ)))
  ∷ (T1.compAt (same ∷ same ∷ []) (O.arr O.⋆ (O.bvar 0 0) (O.bvar 0 1)) NR.K.c₁ NR.K.c₂ (cell CA.κᵃ)
       ≡M T1.comp2 (T1.ruC NR.K.c₁) (T1.comp2 CA.κᵃ (T1.luIC NR.K.c₂))) ∷ []
    ≡ true ∷ false ∷ true ∷ []
_ = refl

_ : is-just (C.tyOf T1.Γᶜ πc₁) ∷ is-just (C.tyOf T1.Γᶜ πc₂) ∷ isCell rc
  ∷ eqTy (C.tyOf T1.Γᶜ (cellOf rc)) (C.arr (C.arr C.⋆ Fcg (C.var 2)) πc₁ πc₂)
  ∷ is-just (O.tyOf NR.Γg (uTm (cellOf rc))) ∷ isCoh (cellOf rc) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl
