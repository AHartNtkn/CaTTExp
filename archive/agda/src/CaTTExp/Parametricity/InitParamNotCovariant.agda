------------------------------------------------------------------------
-- Ledger S46 (notes/parametricity.md §5.3, correction of 2026-12-14;
-- researcher response conjectures/answered/diagram-parametricity-
-- 2026-12-14.md).
--
-- μΔ is NOT covariantly functorial in a parameter that occurs as a
-- cotensor exponent in a source.  Δ_A = (X, op : [A, X] → X) is
-- positive in X for every object A (the source [A, X] is a cotensor by
-- a fixed object, the target is X).  In sets:
--
--   * A = ⊥:  every model is inhabited (op applied to the empty map),
--     so the initial carrier μΔ_⊥ is inhabited  (`inhabited`);
--   * A = ⊤:  the empty set is a model (op : (⊤ → ⊥) → ⊥, f ↦ f tt)
--     (`empty-model`), so initiality gives a model morphism
--     μΔ_⊤ → ⊥, i.e. μΔ_⊤ is empty.
--
-- Hence there is no map μΔ_⊥ → μΔ_⊤ (`no-μ↑`), although the parameter
-- map ⊥ → ⊤ exists (`param↑`).  The theorem is stated for ANY models
-- I₀ of Δ_⊥ and I₁ of Δ_⊤ with a model morphism I₁ → empty-model,
-- which is exactly what initial models supply (INIT-J1); so it covers
-- the initial ones without encoding INIT itself.
--
-- What is NOT encoded: that sets sit inside Cat_ω (Agda's Set stands in
-- for sets) and that INIT's initial models there restrict to these
-- (standard); INIT-J1 itself (assumed, not modelled); the exact
-- carriers 1 and ∅ of the initial models; the general variance-tracked
-- statement of §5.3.
------------------------------------------------------------------------
module CaTTExp.Parametricity.InitParamNotCovariant where

open import CaTTExp.Prelude

-- Models of Δ_A in sets.
record Model (A : Set) : Set₁ where
  field
    Carrier : Set
    op      : (A → Carrier) → Carrier
open Model

-- Strong model morphisms (in sets: strictly commuting).
record Hom {A : Set} (M N : Model A) : Set where
  field
    map : Carrier M → Carrier N
    com : (f : A → Carrier M) → map (op M f) ≡ op N (λ a → map (f a))
open Hom

-- The parameter map ⊥ → ⊤ along which covariance would act.
param↑ : ⊥ → ⊤
param↑ ()

-- A = ⊥: every model is inhabited.
inhabited : (M : Model ⊥) → Carrier M
inhabited M = op M (λ ())

-- A = ⊤: the empty model.
empty-model : Model ⊤
empty-model = record { Carrier = ⊥ ; op = λ f → f tt }

-- No map from any Δ_⊥-model to any Δ_⊤-model that maps to the empty
-- model; in particular none from μΔ_⊥ to μΔ_⊤.
no-μ↑ : (I₀ : Model ⊥) (I₁ : Model ⊤) → Hom I₁ empty-model →
        ¬ (Carrier I₀ → Carrier I₁)
no-μ↑ I₀ I₁ r k = map r (k (inhabited I₀))

-- Sanity: models with carriers 1 and ∅ exist (their initiality is NOT
-- proved here).
one-model : Model ⊥
one-model = record { Carrier = ⊤ ; op = λ _ → tt }

empty-id : Hom empty-model empty-model
empty-id = record { map = λ x → x ; com = λ f → refl }
