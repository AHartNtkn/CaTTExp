------------------------------------------------------------------------
-- Hom-wise strict interchange: a formal statement, and its derivation
-- from trivialized elementary squares in every algebra and every degree
-- (free-model-invertibility-r4-2026-12-14.md, Part A §1.2;
-- open-issues E15).
--
-- Part A §1 proves that an algebra in which every internal operation is
-- an identity is Gray-enriched. Its first half (§1.2) is that each hom
-- C(x, y) is a strict ω-category. This module states the top-cut part of
-- that formally over FreeAll's all-degree interface and proves it:
--
--   interchangeTop n   the schema, for n-cells F, G composable along the
--                      (n−2)-boundary,
--                        (s F ◁ G)·(F ▷ t G) = (F ▷ s G)·(t F ◁ G),
--                      written with SigP's whiskerings (lft/rgt at level
--                      n−1) and top composition. For n ≥ 3 the cut n−2 is
--                      positive, so this is interchange inside a hom.
--   Satisfies 𝕄 e     a model satisfies a schema at every admissible
--                      assignment.
--   HomStrictTop 𝕄    𝕄 satisfies interchangeTop n for every n ≥ 3.
--   hom-strict         every model of `trivialize P In`, where In holds
--                      an elementary square operation in each degree
--                      whose faces are the two sides above (`SquareOps`),
--                      satisfies HomStrictTop.
--
-- Scope, stated honestly:
--   * Only the top cut (whiskering by (n−1)-cells). Interchange at lower
--     positive cuts is obtained in Part A §1.2 from the square-in-
--     rectangle placements of the presentation [P] §1, whose recursion
--     belongs to the full V presentation (open-issues S50(b)); it is not
--     stated here. Nor is the rest of "Gray-enriched" (§1.3–§1.4: the
--     composition functor on Gray tensors of homs, associativity, units,
--     auxiliary operations), which needs a formal Gray tensor.
--   * Nor is the last sentence of §1.2 (associativity, unit and fixed-
--     action laws making each hom a strict ω-category).
--   * `Satisfies` uses the models' Kleene equality ≈M (both sides
--     undefined counts as equal); in `hom-strict` the source side is
--     always defined, so this is not vacuous there.
--   * FreeAll's raw syntax has comparison operations only of fixed low
--     dimension (FTm's `cmp`, at most 4), so the square operations are a
--     parameter (`SquareOps`), with their dimensions as hypotheses.
--     With the current syntax there is NO faithful instance: `sq-dimF`
--     needs a result built by a fixed-dimension constructor, and the
--     only ones available in every degree (idT, comp, lft, rgt) would
--     give degenerate models. Instantiation needs new degree-indexed
--     square constructors in SigP.Tm and FreeAll.FTm, as part of the
--     full V presentation (open-issues S50(b)).
------------------------------------------------------------------------
module CaTTExp.Uniform.GrayHom where

open import CaTTExp.Prelude
open import CaTTExp.Join.Finite using (_∈L_; here; there)
import CaTTExp.Uniform.SigP as S
open S using (OpSpec; Schema)
open import CaTTExp.Uniform.FreeAll
open import CaTTExp.Uniform.InnerTrivial

------------------------------------------------------------------------
-- The statement.

sqSrc sqTgt : Nat → S.Tm → S.Tm → S.Tm
sqSrc n F G = S.comp n (S.lft (n ∸ 1) n (S.src F) G) (S.rgt (n ∸ 1) n F (S.tgt G))
sqTgt n F G = S.comp n (S.rgt (n ∸ 1) n F (S.src G)) (S.lft (n ∸ 1) n (S.tgt F) G)

interchangeTop : Nat → Schema
interchangeTop n = S.schema "interchange (top cut)" (F ∷ G ∷ []) (S.adjacent F G (n ∸ 2) ∷ [])
                     (sqSrc n F G) (sqTgt n F G)
  where
  F G : S.Tm
  F = S.v n "F" ; G = S.v n "G"

module Statement (P : Pres) (GS : GenSet) where
  open Models P GS

  Satisfies : Model → Schema → Set
  Satisfies 𝕄 e = ∀ {σ} → Model.ArgsM 𝕄 σ (Schema.vars e) → Model.GuardsM 𝕄 σ (Schema.guards e) →
                  Model._≈M_ 𝕄 (Model.ev 𝕄 (sub σ (Schema.lhs e))) (Model.ev 𝕄 (sub σ (Schema.rhs e)))

  HomStrictTop : Model → Set
  HomStrictTop 𝕄 = ∀ n → Satisfies 𝕄 (interchangeTop (3 + n))

------------------------------------------------------------------------
-- Elementary square operations, one per degree.

record SquareOps (In : OpSpec → Set) : Set where
  field
    sq        : Nat → OpSpec           -- the square on two (3+n)-cells
    sq-in     : ∀ n → In (sq n)
    sq-args   : ∀ n → OpSpec.args (sq n) ≡ Schema.vars (interchangeTop (3 + n))
    sq-guards : ∀ n → OpSpec.guardsO (sq n) ≡ Schema.guards (interchangeTop (3 + n))
    sq-src    : ∀ n → OpSpec.srcO (sq n) ≡ Schema.lhs (interchangeTop (3 + n))
    sq-tgt    : ∀ n → OpSpec.tgtO (sq n) ≡ Schema.rhs (interchangeTop (3 + n))
    sq-dim    : ∀ n → S.dim (OpSpec.applied (sq n)) ≡ suc (3 + n)
    sq-dimF   : ∀ n σ → dimF (sub σ (OpSpec.applied (sq n))) ≡ suc (3 + n)

------------------------------------------------------------------------
-- The derivation, in every model.

module HomStrict (P : Pres) (In : OpSpec → Set) (GS : GenSet)
                 (sesqui : HasSesqui P)
                 (inP : ∀ {o} → In o → Pres.Op P o)
                 (notSel : ∀ {o} → In o → isSelector o ≡ false)
                 (sqo : SquareOps In) where

  open Models (trivialize P In) GS
  open Statement (trivialize P In) GS
  open SquareOps sqo

  hom-strict : ∀ (𝕄 : Model) → HomStrictTop 𝕄
  hom-strict 𝕄 n {σ} ha hg =
    subst₂ (λ l r → ev (sub σ l) ≈M ev (sub σ r)) (sq-src n) (sq-tgt n)
      (faces-agreeM {o = sq n} {σ = σ} {m = 3 + n} (sq-in n)
         (subst (ArgsM σ) (sym (sq-args n)) ha)
         (subst (GuardsM σ) (sym (sq-guards n)) hg)
         (sq-dim n) (sq-dimF n σ)
         (subst (λ t → dimF (sub σ t) ≡ 3 + n) (sym (sq-src n)) refl))
    where
    open Model 𝕄
    open FacesM P In GS sesqui inP notSel 𝕄
    subst₂ : ∀ {A : Set} (R : A → A → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → R a b → R a′ b′
    subst₂ R refl refl r = r
