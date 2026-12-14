------------------------------------------------------------------------
-- Trivializing a family of operations, in every degree: first step of
-- "universally internal-trivial (inner-trivial) V-algebras are
-- Gray-enriched"
-- (free-model-invertibility-r4-2026-12-14.md, Part A §1.1–§1.2;
-- open-issues E15, owner thread "Machine-check the (PW) counterexample
-- in Agda").
--
-- For any all-degree presentation P (FreeAll.Pres) containing the
-- sesquicategory structure, and any family `In` of its operations,
-- `trivialize P In` adds, for every o in In, the schema
--
--   o(x⃗) = id (src o(x⃗))          (`idEq o`, same variables and guards),
--
-- i.e. the quotient theory V_{in=1} of Part A §1.1 when P = V and In is
-- the internal families (V itself is not formalized yet, see below).
-- Proved here, in every degree, for the free algebra only:
--
--   faces-agree : in F_{trivialize P In}(Γ), for every o ∈ In and every
--                 admissible assignment, the source and target of o(x⃗)
--                 are equal cells.
--
-- For example, for an elementary interchanger ι(F, G) : (uG)(Fv′) ⇛
-- (Fv)(u′G) this is the strict interchange of the square: the free-
-- algebra form of the second and third sentences of Part A §1.2 ("Its
-- elementary interchanger at every positive global cut is an identity.
-- The two faces of that identity are therefore equal."). §1.2 speaks of
-- an arbitrary V_{in=1}-algebra C; the passage from the free algebra to
-- arbitrary algebras (e.g. through FreeAll's Models/Soundness) is not
-- done here, and no concrete ι is instantiated in this module.
--
-- Scope, stated honestly. This is only that first step. The rest of
-- Part A §1 (square-in-rectangle placements giving strict homs; the
-- composition functor on Gray tensors of homs by the colimit argument;
-- associativity, units, auxiliary operations; the reflection) needs the
-- full V presentation in every degree, which is not yet in the repo
-- (open-issues S50(b): FreeAll's concrete presP4ω has comparison
-- operations only through degree 4), and a formal Gray tensor. The
-- typedness and dimension of the instantiated source are hypotheses of
-- `faces-agree` (they follow from typedness of o(x⃗) on paper; FreeAll
-- has no "≐ implies typed" lemma to derive them here).
------------------------------------------------------------------------
module CaTTExp.Uniform.InnerTrivial where

open import CaTTExp.Prelude
open import CaTTExp.Join.Finite using (_∈L_; here; there)
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂)
open import Agda.Builtin.String using (String; primStringAppend; primShowNat)
import CaTTExp.Uniform.SigP as S
open S using (OpSpec; Schema)
open import CaTTExp.Uniform.FreeAll

-- The identity-value equation of an operation.
idEq : OpSpec → Schema
idEq o = S.schema (primStringAppend "id-value " (OpSpec.opName o))
                  (OpSpec.args o) (OpSpec.guardsO o) (OpSpec.applied o)
                  (S.idT (S.dim (OpSpec.applied o) ∸ 1) (OpSpec.srcO o))

-- P with every operation of the family `In` set to an identity.
trivialize : Pres → (OpSpec → Set) → Pres
trivialize P In = withEqs P (λ e → Σ OpSpec λ o → In o × (e ≡ idEq o))

module Faces (P : Pres) (In : OpSpec → Set) (GS : GenSet)
             (sesqui : HasSesqui P)
             (inP : ∀ {o} → In o → Pres.Op P o)
             (notSel : ∀ {o} → In o → isSelector o ≡ false) where

  open Free (trivialize P In) GS

  -- The identity operation of dimension m+1 is in P.
  private
    idOp : Nat → OpSpec
    idOp m = S.opSpec (primStringAppend "id" (primShowNat (suc m ∸ 1))) (S.v m "x0" ∷ []) []
                      (S.idT m (S.v m "x0")) (S.v m "x0") (S.v m "x0")

    idOp∈ : ∀ m → idOp m ∈L S.sesquiOps (suc m)
    idOp∈ m = there (there here)

    -- tF (id x) ≐ x.
    tgt-id : ∀ m {x} → Typed x → dimF x ≡ m → tF (suc m) (idT m x) ≐ x
    tgt-id m {x} tx dx =
      ≐-tgt {o = idOp m} {σ = λ _ → x} (fst sesqui m (idOp∈ m)) refl args (λ ())
      where
      args : ArgsOK (λ _ → x) (S.v m "x0" ∷ [])
      args here = tx , dx

  faces-agree : ∀ {o σ m} → In o →
                ArgsOK σ (OpSpec.args o) → GuardsOK σ (OpSpec.guardsO o) →
                S.dim (OpSpec.applied o) ≡ suc m →
                Typed (sub σ (OpSpec.srcO o)) → dimF (sub σ (OpSpec.srcO o)) ≡ m →
                sub σ (OpSpec.srcO o) ≐ sub σ (OpSpec.tgtO o)
  faces-agree {o} {σ} {m} io ha hg dm ts ds =
    ≐-sym (≐-trans (≐-sym tgt-o) (≐-trans (≐-t idv) (tgt-id′ dm)))
    where
    tgt-o : tF (S.dim (OpSpec.applied o)) (sub σ (OpSpec.applied o)) ≐ sub σ (OpSpec.tgtO o)
    tgt-o = ≐-tgt (inP io) (notSel io) ha hg

    idv : sub σ (OpSpec.applied o) ≐ idT (S.dim (OpSpec.applied o) ∸ 1) (sub σ (OpSpec.srcO o))
    idv = ≐-eq {e = idEq o} (inj₂ (o , io , refl)) ha hg

    tgt-id′ : ∀ {n} → n ≡ suc m →
              tF n (idT (n ∸ 1) (sub σ (OpSpec.srcO o))) ≐ sub σ (OpSpec.srcO o)
    tgt-id′ refl = tgt-id m ts ds
