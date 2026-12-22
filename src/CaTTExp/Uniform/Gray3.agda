------------------------------------------------------------------------
-- Lax Gray categories (dimension 3) from SigP's presentation through
-- degree four (presP4ω) with the degree-4 operations r, t, ι
-- trivialized: a dimension-3 analogue of "universally internal-trivial
-- V-algebras are Gray-enriched" (notes/archive/conjectures/answered/free-model-invertibility-r4-2026-12-14.md,
-- Part A §1; open-issues E15; plan notes/archive/gray-enrichment-agda.md, D3).
-- It trivializes more than Part A's internal families: r and t sit at
-- cut 0 (they are the 4-cells a 3-dimensional structure must lack).
--
-- The definition. A lax Gray category in the sense of Forest and
-- Mimram (Rewriting in Gray categories with applications to coherence,
-- arXiv:2109.05369, MSCS 2022, §2.2; the FSCD 2018 paper "Coherence of
-- Gray categories via rewriting" §1.6 has the invertible version) is a 3-precategory with an interchanger X_{φ,ψ} for 0-composable
-- 2-cells, subject to (i) identities, composition in each argument,
-- outer whiskering and sliding, (ii) exchange of 3-cells along 1-cells,
-- (iii) compatibility with 3-cells in each argument. The axioms are
-- written out below afresh with SigP's raw constructors (`gray3`), with
-- the interchanger read as χ, and with the orientation of V's χ:
--   χ(φ, ψ) : (s φ ◁ ψ)·(φ ▷ t ψ) ⇛ (φ ▷ s ψ)·(t φ ◁ ψ),
-- the reverse of Forest–Mimram's X: each axiom is theirs with X
-- reversed; equivalently, a lax Gray structure in their sense on C with
-- 1-cells reversed.
-- `LaxGray3 𝕄`: the model 𝕄 satisfies the sesquicategory schemas of
-- SigP in dimensions 1–3 (taken as the 3-precategory axioms; NOT
-- re-derived from Forest–Mimram's definition of a precategory) and the
-- ten axioms of `gray3`.
--
-- The theorem. `lax-gray`: every model (over any generator set; an
-- arbitrary algebra is such a model on paper) of presP4ω with the
-- degree-4 comparison operations r, t, ι set to identities (h is not
-- needed and stays free) is a lax Gray category on its cells of
-- dimension ≤ 3. Each axiom of (i) is checked to be literally a schema
-- of SigP (`same-…`, by refl), and (ii), (iii) are the faces of the
-- trivialized ι, r, t (InnerTrivial.FacesM).
--
-- Scope, stated honestly:
--   * Dimension 3 only. Trivializing r, t (at cut 0) as well as ι goes
--     beyond Part A's internal-trivial hypothesis; it is what a
--     3-dimensional structure requires.
--   * `Satisfies` is Kleene equality (both sides undefined counts as
--     equal); for (i) both sides are single operation applications with
--     derivable guards, and for (ii), (iii) definedness is proved inside
--     faces-agreeM, though it is not part of the statement. The all-degree statement (enrichment in strict
--     ω-categories with the lax Gray tensor) needs a formal Gray tensor
--     and the full V presentation (open-issues S50(b)).
--   * The converse (every lax Gray category gives such a model) is not
--     stated.
--   * Hypothesis-free: presP4ω is FreeAll's concrete presentation.
------------------------------------------------------------------------
module CaTTExp.Uniform.Gray3 where

open import CaTTExp.Prelude
open import CaTTExp.Join.Finite using (_∈L_; here; there)
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂)
import CaTTExp.Uniform.SigP as S
open S using (OpSpec; Schema; Guard; Tm; v; comp; lft; rgt; cmp; idT; chiO; src; tgt; adjacent)
open import CaTTExp.Uniform.FreeAll hiding (Sub)
open import CaTTExp.Uniform.InnerTrivial
open import CaTTExp.Uniform.GrayHom using (module Statement)

------------------------------------------------------------------------
-- The axioms, written afresh.

private
  chi : Tm → Tm → Tm
  chi = cmp chiO

  A ψ φ B u w l x y a1 a2 b b1 b2 a : Tm
  A = v 3 "x0" ; ψ = v 2 "x1" ; φ = v 2 "x0" ; B = v 3 "x1"
  u = v 1 "u" ; w = v 1 "v" ; l = v 1 "l" ; x = v 2 "x" ; y = v 2 "y"
  a1 = v 2 "a1" ; a2 = v 2 "a2" ; b = v 2 "b" ; b1 = v 2 "b1" ; b2 = v 2 "b2" ; a = v 2 "a"
  F G : Tm
  F = v 3 "x0" ; G = v 3 "x1"

-- (i)
ax-unitL ax-unitR ax-whiskL ax-slide ax-whiskR ax-comp1 ax-comp2 : Schema
ax-unitL  = S.schema "X(1,ψ) = 1" (u ∷ ψ ∷ []) (adjacent u ψ 0 ∷ [])
              (chi (idT 1 u) ψ) (idT 2 (src (chi (idT 1 u) ψ)))
ax-unitR  = S.schema "X(φ,1) = 1" (φ ∷ w ∷ []) (adjacent φ w 0 ∷ [])
              (chi φ (idT 1 w)) (idT 2 (src (chi φ (idT 1 w))))
ax-whiskL = S.schema "X(e φ, ψ) = e X(φ, ψ)" (l ∷ x ∷ y ∷ []) (adjacent l x 0 ∷ adjacent x y 0 ∷ [])
              (chi (lft 1 2 l x) y) (lft 1 3 l (chi x y))
ax-slide  = S.schema "X(φ f, ψ) = X(φ, f ψ)" (x ∷ l ∷ y ∷ []) (adjacent x l 0 ∷ adjacent l y 0 ∷ [])
              (chi (rgt 1 2 x l) y) (chi x (lft 1 2 l y))
ax-whiskR = S.schema "X(φ, ψ h) = X(φ, ψ) h" (x ∷ y ∷ l ∷ []) (adjacent x y 0 ∷ adjacent y l 0 ∷ [])
              (chi x (rgt 1 2 y l)) (rgt 1 3 (chi x y) l)
ax-comp1  = S.schema "X(φ₁φ₂, ψ)" (a1 ∷ a2 ∷ b ∷ []) (adjacent a1 a2 1 ∷ adjacent a1 b 0 ∷ [])
              (chi (comp 2 a1 a2) b)
              (comp 3 (rgt 2 3 (chi a1 b) (rgt 1 2 a2 (tgt b))) (lft 2 3 (rgt 1 2 a1 (src b)) (chi a2 b)))
ax-comp2  = S.schema "X(φ, ψ₁ψ₂)" (a ∷ b1 ∷ b2 ∷ []) (adjacent b1 b2 1 ∷ adjacent a b1 0 ∷ [])
              (chi a (comp 2 b1 b2))
              (comp 3 (lft 2 3 (lft 1 2 (src a) b1) (chi a b2)) (rgt 2 3 (chi a b1) (lft 1 2 (tgt a) b2)))

-- (ii)
ax-exchange : Schema
ax-exchange = S.schema "exchange of 3-cells" (F ∷ G ∷ []) (adjacent F G 1 ∷ [])
                (comp 3 (lft 2 3 (src F) G) (rgt 2 3 F (tgt G)))
                (comp 3 (rgt 2 3 F (src G)) (lft 2 3 (tgt F) G))

-- (iii)
ax-natL ax-natR : Schema
ax-natL = S.schema "X natural in a 3-cell on the left" (A ∷ ψ ∷ []) (adjacent A ψ 0 ∷ [])
            (comp 3 (chi (src A) ψ) (rgt 2 3 (rgt 1 3 A (src ψ)) (lft 1 2 (tgt (tgt A)) ψ)))
            (comp 3 (lft 2 3 (lft 1 2 (src (src A)) ψ) (rgt 1 3 A (tgt ψ))) (chi (tgt A) ψ))
ax-natR = S.schema "X natural in a 3-cell on the right" (φ ∷ B ∷ []) (adjacent φ B 0 ∷ [])
            (comp 3 (rgt 2 3 (lft 1 3 (src φ) B) (rgt 1 2 φ (tgt (tgt B)))) (chi φ (tgt B)))
            (comp 3 (chi φ (src B)) (lft 2 3 (rgt 1 2 φ (src (src B))) (lft 1 3 (tgt φ) B)))

gray3 : List Schema
gray3 = ax-unitL ∷ ax-unitR ∷ ax-whiskL ∷ ax-slide ∷ ax-whiskR ∷ ax-comp1 ∷ ax-comp2 ∷
        ax-exchange ∷ ax-natL ∷ ax-natR ∷ []

------------------------------------------------------------------------
-- The definition.

module Def (P : Pres) (GS : GenSet) where
  open Models P GS
  open Statement P GS

  LaxGray3 : Model → Set
  LaxGray3 𝕄 = (∀ n {e} → (n <ℕ 3) ≡ true → e ∈L S.sesqui (suc n) → Satisfies 𝕄 e)
             × (∀ {e} → e ∈L gray3 → Satisfies 𝕄 e)

------------------------------------------------------------------------
-- The theorem.

private
  nth : ∀ {X : Set} → X → Nat → List X → X
  nth d _       []       = d
  nth d zero    (o ∷ _)  = o
  nth d (suc n) (_ ∷ os) = nth d n os

  len : ∀ {X : Set} → List X → Nat
  len []       = 0
  len (_ ∷ xs) = suc (len xs)

  nth-∈ : ∀ {X : Set} (d : X) k xs → T (k <ℕ len xs) → nth d k xs ∈L xs
  nth-∈ d zero    (o ∷ os) _ = here
  nth-∈ d (suc k) (o ∷ os) h = there (nth-∈ d k os h)

  dS : Schema
  dS = S.schema "" [] [] (v 0 "") (v 0 "")
  dO : OpSpec
  dO = S.opSpec "" [] [] (v 0 "") (v 0 "") (v 0 "")

-- The degree-4 comparison operations used: r, t, ι (compOps is
-- χ, r, t, ι, h).
deg4 : List OpSpec
deg4 = take3 S.compOps
  where
  take3 : List OpSpec → List OpSpec
  take3 (_ ∷ r ∷ t ∷ i ∷ _) = r ∷ t ∷ i ∷ []
  take3 _                   = []

In4 : OpSpec → Set
In4 o = o ∈L deg4

-- (public: used by CaTTExp.Uniform.HomSesq)
in4-op : ∀ {o} → In4 o → Pres.Op presP4ω o
in4-op here                 = inj₂ (there here)
in4-op (there here)         = inj₂ (there (there here))
in4-op (there (there here)) = inj₂ (there (there (there here)))

in4-ns : ∀ {o} → In4 o → isSelector o ≡ false
in4-ns here                         = refl
in4-ns (there here)                 = refl
in4-ns (there (there here))         = refl

P4 : Pres
P4 = trivialize presP4ω In4

module Theorem (GS : GenSet) where
  open Models P4 GS
  open Statement P4 GS
  open Def P4 GS

  private
    -- Satisfaction depends only on variables, guards and the two sides.
    transfer : ∀ {𝕄 : Model} (e e′ : Schema) →
               Schema.vars e ≡ Schema.vars e′ → Schema.guards e ≡ Schema.guards e′ →
               Schema.lhs e ≡ Schema.lhs e′ → Schema.rhs e ≡ Schema.rhs e′ →
               Satisfies 𝕄 e → Satisfies 𝕄 e′
    transfer (S.schema _ vs gs l r) (S.schema _ .vs .gs .l .r) refl refl refl refl s = s

    -- An equation of SigP's comparison layer holds in every model.
    viaCmp : ∀ (𝕄 : Model) k → T (k <ℕ len S.comparisons) → Satisfies 𝕄 (nth dS k S.comparisons)
    viaCmp 𝕄 k h ha hg = Model.sat-eq 𝕄 (inj₁ (inj₂ (inj₁ (nth-∈ dS k S.comparisons h)))) ha hg

    viaOuter : ∀ (𝕄 : Model) k → T (k <ℕ len S.outerEqs) → Satisfies 𝕄 (nth dS k S.outerEqs)
    viaOuter 𝕄 k h ha hg = Model.sat-eq 𝕄 (inj₁ (inj₂ (inj₂ (nth-∈ dS k S.outerEqs h)))) ha hg

    -- The faces of a trivialized degree-4 operation (index k in deg4).
    opFaces : OpSpec → Schema
    opFaces o = S.schema "" (OpSpec.args o) (OpSpec.guardsO o) (OpSpec.srcO o) (OpSpec.tgtO o)

  lax-gray : ∀ (𝕄 : Model) → LaxGray3 𝕄
  lax-gray 𝕄 = sesq , ax
    where
    open FacesM presP4ω In4 GS presP4ω-sesqui in4-op in4-ns 𝕄

    sesq : ∀ n {e} → (n <ℕ 3) ≡ true → e ∈L S.sesqui (suc n) → Satisfies 𝕄 e
    sesq n _ m ha hg = Model.sat-eq 𝕄 (inj₁ (inj₁ (n , m))) ha hg

    -- r = nth 0 deg4, t = nth 1, ι = nth 2.
    faces : ∀ k (h : T (k <ℕ 3)) → Satisfies 𝕄 (opFaces (nth dO k deg4))
    faces zero          _ {σ} ha hg = faces-agreeM {o = nth dO 0 deg4} {σ = σ} {m = 3} here ha hg refl refl refl
    faces (suc zero)    _ {σ} ha hg = faces-agreeM {o = nth dO 1 deg4} {σ = σ} {m = 3} (there here) ha hg refl refl refl
    faces (suc (suc zero)) _ {σ} ha hg = faces-agreeM {o = nth dO 2 deg4} {σ = σ} {m = 3} (there (there here)) ha hg refl refl refl

    ax : ∀ {e} → e ∈L gray3 → Satisfies 𝕄 e
    ax here = transfer {𝕄 = 𝕄} (nth dS 0 S.comparisons) ax-unitL refl refl refl refl (viaCmp 𝕄 0 tt)
    ax (there here) = transfer {𝕄 = 𝕄} (nth dS 1 S.comparisons) ax-unitR refl refl refl refl (viaCmp 𝕄 1 tt)
    ax (there (there here)) = transfer {𝕄 = 𝕄} (nth dS 10 S.comparisons) ax-whiskL refl refl refl refl (viaCmp 𝕄 10 tt)
    ax (there (there (there here))) = transfer {𝕄 = 𝕄} (nth dS 11 S.comparisons) ax-slide refl refl refl refl (viaCmp 𝕄 11 tt)
    ax (there (there (there (there here)))) = transfer {𝕄 = 𝕄} (nth dS 12 S.comparisons) ax-whiskR refl refl refl refl (viaCmp 𝕄 12 tt)
    ax (there (there (there (there (there here))))) = transfer {𝕄 = 𝕄} (nth dS 0 S.outerEqs) ax-comp1 refl refl refl refl (viaOuter 𝕄 0 tt)
    ax (there (there (there (there (there (there here)))))) = transfer {𝕄 = 𝕄} (nth dS 1 S.outerEqs) ax-comp2 refl refl refl refl (viaOuter 𝕄 1 tt)
    ax (there (there (there (there (there (there (there here))))))) =
      transfer {𝕄 = 𝕄} (opFaces (nth dO 2 deg4)) ax-exchange refl refl refl refl (faces 2 tt)
    ax (there (there (there (there (there (there (there (there here)))))))) =
      transfer {𝕄 = 𝕄} (opFaces (nth dO 0 deg4)) ax-natL refl refl refl refl (faces 0 tt)
    ax (there (there (there (there (there (there (there (there (there here))))))))) =
      transfer {𝕄 = 𝕄} (opFaces (nth dO 1 deg4)) ax-natR refl refl refl refl (faces 1 tt)
