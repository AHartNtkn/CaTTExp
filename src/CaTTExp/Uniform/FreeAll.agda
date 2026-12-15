------------------------------------------------------------------------
-- The free algebra of an all-degree presentation on a computad, and
-- its closure under substitution of cells for generators (requirement
-- 5 of spec/02-lax-core.md §2.3), in every degree.
--
-- CaTTExp.Uniform.FreeP gives the free algebra of a presentation whose
-- operations and equation schemas are FINITE lists, on generators whose
-- faces are generators (a pasting diagram). This module generalises
-- both:
--
--   * a presentation is a pair of families (predicates) `Op`, `Eq` on
--     SigP's raw operation specs and schemas, so it can contain SigP's
--     sesquicategory structure `sesquiOps n`, `sesqui n` for EVERY n;
--   * generators are indexed by Nat and carry arbitrary faces (`gs`,
--     `gt`), which are themselves cells of the algebra, so the
--     generators of an arbitrary CaTT context (a computad) can be used.
--
-- Raw cells are `FTm`: SigP's term syntax with generators `gen d i` (a
-- generator i of dimension d) instead of schema variables. The two
-- judgments are FreeP's, verbatim up to these changes:
--
--   Typed x    x is a defined cell;
--   x ≐ y      x and y are equal cells.
--
-- Equality is an inductive relation: derivations are evidence. Nothing
-- here decides it. (Equality in F_V is not known to be decidable in
-- general, ledger E15(a); F_{V+Split} is decidable on paper, spec §2.3.)
--
-- Proved here, for every presentation whose operations are not bare
-- variables (`OpsNV`):
--
--   Subst.typed⊛ / dim⊛ / ≐⊛ : a map θ of generators to cells that
--       respects dimensions, typing and faces extends to all cells and
--       preserves typing, dimension and equality (requirement 5: closure
--       under substitution of cells for generators). The proof is by
--       induction on the two judgments, in every degree.
--   Models / Soundness : FreeP's model interface and soundness theorem,
--       for families.
--
-- `presP4ω` is a concrete presentation: SigP's sesquicategory structure
-- in every degree n ≥ 1, plus SigP's comparison operations and
-- equations (through degree 4 (directed `rules` excluded), the transcription of
-- scripts/e6/reachability_theory.py). It is NOT the full presentation
-- of V: V has comparison operations in every degree (an elementary
-- interchanger for every pair k < l, spec §2.3), and those beyond
-- degree 4 are not transcribed in the repo. `HasSesqui P` says that P
-- contains the sesquicategory structure in every degree; that is all
-- CaTTExp.Surface.WhiskerFree uses, so its results hold for V + S, for
-- any S, as soon as V + S is given as such a presentation.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Join.Finite using (_∈L_; here; there)
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂)
open import Agda.Builtin.String using (String)
import CaTTExp.Uniform.SigP as S
open S using (CmpOp; Tag; OpSpec; opSpec; Schema; schema; Guard; cmpDim)

module CaTTExp.Uniform.FreeAll where

------------------------------------------------------------------------
-- Raw cells.

data FTm : Set where
  gen  : Nat → Nat → FTm                 -- gen d i: generator i, of dimension d
  sF   : Nat → FTm → FTm
  tF   : Nat → FTm → FTm
  idT  : Nat → FTm → FTm
  comp : Nat → FTm → FTm → FTm
  lft  : Nat → Nat → FTm → FTm → FTm
  rgt  : Nat → Nat → FTm → FTm → FTm
  cmp  : CmpOp → FTm → FTm → FTm
  opT  : Tag → FTm → FTm → FTm

dimF : FTm → Nat
dimF (gen d _)       = d
dimF (sF n _)        = n ∸ 1
dimF (tF n _)        = n ∸ 1
dimF (idT n _)       = suc n
dimF (comp n _ _)    = n
dimF (lft _ n _ _)   = n
dimF (rgt _ n _ _)   = n
dimF (cmp o _ _)     = cmpDim o
dimF (opT t _ _)     = suc (S.tagBase t)

------------------------------------------------------------------------
-- Instantiating schema variables.

Sub : Set
Sub = String → FTm

sub : Sub → S.Tm → FTm
sub σ (S.v _ x)       = σ x
sub σ (S.sF n x)      = sF n (sub σ x)
sub σ (S.tF n x)      = tF n (sub σ x)
sub σ (S.idT n x)     = idT n (sub σ x)
sub σ (S.comp n x y)  = comp n (sub σ x) (sub σ y)
sub σ (S.lft k n x y) = lft k n (sub σ x) (sub σ y)
sub σ (S.rgt k n x y) = rgt k n (sub σ x) (sub σ y)
sub σ (S.cmp o x y)   = cmp o (sub σ x) (sub σ y)
sub σ (S.opT t x y)   = opT t (sub σ x) (sub σ y)

varName : S.Tm → String
varName (S.v _ x) = x
varName _         = ""

isSelector : OpSpec → Bool
isSelector o = sel (OpSpec.applied o)
  where sel : S.Tm → Bool
        sel (S.sF _ _) = true
        sel (S.tF _ _) = true
        sel _          = false

-- A schema term that is not a bare variable.
NonVar : S.Tm → Set
NonVar (S.v _ _) = ⊥
NonVar _         = ⊤

------------------------------------------------------------------------
-- Presentations and generators.

record Pres : Set₁ where
  field
    Op : OpSpec → Set
    Eq : Schema → Set

-- Every operation's result is an operation application, never a bare
-- variable (true of every SigP operation; needed for `dim⊛`).
OpsNV : Pres → Set
OpsNV P = ∀ {o} → Pres.Op P o → NonVar (OpSpec.applied o)

record GenSet : Set₁ where
  field
    G  : Nat → Nat → Set     -- G d i: i is a generator of dimension d
    gs : Nat → FTm           -- its source (used when d ≥ 1)
    gt : Nat → FTm           -- its target

------------------------------------------------------------------------
-- The two judgments.

module Free (P : Pres) (GS : GenSet) where
  open Pres P
  open GenSet GS

  data Typed : FTm → Set
  data _≐_   : FTm → FTm → Set
  infix 3 _≐_

  ArgsOK : Sub → List S.Tm → Set
  ArgsOK σ as = ∀ {a} → a ∈L as → Typed (σ (varName a)) × (dimF (σ (varName a)) ≡ S.dim a)

  GuardsOK : Sub → List Guard → Set
  GuardsOK σ gs′ = ∀ {g} → g ∈L gs′ → sub σ (fst g) ≐ sub σ (snd g)

  data Typed where
    t-gen : ∀ {d i} → G d i → Typed (gen d i)
    t-s   : ∀ {n x} → Typed x → dimF x ≡ suc n → Typed (sF (suc n) x)
    t-t   : ∀ {n x} → Typed x → dimF x ≡ suc n → Typed (tF (suc n) x)
    t-op  : ∀ {o σ} → Op o → isSelector o ≡ false →
            ArgsOK σ (OpSpec.args o) → GuardsOK σ (OpSpec.guardsO o) →
            Typed (sub σ (OpSpec.applied o))

  data _≐_ where
    ≐-refl  : ∀ {x} → Typed x → x ≐ x
    ≐-sym   : ∀ {x y} → x ≐ y → y ≐ x
    ≐-trans : ∀ {x y z} → x ≐ y → y ≐ z → x ≐ z
    ≐-s     : ∀ {n x y} → x ≐ y → sF n x ≐ sF n y
    ≐-t     : ∀ {n x y} → x ≐ y → tF n x ≐ tF n y
    ≐-op    : ∀ {o σ τ} → Op o → isSelector o ≡ false →
              ArgsOK σ (OpSpec.args o) → GuardsOK σ (OpSpec.guardsO o) →
              ArgsOK τ (OpSpec.args o) → GuardsOK τ (OpSpec.guardsO o) →
              (∀ {a} → a ∈L OpSpec.args o → σ (varName a) ≐ τ (varName a)) →
              sub σ (OpSpec.applied o) ≐ sub τ (OpSpec.applied o)
    ≐-eq    : ∀ {e σ} → Eq e →
              ArgsOK σ (Schema.vars e) → GuardsOK σ (Schema.guards e) →
              sub σ (Schema.lhs e) ≐ sub σ (Schema.rhs e)
    ≐-src   : ∀ {o σ} → Op o → isSelector o ≡ false →
              ArgsOK σ (OpSpec.args o) → GuardsOK σ (OpSpec.guardsO o) →
              sF (S.dim (OpSpec.applied o)) (sub σ (OpSpec.applied o)) ≐ sub σ (OpSpec.srcO o)
    ≐-tgt   : ∀ {o σ} → Op o → isSelector o ≡ false →
              ArgsOK σ (OpSpec.args o) → GuardsOK σ (OpSpec.guardsO o) →
              tF (S.dim (OpSpec.applied o)) (sub σ (OpSpec.applied o)) ≐ sub σ (OpSpec.tgtO o)
    ≐-gsrc  : ∀ {n i} → G (suc n) i → sF (suc n) (gen (suc n) i) ≐ gs i
    ≐-gtgt  : ∀ {n i} → G (suc n) i → tF (suc n) (gen (suc n) i) ≐ gt i

------------------------------------------------------------------------
-- Substituting cells for generators.

infixr 9 _⊛_
_⊛_ : (Nat → FTm) → FTm → FTm
θ ⊛ gen _ i       = θ i
θ ⊛ sF n x        = sF n (θ ⊛ x)
θ ⊛ tF n x        = tF n (θ ⊛ x)
θ ⊛ idT n x       = idT n (θ ⊛ x)
θ ⊛ comp n x y    = comp n (θ ⊛ x) (θ ⊛ y)
θ ⊛ lft k n x y   = lft k n (θ ⊛ x) (θ ⊛ y)
θ ⊛ rgt k n x y   = rgt k n (θ ⊛ x) (θ ⊛ y)
θ ⊛ cmp o x y     = cmp o (θ ⊛ x) (θ ⊛ y)
θ ⊛ opT t x y     = opT t (θ ⊛ x) (θ ⊛ y)

-- Schema terms contain no generators, so substitution commutes with
-- instantiation.
⊛-sub : ∀ θ σ t → θ ⊛ sub σ t ≡ sub (λ s → θ ⊛ σ s) t
⊛-sub θ σ (S.v _ x)       = refl
⊛-sub θ σ (S.sF n x)      = cong (sF n) (⊛-sub θ σ x)
⊛-sub θ σ (S.tF n x)      = cong (tF n) (⊛-sub θ σ x)
⊛-sub θ σ (S.idT n x)     = cong (idT n) (⊛-sub θ σ x)
⊛-sub θ σ (S.comp n x y)  = cong₂ (comp n) (⊛-sub θ σ x) (⊛-sub θ σ y)
⊛-sub θ σ (S.lft k n x y) = cong₂ (lft k n) (⊛-sub θ σ x) (⊛-sub θ σ y)
⊛-sub θ σ (S.rgt k n x y) = cong₂ (rgt k n) (⊛-sub θ σ x) (⊛-sub θ σ y)
⊛-sub θ σ (S.cmp o x y)   = cong₂ (cmp o) (⊛-sub θ σ x) (⊛-sub θ σ y)
⊛-sub θ σ (S.opT t x y)   = cong₂ (opT t) (⊛-sub θ σ x) (⊛-sub θ σ y)

⊛-⊛ : ∀ θ φ x → θ ⊛ (φ ⊛ x) ≡ (λ i → θ ⊛ φ i) ⊛ x
⊛-⊛ θ φ (gen _ i)     = refl
⊛-⊛ θ φ (sF n x)      = cong (sF n) (⊛-⊛ θ φ x)
⊛-⊛ θ φ (tF n x)      = cong (tF n) (⊛-⊛ θ φ x)
⊛-⊛ θ φ (idT n x)     = cong (idT n) (⊛-⊛ θ φ x)
⊛-⊛ θ φ (comp n x y)  = cong₂ (comp n) (⊛-⊛ θ φ x) (⊛-⊛ θ φ y)
⊛-⊛ θ φ (lft k n x y) = cong₂ (lft k n) (⊛-⊛ θ φ x) (⊛-⊛ θ φ y)
⊛-⊛ θ φ (rgt k n x y) = cong₂ (rgt k n) (⊛-⊛ θ φ x) (⊛-⊛ θ φ y)
⊛-⊛ θ φ (cmp o x y)   = cong₂ (cmp o) (⊛-⊛ θ φ x) (⊛-⊛ θ φ y)
⊛-⊛ θ φ (opT t x y)   = cong₂ (opT t) (⊛-⊛ θ φ x) (⊛-⊛ θ φ y)

-- ⊛ only reads θ at the generators that occur.
data GensBelow (m : Nat) : FTm → Set where
  gb-gen  : ∀ {d i} → T (i <ℕ m) → GensBelow m (gen d i)
  gb-s    : ∀ {n x} → GensBelow m x → GensBelow m (sF n x)
  gb-t    : ∀ {n x} → GensBelow m x → GensBelow m (tF n x)
  gb-id   : ∀ {n x} → GensBelow m x → GensBelow m (idT n x)
  gb-comp : ∀ {n x y} → GensBelow m x → GensBelow m y → GensBelow m (comp n x y)
  gb-lft  : ∀ {k n x y} → GensBelow m x → GensBelow m y → GensBelow m (lft k n x y)
  gb-rgt  : ∀ {k n x y} → GensBelow m x → GensBelow m y → GensBelow m (rgt k n x y)
  gb-cmp  : ∀ {o x y} → GensBelow m x → GensBelow m y → GensBelow m (cmp o x y)
  gb-opT  : ∀ {t x y} → GensBelow m x → GensBelow m y → GensBelow m (opT t x y)

⊛-ext : ∀ {m θ φ x} → (∀ i → T (i <ℕ m) → θ i ≡ φ i) → GensBelow m x → θ ⊛ x ≡ φ ⊛ x
⊛-ext e (gb-gen p)    = e _ p
⊛-ext e (gb-s g)      = cong (sF _) (⊛-ext e g)
⊛-ext e (gb-t g)      = cong (tF _) (⊛-ext e g)
⊛-ext e (gb-id g)     = cong (idT _) (⊛-ext e g)
⊛-ext e (gb-comp g h) = cong₂ (comp _) (⊛-ext e g) (⊛-ext e h)
⊛-ext e (gb-lft g h)  = cong₂ (lft _ _) (⊛-ext e g) (⊛-ext e h)
⊛-ext e (gb-rgt g h)  = cong₂ (rgt _ _) (⊛-ext e g) (⊛-ext e h)
⊛-ext e (gb-cmp g h)  = cong₂ (cmp _) (⊛-ext e g) (⊛-ext e h)
⊛-ext e (gb-opT g h)  = cong₂ (opT _) (⊛-ext e g) (⊛-ext e h)

------------------------------------------------------------------------
-- Requirement 5: closure under substitution of cells for generators.

module Subst (P : Pres) (nv : OpsNV P) (GS HS : GenSet) (θ : Nat → FTm)
  (θ-typed : ∀ {d i} → GenSet.G GS d i → Free.Typed P HS (θ i))
  (θ-dim   : ∀ {d i} → GenSet.G GS d i → dimF (θ i) ≡ d)
  (θ-src   : ∀ {n i} → GenSet.G GS (suc n) i →
             Free._≐_ P HS (sF (suc n) (θ i)) (θ ⊛ GenSet.gs GS i))
  (θ-tgt   : ∀ {n i} → GenSet.G GS (suc n) i →
             Free._≐_ P HS (tF (suc n) (θ i)) (θ ⊛ GenSet.gt GS i))
  where
  open Pres P
  module A = Free P GS
  module B = Free P HS
  open A using (Typed; _≐_; t-gen; t-s; t-t; t-op;
                ≐-refl; ≐-sym; ≐-trans; ≐-s; ≐-t; ≐-op; ≐-eq; ≐-src; ≐-tgt; ≐-gsrc; ≐-gtgt)

  θσ : Sub → Sub
  θσ σ s = θ ⊛ σ s

  private
    -- the dimension of an instantiated non-variable schema term does
    -- not depend on the instantiation
    dim-sub-nv : ∀ σ σ′ t → NonVar t → dimF (sub σ t) ≡ dimF (sub σ′ t)
    dim-sub-nv σ σ′ (S.v _ _)       ()
    dim-sub-nv σ σ′ (S.sF n x)      _ = refl
    dim-sub-nv σ σ′ (S.tF n x)      _ = refl
    dim-sub-nv σ σ′ (S.idT n x)     _ = refl
    dim-sub-nv σ σ′ (S.comp n x y)  _ = refl
    dim-sub-nv σ σ′ (S.lft k n x y) _ = refl
    dim-sub-nv σ σ′ (S.rgt k n x y) _ = refl
    dim-sub-nv σ σ′ (S.cmp o x y)   _ = refl
    dim-sub-nv σ σ′ (S.opT t x y)   _ = refl

  typed⊛ : ∀ {x} → Typed x → B.Typed (θ ⊛ x)
  dim⊛   : ∀ {x} → Typed x → dimF (θ ⊛ x) ≡ dimF x
  ≐⊛     : ∀ {x y} → x ≐ y → B._≐_ (θ ⊛ x) (θ ⊛ y)
  args⊛  : ∀ {σ as} → A.ArgsOK σ as → B.ArgsOK (θσ σ) as
  guards⊛ : ∀ {σ gs} → A.GuardsOK σ gs → B.GuardsOK (θσ σ) gs

  typed⊛ (t-gen g)     = θ-typed g
  typed⊛ (t-s d e)     = B.t-s (typed⊛ d) (trans (dim⊛ d) e)
  typed⊛ (t-t d e)     = B.t-t (typed⊛ d) (trans (dim⊛ d) e)
  typed⊛ (t-op {o} {σ} m ns ha hg) =
    subst B.Typed (sym (⊛-sub θ σ (OpSpec.applied o))) (B.t-op m ns (args⊛ {σ} ha) (guards⊛ {σ} hg))

  dim⊛ (t-gen g)     = θ-dim g
  dim⊛ (t-s d e)     = refl
  dim⊛ (t-t d e)     = refl
  dim⊛ (t-op {o} {σ} m ns ha hg) =
    trans (cong dimF (⊛-sub θ σ (OpSpec.applied o)))
          (dim-sub-nv (θσ σ) σ (OpSpec.applied o) (nv m))

  args⊛ ha k = typed⊛ (fst (ha k)) , trans (dim⊛ (fst (ha k))) (snd (ha k))

  guards⊛ {σ} hg {g} k =
    subst₂ B._≐_ (⊛-sub θ σ (fst g)) (⊛-sub θ σ (snd g)) (≐⊛ (hg k))
    where
    subst₂ : ∀ {A : Set} (R : A → A → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → R a b → R a′ b′
    subst₂ R refl refl r = r

  ≐⊛ (≐-refl d)       = B.≐-refl (typed⊛ d)
  ≐⊛ (≐-sym p)        = B.≐-sym (≐⊛ p)
  ≐⊛ (≐-trans p q)    = B.≐-trans (≐⊛ p) (≐⊛ q)
  ≐⊛ (≐-s p)          = B.≐-s (≐⊛ p)
  ≐⊛ (≐-t p)          = B.≐-t (≐⊛ p)
  ≐⊛ (≐-op {o} {σ} {τ} m ns ha hg hb hh pw) =
    subst₂ B._≐_ (sym (⊛-sub θ σ (OpSpec.applied o))) (sym (⊛-sub θ τ (OpSpec.applied o)))
      (B.≐-op m ns (args⊛ {σ} ha) (guards⊛ {σ} hg) (args⊛ {τ} hb) (guards⊛ {τ} hh) (λ k → ≐⊛ (pw k)))
    where
    subst₂ : ∀ {A : Set} (R : A → A → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → R a b → R a′ b′
    subst₂ R refl refl r = r
  ≐⊛ (≐-eq {e} {σ} m ha hg) =
    subst₂ B._≐_ (sym (⊛-sub θ σ (Schema.lhs e))) (sym (⊛-sub θ σ (Schema.rhs e)))
      (B.≐-eq m (args⊛ {σ} ha) (guards⊛ {σ} hg))
    where
    subst₂ : ∀ {A : Set} (R : A → A → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → R a b → R a′ b′
    subst₂ R refl refl r = r
  ≐⊛ (≐-src {o} {σ} m ns ha hg) =
    subst₂ B._≐_ (cong (sF _) (sym (⊛-sub θ σ (OpSpec.applied o)))) (sym (⊛-sub θ σ (OpSpec.srcO o)))
      (B.≐-src m ns (args⊛ {σ} ha) (guards⊛ {σ} hg))
    where
    subst₂ : ∀ {A : Set} (R : A → A → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → R a b → R a′ b′
    subst₂ R refl refl r = r
  ≐⊛ (≐-tgt {o} {σ} m ns ha hg) =
    subst₂ B._≐_ (cong (tF _) (sym (⊛-sub θ σ (OpSpec.applied o)))) (sym (⊛-sub θ σ (OpSpec.tgtO o)))
      (B.≐-tgt m ns (args⊛ {σ} ha) (guards⊛ {σ} hg))
    where
    subst₂ : ∀ {A : Set} (R : A → A → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → R a b → R a′ b′
    subst₂ R refl refl r = r
  ≐⊛ (≐-gsrc g)       = θ-src g
  ≐⊛ (≐-gtgt g)       = θ-tgt g

------------------------------------------------------------------------
-- Models and soundness (FreeP.Models, for families).

module Models (P : Pres) (GS : GenSet) where
  open Pres P
  open GenSet GS
  open Free P GS

  Defined : ∀ {M : Set} → Maybe M → Set
  Defined m = T (is-just m)

  Lift : ∀ {M : Set} → (M → M → Set) → Maybe M → Maybe M → Set
  Lift R nothing  nothing  = ⊤
  Lift R (just a) (just b) = R a b
  Lift R _        _        = ⊥

  record Model : Set₁ where
    field
      M       : Set
      _≈_     : M → M → Set
      ≈-refl  : ∀ {a} → a ≈ a
      ≈-sym   : ∀ {a b} → a ≈ b → b ≈ a
      ≈-trans : ∀ {a b c} → a ≈ b → b ≈ c → a ≈ c
      ev      : FTm → Maybe M

    _≈M_ : Maybe M → Maybe M → Set
    _≈M_ = Lift _≈_

    ArgsM : Sub → List S.Tm → Set
    ArgsM σ as = ∀ {a} → a ∈L as → Defined (ev (σ (varName a))) × (dimF (σ (varName a)) ≡ S.dim a)

    GuardsM : Sub → List Guard → Set
    GuardsM σ gs′ = ∀ {g} → g ∈L gs′ → ev (sub σ (fst g)) ≈M ev (sub σ (snd g))

    field
      def-gen  : ∀ {d i} → G d i → Defined (ev (gen d i))
      def-s    : ∀ {n x} → Defined (ev x) → dimF x ≡ suc n → Defined (ev (sF (suc n) x))
      def-t    : ∀ {n x} → Defined (ev x) → dimF x ≡ suc n → Defined (ev (tF (suc n) x))
      def-op   : ∀ {o σ} → Op o → isSelector o ≡ false →
                 ArgsM σ (OpSpec.args o) → GuardsM σ (OpSpec.guardsO o) →
                 Defined (ev (sub σ (OpSpec.applied o)))
      cong-s   : ∀ {n x y} → ev x ≈M ev y → ev (sF n x) ≈M ev (sF n y)
      cong-t   : ∀ {n x y} → ev x ≈M ev y → ev (tF n x) ≈M ev (tF n y)
      cong-op  : ∀ {o σ τ} → Op o →
                 (∀ {a} → a ∈L OpSpec.args o → ev (σ (varName a)) ≈M ev (τ (varName a))) →
                 ev (sub σ (OpSpec.applied o)) ≈M ev (sub τ (OpSpec.applied o))
      sat-eq   : ∀ {e σ} → Eq e → ArgsM σ (Schema.vars e) → GuardsM σ (Schema.guards e) →
                 ev (sub σ (Schema.lhs e)) ≈M ev (sub σ (Schema.rhs e))
      sat-src  : ∀ {o σ} → Op o → isSelector o ≡ false →
                 ArgsM σ (OpSpec.args o) → GuardsM σ (OpSpec.guardsO o) →
                 ev (sF (S.dim (OpSpec.applied o)) (sub σ (OpSpec.applied o))) ≈M ev (sub σ (OpSpec.srcO o))
      sat-tgt  : ∀ {o σ} → Op o → isSelector o ≡ false →
                 ArgsM σ (OpSpec.args o) → GuardsM σ (OpSpec.guardsO o) →
                 ev (tF (S.dim (OpSpec.applied o)) (sub σ (OpSpec.applied o))) ≈M ev (sub σ (OpSpec.tgtO o))
      sat-gsrc : ∀ {n i} → G (suc n) i → ev (sF (suc n) (gen (suc n) i)) ≈M ev (gs i)
      sat-gtgt : ∀ {n i} → G (suc n) i → ev (tF (suc n) (gen (suc n) i)) ≈M ev (gt i)

    ≈M-refl : ∀ {m} → Defined m → m ≈M m
    ≈M-refl {just a} _ = ≈-refl

    ≈M-sym : ∀ {m m′} → m ≈M m′ → m′ ≈M m
    ≈M-sym {nothing} {nothing} _ = tt
    ≈M-sym {just a}  {just b}  e = ≈-sym e

    ≈M-trans : ∀ {m m′ m″} → m ≈M m′ → m′ ≈M m″ → m ≈M m″
    ≈M-trans {nothing} {nothing} {nothing} _ _ = tt
    ≈M-trans {just a}  {just b}  {just c}  e f = ≈-trans e f

  module Soundness (𝕄 : Model) where
    open Model 𝕄

    typed-def : ∀ {x} → Typed x → Defined (ev x)
    sound     : ∀ {x y} → x ≐ y → ev x ≈M ev y

    typed-def (t-gen m)          = def-gen m
    typed-def (t-s d e)          = def-s (typed-def d) e
    typed-def (t-t d e)          = def-t (typed-def d) e
    typed-def (t-op m ns ha hg)  = def-op m ns (λ k → typed-def (fst (ha k)) , snd (ha k)) (λ k → sound (hg k))

    sound (≐-refl d)                    = ≈M-refl (typed-def d)
    sound (≐-sym {x} {y} d)             = ≈M-sym {ev x} {ev y} (sound d)
    sound (≐-trans {x} {y} {z} d e)     = ≈M-trans {ev x} {ev y} {ev z} (sound d) (sound e)
    sound (≐-s d)                       = cong-s (sound d)
    sound (≐-t d)                       = cong-t (sound d)
    sound (≐-op m ns ha hg hb hh pw)    = cong-op m (λ k → sound (pw k))
    sound (≐-eq m ha hg)                = sat-eq m (λ k → typed-def (fst (ha k)) , snd (ha k)) (λ k → sound (hg k))
    sound (≐-src m ns ha hg)            = sat-src m ns (λ k → typed-def (fst (ha k)) , snd (ha k)) (λ k → sound (hg k))
    sound (≐-tgt m ns ha hg)            = sat-tgt m ns (λ k → typed-def (fst (ha k)) , snd (ha k)) (λ k → sound (hg k))
    sound (≐-gsrc m)                    = sat-gsrc m
    sound (≐-gtgt m)                    = sat-gtgt m

    separate : ∀ {x y} → ¬ (ev x ≈M ev y) → ¬ (x ≐ y)
    separate ne d = ne (sound d)

------------------------------------------------------------------------
-- Presentations containing the sesquicategory structure in every
-- degree, and the concrete presentation presP4ω.

HasSesqui : Pres → Set
HasSesqui P = (∀ n {o} → o ∈L S.sesquiOps (suc n) → Pres.Op P o)
            × (∀ n {e} → e ∈L S.sesqui (suc n) → Pres.Eq P e)

presP4ω : Pres
presP4ω = record
  { Op = λ o → (Σ Nat λ n → o ∈L S.sesquiOps (suc n)) ⊎ (o ∈L S.compOps)
  ; Eq = λ e → (Σ Nat λ n → e ∈L S.sesqui (suc n)) ⊎ ((e ∈L S.comparisons) ⊎ (e ∈L S.outerEqs))
  }

presP4ω-sesqui : HasSesqui presP4ω
presP4ω-sesqui = (λ n m → inj₁ (n , m)) , (λ n m → inj₁ (n , m))

-- The top-cut elementary square on m-cells, for every m ≥ 2
-- (`S.squareOp m`, applied as `opT (sqT m) F G`; m = 4 is δ).
IsSquare : S.OpSpec → Set
IsSquare o = Σ Nat (λ k → o ≡ S.squareOp (suc (suc k)))

-- presP4ω plus the ten degree-5 operations of SigP.ruleOps (W, N_L,
-- N_R, U_r, U_t, h₁, H_L, H_R, K, J) and the top-cut squares IsSquare
-- in every degree ≥ 2 (δ = squareOp 4); S50 (b); no equations added yet.
presP5ω : Pres
presP5ω = record
  { Op = λ o → Pres.Op presP4ω o ⊎ (o ∈L S.ruleOps ⊎ IsSquare o)
  ; Eq = Pres.Eq presP4ω
  }

presP5ω-sesqui : HasSesqui presP5ω
presP5ω-sesqui = (λ n m → inj₁ (inj₁ (n , m))) , (λ n m → inj₁ (n , m))

-- Adding equations (a set S of laws: V + S) keeps the sesquicategory
-- structure.
withEqs : Pres → (Schema → Set) → Pres
withEqs P E = record { Op = Pres.Op P ; Eq = λ e → Pres.Eq P e ⊎ E e }

withEqs-sesqui : ∀ P E → HasSesqui P → HasSesqui (withEqs P E)
withEqs-sesqui P E (ho , he) = ho , (λ n m → inj₁ (he n m))

------------------------------------------------------------------------
-- List membership in SigP's families.

∈-++ˡ : ∀ {A : Set} {z : A} {xs} ys → z ∈L xs → z ∈L (xs ++ ys)
∈-++ˡ ys here      = here
∈-++ˡ ys (there m) = there (∈-++ˡ ys m)

∈-++ʳ : ∀ {A : Set} {z : A} xs {ys} → z ∈L ys → z ∈L (xs ++ ys)
∈-++ʳ []       m = m
∈-++ʳ (x ∷ xs) m = there (∈-++ʳ xs m)

∈-++⁻ : ∀ {A : Set} {z : A} xs {ys} → z ∈L (xs ++ ys) → (z ∈L xs) ⊎ (z ∈L ys)
∈-++⁻ []       m         = inj₂ m
∈-++⁻ (x ∷ xs) here      = inj₁ here
∈-++⁻ (x ∷ xs) (there m) with ∈-++⁻ xs m
... | inj₁ p = inj₁ (there p)
... | inj₂ q = inj₂ q

∈-concatMap⁺ : ∀ {A B : Set} (f : A → List B) {x : A} {xs} {z : B} →
               x ∈L xs → z ∈L f x → z ∈L S.concatMapS f xs
∈-concatMap⁺ f {xs = x ∷ xs} here      m = ∈-++ˡ (S.concatMapS f xs) m
∈-concatMap⁺ f {xs = y ∷ xs} (there p) m = ∈-++ʳ (f y) (∈-concatMap⁺ f p m)

∈-concatMap⁻ : ∀ {A B : Set} (f : A → List B) xs {z : B} →
               z ∈L S.concatMapS f xs → Σ A λ x → (x ∈L xs) × (z ∈L f x)
∈-concatMap⁻ f []       ()
∈-concatMap⁻ f (x ∷ xs) m with ∈-++⁻ (f x) m
... | inj₁ p = x , here , p
... | inj₂ q with ∈-concatMap⁻ f xs q
...   | y , py , qy = y , there py , qy

-- i + j ∈ upFrom k i for j < k.
∈-upFrom : ∀ k i j → T (j <ℕ k) → (j + i) ∈L S.upFrom k i
∈-upFrom (suc k) i zero    _ = here
∈-upFrom (suc k) i (suc j) p = there (subst (_∈L S.upFrom k (suc i)) (+-suc j i) (∈-upFrom k (suc i) j p))
  where
  +-suc : ∀ a b → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

presP4ω-nv : OpsNV presP4ω
presP4ω-nv (inj₁ (n , here))                         = tt
presP4ω-nv (inj₁ (n , there here))                   = tt
presP4ω-nv (inj₁ (n , there (there here)))           = tt
presP4ω-nv (inj₁ (n , there (there (there here))))   = tt
presP4ω-nv (inj₁ (n , there (there (there (there m))))) with ∈-concatMap⁻ (S.sesquiActOps (suc n)) (S.upFrom n 1) m
... | k , _ , here       = tt
... | k , _ , there here = tt
presP4ω-nv (inj₂ here)                                     = tt
presP4ω-nv (inj₂ (there here))                             = tt
presP4ω-nv (inj₂ (there (there here)))                     = tt
presP4ω-nv (inj₂ (there (there (there here))))             = tt
presP4ω-nv (inj₂ (there (there (there (there here)))))     = tt

withEqs-nv : ∀ P E → OpsNV P → OpsNV (withEqs P E)
withEqs-nv P E nv = nv

------------------------------------------------------------------------
-- Iterated faces and whiskers of raw cells (used by FreeUnit and
-- Surface.WhiskerFree).

fstep : Bool → Nat → FTm → FTm
fstep true  = tF
fstep false = sF

-- fs b e m Y: e face steps (targets if b) from an m-cell Y.
fs : Bool → Nat → Nat → FTm → FTm
fs b zero    m Y = Y
fs b (suc e) m Y = fs b e (m ∸ 1) (fstep b m Y)

-- the k-target / k-source face of a (j + k + 1)-cell
tface sface : Nat → Nat → FTm → FTm
tface k j X = fs true  (suc j) (suc j + k) X
sface k j X = fs false (suc j) (suc j + k) X

-- X ▹ₖ Q for an (j + k + 1)-cell X and a (k+1)-cell Q: the composite
-- comp_{k+1} if j = 0, else the right action right_{k+1,n}.
wR : Nat → Nat → FTm → FTm → FTm
wR k zero    X Q = comp (suc k) X Q
wR k (suc j) X Q = rgt (suc k) (suc (suc j + k)) X Q

-- Q ◃ₖ C: comp_{k+1} if j = 0, else the left action left_{k+1,n}.
wL : Nat → Nat → FTm → FTm → FTm
wL k zero    Q C = comp (suc k) Q C
wL k (suc j) Q C = lft (suc k) (suc (suc j + k)) Q C

wR-⊛ : ∀ θ k j X Q → θ ⊛ wR k j X Q ≡ wR k j (θ ⊛ X) (θ ⊛ Q)
wR-⊛ θ k zero    X Q = refl
wR-⊛ θ k (suc j) X Q = refl

wL-⊛ : ∀ θ k j Q C → θ ⊛ wL k j Q C ≡ wL k j (θ ⊛ Q) (θ ⊛ C)
wL-⊛ θ k zero    Q C = refl
wL-⊛ θ k (suc j) Q C = refl
