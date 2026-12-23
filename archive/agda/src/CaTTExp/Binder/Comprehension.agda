------------------------------------------------------------------------
-- Syntax shared by the comprehension formers (FULL, CaTTExp.Binder.Full;
-- SUB, spec §6.9): tag entries, the bound-variable checks, telescope
-- entries, the mark-ascription former mk_n^ms through which a mark
-- premise is typed by the kernel's mark parameter, the point composite
-- and the matcher for composites ending in a given head, subterms, and
-- the identity and vertical composite of cells. Factored out of
-- CaTTExp.Binder.Full (ledger S64(c⁗)); nothing here is specific to a
-- former.
--
-- Parameters: constants K and formers B with sound equality tests, and
-- the former mkB used for mark ascriptions (its interface is the
-- former's own: mkTel, diskArgs, dtyB below).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.LimHeads using (module PureEmb)
import CaTTExp.Derived as Dv
open import CaTTExp.GrayCtx.Natural using (dbl; aL)
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Binder.Cyl
import CaTTExp.Binder.CylTop

module CaTTExp.Binder.Comprehension where

module Comprehension (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c)
  (mkB : B) where

  open Syntax K B
  open PureEmb K B
  open Equality _==K_ ==K-sound _==B_ ==B-sound using () renaming (_==Ty_ to _≈Ty_; _==Tm_ to _≈Tm_; _==Ctx_ to _≈Ctx_)

  -- Cyl's whiskers and cylinder recursion only use syntax; the
  -- signature it is given is a placeholder (as INIT's 𝕊c).
  𝕊c : Signature
  𝕊c = record
    { K = K ; _==K_ = λ _ _ → false ; ==K-sound = λ _ _ ()
    ; B = B ; _==B_ = λ _ _ → false ; ==B-sound = λ _ _ ()
    ; ty = λ _ → ⋆ ; Valid = λ _ → ⊤ ; valid? = λ _ → nothing
    ; bside = λ _ _ _ → false ; bargs = λ _ _ Δ → Δ ; bres = λ _ _ _ → ⋆
    }
  module Cy = CaTTExp.Binder.Cyl 𝕊c K₁
  -- the top-reversed (lax) naturality component, for SUB's higher clause
  module CT = CaTTExp.Binder.CylTop 𝕊c

  tag : Ty → Tm → Ty
  tag A t = arr A t t

  untag : Ty → Maybe (Ty × Tm)
  untag ⋆           = nothing
  untag (arr A t u) = if t ≈Tm u then just (A , t) else nothing

  -- the boundary of a type, as a substitution into a sphere
  sph : Ty → Sub
  sph ⋆           = ⟨⟩
  sph (arr A s t) = sph A ,ₛ s ,ₛ t

  -- f then g, for f : C (C a map type a → b) and g : b → z.
  comp : Tm → Ty → Tm → Tm → Tm
  comp f C z g = coh (peCtx (Dv.BK 0 0)) (peTy (Dv.wK 0 0)) (sph C ,ₛ f ,ₛ z ,ₛ g)

  ----------------------------------------------------------------------
  -- Bound variables of depth d.

  mutual
    -- every bound variable of the binder at depth d has index in `ok`
    bvTy : Nat → (Nat → Bool) → Ty → Bool
    bvTy d ok ⋆           = true
    bvTy d ok (arr A t u) = bvTy d ok A ∧ bvTm d ok t ∧ bvTm d ok u

    bvTm : Nat → (Nat → Bool) → Tm → Bool
    bvTm d ok (var _)       = true
    bvTm d ok (bvar e j)    = not (e ==ℕ d) ∨ ok j
    bvTm d ok (coh _ _ σ)   = bvSub d ok σ
    bvTm d ok (cst _)       = true
    bvTm d ok (bnd _ _ Δ σ) = bvTel (suc d) ok Δ ∧ bvSub d ok σ

    bvTel : Nat → (Nat → Bool) → Ctx → Bool
    bvTel d ok ε             = true
    bvTel d ok (Δ ▸[ _ ] A) = bvTel d ok Δ ∧ bvTy d ok A

    bvSub : Nat → (Nat → Bool) → Sub → Bool
    bvSub d ok ⟨⟩       = true
    bvSub d ok (σ ,ₛ t) = bvSub d ok σ ∧ bvTm d ok t

  none : Nat → Bool
  none _ = false

  onlyX : Nat → Bool
  onlyX j = j ==ℕ 2

  -- over Γ alone: no variable of this binder
  overΓ : Tm → Bool
  overΓ = bvTm 0 none

  overΓTy : Ty → Bool
  overΓTy = bvTy 0 none

  ----------------------------------------------------------------------
  -- Telescope entries.

  entries : Ctx → List (List Mark × Ty)
  entries ε             = []
  entries (Δ ▸[ ms ] A) = entries Δ ++ ((ms , A) ∷ [])

  -- drop the last k entries
  dropC : Nat → Ctx → Ctx
  dropC zero    Δ             = Δ
  dropC (suc k) ε             = ε
  dropC (suc k) (Δ ▸[ _ ] _) = dropC k Δ

  -- the first n entries
  takeC : Nat → Ctx → Ctx
  takeC n Δ = dropC (len Δ ∸ n) Δ

  -- append entries
  addAll : Ctx → List (List Mark × Ty) → Ctx
  addAll Δ []              = Δ
  addAll Δ ((ms , A) ∷ es) = addAll (Δ ▸[ ms ] A) es


  ----------------------------------------------------------------------
  -- The mark-ascription former mk_n^ms (= mkB). Its telescope is one
  -- entry (⋆)^ms, which carries the marks; its arguments are the disk
  -- Dⁿ with the top entry marked ms; its type is the type of the top
  -- argument. So  mk_n^ms(∂A, t) : A  is typable iff t : A and t has
  -- every mark in ms, judged by the kernel's mark parameter.

  -- the type of the k-th disk variable, locally nameless
  dtyB : Nat → Ty
  dtyB zero    = ⋆
  dtyB (suc k) = arr (dtyB k) (bvar 0 (k + k)) (bvar 0 (suc (k + k)))

  -- the sphere Sⁿ, locally nameless
  diskS : Nat → Ctx
  diskS zero    = ε
  diskS (suc k) = diskS k ▸ dtyB k ▸ dtyB k

  diskArgs : Nat → List Mark → Ctx
  diskArgs n ms = diskS n ▸[ ms ] dtyB n

  mkTel : List Mark → Ctx
  mkTel ms = ε ▸[ ms ] ⋆

  marksE : List (List Mark × Ty) → Maybe (List Mark)
  marksE ((ms , ⋆) ∷ []) = just ms
  marksE _               = nothing

  marksOf : Ctx → Maybe (List Mark)
  marksOf Tel = marksE (entries Tel)

  mkOf : List Mark → Ty → Tm → Tm
  mkOf ms A t = bnd mkB (dim A) (mkTel ms) (sph A ,ₛ t)

  -- s = u ; v, a composite read off comp's layout, with v a head
  -- (`head v` succeeds) or v itself such a composite: the head's data.
  orElse : ∀ {X : Set} → Maybe X → Maybe X → Maybe X
  orElse (just x) _ = just x
  orElse nothing  m = m

  -- An identity 1-cell 1_L as a last factor is skipped: u ; 1_L ends
  -- where u does. This closes the pattern under the unit law, which the
  -- surface relation uses (r222-full-kernel.md §4.4, condition 2′).
  isIdTm : Tm → Bool
  isIdTm (coh Δ A _) =
    (Δ ≈Ctx peCtx (Dv.Dsk 0)) ∧ (A ≈Ty peTy (P.arr (aL 0) (P.var (dbl 0)) (P.var (dbl 0))))
  isIdTm _           = false

  mutual
    endsIn : ∀ {X : Set} → (Tm → Maybe X) → Tm → Maybe X
    endsIn head (coh Δ A (σ ,ₛ z ,ₛ v)) =
      if (Δ ≈Ctx peCtx (Dv.BK 0 0)) ∧ (A ≈Ty peTy (Dv.wK 0 0))
      then (if isIdTm v then lastIn head σ else orElse (head v) (endsIn head v))
      else nothing
    endsIn head _ = nothing

    -- the first factor u of a composite, read off the end of the
    -- composite's substitution (sph C ,ₛ u)
    lastIn : ∀ {X : Set} → (Tm → Maybe X) → Sub → Maybe X
    lastIn head ⟨⟩       = nothing
    lastIn head (σ ,ₛ u) = orElse (head u) (endsIn head u)

  mutual
    subTms : Tm → List Tm
    subTms t@(var _)       = t ∷ []
    subTms t@(bvar _ _)    = t ∷ []
    subTms t@(coh _ A σ)   = t ∷ subSub σ
    subTms t@(cst _)       = t ∷ []
    subTms t@(bnd _ _ Δ σ) = t ∷ (subTel Δ ++ subSub σ)

    subSub : Sub → List Tm
    subSub ⟨⟩       = []
    subSub (σ ,ₛ t) = subSub σ ++ subTms t

    subTel : Ctx → List Tm
    subTel ε             = []
    subTel (Δ ▸[ _ ] A) = subTel Δ ++ subTy A

    subTy : Ty → List Tm
    subTy ⋆           = []
    subTy (arr A t u) = subTy A ++ (subTms t ++ subTms u)

  anyL : ∀ {X : Set} → (X → Bool) → List X → Bool
  anyL f []       = false
  anyL f (x ∷ xs) = f x ∨ anyL f xs

  concatMapL : ∀ {X : Set} → (Tm → List X) → List Tm → List X
  concatMapL f []       = []
  concatMapL f (x ∷ xs) = f x ++ concatMapL f xs


  ----------------------------------------------------------------------
  -- Identities and vertical composites of cells.

  -- the identity n-cell on X : A, n = dim A + 1
  idCell : Tm → Ty → Tm
  idCell X A =
    coh (peCtx (Dv.Dsk (dim A)))
        (peTy (P.arr (aL (dim A)) (P.var (dbl (dim A))) (P.var (dbl (dim A)))))
        (sph A ,ₛ X)

  -- the composite e then e′ of n-cells e : (X ⇒ Y), e′ : Y ⇒ Z
  vcomp : Tm → Ty → Tm → Tm → Tm
  vcomp e E Z e′ = Cy.rwT (dim E ∸ 1) 0 e E Z e′

  -- The inverse laws of a pair e : X ⇒ Y, e⁻ : Y ⇒ X of n-cells:
  -- the (n+1)-cell types  e ∗ e⁻ ⇛ 1_X  and  e⁻ ∗ e ⇛ 1_Y  (∗ the
  -- composite along the (n−1)-boundary, 1 the identity coherence).
  lawL lawR : Ty → Tm → Tm → Ty
  lawL (arr A X Y) e e⁻ = arr (arr A X X) (vcomp e (arr A X Y) X e⁻) (idCell X A)
  lawL ⋆           e e⁻ = ⋆
  lawR (arr A X Y) e e⁻ = arr (arr A Y Y) (vcomp e⁻ (arr A Y X) Y e) (idCell Y A)
  lawR ⋆           e e⁻ = ⋆
