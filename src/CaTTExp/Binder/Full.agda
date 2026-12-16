------------------------------------------------------------------------
-- FULL-inv, comprehension of an object by an `inv` judgment at its
-- points (spec §6.8, ledger S64(c″), notes/full-subobjects.md §2), as
-- binder heads beside BREP (CaTTExp.Binder.Brep).
--
-- The rule. Over Γ: an object L, the terminal object T (a constant
-- with `top?`), and a cell term c(x) over a point x : T → L. Then
--
--   former   telescope                         type
--   full     T, L, x, c                         ⋆                      (FULL-form)
--   ι        T, L, x, c                         full → L               (FULL-form)
--   intro    T, L, x, c, W, h, w                W → full, for a map    (FULL-uni)
--                                               h : W → L; for a k-cell
--                                               h between maps, the
--                                               k-cell ⟨h⟩ between their
--                                               intros (ι is full on
--                                               cells: fully faithful)
--   ε, ε⁻    T, L, x, c, W, h, w                ι ∘ ⟨h⟩ ⇒ h and back   (FULL-uni)
--   η, η⁻    T, L, x, c, W, f                   ⟨ι ∘ f⟩ ⇒ f and back   (uniqueness)
--
-- where intro's premise is FULL-uni's: c(h ∘ w) inv for the generic
-- point w : T → W (an entry of intro's telescope, so a genuine
-- variable). For a cell h the premise is asked at its boundary maps.
--
-- (FULL-mark) c(p) is inv for every point p that factors through ι:
-- p = u ; v with v = ι or v itself such a composite (any bracketing
-- whose last factor is ι). It is a clause of the mark judgment
-- (`fullInst`), as (UNI-inv) is for uni (CaTTExp.Binder.UniMark).
--
-- As in Brep, data over Γ are passed as tag entries `tag A t = t →_A t`
-- of the telescope; the kernel's telescope premise types them.
--
-- Scope and honesty notes.
--   * The premise is decided by a context-free sufficient check
--     (`cfInv`): FULL-mark's pattern, or a head the parameter `invH`
--     declares inv (in `Sig`: ε, ε⁻, η, η⁻). Chapter 3's other clauses
--     (coherences in the coherence case, composites and inverses of
--     inv cells) and the marks of Γ's variables are not used: the
--     binder interface's side condition `bside` does not see Γ, and
--     the kernel's mark judgment used here (`fullMark`) has no
--     coherence clause either. Every check accepted here is a
--     derivation of the spec's premise, so the encoding is sound for
--     the rule but incomplete. Closing this needs `bside` to receive
--     Γ and the mark judgment (ledger S64(c‴)).
--   * ε, ε⁻, η, η⁻ are on maps only; their cylinders on cells (as
--     Brep's β on cells) are not encoded. The laws making ε, ε⁻ and
--     η, η⁻ inverse pairs are not encoded (as for Brep's β, η).
--   * The laws MarkRen/MarkSub for `fullMark` and BinderLaws for this
--     interface are not proved; the certified checker
--     (CaTTExp.Binder.CheckWith) is sound for any interface and mark
--     function, which is what the examples use (as for Brep).
--   * Coherences built here (composites `comp`) have pure, head-free
--     contexts and types; heads occur only in their substitutions, as
--     the head-free coherence-type restriction (ledger S68) requires.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Mark as BM
open import CaTTExp.Binder.LimHeads using (module PureEmb)
open import CaTTExp.Binder.Brep using (BF; _==BF_; ==BF-sound; Base; module BrepConstruction)
import CaTTExp.Derived as Dv

module CaTTExp.Binder.Full where

------------------------------------------------------------------------
-- Formers.

data FKind : Set where
  kFull kIota kIntro kEps kEpsI kEta kEtaI : FKind

fcode : FKind → Nat
fcode kFull  = 0
fcode kIota  = 1
fcode kIntro = 2
fcode kEps   = 3
fcode kEpsI  = 4
fcode kEta   = 5
fcode kEtaI  = 6

_==F_ : FKind → FKind → Bool
a ==F b = fcode a ==ℕ fcode b

==F-sound : ∀ a b → T (a ==F b) → a ≡ b
==F-sound kFull  kFull  _ = refl
==F-sound kIota  kIota  _ = refl
==F-sound kIntro kIntro _ = refl
==F-sound kEps   kEps   _ = refl
==F-sound kEpsI  kEpsI  _ = refl
==F-sound kEta   kEta   _ = refl
==F-sound kEtaI  kEtaI  _ = refl

------------------------------------------------------------------------
-- The construction, over constants K and any former set B into which
-- FULL's formers inject.

module FullConstruction (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c)
  (inj : FKind → B) (top? : K → Bool) (invH : B → Nat → Bool) where

  open Syntax K B
  open PureEmb K B
  open Equality _==K_ ==K-sound _==B_ ==B-sound using () renaming (_==Ty_ to _≈Ty_; _==Tm_ to _≈Tm_; _==Ctx_ to _≈Ctx_)

  tag : Ty → Tm → Ty
  tag A t = arr A t t

  untag : Ty → Maybe (Ty × Tm)
  untag ⋆           = nothing
  untag (arr A t u) = if t ≈Tm u then just (A , t) else nothing

  -- f then g, for f : C (C a map type a → b) and g : b → z.
  comp : Tm → Ty → Tm → Tm → Tm
  comp f C z g = coh (peCtx (Dv.BK 0 0)) (peTy (Dv.wK 0 0)) (sph C ,ₛ f ,ₛ z ,ₛ g)
    where
    sph : Ty → Sub
    sph ⋆           = ⟨⟩
    sph (arr A s t) = sph A ,ₛ s ,ₛ t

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
  -- The base telescope T, L, x, c and its parts.

  record Base4 : Set where
    constructor b4
    field
      Tob Lob : Tm
      A   : Ty      -- the type of c
      c   : Tm

  entries : Ctx → List (List Mark × Ty)
  entries ε             = []
  entries (Δ ▸[ ms ] A) = entries Δ ++ ((ms , A) ∷ [])

  takeC : Nat → Ctx → Ctx
  takeC n Δ = go (len Δ ∸ n) Δ
    where
    go : Nat → Ctx → Ctx
    go zero    Δ             = Δ
    go (suc k) ε             = ε
    go (suc k) (Δ ▸[ _ ] _) = go k Δ

  isTop : Tm → Bool
  isTop (cst k) = top? k
  isTop _       = false

  base4 : Ctx → Maybe Base4
  base4 Tel with entries Tel
  ... | ([] , tT) ∷ ([] , tL) ∷ ([] , xA) ∷ ([] , tc) ∷ _ with untag tT | untag tL | untag tc
  ...   | just (⋆ , T′) | just (⋆ , L′) | just (A′ , c′) =
    if isTop T′ ∧ overΓ L′ ∧ (xA ≈Ty arr ⋆ T′ L′) ∧
       bvTy 0 onlyX A′ ∧ bvTm 0 onlyX c′ ∧ (2 <ℕ suc (dim A′))
    then just (b4 T′ L′ A′ c′) else nothing
  ...   | _ | _ | _ = nothing
  base4 Tel | _ = nothing

  fullOf iotaOf : Ctx → Tm
  fullOf Tb = bnd (inj kFull) 0 Tb ⟨⟩
  iotaOf Tb = bnd (inj kIota) 0 Tb ⟨⟩

  -- c(s): the property cell at the point s.
  at : Base4 → Tm → Tm
  at b s = opTm 0 (⟨⟩ ,ₛ s ,ₛ s ,ₛ s) (Base4.c b)

  ----------------------------------------------------------------------
  -- FULL-mark and the context-free inv check.

  isIota : Tm → Maybe Ctx
  isIota (bnd b zero Tb ⟨⟩) = if b ==B inj kIota then just Tb else nothing
  isIota _                  = nothing

  -- s = u ; v (a composite, read off comp's layout) with v = ι or v
  -- itself such a composite: the ι it ends in.
  orElse : Maybe Ctx → Maybe Ctx → Maybe Ctx
  orElse (just x) _ = just x
  orElse nothing  m = m

  endsInIota : Tm → Maybe Ctx
  endsInIota (coh Δ A (σ ,ₛ z ,ₛ v)) =
    if (Δ ≈Ctx peCtx (Dv.BK 0 0)) ∧ (A ≈Ty peTy (Dv.wK 0 0))
    then orElse (isIota v) (endsInIota v)
    else nothing
  endsInIota _ = nothing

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

  -- (FULL-mark): t is c(s) for a point s that ends in the ι of c's own
  -- telescope.
  fullInst : Tm → Bool
  fullInst t = anyL try (subTms t)
    where
    try : Tm → Bool
    try s with endsInIota s
    ... | nothing = false
    ... | just Tb with base4 Tb
    ...   | nothing = false
    ...   | just b  = t ≈Tm at b s

  headInv : Tm → Bool
  headInv (bnd b y _ _) = invH b y
  headInv _             = false

  cfInv : Tm → Bool
  cfInv t = fullInst t ∨ headInv t

  ----------------------------------------------------------------------
  -- Layout of the longer telescopes.

  -- the maps at the base of a cell type over W → L, for a body h
  baseMaps : Ty → Tm → List Tm
  baseMaps ⋆                       h = []
  baseMaps (arr ⋆ _ _)             h = h ∷ []
  baseMaps (arr (arr ⋆ _ _) a b)   h = a ∷ b ∷ []
  baseMaps (arr (arr (arr A x y) a b) _ _) h = baseMaps (arr (arr A x y) a b) a

  base1 : Ty → Ty
  base1 ⋆                     = ⋆
  base1 (arr ⋆ s t)           = arr ⋆ s t
  base1 (arr (arr A a b) _ _) = base1 (arr A a b)

  record Ext : Set where
    constructor ext
    field
      b  : Base4
      Tb : Ctx
      W  : Tm
      Bh : Ty     -- the type of the body h (or of f for η)
      h  : Tm

  -- T, L, x, c, W, h, w   (intro, ε, ε⁻)
  ext7 : Ctx → Maybe Ext
  ext7 Tel with base4 Tel | entries Tel
  ... | just b | _ ∷ _ ∷ _ ∷ _ ∷ ([] , tW) ∷ ([] , th) ∷ ([] , wA) ∷ [] with untag tW | untag th
  ...   | just (⋆ , W′) | just (B′ , h′) =
    if overΓ W′ ∧ overΓTy B′ ∧ overΓ h′ ∧ (base1 B′ ≈Ty arr ⋆ W′ (Base4.Lob b)) ∧
       (wA ≈Ty arr ⋆ (Base4.Tob b) W′)
    then just (ext b (takeC 4 Tel) W′ B′ h′) else nothing
  ...   | _ | _ = nothing
  ext7 Tel | _ | _ = nothing

  -- T, L, x, c, W, f      (η, η⁻)
  ext6 : Ctx → Maybe Ext
  ext6 Tel with base4 Tel | entries Tel
  ... | just b | _ ∷ _ ∷ _ ∷ _ ∷ ([] , tW) ∷ ([] , tf) ∷ [] with untag tW | untag tf
  ...   | just (⋆ , W′) | just (B′ , f′) =
    if overΓ W′ ∧ overΓ f′ ∧ (B′ ≈Ty arr ⋆ W′ (fullOf (takeC 4 Tel)))
    then just (ext b (takeC 4 Tel) W′ B′ f′) else nothing
  ...   | _ | _ = nothing
  ext6 Tel | _ | _ = nothing

  wGen : Tm
  wGen = bvar 0 6

  -- FULL-uni's premise at a map g : W → L: c(g ∘ w) inv.
  premise : Ext → Tm → Bool
  premise e g = cfInv (at (Ext.b e) (comp wGen (arr ⋆ (Base4.Tob (Ext.b e)) (Ext.W e)) (Base4.Lob (Ext.b e)) g))

  allL : ∀ {X : Set} → (X → Bool) → List X → Bool
  allL f []       = true
  allL f (x ∷ xs) = f x ∧ allL f xs

  ----------------------------------------------------------------------
  -- The side condition.

  side : FKind → Nat → Ctx → Bool
  side kFull  y Tel = (y ==ℕ 0) ∧ (len Tel ==ℕ 4) ∧ is-just (base4 Tel)
  side kIota  y Tel = side kFull y Tel
  side kIntro y Tel with ext7 Tel
  ... | nothing = false
  ... | just e  = (y ==ℕ 0) ∧ allL (premise e) (baseMaps (Ext.Bh e) (Ext.h e))
  side kEps   y Tel with ext7 Tel
  ... | nothing = false
  ... | just e  = (y ==ℕ 0) ∧ (Ext.Bh e ≈Ty arr ⋆ (Ext.W e) (Base4.Lob (Ext.b e))) ∧ premise e (Ext.h e)
  side kEpsI  y Tel = side kEps y Tel
  side kEta   y Tel = (y ==ℕ 0) ∧ is-just (ext6 Tel)
  side kEtaI  y Tel = side kEta y Tel

  ----------------------------------------------------------------------
  -- Result types (no arguments).

  wEntry : Base4 → Tm → Ty
  wEntry b W = arr ⋆ (Base4.Tob b) W

  introOf : Ctx → Base4 → Tm → Ty → Tm → Tm
  introOf Tb b W B h = bnd (inj kIntro) 0 (Tb ▸ tag ⋆ W ▸ tag B h ▸ wEntry b W) ⟨⟩

  -- the type of ⟨h⟩ for a body h : B
  liftF : Ctx → Base4 → Tm → Ty → Ty
  liftF Tb b W ⋆                     = ⋆
  liftF Tb b W (arr ⋆ _ _)           = arr ⋆ W (fullOf Tb)
  liftF Tb b W (arr (arr A a₁ a₂) s t) =
    arr (liftF Tb b W (arr A a₁ a₂)) (introOf Tb b W (arr A a₁ a₂) s) (introOf Tb b W (arr A a₁ a₂) t)

  res : FKind → Nat → Ctx → Ty
  res kFull  y Tel = ⋆
  res kIota  y Tel with base4 Tel
  ... | just b  = arr ⋆ (fullOf Tel) (Base4.Lob b)
  ... | nothing = ⋆
  res kIntro y Tel with ext7 Tel
  ... | just (ext b Tb W B h) = liftF Tb b W B
  ... | nothing = ⋆
  res kEps   y Tel with ext7 Tel
  ... | just (ext b Tb W B h) =
    arr (arr ⋆ W (Base4.Lob b)) (comp (introOf Tb b W B h) (arr ⋆ W (fullOf Tb)) (Base4.Lob b) (iotaOf Tb)) h
  ... | nothing = ⋆
  res kEpsI  y Tel with res kEps y Tel
  ... | arr A s t = arr A t s
  ... | ⋆         = ⋆
  res kEta   y Tel with ext6 Tel
  ... | just (ext b Tb W B f) =
    arr (arr ⋆ W (fullOf Tb))
        (introOf Tb b W (arr ⋆ W (Base4.Lob b)) (comp f (arr ⋆ W (fullOf Tb)) (Base4.Lob b) (iotaOf Tb))) f
  ... | nothing = ⋆
  res kEtaI  y Tel with res kEta y Tel
  ... | arr A s t = arr A t s
  ... | ⋆         = ⋆

------------------------------------------------------------------------
-- The signature: BREP's formers and FULL's, over a Brep base.

data FB : Set where
  bB : BF → FB
  fB : FKind → FB

_==FB_ : FB → FB → Bool
bB a ==FB bB b = a ==BF b
fB a ==FB fB b = a ==F b
_    ==FB _    = false

==FB-sound : ∀ a b → T (a ==FB b) → a ≡ b
==FB-sound (bB a) (bB b) p = cong bB (==BF-sound a b p)
==FB-sound (fB a) (fB b) p = cong fB (==F-sound a b p)

module Sig (base : Base) (shape : P.Ctx → Maybe P.Ctx) where
  open Base base using (K; _==K_; ==K-sound; top?)

  module BC = BrepConstruction K FB _==K_ ==K-sound _==FB_ ==FB-sound bB top? shape
  -- ε, ε⁻, η, η⁻ are inv (FULL-uni, FULL-η): a head-mark clause.
  epsEta : FB → Nat → Bool
  epsEta (fB kEps)  _ = true
  epsEta (fB kEpsI) _ = true
  epsEta (fB kEta)  _ = true
  epsEta (fB kEtaI) _ = true
  epsEta _          _ = false

  module FC = FullConstruction K FB _==K_ ==K-sound _==FB_ ==FB-sound fB top? epsEta

  -- Constants: the base's types are over BF; re-embed them over FB.
  module Re where
    module S0 = Syntax K BF
    module S1 = Syntax K FB
    mutual
      reTy : S0.Ty → S1.Ty
      reTy S0.⋆           = S1.⋆
      reTy (S0.arr A t u) = S1.arr (reTy A) (reTm t) (reTm u)

      reTm : S0.Tm → S1.Tm
      reTm (S0.var i)       = S1.var i
      reTm (S0.bvar d i)    = S1.bvar d i
      reTm (S0.coh Γ A σ)   = S1.coh (reCtx Γ) (reTy A) (reSub σ)
      reTm (S0.cst k)       = S1.cst k
      reTm (S0.bnd b y Δ σ) = S1.bnd (bB b) y (reCtx Δ) (reSub σ)

      reCtx : S0.Ctx → S1.Ctx
      reCtx S0.ε             = S1.ε
      reCtx (Γ S0.▸[ ms ] A) = reCtx Γ S1.▸[ ms ] reTy A

      reSub : S0.Sub → S1.Sub
      reSub S0.⟨⟩       = S1.⟨⟩
      reSub (σ S0.,ₛ t) = reSub σ S1.,ₛ reTm t

  bside : FB → Nat → Syntax.Ctx K FB → Bool
  bside (bB b) = BC.side b
  bside (fB k) = FC.side k

  bargs : FB → Nat → Syntax.Ctx K FB → Syntax.Ctx K FB
  bargs (bB b) = BC.args b
  bargs (fB k) = λ _ _ → Syntax.ε

  bres : FB → Nat → Syntax.Ctx K FB → Syntax.Ty K FB
  bres (bB b) = BC.res b
  bres (fB k) = FC.res k

  𝕊 : Signature
  𝕊 = record
    { K         = K
    ; _==K_     = _==K_
    ; ==K-sound = ==K-sound
    ; B         = FB
    ; _==B_     = _==FB_
    ; ==B-sound = ==FB-sound
    ; ty        = λ k → Re.reTy (Base.ty base k)
    ; Valid     = Base.Valid base
    ; valid?    = Base.valid? base
    ; bside     = bside
    ; bargs     = bargs
    ; bres      = bres
    }

  open Signature 𝕊 using (Ctx; Tm; varMark)

  -- The mark judgment: (MARK) for variables, (FULL-mark) for points
  -- through ι, and the head-mark clause for ε, ε⁻, η, η⁻.
  fullMark : Ctx → BM.Mark → Tm → Bool
  fullMark Γ m t = varMark Γ m t ∨ (isInv m ∧ FC.cfInv t)
    where
    isInv : BM.Mark → Bool
    isInv BM.minv = true
    isInv _       = false
