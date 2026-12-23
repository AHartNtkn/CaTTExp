------------------------------------------------------------------------
-- The source action S(h) of BREP's cone rule commutes with substituting
-- the parameters by locally closed terms (ledger S52 (b1′)): this is
-- CaTTExp.Binder.BrepLawsGen's hypothesis `ActComm`, so the cone's
-- argument telescope is stable for every source oracle (lims,
-- colimits, lists, cotensors; `args-stable` below). With BrepLawsGen's
-- `Stab.side-stable` and `Stab.res-stable`, which hold for any source
-- oracle, this gives the fields side-stable, args-stable and res-stable
-- of CaTTExp.Binder.Laws.BinderLaws for BREP's formers for every source
-- oracle (no BinderLaws record is assembled here; the scoping field
-- `res-sc` is not treated).
--
-- The action S(h) (`actN`, CaTTExp.Binder.Brep) reads three terms: the
-- source S and its two opened copies S⁻, S⁺. It inspects S's parts
-- only where they mention Δ (or Y, inside a colimit), and inspects the
-- copies only at the matching places. σ changes a term only at its
-- parameters, which mention neither, so the inspections give the same
-- answers before and after σ. The relation `AlTm s s′` ("s′ has s's
-- head wherever s is neither locally closed nor a bound variable") is
-- what the proof carries for the copies; the copies are S with its
-- bound variables replaced, so they are aligned with S.
--
-- The proof is by induction on the fuel, and needs three things of the
-- checker (CaTTExp.Binder.Brep): the fuel `fuelTm` counts a locally
-- closed part as 1, so σ does not change it; `limOcc` asks the cone
-- shape to be well formed (`shapeOK`), which the cell types need to
-- commute with σ; and a cotensor's action is the identity where its
-- source is free of Δ.
--
-- Main results, in `module Act σ l` (σ locally closed):
--   actN-[]      S(h) commutes with σ, at every source kind;
--   actComm      BrepLawsGen's hypothesis ActComm;
--   args-stable  the cone's argument telescope is stable, for every
--                source oracle (argsS-stable likewise).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.Init using (module ConstructionT)
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Binder.InitLawsGen as ILG
import CaTTExp.Binder.BrepLawsGen as BLG

module CaTTExp.Binder.BrepActLaws (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l) (==K-refl : ∀ k → T (k ==K k))
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c) (==B-refl : ∀ b → T (b ==B b))
  (inj : BF → B) (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx) (src : SrcO B) where

open Syntax K B
open import CaTTExp.Binder.SyntaxLemmas K B
open SrcO src
open BrepConstruction K B _==K_ ==K-sound _==B_ ==B-sound inj top? shape src
open ConstructionT K B (λ _ → inj (brep kAll badΘ)) top? (λ _ → false)
  using (𝕊c; mTm; mTy; mTel; mSub; Datum; datum; ⟪_⟫; ⟪go⟫; cylTy)
module IL = ILG K B (λ _ → inj (brep kAll badΘ)) top? (λ _ → false)
module LG = BLG K B _==K_ ==K-sound ==K-refl _==B_ ==B-sound ==B-refl inj top? shape src
import CaTTExp.Binder.Cyl 𝕊c K₁ as Cy
import CaTTExp.Binder.CylLaws 𝕊c K₁ as CL
open import CaTTExp.Binder.CylOne 𝕊c using (K₁-scB)

------------------------------------------------------------------------
-- Alignment: s′ has s's head wherever s is neither locally closed nor
-- a bound variable (the copies S⁻, S⁺ are S with its bound variables
-- replaced, so they are aligned with S).

mutual
  data AlTm : Tm → Tm → Set where
    al-lc   : ∀ {s s′} → T (lcTm? 0 s) → AlTm s s′
    al-bvar : ∀ {e j s′} → AlTm (bvar e j) s′
    al-coh  : ∀ {Γ A γ Γ′ A′ γ′} → AlSub γ γ′ → AlTm (coh Γ A γ) (coh Γ′ A′ γ′)
    al-bnd  : ∀ {b y Δ τ b′ y′ Δ′ τ′} → AlTel Δ Δ′ → AlSub τ τ′ →
              AlTm (bnd b y Δ τ) (bnd b′ y′ Δ′ τ′)

  data AlTy : Ty → Ty → Set where
    al⋆   : AlTy ⋆ ⋆
    alArr : ∀ {A t u A′ t′ u′} → AlTy A A′ → AlTm t t′ → AlTm u u′ → AlTy (arr A t u) (arr A′ t′ u′)

  data AlTel : Ctx → Ctx → Set where
    alε : AlTel ε ε
    al▸ : ∀ {Δ ms A Δ′ ms′ A′} → AlTel Δ Δ′ → AlTy A A′ → AlTel (Δ ▸[ ms ] A) (Δ′ ▸[ ms′ ] A′)

  data AlSub : Sub → Sub → Set where
    al⟨⟩ : AlSub ⟨⟩ ⟨⟩
    al,  : ∀ {γ t γ′ t′} → AlSub γ γ′ → AlTm t t′ → AlSub (γ ,ₛ t) (γ′ ,ₛ t′)

-- Every term is aligned with itself.
mutual
  al-reflTm : ∀ t → AlTm t t
  al-reflTm (var _)       = al-lc tt
  al-reflTm (bvar _ _)    = al-bvar
  al-reflTm (coh _ _ γ)   = al-coh (al-reflSub γ)
  al-reflTm (cst _)       = al-lc tt
  al-reflTm (bnd _ _ Δ τ) = al-bnd (al-reflTel Δ) (al-reflSub τ)

  al-reflTy : ∀ A → AlTy A A
  al-reflTy ⋆           = al⋆
  al-reflTy (arr A t u) = alArr (al-reflTy A) (al-reflTm t) (al-reflTm u)

  al-reflTel : ∀ Δ → AlTel Δ Δ
  al-reflTel ε             = alε
  al-reflTel (Δ ▸[ _ ] A) = al▸ (al-reflTel Δ) (al-reflTy A)

  al-reflSub : ∀ γ → AlSub γ γ
  al-reflSub ⟨⟩       = al⟨⟩
  al-reflSub (γ ,ₛ t) = al, (al-reflSub γ) (al-reflTm t)

-- Opening, shifting and lowering the second term keep the alignment
-- (they change bound variables only, and keep every other head).
mutual
  al-opTm : ∀ {s s′} c ρ → AlTm s s′ → AlTm s (opTm c ρ s′)
  al-opTm c ρ (al-lc e) = al-lc e
  al-opTm c ρ al-bvar = al-bvar
  al-opTm c ρ (al-coh a) = al-coh (al-opSub c ρ a)
  al-opTm c ρ (al-bnd a a′) = al-bnd (al-opTel (suc c) (shSub 0 ρ) a) (al-opSub c ρ a′)

  al-opTy : ∀ {A A′} c ρ → AlTy A A′ → AlTy A (opTy c ρ A′)
  al-opTy c ρ al⋆ = al⋆
  al-opTy c ρ (alArr a b e) = alArr (al-opTy c ρ a) (al-opTm c ρ b) (al-opTm c ρ e)

  al-opTel : ∀ {Δ Δ′} c ρ → AlTel Δ Δ′ → AlTel Δ (opTel c ρ Δ′)
  al-opTel c ρ alε = alε
  al-opTel c ρ (al▸ a b) = al▸ (al-opTel c ρ a) (al-opTy c ρ b)

  al-opSub : ∀ {γ γ′} c ρ → AlSub γ γ′ → AlSub γ (opSub c ρ γ′)
  al-opSub c ρ al⟨⟩ = al⟨⟩
  al-opSub c ρ (al, a b) = al, (al-opSub c ρ a) (al-opTm c ρ b)

mutual
  al-shTm : ∀ {s s′} c → AlTm s s′ → AlTm s (shTm c s′)
  al-shTm c (al-lc e) = al-lc e
  al-shTm c al-bvar = al-bvar
  al-shTm c (al-coh a) = al-coh (al-shSub c a)
  al-shTm c (al-bnd a a′) = al-bnd (al-shTel (suc c) a) (al-shSub c a′)

  al-shTy : ∀ {A A′} c → AlTy A A′ → AlTy A (shTy c A′)
  al-shTy c al⋆ = al⋆
  al-shTy c (alArr a b e) = alArr (al-shTy c a) (al-shTm c b) (al-shTm c e)

  al-shTel : ∀ {Δ Δ′} c → AlTel Δ Δ′ → AlTel Δ (shTel c Δ′)
  al-shTel c alε = alε
  al-shTel c (al▸ a b) = al▸ (al-shTel c a) (al-shTy c b)

  al-shSub : ∀ {γ γ′} c → AlSub γ γ′ → AlSub γ (shSub c γ′)
  al-shSub c al⟨⟩ = al⟨⟩
  al-shSub c (al, a b) = al, (al-shSub c a) (al-shTm c b)

mutual
  al-lowTm : ∀ {s s′} c → AlTm s s′ → AlTm s (lowTm c s′)
  al-lowTm c (al-lc e) = al-lc e
  al-lowTm c al-bvar = al-bvar
  al-lowTm c (al-coh a) = al-coh (al-lowSub c a)
  al-lowTm c (al-bnd a a′) = al-bnd (al-lowTel (suc c) a) (al-lowSub c a′)

  al-lowTy : ∀ {A A′} c → AlTy A A′ → AlTy A (lowTy c A′)
  al-lowTy c al⋆ = al⋆
  al-lowTy c (alArr a b e) = alArr (al-lowTy c a) (al-lowTm c b) (al-lowTm c e)

  al-lowTel : ∀ {Δ Δ′} c → AlTel Δ Δ′ → AlTel Δ (lowTel c Δ′)
  al-lowTel c alε = alε
  al-lowTel c (al▸ a b) = al▸ (al-lowTel c a) (al-lowTy c b)

  al-lowSub : ∀ {γ γ′} c → AlSub γ γ′ → AlSub γ (lowSub c γ′)
  al-lowSub c al⟨⟩ = al⟨⟩
  al-lowSub c (al, a b) = al, (al-lowSub c a) (al-lowTm c b)

-- Opening at the closed J := ⟨junk⟩ (and lowering) on the first side,
-- at any ρ on the second: the abstract colimit source against its
-- copies (`muModel`).
J : Sub
J = ⟨⟩ ,ₛ Cy.junk

----------------------------------------------------------------------
-- Lowering.

mutual
  lowTm-lc : ∀ c t → T (lcTm? c t) → lowTm c t ≡ t
  lowTm-lc c (var _)       _ = refl
  lowTm-lc c (bvar e j)    p rewrite T→≡ p = refl
  lowTm-lc c (coh Γ A τ)   p = cong (coh Γ A) (lowSub-lc c τ p)
  lowTm-lc c (cst _)       _ = refl
  lowTm-lc c (bnd b y Δ τ) p =
    cong₂ (bnd b y) (lowTel-lc (suc c) Δ (fst (T∧ {lcTel? (suc c) Δ} p))) (lowSub-lc c τ (snd (T∧ {lcTel? (suc c) Δ} p)))

  lowTy-lc : ∀ c A → T (lcTy? c A) → lowTy c A ≡ A
  lowTy-lc c ⋆           _ = refl
  lowTy-lc c (arr A t u) p =
    let (a , q) = T∧ {lcTy? c A} p ; (b , e) = T∧ {lcTm? c t} q in
    cong₂ (λ X Y → arr X (fst Y) (snd Y)) (lowTy-lc c A a) (cong₂ _,_ (lowTm-lc c t b) (lowTm-lc c u e))

  lowTel-lc : ∀ c Δ → T (lcTel? c Δ) → lowTel c Δ ≡ Δ
  lowTel-lc c ε             _ = refl
  lowTel-lc c (Δ ▸[ ms ] A) p =
    let (a , b) = T∧ {lcTel? c Δ} p in cong₂ (λ X Y → X ▸[ ms ] Y) (lowTel-lc c Δ a) (lowTy-lc c A b)

  lowSub-lc : ∀ c τ → T (lcSub? c τ) → lowSub c τ ≡ τ
  lowSub-lc c ⟨⟩       _ = refl
  lowSub-lc c (τ ,ₛ t) p =
    let (a , b) = T∧ {lcSub? c τ} p in cong₂ _,ₛ_ (lowSub-lc c τ a) (lowTm-lc c t b)


-- At a bound variable, lowering gives a bound variable.
al-lowBv : ∀ c e j s′ → AlTm (lowTm c (bvar e j)) s′
al-lowBv c e j s′ with e <ℕ c
... | true  = al-bvar
... | false = al-bvar

al-opJBv : ∀ c e j s′ → AlTm (lowTm c (opTm c J (bvar e j))) s′
al-opJBv c e j s′ with e ==ℕ c
... | false = al-lowBv c e j s′
... | true with j ==ℕ 0
...   | true  = al-lc tt
...   | false = al-lowBv c e j s′

mutual
  al-instTm : ∀ {w w′} c ρ → AlTm w w′ → AlTm (lowTm c (opTm c J w)) (lowTm c (opTm c ρ w′))
  al-instTm {w} c ρ (al-lc p)
    rewrite opTm-lc c J w (lcTm-mono c w p) | lowTm-lc c w (lcTm-mono c w p) = al-lc p
  al-instTm {bvar e j} c ρ al-bvar = al-opJBv c e j _
  al-instTm c ρ (al-coh a) = al-coh (al-instSub c ρ a)
  al-instTm c ρ (al-bnd a a′) = al-bnd (al-instTel (suc c) (shSub 0 ρ) a) (al-instSub c ρ a′)

  al-instTy : ∀ {A A′} c ρ → AlTy A A′ → AlTy (lowTy c (opTy c J A)) (lowTy c (opTy c ρ A′))
  al-instTy c ρ al⋆ = al⋆
  al-instTy c ρ (alArr a b e) = alArr (al-instTy c ρ a) (al-instTm c ρ b) (al-instTm c ρ e)

  al-instTel : ∀ {Δ Δ′} c ρ → AlTel Δ Δ′ → AlTel (lowTel c (opTel c J Δ)) (lowTel c (opTel c ρ Δ′))
  al-instTel c ρ alε = alε
  al-instTel c ρ (al▸ a b) = al▸ (al-instTel c ρ a) (al-instTy c ρ b)

  al-instSub : ∀ {γ γ′} c ρ → AlSub γ γ′ → AlSub (lowSub c (opSub c J γ)) (lowSub c (opSub c ρ γ′))
  al-instSub c ρ al⟨⟩ = al⟨⟩
  al-instSub c ρ (al, a b) = al, (al-instSub c ρ a) (al-instTm c ρ b)

------------------------------------------------------------------------
-- Substitution by a locally closed σ.

mapMb : ∀ {A C : Set} → (A → C) → Maybe A → Maybe C
mapMb f nothing  = nothing
mapMb f (just x) = just (f x)

-- Not a parameter.
NV : Tm → Set
NV (var _) = ⊥
NV _       = ⊤

cong₃ : ∀ {A C E F : Set} (f : A → C → E → F) {a a′ c c′ e e′} → a ≡ a′ → c ≡ c′ → e ≡ e′ → f a c e ≡ f a′ c′ e′
cong₃ f refl refl refl = refl

cong₄ : ∀ {A C E G F : Set} (f : A → C → E → G → F) {a a′ c c′ e e′ g g′} →
        a ≡ a′ → c ≡ c′ → e ≡ e′ → g ≡ g′ → f a c e g ≡ f a′ c′ e′ g′
cong₄ f refl refl refl refl = refl

------------------------------------------------------------------------
-- A part that mentions Δ is neither locally closed nor a parameter.

lt-neq : ∀ e c k → T (e <ℕ c) → (e ==ℕ (c + k)) ≡ false
lt-neq zero    (suc c) k _ = refl
lt-neq (suc e) (suc c) k p = lt-neq e c k p

mutual
  mTm-lc : ∀ k c t → T (lcTm? c t) → mTm (c + k) t ≡ false
  mTm-lc k c (var _)       _ = refl
  mTm-lc k c (bvar e _)    p = lt-neq e c k p
  mTm-lc k c (coh _ _ γ)   p = mSub-lc k c γ p
  mTm-lc k c (cst _)       _ = refl
  mTm-lc k c (bnd _ _ Δ τ) p =
    let (a , b) = T∧ {lcTel? (suc c) Δ} p in cong₂ _∨_ (mTel-lc k (suc c) Δ a) (mSub-lc k c τ b)

  mTy-lc : ∀ k c A → T (lcTy? c A) → mTy (c + k) A ≡ false
  mTy-lc k c ⋆           _ = refl
  mTy-lc k c (arr A t u) p =
    let (a , q) = T∧ {lcTy? c A} p ; (b , e) = T∧ {lcTm? c t} q in
    cong₂ _∨_ (mTy-lc k c A a) (cong₂ _∨_ (mTm-lc k c t b) (mTm-lc k c u e))

  mTel-lc : ∀ k c Δ → T (lcTel? c Δ) → mTel (c + k) Δ ≡ false
  mTel-lc k c ε             _ = refl
  mTel-lc k c (Δ ▸[ _ ] A) p =
    let (a , b) = T∧ {lcTel? c Δ} p in cong₂ _∨_ (mTel-lc k c Δ a) (mTy-lc k c A b)

  mSub-lc : ∀ k c γ → T (lcSub? c γ) → mSub (c + k) γ ≡ false
  mSub-lc k c ⟨⟩       _ = refl
  mSub-lc k c (γ ,ₛ t) p =
    let (a , b) = T∧ {lcSub? c γ} p in cong₂ _∨_ (mSub-lc k c γ a) (mTm-lc k c t b)

mTm-nlc : ∀ d t → T (mTm d t) → T (lcTm? 0 t) → ⊥
mTm-nlc d t m p = subst T (mTm-lc d 0 t p) m

mTm-NV : ∀ d t → T (mTm d t) → NV t
mTm-NV d (var _)       ()
mTm-NV d (bvar _ _)    _ = tt
mTm-NV d (coh _ _ _)   _ = tt
mTm-NV d (cst _)       _ = tt
mTm-NV d (bnd _ _ _ _) _ = tt

------------------------------------------------------------------------
-- Lists of items, aligned pointwise.

data AlL : List Tm → List Tm → Set where
  alL[] : AlL [] []
  alL∷  : ∀ {t ts t′ ts′} → AlTm t t′ → AlL ts ts′ → AlL (t ∷ ts) (t′ ∷ ts′)

alL-++ : ∀ {xs ys xs′ ys′} → AlL xs xs′ → AlL ys ys′ → AlL (xs ++ ys) (xs′ ++ ys′)
alL-++ alL[]        b = b
alL-++ (alL∷ a as) b = alL∷ a (alL-++ as b)

alL-sub : ∀ {γ γ′} → AlSub γ γ′ → AlL (subList γ) (subList γ′)
alL-sub al⟨⟩      = alL[]
alL-sub (al, a b) = alL-++ (alL-sub a) (alL∷ b alL[])

lstOcc-sub : ∀ b y Δ τ ts → lstOcc (bnd b y Δ τ) ≡ just ts → τ ≡ ts
lstOcc-sub b (suc y) Δ            τ ts ()
lstOcc-sub b zero    (Δ ▸[ _ ] A) τ ts ()
lstOcc-sub b zero    ε            τ ts e with lst? b
lstOcc-sub b zero    ε            τ ts () | nothing
... | just k with b ==B lstB k
lstOcc-sub b zero    ε            τ ts e  | just k | true  = just-inj e
lstOcc-sub b zero    ε            τ ts () | just k | false

alLen : ∀ {Δ Δ′} → AlTel Δ Δ′ → len Δ ≡ len Δ′
alLen alε       = refl
alLen (al▸ a _) = cong suc (alLen a)

lenTags : ∀ Δ → lengthL (tagsOf Δ) ≡ len Δ
lenTags ε             = refl
lenTags (Δ ▸[ _ ] A) =
  trans (LG.lengthL-++ (tagsOf Δ) (tagTm A ∷ [])) (trans (+-suc (lengthL (tagsOf Δ)) 0)
        (cong suc (trans (+-zero _) (lenTags Δ))))

limOcc-ok : ∀ b Tel Θ′ X → limOcc (bnd b zero Tel ⟨⟩) ≡ just (Θ′ , X) → T (shapeOK Θ′) × (len Tel ≡ P.len Θ′)
limOcc-ok b Tel Θ′ X e with lim? b
limOcc-ok b Tel Θ′ X () | nothing
... | just Θ″ with ((b ==B inj (brep kAll Θ″)) ∧ (len Tel ==ℕ P.len Θ″)) ∧ shapeOK Θ″ in c
limOcc-ok b Tel Θ′ X () | just Θ″ | false
limOcc-ok b Tel Θ′ X e  | just Θ″ | true with just-inj e
... | refl =
  let (p , q) = T∧ {(b ==B inj (brep kAll Θ″)) ∧ (len Tel ==ℕ P.len Θ″)} (≡→T c) in
  q , ==ℕ-sound (len Tel) (P.len Θ″) (snd (T∧ {b ==B inj (brep kAll Θ″)} p))

------------------------------------------------------------------------
-- An identity's argument.

module SrcIdL where
  open Equality _==K_ ==K-sound _==B_ ==B-sound using () renaming (_==Tm_ to _≈Tm_)

  srcId-val : ∀ Γ A x c → srcIdArg (coh Γ A (⟨⟩ ,ₛ x)) ≡ just c → x ≡ c
  srcId-val Γ A x c e with coh Γ A ⟨⟩ ≈Tm coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) ⟨⟩
  srcId-val Γ A x c e  | true  = just-inj e
  srcId-val Γ A x c () | false

  srcId-NV : ∀ d t t′ c → T (mTm d t) → srcIdArg t ≡ just c → AlTm t t′ → NV t′
  srcId-NV d (var _)       t′ c () e a
  srcId-NV d (bvar _ _)    t′ c m () a
  srcId-NV d (cst _)       t′ c () e a
  srcId-NV d (bnd _ _ _ _) t′ c m () a
  srcId-NV d (coh Γ A γ)   t′ c m e (al-lc p) = ⊥-elim (mTm-nlc d (coh Γ A γ) m p)
  srcId-NV d (coh Γ A γ)   _  c m e (al-coh _) = tt

  srcId-m : ∀ d t c → T (mTm d t) → srcIdArg t ≡ just c → T (mTm d c)
  srcId-m d (var _)       c () e
  srcId-m d (bvar _ _)    c m ()
  srcId-m d (cst _)       c () e
  srcId-m d (bnd _ _ _ _) c m ()
  srcId-m d (coh Γ A ⟨⟩) c m ()
  srcId-m d (coh Γ A ((_ ,ₛ _) ,ₛ _)) c m ()
  srcId-m d (coh Γ A (⟨⟩ ,ₛ x)) c m e = subst (λ z → T (mTm d z)) (srcId-val Γ A x c e) m

  srcId-al : ∀ d t t′ c c′ → T (mTm d t) → srcIdArg t ≡ just c → srcIdArg t′ ≡ just c′ → AlTm t t′ → AlTm c c′
  srcId-al d (var _)       t′ c c′ () e e′ a
  srcId-al d (bvar _ _)    t′ c c′ m () e′ a
  srcId-al d (cst _)       t′ c c′ () e e′ a
  srcId-al d (bnd _ _ _ _) t′ c c′ m () e′ a
  srcId-al d (coh Γ A ⟨⟩) t′ c c′ m () e′ a
  srcId-al d (coh Γ A ((_ ,ₛ _) ,ₛ _)) t′ c c′ m () e′ a
  srcId-al d t@(coh Γ A (⟨⟩ ,ₛ x)) t′ c c′ m e e′ (al-lc p) = ⊥-elim (mTm-nlc d t m p)
  srcId-al d (coh Γ A (⟨⟩ ,ₛ x)) (coh Γ′ A′ (⟨⟩ ,ₛ x′)) c c′ m e e′ (al-coh (al, al⟨⟩ a)) =
    subst₂ AlTm (srcId-val Γ A x c e) (srcId-val Γ′ A′ x′ c′ e′) a
    where
    subst₂ : ∀ (P : Tm → Tm → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → P a b → P a′ b′
    subst₂ P refl refl p = p

open SrcIdL

------------------------------------------------------------------------
-- The pieces of S(h), as functions of their inputs (each is the
-- matching clause of CaTTExp.Binder.Brep's `actN` family).

actNv : Nat → Datum → Nat → Ctx → Tm → Tm → Maybe (P.Ctx × Ctx) → Maybe Ctx → Maybe (Bool × (Tm × Tm)) → Tm
actNv n D d Tel S⁻ S⁺ (just (Θ′ , _)) _ _ =
  actLim n D d Θ′ (shTm 0 S⁻) (telOf (shTm 0 S⁻)) (telOf S⁻) (telOf S⁺) Tel
actNv n D d Tel S⁻ S⁺ nothing (just _) _ = muAct n D d S⁺ Tel (telOf S⁻) (telOf S⁺)
actNv n D d Tel S⁻ S⁺ nothing nothing (just (lb , _)) = resAct n D d lb Tel S⁻ S⁺
actNv n D d Tel S⁻ S⁺ nothing nothing nothing = Cy.junk

actN-view : ∀ n D d b Tel S⁻ S⁺ → actN (suc n) D d (bnd b zero Tel ⟨⟩) S⁻ S⁺
  ≡ actNv n D d Tel S⁻ S⁺ (limOcc (bnd b zero Tel ⟨⟩)) (muOcc (bnd b zero Tel ⟨⟩)) (resOcc (bnd b zero Tel ⟨⟩))
actN-view n D d b Tel S⁻ S⁺ with limOcc (bnd b zero Tel ⟨⟩) | muOcc (bnd b zero Tel ⟨⟩) | resOcc (bnd b zero Tel ⟨⟩)
... | just (Θ′ , _) | _       | _              = refl
... | nothing       | just _  | _              = refl
... | nothing       | nothing | just (lb , _)  = refl
... | nothing       | nothing | nothing        = refl

oT : Nat → Ctx → Nat → Tm → Tm → Tm
oT n T⁺ k M⁺ w⁺ = bnd (inj (brep kLam pt)) 0 ((T⁺ ▸ tag ⋆ wi) ▸ tag (arr ⋆ wi (bvar 0 0)) bo) ⟨⟩
  where
  wi ry bo : Tm
  wi = shTm 0 (instY M⁺ w⁺)
  ry = bnd (inj (brep kLeg pt)) 0 (shTel 1 T⁺) (bvSub (len (dropθ T⁺)))
  bo = if mTm 0 w⁺
       then comp (itemAct n (datum ⟨⟩ ⟨⟩ (λ _ → false) (λ _ → ry)) 0 w⁺ wi w⁺) (arr ⋆ wi w⁺) (bvar 0 0) (bvar 0 k)
       else bvar 0 k

-- (the clauses of muModel, slotChain and resAct, by their definitions)
oT-def : ∀ n D d M⁺ T⁺ Δ ms w u Δ⁻ ms⁻ w⁻ u⁻ Δ⁺ ms⁺ w⁺ u⁺ →
  muModel n D d M⁺ T⁺ (Δ ▸[ ms ] arr ⋆ w u) (Δ⁻ ▸[ ms⁻ ] arr ⋆ w⁻ u⁻) (Δ⁺ ▸[ ms⁺ ] arr ⋆ w⁺ u⁺)
  ≡ (muModel n D d M⁺ T⁺ Δ Δ⁻ Δ⁺ ,ₛ muOp n D d M⁺ (instY Cy.junk w) (instY M⁺ w⁻) (instY M⁺ w⁺) (oT n T⁺ (len Δ) M⁺ w⁺))
oT-def n D d M⁺ T⁺ Δ ms w u Δ⁻ ms⁻ w⁻ u⁻ Δ⁺ ms⁺ w⁺ u⁺ = refl

muOpV : Nat → Datum → Nat → Tm → Tm → Tm → Tm → Tm → Maybe Sub → Maybe Sub → Maybe Sub → Tm
muOpV n D d M⁺ v v⁻ v⁺ o (just ts) (just ts⁻) (just ts⁺) =
  if mTm d v then slotChain n D d M⁺ (subList ts) (subList ts⁻) (subList ts⁺) (subList ts⁺) [] o else o
muOpV n D d M⁺ v v⁻ v⁺ o _ _ _ = if mTm d v then comp (itemAct n D d v v⁻ v⁺) (arr ⋆ v⁻ v⁺) M⁺ o else o

muOp-view : ∀ n D d M⁺ v v⁻ v⁺ o → muOp n D d M⁺ v v⁻ v⁺ o ≡ muOpV n D d M⁺ v v⁻ v⁺ o (lstOcc v) (lstOcc v⁻) (lstOcc v⁺)
muOp-view n D d M⁺ v v⁻ v⁺ o with lstOcc v | lstOcc v⁻ | lstOcc v⁺
... | just _  | just _  | just _  = refl
... | nothing | _       | _       = refl
... | just _  | nothing | _       = refl
... | just _  | just _  | nothing = refl

muOp-false : ∀ n D d M⁺ v v⁻ v⁺ o → mTm d v ≡ false → muOp n D d M⁺ v v⁻ v⁺ o ≡ o
muOp-false n D d M⁺ v v⁻ v⁺ o e = trans (muOp-view n D d M⁺ v v⁻ v⁺ o) (go (lstOcc v) (lstOcc v⁻) (lstOcc v⁺))
  where
  go : ∀ a b c → muOpV n D d M⁺ v v⁻ v⁺ o a b c ≡ o
  go (just _) (just _) (just _) rewrite e = refl
  go nothing  _        _        rewrite e = refl
  go (just _) nothing  _        rewrite e = refl
  go (just _) (just _) nothing  rewrite e = refl

actS : Nat → Datum → Nat → List Tm → List Tm → Tm → Tm → Tm → Tm
actS n D d L r t t⁻ t⁺ =
  if isNilL L ∧ isNilL r then itemAct n D d t t⁻ t⁺
  else bnd (slotB (lengthL L) 1 (lengthL r)) 0 ε ⟪ L ++ (t⁻ ∷ []) ++ (t⁺ ∷ []) ++ r ++ (itemAct n D d t t⁻ t⁺ ∷ []) ⟫

resB : Nat → Datum → Nat → Bool → Tm → Tm → Tm → Tm → Tm → Tm
resB n D d lb p c c⁻ c⁺ R =
  bnd (resLamB lb) 0 ((((ε ▸ tag ⋆ p) ▸ tag ⋆ c⁺) ▸ tag ⋆ R) ▸ tag (arr ⋆ (lstK2 lb p R) c⁺) bt) ⟨⟩
  where
  ev bt : Tm
  ev = bnd (resLegB lb) 0 ((ε ▸ tag ⋆ (shTm 0 p)) ▸ tag ⋆ (shTm 0 c⁻)) ⟨⟩
  bt = if mTm (suc d) c then comp ev (arr ⋆ (lstK2 lb p R) c⁻) c⁺ (itemAct n D (suc d) c c⁻ c⁺) else ev

slot-def : ∀ n D d Z t ts t⁻ ts⁻ t⁺ ts⁺ fs⁺ L cur →
  slotChain n D d Z (t ∷ ts) (t⁻ ∷ ts⁻) (t⁺ ∷ ts⁺) fs⁺ L cur
  ≡ (if mTm d t
     then slotChain n D d Z ts ts⁻ ts⁺ fs⁺ (L ++ (t⁻ ∷ []))
            (comp (actS n D d L (drop (suc (lengthL L)) fs⁺) t t⁻ t⁺)
                  (arr ⋆ (lstK (L ++ (t⁻ ∷ []) ++ drop (suc (lengthL L)) fs⁺)) (lstK (L ++ (t⁺ ∷ []) ++ drop (suc (lengthL L)) fs⁺)))
                  Z cur)
     else slotChain n D d Z ts ts⁻ ts⁺ fs⁺ (L ++ (t⁺ ∷ [])) cur)
slot-def n D d Z t ts t⁻ ts⁻ t⁺ ts⁺ fs⁺ L cur = refl

res-def : ∀ n D d lb m₁ p u m₂ c v S⁻ S⁺ →
  resAct n D d lb ((ε ▸[ m₁ ] arr ⋆ p u) ▸[ m₂ ] arr ⋆ c v) S⁻ S⁺ ≡ resB n D d lb p c (resC S⁻) (resC S⁺) (shTm 0 S⁻)
res-def n D d lb m₁ p u m₂ c v S⁻ S⁺ = refl

actBKv : Datum → Tm → Tm → Tm → Maybe Sub → Maybe Sub → Maybe Sub → Tm
actBKv D t S T₀ (just ts) (just ts⁻) (just ts⁺) =
  slotChain (fuelTm S) D 0 (opTm 0 (Datum.mp D) T₀) (subList ts) (subList ts⁻) (subList ts⁺) (subList ts⁺) []
            (opTm 0 (Datum.mp D) t)
actBKv D t S T₀ _ _ _ =
  Cy.lwI 0 1 (actTm D 0 S (opTm 0 (Datum.mm D) S) (opTm 0 (Datum.mp D) S))
         (opTm 0 (Datum.mm D) S) (opTm 0 (Datum.mp D) t) (opTy 0 (Datum.mp D) (arr ⋆ S T₀)) true

actBK-view : ∀ D t S T₀ → actBK D t (arr ⋆ S T₀)
  ≡ actBKv D t S T₀ (lstOcc S) (lstOcc (opTm 0 (Datum.mm D) S)) (lstOcc (opTm 0 (Datum.mp D) S))
actBK-view D t S T₀ with lstOcc S | lstOcc (opTm 0 (Datum.mm D) S) | lstOcc (opTm 0 (Datum.mp D) S)
... | just _  | just _  | just _  = refl
... | nothing | _       | _       = refl
... | just _  | nothing | _       = refl
... | just _  | just _  | nothing = refl

module Act (σ : Sub) (l : LC σ) where
  open Equality _==K_ ==K-sound _==B_ ==B-sound using () renaming (_==Tm_ to _≈Tm_)
  open LG.Stab σ l using (mapT; mapP; sP; cellTy-[]; ActComm; morD2-R; actEntry-st)

  ----------------------------------------------------------------------
  -- Local closedness and the fuel.

  mutual
    lc-[]tm : ∀ d t → lcTm? d (t [ σ ]tm) ≡ lcTm? d t
    lc-[]tm d (var i)       = T→≡ (lcTm-mono d (lookupₛ σ i) (lc-lookup σ i l))
    lc-[]tm d (bvar _ _)    = refl
    lc-[]tm d (coh _ _ τ)   = lc-[]sub d τ
    lc-[]tm d (cst _)       = refl
    lc-[]tm d (bnd _ _ Δ τ) = cong₂ _∧_ (lc-[]tel (suc d) Δ) (lc-[]sub d τ)

    lc-[]ty : ∀ d A → lcTy? d (A [ σ ]ty) ≡ lcTy? d A
    lc-[]ty d ⋆           = refl
    lc-[]ty d (arr A t u) = cong₂ _∧_ (lc-[]ty d A) (cong₂ _∧_ (lc-[]tm d t) (lc-[]tm d u))

    lc-[]tel : ∀ d Δ → lcTel? d (Δ [ σ ]tel) ≡ lcTel? d Δ
    lc-[]tel d ε             = refl
    lc-[]tel d (Δ ▸[ _ ] A) = cong₂ _∧_ (lc-[]tel d Δ) (lc-[]ty d A)

    lc-[]sub : ∀ d τ → lcSub? d (τ ∘ σ) ≡ lcSub? d τ
    lc-[]sub d ⟨⟩       = refl
    lc-[]sub d (τ ,ₛ t) = cong₂ _∧_ (lc-[]sub d τ) (lc-[]tm d t)

  mutual
    fuel-[] : ∀ t → fuelTm (t [ σ ]tm) ≡ fuelTm t
    fuel-[] t rewrite lc-[]tm 0 t with lcTm? 0 t in e
    ... | true  = refl
    ... | false = fuelS-[] t e

    fuelS-[] : ∀ t → lcTm? 0 t ≡ false → fuelS (t [ σ ]tm) ≡ fuelS t
    fuelS-[] (var _) ()
    fuelS-[] (bvar _ _)    _ = refl
    fuelS-[] (coh _ _ τ)   _ = cong suc (fuelSub-[] τ)
    fuelS-[] (cst _)       _ = refl
    fuelS-[] (bnd _ _ Δ τ) _ = cong suc (cong₂ _+_ (fuelTel-[] Δ) (fuelSub-[] τ))

    fuelTel-[] : ∀ Δ → fuelTel (Δ [ σ ]tel) ≡ fuelTel Δ
    fuelTel-[] ε             = refl
    fuelTel-[] (Δ ▸[ _ ] A) = cong suc (cong₂ _+_ (fuelTel-[] Δ) (fuelTy-[] A))

    fuelTy-[] : ∀ A → fuelTy (A [ σ ]ty) ≡ fuelTy A
    fuelTy-[] ⋆           = refl
    fuelTy-[] (arr A t u) = cong suc (cong₂ _+_ (fuelTy-[] A) (cong₂ _+_ (fuel-[] t) (fuel-[] u)))

    fuelSub-[] : ∀ τ → fuelSub (τ ∘ σ) ≡ fuelSub τ
    fuelSub-[] ⟨⟩       = refl
    fuelSub-[] (τ ,ₛ t) = cong suc (cong₂ _+_ (fuelSub-[] τ) (fuel-[] t))

  mutual
    low-[]tm : ∀ c t → lowTm c (t [ σ ]tm) ≡ lowTm c t [ σ ]tm
    low-[]tm c (var i)       = lowTm-lc c (lookupₛ σ i) (lcTm-mono c (lookupₛ σ i) (lc-lookup σ i l))
    low-[]tm c (bvar e j) with e <ℕ c
    ... | true  = refl
    ... | false = refl
    low-[]tm c (coh Γ A τ)   = cong (coh Γ A) (low-[]sub c τ)
    low-[]tm c (cst _)       = refl
    low-[]tm c (bnd b y Δ τ) = cong₂ (bnd b y) (low-[]tel (suc c) Δ) (low-[]sub c τ)

    low-[]ty : ∀ c A → lowTy c (A [ σ ]ty) ≡ lowTy c A [ σ ]ty
    low-[]ty c ⋆           = refl
    low-[]ty c (arr A t u) =
      cong₂ (λ X Y → arr X (fst Y) (snd Y)) (low-[]ty c A) (cong₂ _,_ (low-[]tm c t) (low-[]tm c u))

    low-[]tel : ∀ c Δ → lowTel c (Δ [ σ ]tel) ≡ lowTel c Δ [ σ ]tel
    low-[]tel c ε             = refl
    low-[]tel c (Δ ▸[ ms ] A) = cong₂ (λ X Y → X ▸[ ms ] Y) (low-[]tel c Δ) (low-[]ty c A)

    low-[]sub : ∀ c τ → lowSub c (τ ∘ σ) ≡ lowSub c τ ∘ σ
    low-[]sub c ⟨⟩       = refl
    low-[]sub c (τ ,ₛ t) = cong₂ _,ₛ_ (low-[]sub c τ) (low-[]tm c t)

  instY-[] : ∀ M w → instY (M [ σ ]tm) (w [ σ ]tm) ≡ instY M w [ σ ]tm
  instY-[] M w =
    sym (trans (sym (low-[]tm 0 (opTm 0 (⟨⟩ ,ₛ shTm 0 M) w)))
               (cong (lowTm 0) (trans (op-[]tm 0 (⟨⟩ ,ₛ shTm 0 M) w σ l)
                                      (cong (λ z → opTm 0 (⟨⟩ ,ₛ z) (w [ σ ]tm)) (sh-[]tm 0 M σ l)))))

  shN-[] : ∀ n t → shN n (t [ σ ]tm) ≡ shN n t [ σ ]tm
  shN-[] zero    t = refl
  shN-[] (suc n) t = trans (cong (shTm 0) (shN-[] n t)) (sym (sh-[]tm 0 (shN n t) σ l))

  ----------------------------------------------------------------------
  -- Reading a term that is not a parameter.

  telOf-[] : ∀ S → NV S → telOf (S [ σ ]tm) ≡ telOf S [ σ ]tel
  telOf-[] (bnd _ _ _ _) _ = refl
  telOf-[] (bvar _ _)    _ = refl
  telOf-[] (coh _ _ _)   _ = refl
  telOf-[] (cst _)       _ = refl

  resC-[] : ∀ S → NV S → resC (S [ σ ]tm) ≡ resC S [ σ ]tm
  resC-[] (bnd _ _ ε _)                _ = refl
  resC-[] (bnd _ _ (_ ▸[ _ ] ⋆) _)     _ = refl
  resC-[] (bnd _ _ (_ ▸[ _ ] arr _ _ _) _) _ = refl
  resC-[] (bvar _ _)    _ = refl
  resC-[] (coh _ _ _)   _ = refl
  resC-[] (cst _)       _ = refl

  srcIdArg-[] : ∀ t → NV t → srcIdArg (t [ σ ]tm) ≡ mapMb (_[ σ ]tm) (srcIdArg t)
  srcIdArg-[] (coh Γ A (⟨⟩ ,ₛ x)) _ with coh Γ A ⟨⟩ ≈Tm coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) ⟨⟩
  ... | true  = refl
  ... | false = refl
  srcIdArg-[] (coh Γ A ⟨⟩) _ = refl
  srcIdArg-[] (coh Γ A ((_ ,ₛ _) ,ₛ _)) _ = refl
  srcIdArg-[] (bvar _ _)    _ = refl
  srcIdArg-[] (cst _)       _ = refl
  srcIdArg-[] (bnd _ _ _ _) _ = refl

  lstOcc-[] : ∀ S → NV S → lstOcc (S [ σ ]tm) ≡ mapMb (_∘ σ) (lstOcc S)
  lstOcc-[] (bnd b zero ε ts) _ with lst? b
  ... | nothing = refl
  ... | just k with b ==B lstB k
  ...   | true  = refl
  ...   | false = refl
  lstOcc-[] (bnd b zero (_ ▸[ _ ] _) ts) _ = refl
  lstOcc-[] (bnd b (suc _) _ _) _ = refl
  lstOcc-[] (bvar _ _)    _ = refl
  lstOcc-[] (coh _ _ _)   _ = refl
  lstOcc-[] (cst _)       _ = refl

  limOcc-[] : ∀ S → NV S → limOcc (S [ σ ]tm) ≡ mapMb (λ p → fst p , snd p [ σ ]tel) (limOcc S)
  limOcc-[] (bnd b zero Tel ⟨⟩) _ with lim? b
  ... | nothing = refl
  ... | just Θ′ rewrite len-tel[] Tel σ with ((b ==B inj (brep kAll Θ′)) ∧ (len Tel ==ℕ P.len Θ′)) ∧ shapeOK Θ′
  ...   | true  = refl
  ...   | false = refl
  limOcc-[] (bnd b zero Tel (_ ,ₛ _)) _ = refl
  limOcc-[] (bnd b (suc _) _ _) _ = refl
  limOcc-[] (bvar _ _)    _ = refl
  limOcc-[] (coh _ _ _)   _ = refl
  limOcc-[] (cst _)       _ = refl

  -- σ puts no bound variable at a parameter.
  muShape-[] : ∀ Tel → muShape (Tel [ σ ]tel) ≡ muShape Tel
  muShape-[] ε = refl
  muShape-[] (Δ′ ▸[ _ ∷ _ ] _) = refl
  muShape-[] (Δ′ ▸[ [] ] ⋆) = refl
  muShape-[] (Δ′ ▸[ [] ] arr (arr _ _ _) _ _) = refl
  muShape-[] (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (bvar zero zero)) rewrite len-tel[] Δ′ σ = refl
  muShape-[] (Δ′ ▸[ [] ] arr ⋆ (var i) u) = notB00 (lookupₛ σ i) (lc-lookup σ i l)
    where notB00 : ∀ v → T (lcTm? 0 v) → muShape (Δ′ [ σ ]tel ▸[ [] ] arr ⋆ v (u [ σ ]tm)) ≡ false
          notB00 (var _)       _ = refl
          notB00 (bvar _ _)    ()
          notB00 (coh _ _ _)   _ = refl
          notB00 (cst _)       _ = refl
          notB00 (bnd _ _ _ _) _ = refl
  muShape-[] (Δ′ ▸[ [] ] arr ⋆ (bvar zero (suc _)) _) = refl
  muShape-[] (Δ′ ▸[ [] ] arr ⋆ (bvar (suc _) _) _) = refl
  muShape-[] (Δ′ ▸[ [] ] arr ⋆ (coh _ _ _) _) = refl
  muShape-[] (Δ′ ▸[ [] ] arr ⋆ (cst _) _) = refl
  muShape-[] (Δ′ ▸[ [] ] arr ⋆ (bnd _ _ _ _) _) = refl
  muShape-[] (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (var i)) = notB00 (lookupₛ σ i) (lc-lookup σ i l)
    where notB00 : ∀ v → T (lcTm? 0 v) → muShape (Δ′ [ σ ]tel ▸[ [] ] arr ⋆ (bvar zero zero) v) ≡ false
          notB00 (var _)       _ = refl
          notB00 (bvar _ _)    ()
          notB00 (coh _ _ _)   _ = refl
          notB00 (cst _)       _ = refl
          notB00 (bnd _ _ _ _) _ = refl
  muShape-[] (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (bvar zero (suc _))) = refl
  muShape-[] (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (bvar (suc _) _)) = refl
  muShape-[] (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (coh _ _ _)) = refl
  muShape-[] (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (cst _)) = refl
  muShape-[] (Δ′ ▸[ [] ] arr ⋆ (bvar zero zero) (bnd _ _ _ _)) = refl

  muOcc-[] : ∀ S → NV S → muOcc (S [ σ ]tm) ≡ mapMb (_[ σ ]tel) (muOcc S)
  muOcc-[] (bnd b zero Tel ⟨⟩) _ with lim? b
  ... | nothing = refl
  ... | just Θ′ rewrite muShape-[] Tel with ((b ==B inj (brep kAll Θ′)) ∧ isPt Θ′) ∧ muShape Tel
  ...   | true  = refl
  ...   | false = refl
  muOcc-[] (bnd b zero Tel (_ ,ₛ _)) _ = refl
  muOcc-[] (bnd b (suc _) _ _) _ = refl
  muOcc-[] (bvar _ _)    _ = refl
  muOcc-[] (coh _ _ _)   _ = refl
  muOcc-[] (cst _)       _ = refl

  sRes : Bool × (Tm × Tm) → Bool × (Tm × Tm)
  sRes (l′ , (p , c)) = l′ , (p [ σ ]tm , c [ σ ]tm)

  resOcc-[] : ∀ S → NV S → resOcc (S [ σ ]tm) ≡ mapMb sRes (resOcc S)
  resOcc-[] (bnd b zero ((ε ▸[ _ ] arr ⋆ p _) ▸[ _ ] arr ⋆ c _) ⟨⟩) _ with res? b
  ... | nothing = refl
  ... | just l′ with b ==B resAllB l′
  ...   | true  = refl
  ...   | false = refl
  resOcc-[] (bvar _ _) _ = refl
  resOcc-[] (coh _ _ _) _ = refl
  resOcc-[] (cst _) _ = refl
  resOcc-[] (bnd b (suc _) _ _) _ = refl
  resOcc-[] (bnd b zero ε _) _ = refl
  resOcc-[] (bnd b zero (ε ▸[ _ ] _) _) _ = refl
  resOcc-[] (bnd b zero (((_ ▸[ _ ] _) ▸[ _ ] _) ▸[ _ ] _) _) _ = refl
  resOcc-[] (bnd b zero ((ε ▸[ _ ] ⋆) ▸[ _ ] _) _) _ = refl
  resOcc-[] (bnd b zero ((ε ▸[ _ ] arr (arr _ _ _) _ _) ▸[ _ ] _) _) _ = refl
  resOcc-[] (bnd b zero ((ε ▸[ _ ] arr ⋆ _ _) ▸[ _ ] ⋆) _) _ = refl
  resOcc-[] (bnd b zero ((ε ▸[ _ ] arr ⋆ _ _) ▸[ _ ] arr (arr _ _ _) _ _) _) _ = refl
  resOcc-[] (bnd b zero ((ε ▸[ _ ] arr ⋆ _ _) ▸[ _ ] arr ⋆ _ _) (_ ,ₛ _)) _ = refl

  ----------------------------------------------------------------------
  -- Lists and telescopes.

  tagTm-[] : ∀ A → tagTm (A [ σ ]ty) ≡ tagTm A [ σ ]tm
  tagTm-[] ⋆           = refl
  tagTm-[] (arr _ _ _) = refl

  tagsOf-[] : ∀ T′ → tagsOf (T′ [ σ ]tel) ≡ mapT (tagsOf T′)
  tagsOf-[] ε = refl
  tagsOf-[] (T′ ▸[ _ ] A) rewrite tagsOf-[] T′ | tagTm-[] A = sym (LG.map-++ (_[ σ ]tm) (tagsOf T′) (tagTm A ∷ []))

  dropθ-[] : ∀ T′ → dropθ (T′ [ σ ]tel) ≡ dropθ T′ [ σ ]tel
  dropθ-[] ε = refl
  dropθ-[] (_ ▸[ _ ] _) = refl

  subList-[] : ∀ ts → subList (ts ∘ σ) ≡ mapT (subList ts)
  subList-[] ⟨⟩ = refl
  subList-[] (ts ,ₛ t) rewrite subList-[] ts = sym (LG.map-++ (_[ σ ]tm) (subList ts) (t ∷ []))

  ⟪go⟫-[] : ∀ τ ts → ⟪go⟫ (τ ∘ σ) (mapT ts) ≡ ⟪go⟫ τ ts ∘ σ
  ⟪go⟫-[] τ []       = refl
  ⟪go⟫-[] τ (t ∷ ts) = ⟪go⟫-[] (τ ,ₛ t) ts

  lstK-[] : ∀ xs → lstK (mapT xs) ≡ lstK xs [ σ ]tm
  lstK-[] []           = refl
  lstK-[] (x ∷ [])     = refl
  lstK-[] (x ∷ y ∷ xs) rewrite LG.lengthL-map (_[ σ ]tm) xs = cong (bnd (lstB (suc (suc (lengthL xs)))) 0 ε) (⟪go⟫-[] ⟨⟩ (x ∷ y ∷ xs))

  lstK2-[] : ∀ b p r → lstK2 b (p [ σ ]tm) (r [ σ ]tm) ≡ lstK2 b p r [ σ ]tm
  lstK2-[] true  p r = lstK-[] (p ∷ r ∷ [])
  lstK2-[] false p r = lstK-[] (r ∷ p ∷ [])

  tagAllT-[] : ∀ T′ bs → tagAllT (T′ [ σ ]tel) (mapP bs) ≡ tagAllT T′ bs [ σ ]tel
  tagAllT-[] T′ []             = refl
  tagAllT-[] T′ ((A , c) ∷ cs) = tagAllT-[] (T′ ▸ tag A c) cs

  rwT-[] : ∀ k j c C z h → Cy.rwT k j c C z h [ σ ]tm ≡ Cy.rwT k j (c [ σ ]tm) (C [ σ ]ty) (z [ σ ]tm) (h [ σ ]tm)
  rwT-[] k j c C z h = cong (coh _ _) (CL.Whisk.σR-∘ σ c C z h)

  isNilL-map : ∀ xs → isNilL (mapT xs) ≡ isNilL xs
  isNilL-map []      = refl
  isNilL-map (_ ∷ _) = refl

  ----------------------------------------------------------------------
  -- S(h) commutes with σ.

  mTmσ : ∀ d t → mTm d (t [ σ ]tm) ≡ mTm d t
  mTmσ = IL.mTm-[] σ l

  ifT : ∀ (b : Bool) {x x′ y y′ : Tm} → (T b → x′ ≡ x [ σ ]tm) → y′ ≡ y [ σ ]tm →
        (if b then x′ else y′) ≡ (if b then x else y) [ σ ]tm
  ifT true  f g = f tt
  ifT false f g = g

  ifσ : ∀ d t {x x′ y y′ : Tm} → (T (mTm d t) → x′ ≡ x [ σ ]tm) → y′ ≡ y [ σ ]tm →
        (if mTm d (t [ σ ]tm) then x′ else y′) ≡ (if mTm d t then x else y) [ σ ]tm
  ifσ d t {x} {x′} {y} {y′} f g = trans (cong (λ z → if z then x′ else y′) (mTmσ d t)) (ifT (mTm d t) f g)

  comp-[] : ∀ f C z g → comp f C z g [ σ ]tm ≡ comp (f [ σ ]tm) (C [ σ ]ty) (z [ σ ]tm) (g [ σ ]tm)
  comp-[] = rwT-[] 0 0

  bvSub-∘ : ∀ k → bvSub k ∘ σ ≡ bvSub k
  bvSub-∘ zero    = refl
  bvSub-∘ (suc k) = cong (_,ₛ bvar 0 k) (bvSub-∘ k)

  mapSnd : ∀ bs → mapL snd (mapP bs) ≡ mapT (mapL snd bs)
  mapSnd bs = trans (LG.map-map sP snd (λ x → snd x [ σ ]tm) (λ _ → refl) bs)
                    (sym (LG.map-map snd (_[ σ ]tm) (λ x → snd x [ σ ]tm) (λ _ → refl) bs))

  lenDrop : ∀ T′ → len (dropθ T′) ≡ len (dropθ (T′ [ σ ]tel))
  lenDrop ε             = refl
  lenDrop (Δ ▸[ _ ] _) = sym (len-tel[] Δ σ)

  ryq : ∀ T⁺ → bnd (inj (brep kLeg pt)) 0 (shTel 1 T⁺) (bvSub (len (dropθ T⁺))) [ σ ]tm
               ≡ bnd (inj (brep kLeg pt)) 0 (shTel 1 (T⁺ [ σ ]tel)) (bvSub (len (dropθ (T⁺ [ σ ]tel))))
  ryq T⁺ = cong₂ (bnd (inj (brep kLeg pt)) 0) (sh-[]tel 1 T⁺ σ l) bq
    where
    lq : len (dropθ T⁺) ≡ len (dropθ (T⁺ [ σ ]tel))
    lq = lenDrop T⁺
    bq : bvSub (len (dropθ T⁺)) ∘ σ ≡ bvSub (len (dropθ (T⁺ [ σ ]tel)))
    bq = trans (bvSub-∘ (len (dropθ T⁺))) (cong bvSub lq)

  ThR : Datum → Datum → Set
  ThR D D′ = ∀ k → Datum.th D k [ σ ]tm ≡ Datum.th D′ k

  -- An identity cell's body.
  idBody-[] : ∀ n D D′ d Θ′ L⁻ W π xi yi c c⁻ c⁺ →
    itemAct n D′ (suc d) (c [ σ ]tm) (c⁻ [ σ ]tm) (c⁺ [ σ ]tm) ≡ itemAct n D (suc d) c c⁻ c⁺ [ σ ]tm →
    idBody n D′ d Θ′ (L⁻ [ σ ]tel) (W [ σ ]tm) (π [ σ ]tm) xi yi (c [ σ ]tm) (c⁻ [ σ ]tm) (c⁺ [ σ ]tm)
    ≡ idBody n D d Θ′ L⁻ W π xi yi c c⁻ c⁺ [ σ ]tm
  idBody-[] n D D′ d Θ′ L⁻ W π xi yi c c⁻ c⁺ eh =
    sym (trans (rwT-[] 1 0 s12 (arr (arr ⋆ W c⁺) C pxh) z s3) (cong₄ (Cy.rwT 1 0) s12q Cq zq s3q))
    where
    h h′ πx πy pxid pxh s1 s2 s3 s12 C z : Tm
    h    = itemAct n D (suc d) c c⁻ c⁺
    h′   = itemAct n D′ (suc d) (c [ σ ]tm) (c⁻ [ σ ]tm) (c⁺ [ σ ]tm)
    πx   = bnd (inj (brep kLeg Θ′)) xi L⁻ ⟨⟩
    πy   = bnd (inj (brep kLeg Θ′)) yi L⁻ ⟨⟩
    pxid = comp πx (arr ⋆ W c⁻) c⁻ (srcId c⁻)
    pxh  = comp πx (arr ⋆ W c⁻) c⁺ h
    s1   = Cy.rwT 0 1 π (arr (arr ⋆ W c⁻) πy pxid) c⁺ h
    s2   = Cy.rwT 0 1 (srcRu W c⁻ πx) (arr (arr ⋆ W c⁻) pxid πx) c⁺ h
    s3   = srcRu′ W c⁺ pxh
    s12  = Cy.rwT 1 0 s1 (arr (arr ⋆ W c⁺) (comp πy (arr ⋆ W c⁻) c⁺ h) (comp pxid (arr ⋆ W c⁻) c⁺ h)) pxh s2
    C    = comp πy (arr ⋆ W c⁻) c⁺ h
    z    = comp pxh (arr ⋆ W c⁺) c⁺ (srcId c⁺)
    eh′ : h [ σ ]tm ≡ h′
    eh′ = sym eh
    -- primed: the same from the substituted inputs
    πx′ πy′ pxid′ pxh′ s1′ s2′ s12′ : Tm
    πx′   = bnd (inj (brep kLeg Θ′)) xi (L⁻ [ σ ]tel) ⟨⟩
    πy′   = bnd (inj (brep kLeg Θ′)) yi (L⁻ [ σ ]tel) ⟨⟩
    W′ c⁻′ c⁺′ : Tm
    W′ = W [ σ ]tm
    c⁻′ = c⁻ [ σ ]tm
    c⁺′ = c⁺ [ σ ]tm
    pxid′ = comp πx′ (arr ⋆ W′ c⁻′) c⁻′ (srcId c⁻′)
    pxh′  = comp πx′ (arr ⋆ W′ c⁻′) c⁺′ h′
    s1′   = Cy.rwT 0 1 (π [ σ ]tm) (arr (arr ⋆ W′ c⁻′) πy′ pxid′) c⁺′ h′
    s2′   = Cy.rwT 0 1 (srcRu W′ c⁻′ πx′) (arr (arr ⋆ W′ c⁻′) pxid′ πx′) c⁺′ h′
    s12′  = Cy.rwT 1 0 s1′ (arr (arr ⋆ W′ c⁺′) (comp πy′ (arr ⋆ W′ c⁻′) c⁺′ h′) (comp pxid′ (arr ⋆ W′ c⁻′) c⁺′ h′)) pxh′ s2′
    pxidq : pxid [ σ ]tm ≡ pxid′
    pxidq = comp-[] πx (arr ⋆ W c⁻) c⁻ (srcId c⁻)
    pxhq : pxh [ σ ]tm ≡ pxh′
    pxhq = trans (comp-[] πx (arr ⋆ W c⁻) c⁺ h) (cong (comp πx′ (arr ⋆ W′ c⁻′) c⁺′) eh′)
    Cq′ : C [ σ ]tm ≡ comp πy′ (arr ⋆ W′ c⁻′) c⁺′ h′
    Cq′ = trans (comp-[] πy (arr ⋆ W c⁻) c⁺ h) (cong (comp πy′ (arr ⋆ W′ c⁻′) c⁺′) eh′)
    cpidq : comp pxid (arr ⋆ W c⁻) c⁺ h [ σ ]tm ≡ comp pxid′ (arr ⋆ W′ c⁻′) c⁺′ h′
    cpidq = trans (comp-[] pxid (arr ⋆ W c⁻) c⁺ h) (cong₂ (λ a b → comp a (arr ⋆ W′ c⁻′) c⁺′ b) pxidq eh′)
    s1q : s1 [ σ ]tm ≡ s1′
    s1q = trans (rwT-[] 0 1 π (arr (arr ⋆ W c⁻) πy pxid) c⁺ h)
                (cong₂ (λ a b → Cy.rwT 0 1 (π [ σ ]tm) (arr (arr ⋆ W′ c⁻′) πy′ a) c⁺′ b) pxidq eh′)
    s2q : s2 [ σ ]tm ≡ s2′
    s2q = trans (rwT-[] 0 1 (srcRu W c⁻ πx) (arr (arr ⋆ W c⁻) pxid πx) c⁺ h)
                (cong₂ (λ a b → Cy.rwT 0 1 (srcRu W′ c⁻′ πx′) (arr (arr ⋆ W′ c⁻′) a πx′) c⁺′ b) pxidq eh′)
    s12q : s12 [ σ ]tm ≡ s12′
    s12q = trans (rwT-[] 1 0 s1 (arr (arr ⋆ W c⁺) C (comp pxid (arr ⋆ W c⁻) c⁺ h)) pxh s2)
                 (cong₄ (λ a X b e → Cy.rwT 1 0 a X b e) s1q (cong₂ (arr (arr ⋆ W′ c⁺′)) Cq′ cpidq) pxhq s2q)
    Cq : (arr (arr ⋆ W c⁺) C pxh) [ σ ]ty ≡ arr (arr ⋆ W′ c⁺′) (comp πy′ (arr ⋆ W′ c⁻′) c⁺′ h′) pxh′
    Cq = cong₂ (arr (arr ⋆ W′ c⁺′)) Cq′ pxhq
    zq : z [ σ ]tm ≡ comp pxh′ (arr ⋆ W′ c⁺′) c⁺′ (srcId c⁺′)
    zq = trans (comp-[] pxh (arr ⋆ W c⁺) c⁺ (srcId c⁺)) (cong (λ a → comp a (arr ⋆ W′ c⁺′) c⁺′ (srcId c⁺′)) pxhq)
    s3q : s3 [ σ ]tm ≡ srcRu′ W′ c⁺′ pxh′
    s3q = cong (srcRu′ W′ c⁺′) pxhq

  mutual
    actN-[] : ∀ n D D′ → ThR D D′ → ∀ d S S⁻ S⁺ → T (mTm d S) → AlTm S S⁻ → AlTm S S⁺ →
              actN n D′ d (S [ σ ]tm) (S⁻ [ σ ]tm) (S⁺ [ σ ]tm) ≡ actN n D d S S⁻ S⁺ [ σ ]tm
    actN-[] zero    D D′ R d S S⁻ S⁺ m a⁻ a⁺ = refl
    actN-[] (suc n) D D′ R d (var _)       S⁻ S⁺ () a⁻ a⁺
    actN-[] (suc n) D D′ R d (bvar _ _)    S⁻ S⁺ m  a⁻ a⁺ = refl
    actN-[] (suc n) D D′ R d (coh _ _ _)   S⁻ S⁺ m  a⁻ a⁺ = refl
    actN-[] (suc n) D D′ R d (cst _)       S⁻ S⁺ () a⁻ a⁺
    actN-[] (suc n) D D′ R d (bnd b (suc y) Tel τ)      S⁻ S⁺ m a⁻ a⁺ = refl
    actN-[] (suc n) D D′ R d (bnd b zero Tel (τ ,ₛ t)) S⁻ S⁺ m a⁻ a⁺ = refl
    actN-[] (suc n) D D′ R d S@(bnd b zero Tel ⟨⟩) S⁻ S⁺ m (al-lc p) a⁺ = ⊥-elim (mTm-nlc d S m p)
    actN-[] (suc n) D D′ R d S@(bnd b zero Tel ⟨⟩) S⁻ S⁺ m (al-bnd _ _) (al-lc p) = ⊥-elim (mTm-nlc d S m p)
    actN-[] (suc n) D D′ R d S@(bnd b zero Tel ⟨⟩) (bnd b⁻ y⁻ T₁ τ⁻) (bnd b⁺ y⁺ T₃ τ⁺) m (al-bnd a₁ _) (al-bnd a₃ _) =
      trans (actN-view n D′ d b (Tel [ σ ]tel) (bnd b⁻ y⁻ T₁ τ⁻ [ σ ]tm) (bnd b⁺ y⁺ T₃ τ⁺ [ σ ]tm))
     (trans (cong₃ (actNv n D′ d (Tel [ σ ]tel) (bnd b⁻ y⁻ T₁ τ⁻ [ σ ]tm) (bnd b⁺ y⁺ T₃ τ⁺ [ σ ]tm))
                   (limOcc-[] S tt) (muOcc-[] S tt) (resOcc-[] S tt))
     (trans (actNv-[] n D D′ R d b Tel b⁻ y⁻ T₁ τ⁻ b⁺ y⁺ T₃ τ⁺ a₁ a₃ (limOcc S) refl (muOcc S) (resOcc S))
            (cong (_[ σ ]tm) (sym (actN-view n D d b Tel (bnd b⁻ y⁻ T₁ τ⁻) (bnd b⁺ y⁺ T₃ τ⁺))))))

    actNv-[] : ∀ n D D′ → ThR D D′ → ∀ d b Tel b⁻ y⁻ T₁ τ⁻ b⁺ y⁺ T₃ τ⁺ → AlTel Tel T₁ → AlTel Tel T₃ →
               ∀ lo → limOcc (bnd b zero Tel ⟨⟩) ≡ lo → ∀ mo ro →
               actNv n D′ d (Tel [ σ ]tel) (bnd b⁻ y⁻ T₁ τ⁻ [ σ ]tm) (bnd b⁺ y⁺ T₃ τ⁺ [ σ ]tm)
                     (mapMb (λ p → fst p , snd p [ σ ]tel) lo) (mapMb (_[ σ ]tel) mo) (mapMb sRes ro)
               ≡ actNv n D d Tel (bnd b⁻ y⁻ T₁ τ⁻) (bnd b⁺ y⁺ T₃ τ⁺) lo mo ro [ σ ]tm
    actNv-[] n D D′ R d b Tel b⁻ y⁻ T₁ τ⁻ b⁺ y⁺ T₃ τ⁺ a₁ a₃ (just (Θ′ , X)) e mo ro =
      trans (cong₂ (λ W LW → actLim n D′ d Θ′ W LW (T₁ [ σ ]tel) (T₃ [ σ ]tel) (Tel [ σ ]tel))
                   (sym (sh-[]tm 0 (bnd b⁻ y⁻ T₁ τ⁻) σ l)) (sym (sh-[]tel 1 T₁ σ l)))
            (actLim-[] n D D′ R d Θ′ (shTm 0 (bnd b⁻ y⁻ T₁ τ⁻)) (shTel 1 T₁) T₁ T₃ Tel (fst ok)
                       (trans (lenTags T₃) (trans (sym (alLen a₃)) (snd ok))) a₁ a₃)
      where ok = limOcc-ok b Tel Θ′ X e
    actNv-[] n D D′ R d b Tel b⁻ y⁻ T₁ τ⁻ b⁺ y⁺ T₃ τ⁺ a₁ a₃ nothing e (just _) ro =
      muAct-[] n D D′ R d (bnd b⁺ y⁺ T₃ τ⁺) Tel T₁ T₃ a₁ a₃
    actNv-[] n D D′ R d b Tel b⁻ y⁻ T₁ τ⁻ b⁺ y⁺ T₃ τ⁺ a₁ a₃ nothing e nothing (just (lb , (p , c))) =
      resAct-[] n D D′ R d lb Tel T₁ T₃ b⁻ y⁻ τ⁻ b⁺ y⁺ τ⁺ a₁ a₃
    actNv-[] n D D′ R d b Tel b⁻ y⁻ T₁ τ⁻ b⁺ y⁺ T₃ τ⁺ a₁ a₃ nothing e nothing nothing = refl

    actLim-[] : ∀ n D D′ → ThR D D′ → ∀ d Θ′ W LW T₁ T₃ Tel → T (shapeOK Θ′) → lengthL (tagsOf T₃) ≡ P.len Θ′ →
                AlTel Tel T₁ → AlTel Tel T₃ →
                actLim n D′ d Θ′ (W [ σ ]tm) (LW [ σ ]tel) (T₁ [ σ ]tel) (T₃ [ σ ]tel) (Tel [ σ ]tel)
                ≡ actLim n D d Θ′ W LW T₁ T₃ Tel [ σ ]tm
    actLim-[] n D D′ R d Θ′ W LW T₁ T₃ Tel ok eθ a₁ a₃ =
      cong (λ z → bnd (inj (brep kLam Θ′)) 0 z ⟨⟩)
        (trans (cong (tagAllT ((T₃ [ σ ]tel) ▸ tag ⋆ (W [ σ ]tm)))
                     (trans (cong (λ θs → actBodies n D′ d Θ′ (W [ σ ]tm) (LW [ σ ]tel) θs (Tel [ σ ]tel) (T₁ [ σ ]tel) (T₃ [ σ ]tel))
                                  (tagsOf-[] T₃))
                            (actBodies-[] n D D′ R d Θ′ W LW (tagsOf T₃) Tel T₁ T₃ ok eθ a₁ a₃)))
               (tagAllT-[] (T₃ ▸ tag ⋆ W) (actBodies n D d Θ′ W LW (tagsOf T₃) Tel T₁ T₃)))

    actBodies-[] : ∀ n D D′ → ThR D D′ → ∀ d Θ′ W L⁻ θs⁺ Tel T₁ T₃ → T (shapeOK Θ′) → lengthL θs⁺ ≡ P.len Θ′ →
      AlTel Tel T₁ → AlTel Tel T₃ →
      actBodies n D′ d Θ′ (W [ σ ]tm) (L⁻ [ σ ]tel) (mapT θs⁺) (Tel [ σ ]tel) (T₁ [ σ ]tel) (T₃ [ σ ]tel)
      ≡ mapP (actBodies n D d Θ′ W L⁻ θs⁺ Tel T₁ T₃)
    actBodies-[] n D D′ R d Θ′ W L⁻ θs⁺ ε ε ε ok eθ alε alε = refl
    actBodies-[] n D D′ R d Θ′ W L⁻ θs⁺ (Tel ▸[ ms ] A) (T₁ ▸[ m₁ ] A₁) (T₃ ▸[ m₃ ] A₃) ok eθ (al▸ a₁ b₁) (al▸ a₃ b₃) =
      trans (cong₂ (λ bs′ g′ → bs′ ++ ((cellTy Θ′ g′ (mapT θs⁺ ++ ((W [ σ ]tm) ∷ mapL snd bs′)) ,
                                         actCell n D′ d Θ′ (L⁻ [ σ ]tel) g′ (W [ σ ]tm)
                                           (bnd (inj (brep kLeg Θ′)) g′ (L⁻ [ σ ]tel) ⟨⟩) (A [ σ ]ty)
                                           (tagTm (A₁ [ σ ]ty)) (tagTm (A₃ [ σ ]ty))) ∷ []))
                   (actBodies-[] n D D′ R d Θ′ W L⁻ θs⁺ Tel T₁ T₃ ok eθ a₁ a₃) (len-tel[] Tel σ))
     (trans (cong (λ x → mapP bs ++ (x ∷ [])) (cong₂ _,_ cq aq))
            (sym (LG.map-++ sP bs (_ ∷ []))))
      where
      bs : List (Ty × Tm)
      bs = actBodies n D d Θ′ W L⁻ θs⁺ Tel T₁ T₃
      lenq : lengthL (θs⁺ ++ (W ∷ mapL snd bs)) ≡ suc (P.len Θ′ + len Tel)
      lenq = trans (LG.lengthL-++ θs⁺ (W ∷ mapL snd bs))
                   (trans (cong₂ _+_ eθ (cong suc (trans (LG.lengthL-map snd bs) (actBodies-len n D d Θ′ W L⁻ θs⁺ Tel T₁ T₃ a₁ a₃))))
                          (+-suc (P.len Θ′) (len Tel)))
      cq : cellTy Θ′ (len Tel) (mapT θs⁺ ++ ((W [ σ ]tm) ∷ mapL snd (mapP bs))) ≡ cellTy Θ′ (len Tel) (θs⁺ ++ (W ∷ mapL snd bs)) [ σ ]ty
      cq = trans (cong (λ z → cellTy Θ′ (len Tel) (mapT θs⁺ ++ ((W [ σ ]tm) ∷ z))) (mapSnd bs))
                 (trans (cong (cellTy Θ′ (len Tel)) (sym (LG.map-++ (_[ σ ]tm) θs⁺ (W ∷ mapL snd bs))))
                        (cellTy-[] Θ′ (len Tel) (θs⁺ ++ (W ∷ mapL snd bs)) ok lenq))
      aq = actCell-[] n D D′ R d Θ′ L⁻ (len Tel) W (bnd (inj (brep kLeg Θ′)) (len Tel) L⁻ ⟨⟩) A A₁ A₃ b₁ b₃

    actCell-[] : ∀ n D D′ → ThR D D′ → ∀ d Θ′ L⁻ g W π A A₁ A₃ → AlTy A A₁ → AlTy A A₃ →
      actCell n D′ d Θ′ (L⁻ [ σ ]tel) g (W [ σ ]tm) (π [ σ ]tm) (A [ σ ]ty) (tagTm (A₁ [ σ ]ty)) (tagTm (A₃ [ σ ]ty))
      ≡ actCell n D d Θ′ L⁻ g W π A (tagTm A₁) (tagTm A₃) [ σ ]tm
    actCell-[] n D D′ R d Θ′ L⁻ g W π ⋆ ⋆ ⋆ al⋆ al⋆ = refl
    actCell-[] n D D′ R d Θ′ L⁻ g W π (arr ⋆ t u) (arr ⋆ t₁ u₁) (arr ⋆ t₃ u₃) (alArr al⋆ a₁ _) (alArr al⋆ a₃ _) =
      ifσ (suc d) t
        (λ m → trans (cong (comp (π [ σ ]tm) (arr ⋆ (W [ σ ]tm) (t₁ [ σ ]tm)) (t₃ [ σ ]tm))
                           (itemAct-[] n D D′ R (suc d) t t₁ t₃ m a₁ a₃))
                     (sym (comp-[] π (arr ⋆ W t₁) t₃ (itemAct n D (suc d) t t₁ t₃))))
        refl
    actCell-[] n D D′ R d Θ′ L⁻ g W π (arr (arr B x y) t u) (arr (arr _ _ _) t₁ u₁) (arr (arr _ _ _) t₃ u₃)
               (alArr (alArr _ _ _) a₁ _) (alArr (alArr _ _ _) a₃ _) =
      ifσ (suc d) t (λ m → idCell-[] n D D′ R d Θ′ L⁻ g W π t t₁ t₃ m a₁ a₃) refl

    idCell-[] : ∀ n D D′ → ThR D D′ → ∀ d Θ′ L⁻ g W π t t⁻ t⁺ → T (mTm (suc d) t) → AlTm t t⁻ → AlTm t t⁺ →
      idCell n D′ d Θ′ (L⁻ [ σ ]tel) g (W [ σ ]tm) (π [ σ ]tm) (t [ σ ]tm) (t⁻ [ σ ]tm) (t⁺ [ σ ]tm)
      ≡ idCell n D d Θ′ L⁻ g W π t t⁻ t⁺ [ σ ]tm
    idCell-[] n D D′ R d Θ′ L⁻ g W π t t⁻ t⁺ m a⁻ a⁺ with P.lookup Θ′ g
    ... | nothing = refl
    ... | just P.⋆ = refl
    ... | just (P.arr (P.arr _ _ _) _ _) = refl
    ... | just (P.arr P.⋆ (P.coh _ _ _) _) = refl
    ... | just (P.arr P.⋆ (P.cst ()) _)
    ... | just (P.arr P.⋆ (P.var _) (P.coh _ _ _)) = refl
    ... | just (P.arr P.⋆ (P.var _) (P.cst ()))
    ... | just (P.arr P.⋆ (P.var xi) (P.var yi)) rewrite srcIdArg-[] t (mTm-NV (suc d) t m) with srcIdArg t in e
    ...   | nothing = refl
    ...   | just c rewrite srcIdArg-[] t⁻ (srcId-NV (suc d) t t⁻ c m e a⁻) with srcIdArg t⁻ in e⁻
    ...     | nothing = refl
    ...     | just c⁻ rewrite srcIdArg-[] t⁺ (srcId-NV (suc d) t t⁺ c m e a⁺) with srcIdArg t⁺ in e⁺
    ...       | nothing = refl
    ...       | just c⁺ =
      idBody-[] n D D′ d Θ′ L⁻ W π xi yi c c⁻ c⁺
        (itemAct-[] n D D′ R (suc d) c c⁻ c⁺ (srcId-m (suc d) t c m e)
                    (srcId-al (suc d) t t⁻ c c⁻ m e e⁻ a⁻) (srcId-al (suc d) t t⁺ c c⁺ m e e⁺ a⁺))

    itemAct-[] : ∀ n D D′ → ThR D D′ → ∀ d t t⁻ t⁺ → T (mTm d t) → AlTm t t⁻ → AlTm t t⁺ →
      itemAct n D′ d (t [ σ ]tm) (t⁻ [ σ ]tm) (t⁺ [ σ ]tm) ≡ itemAct n D d t t⁻ t⁺ [ σ ]tm
    itemAct-[] n D D′ R d (var _) t⁻ t⁺ () a⁻ a⁺
    itemAct-[] n D D′ R d (bvar e k) t⁻ t⁺ m a⁻ a⁺ =
      ifT (e ==ℕ d) (λ _ → trans (cong (shN d) (sym (R k))) (shN-[] d (Datum.th D k))) refl
    itemAct-[] n D D′ R d (coh _ _ _) t⁻ t⁺ m a⁻ a⁺ = refl
    itemAct-[] n D D′ R d (cst _) t⁻ t⁺ () a⁻ a⁺
    itemAct-[] n D D′ R d t@(bnd _ _ _ _) t⁻ t⁺ m a⁻ a⁺ = actN-[] n D D′ R d t t⁻ t⁺ m a⁻ a⁺

    resAct-[] : ∀ n D D′ → ThR D D′ → ∀ d lb Tel T₁ T₃ b⁻ y⁻ τ⁻ b⁺ y⁺ τ⁺ → AlTel Tel T₁ → AlTel Tel T₃ →
      resAct n D′ d lb (Tel [ σ ]tel) (bnd b⁻ y⁻ T₁ τ⁻ [ σ ]tm) (bnd b⁺ y⁺ T₃ τ⁺ [ σ ]tm)
      ≡ resAct n D d lb Tel (bnd b⁻ y⁻ T₁ τ⁻) (bnd b⁺ y⁺ T₃ τ⁺) [ σ ]tm
    resAct-[] n D D′ R d lb ε ε ε b⁻ y⁻ τ⁻ b⁺ y⁺ τ⁺ alε alε = refl
    resAct-[] n D D′ R d lb _ _ _ b⁻ y⁻ τ⁻ b⁺ y⁺ τ⁺ (al▸ alε _) (al▸ alε _) = refl
    resAct-[] n D D′ R d lb _ _ _ b⁻ y⁻ τ⁻ b⁺ y⁺ τ⁺ (al▸ (al▸ (al▸ _ _) _) _) (al▸ (al▸ (al▸ _ _) _) _) = refl
    resAct-[] n D D′ R d lb _ _ _ b⁻ y⁻ τ⁻ b⁺ y⁺ τ⁺ (al▸ (al▸ alε al⋆) al⋆) (al▸ (al▸ alε al⋆) al⋆) = refl
    resAct-[] n D D′ R d lb _ _ _ b⁻ y⁻ τ⁻ b⁺ y⁺ τ⁺ (al▸ (al▸ alε al⋆) (alArr al⋆ _ _)) (al▸ (al▸ alε al⋆) (alArr al⋆ _ _)) = refl
    resAct-[] n D D′ R d lb _ _ _ b⁻ y⁻ τ⁻ b⁺ y⁺ τ⁺ (al▸ (al▸ alε al⋆) (alArr (alArr _ _ _) _ _)) (al▸ (al▸ alε al⋆) (alArr (alArr _ _ _) _ _)) = refl
    resAct-[] n D D′ R d lb _ _ _ b⁻ y⁻ τ⁻ b⁺ y⁺ τ⁺ (al▸ (al▸ alε (alArr (alArr _ _ _) _ _)) al⋆) (al▸ (al▸ alε (alArr (alArr _ _ _) _ _)) al⋆) = refl
    resAct-[] n D D′ R d lb _ _ _ b⁻ y⁻ τ⁻ b⁺ y⁺ τ⁺ (al▸ (al▸ alε (alArr (alArr _ _ _) _ _)) (alArr al⋆ _ _)) (al▸ (al▸ alε (alArr (alArr _ _ _) _ _)) (alArr al⋆ _ _)) = refl
    resAct-[] n D D′ R d lb _ _ _ b⁻ y⁻ τ⁻ b⁺ y⁺ τ⁺ (al▸ (al▸ alε (alArr (alArr _ _ _) _ _)) (alArr (alArr _ _ _) _ _)) (al▸ (al▸ alε (alArr (alArr _ _ _) _ _)) (alArr (alArr _ _ _) _ _)) = refl
    resAct-[] n D D′ R d lb _ _ _ b⁻ y⁻ τ⁻ b⁺ y⁺ τ⁺ (al▸ (al▸ alε (alArr al⋆ _ _)) al⋆) (al▸ (al▸ alε (alArr al⋆ _ _)) al⋆) = refl
    resAct-[] n D D′ R d lb _ _ _ b⁻ y⁻ τ⁻ b⁺ y⁺ τ⁺ (al▸ (al▸ alε (alArr al⋆ _ _)) (alArr (alArr _ _ _) _ _)) (al▸ (al▸ alε (alArr al⋆ _ _)) (alArr (alArr _ _ _) _ _)) = refl
    resAct-[] n D D′ R d lb ((ε ▸[ m₁ ] arr ⋆ p u) ▸[ m₂ ] arr ⋆ c v) ((ε ▸[ n₁ ] arr ⋆ p₁ u₁) ▸[ n₂ ] arr ⋆ c₁ v₁)
              ((ε ▸[ k₁ ] arr ⋆ p₃ u₃) ▸[ k₂ ] arr ⋆ c₃ v₃)
              b⁻ y⁻ τ⁻ b⁺ y⁺ τ⁺ (al▸ (al▸ alε (alArr al⋆ _ _)) (alArr al⋆ ac₁ _)) (al▸ (al▸ alε (alArr al⋆ _ _)) (alArr al⋆ ac₃ _)) =
      trans (cong (resB n D′ d lb (p [ σ ]tm) (c [ σ ]tm) (c₁ [ σ ]tm) (c₃ [ σ ]tm))
                  (sym (sh-[]tm 0 (bnd b⁻ y⁻ ((ε ▸[ n₁ ] arr ⋆ p₁ u₁) ▸[ n₂ ] arr ⋆ c₁ v₁) τ⁻) σ l)))
            (resB-[] n D D′ R d lb p c c₁ c₃ (shTm 0 (bnd b⁻ y⁻ ((ε ▸[ n₁ ] arr ⋆ p₁ u₁) ▸[ n₂ ] arr ⋆ c₁ v₁) τ⁻)) ac₁ ac₃)

    resB-[] : ∀ n D D′ → ThR D D′ → ∀ d lb p c c⁻ c⁺ Rr → AlTm c c⁻ → AlTm c c⁺ →
      resB n D′ d lb (p [ σ ]tm) (c [ σ ]tm) (c⁻ [ σ ]tm) (c⁺ [ σ ]tm) (Rr [ σ ]tm) ≡ resB n D d lb p c c⁻ c⁺ Rr [ σ ]tm
    resB-[] n D D′ R d lb p c c⁻ c⁺ Rr a⁻ a⁺ =
      cong₂ (λ L Bt → bnd (resLamB lb) 0 ((((ε ▸ tag ⋆ (p [ σ ]tm)) ▸ tag ⋆ (c⁺ [ σ ]tm)) ▸ tag ⋆ (Rr [ σ ]tm))
                                           ▸ tag (arr ⋆ L (c⁺ [ σ ]tm)) Bt) ⟨⟩)
            (lstK2-[] lb p Rr)
            (ifσ (suc d) c
              (λ m → trans (cong₃ (λ E L h → comp E (arr ⋆ L (c⁻ [ σ ]tm)) (c⁺ [ σ ]tm) h) evq (lstK2-[] lb p Rr)
                                  (itemAct-[] n D D′ R (suc d) c c⁻ c⁺ m a⁻ a⁺))
                           (sym (comp-[] ev (arr ⋆ (lstK2 lb p Rr) c⁻) c⁺ (itemAct n D (suc d) c c⁻ c⁺))))
              evq)
      where
      ev : Tm
      ev = bnd (resLegB lb) 0 ((ε ▸ tag ⋆ (shTm 0 p)) ▸ tag ⋆ (shTm 0 c⁻)) ⟨⟩
      evq : bnd (resLegB lb) 0 ((ε ▸ tag ⋆ (shTm 0 (p [ σ ]tm))) ▸ tag ⋆ (shTm 0 (c⁻ [ σ ]tm))) ⟨⟩ ≡ ev [ σ ]tm
      evq = cong₂ (λ a e → bnd (resLegB lb) 0 ((ε ▸ tag ⋆ a) ▸ tag ⋆ e) ⟨⟩) (sym (sh-[]tm 0 p σ l)) (sym (sh-[]tm 0 c⁻ σ l))

    muAct-[] : ∀ n D D′ → ThR D D′ → ∀ d S⁺ Tel T₁ T₃ → AlTel Tel T₁ → AlTel Tel T₃ →
      muAct n D′ d (S⁺ [ σ ]tm) (Tel [ σ ]tel) (T₁ [ σ ]tel) (T₃ [ σ ]tel) ≡ muAct n D d S⁺ Tel T₁ T₃ [ σ ]tm
    muAct-[] n D D′ R d S⁺ ε ε ε alε alε = refl
    muAct-[] n D D′ R d S⁺ (Δ ▸[ ms ] A) (T₁′ ▸[ m₁ ] A₁) (T₃′ ▸[ m₃ ] A₃) (al▸ a₁ _) (al▸ a₃ _) =
      cong (bnd (inj (brep kLeg pt)) 0 ((T₁′ ▸[ m₁ ] A₁) [ σ ]tel))
           (muModel-[] n D D′ R d S⁺ (T₃′ ▸[ m₃ ] A₃) Δ T₁′ T₃′ a₁ a₃)

    muModel-[] : ∀ n D D′ → ThR D D′ → ∀ d M⁺ T⁺ Δ Δ⁻ Δ⁺ → AlTel Δ Δ⁻ → AlTel Δ Δ⁺ →
      muModel n D′ d (M⁺ [ σ ]tm) (T⁺ [ σ ]tel) (Δ [ σ ]tel) (Δ⁻ [ σ ]tel) (Δ⁺ [ σ ]tel) ≡ muModel n D d M⁺ T⁺ Δ Δ⁻ Δ⁺ ∘ σ
    muModel-[] n D D′ R d M⁺ T⁺ ε ε ε alε alε = refl
    muModel-[] n D D′ R d M⁺ T⁺ _ _ _ (al▸ _ al⋆) (al▸ _ al⋆) = refl
    muModel-[] n D D′ R d M⁺ T⁺ _ _ _ (al▸ _ (alArr (alArr _ _ _) _ _)) (al▸ _ (alArr (alArr _ _ _) _ _)) = refl
    muModel-[] n D D′ R d M⁺ T⁺ (Δ ▸[ ms ] arr ⋆ w u) (Δ⁻ ▸[ ms⁻ ] arr ⋆ w⁻ u⁻) (Δ⁺ ▸[ ms⁺ ] arr ⋆ w⁺ u⁺)
               (al▸ a⁻ (alArr al⋆ aw⁻ _)) (al▸ a⁺ (alArr al⋆ aw⁺ _)) =
      trans (oT-def n D′ d (M⁺ [ σ ]tm) (T⁺ [ σ ]tel) (Δ [ σ ]tel) ms (w [ σ ]tm) (u [ σ ]tm)
                    (Δ⁻ [ σ ]tel) ms⁻ (w⁻ [ σ ]tm) (u⁻ [ σ ]tm) (Δ⁺ [ σ ]tel) ms⁺ (w⁺ [ σ ]tm) (u⁺ [ σ ]tm))
     (trans (cong₂ _,ₛ_ (muModel-[] n D D′ R d M⁺ T⁺ Δ Δ⁻ Δ⁺ a⁻ a⁺)
              (trans (cong₄ (muOp n D′ d (M⁺ [ σ ]tm)) (instY-[] Cy.junk w) (instY-[] M⁺ w⁻) (instY-[] M⁺ w⁺)
                            (trans (cong (λ k → oT n (T⁺ [ σ ]tel) k (M⁺ [ σ ]tm) (w⁺ [ σ ]tm)) (len-tel[] Δ σ))
                                   (oT-[] n T⁺ (len Δ) M⁺ w⁺)))
                     (muOp-[] n D D′ R d M⁺ (instY Cy.junk w) (instY M⁺ w⁻) (instY M⁺ w⁺) (oT n T⁺ (len Δ) M⁺ w⁺)
                              (al-instTm 0 (⟨⟩ ,ₛ shTm 0 M⁺) aw⁻) (al-instTm 0 (⟨⟩ ,ₛ shTm 0 M⁺) aw⁺))))
            (cong (_∘ σ) (sym (oT-def n D d M⁺ T⁺ Δ ms w u Δ⁻ ms⁻ w⁻ u⁻ Δ⁺ ms⁺ w⁺ u⁺))))

    oT-[] : ∀ n T⁺ k M⁺ w⁺ → oT n (T⁺ [ σ ]tel) k (M⁺ [ σ ]tm) (w⁺ [ σ ]tm) ≡ oT n T⁺ k M⁺ w⁺ [ σ ]tm
    oT-[] n T⁺ k M⁺ w⁺ =
      cong₂ (λ W Bo → bnd (inj (brep kLam pt)) 0 (((T⁺ [ σ ]tel) ▸ tag ⋆ W) ▸ tag (arr ⋆ W (bvar 0 0)) Bo) ⟨⟩) wiq
        (ifσ 0 w⁺
          (λ m → trans (cong (λ W → comp (itemAct n Dry′ 0 (w⁺ [ σ ]tm) W (w⁺ [ σ ]tm)) (arr ⋆ W (w⁺ [ σ ]tm)) (bvar 0 0) (bvar 0 k)) wiq)
                (trans (cong (λ h → comp h (arr ⋆ (wi [ σ ]tm) (w⁺ [ σ ]tm)) (bvar 0 0) (bvar 0 k))
                             (itemAct-[] n Dry Dry′ Rry 0 w⁺ wi w⁺ m alwi (al-reflTm w⁺)))
                       (sym (comp-[] (itemAct n Dry 0 w⁺ wi w⁺) (arr ⋆ wi w⁺) (bvar 0 0) (bvar 0 k)))))
          refl)
      where
      wi ry ry′ : Tm
      wi = shTm 0 (instY M⁺ w⁺)
      ry = bnd (inj (brep kLeg pt)) 0 (shTel 1 T⁺) (bvSub (len (dropθ T⁺)))
      ry′ = bnd (inj (brep kLeg pt)) 0 (shTel 1 (T⁺ [ σ ]tel)) (bvSub (len (dropθ (T⁺ [ σ ]tel))))
      Dry Dry′ : Datum
      Dry = datum ⟨⟩ ⟨⟩ (λ _ → false) (λ _ → ry)
      Dry′ = datum ⟨⟩ ⟨⟩ (λ _ → false) (λ _ → ry′)
      wiq : shTm 0 (instY (M⁺ [ σ ]tm) (w⁺ [ σ ]tm)) ≡ wi [ σ ]tm
      wiq = trans (cong (shTm 0) (instY-[] M⁺ w⁺)) (sym (sh-[]tm 0 (instY M⁺ w⁺) σ l))
      rq : ry [ σ ]tm ≡ ry′
      rq = ryq T⁺
      Rry : ThR Dry Dry′
      Rry _ = rq
      alwi : AlTm w⁺ wi
      alwi = al-shTm 0 (al-lowTm 0 (al-opTm 0 (⟨⟩ ,ₛ shTm 0 M⁺) (al-reflTm w⁺)))

    muOp-[] : ∀ n D D′ → ThR D D′ → ∀ d M⁺ v v⁻ v⁺ o → AlTm v v⁻ → AlTm v v⁺ →
      muOp n D′ d (M⁺ [ σ ]tm) (v [ σ ]tm) (v⁻ [ σ ]tm) (v⁺ [ σ ]tm) (o [ σ ]tm) ≡ muOp n D d M⁺ v v⁻ v⁺ o [ σ ]tm
    muOp-[] n D D′ R d M⁺ v v⁻ v⁺ o a⁻ a⁺ = go (mTm d v) refl
      where
      go : ∀ b → mTm d v ≡ b → muOp n D′ d (M⁺ [ σ ]tm) (v [ σ ]tm) (v⁻ [ σ ]tm) (v⁺ [ σ ]tm) (o [ σ ]tm) ≡ muOp n D d M⁺ v v⁻ v⁺ o [ σ ]tm
      go false e = trans (muOp-false n D′ d (M⁺ [ σ ]tm) (v [ σ ]tm) (v⁻ [ σ ]tm) (v⁺ [ σ ]tm) (o [ σ ]tm) (trans (mTmσ d v) e))
                         (cong (_[ σ ]tm) (sym (muOp-false n D d M⁺ v v⁻ v⁺ o e)))
      go true  e = muOp-t n D D′ R d M⁺ v v⁻ v⁺ o (≡→T e) a⁻ a⁺

    -- the fallback: the source's action, then o
    muFb-[] : ∀ n D D′ → ThR D D′ → ∀ d M⁺ v v⁻ v⁺ o → AlTm v v⁻ → AlTm v v⁺ →
      (if mTm d (v [ σ ]tm) then comp (itemAct n D′ d (v [ σ ]tm) (v⁻ [ σ ]tm) (v⁺ [ σ ]tm)) (arr ⋆ (v⁻ [ σ ]tm) (v⁺ [ σ ]tm)) (M⁺ [ σ ]tm) (o [ σ ]tm) else (o [ σ ]tm))
      ≡ (if mTm d v then comp (itemAct n D d v v⁻ v⁺) (arr ⋆ v⁻ v⁺) M⁺ o else o) [ σ ]tm
    muFb-[] n D D′ R d M⁺ v v⁻ v⁺ o a⁻ a⁺ =
      ifσ d v (λ m → trans (cong (λ h → comp h (arr ⋆ (v⁻ [ σ ]tm) (v⁺ [ σ ]tm)) (M⁺ [ σ ]tm) (o [ σ ]tm))
                                 (itemAct-[] n D D′ R d v v⁻ v⁺ m a⁻ a⁺))
                           (sym (comp-[] (itemAct n D d v v⁻ v⁺) (arr ⋆ v⁻ v⁺) M⁺ o)))
              refl

    muOp-t : ∀ n D D′ → ThR D D′ → ∀ d M⁺ v v⁻ v⁺ o → T (mTm d v) → AlTm v v⁻ → AlTm v v⁺ →
      muOp n D′ d (M⁺ [ σ ]tm) (v [ σ ]tm) (v⁻ [ σ ]tm) (v⁺ [ σ ]tm) (o [ σ ]tm) ≡ muOp n D d M⁺ v v⁻ v⁺ o [ σ ]tm
    muOp-t n D D′ R d M⁺ (var _) v⁻ v⁺ o () a⁻ a⁺
    muOp-t n D D′ R d M⁺ (cst _) v⁻ v⁺ o () a⁻ a⁺
    muOp-t n D D′ R d M⁺ v@(bvar _ _) v⁻ v⁺ o m a⁻ a⁺ = muFb-[] n D D′ R d M⁺ v v⁻ v⁺ o a⁻ a⁺
    muOp-t n D D′ R d M⁺ v@(coh _ _ _) v⁻ v⁺ o m a⁻ a⁺ = muFb-[] n D D′ R d M⁺ v v⁻ v⁺ o a⁻ a⁺
    muOp-t n D D′ R d M⁺ v@(bnd _ _ _ _) v⁻ v⁺ o m (al-lc p) a⁺ = ⊥-elim (mTm-nlc d v m p)
    muOp-t n D D′ R d M⁺ v@(bnd _ _ _ _) v⁻ v⁺ o m (al-bnd _ _) (al-lc p) = ⊥-elim (mTm-nlc d v m p)
    muOp-t n D D′ R d M⁺ v@(bnd b y Δ τ) v⁻@(bnd b⁻ y⁻ Δ⁻ τ⁻) v⁺@(bnd b⁺ y⁺ Δ⁺ τ⁺) o m a⁻@(al-bnd _ s⁻) a⁺@(al-bnd _ s⁺) =
      trans (muOp-view n D′ d (M⁺ [ σ ]tm) (v [ σ ]tm) (v⁻ [ σ ]tm) (v⁺ [ σ ]tm) (o [ σ ]tm))
     (trans (cong₃ (muOpV n D′ d (M⁺ [ σ ]tm) (v [ σ ]tm) (v⁻ [ σ ]tm) (v⁺ [ σ ]tm) (o [ σ ]tm))
                   (lstOcc-[] v tt) (lstOcc-[] v⁻ tt) (lstOcc-[] v⁺ tt))
     (trans (go (lstOcc v) refl (lstOcc v⁻) refl (lstOcc v⁺) refl)
            (cong (_[ σ ]tm) (sym (muOp-view n D d M⁺ v v⁻ v⁺ o)))))
      where
      go : ∀ lo → lstOcc v ≡ lo → ∀ lo⁻ → lstOcc v⁻ ≡ lo⁻ → ∀ lo⁺ → lstOcc v⁺ ≡ lo⁺ →
           muOpV n D′ d (M⁺ [ σ ]tm) (v [ σ ]tm) (v⁻ [ σ ]tm) (v⁺ [ σ ]tm) (o [ σ ]tm) (mapMb (_∘ σ) lo) (mapMb (_∘ σ) lo⁻) (mapMb (_∘ σ) lo⁺)
           ≡ muOpV n D d M⁺ v v⁻ v⁺ o lo lo⁻ lo⁺ [ σ ]tm
      go (just ts) e (just ts⁻) e⁻ (just ts⁺) e⁺ =
        ifσ d v
          (λ _ → trans (cong₃ (λ x y z → slotChain n D′ d (M⁺ [ σ ]tm) x y z z [] (o [ σ ]tm))
                              (subList-[] ts) (subList-[] ts⁻) (subList-[] ts⁺))
                       (slotChain-[] n D D′ R d M⁺ (subList ts) (subList ts⁻) (subList ts⁺) (subList ts⁺) [] o
                                     (alL-sub (subst₂ AlSub (lstOcc-sub b y Δ τ ts e) (lstOcc-sub b⁻ y⁻ Δ⁻ τ⁻ ts⁻ e⁻) s⁻))
                                     (alL-sub (subst₂ AlSub (lstOcc-sub b y Δ τ ts e) (lstOcc-sub b⁺ y⁺ Δ⁺ τ⁺ ts⁺ e⁺) s⁺))))
          refl
      go nothing   e _ e⁻ _ e⁺ = muFb-[] n D D′ R d M⁺ v v⁻ v⁺ o a⁻ a⁺
      go (just ts) e nothing e⁻ _ e⁺ = muFb-[] n D D′ R d M⁺ v v⁻ v⁺ o a⁻ a⁺
      go (just ts) e (just ts⁻) e⁻ nothing e⁺ = muFb-[] n D D′ R d M⁺ v v⁻ v⁺ o a⁻ a⁺

    slotChain-[] : ∀ n D D′ → ThR D D′ → ∀ d Z ts ts⁻ ts⁺ fs⁺ L cur → AlL ts ts⁻ → AlL ts ts⁺ →
      slotChain n D′ d (Z [ σ ]tm) (mapT ts) (mapT ts⁻) (mapT ts⁺) (mapT fs⁺) (mapT L) (cur [ σ ]tm)
      ≡ slotChain n D d Z ts ts⁻ ts⁺ fs⁺ L cur [ σ ]tm
    slotChain-[] n D D′ R d Z [] [] [] fs⁺ L cur alL[] alL[] = refl
    slotChain-[] n D D′ R d Z (t ∷ ts) (t⁻ ∷ ts⁻) (t⁺ ∷ ts⁺) fs⁺ L cur (alL∷ a⁻ as⁻) (alL∷ a⁺ as⁺) =
      trans (slot-def n D′ d (Z [ σ ]tm) (t [ σ ]tm) (mapT ts) (t⁻ [ σ ]tm) (mapT ts⁻) (t⁺ [ σ ]tm) (mapT ts⁺) (mapT fs⁺) (mapT L) (cur [ σ ]tm))
     (trans (ifσ d t
              (λ m → trans (cong₂ (λ L′ C → slotChain n D′ d (Z [ σ ]tm) (mapT ts) (mapT ts⁻) (mapT ts⁺) (mapT fs⁺) L′ C)
                                  (sym (LG.map-++ (_[ σ ]tm) L (t⁻ ∷ []))) (cq m))
                           (slotChain-[] n D D′ R d Z ts ts⁻ ts⁺ fs⁺ (L ++ (t⁻ ∷ []))
                                         (comp (actS n D d L r t t⁻ t⁺) (arr ⋆ (lstK (L ++ (t⁻ ∷ []) ++ r)) (lstK (L ++ (t⁺ ∷ []) ++ r))) Z cur) as⁻ as⁺))
              (trans (cong (λ L′ → slotChain n D′ d (Z [ σ ]tm) (mapT ts) (mapT ts⁻) (mapT ts⁺) (mapT fs⁺) L′ (cur [ σ ]tm))
                           (sym (LG.map-++ (_[ σ ]tm) L (t⁺ ∷ []))))
                     (slotChain-[] n D D′ R d Z ts ts⁻ ts⁺ fs⁺ (L ++ (t⁺ ∷ [])) cur as⁻ as⁺)))
            (cong (_[ σ ]tm) (sym (slot-def n D d Z t ts t⁻ ts⁻ t⁺ ts⁺ fs⁺ L cur))))
      where
      r : List Tm
      r = drop (suc (lengthL L)) fs⁺
      rq : drop (suc (lengthL (mapT L))) (mapT fs⁺) ≡ mapT r
      rq = trans (cong (λ k → drop (suc k) (mapT fs⁺)) (LG.lengthL-map (_[ σ ]tm) L))
                 (sym (LG.map-drop (_[ σ ]tm) (suc (lengthL L)) fs⁺))
      lq : ∀ x → lstK (mapT L ++ ((x [ σ ]tm) ∷ []) ++ mapT r) ≡ lstK (L ++ (x ∷ []) ++ r) [ σ ]tm
      lq x = trans (cong lstK (sym (LG.map-++ (_[ σ ]tm) L (x ∷ r)))) (lstK-[] (L ++ (x ∷ []) ++ r))
      Kc : List Tm → Tm
      Kc r′ = comp (actS n D′ d (mapT L) r′ (t [ σ ]tm) (t⁻ [ σ ]tm) (t⁺ [ σ ]tm))
                   (arr ⋆ (lstK (mapT L ++ ((t⁻ [ σ ]tm) ∷ []) ++ r′)) (lstK (mapT L ++ ((t⁺ [ σ ]tm) ∷ []) ++ r′)))
                   (Z [ σ ]tm) (cur [ σ ]tm)
      cq : T (mTm d t) → Kc (drop (suc (lengthL (mapT L))) (mapT fs⁺))
           ≡ comp (actS n D d L r t t⁻ t⁺) (arr ⋆ (lstK (L ++ (t⁻ ∷ []) ++ r)) (lstK (L ++ (t⁺ ∷ []) ++ r))) Z cur [ σ ]tm
      cq m = trans (cong Kc rq)
                   (trans (cong₃ (λ A X Y → comp A (arr ⋆ X Y) (Z [ σ ]tm) (cur [ σ ]tm))
                                 (actS-[] n D D′ R d L r t t⁻ t⁺ m a⁻ a⁺) (lq t⁻) (lq t⁺))
                          (sym (comp-[] (actS n D d L r t t⁻ t⁺) (arr ⋆ (lstK (L ++ (t⁻ ∷ []) ++ r)) (lstK (L ++ (t⁺ ∷ []) ++ r))) Z cur)))

    actS-[] : ∀ n D D′ → ThR D D′ → ∀ d L r t t⁻ t⁺ → T (mTm d t) → AlTm t t⁻ → AlTm t t⁺ →
      actS n D′ d (mapT L) (mapT r) (t [ σ ]tm) (t⁻ [ σ ]tm) (t⁺ [ σ ]tm) ≡ actS n D d L r t t⁻ t⁺ [ σ ]tm
    actS-[] n D D′ R d L r t t⁻ t⁺ m a⁻ a⁺ =
      trans (cong₂ (λ a b → if a ∧ b then f′ else Bt′) (isNilL-map L) (isNilL-map r))
            (ifT (isNilL L ∧ isNilL r) (λ _ → fq) btq)
      where
      f f′ Bt′ : Tm
      f  = itemAct n D d t t⁻ t⁺
      f′ = itemAct n D′ d (t [ σ ]tm) (t⁻ [ σ ]tm) (t⁺ [ σ ]tm)
      Bt′ = bnd (slotB (lengthL (mapT L)) 1 (lengthL (mapT r))) 0 ε
                ⟪ mapT L ++ ((t⁻ [ σ ]tm) ∷ []) ++ ((t⁺ [ σ ]tm) ∷ []) ++ mapT r ++ (f′ ∷ []) ⟫
      fq : f′ ≡ f [ σ ]tm
      fq = itemAct-[] n D D′ R d t t⁻ t⁺ m a⁻ a⁺
      xs : List Tm
      xs = L ++ (t⁻ ∷ []) ++ (t⁺ ∷ []) ++ r ++ (f ∷ [])
      xsq : mapT L ++ ((t⁻ [ σ ]tm) ∷ []) ++ ((t⁺ [ σ ]tm) ∷ []) ++ mapT r ++ (f′ ∷ []) ≡ mapT xs
      xsq = trans (cong (λ h → mapT L ++ ((t⁻ [ σ ]tm) ∷ (t⁺ [ σ ]tm) ∷ (mapT r ++ (h ∷ [])))) fq)
                  (sym (trans (LG.map-++ (_[ σ ]tm) L (t⁻ ∷ t⁺ ∷ (r ++ (f ∷ []))))
                              (cong (λ z → mapT L ++ ((t⁻ [ σ ]tm) ∷ (t⁺ [ σ ]tm) ∷ z)) (LG.map-++ (_[ σ ]tm) r (f ∷ [])))))
      btq : Bt′ ≡ bnd (slotB (lengthL L) 1 (lengthL r)) 0 ε ⟪ xs ⟫ [ σ ]tm
      btq = trans (cong₃ (λ a b z → bnd (slotB a 1 b) 0 ε ⟪ z ⟫) (LG.lengthL-map (_[ σ ]tm) L) (LG.lengthL-map (_[ σ ]tm) r) xsq)
                  (cong (bnd (slotB (lengthL L) 1 (lengthL r)) 0 ε) (⟪go⟫-[] ⟨⟩ xs))

    actBodies-len : ∀ n D d Θ′ W L⁻ θs⁺ Tel T₁ T₃ → AlTel Tel T₁ → AlTel Tel T₃ →
                    lengthL (actBodies n D d Θ′ W L⁻ θs⁺ Tel T₁ T₃) ≡ len Tel
    actBodies-len n D d Θ′ W L⁻ θs⁺ ε ε ε alε alε = refl
    actBodies-len n D d Θ′ W L⁻ θs⁺ (Tel ▸[ _ ] A) (T₁ ▸[ _ ] A₁) (T₃ ▸[ _ ] A₃) (al▸ a₁ _) (al▸ a₃ _) =
      trans (LG.lengthL-++ (actBodies n D d Θ′ W L⁻ θs⁺ Tel T₁ T₃) (_ ∷ []))
            (trans (+-suc _ 0) (cong suc (trans (+-zero _) (actBodies-len n D d Θ′ W L⁻ θs⁺ Tel T₁ T₃ a₁ a₃))))

    subst₂ : ∀ (P : Sub → Sub → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → P a b → P a′ b′
    subst₂ P refl refl p = p

  ----------------------------------------------------------------------
  -- The S(h) cylinder: ActComm.

  actTm-[] : ∀ D D′ → ThR D D′ → ∀ S S⁻ S⁺ → T (mTm 0 S) → AlTm S S⁻ → AlTm S S⁺ →
             actTm D′ 0 (S [ σ ]tm) (S⁻ [ σ ]tm) (S⁺ [ σ ]tm) ≡ actTm D 0 S S⁻ S⁺ [ σ ]tm
  actTm-[] D D′ R S S⁻ S⁺ m a⁻ a⁺ =
    trans (cong (λ k → actN k D′ 0 (S [ σ ]tm) (S⁻ [ σ ]tm) (S⁺ [ σ ]tm)) (fuel-[] S))
          (actN-[] (fuelTm S) D D′ R 0 S S⁻ S⁺ m a⁻ a⁺)

  module BK (D D′ : Datum) (mmR : Datum.mm D ∘ σ ≡ Datum.mm D′) (mpR : Datum.mp D ∘ σ ≡ Datum.mp D′) (R : ThR D D′) where
    opm : ∀ t → opTm 0 (Datum.mm D′) (t [ σ ]tm) ≡ opTm 0 (Datum.mm D) t [ σ ]tm
    opp : ∀ t → opTm 0 (Datum.mp D′) (t [ σ ]tm) ≡ opTm 0 (Datum.mp D) t [ σ ]tm
    opm t = sym (trans (op-[]tm 0 (Datum.mm D) t σ l) (cong (λ M → opTm 0 M (t [ σ ]tm)) mmR))
    opp t = sym (trans (op-[]tm 0 (Datum.mp D) t σ l) (cong (λ M → opTm 0 M (t [ σ ]tm)) mpR))
    oppTy : ∀ A → opTy 0 (Datum.mp D′) (A [ σ ]ty) ≡ opTy 0 (Datum.mp D) A [ σ ]ty
    oppTy A = sym (trans (op-[]ty 0 (Datum.mp D) A σ l) (cong (λ M → opTy 0 M (A [ σ ]ty)) mpR))

    fb-[] : ∀ t S T₀ → T (mTm 0 S) →
      actBKv D′ (t [ σ ]tm) (S [ σ ]tm) (T₀ [ σ ]tm) nothing nothing nothing ≡ actBKv D t S T₀ nothing nothing nothing [ σ ]tm
    fb-[] t S T₀ m =
      trans (cong₄ (λ a b c C → Cy.lwI 0 1 (actTm D′ 0 (S [ σ ]tm) a b) a c C true) (opm S) (opp S) (opp t) (oppTy (arr ⋆ S T₀)))
     (trans (cong (λ h → Cy.lwI 0 1 h (opTm 0 (Datum.mm D) S [ σ ]tm) (opTm 0 (Datum.mp D) t [ σ ]tm) (opTy 0 (Datum.mp D) (arr ⋆ S T₀) [ σ ]ty) true)
                  (actTm-[] D D′ R S (opTm 0 (Datum.mm D) S) (opTm 0 (Datum.mp D) S) m
                            (al-opTm 0 (Datum.mm D) (al-reflTm S)) (al-opTm 0 (Datum.mp D) (al-reflTm S))))
            (sym (CL.Whisk.lwI-[] σ 0 1 (actTm D 0 S (opTm 0 (Datum.mm D) S) (opTm 0 (Datum.mp D) S)) _
                    (opTm 0 (Datum.mm D) S) (opTm 0 (Datum.mp D) t) (opTy 0 (Datum.mp D) (arr ⋆ S T₀)) true (λ _ → refl))))

    actBK-[] : ∀ t S T₀ → T (mTm 0 S) → actBK D′ (t [ σ ]tm) (arr ⋆ S T₀ [ σ ]ty) ≡ actBK D t (arr ⋆ S T₀) [ σ ]tm
    actBK-[] t (var _) T₀ ()
    actBK-[] t (cst _) T₀ ()
    actBK-[] t S@(bvar _ _) T₀ m = fb-[] t S T₀ m
    actBK-[] t S@(coh _ _ _) T₀ m = fb-[] t S T₀ m
    actBK-[] t S@(bnd b y Δ τ) T₀ m =
      trans (actBK-view D′ (t [ σ ]tm) (S [ σ ]tm) (T₀ [ σ ]tm))
     (trans (cong₃ (actBKv D′ (t [ σ ]tm) (S [ σ ]tm) (T₀ [ σ ]tm))
                   (lstOcc-[] S tt) (trans (cong lstOcc (opm S)) (lstOcc-[] (opTm 0 (Datum.mm D) S) tt))
                   (trans (cong lstOcc (opp S)) (lstOcc-[] (opTm 0 (Datum.mp D) S) tt)))
     (trans (go (lstOcc S) refl (lstOcc (opTm 0 (Datum.mm D) S)) refl (lstOcc (opTm 0 (Datum.mp D) S)) refl)
            (cong (_[ σ ]tm) (sym (actBK-view D t S T₀)))))
      where
      S⁻ S⁺ : Tm
      S⁻ = opTm 0 (Datum.mm D) S
      S⁺ = opTm 0 (Datum.mp D) S
      go : ∀ lo → lstOcc S ≡ lo → ∀ lo⁻ → lstOcc S⁻ ≡ lo⁻ → ∀ lo⁺ → lstOcc S⁺ ≡ lo⁺ →
           actBKv D′ (t [ σ ]tm) (S [ σ ]tm) (T₀ [ σ ]tm) (mapMb (_∘ σ) lo) (mapMb (_∘ σ) lo⁻) (mapMb (_∘ σ) lo⁺)
           ≡ actBKv D t S T₀ lo lo⁻ lo⁺ [ σ ]tm
      go (just ts) e (just ts⁻) e⁻ (just ts⁺) e⁺ =
        trans (cong₄ (λ k x y z → slotChain k D′ 0 (opTm 0 (Datum.mp D′) (T₀ [ σ ]tm)) x y z z [] (opTm 0 (Datum.mp D′) (t [ σ ]tm)))
                     (fuel-[] S) (subList-[] ts) (subList-[] ts⁻) (subList-[] ts⁺))
       (trans (cong₂ (λ Z cur → slotChain (fuelTm S) D′ 0 Z (mapT (subList ts)) (mapT (subList ts⁻)) (mapT (subList ts⁺)) (mapT (subList ts⁺)) [] cur)
                     (opp T₀) (opp t))
              (slotChain-[] (fuelTm S) D D′ R 0 (opTm 0 (Datum.mp D) T₀) (subList ts) (subList ts⁻) (subList ts⁺) (subList ts⁺) []
                            (opTm 0 (Datum.mp D) t)
                            (alL-sub (subst₂ AlSub (lstOcc-sub b y Δ τ ts e) (lstOcc-sub b y (opTel 1 (shSub 0 (Datum.mm D)) Δ) (opSub 0 (Datum.mm D) τ) ts⁻ e⁻) (al-opSub 0 (Datum.mm D) (al-reflSub τ))))
                            (alL-sub (subst₂ AlSub (lstOcc-sub b y Δ τ ts e) (lstOcc-sub b y (opTel 1 (shSub 0 (Datum.mp D)) Δ) (opSub 0 (Datum.mp D) τ) ts⁺ e⁺) (al-opSub 0 (Datum.mp D) (al-reflSub τ))))))
      go nothing   e _          e⁻ _       e⁺ = fb-[] t S T₀ m
      go (just ts) e nothing    e⁻ _       e⁺ = fb-[] t S T₀ m
      go (just ts) e (just ts⁻) e⁻ nothing e⁺ = fb-[] t S T₀ m

  cylTyK-act : ∀ ns D t A → T (actEntry ns A) → cylTyK ns D t A ≡ arr (Cy.TP D 1 A) (Cy.aT D t A) (actBK D t A)
  cylTyK-act ns D t A e =
    cong (λ b → if b then arr (Cy.TP D 1 A) (Cy.aT D t A) (actBK D t A) else cylTy D t A) (T→≡ e)

  -- BrepLawsGen's hypothesis, for every source oracle.
  actComm : ActComm
  actComm ns m k ⋆ ()
  actComm ns m k (arr (arr _ _ _) _ _) ()
  actComm ns m k A@(arr ⋆ S T₀) e =
    trans (cylTyK-act ns D (bvar 0 k) (A [ σ ]ty) (actEntry-st ns A e))
   (trans (cong₃ arr (sym (C.At.tpq (C.at 1) A)) (sym (C.At.pq (C.at 1) (bvar 0 k) A))
                 (BK.actBK-[] D D (CL.Subst.Rel.mmR (morD2-R m)) (CL.Subst.Rel.mpR (morD2-R m)) (λ _ → refl) (bvar 0 k) S T₀ mS))
          (cong (_[ σ ]ty) (sym (cylTyK-act ns D (bvar 0 k) A e))))
    where
    D : Datum
    D = morD2 m
    module C = CL.Subst.CylS σ l K₁-scB (CL.Subst.toS σ l (morD2-R m))
    mS : T (mTm 0 S)
    mS = snd (T∧ {isSortAt 0 ns T₀} (fst (T∧ {isSortAt 0 ns T₀ ∧ mTm 0 S} e)))

  ----------------------------------------------------------------------
  -- Hence the cone's argument telescopes are stable for every source
  -- oracle (side and result stability: CaTTExp.Binder.BrepLawsGen).

  argsS-stable : ∀ b y Tel → T (side b y Tel) → argsS b y (Tel [ σ ]tel) ≡ argsS b y Tel [ σ ]tel
  argsS-stable = LG.Stab.argsS-stableH σ l actComm

  args-stable : ∀ b y Tel → T (side b y Tel) → args b y (Tel [ σ ]tel) ≡ args b y Tel [ σ ]tel
  args-stable = LG.Stab.args-stableH σ l actComm
