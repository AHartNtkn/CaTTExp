------------------------------------------------------------------------
-- Laws of the comprehension pieces (CaTTExp.Binder.Comprehension), shared
-- by FULL and SUB: under a substitution σ of the parameters by locally
-- closed terms (module Stab), scoping (module Scp), and subterm
-- membership with the composite matcher endsIn (module Subterms).
--
--  * Stab: entries/dropC/takeC/addAll, sph/comp, mk, identity cells
--    and vertical composites, disks, untag, the bound-variable checks
--    bvTy/bvTm/… (σ's terms are locally closed), marksE/marksOf commute
--    with σ;
--  * Scp: the same pieces are scoped where their inputs are;
--  * Subterms: subterms of t map to subterms of t[σ]; a composite that
--    endsIn a head ends in its image under σ, for any head that
--    commutes with σ and ignores coherences (EndsIn).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Comprehension using (module Comprehension)
import CaTTExp.Binder.SyntaxLemmas
import CaTTExp.Binder.CylLaws
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Derived as Dv
open import CaTTExp.Binder.LimHeads using (module PureEmb)

module CaTTExp.Binder.ComprehensionLaws where

module ComprehensionLawsGen (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l) (==K-refl : ∀ k → T (k ==K k))
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c) (==B-refl : ∀ b → T (b ==B b))
  (mkB : B) where

  open Syntax K B
  open Comprehension K B _==K_ ==K-sound _==B_ ==B-sound mkB
  open CaTTExp.Binder.SyntaxLemmas K B
  open Equality _==K_ ==K-sound _==B_ ==B-sound
  open PureEmb K B

  private
    ∧-l : ∀ {a b} → T (a ∧ b) → T a
    ∧-l {true} _ = tt
    ∧-r : ∀ {a b} → T (a ∧ b) → T b
    ∧-r {true} p = p
    ∧-i : ∀ {a b} → T a → T b → T (a ∧ b)
    ∧-i {true} _ q = q
    ∨-l : ∀ {a b} → T a → T (a ∨ b)
    ∨-l {true} _ = tt
    ∨-r : ∀ {a b} → T b → T (a ∨ b)
    ∨-r {true}  _ = tt
    ∨-r {false} p = p
    ∨-case : ∀ {a b} {C : Set} → T (a ∨ b) → (T a → C) → (T b → C) → C
    ∨-case {true}  p f g = f tt
    ∨-case {false} p f g = g p

  T-≡ : ∀ {b} → T b → b ≡ true
  T-≡ {true} _ = refl

  ≡-T : ∀ {b} → b ≡ true → T b
  ≡-T refl = tt

  ----------------------------------------------------------------------
  -- Syntactic equality is reflexive.

  mutual
    ==Ty-refl : ∀ A → T (A ==Ty A)
    ==Ty-refl ⋆           = tt
    ==Ty-refl (arr A t u) = ∧-i (==Ty-refl A) (∧-i (==Tm-refl t) (==Tm-refl u))

    ==Tm-refl : ∀ t → T (t ==Tm t)
    ==Tm-refl (var i)       = ==ℕ-refl i
    ==Tm-refl (bvar d i)    = ∧-i (==ℕ-refl d) (==ℕ-refl i)
    ==Tm-refl (coh Γ A σ)   = ∧-i (==Ctx-refl Γ) (∧-i (==Ty-refl A) (==Sub-refl σ))
    ==Tm-refl (cst k)       = ==K-refl k
    ==Tm-refl (bnd b y Δ σ) = ∧-i (==B-refl b) (∧-i (==ℕ-refl y) (∧-i (==Ctx-refl Δ) (==Sub-refl σ)))

    ==Ctx-refl : ∀ Γ → T (Γ ==Ctx Γ)
    ==Ctx-refl ε             = tt
    ==Ctx-refl (Γ ▸[ ms ] A) = ∧-i (==Ctx-refl Γ) (∧-i (==Ms-refl ms) (==Ty-refl A))

    ==Sub-refl : ∀ σ → T (σ ==Sub σ)
    ==Sub-refl ⟨⟩       = tt
    ==Sub-refl (σ ,ₛ t) = ∧-i (==Sub-refl σ) (==Tm-refl t)

  ==Ty-≡ : ∀ {A B} → A ≡ B → T (A ==Ty B)
  ==Ty-≡ {A} refl = ==Ty-refl A

  ==Tm-≡ : ∀ {t u} → t ≡ u → T (t ==Tm u)
  ==Tm-≡ {t} refl = ==Tm-refl t

  ==Ty-[] : ∀ A B σ → T (A ==Ty B) → T ((A [ σ ]ty) ==Ty (B [ σ ]ty))
  ==Ty-[] A B σ p = ==Ty-≡ (cong (_[ σ ]ty) (==Ty-sound A B p))

  ==Tm-[] : ∀ t u σ → T (t ==Tm u) → T ((t [ σ ]tm) ==Tm (u [ σ ]tm))
  ==Tm-[] t u σ p = ==Tm-≡ (cong (_[ σ ]tm) (==Tm-sound t u p))

  ----------------------------------------------------------------------
  -- Substitution of the parameters by a locally closed σ.

  module CL = CaTTExp.Binder.CylLaws 𝕊c K₁

  dim-[] : ∀ A σ → dim (A [ σ ]ty) ≡ dim A
  dim-[] = CL.dim-[]′

  module Stab (σ : Sub) (lσ : LC σ) where

    open CL.Whisk σ using (σR-∘)

    mapE : List (List Mark × Ty) → List (List Mark × Ty)
    mapE []              = []
    mapE ((ms , A) ∷ es) = (ms , A [ σ ]ty) ∷ mapE es

    mapE-++ : ∀ xs ys → mapE (xs ++ ys) ≡ mapE xs ++ mapE ys
    mapE-++ []              ys = refl
    mapE-++ ((ms , A) ∷ xs) ys = cong ((ms , A [ σ ]ty) ∷_) (mapE-++ xs ys)

    entries-[] : ∀ Δ → entries (Δ [ σ ]tel) ≡ mapE (entries Δ)
    entries-[] ε             = refl
    entries-[] (Δ ▸[ ms ] A) =
      trans (cong (_++ ((ms , A [ σ ]ty) ∷ [])) (entries-[] Δ)) (sym (mapE-++ (entries Δ) ((ms , A) ∷ [])))

    dropC-[] : ∀ k Δ → dropC k (Δ [ σ ]tel) ≡ (dropC k Δ) [ σ ]tel
    dropC-[] zero    Δ             = refl
    dropC-[] (suc k) ε             = refl
    dropC-[] (suc k) (Δ ▸[ _ ] _) = dropC-[] k Δ

    takeC-[] : ∀ n Δ → takeC n (Δ [ σ ]tel) ≡ (takeC n Δ) [ σ ]tel
    takeC-[] n Δ rewrite len-tel[] Δ σ = dropC-[] (len Δ ∸ n) Δ

    addAll-[] : ∀ Δ es → addAll Δ es [ σ ]tel ≡ addAll (Δ [ σ ]tel) (mapE es)
    addAll-[] Δ []              = refl
    addAll-[] Δ ((ms , A) ∷ es) = addAll-[] (Δ ▸[ ms ] A) es

    sph-∘ : ∀ C → sph C ∘ σ ≡ sph (C [ σ ]ty)
    sph-∘ ⋆           = refl
    sph-∘ (arr C s t) rewrite sph-∘ C = refl

    comp-[] : ∀ f C z g → comp f C z g [ σ ]tm ≡ comp (f [ σ ]tm) (C [ σ ]ty) (z [ σ ]tm) (g [ σ ]tm)
    comp-[] f C z g rewrite sph-∘ C = refl

    mkOf-[] : ∀ ms A t → mkOf ms A t [ σ ]tm ≡ mkOf ms (A [ σ ]ty) (t [ σ ]tm)
    mkOf-[] ms A t rewrite sph-∘ A | dim-[] A σ = refl

    idCell-[] : ∀ X A → idCell X A [ σ ]tm ≡ idCell (X [ σ ]tm) (A [ σ ]ty)
    idCell-[] X A rewrite sph-∘ A | dim-[] A σ = refl

    vcomp-[] : ∀ e E Z e′ → vcomp e E Z e′ [ σ ]tm ≡ vcomp (e [ σ ]tm) (E [ σ ]ty) (Z [ σ ]tm) (e′ [ σ ]tm)
    vcomp-[] e E Z e′ rewrite σR-∘ e E Z e′ | dim-[] E σ = refl

    lawL-[] : ∀ E e e⁻ → lawL E e e⁻ [ σ ]ty ≡ lawL (E [ σ ]ty) (e [ σ ]tm) (e⁻ [ σ ]tm)
    lawL-[] ⋆           e e⁻ = refl
    lawL-[] (arr A X Y) e e⁻ rewrite vcomp-[] e (arr A X Y) X e⁻ | idCell-[] X A = refl

    lawR-[] : ∀ E e e⁻ → lawR E e e⁻ [ σ ]ty ≡ lawR (E [ σ ]ty) (e [ σ ]tm) (e⁻ [ σ ]tm)
    lawR-[] ⋆           e e⁻ = refl
    lawR-[] (arr A X Y) e e⁻ rewrite vcomp-[] e⁻ (arr A Y X) Y e | idCell-[] Y A = refl

    dtyB-[] : ∀ k → dtyB k [ σ ]ty ≡ dtyB k
    dtyB-[] zero    = refl
    dtyB-[] (suc k) rewrite dtyB-[] k = refl

    diskS-[] : ∀ k → diskS k [ σ ]tel ≡ diskS k
    diskS-[] zero    = refl
    diskS-[] (suc k) rewrite diskS-[] k | dtyB-[] k = refl

    diskArgs-[] : ∀ n ms → diskArgs n ms [ σ ]tel ≡ diskArgs n ms
    diskArgs-[] n ms rewrite diskS-[] n | dtyB-[] n = refl

    mapT : List Tm → List Tm
    mapT []       = []
    mapT (t ∷ ts) = t [ σ ]tm ∷ mapT ts


    untag-[] : ∀ A {B t} → untag A ≡ just (B , t) → untag (A [ σ ]ty) ≡ just (B [ σ ]ty , t [ σ ]tm)
    untag-[] ⋆ ()
    untag-[] (arr A t u) e with t ==Tm u in q
    untag-[] (arr A t u) refl | true
      rewrite sym (==Tm-sound t u (≡-T q)) | T-≡ (==Tm-refl (t [ σ ]tm)) = refl
    untag-[] (arr A t u) () | false

    -- bound-variable checks: σ's terms are locally closed
    private
      lt-+ : ∀ e k j → T (e <ℕ k) → T (e <ℕ (k + j))
      lt-+ zero    (suc k) j _ = tt
      lt-+ (suc e) (suc k) j p = lt-+ e k j p

      not-f : ∀ {a} → a ≡ false → T (not a)
      not-f refl = tt

    mutual
      bvLC-Ty : ∀ k j ok A → T (lcTy? k A) → T (bvTy (k + j) ok A)
      bvLC-Ty k j ok ⋆           _ = tt
      bvLC-Ty k j ok (arr A t u) p =
        ∧-i (bvLC-Ty k j ok A (∧-l p)) (∧-i (bvLC-Tm k j ok t (∧-l (∧-r {lcTy? k A} p))) (bvLC-Tm k j ok u (∧-r {lcTm? k t} (∧-r {lcTy? k A} p))))

      bvLC-Tm : ∀ k j ok t → T (lcTm? k t) → T (bvTm (k + j) ok t)
      bvLC-Tm k j ok (var _)       _ = tt
      bvLC-Tm k j ok (bvar e i)    p = ∨-l (not-f (<→≢ e (k + j) (lt-+ e k j p)))
      bvLC-Tm k j ok (coh _ _ τ)   p = bvLC-Sub k j ok τ p
      bvLC-Tm k j ok (cst _)       _ = tt
      bvLC-Tm k j ok (bnd _ _ Δ τ) p = ∧-i (bvLC-Tel (suc k) j ok Δ (∧-l p)) (bvLC-Sub k j ok τ (∧-r {lcTel? (suc k) Δ} p))

      bvLC-Tel : ∀ k j ok Δ → T (lcTel? k Δ) → T (bvTel (k + j) ok Δ)
      bvLC-Tel k j ok ε             _ = tt
      bvLC-Tel k j ok (Δ ▸[ _ ] A) p = ∧-i (bvLC-Tel k j ok Δ (∧-l p)) (bvLC-Ty k j ok A (∧-r {lcTel? k Δ} p))

      bvLC-Sub : ∀ k j ok τ → T (lcSub? k τ) → T (bvSub (k + j) ok τ)
      bvLC-Sub k j ok ⟨⟩       _ = tt
      bvLC-Sub k j ok (τ ,ₛ t) p = ∧-i (bvLC-Sub k j ok τ (∧-l p)) (bvLC-Tm k j ok t (∧-r {lcSub? k τ} p))

    mutual
      bv-[]ty : ∀ d ok A → T (bvTy d ok A) → T (bvTy d ok (A [ σ ]ty))
      bv-[]ty d ok ⋆           _ = tt
      bv-[]ty d ok (arr A t u) p =
        ∧-i (bv-[]ty d ok A (∧-l p)) (∧-i (bv-[]tm d ok t (∧-l (∧-r {bvTy d ok A} p))) (bv-[]tm d ok u (∧-r {bvTm d ok t} (∧-r {bvTy d ok A} p))))

      bv-[]tm : ∀ d ok t → T (bvTm d ok t) → T (bvTm d ok (t [ σ ]tm))
      bv-[]tm d ok (var i)       _ = bvLC-Tm 0 d ok (lookupₛ σ i) (lc-lookup σ i lσ)
      bv-[]tm d ok (bvar e j)    p = p
      bv-[]tm d ok (coh _ _ τ)   p = bv-[]sub d ok τ p
      bv-[]tm d ok (cst _)       _ = tt
      bv-[]tm d ok (bnd _ _ Δ τ) p = ∧-i (bv-[]tel (suc d) ok Δ (∧-l p)) (bv-[]sub d ok τ (∧-r {bvTel (suc d) ok Δ} p))

      bv-[]tel : ∀ d ok Δ → T (bvTel d ok Δ) → T (bvTel d ok (Δ [ σ ]tel))
      bv-[]tel d ok ε             _ = tt
      bv-[]tel d ok (Δ ▸[ _ ] A) p = ∧-i (bv-[]tel d ok Δ (∧-l p)) (bv-[]ty d ok A (∧-r {bvTel d ok Δ} p))

      bv-[]sub : ∀ d ok τ → T (bvSub d ok τ) → T (bvSub d ok (τ ∘ σ))
      bv-[]sub d ok ⟨⟩       _ = tt
      bv-[]sub d ok (τ ,ₛ t) p = ∧-i (bv-[]sub d ok τ (∧-l p)) (bv-[]tm d ok t (∧-r {bvSub d ok τ} p))

    ------------------------------------------------------------------
    -- if … then just … else nothing

    if-just : ∀ {X : Set} c {x y : X} → (if c then just x else nothing) ≡ just y → T c × (x ≡ y)
    if-just true  refl = tt , refl
    if-just false ()

    if-true : ∀ {X : Set} c (x : X) → T c → (if c then just x else nothing) ≡ just x
    if-true true x _ = refl

    marksE-[] : ∀ es → marksE (mapE es) ≡ marksE es
    marksE-[] []                    = refl
    marksE-[] ((ms , ⋆) ∷ [])       = refl
    marksE-[] ((ms , arr _ _ _) ∷ []) = refl
    marksE-[] ((_ , ⋆) ∷ _ ∷ _)       = refl
    marksE-[] ((_ , arr _ _ _) ∷ _ ∷ _) = refl

    marksOf-[] : ∀ Tel → marksOf (Tel [ σ ]tel) ≡ marksOf Tel
    marksOf-[] Tel rewrite entries-[] Tel = marksE-[] (entries Tel)

    is-just-elim : ∀ {X : Set} (m : Maybe X) → T (is-just m) → Σ X λ x → m ≡ just x
    is-just-elim (just x) _ = x , refl

    is-just-intro : ∀ {X : Set} {m : Maybe X} {x} → m ≡ just x → T (is-just m)
    is-just-intro refl = tt


  open import CaTTExp.Binder.CylOne 𝕊c using (K₁-scB)

  module Scp (n : Nat) where

    module CS = CL.Scope n K₁-scB

    ifj : ∀ {X : Set} c {x y : X} → (if c then just x else nothing) ≡ just y → T c × (x ≡ y)
    ifj true  refl = tt , refl
    ifj false ()

    -- Helpers at the level of Booleans (scTy? and friends are not
    -- injective, so their arguments are not inferable from types).
    arrA : ∀ A {b} → T (scTy? n A ∧ b) → T (scTy? n A)
    arrA A p = ∧-l {scTy? n A} p
    arrS : ∀ A t {c} → T (scTy? n A ∧ (scTm? n t ∧ c)) → T (scTm? n t)
    arrS A t p = ∧-l {scTm? n t} (∧-r {scTy? n A} p)
    arrT : ∀ A t {c} → T (scTy? n A ∧ (scTm? n t ∧ c)) → T c
    arrT A t p = ∧-r {scTm? n t} (∧-r {scTy? n A} p)
    mkArr : ∀ {a b c} → T a → T b → T c → T (a ∧ b ∧ c)
    mkArr {a} {b} pA pt pu = ∧-i {a} pA (∧-i {b} pt pu)
    snocS : ∀ {a b} → T a → T b → T (a ∧ b)
    snocS {a} p q = ∧-i {a} p q
    ext▸ : ∀ {a b} → T a → T b → T (a ∧ b)
    ext▸ {a} p q = ∧-i {a} p q
    telL : ∀ {a b} → T (a ∧ b) → T a
    telL {a} p = ∧-l {a} p
    telR : ∀ {a b} → T (a ∧ b) → T b
    telR {a} p = ∧-r {a} p
    bndS : ∀ {a} → T a → T (a ∧ true)
    bndS {a} p = ∧-i {a} p tt

    sph-sc : ∀ C → T (scTy? n C) → T (scSub? n (sph C))
    sph-sc ⋆           _ = tt
    sph-sc (arr C s t) p = snocS (snocS (sph-sc C (arrA C p)) (arrS C s p)) (arrT C s p)

    comp-sc : ∀ f C z g → T (scTm? n f) → T (scTy? n C) → T (scTm? n z) → T (scTm? n g) →
              T (scTm? n (comp f C z g))
    comp-sc f C z g pf pC pz pg = snocS (snocS (snocS (sph-sc C pC) pf) pz) pg

    mkOf-sc : ∀ ms A t → T (scTy? n A) → T (scTm? n t) → T (scTm? n (mkOf ms A t))
    mkOf-sc ms A t pA pt = ∧-i {scTel? n (mkTel ms)} tt (snocS (sph-sc A pA) pt)

    idCell-sc : ∀ X A → T (scTm? n X) → T (scTy? n A) → T (scTm? n (idCell X A))
    idCell-sc X A pX pA = snocS (sph-sc A pA) pX

    vcomp-sc : ∀ e E Z e′ → T (scTm? n e) → T (scTy? n E) → T (scTm? n Z) → T (scTm? n e′) →
               T (scTm? n (vcomp e E Z e′))
    vcomp-sc e E Z e′ pe pE pZ pe′ = snocS (snocS (snocS (CS.sph-sc E pE) pe) pZ) pe′

    lawL-sc : ∀ E e e⁻ → T (scTy? n E) → T (scTm? n e) → T (scTm? n e⁻) → T (scTy? n (lawL E e e⁻))
    lawL-sc ⋆           e e⁻ _ _ _ = tt
    lawL-sc (arr A X Y) e e⁻ p pe pe⁻ =
      mkArr (mkArr (arrA A p) (arrS A X p) (arrS A X p))
            (vcomp-sc e (arr A X Y) X e⁻ pe p (arrS A X p) pe⁻) (idCell-sc X A (arrS A X p) (arrA A p))

    lawR-sc : ∀ E e e⁻ → T (scTy? n E) → T (scTm? n e) → T (scTm? n e⁻) → T (scTy? n (lawR E e e⁻))
    lawR-sc ⋆           e e⁻ _ _ _ = tt
    lawR-sc (arr A X Y) e e⁻ p pe pe⁻ =
      mkArr (mkArr (arrA A p) (arrT A X p) (arrT A X p))
            (vcomp-sc e⁻ (arr A Y X) Y e pe⁻ (mkArr (arrA A p) (arrT A X p) (arrS A X p)) (arrT A X p) pe)
            (idCell-sc Y A (arrT A X p) (arrA A p))

    dtyB-sc : ∀ k → T (scTy? n (dtyB k))
    dtyB-sc zero    = tt
    dtyB-sc (suc k) = mkArr (dtyB-sc k) tt tt

    ------------------------------------------------------------------
    -- Reading the telescope.

    scEs : List (List Mark × Ty) → Bool
    scEs []             = true
    scEs ((_ , A) ∷ es) = scTy? n A ∧ scEs es

    scEs-++ : ∀ xs ys → T (scEs xs) → T (scEs ys) → T (scEs (xs ++ ys))
    scEs-++ []             ys _ q = q
    scEs-++ ((_ , A) ∷ xs) ys p q =
      ∧-i {scTy? n A} (∧-l {scTy? n A} p) (scEs-++ xs ys (∧-r {scTy? n A} p) q)

    entries-sc : ∀ Δ → T (scTel? n Δ) → T (scEs (entries Δ))
    entries-sc ε             _ = tt
    entries-sc (Δ ▸[ ms ] A) p =
      scEs-++ (entries Δ) ((ms , A) ∷ []) (entries-sc Δ (telL p)) (∧-i {scTy? n A} (telR {scTel? n Δ} p) tt)

    dropC-sc : ∀ k Δ → T (scTel? n Δ) → T (scTel? n (dropC k Δ))
    dropC-sc zero    Δ             p = p
    dropC-sc (suc k) ε             p = tt
    dropC-sc (suc k) (Δ ▸[ _ ] _) p = dropC-sc k Δ (telL p)

    takeC-sc : ∀ k Δ → T (scTel? n Δ) → T (scTel? n (takeC k Δ))
    takeC-sc k Δ p = dropC-sc (len Δ ∸ k) Δ p

    addAll-sc : ∀ Δ es → T (scTel? n Δ) → T (scEs es) → T (scTel? n (addAll Δ es))
    addAll-sc Δ []              p _ = p
    addAll-sc Δ ((ms , A) ∷ es) p q =
      addAll-sc (Δ ▸[ ms ] A) es (ext▸ p (∧-l {scTy? n A} q)) (∧-r {scTy? n A} q)

    untag-sc : ∀ A {B t} → T (scTy? n A) → untag A ≡ just (B , t) → T (scTy? n B) × T (scTm? n t)
    untag-sc ⋆ _ ()
    untag-sc (arr A t u) p e with t ==Tm u
    untag-sc (arr A t u) p refl | true = arrA A p , arrS A t p
    untag-sc (arr A t u) p () | false

    AllT : List Tm → Bool
    AllT []       = true
    AllT (t ∷ ts) = scTm? n t ∧ AllT ts

  ----------------------------------------------------------------------
  -- Membership of terms and marks in lists.

  data InL (x : Tm) : List Tm → Set where
    here  : ∀ {xs} → InL x (x ∷ xs)
    there : ∀ {y xs} → InL x xs → InL x (y ∷ xs)

  InL-l : ∀ {x} xs ys → InL x xs → InL x (xs ++ ys)
  InL-l (_ ∷ xs) ys here      = here
  InL-l (_ ∷ xs) ys (there p) = there (InL-l xs ys p)

  InL-r : ∀ {x} xs ys → InL x ys → InL x (xs ++ ys)
  InL-r []       ys p = p
  InL-r (_ ∷ xs) ys p = there (InL-r xs ys p)

  InL-split : ∀ {x} {C : Set} xs ys → InL x (xs ++ ys) → (InL x xs → C) → (InL x ys → C) → C
  InL-split []       ys p        f g = g p
  InL-split (_ ∷ xs) ys here      f g = f here
  InL-split (_ ∷ xs) ys (there p) f g = InL-split xs ys p (λ q → f (there q)) g

  ∈M-l : ∀ m xs ys → T (m ∈M xs) → T (m ∈M (xs ++ ys))
  ∈M-l m (n ∷ xs) ys p = ∨-case {m ==M n} p (λ q → ∨-l q) (λ q → ∨-r {m ==M n} (∈M-l m xs ys q))

  ∈M-r : ∀ m xs ys → T (m ∈M ys) → T (m ∈M (xs ++ ys))
  ∈M-r m []       ys p = p
  ∈M-r m (n ∷ xs) ys p = ∨-r {m ==M n} (∈M-r m xs ys p)

  ∈M-split : ∀ {C : Set} m xs ys → T (m ∈M (xs ++ ys)) → (T (m ∈M xs) → C) → (T (m ∈M ys) → C) → C
  ∈M-split m []       ys p f g = g p
  ∈M-split m (n ∷ xs) ys p f g =
    ∨-case {m ==M n} p (λ q → f (∨-l q)) (λ q → ∈M-split m xs ys q (λ r → f (∨-r {m ==M n} r)) g)

  -- A mark of concatMapL f xs comes from one element.
  concat-∈ : ∀ {C : Set} (f : Tm → List Mark) m xs → T (m ∈M concatMapL f xs) →
             (∀ s → InL s xs → T (m ∈M f s) → C) → C
  concat-∈ f m []       () k
  concat-∈ f m (x ∷ xs) p  k =
    ∈M-split m (f x) (concatMapL f xs) p (k x here) (λ q → concat-∈ f m xs q (λ s i r → k s (there i) r))

  ∈-concat : ∀ (f : Tm → List Mark) m s xs → InL s xs → T (m ∈M f s) → T (m ∈M concatMapL f xs)
  ∈-concat f m s (x ∷ xs) here      p = ∈M-l m (f x) (concatMapL f xs) p
  ∈-concat f m s (x ∷ xs) (there i) p = ∈M-r m (f x) (concatMapL f xs) (∈-concat f m s xs i p)

  -- Every term is its own first subterm.
  self : ∀ t → InL t (subTms t)
  self (var _)       = here
  self (bvar _ _)    = here
  self (coh _ _ _)   = here
  self (cst _)       = here
  self (bnd _ _ _ _) = here

  module Subterms (σ : Sub) (lσ : LC σ) where

    -- Subterms of t map to subterms of t[σ].
    mutual
      subTms-[] : ∀ {s} t → InL s (subTms t) → InL (s [ σ ]tm) (subTms (t [ σ ]tm))
      subTms-[] (var i)       here      = self (lookupₛ σ i)
      subTms-[] (var i)       (there ())
      subTms-[] (bvar d j)    here      = here
      subTms-[] (bvar d j)    (there ())
      subTms-[] (coh Γ A τ)   here      = here
      subTms-[] (coh Γ A τ)   (there p) = there (subSub-[] τ p)
      subTms-[] (cst k)       here      = here
      subTms-[] (cst k)       (there ())
      subTms-[] (bnd b y Δ τ) here      = here
      subTms-[] (bnd b y Δ τ) (there p) =
        there (InL-split (subTel Δ) (subSub τ) p
                 (λ q → InL-l (subTel (Δ [ σ ]tel)) (subSub (τ ∘ σ)) (subTel-[] Δ q))
                 (λ q → InL-r (subTel (Δ [ σ ]tel)) (subSub (τ ∘ σ)) (subSub-[] τ q)))

      subSub-[] : ∀ {s} τ → InL s (subSub τ) → InL (s [ σ ]tm) (subSub (τ ∘ σ))
      subSub-[] (τ ,ₛ t) p =
        InL-split (subSub τ) (subTms t) p
          (λ q → InL-l (subSub (τ ∘ σ)) (subTms (t [ σ ]tm)) (subSub-[] τ q))
          (λ q → InL-r (subSub (τ ∘ σ)) (subTms (t [ σ ]tm)) (subTms-[] t q))

      subTel-[] : ∀ {s} Δ → InL s (subTel Δ) → InL (s [ σ ]tm) (subTel (Δ [ σ ]tel))
      subTel-[] (Δ ▸[ ms ] A) p =
        InL-split (subTel Δ) (subTy A) p
          (λ q → InL-l (subTel (Δ [ σ ]tel)) (subTy (A [ σ ]ty)) (subTel-[] Δ q))
          (λ q → InL-r (subTel (Δ [ σ ]tel)) (subTy (A [ σ ]ty)) (subTy-[] A q))

      subTy-[] : ∀ {s} A → InL s (subTy A) → InL (s [ σ ]tm) (subTy (A [ σ ]ty))
      subTy-[] (arr A t u) p =
        InL-split (subTy A) (subTms t ++ subTms u) p
          (λ q → InL-l (subTy (A [ σ ]ty)) (subTms (t [ σ ]tm) ++ subTms (u [ σ ]tm)) (subTy-[] A q))
          (λ q → InL-r (subTy (A [ σ ]ty)) (subTms (t [ σ ]tm) ++ subTms (u [ σ ]tm))
                   (InL-split (subTms t) (subTms u) q
                      (λ r → InL-l (subTms (t [ σ ]tm)) (subTms (u [ σ ]tm)) (subTms-[] t r))
                      (λ r → InL-r (subTms (t [ σ ]tm)) (subTms (u [ σ ]tm)) (subTms-[] u r))))

    -- A composite ending in a head ends in the head's image.
    module EndsIn {X : Set} (head : Tm → Maybe X) (f : X → X)
      (head-[] : ∀ v {x} → head v ≡ just x → head (v [ σ ]tm) ≡ just (f x))
      (head-coh : ∀ Δ A τ → head (coh Δ A τ) ≡ nothing)
      (head-var : ∀ i → head (var i) ≡ nothing) where

      mutual
        endsIn-[] : ∀ s {x} → endsIn head s ≡ just x → endsIn head (s [ σ ]tm) ≡ just (f x)
        endsIn-[] (coh Δ A (τ ,ₛ z ,ₛ v)) e
          with (Δ ==Ctx peCtx (Dv.BK 0 0)) ∧ (A ==Ty peTy (Dv.wK 0 0))
        endsIn-[] (coh Δ A (τ ,ₛ z ,ₛ v)) e  | true  = stepI τ v e
        endsIn-[] (coh Δ A (τ ,ₛ z ,ₛ v)) () | false
        endsIn-[] (var _) ()
        endsIn-[] (bvar _ _) ()
        endsIn-[] (cst _) ()
        endsIn-[] (bnd _ _ _ _) ()
        endsIn-[] (coh _ _ ⟨⟩) ()
        endsIn-[] (coh _ _ (⟨⟩ ,ₛ _)) ()

        -- the branch on an identity last factor
        stepI : ∀ τ v {x} →
                (if isIdTm v then lastIn head τ else orElse (head v) (endsIn head v)) ≡ just x →
                (if isIdTm (v [ σ ]tm) then lastIn head (τ ∘ σ)
                 else orElse (head (v [ σ ]tm)) (endsIn head (v [ σ ]tm))) ≡ just (f x)
        stepI τ v@(coh _ _ _) e = stepIc τ v (isIdTm v) e
        stepI τ (var i) e rewrite head-var i with e
        ... | ()
        stepI τ v@(bvar _ _)    e = stepIc τ v (isIdTm v) e
        stepI τ v@(cst _)       e = stepIc τ v (isIdTm v) e
        stepI τ v@(bnd _ _ _ _) e = stepIc τ v (isIdTm v) e

        stepIc : ∀ τ v (b : Bool) {x} →
                 (if b then lastIn head τ else orElse (head v) (endsIn head v)) ≡ just x →
                 (if b then lastIn head (τ ∘ σ)
                  else orElse (head (v [ σ ]tm)) (endsIn head (v [ σ ]tm))) ≡ just (f x)
        stepIc τ v true  e = lastIn-[] τ e
        stepIc τ v false e = stepV v e

        lastIn-[] : ∀ τ {x} → lastIn head τ ≡ just x → lastIn head (τ ∘ σ) ≡ just (f x)
        lastIn-[] ⟨⟩       ()
        lastIn-[] (τ ,ₛ u) e = stepV u e

        stepV : ∀ v {x} → orElse (head v) (endsIn head v) ≡ just x →
                orElse (head (v [ σ ]tm)) (endsIn head (v [ σ ]tm)) ≡ just (f x)
        stepV v e with head v in eh
        stepV v refl | just x′ rewrite head-[] v eh = refl
        stepV v e    | nothing = stepN v eh e

        stepN : ∀ v {x} → head v ≡ nothing → endsIn head v ≡ just x →
                orElse (head (v [ σ ]tm)) (endsIn head (v [ σ ]tm)) ≡ just (f x)
        stepN (coh Δ A τ) {x} _ e =
          subst (λ m → orElse m (endsIn head (coh Δ A (τ ∘ σ))) ≡ just (f x))
                (sym (head-coh Δ A (τ ∘ σ))) (endsIn-[] (coh Δ A τ) e)
        stepN (var _)       _ ()
        stepN (bvar _ _)    _ ()
        stepN (cst _)       _ ()
        stepN (bnd _ _ _ _) _ ()
