------------------------------------------------------------------------
-- The stability laws (CaTTExp.Binder.Laws.BinderLaws) of FULL's binder
-- interface (CaTTExp.Binder.Full), former by former, over any set B of
-- formers into which FULL's inject (ledger S64(c⁗)(iii)); and the
-- stability of (FULL-mark) under substitution, the hypothesis
-- TermStable of the kernel's mark judgment on binder syntax
-- (CaTTExp.Gray.MarksBGSubst) for its term hook.
--
-- Under a substitution σ of the parameters by locally closed terms:
--  * the side conditions are preserved: they are syntactic equalities
--    (preserved since σ is a function; this needs the equality tests on
--    constants and formers to be reflexive), bound-variable checks
--    (unchanged, since σ's terms are locally closed), and the shape of
--    the telescope (unchanged);
--  * the argument telescopes and result types commute with σ: they are
--    built from the telescope's data by opening, the point composite,
--    the whiskers and the naturality-cylinder recursion of
--    CaTTExp.Binder.Cyl (which commute with σ, CaTTExp.Binder.CylLaws),
--    and FULL's own heads, whose telescopes are built the same way;
--  * the result type is scoped where the telescope is.
--
-- `FullLawsGen` states each law at every FULL former, for any B. The
-- complete BinderLaws record is then given for the signature whose
-- formers are FULL's alone, over any binder-free signature
-- (CaTTExp.Binder.FullOnly). For FULL beside BREP (Binder.Full's `Sig`)
-- these are the laws at FULL's formers; BREP's own laws are not proved
-- (CaTTExp.Binder.Brep's scope notes).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Full
import CaTTExp.Binder.SyntaxLemmas
import CaTTExp.Binder.CylLaws
open import CaTTExp.Naturality.DimOne using (K₁)

module CaTTExp.Binder.FullLaws where

module FullLawsGen (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l) (==K-refl : ∀ k → T (k ==K k))
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c) (==B-refl : ∀ b → T (b ==B b))
  (inj : FKind → B) (top? : K → Bool) (topB? : B → Bool) (invH : B → Nat → Bool) where

  open Syntax K B
  open FullConstruction K B _==K_ ==K-sound _==B_ ==B-sound inj top? topB? invH
  open CaTTExp.Binder.SyntaxLemmas K B
  open Equality _==K_ ==K-sound _==B_ ==B-sound

  ----------------------------------------------------------------------
  -- Booleans.

  private
    ∧-l : ∀ {a b} → T (a ∧ b) → T a
    ∧-l {true} _ = tt
    ∧-r : ∀ {a b} → T (a ∧ b) → T b
    ∧-r {true} p = p
    ∧-i : ∀ {a b} → T a → T b → T (a ∧ b)
    ∧-i {true} _ q = q

    T-≡ : ∀ {b} → T b → b ≡ true
    T-≡ {true} _ = refl

    ≡-T : ∀ {b} → b ≡ true → T b
    ≡-T refl = tt

    ¬T : ∀ {b} → b ≡ false → T b → ⊥
    ¬T refl ()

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

    open CL.Whisk σ using (σR-∘; σLp-∘; rwI-[]; lwI-[]; tgtAt-[]; srcAt-[]; baseAt-[])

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

    ------------------------------------------------------------------
    -- The base telescope's data.

    b4σ : Base4 → Base4
    b4σ (b4 T L A c ms) = b4 (T [ σ ]tm) (L [ σ ]tm) (A [ σ ]ty) (c [ σ ]tm) ms

    at-[] : ∀ b s → at b s [ σ ]tm ≡ at (b4σ b) (s [ σ ]tm)
    at-[] (b4 T L A c ms) s = op-[]tm 0 (⟨⟩ ,ₛ s ,ₛ s ,ₛ s) c σ lσ

    atTy-[] : ∀ b s → atTy b s [ σ ]ty ≡ atTy (b4σ b) (s [ σ ]tm)
    atTy-[] (b4 T L A c ms) s = op-[]ty 0 (⟨⟩ ,ₛ s ,ₛ s ,ₛ s) A σ lσ

    wThen-[] : ∀ b W g → wThen b W g [ σ ]tm ≡ wThen (b4σ b) (W [ σ ]tm) (g [ σ ]tm)
    wThen-[] (b4 T L A c ms) W g = comp-[] wGen (arr ⋆ T W) L g

    premEntry-[] : ∀ b W g → premEntry b W g [ σ ]ty ≡ premEntry (b4σ b) (W [ σ ]tm) (g [ σ ]tm)
    premEntry-[] b@(b4 T L A c ms) W g
      rewrite mkOf-[] ms (atTy b (wThen b W g)) (at b (wThen b W g))
            | atTy-[] b (wThen b W g) | at-[] b (wThen b W g) | wThen-[] b W g = refl

    mapT : List Tm → List Tm
    mapT []       = []
    mapT (t ∷ ts) = t [ σ ]tm ∷ mapT ts

    premEntries-[] : ∀ b W gs → mapE (premEntries b W gs) ≡ premEntries (b4σ b) (W [ σ ]tm) (mapT gs)
    premEntries-[] b W []       = refl
    premEntries-[] b W (g ∷ gs) rewrite premEntry-[] b W g | premEntries-[] b W gs = refl

    baseMaps-[] : ∀ B h → mapT (baseMaps B h) ≡ baseMaps (B [ σ ]ty) (h [ σ ]tm)
    baseMaps-[] ⋆                               h = refl
    baseMaps-[] (arr ⋆ _ _)                     h = refl
    baseMaps-[] (arr (arr ⋆ _ _) a b)           h = refl
    baseMaps-[] (arr (arr (arr A x y) a b) _ _) h = baseMaps-[] (arr (arr A x y) a b) a

    base1-[] : ∀ B → base1 B [ σ ]ty ≡ base1 (B [ σ ]ty)
    base1-[] ⋆                     = refl
    base1-[] (arr ⋆ s t)           = refl
    base1-[] (arr (arr A a b) _ _) = base1-[] (arr A a b)

    introTelOf-[] : ∀ Tb b W B h → introTelOf Tb b W B h [ σ ]tel
                    ≡ introTelOf (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm) (B [ σ ]ty) (h [ σ ]tm)
    introTelOf-[] Tb b@(b4 T L A c ms) W B h
      rewrite addAll-[] (Tb ▸ tag ⋆ W ▸ tag B h ▸ wEntry b W) (premEntries b W (baseMaps B h))
            | premEntries-[] b W (baseMaps B h) | baseMaps-[] B h = refl

    introOf-[] : ∀ Tb b W B h → introOf Tb b W B h [ σ ]tm
                 ≡ introOf (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm) (B [ σ ]ty) (h [ σ ]tm)
    introOf-[] Tb b W B h rewrite introTelOf-[] Tb b W B h = refl

    liftF-[] : ∀ Tb b W B → liftF Tb b W B [ σ ]ty ≡ liftF (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm) (B [ σ ]ty)
    liftF-[] Tb b W ⋆                       = refl
    liftF-[] Tb b W (arr ⋆ _ _)             = refl
    liftF-[] Tb b W (arr (arr A a₁ a₂) s t)
      rewrite liftF-[] Tb b W (arr A a₁ a₂) | introOf-[] Tb b W (arr A a₁ a₂) s
            | introOf-[] Tb b W (arr A a₁ a₂) t = refl

    epsAt-[] : ∀ Tb b W B t → epsAt Tb b W B t [ σ ]tm
               ≡ epsAt (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm) (B [ σ ]ty) (t [ σ ]tm)
    epsAt-[] Tb b W B t rewrite introTelOf-[] Tb b W B t = refl

    etaAt-[] : ∀ Tb W B f → etaAt Tb W B f [ σ ]tm ≡ etaAt (Tb [ σ ]tel) (W [ σ ]tm) (B [ σ ]ty) (f [ σ ]tm)
    etaAt-[] Tb W B f = refl

    whTm-[] : ∀ Tb b g A → whTm Tb b g A [ σ ]tm ≡ whTm (Tb [ σ ]tel) (b4σ b) (g [ σ ]tm) (A [ σ ]ty)
    whTm-[] Tb b g ⋆ = refl
    whTm-[] Tb b@(b4 T L _ _ _) g (arr ⋆ s t) = comp-[] g (arr ⋆ s t) L (iotaOf Tb)
    whTm-[] Tb b@(b4 T L _ _ _) g A@(arr (arr A′ a₁ a₂) s t)
      rewrite σR-∘ g A L (iotaOf Tb) | dim-[] A′ σ = refl

    whTy-[] : ∀ Tb b A → whTy Tb b A [ σ ]ty ≡ whTy (Tb [ σ ]tel) (b4σ b) (A [ σ ]ty)
    whTy-[] Tb b ⋆ = refl
    whTy-[] Tb (b4 T L _ _ _) (arr ⋆ s _) = refl
    whTy-[] Tb b (arr A@(arr _ _ _) s t)
      rewrite whTy-[] Tb b A | whTm-[] Tb b s A | whTm-[] Tb b t A = refl

    ------------------------------------------------------------------
    -- The cylinders along ε and η commute with σ (CylLaws's induction,
    -- with FULL's minus copy and cylinders).

    module EpsS (Tb : Ctx) (b : Base4) (W : Tm) where
      module E  = EpsCyl Tb b W
      module E′ = EpsCyl (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm)

      cylOf-[] : ∀ t A → E.cylOf t A [ σ ]tm ≡ E′.cylOf (t [ σ ]tm) (A [ σ ]ty)
      cylOf-[] t ⋆           = refl
      cylOf-[] t (arr B a c) = epsAt-[] Tb b W (arr B a c) t

      mmT-[] : ∀ t A → E.mmT t A [ σ ]tm ≡ E′.mmT (t [ σ ]tm) (A [ σ ]ty)
      mmT-[] t ⋆           = refl
      mmT-[] t (arr B a c) = introOf-[] Tb b W (arr B a c) t

      Pq Lq : Nat → Set
      Pq k = ∀ t A → E.Pε k t A [ σ ]tm ≡ E′.Pε k (t [ σ ]tm) (A [ σ ]ty)
      Lq k = ∀ t A → E.Lε k t A [ σ ]tm ≡ E′.Lε k (t [ σ ]tm) (A [ σ ]ty)
      TPq TLq : Nat → Set
      TPq k = ∀ A → E.TPε k A [ σ ]ty ≡ E′.TPε k (A [ σ ]ty)
      TLq k = ∀ A → E.TLε k A [ σ ]ty ≡ E′.TLε k (A [ σ ]ty)

      record At (k : Nat) : Set where
        field
          pq  : Pq k
          tpq : TPq k
          lq  : Lq k
          tlq : TLq k

      at′ : ∀ k → At k
      at′ zero = record
        { pq  = mmT-[]
        ; tpq = liftF-[] Tb b W
        ; lq  = λ t A → refl
        ; tlq = λ A → refl
        }
      at′ (suc k) = record { pq = pS ; tpq = tpS ; lq = lS ; tlq = tlS }
        where
        open At (at′ k)

        pS : Pq (suc k)
        pS t A =
          trans (rwI-[] k (dim A) (E.Pε k t A) (E.TPε k A) (E.Lε k (Cy.tgtAt k A) (Cy.baseAt k A))
                        (E.cylOf (Cy.tgtAt k A) (Cy.baseAt k A))
                        (E′.cylOf (Cy.tgtAt k A [ σ ]tm) (Cy.baseAt k A [ σ ]ty)) true
                        (λ _ → cylOf-[] (Cy.tgtAt k A) (Cy.baseAt k A)))
                e2
          where
          e2 : Cy.rwI k (dim A) (E.Pε k t A [ σ ]tm) (E.TPε k A [ σ ]ty)
                   (E.Lε k (Cy.tgtAt k A) (Cy.baseAt k A) [ σ ]tm)
                   (E′.cylOf (Cy.tgtAt k A [ σ ]tm) (Cy.baseAt k A [ σ ]ty)) true
               ≡ E′.Pε (suc k) (t [ σ ]tm) (A [ σ ]ty)
          e2 rewrite pq t A | tpq A | lq (Cy.tgtAt k A) (Cy.baseAt k A)
                   | tgtAt-[] k A | baseAt-[] k A | dim-[] A σ = refl

        lS : Lq (suc k)
        lS t A =
          trans (lwI-[] k (dim A) (E.cylOf (Cy.srcAt k A) (Cy.baseAt k A))
                        (E′.cylOf (Cy.srcAt k A [ σ ]tm) (Cy.baseAt k A [ σ ]ty))
                        (E.Pε k (Cy.srcAt k A) (Cy.baseAt k A)) (E.Lε k t A) (E.TLε k A) (not (k ==ℕ 0))
                        (λ _ → cylOf-[] (Cy.srcAt k A) (Cy.baseAt k A)))
                e2
          where
          e2 : Cy.lwI k (dim A) (E′.cylOf (Cy.srcAt k A [ σ ]tm) (Cy.baseAt k A [ σ ]ty))
                   (E.Pε k (Cy.srcAt k A) (Cy.baseAt k A) [ σ ]tm)
                   (E.Lε k t A [ σ ]tm) (E.TLε k A [ σ ]ty) (not (k ==ℕ 0))
               ≡ E′.Lε (suc k) (t [ σ ]tm) (A [ σ ]ty)
          e2 rewrite pq (Cy.srcAt k A) (Cy.baseAt k A) | lq t A | tlq A
                   | srcAt-[] k A | baseAt-[] k A | dim-[] A σ = refl

        tpS : TPq (suc k)
        tpS ⋆ = refl
        tpS (arr A s u) rewrite dim-[] A σ with k ==ℕ dim A
        ... | true  rewrite tpq A | pq s A | lq u A | dim-[] A σ = refl
        ... | false rewrite tpS A | pS s A | pS u A | dim-[] A σ = refl

        tlS : TLq (suc k)
        tlS ⋆ = refl
        tlS (arr A s u) rewrite dim-[] A σ with k ==ℕ dim A
        ... | true  rewrite tpq A | pq s A | lq u A | dim-[] A σ = refl
        ... | false rewrite tlS A | lS s A | lS u A | dim-[] A σ = refl

      epsTy-[] : ∀ h A → E.epsTy h A [ σ ]ty ≡ E′.epsTy (h [ σ ]tm) (A [ σ ]ty)
      epsTy-[] h A rewrite dim-[] A σ | At.tpq (at′ (dim A)) A | At.pq (at′ (dim A)) h A
                         | At.lq (at′ (dim A)) h A = refl

      epsITy-[] : ∀ h A → E.epsITy h A [ σ ]ty ≡ E′.epsITy (h [ σ ]tm) (A [ σ ]ty)
      epsITy-[] h A rewrite dim-[] A σ | At.tpq (at′ (dim A)) A | At.pq (at′ (dim A)) h A
                          | At.lq (at′ (dim A)) h A = refl

    module EtaS (Tb : Ctx) (b : Base4) (W : Tm) where
      module E  = EtaCyl Tb b W
      module E′ = EtaCyl (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm)

      cylOf-[] : ∀ t A → E.cylOf t A [ σ ]tm ≡ E′.cylOf (t [ σ ]tm) (A [ σ ]ty)
      cylOf-[] t ⋆           = refl
      cylOf-[] t (arr B a c) = refl

      mmT-[] : ∀ t A → E.mmT t A [ σ ]tm ≡ E′.mmT (t [ σ ]tm) (A [ σ ]ty)
      mmT-[] t ⋆ = refl
      mmT-[] t A@(arr _ _ _)
        rewrite introOf-[] Tb b W (whTy Tb b A) (whTm Tb b t A) | whTy-[] Tb b A | whTm-[] Tb b t A = refl

      Pq Lq : Nat → Set
      Pq k = ∀ t A → E.Pη k t A [ σ ]tm ≡ E′.Pη k (t [ σ ]tm) (A [ σ ]ty)
      Lq k = ∀ t A → E.Lη k t A [ σ ]tm ≡ E′.Lη k (t [ σ ]tm) (A [ σ ]ty)
      TPq TLq : Nat → Set
      TPq k = ∀ A → E.TPη k A [ σ ]ty ≡ E′.TPη k (A [ σ ]ty)
      TLq k = ∀ A → E.TLη k A [ σ ]ty ≡ E′.TLη k (A [ σ ]ty)

      record At (k : Nat) : Set where
        field
          pq  : Pq k
          tpq : TPq k
          lq  : Lq k
          tlq : TLq k

      at′ : ∀ k → At k
      at′ zero = record
        { pq  = mmT-[]
        ; tpq = λ A → trans (liftF-[] Tb b W (whTy Tb b A)) (cong (liftF (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm)) (whTy-[] Tb b A))
        ; lq  = λ t A → refl
        ; tlq = λ A → refl
        }
      at′ (suc k) = record { pq = pS ; tpq = tpS ; lq = lS ; tlq = tlS }
        where
        open At (at′ k)

        pS : Pq (suc k)
        pS t A =
          trans (rwI-[] k (dim A) (E.Pη k t A) (E.TPη k A) (E.Lη k (Cy.tgtAt k A) (Cy.baseAt k A))
                        (E.cylOf (Cy.tgtAt k A) (Cy.baseAt k A))
                        (E′.cylOf (Cy.tgtAt k A [ σ ]tm) (Cy.baseAt k A [ σ ]ty)) (not (k ==ℕ 0))
                        (λ _ → cylOf-[] (Cy.tgtAt k A) (Cy.baseAt k A)))
                e2
          where
          e2 : Cy.rwI k (dim A) (E.Pη k t A [ σ ]tm) (E.TPη k A [ σ ]ty)
                   (E.Lη k (Cy.tgtAt k A) (Cy.baseAt k A) [ σ ]tm)
                   (E′.cylOf (Cy.tgtAt k A [ σ ]tm) (Cy.baseAt k A [ σ ]ty)) (not (k ==ℕ 0))
               ≡ E′.Pη (suc k) (t [ σ ]tm) (A [ σ ]ty)
          e2 rewrite pq t A | tpq A | lq (Cy.tgtAt k A) (Cy.baseAt k A)
                   | tgtAt-[] k A | baseAt-[] k A | dim-[] A σ = refl

        lS : Lq (suc k)
        lS t A =
          trans (lwI-[] k (dim A) (E.cylOf (Cy.srcAt k A) (Cy.baseAt k A))
                        (E′.cylOf (Cy.srcAt k A [ σ ]tm) (Cy.baseAt k A [ σ ]ty))
                        (E.Pη k (Cy.srcAt k A) (Cy.baseAt k A)) (E.Lη k t A) (E.TLη k A) (not (k ==ℕ 0))
                        (λ _ → cylOf-[] (Cy.srcAt k A) (Cy.baseAt k A)))
                e2
          where
          e2 : Cy.lwI k (dim A) (E′.cylOf (Cy.srcAt k A [ σ ]tm) (Cy.baseAt k A [ σ ]ty))
                   (E.Pη k (Cy.srcAt k A) (Cy.baseAt k A) [ σ ]tm)
                   (E.Lη k t A [ σ ]tm) (E.TLη k A [ σ ]ty) (not (k ==ℕ 0))
               ≡ E′.Lη (suc k) (t [ σ ]tm) (A [ σ ]ty)
          e2 rewrite pq (Cy.srcAt k A) (Cy.baseAt k A) | lq t A | tlq A
                   | srcAt-[] k A | baseAt-[] k A | dim-[] A σ = refl

        tpS : TPq (suc k)
        tpS ⋆ = refl
        tpS (arr A s u) rewrite dim-[] A σ with k ==ℕ dim A
        ... | true  rewrite tpq A | pq s A | lq u A | dim-[] A σ = refl
        ... | false rewrite tpS A | pS s A | pS u A | dim-[] A σ = refl

        tlS : TLq (suc k)
        tlS ⋆ = refl
        tlS (arr A s u) rewrite dim-[] A σ with k ==ℕ dim A
        ... | true  rewrite tpq A | pq s A | lq u A | dim-[] A σ = refl
        ... | false rewrite tlS A | lS s A | lS u A | dim-[] A σ = refl

      etaTy-[] : ∀ f A → E.etaTy f A [ σ ]ty ≡ E′.etaTy (f [ σ ]tm) (A [ σ ]ty)
      etaTy-[] f A rewrite dim-[] A σ | At.tpq (at′ (dim A)) A | At.pq (at′ (dim A)) f A
                         | At.lq (at′ (dim A)) f A = refl

      etaITy-[] : ∀ f A → E.etaITy f A [ σ ]ty ≡ E′.etaITy (f [ σ ]tm) (A [ σ ]ty)
      etaITy-[] f A rewrite dim-[] A σ | At.tpq (at′ (dim A)) A | At.pq (at′ (dim A)) f A
                          | At.lq (at′ (dim A)) f A = refl

    rev : Ty → Ty
    rev (arr A s t) = arr A t s
    rev ⋆           = ⋆

    rev-[] : ∀ A → rev A [ σ ]ty ≡ rev (A [ σ ]ty)
    rev-[] ⋆           = refl
    rev-[] (arr A s t) = refl

    epsCell-[] : ∀ Tb b W B h → epsCell Tb b W B h [ σ ]ty
                 ≡ epsCell (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm) (B [ σ ]ty) (h [ σ ]tm)
    epsCell-[] Tb b@(b4 T L _ _ _) W B h
      with 1 <ℕ dim B | 1 <ℕ dim (B [ σ ]ty) | cong (1 <ℕ_) (dim-[] B σ)
    ... | true  | .true  | refl = EpsS.epsTy-[] Tb b W h B
    ... | false | .false | refl rewrite comp-[] (introOf Tb b W B h) (arr ⋆ W (fullOf Tb)) L (iotaOf Tb)
                      | introOf-[] Tb b W B h = refl

    epsICell-[] : ∀ Tb b W B h → epsICell Tb b W B h [ σ ]ty
                  ≡ epsICell (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm) (B [ σ ]ty) (h [ σ ]tm)
    epsICell-[] Tb b W B h with epsCell Tb b W B h | epsCell-[] Tb b W B h
    ... | arr A s t | e rewrite sym e = refl
    ... | ⋆         | e rewrite sym e = refl

    etaCell-[] : ∀ Tb b W B f → etaCell Tb b W B f [ σ ]ty
                 ≡ etaCell (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm) (B [ σ ]ty) (f [ σ ]tm)
    etaCell-[] Tb b@(b4 T L _ _ _) W B f
      with 1 <ℕ dim B | 1 <ℕ dim (B [ σ ]ty) | cong (1 <ℕ_) (dim-[] B σ)
    ... | true  | .true  | refl = EtaS.etaTy-[] Tb b W f B
    ... | false | .false | refl rewrite introOf-[] Tb b W (arr ⋆ W L) (comp f (arr ⋆ W (fullOf Tb)) L (iotaOf Tb))
                      | comp-[] f (arr ⋆ W (fullOf Tb)) L (iotaOf Tb) = refl

    etaICell-[] : ∀ Tb b W B f → etaICell Tb b W B f [ σ ]ty
                  ≡ etaICell (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm) (B [ σ ]ty) (f [ σ ]tm)
    etaICell-[] Tb b W B f with etaCell Tb b W B f | etaCell-[] Tb b W B f
    ... | arr A s t | e rewrite sym e = refl
    ... | ⋆         | e rewrite sym e = refl

    ------------------------------------------------------------------
    -- The side conditions' ingredients.

    untag-[] : ∀ A {B t} → untag A ≡ just (B , t) → untag (A [ σ ]ty) ≡ just (B [ σ ]ty , t [ σ ]tm)
    untag-[] ⋆ ()
    untag-[] (arr A t u) e with t ==Tm u in q
    untag-[] (arr A t u) refl | true
      rewrite sym (==Tm-sound t u (≡-T q)) | T-≡ (==Tm-refl (t [ σ ]tm)) = refl
    untag-[] (arr A t u) () | false

    isTop-[] : ∀ t → T (isTop t) → T (isTop (t [ σ ]tm))
    isTop-[] (cst k)                         p = p
    isTop-[] (bnd b zero ε ⟨⟩)               p = p
    isTop-[] (var _)                         ()
    isTop-[] (bvar _ _)                      ()
    isTop-[] (coh _ _ _)                     ()
    isTop-[] (bnd b (suc y) Δ τ)             ()
    isTop-[] (bnd b zero (Δ ▸[ _ ] A) τ)     ()
    isTop-[] (bnd b zero ε (τ ,ₛ t))         ()

    -- bound-variable checks: σ's terms are locally closed
    private
      lt-+ : ∀ e k j → T (e <ℕ k) → T (e <ℕ (k + j))
      lt-+ zero    (suc k) j _ = tt
      lt-+ (suc e) (suc k) j p = lt-+ e k j p

      ∨-l : ∀ {a b} → T a → T (a ∨ b)
      ∨-l {true} _ = tt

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

    ------------------------------------------------------------------
    -- base4

    b4M-[] : ∀ mT mL xA mc ms tT tL tc {b} → untag tT ≡ mT → untag tL ≡ mL → untag tc ≡ mc →
             b4M mT mL xA mc ms ≡ just b →
             b4M (untag (tT [ σ ]ty)) (untag (tL [ σ ]ty)) (xA [ σ ]ty) (untag (tc [ σ ]ty)) ms ≡ just (b4σ b)
    b4M-[] (just (⋆ , T′)) (just (⋆ , L′)) xA (just (A′ , c′)) ms tT tL tc eT eL ec e
      with if-just (isTop T′ ∧ overΓ L′ ∧ (xA ==Ty arr ⋆ T′ L′) ∧ bvTy 0 onlyX A′ ∧ bvTm 0 onlyX c′) e
    ... | p , refl rewrite untag-[] tT eT | untag-[] tL eL | untag-[] tc ec =
      if-true _ _
        (∧-i (isTop-[] T′ (∧-l p))
        (∧-i (bv-[]tm 0 none L′ (∧-l (∧-r {isTop T′} p)))
        (∧-i (==Ty-[] xA (arr ⋆ T′ L′) σ (∧-l (∧-r {overΓ L′} (∧-r {isTop T′} p))))
        (∧-i (bv-[]ty 0 onlyX A′ (∧-l (∧-r {xA ==Ty arr ⋆ T′ L′} (∧-r {overΓ L′} (∧-r {isTop T′} p)))))
             (bv-[]tm 0 onlyX c′ (∧-r {bvTy 0 onlyX A′} (∧-r {xA ==Ty arr ⋆ T′ L′} (∧-r {overΓ L′} (∧-r {isTop T′} p)))))))))
    b4M-[] nothing                    _ _ _ _ _ _ _ _ _ _ ()
    b4M-[] (just (arr _ _ _ , _))     _ _ _ _ _ _ _ _ _ _ ()
    b4M-[] (just (⋆ , _)) nothing                _ _ _ _ _ _ _ _ _ ()
    b4M-[] (just (⋆ , _)) (just (arr _ _ _ , _)) _ _ _ _ _ _ _ _ _ ()
    b4M-[] (just (⋆ , _)) (just (⋆ , _))         _ nothing _ _ _ _ _ _ _ ()

    base4E-[] : ∀ es {b} → base4E es ≡ just b → base4E (mapE es) ≡ just (b4σ b)
    base4E-[] (([] , tT) ∷ ([] , tL) ∷ ([] , xA) ∷ (ms , tc) ∷ _) e =
      b4M-[] (untag tT) (untag tL) xA (untag tc) ms tT tL tc refl refl refl e
    base4E-[] [] ()
    base4E-[] ((_ ∷ _ , _) ∷ _) ()
    base4E-[] (([] , _) ∷ []) ()
    base4E-[] (([] , _) ∷ (_ ∷ _ , _) ∷ _) ()
    base4E-[] (([] , _) ∷ ([] , _) ∷ []) ()
    base4E-[] (([] , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) ()
    base4E-[] (([] , _) ∷ ([] , _) ∷ ([] , _) ∷ []) ()

    base4-[] : ∀ Tel {b} → base4 Tel ≡ just b → base4 (Tel [ σ ]tel) ≡ just (b4σ b)
    base4-[] Tel e rewrite entries-[] Tel = base4E-[] (entries Tel) e

    ------------------------------------------------------------------
    -- ext7, ext6, marksOf

    extσ : Ext → Ext
    extσ (ext b Tb W B h) = ext (b4σ b) (Tb [ σ ]tel) (W [ σ ]tm) (B [ σ ]ty) (h [ σ ]tm)

    ≈Es-sound : ∀ es fs → T (es ≈Es fs) → es ≡ fs
    ≈Es-sound []              []              _ = refl
    ≈Es-sound ((ms , A) ∷ es) ((ns , B) ∷ fs) p
      rewrite ==Ms-sound ms ns (∧-l p) | ==Ty-sound A B (∧-l (∧-r {ms ==Ms ns} p))
            | ≈Es-sound es fs (∧-r {A ==Ty B} (∧-r {ms ==Ms ns} p)) = refl

    ≈Es-refl : ∀ es → T (es ≈Es es)
    ≈Es-refl []              = tt
    ≈Es-refl ((ms , A) ∷ es) = ∧-i (==Ms-refl ms) (∧-i (==Ty-refl A) (≈Es-refl es))

    ≈Es-[] : ∀ es fs → T (es ≈Es fs) → T (mapE es ≈Es mapE fs)
    ≈Es-[] es fs p rewrite ≈Es-sound es fs p = ≈Es-refl (mapE fs)

    ext7U-[] : ∀ b Tb mW mh wA πs tW th {e} → untag tW ≡ mW → untag th ≡ mh →
               ext7U b Tb mW mh wA πs ≡ just e →
               ext7U (b4σ b) (Tb [ σ ]tel) (untag (tW [ σ ]ty)) (untag (th [ σ ]ty)) (wA [ σ ]ty) (mapE πs) ≡ just (extσ e)
    ext7U-[] b@(b4 T₀ L A c ms) Tb (just (⋆ , W′)) (just (B′ , h′)) wA πs tW th eW eh e
      with if-just (overΓ W′ ∧ overΓTy B′ ∧ overΓ h′ ∧ (base1 B′ ==Ty arr ⋆ W′ L) ∧
                    (wA ==Ty arr ⋆ T₀ W′) ∧ (πs ≈Es premEntries b W′ (baseMaps B′ h′))) e
    ... | p , refl rewrite untag-[] tW eW | untag-[] th eh =
      if-true _ _
        (∧-i (bv-[]tm 0 none W′ (∧-l p))
        (∧-i (bv-[]ty 0 none B′ (∧-l p₁))
        (∧-i (bv-[]tm 0 none h′ (∧-l p₂))
        (∧-i (subst (λ X → T (X ==Ty arr ⋆ (W′ [ σ ]tm) (L [ σ ]tm))) (base1-[] B′)
                    (==Ty-[] (base1 B′) (arr ⋆ W′ L) σ (∧-l p₃)))
        (∧-i (==Ty-[] wA (arr ⋆ T₀ W′) σ (∧-l p₄))
             (subst (λ X → T (mapE πs ≈Es X)) (trans (premEntries-[] b W′ (baseMaps B′ h′))
                                                   (cong (premEntries (b4σ b) (W′ [ σ ]tm)) (baseMaps-[] B′ h′)))
                    (≈Es-[] πs _ p₅)))))))
      where
      p₁ = ∧-r {overΓ W′} p
      p₂ = ∧-r {overΓTy B′} p₁
      p₃ = ∧-r {overΓ h′} p₂
      p₄ = ∧-r {base1 B′ ==Ty arr ⋆ W′ L} p₃
      p₅ = ∧-r {wA ==Ty arr ⋆ T₀ W′} p₄
    ext7U-[] b Tb nothing                  _ _ _ _ _ _ _ ()
    ext7U-[] b Tb (just (arr _ _ _ , _))   _ _ _ _ _ _ _ ()
    ext7U-[] b Tb (just (⋆ , _)) nothing     _ _ _ _ _ _ ()

    ext7M-[] : ∀ b Tb es {e} → ext7M (just b) Tb es ≡ just e → ext7M (just (b4σ b)) (Tb [ σ ]tel) (mapE es) ≡ just (extσ e)
    ext7M-[] b Tb (_ ∷ _ ∷ _ ∷ _ ∷ ([] , tW) ∷ ([] , th) ∷ ([] , wA) ∷ πs) e =
      ext7U-[] b Tb (untag tW) (untag th) wA πs tW th refl refl e
    ext7M-[] b Tb [] ()
    ext7M-[] b Tb ((_ , _) ∷ []) ()
    ext7M-[] b Tb ((_ , _) ∷ (_ , _) ∷ []) ()
    ext7M-[] b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ []) ()
    ext7M-[] b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ []) ()
    ext7M-[] b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ ∷ _ , _) ∷ _) ()
    ext7M-[] b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ ([] , _) ∷ []) ()
    ext7M-[] b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) ()
    ext7M-[] b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ ([] , _) ∷ ([] , _) ∷ []) ()
    ext7M-[] b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ ([] , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) ()

    ext7-[] : ∀ Tel {e} → ext7 Tel ≡ just e → ext7 (Tel [ σ ]tel) ≡ just (extσ e)
    ext7-[] Tel p with base4 Tel in eb
    ... | just b rewrite base4-[] Tel eb | takeC-[] 4 Tel | entries-[] Tel = ext7M-[] b (takeC 4 Tel) (entries Tel) p
    ... | nothing with p
    ...   | ()

    ext6U-[] : ∀ b Tb mW mf tW tf {e} → untag tW ≡ mW → untag tf ≡ mf →
               ext6U b Tb mW mf ≡ just e →
               ext6U (b4σ b) (Tb [ σ ]tel) (untag (tW [ σ ]ty)) (untag (tf [ σ ]ty)) ≡ just (extσ e)
    ext6U-[] b Tb (just (⋆ , W′)) (just (B′ , f′)) tW tf eW ef e
      with if-just (overΓ W′ ∧ overΓTy B′ ∧ overΓ f′ ∧ (base1 B′ ==Ty arr ⋆ W′ (fullOf Tb))) e
    ... | p , refl rewrite untag-[] tW eW | untag-[] tf ef =
      if-true _ _
        (∧-i (bv-[]tm 0 none W′ (∧-l p))
        (∧-i (bv-[]ty 0 none B′ (∧-l p₁))
        (∧-i (bv-[]tm 0 none f′ (∧-l p₂))
             (subst (λ X → T (X ==Ty arr ⋆ (W′ [ σ ]tm) (fullOf (Tb [ σ ]tel)))) (base1-[] B′)
                    (==Ty-[] (base1 B′) (arr ⋆ W′ (fullOf Tb)) σ p₃)))))
      where
      p₁ = ∧-r {overΓ W′} p
      p₂ = ∧-r {overΓTy B′} p₁
      p₃ = ∧-r {overΓ f′} p₂
    ext6U-[] b Tb nothing                _ _ _ _ _ ()
    ext6U-[] b Tb (just (arr _ _ _ , _)) _ _ _ _ _ ()
    ext6U-[] b Tb (just (⋆ , _)) nothing   _ _ _ _ ()

    ext6M-[] : ∀ b Tb es {e} → ext6M (just b) Tb es ≡ just e → ext6M (just (b4σ b)) (Tb [ σ ]tel) (mapE es) ≡ just (extσ e)
    ext6M-[] b Tb (_ ∷ _ ∷ _ ∷ _ ∷ ([] , tW) ∷ ([] , tf) ∷ []) e =
      ext6U-[] b Tb (untag tW) (untag tf) tW tf refl refl e
    ext6M-[] b Tb [] ()
    ext6M-[] b Tb ((_ , _) ∷ []) ()
    ext6M-[] b Tb ((_ , _) ∷ (_ , _) ∷ []) ()
    ext6M-[] b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ []) ()
    ext6M-[] b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ []) ()
    ext6M-[] b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ ∷ _ , _) ∷ _) ()
    ext6M-[] b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ ([] , _) ∷ []) ()
    ext6M-[] b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) ()
    ext6M-[] b Tb ((_ , _) ∷ (_ , _) ∷ (_ , _) ∷ (_ , _) ∷ ([] , _) ∷ ([] , _) ∷ _ ∷ _) ()

    ext6-[] : ∀ Tel {e} → ext6 Tel ≡ just e → ext6 (Tel [ σ ]tel) ≡ just (extσ e)
    ext6-[] Tel p with base4 Tel in eb
    ... | just b rewrite base4-[] Tel eb | takeC-[] 4 Tel | entries-[] Tel = ext6M-[] b (takeC 4 Tel) (entries Tel) p
    ... | nothing with p
    ...   | ()

    marksE-[] : ∀ es → marksE (mapE es) ≡ marksE es
    marksE-[] []                    = refl
    marksE-[] ((ms , ⋆) ∷ [])       = refl
    marksE-[] ((ms , arr _ _ _) ∷ []) = refl
    marksE-[] ((_ , ⋆) ∷ _ ∷ _)       = refl
    marksE-[] ((_ , arr _ _ _) ∷ _ ∷ _) = refl

    marksOf-[] : ∀ Tel → marksOf (Tel [ σ ]tel) ≡ marksOf Tel
    marksOf-[] Tel rewrite entries-[] Tel = marksE-[] (entries Tel)

    ------------------------------------------------------------------
    -- The laws at a FULL former.

    is-just-elim : ∀ {X : Set} (m : Maybe X) → T (is-just m) → Σ X λ x → m ≡ just x
    is-just-elim (just x) _ = x , refl

    is-just-intro : ∀ {X : Set} {m : Maybe X} {x} → m ≡ just x → T (is-just m)
    is-just-intro refl = tt

    ext7-just : ∀ Tel → T (is-just (ext7 Tel)) → T (is-just (ext7 (Tel [ σ ]tel)))
    ext7-just Tel p = is-just-intro (ext7-[] Tel (snd (is-just-elim (ext7 Tel) p)))

    ext6-just : ∀ Tel → T (is-just (ext6 Tel)) → T (is-just (ext6 (Tel [ σ ]tel)))
    ext6-just Tel p = is-just-intro (ext6-[] Tel (snd (is-just-elim (ext6 Tel) p)))

    side-intro : ∀ y Tel → T ((y ==ℕ 0) ∧ is-just (ext7 Tel)) → T ((y ==ℕ 0) ∧ is-just (ext7 (Tel [ σ ]tel)))
    side-intro y Tel p = ∧-i (∧-l p) (ext7-just Tel (∧-r {y ==ℕ 0} p))

    side-eta : ∀ y Tel → T ((y ==ℕ 0) ∧ is-just (ext6 Tel)) → T ((y ==ℕ 0) ∧ is-just (ext6 (Tel [ σ ]tel)))
    side-eta y Tel p = ∧-i (∧-l p) (ext6-just Tel (∧-r {y ==ℕ 0} p))

    side-full : ∀ y Tel → T (side kFull y Tel) → T (side kFull y (Tel [ σ ]tel))
    side-full y Tel p rewrite len-tel[] Tel σ =
      ∧-i {y ==ℕ 0} (∧-l {y ==ℕ 0} p) (∧-i {len Tel ==ℕ 4} (∧-l {len Tel ==ℕ 4} (∧-r {y ==ℕ 0} p))
        (is-just-intro (base4-[] Tel (snd (is-just-elim (base4 Tel) (∧-r {len Tel ==ℕ 4} (∧-r {y ==ℕ 0} p)))))))

    side-stable : ∀ k y Tel → T (side k y Tel) → T (side k y (Tel [ σ ]tel))
    side-stable kFull  y Tel p = side-full y Tel p
    side-stable kIota  y Tel p = side-full y Tel p
    side-stable kIntro y Tel p = side-intro y Tel p
    side-stable kEps   y Tel p = side-intro y Tel p
    side-stable kEpsI  y Tel p = side-intro y Tel p
    side-stable kEpsL  y Tel p = side-intro y Tel p
    side-stable kEpsR  y Tel p = side-intro y Tel p
    side-stable kEta   y Tel p = side-eta y Tel p
    side-stable kEtaI  y Tel p = side-eta y Tel p
    side-stable kEtaL  y Tel p = side-eta y Tel p
    side-stable kEtaR  y Tel p = side-eta y Tel p
    side-stable kMk    y Tel p rewrite marksOf-[] Tel = p

    args-stable : ∀ k y Tel → args k y (Tel [ σ ]tel) ≡ (args k y Tel) [ σ ]tel
    args-stable kMk y Tel rewrite marksOf-[] Tel with marksOf Tel
    ... | just ms = sym (diskArgs-[] y ms)
    ... | nothing = refl
    args-stable kFull  y Tel = refl
    args-stable kIota  y Tel = refl
    args-stable kIntro y Tel = refl
    args-stable kEps   y Tel = refl
    args-stable kEpsI  y Tel = refl
    args-stable kEpsL  y Tel = refl
    args-stable kEpsR  y Tel = refl
    args-stable kEta   y Tel = refl
    args-stable kEtaI  y Tel = refl
    args-stable kEtaL  y Tel = refl
    args-stable kEtaR  y Tel = refl

    onExt-[] : ∀ F m {e} → m ≡ just e →
               (∀ Tb b W B h → F Tb b W B h [ σ ]ty ≡ F (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm) (B [ σ ]ty) (h [ σ ]tm)) →
               onExt F (just (extσ e)) ≡ (onExt F m) [ σ ]ty
    onExt-[] F (just (ext b Tb W B h)) refl c = sym (c Tb b W B h)

    resIota-[] : ∀ Tel b → resIota (Tel [ σ ]tel) (just (b4σ b)) ≡ (resIota Tel (just b)) [ σ ]ty
    resIota-[] Tel (b4 T L A c ms) = refl

    res7 : ∀ F y Tel → T ((y ==ℕ 0) ∧ is-just (ext7 Tel)) →
           (∀ Tb b W B h → F Tb b W B h [ σ ]ty ≡ F (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm) (B [ σ ]ty) (h [ σ ]tm)) →
           onExt F (ext7 (Tel [ σ ]tel)) ≡ (onExt F (ext7 Tel)) [ σ ]ty
    res7 F y Tel p c =
      let (e , q) = is-just-elim (ext7 Tel) (∧-r {y ==ℕ 0} p)
      in trans (cong (onExt F) (ext7-[] Tel q)) (onExt-[] F (ext7 Tel) q c)

    res6 : ∀ F y Tel → T ((y ==ℕ 0) ∧ is-just (ext6 Tel)) →
           (∀ Tb b W B h → F Tb b W B h [ σ ]ty ≡ F (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm) (B [ σ ]ty) (h [ σ ]tm)) →
           onExt F (ext6 (Tel [ σ ]tel)) ≡ (onExt F (ext6 Tel)) [ σ ]ty
    res6 F y Tel p c =
      let (e , q) = is-just-elim (ext6 Tel) (∧-r {y ==ℕ 0} p)
      in trans (cong (onExt F) (ext6-[] Tel q)) (onExt-[] F (ext6 Tel) q c)

    res-stable : ∀ k y Tel → T (side k y Tel) → res k y (Tel [ σ ]tel) ≡ (res k y Tel) [ σ ]ty
    res-stable kFull  y Tel p = refl
    res-stable kIota  y Tel p =
      let (b , q) = is-just-elim (base4 Tel) (∧-r {len Tel ==ℕ 4} (∧-r {y ==ℕ 0} p))
      in trans (cong (resIota (Tel [ σ ]tel)) (base4-[] Tel q))
               (trans (resIota-[] Tel b) (cong (λ m → resIota Tel m [ σ ]ty) (sym q)))
    res-stable kIntro y Tel p = res7 liftF′ y Tel p (λ Tb b W B h → liftF-[] Tb b W B)
    res-stable kEps   y Tel p = res7 epsCell y Tel p epsCell-[]
    res-stable kEpsI  y Tel p = res7 epsICell y Tel p epsICell-[]
    res-stable kEpsL  y Tel p
      rewrite lawL-[] (res kEps y Tel) (bnd (inj kEps) 0 Tel ⟨⟩) (bnd (inj kEpsI) 0 Tel ⟨⟩)
            | res-stable kEps y Tel p = refl
    res-stable kEpsR  y Tel p
      rewrite lawR-[] (res kEps y Tel) (bnd (inj kEps) 0 Tel ⟨⟩) (bnd (inj kEpsI) 0 Tel ⟨⟩)
            | res-stable kEps y Tel p = refl
    res-stable kEta   y Tel p = res6 etaCell y Tel p etaCell-[]
    res-stable kEtaI  y Tel p = res6 etaICell y Tel p etaICell-[]
    res-stable kEtaL  y Tel p
      rewrite lawL-[] (res kEta y Tel) (bnd (inj kEta) 0 Tel ⟨⟩) (bnd (inj kEtaI) 0 Tel ⟨⟩)
            | res-stable kEta y Tel p = refl
    res-stable kEtaR  y Tel p
      rewrite lawR-[] (res kEta y Tel) (bnd (inj kEta) 0 Tel ⟨⟩) (bnd (inj kEtaI) 0 Tel ⟨⟩)
            | res-stable kEta y Tel p = refl
    res-stable kMk    y Tel p = sym (dtyB-[] y)

