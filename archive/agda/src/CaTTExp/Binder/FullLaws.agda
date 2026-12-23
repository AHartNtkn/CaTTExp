------------------------------------------------------------------------
-- The stability laws (CaTTExp.Binder.Laws.BinderLaws) of FULL's binder
-- interface (CaTTExp.Binder.Full), former by former, over any set B of
-- formers into which FULL's inject (ledger S64(c⁗)(iii)). The scoping
-- law res-sc is in CaTTExp.Binder.FullScope, and the stability of
-- (FULL-mark) under substitution (TermStable) in
-- CaTTExp.Binder.FullMarkStable.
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
import CaTTExp.Binder.ComprehensionLaws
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
  module CLw = CaTTExp.Binder.ComprehensionLaws.ComprehensionLawsGen K B _==K_ ==K-sound ==K-refl _==B_ ==B-sound ==B-refl (inj kMk)
  open CLw public hiding (module Stab; module Scp; module Subterms; T-≡; ≡-T)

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

  module Stab (σ : Sub) (lσ : LC σ) where

    open CLw.Stab σ lσ public

    open CL.Whisk σ using (σR-∘; σLp-∘; rwI-[]; lwI-[]; tgtAt-[]; srcAt-[]; baseAt-[])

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

    ------------------------------------------------------------------
    -- The side conditions' ingredients.

    isTop-[] : ∀ t → T (isTop t) → T (isTop (t [ σ ]tm))
    isTop-[] (cst k)                         p = p
    isTop-[] (bnd b zero ε ⟨⟩)               p = p
    isTop-[] (var _)                         ()
    isTop-[] (bvar _ _)                      ()
    isTop-[] (coh _ _ _)                     ()
    isTop-[] (bnd b (suc y) Δ τ)             ()
    isTop-[] (bnd b zero (Δ ▸[ _ ] A) τ)     ()
    isTop-[] (bnd b zero ε (τ ,ₛ t))         ()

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
    -- ext7, extL, marksOf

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

    liftPrem-[] : ∀ y Bα α → mapE (liftPrem y Bα α) ≡ liftPrem y (Bα [ σ ]ty) (α [ σ ]tm)
    liftPrem-[] zero    Bα α = refl
    liftPrem-[] (suc _) Bα α rewrite mkOf-[] (minv ∷ []) Bα α = refl

    extLU-[] : ∀ y b Tb mW mu mu′ mα πs tW tu tu′ tα {e} →
               untag tW ≡ mW → untag tu ≡ mu → untag tu′ ≡ mu′ → untag tα ≡ mα →
               extLU y b Tb mW mu mu′ mα πs ≡ just e →
               extLU y (b4σ b) (Tb [ σ ]tel) (untag (tW [ σ ]ty)) (untag (tu [ σ ]ty)) (untag (tu′ [ σ ]ty))
                     (untag (tα [ σ ]ty)) (mapE πs) ≡ just (extσ e)
    extLU-[] y b Tb (just (⋆ , W′)) (just (Bu , u)) (just (Bu′ , u′)) (just (Bα , α)) πs tW tu tu′ tα eW eu eu′ eα e
      with if-just (overΓ W′ ∧ overΓTy Bu ∧ overΓ u ∧ overΓ u′ ∧ overΓ α ∧ (Bu ==Ty Bu′) ∧
                    (base1 Bu ==Ty arr ⋆ W′ (fullOf Tb)) ∧ (Bα ==Ty whTy Tb b (arr Bu u u′)) ∧
                    (πs ≈Es liftPrem y Bα α)) e
    ... | p , refl rewrite untag-[] tW eW | untag-[] tu eu | untag-[] tu′ eu′ | untag-[] tα eα =
      if-true _ _
        (∧-i (bv-[]tm 0 none W′ (∧-l p))
        (∧-i (bv-[]ty 0 none Bu (∧-l p₁))
        (∧-i (bv-[]tm 0 none u (∧-l p₂))
        (∧-i (bv-[]tm 0 none u′ (∧-l p₃))
        (∧-i (bv-[]tm 0 none α (∧-l p₄))
        (∧-i (==Ty-[] Bu Bu′ σ (∧-l p₅))
        (∧-i (subst (λ X → T (X ==Ty arr ⋆ (W′ [ σ ]tm) (fullOf (Tb [ σ ]tel)))) (base1-[] Bu)
                    (==Ty-[] (base1 Bu) (arr ⋆ W′ (fullOf Tb)) σ (∧-l p₆)))
        (∧-i (subst (λ X → T ((Bα [ σ ]ty) ==Ty X)) (whTy-[] Tb b (arr Bu u u′))
                    (==Ty-[] Bα (whTy Tb b (arr Bu u u′)) σ (∧-l p₇)))
             (subst (λ X → T (mapE πs ≈Es X)) (liftPrem-[] y Bα α) (≈Es-[] πs _ p₈))))))))))
      where
      p₁ = ∧-r {overΓ W′} p
      p₂ = ∧-r {overΓTy Bu} p₁
      p₃ = ∧-r {overΓ u} p₂
      p₄ = ∧-r {overΓ u′} p₃
      p₅ = ∧-r {overΓ α} p₄
      p₆ = ∧-r {Bu ==Ty Bu′} p₅
      p₇ = ∧-r {base1 Bu ==Ty arr ⋆ W′ (fullOf Tb)} p₆
      p₈ = ∧-r {Bα ==Ty whTy Tb b (arr Bu u u′)} p₇
    extLU-[] y b Tb nothing _ _ _ _ _ _ _ _ _ _ _ _ ()
    extLU-[] y b Tb (just (arr _ _ _ , _)) _ _ _ _ _ _ _ _ _ _ _ _ ()
    extLU-[] y b Tb (just (⋆ , _)) nothing _ _ _ _ _ _ _ _ _ _ _ ()
    extLU-[] y b Tb (just (⋆ , _)) (just _) nothing _ _ _ _ _ _ _ _ _ _ ()
    extLU-[] y b Tb (just (⋆ , _)) (just _) (just _) nothing _ _ _ _ _ _ _ _ _ ()

    extLM-[] : ∀ y b Tb es {e} → extLM y (just b) Tb es ≡ just e →
               extLM y (just (b4σ b)) (Tb [ σ ]tel) (mapE es) ≡ just (extσ e)
    extLM-[] y b Tb (_ ∷ _ ∷ _ ∷ _ ∷ ([] , tW) ∷ ([] , tu) ∷ ([] , tu′) ∷ ([] , tα) ∷ πs) e =
      extLU-[] y b Tb (untag tW) (untag tu) (untag tu′) (untag tα) πs tW tu tu′ tα refl refl refl refl e
    extLM-[] y b Tb [] ()
    extLM-[] y b Tb (_ ∷ []) ()
    extLM-[] y b Tb (_ ∷ _ ∷ []) ()
    extLM-[] y b Tb (_ ∷ _ ∷ _ ∷ []) ()
    extLM-[] y b Tb (_ ∷ _ ∷ _ ∷ _ ∷ []) ()
    extLM-[] y b Tb (_ ∷ _ ∷ _ ∷ _ ∷ (_ ∷ _ , _) ∷ _) ()
    extLM-[] y b Tb (_ ∷ _ ∷ _ ∷ _ ∷ ([] , _) ∷ []) ()
    extLM-[] y b Tb (_ ∷ _ ∷ _ ∷ _ ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) ()
    extLM-[] y b Tb (_ ∷ _ ∷ _ ∷ _ ∷ ([] , _) ∷ ([] , _) ∷ []) ()
    extLM-[] y b Tb (_ ∷ _ ∷ _ ∷ _ ∷ ([] , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) ()
    extLM-[] y b Tb (_ ∷ _ ∷ _ ∷ _ ∷ ([] , _) ∷ ([] , _) ∷ ([] , _) ∷ []) ()
    extLM-[] y b Tb (_ ∷ _ ∷ _ ∷ _ ∷ ([] , _) ∷ ([] , _) ∷ ([] , _) ∷ (_ ∷ _ , _) ∷ _) ()

    extL-[] : ∀ y Tel {e} → extL y Tel ≡ just e → extL y (Tel [ σ ]tel) ≡ just (extσ e)
    extL-[] y Tel p with base4 Tel in eb
    ... | just b rewrite base4-[] Tel eb | takeC-[] 4 Tel | entries-[] Tel = extLM-[] y b (takeC 4 Tel) (entries Tel) p
    ... | nothing with p
    ...   | ()

    ------------------------------------------------------------------
    -- The laws at a FULL former.

    ext7-just : ∀ Tel → T (is-just (ext7 Tel)) → T (is-just (ext7 (Tel [ σ ]tel)))
    ext7-just Tel p = is-just-intro (ext7-[] Tel (snd (is-just-elim (ext7 Tel) p)))

    extL-just : ∀ y Tel → T (is-just (extL y Tel)) → T (is-just (extL y (Tel [ σ ]tel)))
    extL-just y Tel p = is-just-intro (extL-[] y Tel (snd (is-just-elim (extL y Tel) p)))

    side-intro : ∀ y Tel → T ((y ==ℕ 0) ∧ is-just (ext7 Tel)) → T ((y ==ℕ 0) ∧ is-just (ext7 (Tel [ σ ]tel)))
    side-intro y Tel p = ∧-i (∧-l p) (ext7-just Tel (∧-r {y ==ℕ 0} p))

    side-full : ∀ y Tel → T (side kFull y Tel) → T (side kFull y (Tel [ σ ]tel))
    side-full y Tel p rewrite len-tel[] Tel σ =
      ∧-i {y ==ℕ 0} (∧-l {y ==ℕ 0} p) (∧-i {len Tel ==ℕ 4} (∧-l {len Tel ==ℕ 4} (∧-r {y ==ℕ 0} p))
        (is-just-intro (base4-[] Tel (snd (is-just-elim (base4 Tel) (∧-r {len Tel ==ℕ 4} (∧-r {y ==ℕ 0} p)))))))

    side-stable : ∀ k y Tel → T (side k y Tel) → T (side k y (Tel [ σ ]tel))
    side-stable kFull  y Tel p = side-full y Tel p
    side-stable kIota  y Tel p = side-full y Tel p
    side-stable kIntro y Tel p = side-intro y Tel p
    side-stable kEps   y Tel p = side-intro y Tel p
    side-stable kLift  y Tel p = extL-just y Tel p
    side-stable kLiftE y Tel p = extL-just y Tel p
    side-stable kMk    y Tel p rewrite marksOf-[] Tel = p

    args-stable : ∀ k y Tel → args k y (Tel [ σ ]tel) ≡ (args k y Tel) [ σ ]tel
    args-stable kMk y Tel rewrite marksOf-[] Tel with marksOf Tel
    ... | just ms = sym (diskArgs-[] y ms)
    ... | nothing = refl
    args-stable kFull  y Tel = refl
    args-stable kIota  y Tel = refl
    args-stable kIntro y Tel = refl
    args-stable kEps   y Tel = refl
    args-stable kLift  y Tel = refl
    args-stable kLiftE y Tel = refl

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

    cmpTy-[] : ∀ l Tb b W B α → cmpTy l Tb b W B α [ σ ]ty
               ≡ cmpTy (l [ σ ]tm) (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm) (B [ σ ]ty) (α [ σ ]tm)
    cmpTy-[] l Tb b W B α rewrite whTy-[] Tb b B | whTm-[] Tb b l B = refl

    resL : ∀ F F′ y Tel → T (is-just (extL y Tel)) →
           (∀ Tb b W B h → F Tb b W B h [ σ ]ty ≡ F′ (Tb [ σ ]tel) (b4σ b) (W [ σ ]tm) (B [ σ ]ty) (h [ σ ]tm)) →
           onExt F′ (extL y (Tel [ σ ]tel)) ≡ (onExt F (extL y Tel)) [ σ ]ty
    resL F F′ y Tel p c with extL y Tel in q
    ... | just (ext b Tb W B h) rewrite extL-[] y Tel q = sym (c Tb b W B h)

    res-stable : ∀ k y Tel → T (side k y Tel) → res k y (Tel [ σ ]tel) ≡ (res k y Tel) [ σ ]ty
    res-stable kFull  y Tel p = refl
    res-stable kIota  y Tel p =
      let (b , q) = is-just-elim (base4 Tel) (∧-r {len Tel ==ℕ 4} (∧-r {y ==ℕ 0} p))
      in trans (cong (resIota (Tel [ σ ]tel)) (base4-[] Tel q))
               (trans (resIota-[] Tel b) (cong (λ m → resIota Tel m [ σ ]ty) (sym q)))
    res-stable kIntro y Tel p = res7 liftF′ y Tel p (λ Tb b W B h → liftF-[] Tb b W B)
    res-stable kEps   y Tel p = res7 epsCell y Tel p epsCell-[]
    res-stable kLift  y Tel p = resL liftTy liftTy y Tel p (λ Tb b W B h → refl)
    res-stable kLiftE y Tel p =
      resL (cmpTy (bnd (inj kLift) y Tel ⟨⟩)) (cmpTy (bnd (inj kLift) y (Tel [ σ ]tel) ⟨⟩)) y Tel p
           (λ Tb b W B α → cmpTy-[] (bnd (inj kLift) y Tel ⟨⟩) Tb b W B α)
    res-stable kMk    y Tel p = sym (dtyB-[] y)

