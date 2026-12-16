------------------------------------------------------------------------
-- FULL-mark is stable under substitution (the hypothesis TermStable
-- of CaTTExp.Gray.MarksBGSubst for the term hook FC.fullMarksOf).
--
-- FULL-mark reads a mark m of a term t off a subterm s of t: s ends in
-- ι(Tb) through composites (a point c ; ι of the comprehension), Tb's
-- base data b is read off (base4), s is a point over b's T, t is the
-- instance c(s) of b's body, and m is one of b's marks. Under a
-- substitution σ of the free variables by locally closed terms,
-- s[σ] is a subterm of t[σ], it ends in ι(Tb[σ]), base4 (Tb[σ]) is
-- b[σ] with the same marks, s[σ] is a point over T[σ], and
-- t[σ] = c(s)[σ] = c[σ](s[σ]). So every mark FULL-mark gives t it
-- gives t[σ].
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Full
open import CaTTExp.Binder.FullLaws
import CaTTExp.Binder.SyntaxLemmas
import CaTTExp.Binder.ComprehensionLaws
import CaTTExp.Derived as Dv
open import CaTTExp.Binder.LimHeads using (module PureEmb)

module CaTTExp.Binder.FullMarkStable where

module FullMarkStableGen (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l) (==K-refl : ∀ k → T (k ==K k))
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c) (==B-refl : ∀ b → T (b ==B b))
  (inj : FKind → B) (top? : K → Bool) (topB? : B → Bool) (invH : B → Nat → Bool) where

  open Syntax K B
  open PureEmb K B
  open FullConstruction K B _==K_ ==K-sound _==B_ ==B-sound inj top? topB? invH
  open CaTTExp.Binder.SyntaxLemmas K B using (LC)
  open Equality _==K_ ==K-sound _==B_ ==B-sound
  open FullLawsGen K B _==K_ ==K-sound ==K-refl _==B_ ==B-sound ==B-refl inj top? topB? invH
    using (module Stab; ==Tm-≡; ==Tm-[])
  module CLw = CaTTExp.Binder.ComprehensionLaws.ComprehensionLawsGen K B _==K_ ==K-sound ==K-refl _==B_ ==B-sound ==B-refl (inj kMk)
  open CLw using (InL; here; there; InL-l; InL-r; InL-split; ∈M-l; ∈M-r; ∈M-split; concat-∈; ∈-concat; self)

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
    absurdT : ∀ {X : Set} → T false → X
    absurdT ()

  ----------------------------------------------------------------------
  -- Under a locally closed σ.

  module _ (σ : Sub) (lσ : LC σ) where
    open Stab σ lσ using (b4σ; base4-[]; at-[])
    open CLw.Subterms σ lσ using (subTms-[])

    -- A composite ending in ι(Tb) ends in ι(Tb[σ]).
    mutual
      endsIn-[] : ∀ s {Tb} → endsInIota s ≡ just Tb → endsInIota (s [ σ ]tm) ≡ just (Tb [ σ ]tel)
      endsIn-[] (coh Δ A (τ ,ₛ z ,ₛ v)) e
        with (Δ ==Ctx peCtx (Dv.BK 0 0)) ∧ (A ==Ty peTy (Dv.wK 0 0))
      ... | true  = stepV v e
      ... | false with e
      ...   | ()
      endsIn-[] (var _) ()
      endsIn-[] (bvar _ _) ()
      endsIn-[] (cst _) ()
      endsIn-[] (bnd _ _ _ _) ()
      endsIn-[] (coh _ _ ⟨⟩) ()
      endsIn-[] (coh _ _ (⟨⟩ ,ₛ _)) ()

      stepV : ∀ v {Tb} → orElse (isIota v) (endsInIota v) ≡ just Tb →
              orElse (isIota (v [ σ ]tm)) (endsInIota (v [ σ ]tm)) ≡ just (Tb [ σ ]tel)
      stepV (bnd b zero Tb ⟨⟩) e with b ==B inj kIota
      stepV (bnd b zero Tb ⟨⟩) refl | true  = refl
      stepV (bnd b zero Tb ⟨⟩) ()   | false
      stepV (coh Δ A τ) e = endsIn-[] (coh Δ A τ) e
      stepV (var _) ()
      stepV (bvar _ _) ()
      stepV (cst _) ()
      stepV (bnd _ (suc _) _ _) ()
      stepV (bnd _ zero _ (_ ,ₛ _)) ()

    isPoint-[] : ∀ b s → T (isPoint b s) → T (isPoint (b4σ b) (s [ σ ]tm))
    isPoint-[] b@(b4 T₀ L A c ms) (coh Γ C (⟨⟩ ,ₛ a ,ₛ _ ,ₛ _ ,ₛ _ ,ₛ _)) p = ==Tm-[] a T₀ σ p
    isPoint-[] b (var _) ()
    isPoint-[] b (bvar _ _) ()
    isPoint-[] b (cst _) ()
    isPoint-[] b (bnd _ _ _ _) ()
    isPoint-[] b (coh _ _ ⟨⟩) ()
    isPoint-[] b (coh _ _ (⟨⟩ ,ₛ _)) ()
    isPoint-[] b (coh _ _ (⟨⟩ ,ₛ _ ,ₛ _)) ()
    isPoint-[] b (coh _ _ (⟨⟩ ,ₛ _ ,ₛ _ ,ₛ _)) ()
    isPoint-[] b (coh _ _ (⟨⟩ ,ₛ _ ,ₛ _ ,ₛ _ ,ₛ _)) ()
    isPoint-[] b (coh _ _ (_ ,ₛ _ ,ₛ _ ,ₛ _ ,ₛ _ ,ₛ _ ,ₛ _)) ()

    ms-σ : ∀ b → Base4.ms (b4σ b) ≡ Base4.ms b
    ms-σ (b4 _ _ _ _ _) = refl

    ifT : ∀ c (xs : List Mark) → T c → (if c then xs else []) ≡ xs
    ifT true xs _ = refl

    cσ : ∀ t s b → T (isPoint b s ∧ (t ==Tm at b s)) →
         T (isPoint (b4σ b) (s [ σ ]tm) ∧ ((t [ σ ]tm) ==Tm at (b4σ b) (s [ σ ]tm)))
    cσ t s b c =
      ∧-i {isPoint (b4σ b) (s [ σ ]tm)} (isPoint-[] b s (∧-l {isPoint b s} c))
        (==Tm-≡ (trans (cong (_[ σ ]tm) (==Tm-sound t (at b s) (∧-r {isPoint b s} c))) (at-[] b s)))

    fullAt-hit : ∀ t s m Tb b → endsInIota s ≡ just Tb → base4 Tb ≡ just b →
                 T (isPoint b s ∧ (t ==Tm at b s)) → T (m ∈M Base4.ms b) →
                 T (m ∈M fullAt (t [ σ ]tm) (s [ σ ]tm))
    fullAt-hit t s m Tb b ee eb c p
      rewrite endsIn-[] s ee | base4-[] Tb eb
            | ifT (isPoint (b4σ b) (s [ σ ]tm) ∧ ((t [ σ ]tm) ==Tm at (b4σ b) (s [ σ ]tm)))
                  (Base4.ms (b4σ b)) (cσ t s b c)
            | ms-σ b = p

    ≡-T : ∀ {c} → c ≡ true → T c
    ≡-T refl = tt

    fullAt-[] : ∀ t s m → T (m ∈M fullAt t s) → T (m ∈M fullAt (t [ σ ]tm) (s [ σ ]tm))
    fullAt-[] t s m p with endsInIota s in ee
    ... | nothing = absurdT p
    ... | just Tb with base4 Tb in eb
    ...   | nothing = absurdT p
    ...   | just b with isPoint b s ∧ (t ==Tm at b s) in ec
    ...     | false = absurdT p
    ...     | true  = fullAt-hit t s m Tb b ee eb (≡-T ec) p

    -- TermStable for FULL-mark.
    fullMarks-[] : ∀ t m → T (m ∈M fullMarksOf t) → T (m ∈M fullMarksOf (t [ σ ]tm))
    fullMarks-[] t m p =
      concat-∈ (fullAt t) m (subTms t) p
        (λ s i q → ∈-concat (fullAt (t [ σ ]tm)) m (s [ σ ]tm) (subTms (t [ σ ]tm)) (subTms-[] t i)
                     (fullAt-[] t s m q))
