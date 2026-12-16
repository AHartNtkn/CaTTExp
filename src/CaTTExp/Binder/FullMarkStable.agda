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

  ----------------------------------------------------------------------
  -- Under a locally closed σ.

  module _ (σ : Sub) (lσ : LC σ) where
    open Stab σ lσ using (b4σ; base4-[]; at-[])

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
