------------------------------------------------------------------------
-- The round trip of the support generator (S19, Prop. 5.2 step 2,
-- notes/surface-conservativity.md §5.5), plain CaTT over ∅.
--
-- InsertionSupport.genVar renames a gap u ⇝ u′ at type C over Γ to the
-- support list qs = support Γ C u by ρ = ren Γ qs, and substitutes back
-- along ι = incl qs. This module proves that substituting back undoes
-- the renaming on every term and type supported in qs:
--
--   roundtrip-tm Γ C u : ∀ t → All (InSupp Γ C u) (fvTm t) →
--                        (t [ ρ ]tm) [ ι ]tm ≡ t          (and -ty)
--
-- where InSupp Γ C u i = (i < len Γ) × (i ∈ support Γ C u). For a
-- typed gap side u : C, u and C are supported (`support-covers`), so
--
--   gap-roundtrip : Γ ⊢tm u ∶ C → All (InSupp Γ C u) (fvTm u′) →
--     (arr C u u′ [ ρ ]ty) [ ι ]ty ≡ arr C u u′
--
-- (the hypothesis on u′ is equivalent, given Γ ⊢ u : C, to
-- fvTm u′ ⊆ fvTmTy u C; that bridge is not proved here). genVar's head
-- is coh (supCtx Γ qs) (arr C u u′ [ρ]ty) (incl qs), which coh-wf
-- would type at (arr C u u′ [ρ]ty)[ι]ty; gap-roundtrip is exactly the
-- equation castTy then needs to accept it at arr C u u′. The general
-- pointwise lemma is `RoundTrip`: t[ρ][ι] ≡ t whenever every free
-- variable i of t has ρ(i)[ι] ≡ var i.
--
-- NOT proved here:
--  * The typing half of step 2: supCtx Γ qs ⊢ctx, supCtx Γ qs ⊢ps,
--    supCtx Γ qs ⊢ u[ρ] : C[ρ], and Γ ⊢sub incl qs : supCtx Γ qs
--    (strengthening along the renaming); downward closure of
--    Var(u : C).
--  * Acceptance itself: no tryCand … (genVar …) ≡ just _ is proved;
--    with a typing of the head, it would follow from gap-roundtrip,
--    checker completeness and castTy-ok (as in
--    InsertionComplete.insert-complete).
--  * That every free variable of u′ is one of u : C for ≈-gaps
--    (step 1, Lemma L); here it is a hypothesis of gap-roundtrip.
--  * Steps 3–4 in general, hence completeness of genVar.
------------------------------------------------------------------------
module CaTTExp.Surface.InsertionRename where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
open import CaTTExp.Typing ∅
import CaTTExp.Derived as D
open D using (_⊎_; inj₁; inj₂)
import CaTTExp.Subst ∅ cattSide as Sb
open import CaTTExp.Surface.InsertionSupport using (support; pos; ren; incl′; incl)

------------------------------------------------------------------------
-- Lists.

data All (P : Nat → Set) : List Nat → Set where
  []  : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

module _ {P : Nat → Set} where
  all-l : ∀ xs {ys} → All P (xs ++ ys) → All P xs
  all-l []       _        = []
  all-l (x ∷ xs) (p ∷ rs) = p ∷ all-l xs rs

  all-r : ∀ xs {ys} → All P (xs ++ ys) → All P ys
  all-r []       rs       = rs
  all-r (x ∷ xs) (_ ∷ rs) = all-r xs rs

all-map : ∀ {P Q : Nat → Set} → (∀ {x} → P x → Q x) → ∀ {xs} → All P xs → All Q xs
all-map f []       = []
all-map f (p ∷ rs) = f p ∷ all-map f rs

private
  ∨-l : ∀ {a b} → a ≡ true → (a ∨ b) ≡ true
  ∨-l {true} _ = refl

  ∨-r : ∀ a {b} → b ≡ true → (a ∨ b) ≡ true
  ∨-r true  _ = refl
  ∨-r false p = p

  ==-refl′ : ∀ n → (n ==ℕ n) ≡ true
  ==-refl′ zero    = refl
  ==-refl′ (suc n) = ==-refl′ n

  T→≡ : ∀ {b} → T b → b ≡ true
  T→≡ {true} _ = refl

  <→≢ : ∀ i n → T (i <ℕ n) → (i ==ℕ n) ≡ false
  <→≢ zero    (suc n) _ = refl
  <→≢ (suc i) (suc n) p = <→≢ i n p

  <-suc′ : ∀ i n → T (i <ℕ n) → T (i <ℕ suc n)
  <-suc′ zero    n       _ = tt
  <-suc′ (suc i) (suc n) p = <-suc′ i n p

  <suc-split : ∀ i n → T (i <ℕ suc n) → ((i ==ℕ n) ≡ true) ⊎ T (i <ℕ n)
  <suc-split zero    zero    _ = inj₁ refl
  <suc-split zero    (suc n) _ = inj₂ tt
  <suc-split (suc i) zero    ()
  <suc-split (suc i) (suc n) p = <suc-split i n p

elem-++l : ∀ x xs ys → elem x xs ≡ true → elem x (xs ++ ys) ≡ true
elem-++l x (y ∷ xs) ys p with x ==ℕ y
... | true  = refl
... | false = elem-++l x xs ys p

elem-++r : ∀ x xs ys → elem x ys ≡ true → elem x (xs ++ ys) ≡ true
elem-++r x []       ys p = p
elem-++r x (y ∷ xs) ys p = ∨-r (x ==ℕ y) (elem-++r x xs ys p)

elem-upTo : ∀ i n → T (i <ℕ n) → elem i (D.upTo n) ≡ true
elem-upTo i (suc n) p with <suc-split i n p
... | inj₁ e = elem-++r i (D.upTo n) (n ∷ []) (∨-l e)
... | inj₂ q = elem-++l i (D.upTo n) (n ∷ []) (elem-upTo i n q)

elem-filter : ∀ (f : Nat → Bool) x xs → f x ≡ true → elem x xs ≡ true →
              elem x (filter f xs) ≡ true
elem-filter f x (y ∷ xs) fx m with x ==ℕ y in e
... | true rewrite sym (==ℕ-sound x y (subst T (sym e) tt)) | fx = ∨-l (==-refl′ x)
... | false with f y
...   | true  = ∨-r (x ==ℕ y) (elem-filter f x xs fx m)
...   | false = elem-filter f x xs fx m

elem-self : ∀ xs → All (λ i → elem i xs ≡ true) xs
elem-self []       = []
elem-self (x ∷ xs) = ∨-l (==-refl′ x) ∷ all-map (λ {i} q → ∨-r (i ==ℕ x) q) (elem-self xs)

------------------------------------------------------------------------
-- The pointwise round trip.

module RoundTrip (ρ ι : Sub) where
  Good : Nat → Set
  Good i = (lookupₛ ρ i) [ ι ]tm ≡ var i

  mutual
    rt-tm : ∀ t → All Good (fvTm t) → (t [ ρ ]tm) [ ι ]tm ≡ t
    rt-tm (var i)     (g ∷ []) = g
    rt-tm (coh Δ A τ) g        = cong (coh Δ A) (rt-sub τ g)
    rt-tm (cst ())    _

    rt-sub : ∀ τ → All Good (fvSub τ) → (τ ∘ ρ) ∘ ι ≡ τ
    rt-sub ⟨⟩       _ = refl
    rt-sub (τ ,ₛ t) g =
      cong₂ _,ₛ_ (rt-sub τ (all-l (fvSub τ) g)) (rt-tm t (all-r (fvSub τ) g))

  rt-ty : ∀ A → All Good (fvTy A) → (A [ ρ ]ty) [ ι ]ty ≡ A
  rt-ty ⋆           _ = refl
  rt-ty (arr A t u) g =
    cong₂ (λ X (Y : Tm × Tm) → arr X (fst Y) (snd Y))
      (rt-ty A (all-l (fvTy A) g))
      (cong₂ _,_ (rt-tm t (all-l (fvTm t) (all-r (fvTy A) g)))
                 (rt-tm u (all-r (fvTm t) (all-r (fvTy A) g))))

------------------------------------------------------------------------
-- The inclusion looks up its own entries.

incl-old : ∀ qs acc i → T (i <ℕ lenₛ acc) → lookupₛ (incl′ qs acc) i ≡ lookupₛ acc i
incl-old []       acc i p = refl
incl-old (q ∷ qs) acc i p
  rewrite incl-old qs (acc ,ₛ var q) i (<-suc′ i (lenₛ acc) p)
        | <→≢ i (lenₛ acc) p = refl

private
  +-suc′ : ∀ a b → a + suc b ≡ suc (a + b)
  +-suc′ zero    b = refl
  +-suc′ (suc a) b = cong suc (+-suc′ a b)

  +-zero′ : ∀ a → a + 0 ≡ a
  +-zero′ zero    = refl
  +-zero′ (suc a) = cong suc (+-zero′ a)

  n<sn′ : ∀ n → T (n <ℕ suc n)
  n<sn′ zero    = tt
  n<sn′ (suc n) = n<sn′ n

incl-new : ∀ qs acc p → elem p qs ≡ true →
           lookupₛ (incl′ qs acc) (pos qs p + lenₛ acc) ≡ var p
incl-new (q ∷ qs) acc p m with p ==ℕ q in e
... | true
  rewrite incl-old qs (acc ,ₛ var q) (lenₛ acc) (n<sn′ (lenₛ acc))
        | ==-refl′ (lenₛ acc)
  = cong var (sym (==ℕ-sound p q (subst T (sym e) tt)))
... | false
  rewrite sym (+-suc′ (pos qs p) (lenₛ acc)) = incl-new qs (acc ,ₛ var q) p m

incl-pos : ∀ qs p → elem p qs ≡ true → lookupₛ (incl qs) (pos qs p) ≡ var p
incl-pos qs p m =
  subst (λ k → lookupₛ (incl qs) k ≡ var p) (+-zero′ (pos qs p)) (incl-new qs ⟨⟩ p m)

------------------------------------------------------------------------
-- The round trip for genVar.

module _ (Γ : Ctx) (C : Ty) (u : Tm) where
  private
    qs = support Γ C u
    ρ  = ren Γ qs
    ι  = incl qs
  open RoundTrip ρ ι

  InSupp : Nat → Set
  InSupp i = T (i <ℕ len Γ) × (elem i qs ≡ true)

  good : ∀ {i} → InSupp i → Good i
  good {i} (lt , m)
    rewrite D.lookup-renS (len Γ) (pos qs) i lt = incl-pos qs i m

  roundtrip-tm : ∀ t → All InSupp (fvTm t) → (t [ ρ ]tm) [ ι ]tm ≡ t
  roundtrip-tm t h = rt-tm t (all-map good h)

  roundtrip-ty : ∀ A → All InSupp (fvTy A) → (A [ ρ ]ty) [ ι ]ty ≡ A
  roundtrip-ty A h = rt-ty A (all-map good h)

-- scoped terms have their free variables below the scope
mutual
  sc-fv-tm : ∀ n t → Sb.ScTm n t → All (λ i → T (i <ℕ n)) (fvTm t)
  sc-fv-tm n (var i)     p = p ∷ []
  sc-fv-tm n (coh _ _ τ) p = sc-fv-sub n τ p
  sc-fv-tm n (cst ())    _

  sc-fv-sub : ∀ n τ → Sb.ScSub n τ → All (λ i → T (i <ℕ n)) (fvSub τ)
  sc-fv-sub n ⟨⟩       _       = []
  sc-fv-sub n (τ ,ₛ t) (p , q) = all-++ (sc-fv-sub n τ p) (sc-fv-tm n t q)
    where
    all-++ : ∀ {P : Nat → Set} {xs ys} → All P xs → All P ys → All P (xs ++ ys)
    all-++ []       q = q
    all-++ (x ∷ xs) q = x ∷ all-++ xs q

sc-fv-ty : ∀ n A → Sb.ScTy n A → All (λ i → T (i <ℕ n)) (fvTy A)
sc-fv-ty n ⋆           _           = []
sc-fv-ty n (arr A t u) (a , p , q) = all-++ (sc-fv-ty n A a) (all-++ (sc-fv-tm n t p) (sc-fv-tm n u q))
  where
  all-++ : ∀ {P : Nat → Set} {xs ys} → All P xs → All P ys → All P (xs ++ ys)
  all-++ []       q = q
  all-++ (x ∷ xs) q = x ∷ all-++ xs q

private
  zipAll : ∀ {P Q : Nat → Set} {xs} → All P xs → All Q xs → All (λ i → P i × Q i) xs
  zipAll []       []       = []
  zipAll (p ∷ rs) (q ∷ rs′) = (p , q) ∷ zipAll rs rs′

-- every free variable of a typed u : C is in its support
support-covers : ∀ {Γ C u} → Γ ⊢tm u ∶ C →
                 All (InSupp Γ C u) (fvTm u) × All (InSupp Γ C u) (fvTy C)
support-covers {Γ} {C} {u} du =
  all-map comb (zipAll (sc-fv-tm (len Γ) u (Sb.tm-sc D.closed du)) (all-l (fvTm u) self)) ,
  all-map comb (zipAll (sc-fv-ty (len Γ) C (Sb.tm-ty-sc D.closed du)) (all-r (fvTm u) self))
  where
  xs = fvTmTy u C
  self = elem-self xs
  comb : ∀ {i} → T (i <ℕ len Γ) × (elem i xs ≡ true) → InSupp Γ C u i
  comb {i} (lt , m) =
    lt , elem-filter (λ j → elem j xs) i (D.upTo (len Γ)) m (elem-upTo i (len Γ) lt)

-- the requested type survives the round trip
gap-roundtrip : ∀ {Γ C u u′} → Γ ⊢tm u ∶ C → All (InSupp Γ C u) (fvTm u′) →
                (arr C u u′ [ ren Γ (support Γ C u) ]ty) [ incl (support Γ C u) ]ty ≡ arr C u u′
gap-roundtrip {Γ} {C} {u} {u′} du h′ =
  let (hu , hC) = support-covers du in
  cong₂ (λ X (Y : Tm × Tm) → arr X (fst Y) (snd Y))
    (roundtrip-ty Γ C u C hC)
    (cong₂ _,_ (roundtrip-tm Γ C u u hu) (roundtrip-tm Γ C u u′ h′))
