------------------------------------------------------------------------
-- Generic facts about the layout `flatA` of CaTTExp.Strict.TensorBasis
-- (ledger E16, increment 2): its inverse for any entry type
-- (`unflatA`), and its commuting with mapV and zipV.
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Layout where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.BasisCheck using (mapV; zipV)
open import CaTTExp.Strict.TensorBasis

unflatA : ∀ {A : Set} {N M} → Vec Nat N → Vec A (N * M) → Vec (Vec A M) N
unflatA {M = M} []       c = []
unflatA {M = M} (g ∷ gs) c = rv (odd g) (fst (splitV M c)) ∷ unflatA gs (snd (splitV M c))

module _ {A : Set} where
  private
    snoc-rev : ∀ {m} (xs : Vec A m) y → revV (snocV xs y) ≡ y ∷ revV xs
    snoc-rev []       y = refl
    snoc-rev (x ∷ xs) y = cong (λ v → snocV v x) (snoc-rev xs y)

    rev-rev : ∀ {m} (xs : Vec A m) → revV (revV xs) ≡ xs
    rev-rev []       = refl
    rev-rev (x ∷ xs) = trans (snoc-rev (revV xs) x) (cong (x ∷_) (rev-rev xs))

  rv-rv′ : ∀ {m} b (xs : Vec A m) → rv b (rv b xs) ≡ xs
  rv-rv′ true  xs = rev-rev xs
  rv-rv′ false xs = refl

  private
    split-++ : ∀ {m n} (xs : Vec A m) (ys : Vec A n) → splitV m (xs ++V ys) ≡ (xs , ys)
    split-++ []       ys = refl
    split-++ (x ∷ xs) ys = cong (λ p → (x ∷ fst p) , snd p) (split-++ xs ys)

    ++-split : ∀ m {n} (v : Vec A (m + n)) → fst (splitV m v) ++V snd (splitV m v) ≡ v
    ++-split zero    v       = refl
    ++-split (suc m) (x ∷ v) = cong (x ∷_) (++-split m v)

  unflatA-flatA : ∀ {N M} (gs : Vec Nat N) (X : Vec (Vec A M) N) → unflatA gs (flatA gs X) ≡ X
  unflatA-flatA []       []      = refl
  unflatA-flatA {M = M} (g ∷ gs) (x ∷ X) =
    trans (cong₂ (λ p q → rv (odd g) p ∷ unflatA gs q) (cong fst (split-++ (rv (odd g) x) (flatA gs X)))
                                                       (cong snd (split-++ (rv (odd g) x) (flatA gs X))))
          (cong₂ _∷_ (rv-rv′ (odd g) x) (unflatA-flatA gs X))

  flatA-unflatA : ∀ {N M} (gs : Vec Nat N) (c : Vec A (N * M)) → flatA gs (unflatA gs c) ≡ c
  flatA-unflatA []       []  = refl
  flatA-unflatA {M = M} (g ∷ gs) c =
    trans (cong₂ _++V_ (rv-rv′ (odd g) (fst (splitV M c))) (flatA-unflatA gs (snd (splitV M c)))) (++-split M c)

module _ {A B : Set} (h : A → B) where
  map-++ : ∀ {m n} (xs : Vec A m) (ys : Vec A n) → mapV h (xs ++V ys) ≡ mapV h xs ++V mapV h ys
  map-++ []       ys = refl
  map-++ (x ∷ xs) ys = cong (h x ∷_) (map-++ xs ys)

  map-snoc : ∀ {m} (xs : Vec A m) y → mapV h (snocV xs y) ≡ snocV (mapV h xs) (h y)
  map-snoc []       y = refl
  map-snoc (x ∷ xs) y = cong (h x ∷_) (map-snoc xs y)

  map-rv : ∀ {m} b (xs : Vec A m) → mapV h (rv b xs) ≡ rv b (mapV h xs)
  map-rv false xs = refl
  map-rv true  []       = refl
  map-rv true  (x ∷ xs) = trans (map-snoc (revV xs) x) (cong (λ v → snocV v (h x)) (map-rv true xs))

  flatA-map : ∀ {N M} (gs : Vec Nat N) (W : Vec (Vec A M) N) → mapV h (flatA gs W) ≡ flatA gs (mapV (mapV h) W)
  flatA-map []       []      = refl
  flatA-map (g ∷ gs) (w ∷ W) =
    trans (map-++ (rv (odd g) w) (flatA gs W)) (cong₂ _++V_ (map-rv (odd g) w) (flatA-map gs W))

module _ {A B C : Set} (f : A → B → C) where
  zip-++ : ∀ {m n} (xs : Vec A m) (ys : Vec A n) (xs′ : Vec B m) (ys′ : Vec B n) →
           zipV f (xs ++V ys) (xs′ ++V ys′) ≡ zipV f xs xs′ ++V zipV f ys ys′
  zip-++ []       ys []        ys′ = refl
  zip-++ (x ∷ xs) ys (x′ ∷ xs′) ys′ = cong (f x x′ ∷_) (zip-++ xs ys xs′ ys′)

  zip-snoc : ∀ {m} (xs : Vec A m) (xs′ : Vec B m) y y′ → zipV f (snocV xs y) (snocV xs′ y′) ≡ snocV (zipV f xs xs′) (f y y′)
  zip-snoc []       []        y y′ = refl
  zip-snoc (x ∷ xs) (x′ ∷ xs′) y y′ = cong (f x x′ ∷_) (zip-snoc xs xs′ y y′)

  zip-rv : ∀ {m} b (xs : Vec A m) (xs′ : Vec B m) → zipV f (rv b xs) (rv b xs′) ≡ rv b (zipV f xs xs′)
  zip-rv false xs xs′ = refl
  zip-rv true  []       []        = refl
  zip-rv true  (x ∷ xs) (x′ ∷ xs′) =
    trans (zip-snoc (revV xs) (revV xs′) x x′) (cong (λ v → snocV v (f x x′)) (zip-rv true xs xs′))

  flatA-zip : ∀ {N M} (gs : Vec Nat N) (X : Vec (Vec A M) N) (Y : Vec (Vec B M) N) →
              zipV f (flatA gs X) (flatA gs Y) ≡ flatA gs (zipV (zipV f) X Y)
  flatA-zip []       []      []      = refl
  flatA-zip (g ∷ gs) (x ∷ X) (y ∷ Y) =
    trans (zip-++ (rv (odd g) x) (flatA gs X) (rv (odd g) y) (flatA gs Y))
          (cong₂ _++V_ (zip-rv (odd g) x y) (flatA-zip gs X Y))

  unflatA-zip : ∀ {N M} (gs : Vec Nat N) (c : Vec A (N * M)) (d : Vec B (N * M)) →
                unflatA gs (zipV f c d) ≡ zipV (zipV f) (unflatA gs c) (unflatA gs d)
  unflatA-zip gs c d =
    trans (cong (unflatA gs) (cong₂ (zipV f) (sym (flatA-unflatA gs c)) (sym (flatA-unflatA gs d))))
      (trans (cong (unflatA gs) (flatA-zip gs (unflatA gs c) (unflatA gs d)))
             (unflatA-flatA gs (zipV (zipV f) (unflatA gs c) (unflatA gs d))))

-- the sums of TensorBasis are zips
+c≡zip : ∀ {m} (u v : Vec Nat m) → u +c v ≡ zipV _+_ u v
+c≡zip []      []      = refl
+c≡zip (a ∷ u) (b ∷ v) = cong (a + b ∷_) (+c≡zip u v)

+m≡zip : ∀ {N M} (X Y : Mat N M) → X +m Y ≡ zipV _+c_ X Y
+m≡zip []      []      = refl
+m≡zip (x ∷ X) (y ∷ Y) = cong (x +c y ∷_) (+m≡zip X Y)

-- flatA of a scaled outer product
flat-outer-⊙ : ∀ {N M} (gs : Vec Nat N) (v : Vec Nat N) a (w : Vec Nat M) →
               flatA gs (outer v (a ⊙ w)) ≡ a ⊙ flatA gs (outer v w)
flat-outer-⊙ gs v zero    w = trans (cong (flatA gs) (outer-0r v)) (flat-0 gs)
flat-outer-⊙ gs v (suc a) w =
  trans (cong (flatA gs) (outer-+r v w (a ⊙ w)))
    (trans (flat-+ gs (outer v w) (outer v (a ⊙ w))) (cong (flatA gs (outer v w) +c_) (flat-outer-⊙ gs v a w)))
