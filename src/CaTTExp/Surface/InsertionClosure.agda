------------------------------------------------------------------------
-- Var(u : C) is downward closed in Γ, so the support is a
-- dependency-respecting listing (S19, Prop. 5.2 step 2,
-- notes/surface-conservativity.md §5.5). Plain CaTT over ∅.
--
--   Cl Γ X : every variable n ∈ X of type B in Γ has FV(B) ⊆ X.
--
--   ctx-cl     : Γ ⊢ctx → every type in Γ has a downward-closed variable set
--                (Clo.CtxCl Γ)
--   support-cl : Γ ⊢ctx → Γ ⊢tm u ∶ C → Cl Γ (fvTmTy u C)
--   support-dc : Γ ⊢ctx → Γ ⊢tm u ∶ C → DC Γ (support Γ C u)
--
-- With InsertionSupCtx this discharges the context, PSub and inclusion
-- hypotheses of InsertionAccept.genVar-accepted:
--
--   genVar-accepted′ : Γ ⊢ctx → Γ ⊢tm u, u′ ∶ C →
--     u′ supported in u's support → supCtx ⊢ps → side condition →
--     tryCand accepts genVar Γ C u u′.
--
-- NOT proved here: Δ ⊢ps for the support context (Prop. 5.2 step 4);
-- the side condition (step 1 / Lemma L and step 3); the inclusion
-- fvTm u′ ⊆ fvTmTy u C (step 1, Lemma L) and its bridge to the InSupp
-- hypothesis; and that genVar's candidate passes the coherence-case
-- filter (filterCoh). Hence Prop. 5.2 itself is not proved in Agda,
-- and genVar is not yet plugged into
-- InsertionUnit.FromGenerator.
------------------------------------------------------------------------
module CaTTExp.Surface.InsertionClosure where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
open import CaTTExp.Typing ∅
import CaTTExp.Derived as D
open D using (_⊎_; inj₁; inj₂)
import CaTTExp.Subst ∅ cattSide as Sb
open import CaTTExp.Surface.Insertion ∅ cattSide using (tryCand)
open import CaTTExp.Surface.InsertionSupport using (support; ren; incl; supCtx; genVar)
open import CaTTExp.Surface.InsertionRename
  using (All; []; _∷_; all-map; elem-++l; elem-++r; elem-upTo; elem-filter; sc-fv-ty; InSupp)
open import CaTTExp.Surface.InsertionComplete using (Succeeds)
open import CaTTExp.Surface.InsertionAccept using (genVar-accepted)
open import CaTTExp.Surface.InsertionSupCtx using (DC; dc[]; dc-snoc; module Build)

------------------------------------------------------------------------
-- Small facts.

private
  ≡→T : ∀ {b} → b ≡ true → T b
  ≡→T refl = tt

  ==-refl′ : ∀ n → (n ==ℕ n) ≡ true
  ==-refl′ zero    = refl
  ==-refl′ (suc n) = ==-refl′ n

  ∨-l : ∀ {a b} → a ≡ true → (a ∨ b) ≡ true
  ∨-l {true} _ = refl

  ∨-r : ∀ a {b} → b ≡ true → (a ∨ b) ≡ true
  ∨-r true  _ = refl
  ∨-r false p = p

  ∨-split : ∀ a {b} → (a ∨ b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
  ∨-split true  _ = inj₁ refl
  ∨-split false p = inj₂ p

  <→≢ : ∀ i n → T (i <ℕ n) → (i ==ℕ n) ≡ false
  <→≢ zero    (suc n) _ = refl
  <→≢ (suc i) (suc n) p = <→≢ i n p

  <-suc′ : ∀ i n → T (i <ℕ n) → T (i <ℕ suc n)
  <-suc′ zero    n       _ = tt
  <-suc′ (suc i) (suc n) p = <-suc′ i n p

  n<sn′ : ∀ n → T (n <ℕ suc n)
  n<sn′ zero    = tt
  n<sn′ (suc n) = n<sn′ n

  n≮n : ∀ n → T (n <ℕ n) → ⊥
  n≮n zero    ()
  n≮n (suc n) p = n≮n n p

  <suc-≢ : ∀ i n → T (i <ℕ suc n) → (i ==ℕ n) ≡ false → T (i <ℕ n)
  <suc-≢ zero    zero    _ ()
  <suc-≢ zero    (suc n) _ _ = tt
  <suc-≢ (suc i) (suc n) p e = <suc-≢ i n p e

  lookup-old : ∀ Δ X i → T (i <ℕ len Δ) → lookup (Δ ▸ X) i ≡ lookup Δ i
  lookup-old Δ X i p rewrite <→≢ i (len Δ) p = refl

  just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-inj refl = refl

  just≢nothing : ∀ {A : Set} {x : A} → just x ≡ nothing → ⊥
  just≢nothing ()

  ++-[]′ : ∀ (xs : List Nat) → xs ++ [] ≡ xs
  ++-[]′ []       = refl
  ++-[]′ (x ∷ xs) = cong (x ∷_) (++-[]′ xs)

  ≢→false : ∀ {b} → (b ≡ true → ⊥) → b ≡ false
  ≢→false {true}  f = ⊥-elim (f refl)
  ≢→false {false} _ = refl

------------------------------------------------------------------------
-- Membership.

infix 4 _⊆_
_⊆_ : List Nat → List Nat → Set
X ⊆ Y = ∀ {i} → elem i X ≡ true → elem i Y ≡ true

elem-++ : ∀ i xs ys → elem i (xs ++ ys) ≡ true → (elem i xs ≡ true) ⊎ (elem i ys ≡ true)
elem-++ i []       ys m = inj₂ m
elem-++ i (x ∷ xs) ys m with ∨-split (i ==ℕ x) m
... | inj₁ e  = inj₁ (∨-l e)
... | inj₂ m′ with elem-++ i xs ys m′
...   | inj₁ a = inj₁ (∨-r (i ==ℕ x) a)
...   | inj₂ b = inj₂ b

All-elem : ∀ {P : Nat → Set} {xs} → All P xs → ∀ {i} → elem i xs ≡ true → P i
All-elem {xs = x ∷ xs} (p ∷ rest) {i} m with ∨-split (i ==ℕ x) m
... | inj₁ e  rewrite ==ℕ-sound i x (≡→T e) = p
... | inj₂ m′ = All-elem rest m′

elem-All : ∀ {P : Nat → Set} xs → (∀ {i} → elem i xs ≡ true → P i) → All P xs
elem-All []       f = []
elem-All (x ∷ xs) f = f (∨-l (==-refl′ x)) ∷ elem-All xs (λ {i} m → f (∨-r (i ==ℕ x) m))

private
  zipAll : ∀ {P Q : Nat → Set} {xs} → All P xs → All Q xs → All (λ i → P i × Q i) xs
  zipAll []       []        = []
  zipAll (p ∷ rs) (q ∷ rs′) = (p , q) ∷ zipAll rs rs′

filter-++ : ∀ (f : Nat → Bool) xs ys → filter f (xs ++ ys) ≡ filter f xs ++ filter f ys
filter-++ f []       ys = refl
filter-++ f (x ∷ xs) ys with f x
... | true  = cong (x ∷_) (filter-++ f xs ys)
... | false = filter-++ f xs ys

elem-filter-⊆ : ∀ (f : Nat → Bool) i xs → elem i (filter f xs) ≡ true → elem i xs ≡ true
elem-filter-⊆ f i (x ∷ xs) m with f x
... | false = ∨-r (i ==ℕ x) (elem-filter-⊆ f i xs m)
... | true with ∨-split (i ==ℕ x) m
...   | inj₁ e  = ∨-l e
...   | inj₂ m′ = ∨-r (i ==ℕ x) (elem-filter-⊆ f i xs m′)

elem-upTo-< : ∀ i n → elem i (D.upTo n) ≡ true → T (i <ℕ n)
elem-upTo-< i (suc n) m with elem-++ i (D.upTo n) (n ∷ []) m
... | inj₁ a = <-suc′ i n (elem-upTo-< i n a)
... | inj₂ b with ∨-split (i ==ℕ n) b
...   | inj₁ e rewrite ==ℕ-sound i n (≡→T e) = n<sn′ n
...   | inj₂ ()

------------------------------------------------------------------------
-- Free variables of a substitution instance.

fv-lookup : ∀ σ i → T (i <ℕ lenₛ σ) → fvTm (lookupₛ σ i) ⊆ fvSub σ
fv-lookup (σ ,ₛ s) i p {j} m with i ==ℕ lenₛ σ in e
... | true  = elem-++r j (fvSub σ) (fvTm s) m
... | false = elem-++l j (fvSub σ) (fvTm s) (fv-lookup σ i (<suc-≢ i (lenₛ σ) p e) m)

mutual
  fv-tm[] : ∀ t σ → Sb.ScTm (lenₛ σ) t → fvTm (t [ σ ]tm) ⊆ fvSub σ
  fv-tm[] (var i)     σ p = fv-lookup σ i p
  fv-tm[] (coh _ _ τ) σ p = fv-∘ τ σ p
  fv-tm[] (cst ())    σ p

  fv-∘ : ∀ τ σ → Sb.ScSub (lenₛ σ) τ → fvSub (τ ∘ σ) ⊆ fvSub σ
  fv-∘ ⟨⟩       σ _       ()
  fv-∘ (τ ,ₛ t) σ (p , q) {i} m with elem-++ i (fvSub (τ ∘ σ)) (fvTm (t [ σ ]tm)) m
  ... | inj₁ a = fv-∘ τ σ p a
  ... | inj₂ b = fv-tm[] t σ q b

fv-ty[] : ∀ A σ → Sb.ScTy (lenₛ σ) A → fvTy (A [ σ ]ty) ⊆ fvSub σ
fv-ty[] ⋆           σ _ ()
fv-ty[] (arr A t u) σ (a , p , q) {i} m with elem-++ i (fvTy (A [ σ ]ty)) _ m
... | inj₁ x = fv-ty[] A σ a x
... | inj₂ y with elem-++ i (fvTm (t [ σ ]tm)) (fvTm (u [ σ ]tm)) y
...   | inj₁ z = fv-tm[] t σ p z
...   | inj₂ z = fv-tm[] u σ q z

------------------------------------------------------------------------
-- Downward closure.

module Clo (Γ : Ctx) where
  Cl : List Nat → Set
  Cl X = ∀ {n B} → elem n X ≡ true → lookup Γ n ≡ just B → fvTy B ⊆ X

  cl-mono : ∀ {X Y} → X ⊆ Y → Y ⊆ X → Cl X → Cl Y
  cl-mono f g c m eq k = f (c (g m) eq k)

  cl-++ : ∀ X Y → Cl X → Cl Y → Cl (X ++ Y)
  cl-++ X Y cx cy {n} m eq {i} k with elem-++ n X Y m
  ... | inj₁ a = elem-++l i X Y (cx a eq k)
  ... | inj₂ b = elem-++r i X Y (cy b eq k)

  cl-absorb : ∀ X Y → Cl X → Y ⊆ X → Cl (X ++ Y)
  cl-absorb X Y cx yx {n} m eq {i} k with elem-++ n X Y m
  ... | inj₁ a = elem-++l i X Y (cx a eq k)
  ... | inj₂ b = elem-++l i X Y (cx (yx b) eq k)

  CtxCl : Set
  CtxCl = ∀ {n B} → lookup Γ n ≡ just B → Cl (fvTy B)

  module _ (cc : CtxCl) where
    mutual
      cl-tm : ∀ {t A} → Γ ⊢tm t ∶ A → Cl (fvTm t ++ fvTy A)
      cl-tm {var i} {A} (var-wf w eq) {n} {B} m eq′ {k} h with elem-++ n (i ∷ []) (fvTy A) m
      ... | inj₂ b = elem-++r k (i ∷ []) (fvTy A) (cc eq b eq′ h)
      ... | inj₁ a with ∨-split (n ==ℕ i) a
      ...   | inj₂ ()
      ...   | inj₁ e rewrite ==ℕ-sound n i (≡→T e) =
                elem-++r k (i ∷ []) (fvTy A)
                  (subst (λ Y → elem k (fvTy Y) ≡ true) (just-inj (trans (sym eq′) eq)) h)
      cl-tm (coh-wf {A = A} {t} {u} {σ} p w a ok sσ) =
        cl-absorb (fvSub σ) (fvTy (arr A t u [ σ ]ty)) (cl-sub w sσ)
          (fv-ty[] (arr A t u) σ
            (subst (λ n → Sb.ScTy n (arr A t u)) (sym (snd (Sb.sub-sc D.closed sσ)))
                   (Sb.ty-sc D.closed a)))
      cl-tm (cst-wf {()} _ _)

      cl-sub : ∀ {Θ σ} → Θ ⊢ctx → Γ ⊢sub σ ∶ Θ → Cl (fvSub σ)
      cl-sub _ (⟨⟩-wf _) ()
      cl-sub {Θ ▸ A} {σ ,ₛ t} (▸-wf w a) (,-wf sσ d) {n} m eq {k} h
        with elem-++ n (fvSub σ) (fvTm t) m
      ... | inj₁ x = elem-++l k (fvSub σ) (fvTm t) (cl-sub w sσ x eq h)
      ... | inj₂ y with elem-++ k (fvTm t) (fvTy (A [ σ ]ty))
                          (cl-tm d (elem-++l n (fvTm t) (fvTy (A [ σ ]ty)) y) eq h)
      ...   | inj₁ z = elem-++r k (fvSub σ) (fvTm t) z
      ...   | inj₂ z = elem-++l k (fvSub σ) (fvTm t)
                         (fv-ty[] A σ
                           (subst (λ n → Sb.ScTy n A) (sym (snd (Sb.sub-sc D.closed sσ)))
                                  (Sb.ty-sc D.closed a)) z)

    cl-ty : ∀ {A} → Γ ⊢ty A → Cl (fvTy A)
    cl-ty (⋆-wf _) ()
    cl-ty (arr-wf {A} {t} {u} dt du) =
      cl-mono {X} {Y} f g (cl-++ T₁ T₂ (cl-tm dt) (cl-tm du))
      where
      T₁ = fvTm t ++ fvTy A
      T₂ = fvTm u ++ fvTy A
      U  = fvTm t ++ fvTm u
      X = T₁ ++ T₂
      Y = fvTy A ++ U
      f : X ⊆ Y
      f {i} m with elem-++ i T₁ T₂ m
      ... | inj₁ a with elem-++ i (fvTm t) (fvTy A) a
      ...   | inj₁ b = elem-++r i (fvTy A) U (elem-++l i (fvTm t) (fvTm u) b)
      ...   | inj₂ b = elem-++l i (fvTy A) U b
      f {i} m | inj₂ a with elem-++ i (fvTm u) (fvTy A) a
      ...   | inj₁ b = elem-++r i (fvTy A) U (elem-++r i (fvTm t) (fvTm u) b)
      ...   | inj₂ b = elem-++l i (fvTy A) U b
      g : Y ⊆ X
      g {i} m with elem-++ i (fvTy A) U m
      ... | inj₁ a = elem-++l i T₁ T₂ (elem-++r i (fvTm t) (fvTy A) a)
      ... | inj₂ a with elem-++ i (fvTm t) (fvTm u) a
      ...   | inj₁ b = elem-++l i T₁ T₂ (elem-++l i (fvTm t) (fvTy A) b)
      ...   | inj₂ b = elem-++r i T₁ T₂ (elem-++l i (fvTm u) (fvTy A) b)

-- closure transfers to an extended context for variables of the old one
cl-wk : ∀ Γ X Y → All (λ i → T (i <ℕ len Γ)) Y → Clo.Cl Γ Y → Clo.Cl (Γ ▸ X) Y
cl-wk Γ X Y sc c {n} m eq = c m (trans (sym (lookup-old Γ X n (All-elem sc m))) eq)

ctx-cl : ∀ {Γ} → Γ ⊢ctx → Clo.CtxCl Γ
ctx-cl ε-wf ()
ctx-cl {Γ ▸ A} (▸-wf w a) {n} {B} eq with n ==ℕ len Γ
... | true  =
  subst (λ Y → Clo.Cl (Γ ▸ A) (fvTy Y)) (just-inj eq)
    (cl-wk Γ A (fvTy A) (sc-fv-ty (len Γ) A (Sb.ty-sc D.closed a)) (Clo.cl-ty Γ (ctx-cl w) a))
... | false =
  cl-wk Γ A (fvTy B) (sc-fv-ty (len Γ) B (Sb.ty-sc D.closed (D.lookup-wf w eq))) (ctx-cl w eq)

support-cl : ∀ {Γ u C} → Γ ⊢ctx → Γ ⊢tm u ∶ C → Clo.Cl Γ (fvTmTy u C)
support-cl {Γ} wΓ du = Clo.cl-tm Γ (ctx-cl wΓ) du

------------------------------------------------------------------------
-- The support is a dependency-respecting listing.

-- a variable's type mentions only earlier variables
lookup-sc : ∀ {Γ n B} → Γ ⊢ctx → lookup Γ n ≡ just B → All (λ i → T (i <ℕ n)) (fvTy B)
lookup-sc {Γ ▸ A} {n} {B} (▸-wf w a) eq with n ==ℕ len Γ in e
... | true  =
  subst (λ k → All (λ i → T (i <ℕ k)) (fvTy B)) (sym (==ℕ-sound n (len Γ) (≡→T e)))
    (subst (λ Y → All (λ i → T (i <ℕ len Γ)) (fvTy Y)) (just-inj eq)
      (sc-fv-ty (len Γ) A (Sb.ty-sc D.closed a)))
... | false = lookup-sc w eq

lookup-none : ∀ Γ n → T (n <ℕ len Γ) → lookup Γ n ≡ nothing → ⊥
lookup-none (Γ ▸ A) n lt eq with n ==ℕ len Γ in e
... | true  = just≢nothing eq
... | false = lookup-none Γ n (<suc-≢ n (len Γ) lt e) eq

module _ {Γ} (wΓ : Γ ⊢ctx) (X : List Nat) (cl : Clo.Cl Γ X) where
  private
    f : Nat → Bool
    f j = elem j X

  dc-filter : ∀ n → T (n <ℕ suc (len Γ)) → DC Γ (filter f (D.upTo n))
  dc-filter zero    _  = dc[]
  dc-filter (suc n) lt
    rewrite filter-++ f (D.upTo n) (n ∷ []) with f n in fn | lookup Γ n in eqn
  ... | false | _      =
    subst (DC Γ) (sym (++-[]′ _)) (dc-filter n (<-suc′ n (len Γ) lt))
  ... | true  | nothing = ⊥-elim (lookup-none Γ n lt eqn)
  ... | true  | just B  =
    dc-snoc (dc-filter n (<-suc′ n (len Γ) lt)) fresh eqn hB
    where
    fresh : elem n (filter f (D.upTo n)) ≡ false
    fresh = ≢→false (λ m → n≮n n (elem-upTo-< n n (elem-filter-⊆ f n (D.upTo n) m)))

    hB : All (λ i → elem i (filter f (D.upTo n)) ≡ true) (fvTy B)
    hB = all-map (λ {i} h → elem-filter f i (D.upTo n) (snd h) (elem-upTo i n (fst h)))
           (zipAll (lookup-sc wΓ eqn) (elem-All (fvTy B) (λ k → cl fn eqn k)))

support-dc : ∀ {Γ u C} → Γ ⊢ctx → Γ ⊢tm u ∶ C → DC Γ (support Γ C u)
support-dc {Γ} {u} {C} wΓ du = dc-filter wΓ (fvTmTy u C) (support-cl wΓ du) (len Γ) (n<sn′ (len Γ))

------------------------------------------------------------------------
-- genVar-accepted with the support-context hypotheses discharged.

module _ {Γ C u u′} (wΓ : Γ ⊢ctx) (du : Γ ⊢tm u ∶ C) (du′ : Γ ⊢tm u′ ∶ C) where
  private
    qs = support Γ C u
    open Build Γ wΓ qs using (ren-psub; incl-wf)
    d = support-dc wΓ du

  genVar-accepted′ :
    All (InSupp Γ C u) (fvTm u′) →
    supCtx Γ qs ⊢ps →
    T (cattSide (supCtx Γ qs) (C [ ren Γ qs ]ty) (u [ ren Γ qs ]tm) (u′ [ ren Γ qs ]tm)) →
    Succeeds (tryCand Γ wΓ C u u′ (genVar Γ C u u′))
  genVar-accepted′ hu′ pΔ side =
    genVar-accepted wΓ du du′ hu′ pΔ (ren-psub d) (incl-wf d) side
