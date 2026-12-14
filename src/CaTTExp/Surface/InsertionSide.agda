------------------------------------------------------------------------
-- Fullness by construction: in the support context, the renamed gap
-- satisfies the coherence-case side condition as soon as both ends
-- have the same variable set (S19, Prop. 5.2 step 3,
-- notes/surface-conservativity.md §5.5). Plain CaTT over ∅.
--
-- With qs = support Γ C u, ρ = ren Γ qs, Δ = supCtx Γ qs:
--
--   fv-renS-tm/ty : renaming acts on free variables by mapping
--                   (for scoped terms and types)
--   pos-onto      : every position below size qs is pos qs p for some
--                   p ∈ qs (qs duplicate-free, from DC)
--   (all below assume the module parameters Γ ⊢ctx and Γ ⊢tm u ∶ C)
--   full          : Γ ⊢tm t ∶ C → Var(t : C) = Var(u : C) as sets ⟹
--                   Var(t[ρ] : C[ρ]) = Var(Δ)
--   genVar-side   : Γ ⊢tm u′ ∶ C → Var(u′ : C) = Var(u : C) ⟹ the
--                   coherence case of cattSide holds for
--                   (Δ, C[ρ], u[ρ], u′[ρ])
--   genVar-bridge : Γ ⊢tm u′ ∶ C → Var(u′ : C) ⊆ Var(u : C) ⟹
--                   All (InSupp Γ C u) (fvTm u′)
--
--   genVar-accepted″ : Γ ⊢ctx → Γ ⊢tm u, u′ ∶ C →
--     Var(u′ : C) = Var(u : C) → supCtx Γ qs ⊢ps →
--     tryCand accepts genVar Γ C u u′.
--   genVar-kept : supCtx Γ qs ⊢ps → genVar's candidate passes the
--     coherence-case filter (filterCoh), for any u′, by coh-not-op.
--   genVar-gap : same hypotheses →
--     insert Γ wΓ C u u′ (filterCoh (genVar Γ C u u′ ∷ [])) succeeds.
--
-- NOT proved here: Var(u′ : C) = Var(u : C) for a gap u ⇝ u′ with
-- equal images (Prop. 5.2 step 1: the top-chain support lemma 1(i)
-- and Lemma L; sound-top is in Agda); Δ ⊢ps for the support context
-- (step 4, including the restricted order). With these two inputs,
-- steps 2–3 are in Agda (InsertionRename/Accept/SupCtx/Closure and
-- this file). Hence Prop. 5.2 itself is not proved in Agda, and
-- genVar is not yet plugged into InsertionUnit.FromGenerator
-- (Complete is not instantiated).
------------------------------------------------------------------------
module CaTTExp.Surface.InsertionSide where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
open import CaTTExp.Typing ∅
import CaTTExp.Derived as D
open D using (_⊎_; inj₁; inj₂)
import CaTTExp.Subst ∅ cattSide as Sb
open import CaTTExp.Surface.Insertion ∅ cattSide using (tryCand; insert; here)
open import CaTTExp.Surface.InsertionUnit using (filterCoh)
import CaTTExp.Strict.CaTT ∅ D.closed (λ ()) as SC
open import CaTTExp.Surface.InsertionSupport using (support; pos; ren; incl; supCtx; genVar)
open import CaTTExp.Surface.InsertionRename
  using (All; []; _∷_; all-map; elem-++l; elem-++r; elem-upTo; elem-filter;
         sc-fv-tm; sc-fv-ty; InSupp; support-covers)
open import CaTTExp.Surface.InsertionComplete using (Succeeds; insert-complete; just-of)
open import CaTTExp.Surface.InsertionAccept using (ptm[])
open import CaTTExp.Surface.InsertionSupCtx
  using (DC; dc[]; dc-snoc; module Build; size; pos-++; pos-at; pos-<)
open import CaTTExp.Surface.InsertionClosure
  using (_⊆_; elem-++; All-elem; elem-All; support-dc; genVar-accepted′)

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

  T-∨-l : ∀ {a b} → T a → T (a ∨ b)
  T-∨-l {true} _ = tt

  T-∧-l : ∀ {a b} → T (a ∧ b) → T a
  T-∧-l {true} _ = tt

  T-∧ : ∀ {a b} → T a → T b → T (a ∧ b)
  T-∧ {true} _ q = q

  <-suc′ : ∀ i n → T (i <ℕ n) → T (i <ℕ suc n)
  <-suc′ zero    n       _ = tt
  <-suc′ (suc i) (suc n) p = <-suc′ i n p

  n<sn′ : ∀ n → T (n <ℕ suc n)
  n<sn′ zero    = tt
  n<sn′ (suc n) = n<sn′ n

  <suc-split : ∀ i n → T (i <ℕ suc n) → (i ≡ n) ⊎ T (i <ℕ n)
  <suc-split zero    zero    _ = inj₁ refl
  <suc-split zero    (suc n) _ = inj₂ tt
  <suc-split (suc i) zero    ()
  <suc-split (suc i) (suc n) p with <suc-split i n p
  ... | inj₁ e = inj₁ (cong suc e)
  ... | inj₂ q = inj₂ q

  ++-[]′ : ∀ (xs : List Nat) → xs ++ [] ≡ xs
  ++-[]′ []       = refl
  ++-[]′ (x ∷ xs) = cong (x ∷_) (++-[]′ xs)

  size-snoc′ : ∀ ls p → size (ls ++ p ∷ []) ≡ suc (size ls)
  size-snoc′ []       p = refl
  size-snoc′ (q ∷ ls) p = cong suc (size-snoc′ ls p)

  all-++ : ∀ {P : Nat → Set} {xs ys} → All P xs → All P ys → All P (xs ++ ys)
  all-++ []       q = q
  all-++ (x ∷ xs) q = x ∷ all-++ xs q

------------------------------------------------------------------------
-- Lists: map, downFrom, ⊆?.

mapℕ : (Nat → Nat) → List Nat → List Nat
mapℕ f []       = []
mapℕ f (x ∷ xs) = f x ∷ mapℕ f xs

map-++ : ∀ f xs ys → mapℕ f (xs ++ ys) ≡ mapℕ f xs ++ mapℕ f ys
map-++ f []       ys = refl
map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

record Pre (f : Nat → Nat) (xs : List Nat) (i : Nat) : Set where
  constructor pre
  field
    x   : Nat
    mem : elem x xs ≡ true
    eq  : f x ≡ i

elem-map-inv : ∀ f i xs → elem i (mapℕ f xs) ≡ true → Pre f xs i
elem-map-inv f i (y ∷ ys) m with ∨-split (i ==ℕ f y) m
... | inj₁ e  = pre y (∨-l (==-refl′ y)) (sym (==ℕ-sound i (f y) (≡→T e)))
... | inj₂ m′ with elem-map-inv f i ys m′
...   | pre x mx ex = pre x (∨-r (x ==ℕ y) mx) ex

elem-map : ∀ f x xs → elem x xs ≡ true → elem (f x) (mapℕ f xs) ≡ true
elem-map f x (y ∷ ys) m with ∨-split (x ==ℕ y) m
... | inj₁ e  rewrite ==ℕ-sound x y (≡→T e) = ∨-l (==-refl′ (f y))
... | inj₂ m′ = ∨-r (f x ==ℕ f y) (elem-map f x ys m′)

elem-downFrom : ∀ i n → T (i <ℕ n) → elem i (downFrom n) ≡ true
elem-downFrom i (suc n) p with <suc-split i n p
... | inj₁ refl = ∨-l (==-refl′ i)
... | inj₂ q    = ∨-r (i ==ℕ n) (elem-downFrom i n q)

downFrom-< : ∀ i n → elem i (downFrom n) ≡ true → T (i <ℕ n)
downFrom-< i (suc n) m with ∨-split (i ==ℕ n) m
... | inj₁ e  rewrite ==ℕ-sound i n (≡→T e) = n<sn′ n
... | inj₂ m′ = <-suc′ i n (downFrom-< i n m′)

⊆→T : ∀ xs ys → xs ⊆ ys → T (⊆? xs ys)
⊆→T []       ys h = tt
⊆→T (x ∷ xs) ys h = T-∧ (≡→T (h (∨-l (==-refl′ x)))) (⊆→T xs ys (λ {i} m → h (∨-r (i ==ℕ x) m)))

elem-filter-pred : ∀ (f : Nat → Bool) i xs → elem i (filter f xs) ≡ true → f i ≡ true
elem-filter-pred f i (x ∷ xs) m with f x in fx
... | false = elem-filter-pred f i xs m
... | true with ∨-split (i ==ℕ x) m
...   | inj₁ e  rewrite ==ℕ-sound i x (≡→T e) = fx
...   | inj₂ m′ = elem-filter-pred f i xs m′

------------------------------------------------------------------------
-- Renaming acts on free variables by mapping.

mutual
  fv-renS-tm : ∀ n f t → Sb.ScTm n t → fvTm (t [ D.renS n f ]tm) ≡ mapℕ f (fvTm t)
  fv-renS-tm n f (var i)     p rewrite D.lookup-renS n f i p = refl
  fv-renS-tm n f (coh _ _ τ) p = fv-renS-sub n f τ p
  fv-renS-tm n f (cst ())    p

  fv-renS-sub : ∀ n f τ → Sb.ScSub n τ → fvSub (τ ∘ D.renS n f) ≡ mapℕ f (fvSub τ)
  fv-renS-sub n f ⟨⟩       _ = refl
  fv-renS-sub n f (τ ,ₛ t) (p , q)
    rewrite fv-renS-sub n f τ p | fv-renS-tm n f t q = sym (map-++ f (fvSub τ) (fvTm t))

fv-renS-ty : ∀ n f A → Sb.ScTy n A → fvTy (A [ D.renS n f ]ty) ≡ mapℕ f (fvTy A)
fv-renS-ty n f ⋆           _ = refl
fv-renS-ty n f (arr A t u) (a , p , q)
  rewrite fv-renS-ty n f A a | fv-renS-tm n f t p | fv-renS-tm n f u q =
  sym (trans (map-++ f (fvTy A) (fvTm t ++ fvTm u))
             (cong (mapℕ f (fvTy A) ++_) (map-++ f (fvTm t) (fvTm u))))

------------------------------------------------------------------------
-- pos is onto the positions of a duplicate-free listing.

pos-onto : ∀ {Γ qs} → DC Γ qs → ∀ j → T (j <ℕ size qs) → Pre (pos qs) qs j
pos-onto dc[] j ()
pos-onto (dc-snoc {ls} {p} d fresh _ _) j lt
  with <suc-split j (size ls) (subst (λ k → T (j <ℕ k)) (size-snoc′ ls p) lt)
... | inj₁ refl = pre p (elem-++r p ls (p ∷ []) (∨-l (==-refl′ p))) (pos-at ls p [] fresh)
... | inj₂ q with pos-onto d j q
...   | pre x mx ex = pre x (elem-++l x ls (p ∷ []) mx) (trans (pos-++ ls (p ∷ []) x mx) ex)

------------------------------------------------------------------------
-- Fullness of the renamed gap.

module _ {Γ C u} (wΓ : Γ ⊢ctx) (du : Γ ⊢tm u ∶ C) where
  private
    X  = fvTmTy u C
    qs = support Γ C u
    ρ  = ren Γ qs
    Δs = supCtx Γ qs
    d  = support-dc wΓ du

    lenΔ : len Δs ≡ size qs
    lenΔ = Build.InvAt.size≡ (Build.build Γ wΓ qs d [] (sym (++-[]′ qs)))

    inQs : ∀ {x} → T (x <ℕ len Γ) → elem x X ≡ true → elem x qs ≡ true
    inQs {x} lt m = elem-filter (λ j → elem j X) x (D.upTo (len Γ)) m (elem-upTo x (len Γ) lt)

    inX : ∀ {x} → elem x qs ≡ true → elem x X ≡ true
    inX {x} m = elem-filter-pred (λ j → elem j X) x (D.upTo (len Γ)) m

  -- Var(t[ρ] : C[ρ]) is all of Δ when Var(t : C) = Var(u : C)
  full : ∀ {t} → Γ ⊢tm t ∶ C → fvTmTy t C ⊆ X → X ⊆ fvTmTy t C →
         T (≈? (fvTmTy (t [ ρ ]tm) (C [ ρ ]ty)) (varsCtx Δs))
  full {t} dt yx xy =
    subst (λ Z → T (≈? Z (varsCtx Δs))) (sym eqZ)
      (T-∧ (⊆→T (mapℕ (pos qs) Y) (varsCtx Δs) to) (⊆→T (varsCtx Δs) (mapℕ (pos qs) Y) from))
    where
    Y = fvTmTy t C
    scY : All (λ i → T (i <ℕ len Γ)) Y
    scY = all-++ (sc-fv-tm (len Γ) t (Sb.tm-sc D.closed dt))
                 (sc-fv-ty (len Γ) C (Sb.tm-ty-sc D.closed dt))

    eqZ : fvTmTy (t [ ρ ]tm) (C [ ρ ]ty) ≡ mapℕ (pos qs) Y
    eqZ = trans (cong₂ _++_ (fv-renS-tm (len Γ) (pos qs) t (Sb.tm-sc D.closed dt))
                            (fv-renS-ty (len Γ) (pos qs) C (Sb.tm-ty-sc D.closed dt)))
                (sym (map-++ (pos qs) (fvTm t) (fvTy C)))

    to : mapℕ (pos qs) Y ⊆ varsCtx Δs
    to {i} m with elem-map-inv (pos qs) i Y m
    ... | pre x mx ex =
      elem-downFrom i (len Δs)
        (subst (λ k → T (i <ℕ k)) (sym lenΔ)
          (subst (λ k → T (k <ℕ size qs)) ex
            (pos-< qs x (inQs (All-elem scY mx) (yx mx)))))

    from : varsCtx Δs ⊆ mapℕ (pos qs) Y
    from {i} m with pos-onto d i (subst (λ k → T (i <ℕ k)) lenΔ (downFrom-< i (len Δs) m))
    ... | pre x mx ex =
      subst (λ k → elem k (mapℕ (pos qs) Y) ≡ true) ex (elem-map (pos qs) x Y (xy (inX mx)))

  genVar-side : ∀ {u′} → Γ ⊢tm u′ ∶ C → fvTmTy u′ C ⊆ X → X ⊆ fvTmTy u′ C →
                T (cattSide Δs (C [ ρ ]ty) (u [ ρ ]tm) (u′ [ ρ ]tm))
  genVar-side du′ yx xy = T-∨-l (T-∧ (full du (λ m → m) (λ m → m)) (full du′ yx xy))

  genVar-bridge : ∀ {u′} → Γ ⊢tm u′ ∶ C → fvTmTy u′ C ⊆ X → All (InSupp Γ C u) (fvTm u′)
  genVar-bridge {u′} du′ yx =
    elem-All (fvTm u′) λ {i} m →
      let lt = All-elem (sc-fv-tm (len Γ) u′ (Sb.tm-sc D.closed du′)) m in
      lt , inQs lt (yx (elem-++l i (fvTm u′) (fvTy C) m))

  genVar-accepted″ : ∀ {u′} (du′ : Γ ⊢tm u′ ∶ C) →
    fvTmTy u′ C ⊆ X → X ⊆ fvTmTy u′ C →
    Δs ⊢ps →
    Succeeds (tryCand Γ wΓ C u u′ (genVar Γ C u u′))
  genVar-accepted″ du′ yx xy pΔ =
    genVar-accepted′ wΓ du du′ (genVar-bridge du′ yx) pΔ (genVar-side du′ yx xy)

  -- the candidate survives the coherence-case filter (coh-not-op)
  genVar-kept : ∀ {u′} → Δs ⊢ps →
                filterCoh (genVar Γ C u u′ ∷ []) ≡ genVar Γ C u u′ ∷ []
  genVar-kept (ps dps)
    rewrite SC.coh-not-op dps
              (ptm[] (Build.ren-psub Γ wΓ qs d) du (fst (support-covers du)))
              (full du (λ m → m) (λ m → m)) = refl

  -- the one-candidate generator closes the gap
  genVar-gap : ∀ {u′} (du′ : Γ ⊢tm u′ ∶ C) →
    fvTmTy u′ C ⊆ X → X ⊆ fvTmTy u′ C →
    Δs ⊢ps →
    Succeeds (insert Γ wΓ C u u′ (filterCoh (genVar Γ C u u′ ∷ [])))
  genVar-gap {u′} du′ yx xy pΔ =
    subst (λ cs → Succeeds (insert Γ wΓ C u u′ cs)) (sym (genVar-kept {u′} pΔ))
      (insert-complete wΓ (genVar Γ C u u′ ∷ []) here
        (fst (just-of _ (genVar-accepted″ du′ yx xy pΔ))))
