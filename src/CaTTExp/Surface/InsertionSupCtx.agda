------------------------------------------------------------------------
-- The support context is well formed, the renaming into it is typed on
-- the support, and the inclusion is a typed substitution (S19,
-- Prop. 5.2 step 2, notes/surface-conservativity.md §5.5). Plain CaTT
-- over ∅.
--
-- DC Γ qs says qs is built by adding, one at a time, distinct variables
-- p of Γ whose type's free variables were all added before p (a
-- downward-closed, duplicate-free, dependency-respecting listing). For
-- such qs, given Γ ⊢ctx, and with ρ = ren Γ qs:
--
--   supCtx-wf  : supCtx Γ qs ⊢ctx
--   supCtx-lk  : lookup Γ i ≡ just A, i ∈ qs  ⟹
--                lookup (supCtx Γ qs) (pos qs i) ≡ just (A [ ρ ]ty)
--   ren-psub   : PSub (supCtx Γ qs) ρ Γ (λ i → i < len Γ × i ∈ qs)
--   incl-wf    : Γ ⊢sub incl qs ∶ supCtx Γ qs
--
-- For qs = support Γ C u (where the PSub predicate is definitionally
-- InsertionRename.InSupp Γ C u) these are the context, PSub and ι
-- hypotheses of InsertionAccept.genVar-accepted.
--
-- NOT proved here (see InsertionClosure.support-dc): that support Γ C u
-- satisfies DC for typed u : C
-- (that is the downward closure of Var(u : C) in Γ, plus the fact that
-- a filter of upTo lists variables in increasing order). Also not
-- proved here: the other hypotheses of genVar-accepted (Δ ⊢ps, the side condition,
-- the u′-support bridge).
------------------------------------------------------------------------
module CaTTExp.Surface.InsertionSupCtx where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
open import CaTTExp.Typing ∅
import CaTTExp.Derived as D
open D using (_⊎_; inj₁; inj₂)
open import CaTTExp.Weakening ∅ cattSide using (lookup-top)
open import CaTTExp.Surface.InsertionSupport using (pos; ren; supCtx′; supCtx; incl′; incl)
open import CaTTExp.Surface.InsertionRename
  using (All; []; _∷_; all-l; all-r; all-map; module RoundTrip; incl-pos)
open import CaTTExp.Surface.InsertionAccept using (PSub; ptm[])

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

  ∨-false-l : ∀ a {b} → (a ∨ b) ≡ false → a ≡ false
  ∨-false-l false _ = refl

  ∨-false-r : ∀ a {b} → (a ∨ b) ≡ false → b ≡ false
  ∨-false-r false p = p

  <→≢ : ∀ i n → T (i <ℕ n) → (i ==ℕ n) ≡ false
  <→≢ zero    (suc n) _ = refl
  <→≢ (suc i) (suc n) p = <→≢ i n p

  <-suc′ : ∀ i n → T (i <ℕ n) → T (i <ℕ suc n)
  <-suc′ zero    n       _ = tt
  <-suc′ (suc i) (suc n) p = <-suc′ i n p

  n<sn′ : ∀ n → T (n <ℕ suc n)
  n<sn′ zero    = tt
  n<sn′ (suc n) = n<sn′ n

  lookup-< : ∀ Γ i {A} → lookup Γ i ≡ just A → T (i <ℕ len Γ)
  lookup-< (Γ ▸ B) i eq with i ==ℕ len Γ in e
  ... | true  rewrite ==ℕ-sound i (len Γ) (≡→T e) = n<sn′ (len Γ)
  ... | false = <-suc′ i (len Γ) (lookup-< Γ i eq)

  lookup-old : ∀ Δ X i → T (i <ℕ len Δ) → lookup (Δ ▸ X) i ≡ lookup Δ i
  lookup-old Δ X i p rewrite <→≢ i (len Δ) p = refl

  just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-inj refl = refl

  ++-assoc′ : ∀ (xs ys zs : List Nat) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc′ []       ys zs = refl
  ++-assoc′ (x ∷ xs) ys zs = cong (x ∷_) (++-assoc′ xs ys zs)

  ++-[]′ : ∀ (xs : List Nat) → xs ++ [] ≡ xs
  ++-[]′ []       = refl
  ++-[]′ (x ∷ xs) = cong (x ∷_) (++-[]′ xs)

  subst₂′ : ∀ {A B : Set} (P : A → B → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → P a b → P a′ b′
  subst₂′ P refl refl p = p

size : List Nat → Nat
size []       = 0
size (_ ∷ xs) = suc (size xs)

private
  size-snoc : ∀ ls p → size (ls ++ p ∷ []) ≡ suc (size ls)
  size-snoc []       p = refl
  size-snoc (q ∷ ls) p = cong suc (size-snoc ls p)

  elem-snoc : ∀ i ls p → elem i (ls ++ p ∷ []) ≡ true → (elem i ls ≡ true) ⊎ (i ≡ p)
  elem-snoc i []       p m with ∨-split (i ==ℕ p) m
  ... | inj₁ e  = inj₂ (==ℕ-sound i p (≡→T e))
  ... | inj₂ ()
  elem-snoc i (q ∷ ls) p m with ∨-split (i ==ℕ q) m
  ... | inj₁ e  = inj₁ (∨-l e)
  ... | inj₂ m′ with elem-snoc i ls p m′
  ...   | inj₁ x = inj₁ (∨-r (i ==ℕ q) x)
  ...   | inj₂ x = inj₂ x

------------------------------------------------------------------------
-- How supCtx′, incl′ and pos behave on concatenations.

supCtx′-++ : ∀ Γ ρ ls rs Δ → supCtx′ Γ ρ (ls ++ rs) Δ ≡ supCtx′ Γ ρ rs (supCtx′ Γ ρ ls Δ)
supCtx′-++ Γ ρ []       rs Δ = refl
supCtx′-++ Γ ρ (p ∷ ls) rs Δ with lookup Γ p
... | just B  = supCtx′-++ Γ ρ ls rs (Δ ▸ (B [ ρ ]ty))
... | nothing = supCtx′-++ Γ ρ ls rs Δ

supCtx′-one : ∀ Γ ρ p {B} Δ → lookup Γ p ≡ just B → supCtx′ Γ ρ (p ∷ []) Δ ≡ Δ ▸ (B [ ρ ]ty)
supCtx′-one Γ ρ p Δ eq rewrite eq = refl

incl′-++ : ∀ ls rs ι → incl′ (ls ++ rs) ι ≡ incl′ rs (incl′ ls ι)
incl′-++ []       rs ι = refl
incl′-++ (p ∷ ls) rs ι = incl′-++ ls rs (ι ,ₛ var p)

pos-++ : ∀ ls rs i → elem i ls ≡ true → pos (ls ++ rs) i ≡ pos ls i
pos-++ (q ∷ ls) rs i m with i ==ℕ q
... | true  = refl
... | false = cong suc (pos-++ ls rs i m)

pos-< : ∀ ls i → elem i ls ≡ true → T (pos ls i <ℕ size ls)
pos-< (q ∷ ls) i m with i ==ℕ q
... | true  = tt
... | false = pos-< ls i m

pos-at : ∀ ls p rs → elem p ls ≡ false → pos (ls ++ p ∷ rs) p ≡ size ls
pos-at []       p rs _ rewrite ==-refl′ p = refl
pos-at (q ∷ ls) p rs m rewrite ∨-false-l (p ==ℕ q) m =
  cong suc (pos-at ls p rs (∨-false-r (p ==ℕ q) m))

------------------------------------------------------------------------
-- Dependency-respecting listings.

data DC (Γ : Ctx) : List Nat → Set where
  dc[]    : DC Γ []
  dc-snoc : ∀ {ls p B} → DC Γ ls → elem p ls ≡ false → lookup Γ p ≡ just B →
            All (λ i → elem i ls ≡ true) (fvTy B) → DC Γ (ls ++ p ∷ [])

-- a partial substitution typed at a type
pty[] : ∀ {Δ ρ Γ S A} → PSub Δ ρ Γ S → Γ ⊢ty A → All S (fvTy A) → Δ ⊢ty A [ ρ ]ty
pty[] ls (⋆-wf _) _ = ⋆-wf (fst ls)
pty[] ls (arr-wf {A} {t} {u} dt du) h =
  arr-wf (ptm[] ls dt (all-l (fvTm t) (all-r (fvTy A) h)))
         (ptm[] ls du (all-r (fvTm t) (all-r (fvTy A) h)))

------------------------------------------------------------------------
-- The construction.

module Build (Γ : Ctx) (wΓ : Γ ⊢ctx) (qs : List Nat) where
  ρ : Sub
  ρ = ren Γ qs

  record InvAt (ls : List Nat) (Δ : Ctx) (ι : Sub) : Set where
    field
      ctx   : Δ ⊢ctx
      size≡ : len Δ ≡ size ls
      rng   : ∀ {i} → elem i ls ≡ true → T (i <ℕ len Γ)
      lk    : ∀ {i A} → elem i ls ≡ true → lookup Γ i ≡ just A →
              lookup Δ (pos qs i) ≡ just (A [ ρ ]ty)
      inc   : Γ ⊢sub ι ∶ Δ

  Inv : List Nat → Set
  Inv ls = InvAt ls (supCtx′ Γ ρ ls ε) (incl′ ls ⟨⟩)

  psub-from : ∀ {ls Δ ι} → InvAt ls Δ ι → PSub Δ ρ Γ (λ i → elem i ls ≡ true)
  psub-from {ls} {Δ} I = ctx , λ {i} {A} eq m →
    subst (λ t → Δ ⊢tm t ∶ A [ ρ ]ty)
      (sym (D.lookup-renS (len Γ) (pos qs) i (lookup-< Γ i eq)))
      (var-wf ctx (lk m eq))
    where open InvAt I

  step : ∀ {ls p B} rs → qs ≡ ls ++ p ∷ rs → Inv ls → elem p ls ≡ false →
         lookup Γ p ≡ just B → All (λ i → elem i ls ≡ true) (fvTy B) →
         Inv (ls ++ p ∷ [])
  step {ls} {p} {B} rs eqs I fresh eqB hB =
    subst₂′ (InvAt (ls ++ p ∷ []))
      (sym (trans (supCtx′-++ Γ ρ ls (p ∷ []) ε) (supCtx′-one Γ ρ p Δ eqB)))
      (sym (incl′-++ ls (p ∷ []) ⟨⟩))
      new
    where
    open InvAt I
    Δ = supCtx′ Γ ρ ls ε
    ι = incl′ ls ⟨⟩
    X = B [ ρ ]ty

    posq : ∀ {i} → elem i ls ≡ true → pos qs i ≡ pos ls i
    posq {i} m = trans (cong (λ l → pos l i) eqs) (pos-++ ls (p ∷ rs) i m)

    posp : pos qs p ≡ len Δ
    posp = trans (cong (λ l → pos l p) eqs) (trans (pos-at ls p rs fresh) (sym size≡))

    good : ∀ {i} → elem i ls ≡ true → RoundTrip.Good ρ ι i
    good {i} m rewrite D.lookup-renS (len Γ) (pos qs) i (rng m) | posq m = incl-pos ls i m

    new : InvAt (ls ++ p ∷ []) (Δ ▸ X) (ι ,ₛ var p)
    new = record
      { ctx   = ▸-wf ctx (pty[] (psub-from I) (D.lookup-wf wΓ eqB) hB)
      ; size≡ = trans (cong suc size≡) (sym (size-snoc ls p))
      ; rng   = λ {i} m → rng′ i (elem-snoc i ls p m)
      ; lk    = λ {i} m eq → lk′ i (elem-snoc i ls p m) eq
      ; inc   = ,-wf inc
                  (subst (Γ ⊢tm var p ∶_) (sym (RoundTrip.rt-ty ρ ι B (all-map good hB)))
                         (var-wf wΓ eqB))
      }
      where
      rng′ : ∀ i → (elem i ls ≡ true) ⊎ (i ≡ p) → T (i <ℕ len Γ)
      rng′ i (inj₁ m)    = rng m
      rng′ i (inj₂ refl) = lookup-< Γ p eqB

      lk′ : ∀ i {A} → (elem i ls ≡ true) ⊎ (i ≡ p) → lookup Γ i ≡ just A →
            lookup (Δ ▸ X) (pos qs i) ≡ just (A [ ρ ]ty)
      lk′ i (inj₁ m) eq =
        trans (lookup-old Δ X (pos qs i)
                 (subst (λ k → T (pos qs i <ℕ k)) (sym size≡)
                   (subst (λ k → T (k <ℕ size ls)) (sym (posq m)) (pos-< ls i m))))
              (lk m eq)
      lk′ i (inj₂ refl) eq rewrite posp | just-inj (trans (sym eq) eqB) = lookup-top Δ X

  build : ∀ {ls} → DC Γ ls → ∀ rs → qs ≡ ls ++ rs → Inv ls
  build dc[] rs _ = record
    { ctx = ε-wf ; size≡ = refl ; rng = λ () ; lk = λ () ; inc = ⟨⟩-wf wΓ }
  build (dc-snoc {ls} {p} d fresh eqB hB) rs eqs =
    step rs e′ (build d (p ∷ rs) e′) fresh eqB hB
    where e′ = trans eqs (++-assoc′ ls (p ∷ []) rs)

  module _ (d : DC Γ qs) where
    private
      I : Inv qs
      I = build d [] (sym (++-[]′ qs))
      open InvAt I

    supCtx-wf : supCtx Γ qs ⊢ctx
    supCtx-wf = ctx

    supCtx-lk : ∀ {i A} → elem i qs ≡ true → lookup Γ i ≡ just A →
                lookup (supCtx Γ qs) (pos qs i) ≡ just (A [ ρ ]ty)
    supCtx-lk = lk

    ren-psub : PSub (supCtx Γ qs) ρ Γ (λ i → T (i <ℕ len Γ) × (elem i qs ≡ true))
    ren-psub = ctx , λ eq h → snd (psub-from I) eq (snd h)

    incl-wf : Γ ⊢sub incl qs ∶ supCtx Γ qs
    incl-wf = inc
