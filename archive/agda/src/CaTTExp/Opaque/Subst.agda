------------------------------------------------------------------------
-- Admissibility of substitution for CaTT with heads
-- (CaTTExp.Opaque.Typing), for every pasting predicate, side condition
-- and interface list, given two hypotheses:
--
--  * WFI: each interface type Bⱼ is scoped in its context Δⱼ (a head
--    is closed except for its arguments), and
--  * MarkSub: the mark judgment is stable under well-typed
--    substitution (as `RS.MarkSub` of CaTTExp.Binder.Subst, which
--    CaTTExp.Gray.MarksBGKernel proves for the kernel's mark judgment on
--    binder syntax).
--
-- The proof follows CaTTExp.Subst; the head case is the coh case.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Opaque.Syntax as S

module CaTTExp.Opaque.Subst
  (Mark : Set)
  (ps   : S.Ctx Mark → Bool)
  (side : S.Ctx Mark → S.Ty Mark → S.Tm Mark → S.Tm Mark → Bool)
  (mark : S.Ctx Mark → Mark → S.Tm Mark → Bool)
  (I    : List (S.Ctx Mark × S.Ty Mark))
  where

open S Mark
open import CaTTExp.Opaque.Typing Mark ps side mark I

------------------------------------------------------------------------
-- Arithmetic on the builtin comparisons.

<-suc : ∀ i n → T (i <ℕ n) → T (i <ℕ suc n)
<-suc zero    (suc n) _ = tt
<-suc (suc i) (suc n) p = <-suc i n p

<→≢ : ∀ i n → T (i <ℕ n) → (i ==ℕ n) ≡ false
<→≢ zero    (suc n) _ = refl
<→≢ (suc i) (suc n) p = <→≢ i n p

<suc-≢ : ∀ i n → T (i <ℕ suc n) → (i ==ℕ n) ≡ false → T (i <ℕ n)
<suc-≢ zero    zero    _ ()
<suc-≢ zero    (suc n) _ _ = tt
<suc-≢ (suc i) zero    p _ = ⊥-elim (no-<0 i p)
  where
  no-<0 : ∀ i → T (i <ℕ zero) → ⊥
  no-<0 _ ()
<suc-≢ (suc i) (suc n) p q = <suc-≢ i n p q

==→<suc : ∀ i n → (i ==ℕ n) ≡ true → T (i <ℕ suc n)
==→<suc zero    zero    _ = tt
==→<suc (suc i) (suc n) p = ==→<suc i n p
==→<suc zero    (suc n) ()
==→<suc (suc i) zero    ()

just-inj : ∀ {a} {A : Set a} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

-- `all` is monotone.
all-map : ∀ {A : Set} {p q : A → Bool} (f : ∀ x → T (p x) → T (q x)) xs →
          T (all p xs) → T (all q xs)
all-map f []       _ = tt
all-map {p = p} {q} f (x ∷ xs) h with p x in e
... | true  = ∧-intro (f x (subst T (sym e) tt)) (all-map f xs h)
  where
  ∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-intro {true} _ q = q

------------------------------------------------------------------------
-- Scoping.

mutual
  ScTy : Nat → Ty → Set
  ScTy n ⋆           = ⊤
  ScTy n (arr A t u) = ScTy n A × ScTm n t × ScTm n u

  ScTm : Nat → Tm → Set
  ScTm n (var i)     = T (i <ℕ n)
  ScTm n (coh _ _ σ) = ScSub n σ
  ScTm n (hd _ σ)    = ScSub n σ

  ScSub : Nat → Sub → Set
  ScSub n ⟨⟩       = ⊤
  ScSub n (σ ,ₛ t) = ScSub n σ × ScTm n t

mutual
  scTy-suc : ∀ {n} A → ScTy n A → ScTy (suc n) A
  scTy-suc ⋆           _           = tt
  scTy-suc (arr A t u) (a , p , q) = scTy-suc A a , scTm-suc t p , scTm-suc u q

  scTm-suc : ∀ {n} t → ScTm n t → ScTm (suc n) t
  scTm-suc {n} (var i) p = <-suc i n p
  scTm-suc (coh _ _ σ) p = scSub-suc σ p
  scTm-suc (hd _ σ)    p = scSub-suc σ p

  scSub-suc : ∀ {n} σ → ScSub n σ → ScSub (suc n) σ
  scSub-suc ⟨⟩       _       = tt
  scSub-suc (σ ,ₛ t) (p , q) = scSub-suc σ p , scTm-suc t q

------------------------------------------------------------------------
-- Substitution lemmas on raw syntax.

lenₛ-∘ : ∀ τ σ → lenₛ (τ ∘ σ) ≡ lenₛ τ
lenₛ-∘ ⟨⟩       σ = refl
lenₛ-∘ (τ ,ₛ t) σ = cong suc (lenₛ-∘ τ σ)

lookupₛ-∘ : ∀ τ σ i → T (i <ℕ lenₛ τ) → lookupₛ (τ ∘ σ) i ≡ lookupₛ τ i [ σ ]tm
lookupₛ-∘ (τ ,ₛ t) σ i p rewrite lenₛ-∘ τ σ with i ==ℕ lenₛ τ in eq
... | true  = refl
... | false = lookupₛ-∘ τ σ i (<suc-≢ i (lenₛ τ) p eq)

mutual
  ext-ty : ∀ A σ s → ScTy (lenₛ σ) A → A [ σ ,ₛ s ]ty ≡ A [ σ ]ty
  ext-ty ⋆           σ s _           = refl
  ext-ty (arr A t u) σ s (a , p , q) =
    cong₂ (λ X (Y : Tm × Tm) → arr X (fst Y) (snd Y))
      (ext-ty A σ s a) (cong₂ _,_ (ext-tm t σ s p) (ext-tm u σ s q))

  ext-tm : ∀ t σ s → ScTm (lenₛ σ) t → t [ σ ,ₛ s ]tm ≡ t [ σ ]tm
  ext-tm (var i)     σ s p rewrite <→≢ i (lenₛ σ) p = refl
  ext-tm (coh Δ A τ) σ s p = cong (coh Δ A) (ext-sub τ σ s p)
  ext-tm (hd j τ)    σ s p = cong (hd j) (ext-sub τ σ s p)

  ext-sub : ∀ τ σ s → ScSub (lenₛ σ) τ → τ ∘ (σ ,ₛ s) ≡ τ ∘ σ
  ext-sub ⟨⟩       σ s _       = refl
  ext-sub (τ ,ₛ t) σ s (p , q) = cong₂ _,ₛ_ (ext-sub τ σ s p) (ext-tm t σ s q)

mutual
  assoc-ty : ∀ A τ σ → ScTy (lenₛ τ) A → A [ τ ]ty [ σ ]ty ≡ A [ τ ∘ σ ]ty
  assoc-ty ⋆           τ σ _           = refl
  assoc-ty (arr A t u) τ σ (a , p , q) =
    cong₂ (λ X (Y : Tm × Tm) → arr X (fst Y) (snd Y))
      (assoc-ty A τ σ a) (cong₂ _,_ (assoc-tm t τ σ p) (assoc-tm u τ σ q))

  assoc-tm : ∀ t τ σ → ScTm (lenₛ τ) t → t [ τ ]tm [ σ ]tm ≡ t [ τ ∘ σ ]tm
  assoc-tm (var i)     τ σ p = sym (lookupₛ-∘ τ σ i p)
  assoc-tm (coh Δ A ρ) τ σ p = cong (coh Δ A) (assoc-sub ρ τ σ p)
  assoc-tm (hd j ρ)    τ σ p = cong (hd j) (assoc-sub ρ τ σ p)

  assoc-sub : ∀ ρ τ σ → ScSub (lenₛ τ) ρ → (ρ ∘ τ) ∘ σ ≡ ρ ∘ (τ ∘ σ)
  assoc-sub ⟨⟩       τ σ _       = refl
  assoc-sub (ρ ,ₛ t) τ σ (p , q) = cong₂ _,ₛ_ (assoc-sub ρ τ σ p) (assoc-tm t τ σ q)

mutual
  sc-ty[] : ∀ {n} A σ → ScTy (lenₛ σ) A → ScSub n σ → ScTy n (A [ σ ]ty)
  sc-ty[] ⋆           σ _           _ = tt
  sc-ty[] (arr A t u) σ (a , p , q) s = sc-ty[] A σ a s , sc-tm[] t σ p s , sc-tm[] u σ q s

  sc-tm[] : ∀ {n} t σ → ScTm (lenₛ σ) t → ScSub n σ → ScTm n (t [ σ ]tm)
  sc-tm[] (var i)     σ p s = sc-lookup σ i p s
  sc-tm[] (coh Δ A ρ) σ p s = sc-∘ ρ σ p s
  sc-tm[] (hd j ρ)    σ p s = sc-∘ ρ σ p s

  sc-∘ : ∀ {n} ρ σ → ScSub (lenₛ σ) ρ → ScSub n σ → ScSub n (ρ ∘ σ)
  sc-∘ ⟨⟩       σ _       _ = tt
  sc-∘ (ρ ,ₛ t) σ (p , q) s = sc-∘ ρ σ p s , sc-tm[] t σ q s

  sc-lookup : ∀ {n} σ i → T (i <ℕ lenₛ σ) → ScSub n σ → ScTm n (lookupₛ σ i)
  sc-lookup (σ ,ₛ t) i p (s , q) with i ==ℕ lenₛ σ in eq
  ... | true  = q
  ... | false = sc-lookup σ i (<suc-≢ i (lenₛ σ) p eq) s

------------------------------------------------------------------------
-- The hypotheses.

-- A context is scoped: each entry's type mentions earlier entries only.
ScCtx : Ctx → Set
ScCtx ε            = ⊤
ScCtx (Γ ▸[ _ ] A) = ScCtx Γ × ScTy (len Γ) A

-- Interfaces are scoped: a head is closed except for its arguments.
WFI : Set
WFI = ∀ j Δ B → lookupI I j ≡ just (Δ , B) → ScCtx Δ × ScTy (len Δ) B

-- Marks are stable under well-typed substitution.
MarkSub : Set
MarkSub = ∀ {Γ Δ t A σ m} → Γ ⊢tm t ∶ A → T (mark Γ m t) → Δ ⊢sub σ ∶ Γ →
          T (mark Δ m (t [ σ ]tm))

module _ (wfi : WFI) where

  mutual
    ctx-lookup : ∀ {Γ i A} → Γ ⊢ctx → lookup Γ i ≡ just A → T (i <ℕ len Γ) × ScTy (len Γ) A
    ctx-lookup {Γ ▸[ ms ] B} {i} (▸-wf w b) eq with i ==ℕ len Γ in e
    ... | true  = ==→<suc i (len Γ) e
                , subst (ScTy (suc (len Γ))) (just-inj eq) (scTy-suc B (ty-sc b))
    ... | false = let (p , a) = ctx-lookup w eq in <-suc i (len Γ) p , scTy-suc _ a

    ty-sc : ∀ {Γ A} → Γ ⊢ty A → ScTy (len Γ) A
    ty-sc (⋆-wf _)     = tt
    ty-sc (arr-wf d e) = tm-ty-sc d , tm-sc d , tm-sc e

    tm-sc : ∀ {Γ t A} → Γ ⊢tm t ∶ A → ScTm (len Γ) t
    tm-sc (var-wf w eq)            = fst (ctx-lookup w eq)
    tm-sc (coh-wf _ _ _ _ _ _ s)   = fst (sub-sc s)
    tm-sc (hd-wf _ s)              = fst (sub-sc s)

    tm-ty-sc : ∀ {Γ t A} → Γ ⊢tm t ∶ A → ScTy (len Γ) A
    tm-ty-sc (var-wf w eq) = snd (ctx-lookup w eq)
    tm-ty-sc (coh-wf {A = A} {t} {u} {σ} _ _ _ _ a _ s) =
      let (sσ , l) = sub-sc s in
      sc-ty[] (arr A t u) σ (subst (λ n → ScTy n (arr A t u)) (sym l) (ty-sc a)) sσ
    tm-ty-sc (hd-wf {j} {Δ} {B} {σ} eq s) =
      let (sσ , l) = sub-sc s in
      sc-ty[] B σ (subst (λ n → ScTy n B) (sym l) (snd (wfi j Δ B eq))) sσ

    sub-sc : ∀ {Γ σ Δ} → Γ ⊢sub σ ∶ Δ → ScSub (len Γ) σ × (lenₛ σ ≡ len Δ)
    sub-sc (⟨⟩-wf _)    = tt , refl
    sub-sc (,-wf s d _) = let (p , l) = sub-sc s in (p , tm-sc d) , cong suc l

  ctx-sc : ∀ {Γ} → Γ ⊢ctx → ScCtx Γ
  ctx-sc ε-wf       = tt
  ctx-sc (▸-wf w a) = ctx-sc w , ty-sc a

  sub-ctx : ∀ {Γ σ Δ} → Γ ⊢sub σ ∶ Δ → Γ ⊢ctx
  sub-ctx (⟨⟩-wf w)    = w
  sub-ctx (,-wf s _ _) = sub-ctx s

  lookup-sub : ∀ {Γ Δ σ i A} → Γ ⊢ctx → lookup Γ i ≡ just A →
               Δ ⊢sub σ ∶ Γ → Δ ⊢tm lookupₛ σ i ∶ A [ σ ]ty
  lookup-sub {Γ ▸[ ms ] B} {Δ} {σ ,ₛ s} {i} {A} (▸-wf w b) eq (,-wf sd d _)
    with sub-sc sd
  ... | (_ , l) with i ==ℕ len Γ in e
  ...   | true  rewrite l | e =
          subst (λ X → Δ ⊢tm s ∶ X [ σ ,ₛ s ]ty) (just-inj eq)
            (subst (Δ ⊢tm s ∶_)
              (sym (ext-ty B σ s (subst (λ n → ScTy n B) (sym l) (ty-sc b)))) d)
  ...   | false rewrite l | e =
          subst (Δ ⊢tm lookupₛ σ i ∶_)
            (sym (ext-ty A σ s (subst (λ n → ScTy n A) (sym l) (snd (ctx-lookup w eq)))))
            (lookup-sub w eq sd)

  module _ (markSub : MarkSub) where

    mutual
      tm[] : ∀ {Γ Δ t A σ} → Γ ⊢tm t ∶ A → Δ ⊢sub σ ∶ Γ → Δ ⊢tm t [ σ ]tm ∶ A [ σ ]ty
      tm[] (var-wf w eq) s = lookup-sub w eq s
      tm[] {Δ = Δ} {σ = σ} (coh-wf {Δ = Θ} {A} {t} {u} {τ} p h₁ h₂ w a ok sτ) s =
        subst (Δ ⊢tm coh Θ (arr A t u) (τ ∘ σ) ∶_)
          (sym (assoc-ty (arr A t u) τ σ
                 (subst (λ n → ScTy n (arr A t u)) (sym (snd (sub-sc sτ))) (ty-sc a))))
          (coh-wf p h₁ h₂ w a ok (sub∘ (ctx-sc w) sτ s))
      tm[] {Δ = Δ} {σ = σ} (hd-wf {j} {Θ} {B} {τ} eq sτ) s =
        subst (Δ ⊢tm hd j (τ ∘ σ) ∶_)
          (sym (assoc-ty B τ σ
                 (subst (λ n → ScTy n B) (sym (snd (sub-sc sτ))) (snd (wfi j Θ B eq)))))
          (hd-wf eq (sub∘ (fst (wfi j Θ B eq)) sτ s))

      ty[] : ∀ {Γ Δ A σ} → Γ ⊢ty A → Δ ⊢sub σ ∶ Γ → Δ ⊢ty A [ σ ]ty
      ty[] (⋆-wf _)     s = ⋆-wf (sub-ctx s)
      ty[] (arr-wf d e) s = arr-wf (tm[] d s) (tm[] e s)

      -- Composition, for a scoped target context.
      sub∘ : ∀ {Θ Γ Δ τ σ} → ScCtx Θ → Γ ⊢sub τ ∶ Θ → Δ ⊢sub σ ∶ Γ → Δ ⊢sub τ ∘ σ ∶ Θ
      sub∘ _ (⟨⟩-wf _) s = ⟨⟩-wf (sub-ctx s)
      sub∘ {Θ ▸[ ms ] A} {Δ = Δ} {τ ,ₛ t} {σ} (w , a) (,-wf sτ d mk) s =
        ,-wf (sub∘ w sτ s)
          (subst (Δ ⊢tm t [ σ ]tm ∶_)
            (assoc-ty A τ σ (subst (λ n → ScTy n A) (sym (snd (sub-sc sτ))) a))
            (tm[] d s))
          (all-map (λ m h → markSub d h s) ms mk)
