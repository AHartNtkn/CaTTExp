------------------------------------------------------------------------
-- Scoping of a result type from its substitution stability.
--
-- If a result type rs Δ commutes with every locally closed
-- substitution of the parameters (whenever the side condition holds),
-- then it is scoped by every n that scopes Δ: substitute the identity
-- on the first n variables and closed junk beyond them, far enough to
-- cover rs Δ's variables. Δ is unchanged, so rs Δ is unchanged, and
-- the substituted type mentions only variables below n.
--
-- This gives the res-sc field of CaTTExp.Binder.Laws.BinderLaws from
-- res-stable, for any binder family.
------------------------------------------------------------------------
open import CaTTExp.Prelude

module CaTTExp.Binder.ScFromStable (K B : Set) where

open import CaTTExp.Binder.Syntax K B
open import CaTTExp.Binder.SyntaxLemmas K B

------------------------------------------------------------------------
-- The identity substitution on scoped syntax (as in
-- CaTTExp.Binder.Rename, which is parameterized by a signature).

mutual
  id-ty : ∀ n A → T (scTy? n A) → A [ fresh 0 n ]ty ≡ A
  id-ty n ⋆ _ = refl
  id-ty n (arr A t u) p =
    let (a , q) = T∧ {scTy? n A} p ; (b , c) = T∧ {scTm? n t} q in
    cong₂ (λ X (Y : Tm × Tm) → arr X (fst Y) (snd Y))
      (id-ty n A a) (cong₂ _,_ (id-tm n t b) (id-tm n u c))

  id-tm : ∀ n t → T (scTm? n t) → t [ fresh 0 n ]tm ≡ t
  id-tm n (var i) p =
    subst (λ τ → lookupₛ τ i ≡ var i) (⟨⟩++ (fresh 0 n)) (lookup-fresh ⟨⟩ 0 n i p)
  id-tm n (bvar d j) _ = refl
  id-tm n (coh Δ A τ) p = cong (coh Δ A) (id-sub n τ p)
  id-tm n (cst k) _ = refl
  id-tm n (bnd b y Δ τ) p =
    let (a , c) = T∧ {scTel? n Δ} p in cong₂ (bnd b y) (id-tel n Δ a) (id-sub n τ c)

  id-tel : ∀ n Δ → T (scTel? n Δ) → Δ [ fresh 0 n ]tel ≡ Δ
  id-tel n ε _ = refl
  id-tel n (Δ ▸[ ms ] A) p = let (a , b) = T∧ {scTel? n Δ} p in cong₂ (_▸[ ms ]_) (id-tel n Δ a) (id-ty n A b)

  id-sub : ∀ n τ → T (scSub? n τ) → τ ∘ fresh 0 n ≡ τ
  id-sub n ⟨⟩ _ = refl
  id-sub n (τ ,ₛ t) p = let (a , b) = T∧ {scSub? n τ} p in cong₂ _,ₛ_ (id-sub n τ a) (id-tm n t b)

  ⟨⟩++ : ∀ τ → ⟨⟩ ++ₛ τ ≡ τ
  ⟨⟩++ ⟨⟩ = refl
  ⟨⟩++ (τ ,ₛ t) = cong (_,ₛ t) (⟨⟩++ τ)

------------------------------------------------------------------------
-- Monotonicity of scoping, on both sides of a sum.

iterL : (P : Nat → Set) → (∀ {n} → P n → P (suc n)) → ∀ n k → P k → P (n + k)
iterL P f zero    k p = p
iterL P f (suc n) k p = f (iterL P f n k p)

iterR : (P : Nat → Set) → (∀ {n} → P n → P (suc n)) → ∀ n k → P n → P (n + k)
iterR P f n zero    p = subst P (sym (+-zero n)) p
iterR P f n (suc k) p = subst P (sym (+-suc n k)) (f (iterR P f n k p))

scTelR : ∀ Δ n k → T (scTel? n Δ) → T (scTel? (n + k) Δ)
scTelR Δ = iterR (λ m → T (scTel? m Δ)) (scTel-suc Δ)

ext-tel-++ : ∀ Δ σ τ → T (scTel? (lenₛ σ) Δ) → Δ [ σ ++ₛ τ ]tel ≡ Δ [ σ ]tel
ext-tel-++ Δ σ ⟨⟩       p = refl
ext-tel-++ Δ σ (τ ,ₛ t) p =
  trans (ext-tel Δ (σ ++ₛ τ) t
          (subst (λ n → T (scTel? n Δ)) (sym (lenₛ-++ σ τ)) (scTelR Δ (lenₛ σ) (lenₛ τ) p)))
        (ext-tel-++ Δ σ τ p)

------------------------------------------------------------------------
-- A bound on the variables.

mutual
  vbTy : Ty → Nat
  vbTy ⋆           = 0
  vbTy (arr A t u) = vbTy A + vbTm t + vbTm u

  vbTm : Tm → Nat
  vbTm (var i)       = suc i
  vbTm (bvar _ _)    = 0
  vbTm (coh _ _ τ)   = vbSub τ
  vbTm (cst _)       = 0
  vbTm (bnd _ _ Δ τ) = vbTel Δ + vbSub τ

  vbTel : Ctx → Nat
  vbTel ε             = 0
  vbTel (Δ ▸[ _ ] A) = vbTel Δ + vbTy A

  vbSub : Sub → Nat
  vbSub ⟨⟩       = 0
  vbSub (τ ,ₛ t) = vbSub τ + vbTm t

private
  tyL : ∀ A n k → T (scTy? k A) → T (scTy? (n + k) A)
  tyL A = iterL (λ m → T (scTy? m A)) (scTy-suc A)
  tyR : ∀ A n k → T (scTy? n A) → T (scTy? (n + k) A)
  tyR A = iterR (λ m → T (scTy? m A)) (scTy-suc A)
  tmL : ∀ t n k → T (scTm? k t) → T (scTm? (n + k) t)
  tmL t = iterL (λ m → T (scTm? m t)) (scTm-suc t)
  tmR : ∀ t n k → T (scTm? n t) → T (scTm? (n + k) t)
  tmR t = iterR (λ m → T (scTm? m t)) (scTm-suc t)
  telR : ∀ Δ n k → T (scTel? n Δ) → T (scTel? (n + k) Δ)
  telR = scTelR
  subL : ∀ τ n k → T (scSub? k τ) → T (scSub? (n + k) τ)
  subL τ = iterL (λ m → T (scSub? m τ)) (scSub-suc τ)
  subR : ∀ τ n k → T (scSub? n τ) → T (scSub? (n + k) τ)
  subR τ = iterR (λ m → T (scSub? m τ)) (scSub-suc τ)

mutual
  sc-vbTy : ∀ A → T (scTy? (vbTy A) A)
  sc-vbTy ⋆           = tt
  sc-vbTy (arr A t u) =
    ∧T (tyR A (vbTy A + vbTm t) (vbTm u) (tyR A (vbTy A) (vbTm t) (sc-vbTy A)))
       (∧T (tmR t (vbTy A + vbTm t) (vbTm u) (tmL t (vbTy A) (vbTm t) (sc-vbTm t)))
           (tmL u (vbTy A + vbTm t) (vbTm u) (sc-vbTm u)))

  sc-vbTm : ∀ t → T (scTm? (vbTm t) t)
  sc-vbTm (var i)       = <-self i
  sc-vbTm (bvar _ _)    = tt
  sc-vbTm (coh _ _ τ)   = sc-vbSub τ
  sc-vbTm (cst _)       = tt
  sc-vbTm (bnd _ _ Δ τ) = ∧T (telR Δ (vbTel Δ) (vbSub τ) (sc-vbTel Δ)) (subL τ (vbTel Δ) (vbSub τ) (sc-vbSub τ))

  sc-vbTel : ∀ Δ → T (scTel? (vbTel Δ) Δ)
  sc-vbTel ε             = tt
  sc-vbTel (Δ ▸[ _ ] A) = ∧T (telR Δ (vbTel Δ) (vbTy A) (sc-vbTel Δ)) (tyL A (vbTel Δ) (vbTy A) (sc-vbTy A))

  sc-vbSub : ∀ τ → T (scSub? (vbSub τ) τ)
  sc-vbSub ⟨⟩       = tt
  sc-vbSub (τ ,ₛ t) = ∧T (subR τ (vbSub τ) (vbTm t) (sc-vbSub τ)) (tmL t (vbSub τ) (vbTm t) (sc-vbTm t))

------------------------------------------------------------------------
-- Closed junk.

junks : Nat → Sub
junks zero    = ⟨⟩
junks (suc k) = junks k ,ₛ coh ε ⋆ ⟨⟩

lenₛ-junks : ∀ k → lenₛ (junks k) ≡ k
lenₛ-junks zero    = refl
lenₛ-junks (suc k) = cong suc (lenₛ-junks k)

lc-junks : ∀ k → LC (junks k)
lc-junks zero    = tt
lc-junks (suc k) = ∧T (lc-junks k) tt

sc-junks : ∀ n k → T (scSub? n (junks k))
sc-junks n zero    = tt
sc-junks n (suc k) = ∧T (sc-junks n k) tt

scSub-++ : ∀ n σ τ → T (scSub? n σ) → T (scSub? n τ) → T (scSub? n (σ ++ₛ τ))
scSub-++ n σ ⟨⟩       p _ = p
scSub-++ n σ (τ ,ₛ t) p q = let (a , b) = T∧ {scSub? n τ} q in ∧T (scSub-++ n σ τ p a) b

------------------------------------------------------------------------
-- The lemma.

sc-from-stable : (sd : Ctx → Bool) (rs : Ctx → Ty) →
                 (∀ Δ σ → LC σ → T (sd Δ) → rs (Δ [ σ ]tel) ≡ rs Δ [ σ ]ty) →
                 ∀ Δ n → T (sd Δ) → T (scTel? n Δ) → T (scTy? n (rs Δ))
sc-from-stable sd rs st Δ n q p =
  subst (λ A → T (scTy? n A)) eR (sc-ty[] R σ scR scσ)
  where
  R = rs Δ
  N = vbTy R
  σ = fresh 0 n ++ₛ junks N
  lenσ : lenₛ σ ≡ n + N
  lenσ = trans (lenₛ-++ (fresh 0 n) (junks N)) (cong₂ _+_ (lenₛ-fresh 0 n) (lenₛ-junks N))
  eΔ : Δ [ σ ]tel ≡ Δ
  eΔ = trans (ext-tel-++ Δ (fresh 0 n) (junks N) (subst (λ m → T (scTel? m Δ)) (sym (lenₛ-fresh 0 n)) p))
             (id-tel n Δ p)
  eR : R [ σ ]ty ≡ R
  eR = trans (sym (st Δ σ (lc-++ (fresh 0 n) (junks N) (lc-fresh 0 n) (lc-junks N)) q)) (cong rs eΔ)
  scR : T (scTy? (lenₛ σ) R)
  scR = subst (λ m → T (scTy? m R)) (sym lenσ) (tyL R n N (sc-vbTy R))
  scσ : T (scSub? n σ)
  scσ = scSub-++ n (fresh 0 n) (junks N) (sc-fresh 0 n) (sc-junks n N)
