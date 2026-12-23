------------------------------------------------------------------------
-- How the variables of a pasting context sit relative to ∂⁻ᵢ and ∂⁺ᵢ
-- (S19, input to Lemma L, notes/surface-conservativity.md §5.5,
-- Lemma 5.3 facts (P1)–(P3)).
--
-- For Γ ⊢ps z ∶ C and every i:
--
--   cover : every variable of dimension < i is in ∂⁻ᵢΓ (srcVars i Γ),
--           and every variable v of dimension i is in ∂⁻ᵢΓ or is the
--           target of an arrow variable α : f →_B v of Γ.
--   wit   : if i < dim Γ, some variable of dimension i is in ∂⁺ᵢΓ and
--           not in ∂⁻ᵢΓ; so ∂⁻ᵢΓ ≠ ∂⁺ᵢΓ as sets (not stated separately).
--   dimv-≤ : every variable of Γ has dimension ≤ dimCtx Γ (any Γ).
--
-- Together with PsFacts.ArrOrd (the source f of α precedes v) the first
-- gives the stack induction of Lemma 5.3 without describing the stacks.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature

module CaTTExp.Strict.PsCover (𝕊 : Signature) where

open Signature 𝕊
open import CaTTExp.Pasting 𝕊
open import CaTTExp.Strict.PsFacts 𝕊

------------------------------------------------------------------------
-- Small facts.

private
  ∨-l : ∀ {a b} → a ≡ true → (a ∨ b) ≡ true
  ∨-l {true} _ = refl

  ∨-r : ∀ a {b} → b ≡ true → (a ∨ b) ≡ true
  ∨-r true  _ = refl
  ∨-r false p = p

  ∨-ff : ∀ {a b} → a ≡ false → b ≡ false → (a ∨ b) ≡ false
  ∨-ff refl refl = refl

  elem-++l : ∀ v xs ys → elem v xs ≡ true → elem v (xs ++ ys) ≡ true
  elem-++l v (x ∷ xs) ys p with v ==ℕ x
  ... | true  = refl
  ... | false = elem-++l v xs ys p

  elem-++r : ∀ v xs ys → elem v ys ≡ true → elem v (xs ++ ys) ≡ true
  elem-++r v []       ys p = p
  elem-++r v (x ∷ xs) ys p = ∨-r (v ==ℕ x) (elem-++r v xs ys p)

  elem-snoc-new : ∀ v xs → elem v (snoc xs v) ≡ true
  elem-snoc-new v xs = elem-++r v xs (v ∷ []) (∨-l (==-refl v))

  elem-snoc-old : ∀ v xs y → elem v xs ≡ true → elem v (snoc xs y) ≡ true
  elem-snoc-old v xs y p = elem-++l v xs (y ∷ []) p

  elem-snoc-false : ∀ v xs y → elem v xs ≡ false → (v ==ℕ y) ≡ false → elem v (snoc xs y) ≡ false
  elem-snoc-false v []       y _ q = ∨-ff q refl
  elem-snoc-false v (x ∷ xs) y p q with v ==ℕ x
  elem-snoc-false v (x ∷ xs) y () q | true
  ... | false = elem-snoc-false v xs y p q

  -- i ≤ a, as booleans
  le-true : ∀ i a → T (i <ℕ suc a) → (i <ℕ suc a) ≡ true
  le-true i a p = T→≡ p

  lt-false : ∀ a i → T (a <ℕ i) → (i <ℕ suc a) ≡ false
  lt-false zero    (suc zero)    _ = refl
  lt-false zero    (suc (suc i)) _ = refl
  lt-false (suc a) (suc i)       p = lt-false a i p

  lt-false′ : ∀ a i → T (a <ℕ i) → (i <ℕ a) ≡ false
  lt-false′ zero    (suc i) _ = refl
  lt-false′ (suc a) (suc i) p = lt-false′ a i p

  not-lt : ∀ i a → (i <ℕ a) ≡ false → (a ==ℕ i) ≡ false → T (a <ℕ i)
  not-lt zero    zero    _ ()
  not-lt (suc i) zero    _ _ = tt
  not-lt zero    (suc a) () _
  not-lt (suc i) (suc a) p q = not-lt i a p q

  -- three cases for a variable of an extended pasting context
  three : ∀ v n → T (v <ℕ suc (suc n)) → T (v <ℕ n) ⊎′ ((v ≡ n) ⊎′ (v ≡ suc n))
  three zero    zero    _ = inr′ (inl′ refl)
  three zero    (suc n) _ = inl′ tt
  three (suc zero) zero _ = inr′ (inr′ refl)
  three (suc (suc v)) zero ()
  three (suc v) (suc n) p with three v n p
  ... | inl′ q        = inl′ q
  ... | inr′ (inl′ q) = inr′ (inl′ (cong suc q))
  ... | inr′ (inr′ q) = inr′ (inr′ (cong suc q))

  max-sucl : ∀ a b → T (a <ℕ suc (max a b))
  max-sucl zero    b       = tt
  max-sucl (suc a) zero    = n<suc a
  max-sucl (suc a) (suc b) = max-sucl a b

  max-sucr : ∀ a b → T (b <ℕ suc (max a b))
  max-sucr zero    b       = n<suc b
  max-sucr (suc a) zero    = tt
  max-sucr (suc a) (suc b) = max-sucr a b

  ≤-trans′ : ∀ a b c → T (a <ℕ suc b) → T (b <ℕ suc c) → T (a <ℕ suc c)
  ≤-trans′ zero    b       c       _ _ = tt
  ≤-trans′ (suc a) (suc b) (suc c) p q = ≤-trans′ a b c p q

  ≤-<-trans′ : ∀ a b c → T (a <ℕ suc b) → T (b <ℕ c) → T (a <ℕ c)
  ≤-<-trans′ zero    b       (suc c) _ _ = tt
  ≤-<-trans′ (suc a) (suc b) (suc c) p q = ≤-<-trans′ a b c p q

  -- i < max (suc a) (max a c) and a < i give i < c
  max-drop : ∀ i a c → T (i <ℕ max (suc a) (max a c)) → T (a <ℕ i) → T (i <ℕ c)
  max-drop i zero    zero    p q = ⊥-elim (no-01 i p q)
    where
    no-01 : ∀ i → T (i <ℕ 1) → T (0 <ℕ i) → ⊥
    no-01 zero    _ ()
    no-01 (suc i) () _
  max-drop i zero    (suc c) p q = p′ i c p q
    where
    p′ : ∀ i c → T (i <ℕ max 1 (suc c)) → T (0 <ℕ i) → T (i <ℕ suc c)
    p′ (suc i) zero    () _
    p′ (suc i) (suc c) p _ = p
  max-drop (suc i) (suc a) zero p q = ⊥-elim (<-irrefl i (≤-<-trans′ i a i (go a i p) q))
    where
    go : ∀ a i → T (suc i <ℕ max (suc (suc a)) (suc a)) → T (i <ℕ suc a)
    go zero    zero    _ = tt
    go zero    (suc i) ()
    go (suc a) zero    _ = tt
    go (suc a) (suc i) p = go a i p
  max-drop (suc i) (suc a) (suc c) p q = max-drop i a c p q

  dimv-new-y : ∀ Γ A B → dimv (Γ ▸ A ▸ B) (len Γ) ≡ dim A
  dimv-new-y Γ A B = cong dimM (trans (lookup-wk (Γ ▸ A) B (len Γ) (n<suc (len Γ))) (lookup-top Γ A))

  dimv-new-f : ∀ Γ A B → dimv (Γ ▸ A ▸ B) (suc (len Γ)) ≡ dim B
  dimv-new-f Γ A B = cong dimM (lookup-top (Γ ▸ A) B)

  srcS : ∀ i Γ A B → (i <ℕ suc (dim A)) ≡ true → srcVars i (Γ ▸ A ▸ B) ≡ srcVars i Γ
  srcS i Γ A B p rewrite p = refl

  srcN : ∀ i Γ A B → (i <ℕ suc (dim A)) ≡ false →
         srcVars i (Γ ▸ A ▸ B) ≡ snoc (snoc (srcVars i Γ) (len Γ)) (suc (len Γ))
  srcN i Γ A B p rewrite p = refl

  tgtS : ∀ i Γ A B → (i <ℕ dim A) ≡ true → tgtVars i (Γ ▸ A ▸ B) ≡ tgtVars i Γ
  tgtS i Γ A B p rewrite p = refl

  tgtW : ∀ i Γ A B → (i <ℕ dim A) ≡ false → (dim A ==ℕ i) ≡ true →
         tgtVars i (Γ ▸ A ▸ B) ≡ snoc (dropLastᴸ (tgtVars i Γ)) (len Γ)
  tgtW i Γ A B p q rewrite p | q = refl

  tgtN : ∀ i Γ A B → (i <ℕ dim A) ≡ false → (dim A ==ℕ i) ≡ false →
         tgtVars i (Γ ▸ A ▸ B) ≡ snoc (snoc (tgtVars i Γ) (len Γ)) (suc (len Γ))
  tgtN i Γ A B p q rewrite p | q = refl

-- every variable's dimension is at most the context's
dimv-≤ : ∀ Γ v → T (v <ℕ len Γ) → T (dimv Γ v <ℕ suc (dimCtx Γ))
dimv-≤ (Γ ▸ B) v p with v ==ℕ len Γ in e
... | true  = max-sucl (dim B) (dimCtx Γ)
... | false = ≤-trans′ (dimv Γ v) (dimCtx Γ) (max (dim B) (dimCtx Γ))
                (dimv-≤ Γ v (<suc-≢ v (len Γ) p e)) (max-sucr (dim B) (dimCtx Γ))

------------------------------------------------------------------------
-- Cover.

Tgt : Ctx → Nat → Set
Tgt Γ v = Σ Nat λ α → Σ Ty λ B → Σ Nat λ f → lookup Γ α ≡ just (arr B (var f) (var v))

record Cover (i : Nat) (Γ : Ctx) : Set where
  field
    low : ∀ v → T (v <ℕ len Γ) → T (dimv Γ v <ℕ i) → elem v (srcVars i Γ) ≡ true
    mid : ∀ v → T (v <ℕ len Γ) → dimv Γ v ≡ i → (elem v (srcVars i Γ) ≡ true) ⊎′ Tgt Γ v

cover : ∀ {Γ z C} → Γ ⊢ps z ∶ C → ∀ i → Cover i Γ
cover pss i = record { low = low ; mid = mid }
  where
  low : ∀ v → T (v <ℕ 1) → T (dimv (ε ▸ ⋆) v <ℕ i) → elem v (srcVars i (ε ▸ ⋆)) ≡ true
  low zero _ _ = refl
  low (suc v) () _
  mid : ∀ v → T (v <ℕ 1) → dimv (ε ▸ ⋆) v ≡ i → (elem v (srcVars i (ε ▸ ⋆)) ≡ true) ⊎′ Tgt (ε ▸ ⋆) v
  mid zero _ _ = inl′ refl
  mid (suc v) () _
cover (psd d) i = cover d i
cover (pse {Γ} {x} {A} d) i = record { low = low ; mid = mid }
  where
  n  = len Γ
  B  = arr A (var x) (var n)
  Γ′ = Γ ▸ A ▸ B
  open Cover (cover d i) renaming (low to low₀; mid to mid₀)

  lift : ∀ {v} → elem v (srcVars i Γ) ≡ true → elem v (srcVars i Γ′) ≡ true
  lift {v} m = go (i <ℕ suc (dim A)) refl
    where
    go : ∀ b → (i <ℕ suc (dim A)) ≡ b → elem v (srcVars i Γ′) ≡ true
    go true  e = trans (cong (elem v) (srcS i Γ A B e)) m
    go false e = trans (cong (elem v) (srcN i Γ A B e))
                       (elem-snoc-old v (snoc (srcVars i Γ) n) (suc n) (elem-snoc-old v (srcVars i Γ) n m))

  newY : (i <ℕ suc (dim A)) ≡ false → elem n (srcVars i Γ′) ≡ true
  newY e = trans (cong (elem n) (srcN i Γ A B e))
                 (elem-snoc-old n (snoc (srcVars i Γ) n) (suc n) (elem-snoc-new n (srcVars i Γ)))

  newF : (i <ℕ suc (dim A)) ≡ false → elem (suc n) (srcVars i Γ′) ≡ true
  newF e = trans (cong (elem (suc n)) (srcN i Γ A B e)) (elem-snoc-new (suc n) (snoc (srcVars i Γ) n))

  low : ∀ v → T (v <ℕ len Γ′) → T (dimv Γ′ v <ℕ i) → elem v (srcVars i Γ′) ≡ true
  low v lv dv with three v n lv
  ... | inl′ q = lift (low₀ v q (subst (λ k → T (k <ℕ i)) (dimv-wk₂ Γ A B v q) dv))
  ... | inr′ (inl′ refl) =
    newY (lt-false (dim A) i (subst (λ k → T (k <ℕ i)) (dimv-new-y Γ A B) dv))
  ... | inr′ (inr′ refl) =
    newF (lt-false (dim A) i (<-trans (dim A) (suc (dim A)) i (n<suc (dim A))
           (subst (λ k → T (k <ℕ i)) (dimv-new-f Γ A B) dv)))

  mid : ∀ v → T (v <ℕ len Γ′) → dimv Γ′ v ≡ i → (elem v (srcVars i Γ′) ≡ true) ⊎′ Tgt Γ′ v
  mid v lv dv with three v n lv
  ... | inl′ q with mid₀ v q (trans (sym (dimv-wk₂ Γ A B v q)) dv)
  ...   | inl′ m = inl′ (lift m)
  ...   | inr′ (α , B′ , f , eq) =
    inr′ (α , B′ , f , trans (lookup-wk₂ Γ A B α (lookup-< Γ α eq)) eq)
  mid v lv dv | inr′ (inl′ refl) =
    inr′ (suc n , A , x , lookup-top (Γ ▸ A) B)
  mid v lv dv | inr′ (inr′ refl) =
    inl′ (newF (lt-false (dim A) i
      (subst (λ k → T (dim A <ℕ k)) (trans (sym (dimv-new-f Γ A B)) dv) (n<suc (dim A)))))

------------------------------------------------------------------------
-- A witness that ∂⁻ᵢ ≠ ∂⁺ᵢ.

record Wit (i : Nat) (Γ : Ctx) : Set where
  field
    w    : Nat
    lw   : T (w <ℕ len Γ)
    dw   : dimv Γ w ≡ i
    inT  : elem w (tgtVars i Γ) ≡ true
    notS : elem w (srcVars i Γ) ≡ false

wit : ∀ {Γ z C} → Γ ⊢ps z ∶ C → ∀ i → T (i <ℕ dimCtx Γ) → Wit i Γ
wit pss i ()
wit (psd d) i p = wit d i p
wit (pse {Γ} {x} {A} d) i p with i <ℕ dim A in e₁
... | true = record
  { w    = W.w
  ; lw   = <-suc W.w (suc n) (<-suc W.w n W.lw)
  ; dw   = trans (dimv-wk₂ Γ A B W.w W.lw) W.dw
  ; inT  = trans (cong (elem W.w) (tgtS i Γ A B e₁)) W.inT
  ; notS = trans (cong (elem W.w) (srcS i Γ A B (T→≡ (<-suc i (dim A) (≡→T e₁))))) W.notS
  }
  where
  n = len Γ
  B = arr A (var x) (var n)
  aΓ : T (dim A <ℕ suc (dimCtx Γ))
  aΓ = subst (λ k → T (k <ℕ suc (dimCtx Γ))) (cong dimM (dang (ps-facts d)))
         (dimv-≤ Γ x (lookup-< Γ x (dang (ps-facts d))))
  iΓ : T (i <ℕ dimCtx Γ)
  iΓ = ≤-trans′ (suc i) (dim A) (dimCtx Γ) (≡→T e₁) aΓ
  module W = Wit (wit d i iΓ)
... | false with dim A ==ℕ i in e₂
...   | true = record
  { w    = n
  ; lw   = <-suc n (suc n) (n<suc n)
  ; dw   = trans (dimv-new-y Γ A B) (==→≡ (dim A) i e₂)
  ; inT  = trans (cong (elem n) (tgtW i Γ A B e₁ e₂)) (elem-snoc-new n (dropLastᴸ (tgtVars i Γ)))
  ; notS = trans (cong (elem n) (srcS i Γ A B (subst (λ k → (k <ℕ suc (dim A)) ≡ true) (==→≡ (dim A) i e₂)
                                                   (T→≡ (n<suc (dim A))))))
                 (Below-elem n (srcVars i Γ) (src-below i Γ))
  }
  where
  n = len Γ
  B = arr A (var x) (var n)
...   | false = record
  { w    = W.w
  ; lw   = <-suc W.w (suc n) (<-suc W.w n W.lw)
  ; dw   = trans (dimv-wk₂ Γ A B W.w W.lw) W.dw
  ; inT  = trans (cong (elem W.w) (tgtN i Γ A B e₁ e₂))
                 (elem-snoc-old W.w (snoc (tgtVars i Γ) n) (suc n) (elem-snoc-old W.w (tgtVars i Γ) n W.inT))
  ; notS = trans (cong (elem W.w) (srcN i Γ A B (lt-false (dim A) i ai)))
                 (elem-snoc-false W.w (snoc (srcVars i Γ) n) (suc n)
                   (elem-snoc-false W.w (srcVars i Γ) n W.notS (<→≢ W.w n W.lw))
                   (<→≢ W.w (suc n) (<-suc W.w n W.lw)))
  }
  where
  n = len Γ
  B = arr A (var x) (var n)
  ai : T (dim A <ℕ i)
  ai = not-lt i (dim A) e₁ e₂
  module W = Wit (wit d i (max-drop i (dim A) (dimCtx Γ) p ai))
