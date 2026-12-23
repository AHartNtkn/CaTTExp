------------------------------------------------------------------------
-- Deciding equality of unfoldings in one term table, by ids.
--
-- dEqT f a b compares the unfoldings ⟦ a ⟧ and ⟦ b ⟧ of two term ids of
-- a table R (CaTTExp.Dag.Table): equal ids are equal at once, otherwise
-- the items are compared and the comparison recurses into the pairs of
-- different ids. On a hash-consed table, equal unfoldings have equal
-- ids, so a comparison that answers false follows one path of
-- differing ids. The answer is `nothing` when the fuel runs out or an
-- item is missing.
--
-- Correctness (dEqT-ok): when the table is decreasing, an answer
-- `just x`, true or false, is x ≡ (⟦ a ⟧ ==Tm ⟦ b ⟧). (Partial
-- correctness: nothing shows the fuel suffices for an answer.) The hash-consing is not
-- trusted: it only makes the comparisons short.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Dag.Table
open import CaTTExp.Dag.Lemmas using (just-inj)
import CaTTExp.Dag.Unfold

module CaTTExp.Dag.TmEq (R : Nat → Maybe Item) where

open CaTTExp.Dag.Unfold R

-- Conjunction of two answers; false wins without looking further.
andM : Maybe Bool → Maybe Bool → Maybe Bool
andM (just false) _ = just false
andM (just true)  m = m
andM nothing      _ = nothing

mutual
  dEqT : Nat → Nat → Nat → Maybe Bool
  dEqT zero    a b = nothing
  dEqT (suc f) a b = if a ==ℕ b then just true else dEqI f (R a) (R b)

  dEqI : Nat → Maybe Item → Maybe Item → Maybe Bool
  dEqI f (just (V i))    (just (V j))     = just (i ==ℕ j)
  dEqI f (just (V i))    (just (C h' bs)) = isHead (R h')
  dEqI f (just (C h as)) (just (V j))     = isHead (R h)
  dEqI f (just (C h as)) (just (C h' bs)) = dEqCC f h h' as bs (R h) (R h')
  dEqI f _               _                = nothing

  -- A var against a coh: false, provided the coh unfolds as one.
  isHead : Maybe Item → Maybe Bool
  isHead (just (H _ _)) = just false
  isHead _              = nothing

  dEqCC : Nat → Nat → Nat → List Nat → List Nat → Maybe Item → Maybe Item → Maybe Bool
  dEqCC f h h' as bs (just (H c A)) (just (H c' B)) =
    andM (if h ==ℕ h' then just true else andM (dEqC f c c') (dEqR f A B)) (dEqL f as bs)
  dEqCC f h h' as bs _ _ = nothing

  dEqC : Nat → Nat → Nat → Maybe Bool
  dEqC zero    c d = nothing
  dEqC (suc f) c d = if c ==ℕ d then just true else dEqCI f (R c) (R d)

  dEqCI : Nat → Maybe Item → Maybe Item → Maybe Bool
  dEqCI f (just E)       (just E)       = just true
  dEqCI f (just E)       (just (S _ _)) = just false
  dEqCI f (just (S _ _)) (just E)       = just false
  dEqCI f (just (S c A)) (just (S d B)) = andM (dEqC f c d) (dEqR f A B)
  dEqCI f _              _              = nothing

  dEqR : Nat → RTy → RTy → Maybe Bool
  dEqR f ⋆ᵣ           ⋆ᵣ           = just true
  dEqR f ⋆ᵣ           (arrᵣ _ _ _) = just false
  dEqR f (arrᵣ _ _ _) ⋆ᵣ           = just false
  dEqR f (arrᵣ A s t) (arrᵣ B u v) = andM (dEqR f A B) (andM (dEqT f s u) (dEqT f t v))

  dEqL : Nat → List Nat → List Nat → Maybe Bool
  dEqL f []       []       = just true
  dEqL f []       (_ ∷ _)  = just false
  dEqL f (_ ∷ _)  []       = just false
  dEqL f (a ∷ as) (b ∷ bs) = andM (dEqL f as bs) (dEqT f a b)

-- A context given as a list of types, last entry first, against a
-- context id.
ctxL : List RTy → Ctx
ctxL []       = ε
ctxL (A ∷ As) = ctxL As ▸ ⟦ A ⟧ty

mutual
  dEqCL : Nat → List RTy → Nat → Maybe Bool
  dEqCL f As c = dEqCLI f As (R c)

  dEqCLI : Nat → List RTy → Maybe Item → Maybe Bool
  dEqCLI f []       (just E)       = just true
  dEqCLI f []       (just (S _ _)) = just false
  dEqCLI f (A ∷ As) (just E)       = just false
  dEqCLI f (A ∷ As) (just (S d B)) = andM (dEqCL f As d) (dEqR f A B)
  dEqCLI f _        _              = nothing

------------------------------------------------------------------------
-- Reflexivity of the boolean equalities

mutual
  ==Ty-refl : ∀ A → (A ==Ty A) ≡ true
  ==Ty-refl ⋆           = refl
  ==Ty-refl (arr A t u) rewrite ==Ty-refl A | ==Tm-refl t | ==Tm-refl u = refl

  ==Tm-refl : ∀ t → (t ==Tm t) ≡ true
  ==Tm-refl (var i)     = T-tr (==ℕ-refl i)
    where
    T-tr : ∀ {b} → T b → b ≡ true
    T-tr {true} _ = refl
  ==Tm-refl (coh Γ A σ) rewrite ==Ctx-refl Γ | ==Ty-refl A | ==Sub-refl σ = refl
  ==Tm-refl (cst ())

  ==Ctx-refl : ∀ Γ → (Γ ==Ctx Γ) ≡ true
  ==Ctx-refl ε       = refl
  ==Ctx-refl (Γ ▸ A) rewrite ==Ctx-refl Γ | ==Ty-refl A = refl

  ==Sub-refl : ∀ σ → (σ ==Sub σ) ≡ true
  ==Sub-refl ⟨⟩       = refl
  ==Sub-refl (σ ,ₛ t) rewrite ==Sub-refl σ | ==Tm-refl t = refl

------------------------------------------------------------------------
-- Soundness and completeness, on a decreasing table

andM-ok : ∀ m₁ m₂ {x B₁ B₂} → andM m₁ m₂ ≡ just x →
          (∀ y → m₁ ≡ just y → y ≡ B₁) → (∀ y → m₂ ≡ just y → y ≡ B₂) →
          x ≡ (B₁ ∧ B₂)
andM-ok (just false) m₂ refl h₁ h₂ rewrite sym (h₁ false refl) = refl
andM-ok (just true)  m₂ e    h₁ h₂ rewrite sym (h₁ true refl) = h₂ _ e

private
  ∧-assoc : ∀ a b c → ((a ∧ b) ∧ c) ≡ (a ∧ (b ∧ c))
  ∧-assoc true  b c = refl
  ∧-assoc false b c = refl

  ∧-comm : ∀ a b → (a ∧ b) ≡ (b ∧ a)
  ∧-comm true  true  = refl
  ∧-comm true  false = refl
  ∧-comm false true  = refl
  ∧-comm false false = refl

  if-ok : ∀ (c : Bool) {m x} {B : Bool} → (if c then just true else m) ≡ just x →
          (T c → B ≡ true) → (∀ y → m ≡ just y → y ≡ B) → x ≡ B
  if-ok true  refl hc hm = sym (hc tt)
  if-ok false e    hc hm = hm _ e

  ==ℕ-T : ∀ {a b} → (a ==ℕ b) ≡ true → T (a ==ℕ b)
  ==ℕ-T {a} {b} e rewrite e = tt

module Sound (dec : Decreasing) where
  open Irr dec

  mutual
    dEqT-ok : ∀ f a b {x} → dEqT f a b ≡ just x → x ≡ (⟦ a ⟧ ==Tm ⟦ b ⟧)
    dEqT-ok (suc f) a b e =
      if-ok (a ==ℕ b) e
        (λ p → subst (λ z → (⟦ a ⟧ ==Tm ⟦ z ⟧) ≡ true) (==ℕ-sound a b p) (==Tm-refl ⟦ a ⟧))
        (λ y e' → dEqI-ok f a b (R a) (R b) refl refl e')

    dEqI-ok : ∀ f a b ma mb → R a ≡ ma → R b ≡ mb → ∀ {x} → dEqI f ma mb ≡ just x →
              x ≡ (⟦ a ⟧ ==Tm ⟦ b ⟧)
    dEqI-ok f a b (just (V i)) (just (V j)) ea eb refl rewrite ⟦⟧-V ea | ⟦⟧-V eb = refl
    dEqI-ok f a b (just (V i)) (just (C h' bs)) ea eb e with R h' in eh
    ... | just (H c B) rewrite ⟦⟧-V ea | ⟦⟧-C eb eh = just-inj (sym e)
    dEqI-ok f a b (just (C h as)) (just (V j)) ea eb e with R h in eh
    ... | just (H c A) rewrite ⟦⟧-C ea eh | ⟦⟧-V eb = just-inj (sym e)
    dEqI-ok f a b (just (C h as)) (just (C h' bs)) ea eb e =
      dEqCC-ok f a b h h' as bs ea eb (R h) (R h') refl refl e

    dEqCC-ok : ∀ f a b h h' as bs → R a ≡ just (C h as) → R b ≡ just (C h' bs) →
               ∀ mh mh' → R h ≡ mh → R h' ≡ mh' → ∀ {x} → dEqCC f h h' as bs mh mh' ≡ just x →
               x ≡ (⟦ a ⟧ ==Tm ⟦ b ⟧)
    dEqCC-ok f a b h h' as bs ea eb (just (H c A)) (just (H c' B)) eh eh' e
      rewrite ⟦⟧-C ea eh | ⟦⟧-C eb eh' =
      trans
        (andM-ok _ (dEqL f as bs) e
          (λ y e₁ → if-ok (h ==ℕ h') e₁
             (λ p → hd-refl (==ℕ-sound h h' p))
             (λ z e₂ → andM-ok (dEqC f c c') (dEqR f A B) e₂
                         (λ w e₃ → dEqC-ok f c c' e₃) (λ w e₃ → dEqR-ok f A B e₃)))
          (λ y e₁ → dEqL-ok f as bs e₁))
        (∧-assoc (⟦ c ⟧c ==Ctx ⟦ c' ⟧c) (⟦ A ⟧ty ==Ty ⟦ B ⟧ty) (⟦ as ⟧s ==Sub ⟦ bs ⟧s))
      where
      hd-refl : h ≡ h' → ((⟦ c ⟧c ==Ctx ⟦ c' ⟧c) ∧ (⟦ A ⟧ty ==Ty ⟦ B ⟧ty)) ≡ true
      hd-refl refl with trans (sym eh) eh'
      ... | refl rewrite ==Ctx-refl ⟦ c ⟧c | ==Ty-refl ⟦ A ⟧ty = refl

    dEqC-ok : ∀ f c d {x} → dEqC f c d ≡ just x → x ≡ (⟦ c ⟧c ==Ctx ⟦ d ⟧c)
    dEqC-ok (suc f) c d e =
      if-ok (c ==ℕ d) e
        (λ p → subst (λ z → (⟦ c ⟧c ==Ctx ⟦ z ⟧c) ≡ true) (==ℕ-sound c d p) (==Ctx-refl ⟦ c ⟧c))
        (λ y e' → dEqCI-ok f c d (R c) (R d) refl refl e')

    dEqCI-ok : ∀ f c d mc md → R c ≡ mc → R d ≡ md → ∀ {x} → dEqCI f mc md ≡ just x →
               x ≡ (⟦ c ⟧c ==Ctx ⟦ d ⟧c)
    dEqCI-ok f c d (just E) (just E) ec ed refl rewrite ⟦⟧c-E ec | ⟦⟧c-E ed = refl
    dEqCI-ok f c d (just E) (just (S d' B)) ec ed refl rewrite ⟦⟧c-E ec | ⟦⟧c-S ed = refl
    dEqCI-ok f c d (just (S c' A)) (just E) ec ed refl rewrite ⟦⟧c-S ec | ⟦⟧c-E ed = refl
    dEqCI-ok f c d (just (S c' A)) (just (S d' B)) ec ed e rewrite ⟦⟧c-S ec | ⟦⟧c-S ed =
      andM-ok (dEqC f c' d') (dEqR f A B) e (λ y e' → dEqC-ok f c' d' e') (λ y e' → dEqR-ok f A B e')

    dEqR-ok : ∀ f A B {x} → dEqR f A B ≡ just x → x ≡ (⟦ A ⟧ty ==Ty ⟦ B ⟧ty)
    dEqR-ok f ⋆ᵣ ⋆ᵣ refl = refl
    dEqR-ok f ⋆ᵣ (arrᵣ _ _ _) refl = refl
    dEqR-ok f (arrᵣ _ _ _) ⋆ᵣ refl = refl
    dEqR-ok f (arrᵣ A s t) (arrᵣ B u v) e =
      andM-ok (dEqR f A B) _ e (λ y e' → dEqR-ok f A B e')
        (λ y e' → andM-ok (dEqT f s u) (dEqT f t v) e'
                    (λ z e'' → dEqT-ok f s u e'') (λ z e'' → dEqT-ok f t v e''))

    dEqL-ok : ∀ f as bs {x} → dEqL f as bs ≡ just x → x ≡ (⟦ as ⟧s ==Sub ⟦ bs ⟧s)
    dEqL-ok f [] [] refl = refl
    dEqL-ok f [] (_ ∷ _) refl = refl
    dEqL-ok f (_ ∷ _) [] refl = refl
    dEqL-ok f (a ∷ as) (b ∷ bs) e =
      andM-ok (dEqL f as bs) (dEqT f a b) e (λ y e' → dEqL-ok f as bs e') (λ y e' → dEqT-ok f a b e')

  dEqCL-ok : ∀ f As c {x} → dEqCL f As c ≡ just x → x ≡ (ctxL As ==Ctx ⟦ c ⟧c)
  dEqCL-ok f As c e = go As (R c) refl (subst (λ m → dEqCLI f As m ≡ just _) refl e)
    where
    go : ∀ As mc → R c ≡ mc → ∀ {x} → dEqCLI f As mc ≡ just x → x ≡ (ctxL As ==Ctx ⟦ c ⟧c)
    go [] (just E) ec refl rewrite ⟦⟧c-E ec = refl
    go [] (just (S _ _)) ec refl rewrite ⟦⟧c-S ec = refl
    go (A ∷ As) (just E) ec refl rewrite ⟦⟧c-E ec = refl
    go (A ∷ As) (just (S d B)) ec e rewrite ⟦⟧c-S ec =
      andM-ok (dEqCL f As d) (dEqR f A B) e (λ y e' → dEqCL-ok f As d e') (λ y e' → dEqR-ok f A B e')
