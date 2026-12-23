------------------------------------------------------------------------
-- Cylinder contexts of 1-dimensional contexts (ledger C1d, towards RCq
-- for every 2-dimensional coherence over a chain).
--
-- `cyl-dim2`: if every variable of Q has dimension ≤ 1, every variable
-- of Q↑Y has dimension ≤ 2, so Q↑Y has no 3-variables and
-- RcThmA.noDim3? holds on it (`noDim3-cyl`).
------------------------------------------------------------------------
module CaTTExp.Naturality.ChainCyl where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; ≤-refl; ≤-suc; ≤-trans)
open import CaTTExp.Strict.PsFacts ∅ using (dimM)
open import CaTTExp.DerivedBoundary using (dim[])
open import CaTTExp.GraphFillerTotal.Range using (lookup-<)
import CaTTExp.GraphFillerTotal.Chains as Ch
open import CaTTExp.Naturality.Raw
open import CaTTExp.RCProc.Key2Dec using (allL)
open import CaTTExp.RCProc.RcThmA using (noDim3?)

------------------------------------------------------------------------
-- Dimension bounds on contexts.

DimLe : Nat → Ctx → Set
DimLe n Γ = ∀ i → dimM (lookup Γ i) ≤ n

private
  T→< : ∀ m n → T (m <ℕ n) → suc m ≤ n
  T→< zero    (suc n) _ = s≤s z≤n
  T→< (suc m) (suc n) p = s≤s (T→< m n p)

  irr : ∀ n → suc n ≤ n → ⊥
  irr (suc n) (s≤s p) = irr n p

  lookup-len : ∀ Γ → lookup Γ (len Γ) ≡ nothing
  lookup-len Γ with lookup Γ (len Γ) in e
  ... | nothing = refl
  ... | just A  = ⊥-elim (irrC (lookup-< {Γ} e))
    where
    irrC : ∀ {n} → suc n Ch.≤ n → ⊥
    irrC {suc n} (Ch.s≤s p) = irrC p

==ℕ-refl′ : ∀ n → (n ==ℕ n) ≡ true
==ℕ-refl′ zero    = refl
==ℕ-refl′ (suc n) = ==ℕ-refl′ n

lk-top : ∀ Q A → dimM (lookup (Q ▸ A) (len Q)) ≡ dim A
lk-top Q A rewrite ==ℕ-refl′ (len Q) = refl

dim-▸ : ∀ {n Γ A} → DimLe n Γ → dim A ≤ n → DimLe n (Γ ▸ A)
dim-▸ {n} {Γ} {A} h a i with i ==ℕ len Γ
... | true  = a
... | false = h i

dim-◂ : ∀ {n Γ A} → DimLe n (Γ ▸ A) → DimLe n Γ
dim-◂ {n} {Γ} {A} h i with i ==ℕ len Γ in e
... | false = subst (λ M → dimM M ≤ n) (lk i e) (h i)
  where
  lk : ∀ i → (i ==ℕ len Γ) ≡ false → lookup (Γ ▸ A) i ≡ lookup Γ i
  lk i e′ rewrite e′ = refl
... | true rewrite ==ℕ-sound i (len Γ) (subst T (sym e) tt) | lookup-len Γ = z≤n

------------------------------------------------------------------------
-- Dimensions of the cylinder's entries.

module _ (K : Filler) where
  open Cyl K

  TP-dim : ∀ D k A → k ≤ dim A → dim (TP D k A) ≡ dim A
  TP-dim D zero    A           _ = dim[] A (Datum.mm D)
  TP-dim D (suc k) (arr A s u) (s≤s p) with k ==ℕ dim A in e
  ... | true  = cong suc (TP-dim D k A p)
  ... | false = cong suc (TP-dim D (suc k) A (lt p e))
    where
    lt : ∀ {k m} → k ≤ m → (k ==ℕ m) ≡ false → suc k ≤ m
    lt {zero}  {zero}  z≤n     ()
    lt {zero}  {suc m} z≤n     _  = s≤s z≤n
    lt {suc k} {suc m} (s≤s q) e′ = s≤s (lt q e′)

  cylTy-dim : ∀ D t A → dim (cylTy D t A) ≡ suc (dim A)
  cylTy-dim D t A = cong suc (TP-dim D (dim A) A (≤-refl (dim A)))

  cyl-dim2 : ∀ Q Y → DimLe 1 Q → DimLe 2 (cylCtx Q Y)
  cyl-dim2 ε       Y           h i = z≤n
  cyl-dim2 (Q ▸ A) ◇           h i = z≤n
  cyl-dim2 (Q ▸ A) (Y ◂ true)  h =
    dim-▸ (dim-▸ (dim-▸ (cyl-dim2 Q Y (dim-◂ h)) (lift (A [ genMm Y ]ty) (dim[] A (genMm Y))))
                 (lift (A [ genMp Y ]ty) (dim[] A (genMp Y))))
          (subst (_≤ 2) (sym (cylTy-dim (gen (Y ◂ true)) (var (len Q)) A)) (s≤s dA))
    where
    dA : dim A ≤ 1
    dA = subst (_≤ 1) (lk-top Q A) (h (len Q))
    lift : ∀ B → dim B ≡ dim A → dim B ≤ 2
    lift B e = subst (_≤ 2) (sym e) (≤-suc dA)
  cyl-dim2 (Q ▸ A) (Y ◂ false) h =
    dim-▸ (cyl-dim2 Q Y (dim-◂ h)) (subst (_≤ 2) (sym (dim[] A (genMm Y))) (≤-suc dA))
    where
    dA : dim A ≤ 1
    dA = subst (_≤ 1) (lk-top Q A) (h (len Q))

------------------------------------------------------------------------
-- No 3-variables, as a Boolean.

noDim3-≤2 : ∀ Γ → DimLe 2 Γ → T (noDim3? Γ)
noDim3-≤2 Γ h = go (downFrom (len Γ))
  where
  not3 : ∀ d → d ≤ 2 → T (not (d ==ℕ 3))
  not3 zero                   _                     = tt
  not3 (suc zero)             _                     = tt
  not3 (suc (suc zero))       _                     = tt
  not3 (suc (suc (suc d)))    (s≤s (s≤s ()))
  ∧-in : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-in {true} _ p = p
  go : ∀ is → T (allL (λ i → not (dimM (lookup Γ i) ==ℕ 3)) is)
  go []       = tt
  go (i ∷ is) = ∧-in (not3 (dimM (lookup Γ i)) (h i)) (go is)

noDim3-cyl : ∀ K Q Y → DimLe 1 Q → T (noDim3? (Cyl.cylCtx K Q Y))
noDim3-cyl K Q Y h = noDim3-≤2 (Cyl.cylCtx K Q Y) (cyl-dim2 K Q Y h)
