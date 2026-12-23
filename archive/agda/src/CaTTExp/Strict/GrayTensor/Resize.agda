------------------------------------------------------------------------
-- Changing the length of the tables of ν(K) (ledger E16, increment 1).
--
-- `nu K L` (CaTTExp.Strict.Nu) has the cells of ν(K) of dimension ≤ L,
-- as tables of length L + 1. For maps between shapes of different
-- lengths the length has to change:
--   * `pad`: append a zero entry, nu K L → nu K (L + 1). A strict
--     functor for every K (the last entry of a cell has x⁻ = x⁺, so a
--     zero entry above it satisfies the boundary condition).
--   * `drop`: forget the last entry, nu K (L + 1) → nu K L, when K has
--     no nonzero chain of degree L + 1 (`Top0`): then the last entry is
--     zero and the one below has x⁻ = x⁺. A strict functor.
--   * `up p`, `down p` iterate them along p : L₁ ≤′ L₂, and `resize`
--     goes from any length to any length ≥ the degrees of K.
-- For a finite basis whose degrees are all ≤ L, `top0-fin` gives
-- `Top0` at every level above L. Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Resize where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega using (ωCat; _≤_; z≤n; s≤s; _<_; ≤-refl; ≤-trans; ≤-suc)
open import CaTTExp.Strict.Tables
open import CaTTExp.Strict.Nu
open import CaTTExp.Strict.Expr using (Functor)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at)
open import CaTTExp.Gray.Cover using (_⊎_; inj₁; inj₂)

------------------------------------------------------------------------
-- Tables.

module _ (𝕄 : CMon) where
  open CMon 𝕄

  padT : ∀ {m} → Tab 𝕄 m → Tab 𝕄 (suc m)
  padT []      = zP 𝕄 ∷ []
  padT (e ∷ r) = e ∷ padT r

  initT : ∀ {m} → Tab 𝕄 (suc m) → Tab 𝕄 m
  initT {zero}  (e ∷ []) = []
  initT {suc m} (e ∷ r)  = e ∷ initT r

  private
    zz : _+P_ 𝕄 (zP 𝕄) (zP 𝕄) ≡ zP 𝕄
    zz = cong₂ _,_ (⊕-id ε) (⊕-id ε)

  padT-zeros : ∀ {m} → padT (zeros 𝕄 {m}) ≡ zeros 𝕄
  padT-zeros {zero}  = refl
  padT-zeros {suc m} = cong (zP 𝕄 ∷_) padT-zeros

  padT-add : ∀ {m} (r s : Tab 𝕄 m) → padT (add 𝕄 r s) ≡ add 𝕄 (padT r) (padT s)
  padT-add []      []      = cong (_∷ []) (sym zz)
  padT-add (e ∷ r) (f ∷ s) = cong (_ ∷_) (padT-add r s)

  padT-src : ∀ {m} n (x : Tab 𝕄 m) → padT (srcT 𝕄 n x) ≡ srcT 𝕄 n (padT x)
  padT-src zero    []            = refl
  padT-src (suc n) []            = refl
  padT-src zero    ((a , b) ∷ r) = cong ((a , a) ∷_) padT-zeros
  padT-src (suc n) (e ∷ r)       = cong (e ∷_) (padT-src n r)

  padT-tgt : ∀ {m} n (x : Tab 𝕄 m) → padT (tgtT 𝕄 n x) ≡ tgtT 𝕄 n (padT x)
  padT-tgt zero    []            = refl
  padT-tgt (suc n) []            = refl
  padT-tgt zero    ((a , b) ∷ r) = cong ((b , b) ∷_) padT-zeros
  padT-tgt (suc n) (e ∷ r)       = cong (e ∷_) (padT-tgt n r)

  padT-comp : ∀ {m} n (x y : Tab 𝕄 m) → padT (compT 𝕄 n x y) ≡ compT 𝕄 n (padT x) (padT y)
  padT-comp zero    []            []             = cong (_∷ []) (cong₂ _,_ refl refl)
  padT-comp (suc n) []            []             = refl
  padT-comp zero    ((a , b) ∷ r) ((c , d) ∷ s)  = cong ((a , d) ∷_) (padT-add r s)
  padT-comp (suc n) (e ∷ r)       (f ∷ s)        = cong (e ∷_) (padT-comp n r s)

  initT-zeros : ∀ {m} → initT (zeros 𝕄 {suc m}) ≡ zeros 𝕄
  initT-zeros {zero}  = refl
  initT-zeros {suc m} = cong (zP 𝕄 ∷_) (initT-zeros {m})

  initT-add : ∀ {m} (r s : Tab 𝕄 (suc m)) → initT (add 𝕄 r s) ≡ add 𝕄 (initT r) (initT s)
  initT-add {zero}  (e ∷ []) (f ∷ []) = refl
  initT-add {suc m} (e ∷ r)  (f ∷ s)  = cong (_ ∷_) (initT-add r s)

  initT-src : ∀ {m} n (x : Tab 𝕄 (suc m)) → initT (srcT 𝕄 n x) ≡ srcT 𝕄 n (initT x)
  initT-src {zero}  zero    ((a , b) ∷ []) = refl
  initT-src {zero}  (suc n) (e ∷ [])       = refl
  initT-src {suc m} zero    ((a , b) ∷ r)  = cong ((a , a) ∷_) (initT-zeros {m})
  initT-src {suc m} (suc n) (e ∷ r)        = cong (e ∷_) (initT-src n r)

  initT-tgt : ∀ {m} n (x : Tab 𝕄 (suc m)) → initT (tgtT 𝕄 n x) ≡ tgtT 𝕄 n (initT x)
  initT-tgt {zero}  zero    ((a , b) ∷ []) = refl
  initT-tgt {zero}  (suc n) (e ∷ [])       = refl
  initT-tgt {suc m} zero    ((a , b) ∷ r)  = cong ((b , b) ∷_) (initT-zeros {m})
  initT-tgt {suc m} (suc n) (e ∷ r)        = cong (e ∷_) (initT-tgt n r)

  initT-comp : ∀ {m} n (x y : Tab 𝕄 (suc m)) → initT (compT 𝕄 n x y) ≡ compT 𝕄 n (initT x) (initT y)
  initT-comp {zero}  zero    ((a , b) ∷ []) ((c , d) ∷ []) = refl
  initT-comp {zero}  (suc n) (e ∷ [])       (f ∷ [])       = refl
  initT-comp {suc m} zero    ((a , b) ∷ r)  ((c , d) ∷ s)  = cong ((a , d) ∷_) (initT-add r s)
  initT-comp {suc m} (suc n) (e ∷ r)        (f ∷ s)        = cong (e ∷_) (initT-comp n r s)

------------------------------------------------------------------------
-- Cells.

module Cells (K : ADC) where
  open ADC K

  private
    ε-bd : ∀ u v → u ≡ v → Bd K 0 (u , v) ε
    ε-bd u v e = trans (cong (_⊕ u) ∂⁺-ε) (trans (⊕-id u) (trans e (sym (trans (cong (_⊕ v) ∂⁻-ε) (⊕-id v)))))

    bd-ε : ∀ u v → Bd K 0 (u , v) ε → u ≡ v
    bd-ε u v b = trans (sym (trans (cong (_⊕ u) ∂⁺-ε) (⊕-id u))) (trans b (trans (cong (_⊕ v) ∂⁻-ε) (⊕-id v)))

  -- Bd, InDeg, Cnd and Last do not depend on the length parameter of Nu.
  cndPad : ∀ {m} L j p (r : Tab 𝕄 m) → Cnd K L j p r → Last K L (p ∷ r) → Cnd K (suc L) j p (padT 𝕄 r)
  cndPad L j (u , v) []      _       l = (π-ε j , π-ε j , ε-bd u v l , ε-bd u v l) , tt
  cndPad L j p       (e ∷ r) (h , c) l = h , cndPad L (suc j) e r c l

  lastPad : ∀ {m} L (e : P 𝕄) (r : Tab 𝕄 m) → Last K (suc L) (e ∷ padT 𝕄 r)
  lastPad L e []      = refl
  lastPad L e (f ∷ r) = lastPad L f r

  cellPad : ∀ L (x : Tab 𝕄 (suc L)) → IsCell K L x → IsCell K (suc L) (padT 𝕄 x)
  cellPad L ((u , v) ∷ r) (h , c , l) = h , cndPad L 1 (u , v) r c l , lastPad L (u , v) r

  -- No nonzero chain in degree t.
  Top0 : Nat → Set
  Top0 t = ∀ u → π t u ≡ u → u ≡ ε

  cndInit : ∀ {m} L j p (r : Tab 𝕄 (suc m)) → j + m ≡ suc L → Top0 (suc L) →
            Cnd K (suc L) j p r → Cnd K L j p (initT 𝕄 r) × Last K L (p ∷ initT 𝕄 r)
  cndInit L j (u , v) ((u′ , v′) ∷ []) e t ((du′ , _ , bu′ , _) , _) =
    tt , bd-ε u v (subst (Bd K L (u , v)) (t u′ (subst (λ k → π k u′ ≡ u′) (trans (sym (+0 j)) e) du′)) bu′)
    where
    +0 : ∀ j → j + 0 ≡ j
    +0 zero    = refl
    +0 (suc j) = cong suc (+0 j)
  cndInit {suc m} L j p (f ∷ (f′ ∷ r)) e t (h , c) =
    let (c′ , l′) = cndInit {m} L (suc j) f (f′ ∷ r) (trans (sym (+suc j m)) e) t c in (h , c′) , l′
    where
    +suc : ∀ a b → a + suc b ≡ suc (a + b)
    +suc zero    b = refl
    +suc (suc a) b = cong suc (+suc a b)

  cellInit : ∀ L (x : Tab 𝕄 (suc (suc L))) → Top0 (suc L) → IsCell K (suc L) x → IsCell K L (initT 𝕄 x)
  cellInit L ((u , v) ∷ r) t (h , c , l) =
    let (c′ , l′) = cndInit L 1 (u , v) r refl t c in h , c′ , l′

------------------------------------------------------------------------
-- The functors.

module _ (K : ADC) where
  open ADC K
  open Cells K

  pad : ∀ L → Functor (nu K L) (nu K (suc L))
  pad L = record
    { F      = λ x → padT 𝕄 (fst x) , cellPad L (fst x) (snd x)
    ; F-src  = λ n x → ≡-cell K (suc L) (padT-src 𝕄 n (fst x))
    ; F-tgt  = λ n x → ≡-cell K (suc L) (padT-tgt 𝕄 n (fst x))
    ; F-comp = λ n x y p q → ≡-cell K (suc L) (padT-comp 𝕄 n (fst x) (fst y))
    }

  drop : ∀ L → Top0 (suc L) → Functor (nu K (suc L)) (nu K L)
  drop L t = record
    { F      = λ x → initT 𝕄 (fst x) , cellInit L (fst x) t (snd x)
    ; F-src  = λ n x → ≡-cell K L (initT-src 𝕄 n (fst x))
    ; F-tgt  = λ n x → ≡-cell K L (initT-tgt 𝕄 n (fst x))
    ; F-comp = λ n x y p q → ≡-cell K L (initT-comp 𝕄 n (fst x) (fst y))
    }

------------------------------------------------------------------------
-- Iterating, along an inductive ≤.

infix 4 _≤′_
data _≤′_ (m : Nat) : Nat → Set where
  ≤′-refl : m ≤′ m
  ≤′-step : ∀ {n} → m ≤′ n → m ≤′ suc n

≤→≤′ : ∀ {m n} → m ≤ n → m ≤′ n
≤→≤′ {n = n} z≤n = z≤′ n
  where
  z≤′ : ∀ n → 0 ≤′ n
  z≤′ zero    = ≤′-refl
  z≤′ (suc n) = ≤′-step (z≤′ n)
≤→≤′ (s≤s p) = s≤′s (≤→≤′ p)
  where
  s≤′s : ∀ {m n} → m ≤′ n → suc m ≤′ suc n
  s≤′s ≤′-refl     = ≤′-refl
  s≤′s (≤′-step p) = ≤′-step (s≤′s p)

≤′→≤ : ∀ {m n} → m ≤′ n → m ≤ n
≤′→≤ ≤′-refl     = ≤-refl _
≤′→≤ (≤′-step p) = ≤-suc (≤′→≤ p)

-- identity and composite of strict functors of ωCats
module _ where
  idE : ∀ {𝒜} → Functor 𝒜 𝒜
  idE {𝒜} = record { F = λ x → x ; F-src = λ _ _ → refl ; F-tgt = λ _ _ → refl
                   ; F-comp = λ n x y p q → cong (ωCat.comp 𝒜 n x y) (uip′ p q) }
    where
    uip′ : ∀ {A : Set} {a b : A} (p q : a ≡ b) → p ≡ q
    uip′ refl refl = refl

  _∘E_ : ∀ {𝒜 ℬ 𝒞} → Functor ℬ 𝒞 → Functor 𝒜 ℬ → Functor 𝒜 𝒞
  _∘E_ {𝒜} {ℬ} {𝒞} G H = record
    { F = λ x → G.F (H.F x)
    ; F-src = λ n x → trans (cong G.F (H.F-src n x)) (G.F-src n (H.F x))
    ; F-tgt = λ n x → trans (cong G.F (H.F-tgt n x)) (G.F-tgt n (H.F x))
    ; F-comp = λ n x y p q →
        trans (cong G.F (H.F-comp n x y p (trans (sym (H.F-tgt n x)) (trans (cong H.F p) (H.F-src n y)))))
              (G.F-comp n (H.F x) (H.F y) _ q)
    }
    where
    module G = Functor G
    module H = Functor H

≤-total : ∀ m n → (m ≤ n) ⊎ (n ≤ m)
≤-total zero    n       = inj₁ z≤n
≤-total (suc m) zero    = inj₂ z≤n
≤-total (suc m) (suc n) with ≤-total m n
... | inj₁ p = inj₁ (s≤s p)
... | inj₂ p = inj₂ (s≤s p)

module _ (K : ADC) where
  open ADC K
  open Cells K

  up : ∀ {L₁ L₂} → L₁ ≤′ L₂ → Functor (nu K L₁) (nu K L₂)
  up ≤′-refl            = idE
  up (≤′-step {n} p)    = pad K n ∘E up p

  -- dropping from L₂ down to L₁ needs no chain above L₁
  down : ∀ {L₁ L₂} → L₁ ≤′ L₂ → (∀ t → L₁ < t → Top0 t) → Functor (nu K L₂) (nu K L₁)
  down ≤′-refl         t = idE
  down {L₁} (≤′-step {n} p) t = down p t ∘E drop K n (t (suc n) (s≤s (≤′→≤ p)))

  -- any length to any length above the degrees
  resize : ∀ L₁ L₂ → (∀ t → L₂ < t → Top0 t) → Functor (nu K L₁) (nu K L₂)
  resize L₁ L₂ t with ≤-total L₁ L₂
  ... | inj₁ p = up (≤→≤′ p)
  ... | inj₂ p = down (≤→≤′ p) t

------------------------------------------------------------------------
-- Finite bases: no chain above the degrees.

top0-fin : ∀ {N} (B : Basis N) (L : Nat) → (∀ i → i < N → at 0 (Basis.gdeg B) i < suc L) →
           ∀ t → L < t → Cells.Top0 (adc B) t
top0-fin {N} B L bd t Lt u e = trans (sym e) (go (Basis.gdeg B) u (λ i l → bd i l))
  where
  ne : ∀ g → g < suc L → (g ==ℕ t) ≡ false
  ne g gL = go′ g t gL Lt
    where
    go′ : ∀ g t → g < suc L → L < t → (g ==ℕ t) ≡ false
    go′ zero    zero    _ ()
    go′ zero    (suc t) _ _ = refl
    go′ (suc g) zero    _ ()
    go′ (suc g) (suc t) (s≤s p) q = ne′ g t p q
      where
      ne′ : ∀ g t → g < L → L < suc t → (g ==ℕ t) ≡ false
      ne′ g t p (s≤s q) = go″ g t (≤-trans p q)
        where
        go″ : ∀ g t → g < t → (g ==ℕ t) ≡ false
        go″ zero    (suc t) _       = refl
        go″ (suc g) (suc t) (s≤s r) = go″ g t r
  go : ∀ {m} (gs u : Vec Nat m) → (∀ i → i < m → at 0 gs i < suc L) → prj t gs u ≡ 0c
  go []       []      _ = refl
  go (g ∷ gs) (a ∷ u) h rewrite ne g (h 0 (s≤s z≤n)) = cong (0 ∷_) (go gs u (λ i l → h (suc i) (s≤s l)))
