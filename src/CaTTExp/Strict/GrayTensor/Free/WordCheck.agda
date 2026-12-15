------------------------------------------------------------------------
-- Word systems checked by evaluation (ledger E16, increment 5b).
--
-- For a concrete shape S, a candidate system of attaching words, given
-- by a function on basis indices with values in expressions over
-- indices, is turned into a `WordSys S` (ShapeFree) when a decision
-- procedure, run by the type checker, succeeds: every word is
-- composition-only, uses atoms of degree below deg g, and evaluates in
-- ν(S) to the corresponding boundary of the atom ⟨g⟩ (tables compared
-- entrywise). The procedure returns the proof objects themselves, so
-- nothing about it needs to be trusted. Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Free.WordCheck where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Nu using (≡-cell)
open import CaTTExp.Strict.Atoms using (module Atom)
open import CaTTExp.Strict.Expr using (Expr; gen; cmp; bsrc; btgt)
import CaTTExp.Strict.Expr as E
open import CaTTExp.Strict.BdElim using (Sd; σ⁻; σ⁺; module Syn)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu
open import CaTTExp.Strict.GrayTensor.Free.ShapeFree

------------------------------------------------------------------------
-- Decidable equalities and order, as partial proof producers.

eqN : (a b : Nat) → Maybe (a ≡ b)
eqN zero    zero    = just refl
eqN (suc a) (suc b) = eqN a b >>= λ { refl → just refl }
eqN _       _       = nothing

eqV : ∀ {m} (u v : Vec Nat m) → Maybe (u ≡ v)
eqV []      []      = just refl
eqV (a ∷ u) (b ∷ v) = eqN a b >>= λ { refl → eqV u v >>= λ { refl → just refl } }

eqP : ∀ {m} (u v : Vec Nat m × Vec Nat m) → Maybe (u ≡ v)
eqP (a , b) (c , d) = eqV a c >>= λ { refl → eqV b d >>= λ { refl → just refl } }

eqT : ∀ {m L} (u v : Vec (Vec Nat m × Vec Nat m) L) → Maybe (u ≡ v)
eqT []      []      = just refl
eqT (a ∷ u) (b ∷ v) = eqP a b >>= λ { refl → eqT u v >>= λ { refl → just refl } }

leq : (a b : Nat) → Maybe (a ≤ b)
leq zero    b       = just z≤n
leq (suc a) (suc b) = leq a b >>= λ l → just (s≤s l)
leq (suc a) zero    = nothing

mapM : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
mapM f m = m >>= λ x → just (f x)

≤-prop : ∀ {a b} (p q : a ≤ b) → p ≡ q
≤-prop z≤n     z≤n     = refl
≤-prop (s≤s p) (s≤s q) = cong s≤s (≤-prop p q)

------------------------------------------------------------------------

module Check (S : Shape) where
  private
    module ν = ωCat (νω S)
    module EV = E.Eval (νω S) (atom S)
    K = Shape.K S
    N = Shape.N S
    open Atom (Shape.B S) using (deg)


  -- the atom with a given index, if there is one
  atomAt : Nat → Maybe (Atom S)
  atomAt i = leq (suc i) N >>= λ iN → leq (deg i) (len S) >>= λ iL → just (i , iN , iL)

  -- words over indices, read as words over atoms (a default for
  -- indices out of range; such words then fail the checks)
  liftE : Atom S → Expr Nat → Expr (Atom S)
  liftE g₀ (gen i)     = gen (fromM g₀ (atomAt i))
    where
    fromM : Atom S → Maybe (Atom S) → Atom S
    fromM d nothing  = d
    fromM d (just a) = a
  liftE g₀ (cmp n a b) = cmp n (liftE g₀ a) (liftE g₀ b)
  liftE g₀ (bsrc n a)  = bsrc n (liftE g₀ a)
  liftE g₀ (btgt n a)  = btgt n (liftE g₀ a)

  module _ (Wn : Sd → Nat → Expr Nat) where
    W : Sd → Atom S → Expr (Atom S)
    W s g = liftE g (Wn s (fst g))

    open Syn (atomDeg S) W using (CO; co-gen; co-cmp; DegLe; dl-gen; dl-cmp)
    open Syn.Sem (atomDeg S) W (νω S) (atom S) using (bdC)

    coE : ∀ e → Maybe (CO e)
    coE (gen g)     = just (co-gen g)
    coE (cmp n a b) = coE a >>= λ ca → coE b >>= λ cb → just (co-cmp n ca cb)
    coE _           = nothing

    degE : ∀ d e → Maybe (DegLe d e)
    degE d (gen g)     = mapM dl-gen (leq (atomDeg S g) d)
    degE d (cmp n a b) = degE d a >>= λ da → degE d b >>= λ db → just (dl-cmp da db)
    degE d _           = nothing

    evalE : ∀ e → Maybe (Σ ν.C (EV.Ev e))
    evalE (gen g)     = just (atom S g , EV.ev-gen g)
    evalE (cmp n a b) =
      evalE a >>= λ { (x , u) → evalE b >>= λ { (y , v) →
        mapM (λ p → ν.comp n x y (≡-cell K (len S) p) , EV.ev-cmp n u v (≡-cell K (len S) p)) (eqT (fst (ν.tgt n x)) (fst (ν.src n y))) } }
    evalE _ = nothing

    evAt : ∀ e x → Maybe (EV.Ev e x)
    evAt e x = evalE e >>= λ { (y , u) → mapM (λ q → subst (EV.Ev e) (≡-cell K (len S) q) u) (eqT (fst y) (fst x)) }

    -- the checks for one atom
    Good : Atom S → Set
    Good g = CO (W σ⁻ g) × CO (W σ⁺ g) ×
             DegLe (atomDeg S g ∸ 1) (W σ⁻ g) × DegLe (atomDeg S g ∸ 1) (W σ⁺ g) ×
             (1 ≤ atomDeg S g → EV.Ev (W σ⁻ g) (bdC σ⁻ (atomDeg S g ∸ 1) (atom S g)) ×
                                EV.Ev (W σ⁺ g) (bdC σ⁺ (atomDeg S g ∸ 1) (atom S g)))

    good : ∀ g → Maybe (Good g)
    good g =
      coE (W σ⁻ g) >>= λ c₁ → coE (W σ⁺ g) >>= λ c₂ →
      degE _ (W σ⁻ g) >>= λ d₁ → degE _ (W σ⁺ g) >>= λ d₂ →
      evs (atomDeg S g) refl >>= λ e → just (c₁ , c₂ , d₁ , d₂ , e)
      where
      evs : ∀ k → k ≡ atomDeg S g →
            Maybe (1 ≤ atomDeg S g → EV.Ev (W σ⁻ g) (bdC σ⁻ (atomDeg S g ∸ 1) (atom S g)) ×
                                     EV.Ev (W σ⁺ g) (bdC σ⁺ (atomDeg S g ∸ 1) (atom S g)))
      evs zero    e = just (λ l → ⊥-elim (z1 (subst (1 ≤_) (sym e) l)))
        where
        z1 : 1 ≤ 0 → ⊥
        z1 ()
      evs (suc k) e = evAt (W σ⁻ g) _ >>= λ a → evAt (W σ⁺ g) _ >>= λ b → just (λ _ → a , b)

    -- all atoms: indices below N (each has deg i < len S, Shape.bound),
    -- with the proofs of the bounds irrelevant (≤-prop)
    allBelow : ∀ m → m ≤ N → Maybe (∀ i (iN : i < N) (iL : deg i ≤ len S) → i < m → Good (i , iN , iL))
    allBelow zero    _ = just (λ i iN iL ())
    allBelow (suc m) h =
      allBelow m (≤-trans (≤-suc (≤-refl m)) h) >>= λ rest →
      good (m , h , <→≤ (Shape.bound S m h)) >>= λ gm →
      just (step rest gm)
      where
      step : (∀ i (iN : i < N) (iL : deg i ≤ len S) → i < m → Good (i , iN , iL)) →
             Good (m , h , <→≤ (Shape.bound S m h)) →
             ∀ i (iN : i < N) (iL : deg i ≤ len S) → i < suc m → Good (i , iN , iL)
      step rest gm i iN iL l with tri i m
      ... | tri< p = rest i iN iL p
      ... | tri≡ refl = subst (λ z → Good (m , z , iL)) (≤-prop h iN)
                          (subst (λ z → Good (m , h , z)) (≤-prop (<→≤ (Shape.bound S m h)) iL) gm)
      ... | tri> p = ⊥-elim (≤-<-⊥ (pred≤ l) p)
        where
        pred≤ : ∀ {a b} → suc a ≤ suc b → a ≤ b
        pred≤ (s≤s q) = q

    checked : Maybe (∀ g → Good g)
    checked = mapM (λ f → λ { (i , iN , iL) → f i iN iL iN }) (allBelow N (≤-refl N))

    wordSys : {_ : T (is-just checked)} → WordSys S
    wordSys {ok} = record
      { W = W
      ; co = λ { σ⁻ g → fst (allG g) ; σ⁺ g → fst (snd (allG g)) }
      ; deg = λ { σ⁻ g → fst (snd (snd (allG g))) ; σ⁺ g → fst (snd (snd (snd (allG g)))) }
      ; evν = λ { σ⁻ g l → fst (snd (snd (snd (snd (allG g)))) l) ; σ⁺ g l → snd (snd (snd (snd (snd (allG g)))) l) }
      }
      where
      allG : ∀ g → Good g
      allG = from-just checked {ok}
