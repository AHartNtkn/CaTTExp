------------------------------------------------------------------------
-- An oracle given as a table of answered queries over a term table R
-- (CaTTExp.Dag.Table): entry g A t u w answers the query whose context,
-- type and terms unfold to ⟦ g ⟧c, ⟦ A ⟧ty, ⟦ t ⟧ and ⟦ u ⟧ with ⟦ w ⟧.
--
-- rcTab is the oracle itself, in ordinary syntax (an RC of
-- CaTTExp.ConeRC; it compares trees, so it is for stating results, not
-- for running). tabD is the same lookup by ids (CaTTExp.Dag.TmEq), and
-- tabD-ok says that it agrees with rcTab.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Dag.Table
open import CaTTExp.Dag.ExTable using (Entry; entry)
open import CaTTExp.ConeRC using (RC)
import CaTTExp.Dag.Unfold
import CaTTExp.Dag.TmEq

module CaTTExp.Dag.RCTab (R : Nat → Maybe Item) where

open CaTTExp.Dag.Unfold R
open CaTTExp.Dag.TmEq R

rcTab : List Entry → RC
rcTab []                       Δ A t u = nothing
rcTab (entry g B s r w ∷ es) Δ A t u =
  if (Δ ==Ctx ⟦ g ⟧c) ∧ ((A ==Ty ⟦ B ⟧ty) ∧ ((t ==Tm ⟦ s ⟧) ∧ (u ==Tm ⟦ r ⟧)))
  then just ⟦ w ⟧ else rcTab es Δ A t u

mutual
  tabD : Nat → List Entry → List RTy → RTy → Nat → Nat → Maybe (Maybe Nat)
  tabD f []                       cl A t u = just nothing
  tabD f (entry g B s r w ∷ es) cl A t u =
    pick f w es cl A t u (andM (dEqCL f cl g) (andM (dEqR f A B) (andM (dEqT f t s) (dEqT f u r))))

  pick : Nat → Nat → List Entry → List RTy → RTy → Nat → Nat → Maybe Bool → Maybe (Maybe Nat)
  pick f w es cl A t u (just true)  = just (just w)
  pick f w es cl A t u (just false) = tabD f es cl A t u
  pick f w es cl A t u nothing      = nothing

unfoldM : Maybe Nat → Maybe Tm
unfoldM (just w) = just ⟦ w ⟧
unfoldM nothing  = nothing

module _ (dec : Decreasing) where
  open Sound dec

  tabD-ok : ∀ f es cl A t u {m} → tabD f es cl A t u ≡ just m →
            rcTab es (ctxL cl) ⟦ A ⟧ty ⟦ t ⟧ ⟦ u ⟧ ≡ unfoldM m
  tabD-ok f [] cl A t u refl = refl
  tabD-ok f (entry g B s r w ∷ es) cl A t u e =
    go (andM (dEqCL f cl g) (andM (dEqR f A B) (andM (dEqT f t s) (dEqT f u r)))) refl e
    where
    conj : ∀ {x} → andM (dEqCL f cl g) (andM (dEqR f A B) (andM (dEqT f t s) (dEqT f u r))) ≡ just x →
           x ≡ ((ctxL cl ==Ctx ⟦ g ⟧c) ∧ ((⟦ A ⟧ty ==Ty ⟦ B ⟧ty) ∧ ((⟦ t ⟧ ==Tm ⟦ s ⟧) ∧ (⟦ u ⟧ ==Tm ⟦ r ⟧))))
    conj e' =
      andM-ok (dEqCL f cl g) _ e' (λ y e₁ → dEqCL-ok f cl g e₁)
        (λ y e₁ → andM-ok (dEqR f A B) _ e₁ (λ z e₂ → dEqR-ok f A B e₂)
          (λ z e₂ → andM-ok (dEqT f t s) (dEqT f u r) e₂
                      (λ q e₃ → dEqT-ok f t s e₃) (λ q e₃ → dEqT-ok f u r e₃)))
    go : ∀ mb → andM (dEqCL f cl g) (andM (dEqR f A B) (andM (dEqT f t s) (dEqT f u r))) ≡ mb →
         ∀ {m} → pick f w es cl A t u mb ≡ just m →
         rcTab (entry g B s r w ∷ es) (ctxL cl) ⟦ A ⟧ty ⟦ t ⟧ ⟦ u ⟧ ≡ unfoldM m
    go (just true) eb refl rewrite sym (conj eb) = refl
    go (just false) eb e' rewrite sym (conj eb) = tabD-ok f es cl A t u e'
