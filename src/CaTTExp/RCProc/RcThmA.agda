------------------------------------------------------------------------
-- A branch of rcS for Theorem A (ledger C1d, piece A3).
--
-- `thmP` answers a query (t, u) between parallel 2-cells over a → b in
-- a context Γ when Γ has no 3-variables (`noDim3?`), satisfies Key2
-- with the computed key (`Key2Dec.key2?`), and t, u have equal strict
-- top chains (`perm?`); the answer is RCProc.ThmA.thmA's 3-cell.
-- `rcA` runs it on the support of the query (Support.viaSupport), and
-- `rcST` is rcS followed by rcA. All checks are boolean with soundness
-- proofs, so every answer is a typed 3-cell.
------------------------------------------------------------------------
module CaTTExp.RCProc.RcThmA where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.PureMetatheory using (closed)
open import CaTTExp.Derived using (tm-ctx)
open import CaTTExp.GraphFillerTotal.Range using (lookup-<)
import CaTTExp.GraphFillerTotal.Chains as Ch
open import CaTTExp.Strict.Bag
open import CaTTExp.Strict.Cell using (top)
open import CaTTExp.Strict.Interp ∅ (λ ()) using (⟦_⟧; η)
open import CaTTExp.Strict.PsFacts ∅ using (dimM)
open import CaTTExp.RCProc using (Ans; rcS; orElse; module SupP)
open import CaTTExp.RCProc.StrictFree using (module Cx)
open import CaTTExp.RCProc.Key2Dec using (allL; key2?; keyOf; key2-ok)
open import CaTTExp.RCProc.ThmA using (thmA)

------------------------------------------------------------------------
-- Equality of bags, decided.

memB : Tuple → Bag → Bool
memB a []      = false
memB a (x ∷ X) = eqT a x ∨ memB a X

rmB : Tuple → Bag → Bag
rmB a []      = []
rmB a (x ∷ X) = if eqT a x then X else (x ∷ rmB a X)

perm? : Bag → Bag → Bool
perm? []      []      = true
perm? []      (_ ∷ _) = false
perm? (x ∷ X) Y       = memB x Y ∧ perm? X (rmB x Y)

private
  rm-≈ : ∀ a Y → T (memB a Y) → Y ≈ a ∷ rmB a Y
  rm-≈ a (y ∷ Y) m with eqT a y in e
  ... | true rewrite eqT-sound a y (subst T (sym e) tt) = ≈-refl
  ... | false =
    ≈-trans (++-cong (≈-refl {y ∷ []}) (rm-≈ a Y m))
            (++-cong (++-comm (y ∷ []) (a ∷ [])) (≈-refl {rmB a Y}))

perm-sound : ∀ X Y → T (perm? X Y) → X ≈ Y
perm-sound []      []      _ = ≈-refl
perm-sound (x ∷ X) Y       p =
  ≈-trans (++-cong (≈-refl {x ∷ []}) (perm-sound X (rmB x Y) (∧-snd {memB x Y} p)))
          (≈-sym (rm-≈ x Y (∧-fst p)))

------------------------------------------------------------------------
-- No 3-variables, decided.

noDim3? : Ctx → Bool
noDim3? Γ = allL (λ i → not (dimM (lookup Γ i) ==ℕ 3)) (downFrom (len Γ))

private
  allL-T : ∀ f xs {e} → T (allL f xs) → Ch._∈_ e xs → T (f e)
  allL-T f (x ∷ xs) {e} h m with Ch.∨-elim (e ==ℕ x) m
  ... | Ch.inj₁ q rewrite ==ℕ-sound e x q = ∧-fst h
  ... | Ch.inj₂ q = allL-T f xs (∧-snd {f x} h) q

noDim3-ok : ∀ Γ → T (noDim3? Γ) → Cx.NoDim3 Γ
noDim3-ok Γ h v A l d = no (subst (λ M → T (not (dimM M ==ℕ 3))) l
                              (allL-T _ (downFrom (len Γ)) h (Ch.elem-downFrom (lookup-< {Γ} l))))
  where
  no : T (not (dim A ==ℕ 3)) → ⊥
  no rewrite d = λ ()

------------------------------------------------------------------------
-- The branch.

private
  Shape2 : Ty → Set
  Shape2 A = Σ Nat λ a → Σ Nat λ b → Σ Tm λ p → Σ Tm λ q → A ≡ arr (arr ⋆ (var a) (var b)) p q

  shape2 : (A : Ty) → Maybe (Shape2 A)
  shape2 (arr (arr ⋆ (var a) (var b)) p q) = just (a , b , p , q , refl)
  shape2 _                                 = nothing

  ≡T : ∀ {b} → b ≡ true → T b
  ≡T refl = tt

thmP : SupP.Proc closed
thmP {Γ} {A} {t} {u} dt du with shape2 A
... | nothing = nothing
... | just (a , b , p , q , refl)
  with noDim3? Γ in e₁ | key2? Γ (keyOf Γ) in e₂ | perm? (top (⟦ t ⟧ (η Γ))) (top (⟦ u ⟧ (η Γ))) in e₃
...   | true | true | true =
  just (fst (thmA wΓ (key2-ok wΓ (keyOf Γ) (≡T e₂)) (noDim3-ok Γ (≡T e₁)) dt du (perm-sound _ _ (≡T e₃))))
  where wΓ = tm-ctx dt
...   | _ | _ | _ = nothing

-- Run on the support of the query.
rcA : SupP.Proc closed
rcA = SupP.viaSupport closed thmP

-- rcS, then Theorem A.
rcST : ∀ {Γ A t u} → Γ ⊢tm t ∶ A → Γ ⊢tm u ∶ A → Maybe (Ans Γ A t u)
rcST dt du = orElse (rcS dt du) (rcA dt du)
