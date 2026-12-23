------------------------------------------------------------------------
-- A branch of rcS for Theorem A (ledger C1d, piece A3).
--
-- `thmP` answers a query (t, u) between parallel 2-cells over a → b in
-- a context Γ when Γ has no 3-variables (`noDim3?`), satisfies Key2
-- with the computed key (`Key2Dec.key2?`), and t, u have equal strict
-- top chains (`perm?`); the answer is RCProc.ThmA.thmA's 3-cell.
-- `rcA` runs it on the support of the query (Support.viaSupport).
-- `rcST` is rcS, then rcA, then thmP on the whole context. All checks are boolean with soundness
-- proofs, so every answer is a typed 3-cell.
------------------------------------------------------------------------
module CaTTExp.RCProc.RcThmA where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.PureMetatheory using (closed)
open import CaTTExp.Derived using (tm-ctx)
open import CaTTExp.GraphFillerTotal.Range using (lookup-<)
import CaTTExp.GraphFillerTotal.Chains as Ch
import CaTTExp.GraphFillerTotal as GT
open import CaTTExp.Strict.Bag
open import CaTTExp.Strict.Cell using (top)
open import CaTTExp.Strict.Interp ∅ (λ ()) using (⟦_⟧; η)
open import CaTTExp.Strict.PsFacts ∅ using (dimM)
open import CaTTExp.RCProc using (Ans; rcS; orElse; orElse-l; orElse-r; rcP; rcP-1; module SupP)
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

-- perm? is complete for bag equality.
private
  count-mem : ∀ a Y {n} → count a Y ≡ suc n → T (memB a Y)
  count-mem a (y ∷ Y) e with eqT a y
  ... | true  = tt
  ... | false = count-mem a Y e

  count-rm : ∀ x Y a → T (memB x Y) →
             count a Y ≡ (if eqT a x then suc (count a (rmB x Y)) else count a (rmB x Y))
  count-rm x (y ∷ Y) a m with eqT x y in exy
  ... | true rewrite eqT-sound x y (subst T (sym exy) tt) = refl
  ... | false with eqT a y in eay | eqT a x in eax
  ...   | true  | true  = ⊥-elim (subst T exy (subst (λ z → T (eqT z y)) (eqT-sound a x (subst T (sym eax) tt)) (subst T (sym eay) tt)))
  ...   | false | false = trans (count-rm x Y a m) (cong (λ b → if b then suc (count a (rmB x Y)) else count a (rmB x Y)) eax)
  ...   | false | true  = trans (count-rm x Y a m) (cong (λ b → if b then suc (count a (rmB x Y)) else count a (rmB x Y)) eax)
  ...   | true  | false = cong suc (trans (count-rm x Y a m) (cong (λ b → if b then suc (count a (rmB x Y)) else count a (rmB x Y)) eax))

  suc-inj′ : ∀ {m n} → suc m ≡ suc n → m ≡ n
  suc-inj′ refl = refl

perm?-complete : ∀ X Y → X ≈ Y → T (perm? X Y)
perm?-complete []      []      _ = tt
perm?-complete []      (y ∷ Y) p = ⊥-elim (z≢s (trans (at p y) (cong (λ b → if b then suc (count y Y) else count y Y) (eqT-refl y))))
  where
  z≢s : ∀ {n} → 0 ≡ suc n → ⊥
  z≢s ()
perm?-complete (x ∷ X) Y p = ∧-in mem (perm?-complete X (rmB x Y) (mk≈ λ a → go a))
  where
  ∧-in : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-in {true} _ q = q
  mem : T (memB x Y)
  mem = count-mem x Y (trans (sym (at p x)) (cong (λ b → if b then suc (count x X) else count x X) (eqT-refl x)))
  go : ∀ a → count a X ≡ count a (rmB x Y)
  go a with eqT a x in e | at p a
  ... | true  | q = suc-inj′ (trans q (trans (count-rm x Y a mem) (cong (λ b → if b then suc (count a (rmB x Y)) else count a (rmB x Y)) e)))
  ... | false | q = trans q (trans (count-rm x Y a mem) (cong (λ b → if b then suc (count a (rmB x Y)) else count a (rmB x Y)) e))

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


  -- Run f when b holds.
  when : ∀ {X : Set} (b : Bool) → (T b → X) → Maybe X
  when true  f = just (f tt)
  when false f = nothing

  when-just : ∀ {X : Set} b (f : T b → X) → T b → T (is-just (when b f))
  when-just true f _ = tt

thmP : SupP.Proc closed
thmP {Γ} {A} {t} {u} dt du with shape2 A
... | nothing = nothing
... | just (a , b , p , q , refl) =
  when (noDim3? Γ ∧ (key2? Γ (keyOf Γ) ∧ perm? (top (⟦ t ⟧ (η Γ))) (top (⟦ u ⟧ (η Γ))))) λ h →
    fst (thmA wΓ (key2-ok wΓ (keyOf Γ) (∧-fst (∧-snd {noDim3? Γ} h))) (noDim3-ok Γ (∧-fst h)) dt du
              (perm-sound _ _ (∧-snd {key2? Γ (keyOf Γ)} (∧-snd {noDim3? Γ} h))))
  where wΓ = tm-ctx dt

-- Run on the support of the query.
rcA : SupP.Proc closed
rcA = SupP.viaSupport closed thmP

-- rcS, then Theorem A on the support, then Theorem A on Γ itself.
rcST : ∀ {Γ A t u} → Γ ⊢tm t ∶ A → Γ ⊢tm u ∶ A → Maybe (Ans Γ A t u)
rcST dt du = orElse (rcS dt du) (orElse (rcA dt du) (thmP dt du))

------------------------------------------------------------------------
-- When rcST answers, decided from the query alone (no derivations):
-- `chkP` is the test thmP runs, `chkA` runs it on the support. A test
-- passing by evaluation gives an answer for every pair of derivations.

chkP : Ctx → Ty → Tm → Tm → Bool
chkP Γ A t u = is-just (shape2 A) ∧ (noDim3? Γ ∧ (key2? Γ (keyOf Γ) ∧ perm? (top (⟦ t ⟧ (η Γ))) (top (⟦ u ⟧ (η Γ)))))

thmP-just : ∀ {Γ A t u} (dt : Γ ⊢tm t ∶ A) (du : Γ ⊢tm u ∶ A) → T (chkP Γ A t u) → T (is-just (thmP dt du))
thmP-just {Γ} {A} {t} {u} dt du h with shape2 A
... | nothing = h
... | just (a , b , p , q , refl) = when-just _ _ h

chkA : Ctx → Ty → Tm → Tm → Bool
chkA Γ A t u = chkP Γ′ (A [ ρ ]ty) (t [ ρ ]tm) (u [ ρ ]tm)
  where
  R  = SupP.restr (SupP.keepOf closed Γ A t u) Γ
  Γ′ = SupP.Restr.rctx R
  ρ  = SupP.Restr.ren R

rcST-2 : ∀ {Γ A t u} (dt : Γ ⊢tm t ∶ A) (du : Γ ⊢tm u ∶ A) → T (chkA Γ A t u) → T (is-just (rcST dt du))
rcST-2 dt du h =
  orElse-r (rcS dt du) _ (orElse-l (rcA dt du) (thmP dt du)
    (SupP.viaSupport-just closed thmP dt du (thmP-just (SupP.Support.dt′ closed dt du) (SupP.Support.du′ closed dt du) h)))

-- Theorem A's checks on Γ itself.
rcST-D : ∀ {Γ A t u} (dt : Γ ⊢tm t ∶ A) (du : Γ ⊢tm u ∶ A) → T (chkP Γ A t u) → T (is-just (rcST dt du))
rcST-D dt du h = orElse-r (rcS dt du) _ (orElse-r (rcA dt du) (thmP dt du) (thmP-just dt du h))

-- 1-dimensional queries between variables with equal paths (rcS's own
-- branch, `RCProc.rcP-1`).
rcST-1 : ∀ {Γ a b t u} (dt : Γ ⊢tm t ∶ arr ⋆ (var a) (var b)) (du : Γ ⊢tm u ∶ arr ⋆ (var a) (var b)) →
         GT.path t ≡ GT.path u → T (is-just (rcST dt du))
rcST-1 dt du pe = orElse-l (rcS dt du) _ (orElse-r (SupP.viaSupport closed rcP dt du) (rcP dt du) (rcP-1 dt du pe))
