------------------------------------------------------------------------
-- Deciding the hypothesis of Theorem A (ledger C1d, piece A3).
--
-- For a context Γ, `bdP⁻`, `bdP⁺` read the boundary paths of each
-- 2-variable off its type, `keyOf Γ` computes a candidate key (longest
-- paths in the precedence graph that Key2 asks for, by |Γ| rounds of
-- relaxation), and `key2?` checks Key2's inequalities for that key.
-- `key2-ok`: if the check succeeds (and Γ ⊢ctx), Γ satisfies
-- TwoPathCtx.Key2Ctx with these data. Only the check needs a proof; the
-- candidate is any function.
------------------------------------------------------------------------
module CaTTExp.RCProc.Key2Dec where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Derived using (tm-ty)
open import CaTTExp.GraphFillerTotal using (path; Walk; nil; cons; walk)
open import CaTTExp.GraphFillerTotal.Range using (lookup-<)
import CaTTExp.GraphFillerTotal.Chains as Ch
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_)
open import CaTTExp.RCProc.TwoPath
open import CaTTExp.RCProc.TwoPathCtx
open import CaTTExp.RCProc.StrictPath using (top-path)

------------------------------------------------------------------------
-- Boundary paths and the check.

bdS bdT : Maybe Ty → Tm
bdS (just (arr (arr ⋆ _ _) s _)) = s
bdS _                            = var 0
bdT (just (arr (arr ⋆ _ _) _ t)) = t
bdT _                            = var 0

bdP⁻ bdP⁺ : Ctx → Nat → List Nat
bdP⁻ Γ α = path (bdS (lookup Γ α))
bdP⁺ Γ α = path (bdT (lookup Γ α))

allL : (Nat → Bool) → List Nat → Bool
allL f []       = true
allL f (x ∷ xs) = f x ∧ allL f xs

chkV : (Nat → Nat) → Nat → Maybe Ty → Bool
chkV k i (just (arr ⋆ (var x) (var y)))              = (k x <ℕ k i) ∧ (k i <ℕ k y)
chkV k i (just (arr (arr ⋆ (var a) (var b)) s t))    =
  allL (λ e → k e <ℕ k i) (path s) ∧ (allL (λ e → k i <ℕ k e) (path t) ∧ (k a <ℕ k b))
chkV k i _                                           = true

key2? : Ctx → (Nat → Nat) → Bool
key2? Γ k = allL (λ i → chkV k i (lookup Γ i)) (downFrom (len Γ))

------------------------------------------------------------------------
-- The candidate key.

private
  edgesV : Nat → Maybe Ty → List (Nat × Nat)
  edgesV i (just (arr ⋆ (var x) (var y)))           = (x , i) ∷ (i , y) ∷ []
  edgesV i (just (arr (arr ⋆ (var a) (var b)) s t)) =
    (a , b) ∷ (mapL (λ e → e , i) (path s) ++ mapL (λ e → i , e) (path t))
    where
    mapL : (Nat → Nat × Nat) → List Nat → List (Nat × Nat)
    mapL f []       = []
    mapL f (x ∷ xs) = f x ∷ mapL f xs
  edgesV i _                                        = []

  edgesC : Ctx → List Nat → List (Nat × Nat)
  edgesC Γ []       = []
  edgesC Γ (i ∷ is) = edgesV i (lookup Γ i) ++ edgesC Γ is

  at : List Nat → Nat → Nat
  at []       _       = 0
  at (x ∷ xs) zero    = x
  at (x ∷ xs) (suc i) = at xs i

  relax1 : List Nat → List (Nat × Nat) → Nat → Nat
  relax1 L []             v = at L v
  relax1 L ((u , w) ∷ es) v = if w ==ℕ v then max (suc (at L u)) (relax1 L es v) else relax1 L es v

  tab : Nat → (Nat → Nat) → List Nat
  tab n f = go 0 n
    where
    go : Nat → Nat → List Nat
    go i zero    = []
    go i (suc m) = f i ∷ go (suc i) m

  zeros : Nat → List Nat
  zeros zero    = []
  zeros (suc n) = 0 ∷ zeros n

  rounds : Nat → Nat → List (Nat × Nat) → List Nat → List Nat
  rounds N zero    es L = L
  rounds N (suc r) es L = rounds N r es (tab N (relax1 L es))

keyOf : Ctx → Nat → Nat
keyOf Γ = at (rounds (len Γ) (suc (len Γ)) (edgesC Γ (downFrom (len Γ))) (zeros (len Γ)))

------------------------------------------------------------------------
-- Soundness of the check.

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt
  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} h = h

  T→< : ∀ m n → T (m <ℕ n) → m < n
  T→< zero    (suc n) _ = s≤s z≤n
  T→< (suc m) (suc n) p = s≤s (T→< m n p)

  allL-∈ : ∀ f xs {e} → T (allL f xs) → e ∈ xs → T (f e)
  allL-∈ f (x ∷ xs) h here      = ∧-l {f x} h
  allL-∈ f (x ∷ xs) h (there m) = allL-∈ f xs (∧-r {f x} h) m

  allL-T : ∀ f xs {e} → T (allL f xs) → Ch._∈_ e xs → T (f e)
  allL-T f (x ∷ xs) {e} h m with Ch.∨-elim (e ==ℕ x) m
  ... | Ch.inj₁ q rewrite ==ℕ-sound e x q = ∧-l {f x} h
  ... | Ch.inj₂ q = allL-T f xs (∧-r {f x} h) q

module _ {Γ : Ctx} (wΓ : Γ ⊢ctx) (k : Nat → Nat) (ok : T (key2? Γ k)) where

  private
    loc : ∀ i {A} → lookup Γ i ≡ just A → T (chkV k i (just A))
    loc i {A} l = subst (λ M → T (chkV k i M)) l
      (allL-T (λ i → chkV k i (lookup Γ i)) (downFrom (len Γ)) ok (Ch.elem-downFrom (lookup-< {Γ} l)))

    comp2′ = ctxComp2 Γ k (bdP⁻ Γ) (bdP⁺ Γ)
    open TwoPaths comp2′ using (Path1; nil; cons)

    toPath1 : ∀ {x p y} → Walk Γ x p y → Path1 x p y
    toPath1 nil = nil
    toPath1 (cons {x = x} {z = z} {e = e} le w) =
      cons (x , z , le) (src₀-ok Γ e le) (subst (λ m → Path1 m _ _) (sym (tgt₀-ok Γ e le)) (toPath1 w))

    sides : ∀ {α a b s t} → lookup Γ α ≡ just (arr (arr ⋆ (var a) (var b)) s t) →
            (Γ ⊢tm s ∶ arr ⋆ (var a) (var b)) × (Γ ⊢tm t ∶ arr ⋆ (var a) (var b))
    sides l with tm-ty (var-wf wΓ l)
    ... | arr-wf ds dt = ds , dt

  order : TwoPaths.Key2 comp2′
  order = record { k₁ = k₁ ; bd = bd ; k⁻ = k⁻ ; k⁺ = k⁺ }
    where
    k₁ : ∀ e → Var1 Γ e → (k (src₀ Γ e) < k e) × (k e < k (tgt₀ Γ e))
    k₁ e (x , y , l) rewrite src₀-ok Γ e l | tgt₀-ok Γ e l =
      T→< _ _ (∧-l {k x <ℕ k e} (loc e l)) , T→< _ _ (∧-r {k x <ℕ k e} (loc e l))
    bd : ∀ α → Var2 Γ α → Σ Nat λ a → Σ Nat λ b →
         Path1 a (bdP⁻ Γ α) b × Path1 a (bdP⁺ Γ α) b × (k a < k b)
    bd α (a , b , s , t , l) rewrite l =
      a , b , toPath1 (walk s (fst (sides l)) refl) , toPath1 (walk t (snd (sides l)) refl) ,
      T→< _ _ (∧-r {allL (λ e → k i <ℕ k e) (path t)} (∧-r {allL (λ e → k e <ℕ k α) (path s)} (loc α l)))
      where i = α
    k⁻ : ∀ α e → Var2 Γ α → e ∈ bdP⁻ Γ α → k e < k α
    k⁻ α e (a , b , s , t , l) m rewrite l =
      T→< _ _ (allL-∈ (λ e → k e <ℕ k α) (path s) (∧-l {allL (λ e → k e <ℕ k α) (path s)} (loc α l)) m)
    k⁺ : ∀ α e → Var2 Γ α → e ∈ bdP⁺ Γ α → k α < k e
    k⁺ α e (a , b , s , t , l) m rewrite l =
      T→< _ _ (allL-∈ (λ e → k α <ℕ k e) (path t)
                 (∧-l {allL (λ e → k α <ℕ k e) (path t)} (∧-r {allL (λ e → k e <ℕ k α) (path s)} (loc α l))) m)

  key2-ok : Key2Ctx Γ
  key2-ok = record
    { key = k ; p⁻ = bdP⁻ Γ ; p⁺ = bdP⁺ Γ ; order = order
    ; img⁻ = λ α l → subst (λ M → _ ≈′ tups (path (bdS M))) (sym l) (top-path (fst (sides l)) refl)
    ; img⁺ = λ α l → subst (λ M → _ ≈′ tups (path (bdT M))) (sym l) (top-path (snd (sides l)) refl) }
    where open import CaTTExp.Strict.Bag using () renaming (_≈_ to _≈′_)
