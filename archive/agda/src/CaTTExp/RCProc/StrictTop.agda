------------------------------------------------------------------------
-- The top chain of the strict image of a term, read off its syntax
-- (ledger C1d, Theorem A piece A2; generalizes RCProc.StrictPath).
--
-- For every well-typed term t of any context Γ, in any dimension,
--
--   top (⟦ t ⟧ (η Γ)) ≡ topT t                    (`top-eq`)
--
-- where topT is computed from t alone: a variable is its own
-- generator; a coherence coh Δ (arr A a b) σ whose dimension equals
-- dim Δ (an operation, or a top-dimensional cell) has as top the
-- concatenation, over the top-dimensional variables v of Δ in the
-- order of `Wb`, of topT (σ v); any other coherence has empty top.
-- So two parallel 2-cells have the same strict image only if their
-- topT agree as bags, and topT is the bag of 2-variables that the
-- 2-path of Theorem A's Step 2 must use (with multiplicity).
-- `StrictPath.top-path` is the 1-dimensional case, read through the
-- path of a 1-cell.
------------------------------------------------------------------------
module CaTTExp.RCProc.StrictTop where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Strict.Bag
open import CaTTExp.Strict.Cell using (top)
open import CaTTExp.Strict.Interp ∅ (λ ()) using (⟦_⟧; ⟦_⟧ₛ; η; η-top; Fv; lookupₑ; lookup-⟦⟧ₛ)
open import CaTTExp.Strict.PsFacts ∅ using (Wb; tup; sel; Below; Below-downFrom; dimv)
import CaTTExp.Subst ∅ cattSide as S
open import CaTTExp.PureMetatheory using (closed)

------------------------------------------------------------------------
-- The syntactic top chain.

mutual
  topT : Tm → Bag
  topT (var i)              = tup i ∷ []
  topT (coh Δ ⋆ σ)          = []
  topT (coh Δ (arr A _ _) σ) = if suc (dim A) ==ℕ dimCtx Δ then cmT σ (Wb Δ (dimCtx Δ)) else []
  topT (cst _)              = []

  -- topT of the entry of σ at level v.
  topAt : Sub → Nat → Bag
  topAt ⟨⟩       v = []
  topAt (σ ,ₛ t) v = if v ==ℕ lenₛ σ then topT t else topAt σ v

  -- cm (λ x → topAt σ (the variable of x)) X.
  cmT : Sub → Bag → Bag
  cmT σ []             = []
  cmT σ ((v ∷ []) ∷ X) = topAt σ v ++ cmT σ X
  cmT σ (_ ∷ X)        = cmT σ X

------------------------------------------------------------------------
-- The semantic side agrees.

private
  T-true : ∀ {b} → T b → b ≡ true
  T-true {true} _ = refl

  ==-false : ∀ {a b} → T (a <ℕ b) → (a ==ℕ b) ≡ false
  ==-false {zero}  {suc b} _ = refl
  ==-false {suc a} {suc b} p = ==-false {a} {b} p

  <-suc-split : ∀ a b → T (a <ℕ suc b) → (a ==ℕ b) ≡ false → T (a <ℕ b)
  <-suc-split zero    zero    _ ()
  <-suc-split zero    (suc b) _ _ = tt
  <-suc-split (suc a) zero    p _ = ⊥-elim (z p)
    where z : T (a <ℕ 0) → ⊥
          z ()
  <-suc-split (suc a) (suc b) p e = <-suc-split a b p e

  lookup-lt : ∀ Γ i {A} → lookup Γ i ≡ just A → T (i <ℕ len Γ)
  lookup-lt ε       i ()
  lookup-lt (Γ ▸ B) i eq with i ==ℕ len Γ in e
  ... | true  = subst (λ j → T (j <ℕ suc (len Γ))) (sym (==ℕ-sound i (len Γ) (subst T (sym e) tt))) (self (len Γ))
    where
    self : ∀ n → T (n <ℕ suc n)
    self zero    = tt
    self (suc n) = self n
  ... | false = <-suc i (len Γ) (lookup-lt Γ i eq)
    where
    <-suc : ∀ i n → T (i <ℕ n) → T (i <ℕ suc n)
    <-suc zero    (suc n) _ = tt
    <-suc (suc i) (suc n) p = <-suc i n p

  -- Fv agrees with topAt on singletons below lenₛ σ, so cm (Fv E) and
  -- cmT σ agree on sel's output.
  cm-sel : ∀ (E : _) σ Δ k vs → Below (lenₛ σ) vs →
           (∀ v → T (v <ℕ lenₛ σ) → top (lookupₑ E v) ≡ topAt σ v) →
           cm (Fv E) (sel Δ k vs) ≡ cmT σ (sel Δ k vs)
  cm-sel E σ Δ k []       _       h = refl
  cm-sel E σ Δ k (v ∷ vs) (p , q) h with dimv Δ v ==ℕ k
  ... | true  = cong₂ _++_ (h v p) (cm-sel E σ Δ k vs q h)
  ... | false = cm-sel E σ Δ k vs q h

mutual
  top-eq : ∀ {Γ t A} → Γ ⊢tm t ∶ A → top (⟦ t ⟧ (η Γ)) ≡ topT t
  top-eq {Γ} (var-wf {i = i} _ le) rewrite η-top Γ i | T-true (lookup-lt Γ i le) = refl
  top-eq {Γ} (coh-wf {Δ} {A} {σ = σ} _ _ _ _ s) with suc (dim A) ==ℕ dimCtx Δ
  ... | false = refl
  ... | true  =
    cm-sel (⟦ σ ⟧ₛ (η Γ)) σ Δ (dimCtx Δ) (downFrom (len Δ))
      (subst (λ n → Below n (downFrom (len Δ))) (sym (snd (S.sub-sc closed s))) (Below-downFrom (len Δ)))
      (λ v p → trans (cong top (lookup-⟦⟧ₛ σ (η Γ) v p)) (topAt-eq s v p))
  top-eq (cst-wf {()} _ _)

  topAt-eq : ∀ {Γ σ Δ} → Γ ⊢sub σ ∶ Δ → ∀ v → T (v <ℕ lenₛ σ) → top (⟦ lookupₛ σ v ⟧ (η Γ)) ≡ topAt σ v
  topAt-eq (⟨⟩-wf _) v ()
  topAt-eq {σ = σ ,ₛ t} (,-wf s d) v p with v ==ℕ lenₛ σ in e
  ... | true  = top-eq d
  ... | false = topAt-eq s v (<-suc-split v (lenₛ σ) p e)
