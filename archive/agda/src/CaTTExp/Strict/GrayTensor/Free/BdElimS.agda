------------------------------------------------------------------------
-- Boundary elimination is correct in every setoid strict ω-category
-- (ledger E16, increment 5; the setoid form of `Syn.Sem` in
-- CaTTExp.Strict.BdElim, whose syntax `bd` is reused unchanged).
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Free.BdElimS where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega
open import CaTTExp.Strict.Expr using (Expr; gen; cmp; bsrc; btgt)
open import CaTTExp.Strict.BdElim
open import CaTTExp.Strict.GrayTensor.OmegaS using (ωCat≈)
open import CaTTExp.Strict.GrayTensor.Free.EvalS

module SemS {G : Set} (deg : G → Nat) (W : Sd → G → Expr G) (𝒞 : ωCat≈) (ι : G → ωCat≈.C 𝒞) where
  open Syn deg W
  open ωCat≈ 𝒞
  open Eval 𝒞 ι

  bdC : Sd → Nat → C → C
  bdC σ⁻ = src
  bdC σ⁺ = tgt

  bdC-cong : ∀ s n {x y} → x ≈ y → bdC s n x ≈ bdC s n y
  bdC-cong σ⁻ n = src-cong n
  bdC-cong σ⁺ n = tgt-cong n

  module _ (W-deg : ∀ s g → DegLe (deg g ∸ 1) (W s g))
           (dimι : ∀ g → src (deg g) (ι g) ≈ ι g)
           (W-ev : ∀ s g → 1 ≤ deg g → Ev (W s g) (bdC s (deg g ∸ 1) (ι g))) where

    private
      gen-bd : ∀ s g n → deg g ≤ n → bdC s n (ι g) ≈ ι g
      gen-bd σ⁻ g n l = ≈-trans (src-cong n (≈-sym (dimι g))) (≈-trans (src-src-≥ (ι g) l) (dimι g))
      gen-bd σ⁺ g n l = ≈-trans (tgt-cong n (≈-sym (dimι g))) (≈-trans (tgt-src-≥ (ι g) l) (dimι g))

      bb : ∀ s {n m} x → n ≤ m → bdC s n (bdC s m x) ≈ bdC s n x
      bb s {n} {m} x l with tri n m
      bb σ⁻ x l | tri< p = src-src-< x p
      bb σ⁺ x l | tri< p = tgt-tgt-< x p
      bb σ⁻ x l | tri≡ refl = src-src-≥ x l
      bb σ⁺ x l | tri≡ refl = tgt-tgt-≥ x l
      bb s x l | tri> p = ⊥-elim (≤-<-⊥ l p)

      <→pred : ∀ {n d} → n < d → n ≤ d ∸ 1
      <→pred {d = suc d} (s≤s l) = l

      one≤ : ∀ {n d} → n < d → 1 ≤ d
      one≤ {d = suc d} _ = s≤s z≤n

      cmp-q : ∀ s {k n} x y → k < n → tgt k x ≈ src k y → tgt k (bdC s n x) ≈ src k (bdC s n y)
      cmp-q σ⁻ x y l p = ≈-trans (tgt-src-< x l) (≈-trans p (≈-sym (src-src-< y l)))
      cmp-q σ⁺ x y l p = ≈-trans (tgt-tgt-< x l) (≈-trans p (≈-sym (src-tgt-< y l)))

      cmp-hi : ∀ s {k n} x y p → k < n → (q : tgt k (bdC s n x) ≈ src k (bdC s n y)) →
               bdC s n (comp k x y p) ≈ comp k (bdC s n x) (bdC s n y) q
      cmp-hi σ⁻ x y p l q = src-comp-> x y p l q
      cmp-hi σ⁺ x y p l q = tgt-comp-> x y p l q

    mutual
      sound : ∀ s f n e {x} → DegLe f e → Ev e x → Ev (bd s f n e) (bdC s n x)
      sound s f n e            d            (ev-eq u q)       = ev-eq (sound s f n e d u) (bdC-cong s n q)
      sound s f n (gen g)      (dl-gen l)   (ev-gen .g)       = soundg s f n g l (tri (deg g) n)
      sound s f n (cmp k e e′) (dl-cmp a b) (ev-cmp .k u v p) = soundc s f n k e e′ a b u v p (tri n k)

      soundg : ∀ s f n g → deg g ≤ f → (t : Tri (deg g) n) → Ev (bdg s f n g t) (bdC s n (ι g))
      soundg s f n g l (tri< p) = ev-eq (ev-gen g) (≈-sym (gen-bd s g n (<→≤ p)))
      soundg s f n g l (tri≡ p) =
        ev-eq (ev-gen g) (≈-sym (gen-bd s g n (subst (_≤ n) (sym p) (≤-refl n))))
      soundg s zero n g l (tri> p) = ⊥-elim (absurd l p)
        where
        absurd : ∀ {d} → d ≤ zero → n < d → ⊥
        absurd z≤n ()
      soundg s (suc f) n g l (tri> p) =
        ev-eq (sound s f n (W s g) (DegLe-mono (pred≤ p l) (W-deg s g)) (W-ev s g (one≤ p))) (bb s (ι g) (<→pred p))
        where
        pred≤ : ∀ {n d f} → n < d → d ≤ suc f → d ∸ 1 ≤ f
        pred≤ {d = suc d} _ (s≤s l′) = l′

      soundc : ∀ s f n k e e′ → DegLe f e → DegLe f e′ → ∀ {x y} → Ev e x → Ev e′ y →
               (p : tgt k x ≈ src k y) → (t : Tri n k) →
               Ev (bdc s f n k e e′ t) (bdC s n (comp k x y p))
      soundc σ⁻ f n k e e′ a b {x} {y} u v p (tri< l) = ev-eq (sound σ⁻ f n e a u) (≈-sym (src-comp-< x y p l))
      soundc σ⁺ f n k e e′ a b {x} {y} u v p (tri< l) = ev-eq (sound σ⁺ f n e′ b v) (≈-sym (tgt-comp-< x y p l))
      soundc σ⁻ f n k e e′ a b {x} {y} u v p (tri≡ refl) = ev-eq (sound σ⁻ f n e a u) (≈-sym (src-comp n x y p))
      soundc σ⁺ f n k e e′ a b {x} {y} u v p (tri≡ refl) = ev-eq (sound σ⁺ f n e′ b v) (≈-sym (tgt-comp n x y p))
      soundc s f n k e e′ a b {x} {y} u v p (tri> l) =
        ev-eq (ev-cmp k (sound s f n e a u) (sound s f n e′ b v) q) (≈-sym (cmp-hi s x y p l q))
        where
        q = cmp-q s x y l p
