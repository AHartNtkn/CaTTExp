------------------------------------------------------------------------
-- The order M ⊗ Dⁿ of spec §5.3.2 for M = the 8-cell K of `LoopFree`
-- (ledger D3).
--
-- `OddCheck` turns a finite Boolean check into an `OddHeight`: for
-- q below the top degree N the condition is evaluated, and for q ≥ N
-- every face ⟨x⟩^α_q is δ x, so a common cell is x itself.
-- `odd-globe n` is the odd-dual height on Dⁿ ⊗ 1 for n ≤ 3:
--   h top = n,
--   h (src q) = q if q odd, 2n − q if q even,
--   h (tgt q) = 2n − q if q odd, q if q even,
-- checked by evaluation.  With `LoopFreeTensorOdd.oddLF` this gives
-- K ⊗ Dⁿ loop-free (`KD-loopFree`), the order mirror of
-- `LoopFreeExamples.DK-loopFree`.  A uniform odd-dual height for all
-- n is an open item.
-- No postulates.
------------------------------------------------------------------------
module CaTTExp.Gray.Biclosed.Steiner.LoopFreeOddExamples where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Steiner.Arith
open import CaTTExp.Gray.Biclosed.Steiner.Sum
open import CaTTExp.Gray.Biclosed.Steiner.Codes
open import CaTTExp.Gray.Biclosed.Steiner.StrongSteiner
open import CaTTExp.Gray.Biclosed.Steiner.GlobeSteiner using (globes-all)
open import CaTTExp.Gray.Biclosed.Steiner.LoopFree
  using (module LF; KFB; K-steiner; K-loopFree)
open import CaTTExp.Gray.Biclosed.Steiner.TensorSteiner (λ _ → KFB) using (codeFB)
open import CaTTExp.Gray.Biclosed.Steiner.TensorUnital (λ _ → KFB)
  using (AtomOK; AllOK; []ᵒ; _∷ᵒ_)
open import CaTTExp.Gray.Biclosed.Steiner.LoopFreeTensor (λ _ → KFB) using (NZ)
open import CaTTExp.Gray.Biclosed.Steiner.LoopFreeTensorOdd (λ _ → KFB)
  using (OddHeight; oddLF)

------------------------------------------------------------------------
-- From a finite check to an OddHeight

private
  ∨-cases : ∀ {p q} → T (p ∨ q) → T p ⊎ T q
  ∨-cases {true}  _ = inj₁ tt
  ∨-cases {false} r = inj₂ r

  notT : ∀ {a} → T (not a) → T a → ⊥
  notT {true} () _

  lt-or-ge : ∀ q N → T (q <ℕ N) ⊎ T (N <ℕ suc q)
  lt-or-ge q       zero    = inj₂ tt
  lt-or-ge zero    (suc N) = inj₁ tt
  lt-or-ge (suc q) (suc N) = lt-or-ge q N

  le-trans : ∀ a b c → T (a <ℕ suc b) → T (b <ℕ suc c) → T (a <ℕ suc c)
  le-trans zero    b       c       _ _ = tt
  le-trans (suc a) zero    c       () _
  le-trans (suc a) (suc b) zero    _ ()
  le-trans (suc a) (suc b) (suc c) p q = le-trans a b c p q

  ∸-zero : ∀ a q → T (a <ℕ suc q) → a ∸ q ≡ 0
  ∸-zero zero    q       _ = ∸-zeroˡ q
    where ∸-zeroˡ : ∀ q → zero ∸ q ≡ 0
          ∸-zeroˡ zero    = refl
          ∸-zeroˡ (suc q) = refl
  ∸-zero (suc a) zero    ()
  ∸-zero (suc a) (suc q) p = ∸-zero a q p

  δ-nz : ∀ {A : Set} (E : Enum A) x y → NZ (δ E x y) → x ≡ y
  δ-nz E x y p = go (eqb E x y) refl p
    where
      go : ∀ b → eqb E x y ≡ b → NZ (if b then 1 else 0) → x ≡ y
      go true  e _ = eqb-sound E (subst T (sym e) tt)
      go false e ()

module OddCheck (B : FB) (N : Nat) (h : Cell B → Nat) where
  private
    E  = enumC B
    cs = els E

  cmp : Bool → Cell B → Cell B → Bool
  cmp true  x y = h x <ℕ h y
  cmp false x y = h y <ℕ h x

  -- every common cell of the odd-dual α-face at level q is x or moves h
  okq : Bool → Nat → Bool
  okq α q = allb cs (λ x → allb cs (λ y →
              (LF.face B (flip (suc q) α) q x y ==ℕ 0) ∨ eqb E y x ∨ cmp α x y))

  bounded : Bool
  bounded = allb cs (λ x → fdeg B x <ℕ suc N)

  module _ (bnd : T bounded) (chk : ∀ α q → T (q <ℕ N) → T (okq α q)) where
    private
      sup : ∀ α q x y → NZ (LF.face B (flip (suc q) α) q x y) → (y ≡ x) ⊎ T (cmp α x y)
      sup α q x y nz with lt-or-ge q N
      ... | inj₁ lt with ∨-cases {LF.face B (flip (suc q) α) q x y ==ℕ 0}
                           (allE E _ (allE E _ (chk α q lt) x) y)
      ...   | inj₁ z = ⊥-elim (notT nz z)
      ...   | inj₂ r with ∨-cases {eqb E y x} r
      ...     | inj₁ e = inj₁ (eqb-sound E e)
      ...     | inj₂ c = inj₂ c
      sup α q x y nz | inj₂ ge =
        inj₁ (sym (δ-nz E x y
          (subst (λ k → NZ (SS.down B (flip (suc q) α) k (δ E x) y))
                 (∸-zero (fdeg B x) q
                   (le-trans (fdeg B x) N q (allE E (λ x → fdeg B x <ℕ suc N) bnd x) ge))
                 nz)))

    oddHeight : OddHeight B
    oddHeight = record { h = h ; sup⁺ = sup true ; sup⁻ = sup false }

------------------------------------------------------------------------
-- The odd-dual height on a globe

DG : Nat → FB
DG n = codeFB (globe n ∷ [])

hD : ∀ n → Cell (DG n) → Nat
hD n (top   , _) = n
hD n (src i , _) = if even (toℕ i) then ((n + n) ∸ toℕ i) else toℕ i
hD n (tgt i , _) = if even (toℕ i) then toℕ i else ((n + n) ∸ toℕ i)

module OG (n : Nat) = OddCheck (DG n) n (hD n)

odd-globe0 : OddHeight (DG 0)
odd-globe0 = OG.oddHeight 0 tt c
  where c : ∀ α q → T (q <ℕ 0) → T (OG.okq 0 α q)
        c α q ()

odd-globe1 : OddHeight (DG 1)
odd-globe1 = OG.oddHeight 1 tt c
  where c : ∀ α q → T (q <ℕ 1) → T (OG.okq 1 α q)
        c true  zero _ = tt
        c false zero _ = tt

odd-globe2 : OddHeight (DG 2)
odd-globe2 = OG.oddHeight 2 tt c
  where c : ∀ α q → T (q <ℕ 2) → T (OG.okq 2 α q)
        c true  zero       _ = tt
        c false zero       _ = tt
        c true  (suc zero) _ = tt
        c false (suc zero) _ = tt

odd-globe3 : OddHeight (DG 3)
odd-globe3 = OG.oddHeight 3 tt c
  where c : ∀ α q → T (q <ℕ 3) → T (OG.okq 3 α q)
        c true  zero             _ = tt
        c false zero             _ = tt
        c true  (suc zero)       _ = tt
        c false (suc zero)       _ = tt
        c true  (suc (suc zero)) _ = tt
        c false (suc (suc zero)) _ = tt

------------------------------------------------------------------------
-- K ⊗ Dⁿ is loop-free for n ≤ 3

private
  module SK = SS KFB
  cs8 = els (enumFin 8)

  all2E : (p : Fin 8 → Fin 8 → Bool) → T (SK.all2 p) → ∀ x y → T (p x y)
  all2E p h x y = allE (enumFin 8) (p x) (allE (enumFin 8) (λ x → allb cs8 (p x)) h x) y

  okK : AtomOK (named 0)
  okK = record
    { degs   = all2E SK.degAt (∧-fst K-steiner)
    ; chain  = all2E SK.chainAt (∧-fst (∧-snd {SK.all2 SK.disjAt} (∧-snd {SK.all2 SK.degAt} K-steiner)))
    ; unital = un
    }
    where
      rest : T (allb cs8 (SK.unitAt true) ∧ allb cs8 (SK.unitAt false))
      rest = ∧-snd {allb cs8 SK.augAt}
               (∧-snd {SK.all2 SK.chainAt} (∧-snd {SK.all2 SK.disjAt} (∧-snd {SK.all2 SK.degAt} K-steiner)))
      un : ∀ α x → T (SK.unitAt α x)
      un true  = allE (enumFin 8) (SK.unitAt true) (∧-fst rest)
      un false = allE (enumFin 8) (SK.unitAt false) (∧-snd {allb cs8 (SK.unitAt true)} rest)

  okG : ∀ n → AtomOK (globe n)
  okG n = record { degs = SS.StrongSteiner.degs (globes-all n)
                 ; chain = SS.StrongSteiner.chain (globes-all n)
                 ; unital = SS.StrongSteiner.unital (globes-all n) }

  KD : ∀ n → OddHeight (DG n) → LF.LoopFree (codeFB (named 0 ∷ globe n ∷ []))
  KD n OK = oddLF (named 0) (globe n ∷ []) okK (okG n ∷ᵒ []ᵒ) K-loopFree OK

KD-loopFree0 : LF.LoopFree (codeFB (named 0 ∷ globe 0 ∷ []))
KD-loopFree0 = KD 0 odd-globe0

KD-loopFree1 : LF.LoopFree (codeFB (named 0 ∷ globe 1 ∷ []))
KD-loopFree1 = KD 1 odd-globe1

KD-loopFree2 : LF.LoopFree (codeFB (named 0 ∷ globe 2 ∷ []))
KD-loopFree2 = KD 2 odd-globe2

KD-loopFree3 : LF.LoopFree (codeFB (named 0 ∷ globe 3 ∷ []))
KD-loopFree3 = KD 3 odd-globe3

