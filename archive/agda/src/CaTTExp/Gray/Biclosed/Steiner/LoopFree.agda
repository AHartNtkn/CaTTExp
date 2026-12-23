------------------------------------------------------------------------
-- Loop-free (not necessarily strong) Steiner bases, and the 8 + 8
-- counterexample to closure under the tensor (ledger D3;
-- notes/conjectures/answered/loop-free-steiner-tensor-2026-12-14.md).
--
-- Steiner 2004, Def. 3.5: a basis is loop-free if for every level n
-- there is a partial order ≤ₙ with a <ₙ b whenever deg a > n,
-- deg b > n and the atom faces ⟨a⟩⁺ₙ and ⟨b⟩⁻ₙ share a basis element.
-- Here ⟨x⟩^α_q is ∂^α applied deg x − q times to x (`down` of
-- StrongSteiner, which takes positive and negative parts after
-- cancellation, as Steiner does).
--
-- `LoopFree B` gives, for every level, a height strictly increasing
-- along <ₙ; `acyclicₙ` derives that no nonempty <ₙ-path is closed.
--
-- The counterexample (Response 1, §2–3):
--   K: points x, y, z; edges a, c : x → y and b, d : y → z;
--      one 2-cell A : a + b ⇒ c + d.
--   * `K-steiner`: every Steiner condition of StrongSteiner except the
--     strong loop-freeness check holds, by evaluation;
--   * `K-not-strong`: that check fails, and `K-no-height`: no strong
--     height exists, by the explicit cycle A <₁ c <₁ y <₁ b <₁ A;
--   * `K-loopFree`: K is loop-free (explicit heights, checked);
--   * `KK-cycle`: in K ⊗ K (the tensor code of TensorSteiner) the level-1
--     relation has the 4-cycle y⊗A < b⊗d < A⊗y < c⊗a < y⊗A, so
--   * `KK-not-loopFree`: K ⊗ K is not loop-free.
-- No postulates.
------------------------------------------------------------------------
module CaTTExp.Gray.Biclosed.Steiner.LoopFree where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Steiner.Arith
open import CaTTExp.Gray.Biclosed.Steiner.Sum
open import CaTTExp.Gray.Biclosed.Steiner.Codes
open import CaTTExp.Gray.Biclosed.Steiner.StrongSteiner

------------------------------------------------------------------------
-- The level relations

anyb : ∀ {A : Set} → List A → (A → Bool) → Bool
anyb []       p = false
anyb (x ∷ xs) p = p x ∨ anyb xs p

module LF (B : FB) where
  open SS B using (Chain; down; nz)
  private
    E  = enumC B
    cs = els E
    dg = fdeg B

  -- ⟨x⟩^α_q
  face : Bool → Nat → Cell B → Chain
  face α q x = down α (dg x ∸ q) (δ E x)

  -- two chains share a basis element
  meet : Chain → Chain → Bool
  meet c c′ = anyb cs (λ z → nz (c z) ∧ nz (c′ z))

  -- x <ₙ y
  ltn : Nat → Cell B → Cell B → Bool
  ltn n x y = (n <ℕ dg x) ∧ (n <ℕ dg y) ∧ meet (face true n x) (face false n y)

  record LoopFree : Set where
    field
      h  : Nat → Cell B → Nat
      up : ∀ n x y → T (ltn n x y) → T (h n x <ℕ h n y)

  -- nonempty <ₙ-paths
  data Pathₙ (n : Nat) : Cell B → Cell B → Set where
    one  : ∀ {x y} → T (ltn n x y) → Pathₙ n x y
    _∷ᵖ_ : ∀ {x y z} → T (ltn n x y) → Pathₙ n y z → Pathₙ n x z

  module _ (L : LoopFree) where
    open LoopFree L
    pathₙ-up : ∀ {n x y} → Pathₙ n x y → T (h n x <ℕ h n y)
    pathₙ-up {n} (one p) = up n _ _ p
    pathₙ-up {n} {x} {z} (_∷ᵖ_ {y = y} p q) =
      <-trans (h n x) (h n y) (h n z) (up n _ _ p) (pathₙ-up q)

    acyclicₙ : ∀ {n x} → Pathₙ n x x → ⊥
    acyclicₙ {n} {x} p = <-irrefl (h n x) (pathₙ-up p)


------------------------------------------------------------------------
-- The factor K

private
  x′ y′ z′ a′ b′ c′ d′ A′ : Fin 8
  x′ = fz
  y′ = fs fz
  z′ = fs (fs fz)
  a′ = fs (fs (fs fz))
  b′ = fs (fs (fs (fs fz)))
  c′ = fs (fs (fs (fs (fs fz))))
  d′ = fs (fs (fs (fs (fs (fs fz)))))
  A′ = fs (fs (fs (fs (fs (fs (fs fz))))))

  kdeg : Fin 8 → Nat
  kdeg i = if eqFin i A′ then 2 else
           if eqFin i x′ ∨ eqFin i y′ ∨ eqFin i z′ then 0 else 1

  kind : Fin 8 → Fin 8 → Nat
  kind s y = if eqFin y s then 1 else 0

  kbd : Bool → Fin 8 → Fin 8 → Nat
  kbd α i y =
    if eqFin i a′ ∨ eqFin i c′ then (if α then kind y′ y else kind x′ y) else
    if eqFin i b′ ∨ eqFin i d′ then (if α then kind z′ y else kind y′ y) else
    if eqFin i A′ then (if α then (kind c′ y + kind d′ y) else (kind a′ y + kind b′ y)) else 0

KFB : FB
KFB = record { Cell = Fin 8 ; enumC = enumFin 8 ; fdeg = kdeg ; fbd = kbd }

module _ where
  open SS KFB

  K-steiner : T (all2 degAt ∧ all2 disjAt ∧ all2 chainAt ∧ allb (els (enumFin 8)) augAt ∧
                 allb (els (enumFin 8)) (unitAt true) ∧ allb (els (enumFin 8)) (unitAt false))
  K-steiner = tt

  K-not-strong : strongSteiner? ≡ false
  K-not-strong = refl

  -- the explicit <₁-cycle A <₁ c <₁ y <₁ b <₁ A, so no strong height exists
  K-cycle⁺ : Path⁺ A′ A′
  K-cycle⁺ = _∷ᵖ_ {y = c′} tt (_∷ᵖ_ {y = y′} tt (_∷ᵖ_ {y = b′} tt (one tt)))

  K-no-height : Height → ⊥
  K-no-height H = acyclic H K-cycle⁺

-- Heights: level 0 puts a, c below b, d; level 1 has no relations;
-- levels ≥ 2 are vacuous, since K has no cell of degree > 2.
private
  kh : Nat → Fin 8 → Nat
  kh zero i = if eqFin i b′ ∨ eqFin i d′ then 1 else 0
  kh (suc _) i = 0

  ∨-elim′ : ∀ {a b} → T (a ∨ b) → T a ⊎ T b
  ∨-elim′ {true}  _ = inj₁ tt
  ∨-elim′ {false} p = inj₂ p

  notT′ : ∀ {a} → T (not a) → T a → ⊥
  notT′ {true} () _

module _ where
  open LF KFB
  private
    cs8 = els (enumFin 8)

    lvlOK : Nat → Bool
    lvlOK n = allb cs8 (λ x → allb cs8 (λ y → not (ltn n x y) ∨ (kh n x <ℕ kh n y)))

    ok0 : T (lvlOK 0)
    ok0 = tt

    ok1 : T (lvlOK 1)
    ok1 = tt

    from : ∀ n → T (lvlOK n) → ∀ x y → T (ltn n x y) → T (kh n x <ℕ kh n y)
    from n ok x y p with ∨-elim′ {not (ltn n x y)}
                         (allE (enumFin 8) (λ y → not (ltn n x y) ∨ (kh n x <ℕ kh n y))
                           (allE (enumFin 8) (λ x → allb cs8 (λ y → not (ltn n x y) ∨ (kh n x <ℕ kh n y))) ok x) y)
    ... | inj₁ q = ⊥-elim (notT′ q p)
    ... | inj₂ q = q

    noBig : ∀ n i → T (suc (suc n) <ℕ kdeg i) → ⊥
    noBig n fz ()
    noBig n (fs fz) ()
    noBig n (fs (fs fz)) ()
    noBig n (fs (fs (fs fz))) ()
    noBig n (fs (fs (fs (fs fz)))) ()
    noBig n (fs (fs (fs (fs (fs fz))))) ()
    noBig n (fs (fs (fs (fs (fs (fs fz)))))) ()
    noBig n (fs (fs (fs (fs (fs (fs (fs fz))))))) ()

    upK : ∀ n x y → T (ltn n x y) → T (kh n x <ℕ kh n y)
    upK zero          = from 0 ok0
    upK (suc zero)    = from 1 ok1
    upK (suc (suc n)) x y p = ⊥-elim (noBig n x (∧-fst p))

  K-loopFree : LoopFree
  K-loopFree = record { h = kh ; up = upK }

------------------------------------------------------------------------
-- K ⊗ K is not loop-free

open import CaTTExp.Gray.Biclosed.Steiner.TensorSteiner (λ _ → KFB) using (codeFB)

KK : FB
KK = codeFB (named 0 ∷ named 0 ∷ [])

module _ where
  open LF KK
  private
    Y Q X R : Cell KK
    Y = y′ , (A′ , tt)
    Q = b′ , (d′ , tt)
    X = A′ , (y′ , tt)
    R = c′ , (a′ , tt)

  -- witnesses y⊗d, b⊗y, c⊗y, y⊗a (Response 1, (7))
  KK-cycle : Pathₙ 1 Y Y
  KK-cycle = _∷ᵖ_ {y = Q} tt (_∷ᵖ_ {y = X} tt (_∷ᵖ_ {y = R} tt (one tt)))

  KK-not-loopFree : LoopFree → ⊥
  KK-not-loopFree L = acyclicₙ L KK-cycle
