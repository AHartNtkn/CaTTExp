------------------------------------------------------------------------
-- Vertical composites of 2-cells: RCq reduced to a test, and discharged
-- by evaluation for ∗₁ (m = 2) (ledger C1d).
--
-- For every m and selection Y, `G.colrc m Y` turns the test `G.ok m Y`
-- (Theorem A's checks on the support of every gap of the ladder,
-- `RcThmA.rcST-2`) into ColR.ColRC for the composite's filler.
-- `rcq-col2 : RCq (colC 2) (Bc 2)` evaluates the test for all 2⁷
-- selections of colC 2 = (x, y, f₀, f₁, f₂, α₁, α₂). Other m are not
-- evaluated here.
------------------------------------------------------------------------
module CaTTExp.Naturality.ColumnRC where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.GraphFillerTotal.Chains using (_≤_; z≤n; s≤s)
open import CaTTExp.Naturality.Raw
open import CaTTExp.Naturality.General using (Kb; sizeTy; Kω; RCq; Gd)
open import CaTTExp.Naturality.Column using (colC; Bc; module ColR)
open import CaTTExp.Naturality.WhiskerRC using (upB; upB-c; S7)
open import CaTTExp.RCProc.RcThmA using (chkA; rcST-2)

private
  data Last (j k : Nat) : Set where
    here  : j ≡ k → Last j k
    below : suc j ≤ k → Last j k

  last : ∀ {j k} → j ≤ k → Last j k
  last {zero} {zero}  z≤n     = here refl
  last {zero} {suc k} z≤n     = below (s≤s z≤n)
  last (s≤s p) with last p
  ... | here e  = here (cong suc e)
  ... | below q = below (s≤s q)

  ifT : ∀ {b x y z} → b ≡ true → T (if b then (x ∧ y) else z) → T x × T y
  ifT {x = true} refl h = tt , h

  ifF : ∀ {b x y z} → b ≡ false → T (if b then (x ∧ y) else z) → T z
  ifF refl h = h

-- f holds below k.
allBelow : (Nat → Bool) → Nat → Bool
allBelow f zero    = true
allBelow f (suc k) = f k ∧ allBelow f k

allBelow-at : ∀ f j k → suc j ≤ k → T (allBelow f k) → T (f j)
allBelow-at f j (suc k) (s≤s p) h with last p
... | here refl = ∧-fst {f j} h
... | below q   = allBelow-at f j k q (∧-snd {f k} h)

module G (m : Nat) (Y : Sel) where
  Kq = Kb (sizeTy (Bc m))
  Δ  = Cyl.cylCtx Kq (colC m) Y
  Dt = Cyl.gen Kq Y
  c  = Cyl.cohId Kω (colC m) (Bc m)
  c⁻ = Cyl.P Kq Dt 1 c (Bc m)
  c⁺ = Cyl.L Kq Dt 1 c (Bc m)
  open ColR Kq Δ Dt m

  ch : Nat → Tm → Tm → Bool
  ch j u v = chkA Δ (Aj j) u v

  -- The test for one rung, split: r1 (es j), r2 (es j), rn (¬ es j), r3.
  r1 r2 rn r3 : Nat → Bool
  r1 j = ch (suc j) (U (suc j)) (lq j (aE j))
  r2 j = ch (suc j) (lq j (bE j)) (rq j (U j))
  rn j = ch (suc j) (U (suc j)) (rq j (U j))
  r3 j = ch (suc j) (rq j (V j)) (V (suc j))

  -- The gaps at rung j + 1 (Ladder's Conn: g-1, g-2 or g-n, and g-3).
  row : Nat → Bool
  row j = (if es j then (r1 j ∧ r2 j) else rn j) ∧ r3 j

  rows : Nat → Bool
  rows = allBelow row

  ok : Bool
  ok = ch 0 (U 0) (V 0) ∧ (ch m (ac m c⁻) (U m) ∧ (ch m (V m) (bc m c⁺) ∧ rows m))

  private
    a0 am bm : Bool
    a0 = ch 0 (U 0) (V 0)
    am = ch m (ac m c⁻) (U m)
    bm = ch m (V m) (bc m c⁺)

    R : T ok → T (rows m)
    R h = ∧-snd {bm} (∧-snd {am} (∧-snd {a0} h))

    Rj : T ok → ∀ j → suc j ≤ m → T (row j)
    Rj h j p = allBelow-at row j m p (R h)

    E : ∀ j → T (row j) → T (if es j then (r1 j ∧ r2 j) else rn j)
    E j = ∧-fst {if es j then (r1 j ∧ r2 j) else rn j}

  colrc : T ok → ColRC c⁻ c⁺
  colrc h g-0         da db = rcST-2 da db (∧-fst {a0} h)
  colrc h (g-1 j p e) da db = rcST-2 da db (fst (ifT {es j} {r1 j} {r2 j} {rn j} e (E j (Rj h j p))))
  colrc h (g-2 j p e) da db = rcST-2 da db (snd (ifT {es j} {r1 j} {r2 j} {rn j} e (E j (Rj h j p))))
  colrc h (g-n j p e) da db = rcST-2 da db (ifF {es j} {r1 j} {r2 j} {rn j} e (E j (Rj h j p)))
  colrc h (g-3 j p)   da db = rcST-2 da db (∧-snd {if es j then (r1 j ∧ r2 j) else rn j} (Rj h j p))
  colrc h g-a         da db = rcST-2 da db (∧-fst {am} (∧-snd {a0} h))
  colrc h g-b         da db = rcST-2 da db (∧-fst {bm} (∧-snd {am} (∧-snd {a0} h)))

------------------------------------------------------------------------
-- ∗₁ (m = 2), all selections, by evaluation.

F : Sel → Bool
F Y = not (upB (colC 2) Y ∧ anySel Y) ∨ G.ok 2 Y

allF : ∀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ → T (F (S7 b₁ b₂ b₃ b₄ b₅ b₆ b₇))
allF false false false false false false false = tt
allF false false false false false false true = tt
allF false false false false false true false = tt
allF false false false false false true true = tt
allF false false false false true false false = tt
allF false false false false true false true = tt
allF false false false false true true false = tt
allF false false false false true true true = tt
allF false false false true false false false = tt
allF false false false true false false true = tt
allF false false false true false true false = tt
allF false false false true false true true = tt
allF false false false true true false false = tt
allF false false false true true false true = tt
allF false false false true true true false = tt
allF false false false true true true true = tt
allF false false true false false false false = tt
allF false false true false false false true = tt
allF false false true false false true false = tt
allF false false true false false true true = tt
allF false false true false true false false = tt
allF false false true false true false true = tt
allF false false true false true true false = tt
allF false false true false true true true = tt
allF false false true true false false false = tt
allF false false true true false false true = tt
allF false false true true false true false = tt
allF false false true true false true true = tt
allF false false true true true false false = tt
allF false false true true true false true = tt
allF false false true true true true false = tt
allF false false true true true true true = tt
allF false true false false false false false = tt
allF false true false false false false true = tt
allF false true false false false true false = tt
allF false true false false false true true = tt
allF false true false false true false false = tt
allF false true false false true false true = tt
allF false true false false true true false = tt
allF false true false false true true true = tt
allF false true false true false false false = tt
allF false true false true false false true = tt
allF false true false true false true false = tt
allF false true false true false true true = tt
allF false true false true true false false = tt
allF false true false true true false true = tt
allF false true false true true true false = tt
allF false true false true true true true = tt
allF false true true false false false false = tt
allF false true true false false false true = tt
allF false true true false false true false = tt
allF false true true false false true true = tt
allF false true true false true false false = tt
allF false true true false true false true = tt
allF false true true false true true false = tt
allF false true true false true true true = tt
allF false true true true false false false = tt
allF false true true true false false true = tt
allF false true true true false true false = tt
allF false true true true false true true = tt
allF false true true true true false false = tt
allF false true true true true false true = tt
allF false true true true true true false = tt
allF false true true true true true true = tt
allF true false false false false false false = tt
allF true false false false false false true = tt
allF true false false false false true false = tt
allF true false false false false true true = tt
allF true false false false true false false = tt
allF true false false false true false true = tt
allF true false false false true true false = tt
allF true false false false true true true = tt
allF true false false true false false false = tt
allF true false false true false false true = tt
allF true false false true false true false = tt
allF true false false true false true true = tt
allF true false false true true false false = tt
allF true false false true true false true = tt
allF true false false true true true false = tt
allF true false false true true true true = tt
allF true false true false false false false = tt
allF true false true false false false true = tt
allF true false true false false true false = tt
allF true false true false false true true = tt
allF true false true false true false false = tt
allF true false true false true false true = tt
allF true false true false true true false = tt
allF true false true false true true true = tt
allF true false true true false false false = tt
allF true false true true false false true = tt
allF true false true true false true false = tt
allF true false true true false true true = tt
allF true false true true true false false = tt
allF true false true true true false true = tt
allF true false true true true true false = tt
allF true false true true true true true = tt
allF true true false false false false false = tt
allF true true false false false false true = tt
allF true true false false false true false = tt
allF true true false false false true true = tt
allF true true false false true false false = tt
allF true true false false true false true = tt
allF true true false false true true false = tt
allF true true false false true true true = tt
allF true true false true false false false = tt
allF true true false true false false true = tt
allF true true false true false true false = tt
allF true true false true false true true = tt
allF true true false true true false false = tt
allF true true false true true false true = tt
allF true true false true true true false = tt
allF true true false true true true true = tt
allF true true true false false false false = tt
allF true true true false false false true = tt
allF true true true false false true false = tt
allF true true true false false true true = tt
allF true true true false true false false = tt
allF true true true false true false true = tt
allF true true true false true true false = tt
allF true true true false true true true = tt
allF true true true true false false false = tt
allF true true true true false false true = tt
allF true true true true false true false = tt
allF true true true true false true true = tt
allF true true true true true false false = tt
allF true true true true true false true = tt
allF true true true true true true false = tt
allF true true true true true true true = tt

private
  use : ∀ a b → T (not a ∨ b) → T a → T b
  use true b h _ = h

  ∧-in : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-in {true} _ p = p

rcq-col2 : RCq (colC 2) (Bc 2)
rcq-col2 (◇ ◂ b₁ ◂ b₂ ◂ b₃ ◂ b₄ ◂ b₅ ◂ b₆ ◂ b₇) refl up an =
  G.colrc 2 Y (use (upB (colC 2) Y ∧ anySel Y) (G.ok 2 Y) (allF b₁ b₂ b₃ b₄ b₅ b₆ b₇) (∧-in (upB-c (colC 2) Y up) an))
  where Y = S7 b₁ b₂ b₃ b₄ b₅ b₆ b₇
rcq-col2 (◇) () _ _
rcq-col2 (◇ ◂ _) () _ _
rcq-col2 (◇ ◂ _ ◂ _) () _ _
rcq-col2 (◇ ◂ _ ◂ _ ◂ _) () _ _
rcq-col2 (◇ ◂ _ ◂ _ ◂ _ ◂ _) () _ _
rcq-col2 (◇ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _) () _ _
rcq-col2 (◇ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _) () _ _
rcq-col2 (_ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _) () _ _

-- The hypothesis of General.okAll for ∗₁ over colC 2.
gd-col2 : Gd (colC 2) (Bc 2)
gd-col2 = rcq-col2
