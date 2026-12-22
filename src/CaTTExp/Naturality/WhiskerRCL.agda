------------------------------------------------------------------------
-- The whisker h ∗₀ α: RCq discharged by evaluation (ledger C1d).
--
-- `rcq-lwhisk : RCq LQ Bl`, for LQ = (w, x, h, y, f, g, α): the same
-- method as Naturality.WhiskerRC, for the gaps of Lw.Conn.
------------------------------------------------------------------------
module CaTTExp.Naturality.WhiskerRCL where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Naturality.Raw
open import CaTTExp.Naturality.General using (Kb; sizeTy; Kω; RCq; Gd)
open import CaTTExp.Naturality.Whisker using (LQ; Bl)
import CaTTExp.Naturality.Whisker as Wk
open import CaTTExp.Naturality.WhiskerRC using (isVar; rcST-1v; upB; upB-c; S7)
open import CaTTExp.RCProc.RcThmA using (chkA; rcST-2)
import CaTTExp.GraphFillerTotal as GT
open import CaTTExp.GlobularFiller using (module Lists)
open Lists using (listEq)

-- The gaps used, by `as` (α selected) and `hs` (h selected):
-- Lw.Conn's constructors.
okB : (as hs p14 p57 p86 p56 ga gb gab : Bool) → Bool
okB true  true  p14 p57 p86 p56 ga gb gab = p14 ∧ (p57 ∧ (p86 ∧ (ga ∧ gb)))
okB true  false p14 p57 p86 p56 ga gb gab = p14 ∧ (p56 ∧ (ga ∧ gb))
okB false hs    p14 p57 p86 p56 ga gb gab = gab

module G (Y : Sel) where
  Kq = Kb (sizeTy Bl)
  Δ  = Cyl.cylCtx Kq LQ Y
  D  = Cyl.gen Kq Y
  c  = Cyl.cohId Kω LQ Bl
  open Wk.Lw Kq Δ D

  pth : Tm → Tm → Bool
  pth u v = listEq (GT.path u) (GT.path v)

  ok : Bool
  ok = (isVar Wm ∧ isVar Y′) ∧ okB as hs (pth O1 O4) (pth O5 O7) (pth O8 O6) (pth O5 O6)
                                       (chkA Δ B3 (ac c) Λ⁻) (chkA Δ B3 Λ⁺ (bc c)) (chkA Δ B3 (ac c) (bc c))
    where Y′ = Wk.Lw.Y Kq Δ D

  private
    pr14 : ∀ {as hs a b c d e f g} → as ≡ true → T (okB as hs a b c d e f g) → T a
    pr14 {hs = true}  {a} refl h = ∧-fst {a} h
    pr14 {hs = false} {a} refl h = ∧-fst {a} h
    pr57 : ∀ {as hs a b c d e f g} → as ≡ true → hs ≡ true → T (okB as hs a b c d e f g) → T b
    pr57 {a = a} {b} refl refl h = ∧-fst {b} (∧-snd {a} h)
    pr86 : ∀ {as hs a b c d e f g} → as ≡ true → hs ≡ true → T (okB as hs a b c d e f g) → T c
    pr86 {a = a} {b} {c} refl refl h = ∧-fst {c} (∧-snd {b} (∧-snd {a} h))
    pr56 : ∀ {as hs a b c d e f g} → as ≡ true → hs ≡ false → T (okB as hs a b c d e f g) → T d
    pr56 {a = a} {d = d} refl refl h = ∧-fst {d} (∧-snd {a} h)
    pra : ∀ {as hs a b c d e f g} → as ≡ true → T (okB as hs a b c d e f g) → T e
    pra {hs = true}  {a} {b} {c} {d} {e} refl h = ∧-fst {e} (∧-snd {c} (∧-snd {b} (∧-snd {a} h)))
    pra {hs = false} {a} {b} {c} {d} {e} refl h = ∧-fst {e} (∧-snd {d} (∧-snd {a} h))
    prb : ∀ {as hs a b c d e f g} → as ≡ true → T (okB as hs a b c d e f g) → T f
    prb {hs = true}  {a} {b} {c} {d} {e} refl h = ∧-snd {e} (∧-snd {c} (∧-snd {b} (∧-snd {a} h)))
    prb {hs = false} {a} {b} {c} {d} {e} refl h = ∧-snd {e} (∧-snd {d} (∧-snd {a} h))
    prab : ∀ {as hs a b c d e f g} → as ≡ false → T (okB as hs a b c d e f g) → T g
    prab refl h = h

    V = isVar Wm ∧ isVar (Wk.Lw.Y Kq Δ D)

  lrc : T ok → LRC c
  lrc h (g-14 e₁)    da db = rcST-1v (∧-fst {V} h) (pr14 e₁ (∧-snd {V} h)) da db
  lrc h (g-57 e₁ e₂) da db = rcST-1v (∧-fst {V} h) (pr57 e₁ e₂ (∧-snd {V} h)) da db
  lrc h (g-86 e₁ e₂) da db = rcST-1v (∧-fst {V} h) (pr86 e₁ e₂ (∧-snd {V} h)) da db
  lrc h (g-56 e₁ e₂) da db = rcST-1v (∧-fst {V} h) (pr56 e₁ e₂ (∧-snd {V} h)) da db
  lrc h (g-a e₁)     da db = rcST-2 da db (pra e₁ (∧-snd {V} h))
  lrc h (g-b e₁)     da db = rcST-2 da db (prb e₁ (∧-snd {V} h))
  lrc h (g-ab e₁)    da db = rcST-2 da db (prab e₁ (∧-snd {V} h))

------------------------------------------------------------------------
-- All selections, by evaluation.

F : Sel → Bool
F Y = not (upB LQ Y ∧ anySel Y) ∨ G.ok Y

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

rcq-lwhisk : RCq LQ Bl
rcq-lwhisk (◇ ◂ b₁ ◂ b₂ ◂ b₃ ◂ b₄ ◂ b₅ ◂ b₆ ◂ b₇) refl up an =
  G.lrc Y (use (upB LQ Y ∧ anySel Y) (G.ok Y) (allF b₁ b₂ b₃ b₄ b₅ b₆ b₇) (∧-in (upB-c LQ Y up) an))
  where Y = S7 b₁ b₂ b₃ b₄ b₅ b₆ b₇
rcq-lwhisk (◇) () _ _
rcq-lwhisk (◇ ◂ _) () _ _
rcq-lwhisk (◇ ◂ _ ◂ _) () _ _
rcq-lwhisk (◇ ◂ _ ◂ _ ◂ _) () _ _
rcq-lwhisk (◇ ◂ _ ◂ _ ◂ _ ◂ _) () _ _
rcq-lwhisk (◇ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _) () _ _
rcq-lwhisk (◇ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _) () _ _
rcq-lwhisk (_ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _ ◂ _) () _ _

-- The hypothesis of General.okAll for this coherence.
gd-lwhisk : Gd LQ Bl
gd-lwhisk = rcq-lwhisk
