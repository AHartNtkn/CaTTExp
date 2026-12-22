------------------------------------------------------------------------
-- Whiskering a 2-cell by a 1-cell, on either side, and its laws
-- (ledger C1d, Theorem A piece A1; notes/rc-generator.md stage 3c).
--
-- For X : a ⇒ b over x → y,
--
--   rwG x y a b X z e = H_{0,1}[x, y, a, b, X, z, e]   (e : y → z)
--   lwG w x T y a b X = H_{1,0}[w, x, T, y, a, b, X]   (T : w → x)
--
-- are the column coherences with one whisker (RCProc.Whisker), typed
-- by `rw-wf`, `lw-wf`. Their laws, each one coherence over a fixed
-- pasting context in each direction, both sides full (checked by
-- evaluation), pulled back along any substitution:
--
--   rw-dist : rw (X ∗₁ Y) e ⇄ rw X e ∗₁ rw Y e     (and lw-dist)
--   rw-cong : Ans (X ⇛ X′) → Ans (rw X e ⇛ rw X′ e)  (and lw-cong)
--   rw-low  : rw of a low cell is low                (and lw-low)
------------------------------------------------------------------------
module CaTTExp.RCProc.WhiskerOps where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Derived using (idS; tm-ty; tm-ctx)
open import CaTTExp.RCProc.Eg using (vcomp)
open import CaTTExp.RCProc.Glue using (Ans)
open import CaTTExp.RCProc.Glue3 using (LowT; retarget)
open import CaTTExp.RCProc.Glue3Eqv using (Eqv)
open import CaTTExp.RCProc.NestSub using (cmC; cpC)
open import CaTTExp.RCProc.Column using (colCtx)
import CaTTExp.RCProc.Whisker as W

------------------------------------------------------------------------
-- The operations.

rwS : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Sub
rwS x y a b X z e = ⟨⟩ ,ₛ x ,ₛ y ,ₛ a ,ₛ b ,ₛ X ,ₛ z ,ₛ e

lwS : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Sub
lwS w x T y a b X = ⟨⟩ ,ₛ w ,ₛ x ,ₛ T ,ₛ y ,ₛ a ,ₛ b ,ₛ X

rwG rw⁻ rw⁺ : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
rwG x y a b X z e = W.Col.H 0 1 (rwS x y a b X z e)
rw⁻ x y a b X z e = cmC 0 1 [ rwS x y a b X z e ]tm
rw⁺ x y a b X z e = cpC 0 1 [ rwS x y a b X z e ]tm

lwG lw⁻ lw⁺ : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
lwG w x T y a b X = W.Col.H 1 0 (lwS w x T y a b X)
lw⁻ w x T y a b X = cmC 1 0 [ lwS w x T y a b X ]tm
lw⁺ w x T y a b X = cpC 1 0 [ lwS w x T y a b X ]tm

private
  bd2 : ∀ {Γ x y a b X} → Γ ⊢tm X ∶ arr (arr ⋆ x y) a b →
        (Γ ⊢tm x ∶ ⋆) × (Γ ⊢tm y ∶ ⋆) × (Γ ⊢tm a ∶ arr ⋆ x y) × (Γ ⊢tm b ∶ arr ⋆ x y)
  bd2 dX with tm-ty dX
  ... | arr-wf da db with tm-ty da
  ...   | arr-wf dx dy = dx , dy , da , db

  bd1 : ∀ {Γ x y f} → Γ ⊢tm f ∶ arr ⋆ x y → (Γ ⊢tm x ∶ ⋆) × (Γ ⊢tm y ∶ ⋆)
  bd1 df with tm-ty df
  ... | arr-wf dx dy = dx , dy

rwS-wf : ∀ {Γ x y a b X z e} → Γ ⊢tm X ∶ arr (arr ⋆ x y) a b → Γ ⊢tm e ∶ arr ⋆ y z →
         Γ ⊢sub rwS x y a b X z e ∶ colCtx 0 1
rwS-wf dX de =
  let (dx , dy , da , db) = bd2 dX in
  ,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dX)) dx) dy) da) db) dX) (snd (bd1 de))) de

lwS-wf : ∀ {Γ w x T y a b X} → Γ ⊢tm T ∶ arr ⋆ w x → Γ ⊢tm X ∶ arr (arr ⋆ x y) a b →
         Γ ⊢sub lwS w x T y a b X ∶ colCtx 1 0
lwS-wf dT dX =
  let (dx , dy , da , db) = bd2 dX in
  ,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dX)) (fst (bd1 dT))) dx) dT) dy) da) db) dX

rw-wf : ∀ {Γ x y a b X z e} → Γ ⊢tm X ∶ arr (arr ⋆ x y) a b → Γ ⊢tm e ∶ arr ⋆ y z →
        Γ ⊢tm rwG x y a b X z e ∶ arr (arr ⋆ x z) (rw⁻ x y a b X z e) (rw⁺ x y a b X z e)
rw-wf dX de = W.Col.H-wf 0 1 (rwS-wf dX de)

lw-wf : ∀ {Γ w x T y a b X} → Γ ⊢tm T ∶ arr ⋆ w x → Γ ⊢tm X ∶ arr (arr ⋆ x y) a b →
        Γ ⊢tm lwG w x T y a b X ∶ arr (arr ⋆ w y) (lw⁻ w x T y a b X) (lw⁺ w x T y a b X)
lw-wf dT dX = W.Col.H-wf 1 0 (lwS-wf dT dX)

------------------------------------------------------------------------
-- Distribution over vertical composition.

private
  A₁ : Ty
  A₁ = arr ⋆ (var 0) (var 1)

  -- x, y, f, g, X : f ⇒ g, h, Y : g ⇒ h, z, e : y → z
  Θr : Ctx
  Θr = ε ▸ ⋆ ▸ ⋆ ▸ A₁ ▸ A₁ ▸ arr A₁ (var 2) (var 3) ▸ A₁ ▸ arr A₁ (var 3) (var 5) ▸ ⋆ ▸ arr ⋆ (var 1) (var 7)

  vXY : Tm
  vXY = vcomp A₁ (var 2) (var 3) (var 5) (var 4) (var 6)

  Lr Rr : Tm
  Lr = rwG (var 0) (var 1) (var 2) (var 5) vXY (var 7) (var 8)
  Rr = vcomp (arr ⋆ (var 0) (var 7))
             (rw⁻ (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (var 8))
             (rw⁺ (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (var 8))
             (rw⁺ (var 0) (var 1) (var 3) (var 5) (var 6) (var 7) (var 8))
             (rwG (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (var 8))
             (rwG (var 0) (var 1) (var 3) (var 5) (var 6) (var 7) (var 8))

  Br : Ty
  Br = arr (arr ⋆ (var 0) (var 7)) (rw⁻ (var 0) (var 1) (var 2) (var 5) vXY (var 7) (var 8))
                                   (rw⁺ (var 0) (var 1) (var 2) (var 5) vXY (var 7) (var 8))

  dr⇒ = snd (from-just (infer Θr (coh Θr (arr Br Lr Rr) (idS 9))))
  dr⇐ = snd (from-just (infer Θr (coh Θr (arr Br Rr Lr) (idS 9))))

  -- w, x, T : w → x, y, f, g, X : f ⇒ g, h, Y : g ⇒ h
  A₂ : Ty
  A₂ = arr ⋆ (var 1) (var 3)

  Θl : Ctx
  Θl = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ A₂ ▸ A₂ ▸ arr A₂ (var 4) (var 5) ▸ A₂ ▸ arr A₂ (var 5) (var 7)

  wXY : Tm
  wXY = vcomp A₂ (var 4) (var 5) (var 7) (var 6) (var 8)

  Ll Rl : Tm
  Ll = lwG (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) wXY
  Rl = vcomp (arr ⋆ (var 0) (var 3))
             (lw⁻ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))
             (lw⁺ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))
             (lw⁺ (var 0) (var 1) (var 2) (var 3) (var 5) (var 7) (var 8))
             (lwG (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))
             (lwG (var 0) (var 1) (var 2) (var 3) (var 5) (var 7) (var 8))

  Bl : Ty
  Bl = arr (arr ⋆ (var 0) (var 3)) (lw⁻ (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) wXY)
                                   (lw⁺ (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) wXY)

  dl⇒ = snd (from-just (infer Θl (coh Θl (arr Bl Ll Rl) (idS 9))))
  dl⇐ = snd (from-just (infer Θl (coh Θl (arr Bl Rl Ll) (idS 9))))

rw-dist : ∀ {Γ x y f g h X Y z e} → Γ ⊢tm X ∶ arr (arr ⋆ x y) f g → Γ ⊢tm Y ∶ arr (arr ⋆ x y) g h →
          Γ ⊢tm e ∶ arr ⋆ y z →
          Eqv Γ (arr (arr ⋆ x z) (rw⁻ x y f h (vcomp (arr ⋆ x y) f g h X Y) z e) (rw⁺ x y f h (vcomp (arr ⋆ x y) f g h X Y) z e))
              (rwG x y f h (vcomp (arr ⋆ x y) f g h X Y) z e)
              (vcomp (arr ⋆ x z) (rw⁻ x y f g X z e) (rw⁺ x y f g X z e) (rw⁺ x y g h Y z e) (rwG x y f g X z e) (rwG x y g h Y z e))
rw-dist {Γ} {x} {y} {f} {g} {h} {X} {Y} {z} {e} dX dY de =
  (coh Θr (arr Br Lr Rr) σ , retarget dr⇒ sσ) , (coh Θr (arr Br Rr Lr) σ , retarget dr⇐ sσ)
  where
  σ = ⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ g ,ₛ X ,ₛ h ,ₛ Y ,ₛ z ,ₛ e
  b = bd2 dX
  sσ : Γ ⊢sub σ ∶ Θr
  sσ = ,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dX)) (fst b)) (fst (snd b)))
         (fst (snd (snd b)))) (snd (snd (snd b)))) dX) (snd (snd (snd (bd2 dY))))) dY) (snd (bd1 de))) de

lw-dist : ∀ {Γ w x T y f g h X Y} → Γ ⊢tm T ∶ arr ⋆ w x →
          Γ ⊢tm X ∶ arr (arr ⋆ x y) f g → Γ ⊢tm Y ∶ arr (arr ⋆ x y) g h →
          Eqv Γ (arr (arr ⋆ w y) (lw⁻ w x T y f h (vcomp (arr ⋆ x y) f g h X Y)) (lw⁺ w x T y f h (vcomp (arr ⋆ x y) f g h X Y)))
              (lwG w x T y f h (vcomp (arr ⋆ x y) f g h X Y))
              (vcomp (arr ⋆ w y) (lw⁻ w x T y f g X) (lw⁺ w x T y f g X) (lw⁺ w x T y g h Y) (lwG w x T y f g X) (lwG w x T y g h Y))
lw-dist {Γ} {w} {x} {T} {y} {f} {g} {h} {X} {Y} dT dX dY =
  (coh Θl (arr Bl Ll Rl) σ , retarget dl⇒ sσ) , (coh Θl (arr Bl Rl Ll) σ , retarget dl⇐ sσ)
  where
  σ = ⟨⟩ ,ₛ w ,ₛ x ,ₛ T ,ₛ y ,ₛ f ,ₛ g ,ₛ X ,ₛ h ,ₛ Y
  b = bd2 dX
  sσ : Γ ⊢sub σ ∶ Θl
  sσ = ,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dX)) (fst (bd1 dT))) (fst b)) dT)
         (fst (snd b))) (fst (snd (snd b)))) (snd (snd (snd b)))) dX) (snd (snd (snd (bd2 dY))))) dY

------------------------------------------------------------------------
-- Congruence in the 2-cell slot.

private
  -- x, y, f, g, X, X′ : f ⇒ g, Φ : X ⇛ X′, z, e : y → z
  Θcr : Ctx
  Θcr = ε ▸ ⋆ ▸ ⋆ ▸ A₁ ▸ A₁ ▸ arr A₁ (var 2) (var 3) ▸ arr A₁ (var 2) (var 3)
          ▸ arr (arr A₁ (var 2) (var 3)) (var 4) (var 5) ▸ ⋆ ▸ arr ⋆ (var 1) (var 7)

  Tcr : Ty
  Tcr = arr (arr (arr ⋆ (var 0) (var 7)) (rw⁻ (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (var 8))
                                         (rw⁺ (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (var 8)))
            (rwG (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (var 8))
            (rwG (var 0) (var 1) (var 2) (var 3) (var 5) (var 7) (var 8))

  dcr = snd (from-just (infer Θcr (coh Θcr Tcr (idS 9))))

  -- w, x, T, y, f, g, X, X′ : f ⇒ g, Φ : X ⇛ X′
  Θcl : Ctx
  Θcl = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ A₂ ▸ A₂ ▸ arr A₂ (var 4) (var 5) ▸ arr A₂ (var 4) (var 5)
          ▸ arr (arr A₂ (var 4) (var 5)) (var 6) (var 7)

  Tcl : Ty
  Tcl = arr (arr (arr ⋆ (var 0) (var 3)) (lw⁻ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))
                                         (lw⁺ (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)))
            (lwG (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))
            (lwG (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 7))

  dcl = snd (from-just (infer Θcl (coh Θcl Tcl (idS 9))))

  bd3 : ∀ {Γ B X X′ Φ} → Γ ⊢tm Φ ∶ arr B X X′ → (Γ ⊢tm X ∶ B) × (Γ ⊢tm X′ ∶ B)
  bd3 dΦ with tm-ty dΦ
  ... | arr-wf d d′ = d , d′

rw-cong : ∀ {Γ x y f g X X′ z e} → Ans Γ (arr (arr ⋆ x y) f g) X X′ → Γ ⊢tm e ∶ arr ⋆ y z →
          Ans Γ (arr (arr ⋆ x z) (rw⁻ x y f g X z e) (rw⁺ x y f g X z e)) (rwG x y f g X z e) (rwG x y f g X′ z e)
rw-cong {Γ} {x} {y} {f} {g} {X} {X′} {z} {e} (Φ , dΦ) de = coh Θcr Tcr σ , retarget dcr sσ
  where
  σ = ⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ g ,ₛ X ,ₛ X′ ,ₛ Φ ,ₛ z ,ₛ e
  dX = fst (bd3 dΦ)
  b = bd2 dX
  sσ : Γ ⊢sub σ ∶ Θcr
  sσ = ,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dX)) (fst b)) (fst (snd b)))
         (fst (snd (snd b)))) (snd (snd (snd b)))) dX) (snd (bd3 dΦ))) dΦ) (snd (bd1 de))) de

lw-cong : ∀ {Γ w x T y f g X X′} → Γ ⊢tm T ∶ arr ⋆ w x → Ans Γ (arr (arr ⋆ x y) f g) X X′ →
          Ans Γ (arr (arr ⋆ w y) (lw⁻ w x T y f g X) (lw⁺ w x T y f g X)) (lwG w x T y f g X) (lwG w x T y f g X′)
lw-cong {Γ} {w} {x} {T} {y} {f} {g} {X} {X′} dT (Φ , dΦ) = coh Θcl Tcl σ , retarget dcl sσ
  where
  σ = ⟨⟩ ,ₛ w ,ₛ x ,ₛ T ,ₛ y ,ₛ f ,ₛ g ,ₛ X ,ₛ X′ ,ₛ Φ
  dX = fst (bd3 dΦ)
  b = bd2 dX
  sσ : Γ ⊢sub σ ∶ Θcl
  sσ = ,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dX)) (fst (bd1 dT))) (fst b)) dT)
         (fst (snd b))) (fst (snd (snd b)))) (snd (snd (snd b)))) dX) (snd (bd3 dΦ))) dΦ

-- Both directions.
rw-congE : ∀ {Γ x y f g X X′ z e} → Eqv Γ (arr (arr ⋆ x y) f g) X X′ → Γ ⊢tm e ∶ arr ⋆ y z →
           Eqv Γ (arr (arr ⋆ x z) (rw⁻ x y f g X z e) (rw⁺ x y f g X z e)) (rwG x y f g X z e) (rwG x y f g X′ z e)
rw-congE (p , q) de = rw-cong p de , rw-cong q de

lw-congE : ∀ {Γ w x T y f g X X′} → Γ ⊢tm T ∶ arr ⋆ w x → Eqv Γ (arr (arr ⋆ x y) f g) X X′ →
           Eqv Γ (arr (arr ⋆ w y) (lw⁻ w x T y f g X) (lw⁺ w x T y f g X)) (lwG w x T y f g X) (lwG w x T y f g X′)
lw-congE dT (p , q) = lw-cong dT p , lw-cong dT q

------------------------------------------------------------------------
-- Whiskers of low cells are low.

open import CaTTExp.RCProc.Glue3 using (LowL; low⋆; low1)
open import CaTTExp.GraphFillerTotal.Chains using (∈-++; inj₁; inj₂)

private
  low-++ : ∀ {Γ} xs ys → LowL Γ xs → LowL Γ ys → LowL Γ (xs ++ ys)
  low-++ xs ys h k {i} q with ∈-++ {i} xs ys q
  ... | inj₁ r = h r
  ... | inj₂ r = k r

  low-[] : ∀ {Γ} → LowL Γ []
  low-[] ()

rw-low : ∀ {Γ x y a b X z e} → Γ ⊢tm X ∶ arr (arr ⋆ x y) a b → Γ ⊢tm e ∶ arr ⋆ y z →
         LowT Γ X → LowT Γ (rwG x y a b X z e)
rw-low {x = x} {y} {a} {b} {X} {z} {e} dX de lX =
  low-++ (((((([] ++ fvTm x) ++ fvTm y) ++ fvTm a) ++ fvTm b) ++ fvTm X) ++ fvTm z) (fvTm e)
    (low-++ ((((([] ++ fvTm x) ++ fvTm y) ++ fvTm a) ++ fvTm b) ++ fvTm X) (fvTm z)
      (low-++ (((([] ++ fvTm x) ++ fvTm y) ++ fvTm a) ++ fvTm b) (fvTm X)
        (low-++ ((([] ++ fvTm x) ++ fvTm y) ++ fvTm a) (fvTm b)
          (low-++ (([] ++ fvTm x) ++ fvTm y) (fvTm a)
            (low-++ ([] ++ fvTm x) (fvTm y) (low-++ [] (fvTm x) low-[] (low⋆ (fst bx) refl)) (low⋆ (fst (snd bx)) refl))
            (low1 (fst (snd (snd bx))) refl))
          (low1 (snd (snd (snd bx))) refl))
        lX)
      (low⋆ (snd (bd1 de)) refl))
    (low1 de refl)
  where bx = bd2 dX

lw-low : ∀ {Γ w x T y a b X} → Γ ⊢tm T ∶ arr ⋆ w x → Γ ⊢tm X ∶ arr (arr ⋆ x y) a b →
         LowT Γ X → LowT Γ (lwG w x T y a b X)
lw-low {w = w} {x} {T} {y} {a} {b} {X} dT dX lX =
  low-++ (((((([] ++ fvTm w) ++ fvTm x) ++ fvTm T) ++ fvTm y) ++ fvTm a) ++ fvTm b) (fvTm X)
    (low-++ ((((([] ++ fvTm w) ++ fvTm x) ++ fvTm T) ++ fvTm y) ++ fvTm a) (fvTm b)
      (low-++ (((([] ++ fvTm w) ++ fvTm x) ++ fvTm T) ++ fvTm y) (fvTm a)
        (low-++ ((([] ++ fvTm w) ++ fvTm x) ++ fvTm T) (fvTm y)
          (low-++ (([] ++ fvTm w) ++ fvTm x) (fvTm T)
            (low-++ ([] ++ fvTm w) (fvTm x) (low-++ [] (fvTm w) low-[] (low⋆ (fst (bd1 dT)) refl)) (low⋆ (fst bx) refl))
            (low1 dT refl))
          (low⋆ (fst (snd bx)) refl))
        (low1 (fst (snd (snd bx))) refl))
      (low1 (snd (snd (snd bx))) refl))
    lX
  where bx = bd2 dX
