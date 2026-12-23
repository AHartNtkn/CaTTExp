------------------------------------------------------------------------
-- S52(b4), uni_y item (iii): typing of the 3-cell toolkit
-- CaTTExp.Binder.Paste3 in any context, over BREP with BrepCoh, for
-- any side condition accepting pure CaTT's and any mark judgment.
--
-- Part 1: the derived composites Paste3 is made of, each a closed pure
-- coherence (CaTTExp.Derived) certified by the pure checker and typed
-- at its substitution (as BrepInitTPCoh does for 1- and 2-cells):
--   vR-wf  rwT 1 0   α ; β : f ⇒ h            (2-cells, vertical)
--   vL-wf  lwT 1 0   the same, left form
--   wR-wf  rwT 1 1   Φ ▹ β : α ; β ⇛ α′ ; β    (3-cell right-whiskered)
--   wL-wf  lwT 1 1   α ◃ Ψ : α ; β ⇛ α ; β′
--   v3-wf  rwT 2 0   Φ ; Ψ : α ⇛ γ            (3-cells, vertical)
------------------------------------------------------------------------

open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Derived as Dv
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM
open import CaTTExp.Naturality.DimOne using (K₁)

module CaTTExp.Binder.BrepInitTPPaste3
  (b : CBase) (shape : P.Ctx → Maybe P.Ctx)
  (side : Signature.Ctx (cohSig b shape) → Signature.Ty (cohSig b shape) →
          Signature.Tm (cohSig b shape) → Signature.Tm (cohSig b shape) → Bool)
  (mark : Signature.Ctx (cohSig b shape) → BM.Mark → Signature.Tm (cohSig b shape) → Bool)
  where

open CBase b
open Signature (cohSig b shape) hiding (K; _==K_; ==K-sound; ty; Valid; valid?)
open import CaTTExp.Binder.TypingWith (cohSig b shape) side mark
open import CaTTExp.Binder.PureEmbed (cohSig b shape) side mark
open import CaTTExp.Binder.BrepInitTPCoh b shape side mark using (tm-ctx; cohP)
import CaTTExp.Binder.Cyl (cohSig b shape) K₁ as Cy

module _ (sp : SidePure) where

  -- α ; β : f ⇒ h for α : f ⇒ g, β : g ⇒ h (f, g, h : x → y).
  vR-wf : ∀ {Γ x y f g h α β} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm y ∶ ⋆ →
          Γ ⊢tm f ∶ arr ⋆ x y → Γ ⊢tm g ∶ arr ⋆ x y → Γ ⊢tm h ∶ arr ⋆ x y →
          Γ ⊢tm α ∶ arr (arr ⋆ x y) f g → Γ ⊢tm β ∶ arr (arr ⋆ x y) g h →
          Γ ⊢tm Cy.rwT 1 0 α (arr (arr ⋆ x y) f g) h β ∶ arr (arr ⋆ x y) f h
  vR-wf dx dy df dg dh dα dβ =
    cohP sp (Dv.BK 1 0) _ _ _ tt tt tt tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dx)) dx tt) dy tt) df tt) dg tt) dα tt) dh tt) dβ tt)

  -- The left form: a ; b : s ⇒ t for a : s ⇒ m, b : m ⇒ t.
  vL-wf : ∀ {Γ x y s m t a b′} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm y ∶ ⋆ →
          Γ ⊢tm s ∶ arr ⋆ x y → Γ ⊢tm m ∶ arr ⋆ x y → Γ ⊢tm t ∶ arr ⋆ x y →
          Γ ⊢tm a ∶ arr (arr ⋆ x y) s m → Γ ⊢tm b′ ∶ arr (arr ⋆ x y) m t →
          Γ ⊢tm Cy.lwT 1 0 a s b′ (arr (arr ⋆ x y) m t) ∶ arr (arr ⋆ x y) s t
  vL-wf dx dy ds dm dt da db =
    cohP sp (Dv.LK 1 0) _ _ _ tt tt tt tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dx)) dx tt) dy tt) ds tt) dm tt) da tt) dt tt) db tt)

  -- Φ ▹ β : α ; β ⇛ α′ ; β for Φ : α ⇛ α′ (α, α′ : f ⇒ g), β : g ⇒ h.
  wR-wf : ∀ {Γ x y f g h α α′ Φ β} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm y ∶ ⋆ →
          Γ ⊢tm f ∶ arr ⋆ x y → Γ ⊢tm g ∶ arr ⋆ x y →
          Γ ⊢tm α ∶ arr (arr ⋆ x y) f g → Γ ⊢tm α′ ∶ arr (arr ⋆ x y) f g →
          Γ ⊢tm Φ ∶ arr (arr (arr ⋆ x y) f g) α α′ →
          Γ ⊢tm h ∶ arr ⋆ x y → Γ ⊢tm β ∶ arr (arr ⋆ x y) g h →
          Γ ⊢tm Cy.rwT 1 1 Φ (arr (arr (arr ⋆ x y) f g) α α′) h β
            ∶ arr (arr (arr ⋆ x y) f h) (Cy.rwT 1 0 α (arr (arr ⋆ x y) f g) h β) (Cy.rwT 1 0 α′ (arr (arr ⋆ x y) f g) h β)
  wR-wf dx dy df dg dα dα′ dΦ dh dβ =
    cohP sp (Dv.BK 1 1) _ _ _ tt tt tt tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dx)) dx tt) dy tt) df tt) dg tt) dα tt) dα′ tt) dΦ tt) dh tt) dβ tt)

  -- a ◃ Ψ : a ; β ⇛ a ; β′ for a : s ⇒ m, Ψ : β ⇛ β′ (β, β′ : m ⇒ t).
  wL-wf : ∀ {Γ x y s m t a β β′ Ψ} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm y ∶ ⋆ →
          Γ ⊢tm s ∶ arr ⋆ x y → Γ ⊢tm m ∶ arr ⋆ x y → Γ ⊢tm a ∶ arr (arr ⋆ x y) s m →
          Γ ⊢tm t ∶ arr ⋆ x y →
          Γ ⊢tm β ∶ arr (arr ⋆ x y) m t → Γ ⊢tm β′ ∶ arr (arr ⋆ x y) m t →
          Γ ⊢tm Ψ ∶ arr (arr (arr ⋆ x y) m t) β β′ →
          Γ ⊢tm Cy.lwT 1 1 a s Ψ (arr (arr (arr ⋆ x y) m t) β β′)
            ∶ arr (arr (arr ⋆ x y) s t) (Cy.lwT 1 0 a s β (arr (arr ⋆ x y) m t)) (Cy.lwT 1 0 a s β′ (arr (arr ⋆ x y) m t))
  wL-wf dx dy ds dm da dt dβ dβ′ dΨ =
    cohP sp (Dv.LK 1 1) _ _ _ tt tt tt tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dx)) dx tt) dy tt) ds tt) dm tt) da tt) dt tt) dβ tt) dβ′ tt) dΨ tt)

  -- Φ ; Ψ : α ⇛ γ for Φ : α ⇛ β, Ψ : β ⇛ γ (α, β, γ : f ⇒ g).
  v3-wf : ∀ {Γ x y f g α β γ Φ Ψ} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm y ∶ ⋆ →
          Γ ⊢tm f ∶ arr ⋆ x y → Γ ⊢tm g ∶ arr ⋆ x y →
          Γ ⊢tm α ∶ arr (arr ⋆ x y) f g → Γ ⊢tm β ∶ arr (arr ⋆ x y) f g →
          Γ ⊢tm Φ ∶ arr (arr (arr ⋆ x y) f g) α β →
          Γ ⊢tm γ ∶ arr (arr ⋆ x y) f g → Γ ⊢tm Ψ ∶ arr (arr (arr ⋆ x y) f g) β γ →
          Γ ⊢tm Cy.rwT 2 0 Φ (arr (arr (arr ⋆ x y) f g) α β) γ Ψ ∶ arr (arr (arr ⋆ x y) f g) α γ
  v3-wf dx dy df dg dα dβ dΦ dγ dΨ =
    cohP sp (Dv.BK 2 0) _ _ _ tt tt tt tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dx)) dx tt) dy tt) df tt) dg tt) dα tt) dβ tt) dΦ tt) dγ tt) dΨ tt)

------------------------------------------------------------------------
-- Part 2: composites of a chain along a tree (Paste3.ev).

import CaTTExp.Binder.Paste3 (cohSig b shape) as P3
open P3 using (E; lf; vR; vL; Leaf; leaf; lt; lu; nthL; ev; trm; C3; c3; ct; cs; cu; h0; h1; ty3)

-- A tree over the chain ls whose leaves compose: its composite runs
-- from s to t.
data Tree (Γ : Ctx) (x y : Tm) (ls : List Leaf) : E → Tm → Tm → Set where
  tlf : ∀ i → Γ ⊢tm Leaf.ls (nthL ls i) ∶ arr ⋆ x y → Γ ⊢tm lu (nthL ls i) ∶ arr ⋆ x y →
        Γ ⊢tm lt (nthL ls i) ∶ arr (arr ⋆ x y) (Leaf.ls (nthL ls i)) (lu (nthL ls i)) →
        Tree Γ x y ls (lf i) (Leaf.ls (nthL ls i)) (lu (nthL ls i))
  tR : ∀ {e₁ e₂ s m t} → Tree Γ x y ls e₁ s m → Tree Γ x y ls e₂ m t → Tree Γ x y ls (vR e₁ e₂) s t
  tL : ∀ {e₁ e₂ s m t} → Tree Γ x y ls e₁ s m → Tree Γ x y ls e₂ m t → Tree Γ x y ls (vL e₁ e₂) s t

record EvOK (Γ : Ctx) (x y : Tm) (ls : List Leaf) (e : E) (s t : Tm) : Set where
  field
    src : fst (snd (ev x y ls e)) ≡ s
    tgt : snd (snd (ev x y ls e)) ≡ t
    ds  : Γ ⊢tm s ∶ arr ⋆ x y
    dt  : Γ ⊢tm t ∶ arr ⋆ x y
    dc  : Γ ⊢tm trm (ev x y ls e) ∶ arr (arr ⋆ x y) s t

module _ (sp : SidePure) {Γ : Ctx} {x y : Tm} (dx : Γ ⊢tm x ∶ ⋆) (dy : Γ ⊢tm y ∶ ⋆) where

  ev-ok : ∀ {ls e s t} → Tree Γ x y ls e s t → EvOK Γ x y ls e s t
  ev-ok (tlf i ds dt dc) = record { src = refl ; tgt = refl ; ds = ds ; dt = dt ; dc = dc }
  ev-ok {ls} (tR {e₁} {e₂} {s} {m} {t} T₁ T₂) with ev-ok T₁ | ev-ok T₂
  ... | o₁ | o₂ = record { src = EvOK.src o₁ ; tgt = EvOK.tgt o₂ ; ds = EvOK.ds o₁ ; dt = EvOK.dt o₂ ; dc = d }
    where
    d : Γ ⊢tm Cy.rwT 1 0 (trm (ev x y ls e₁)) (arr (arr ⋆ x y) (fst (snd (ev x y ls e₁))) (snd (snd (ev x y ls e₁))))
                         (snd (snd (ev x y ls e₂))) (trm (ev x y ls e₂)) ∶ arr (arr ⋆ x y) s t
    d rewrite EvOK.src o₁ | EvOK.tgt o₁ | EvOK.tgt o₂ =
      vR-wf sp dx dy (EvOK.ds o₁) (EvOK.dt o₁) (EvOK.dt o₂) (EvOK.dc o₁) (EvOK.dc o₂)
  ev-ok {ls} (tL {e₁} {e₂} {s} {m} {t} T₁ T₂) with ev-ok T₁ | ev-ok T₂
  ... | o₁ | o₂ = record { src = EvOK.src o₁ ; tgt = EvOK.tgt o₂ ; ds = EvOK.ds o₁ ; dt = EvOK.dt o₂ ; dc = d }
    where
    d : Γ ⊢tm Cy.lwT 1 0 (trm (ev x y ls e₁)) (fst (snd (ev x y ls e₁))) (trm (ev x y ls e₂))
                         (arr (arr ⋆ x y) (snd (snd (ev x y ls e₁))) (snd (snd (ev x y ls e₂)))) ∶ arr (arr ⋆ x y) s t
    d rewrite EvOK.src o₁ | EvOK.tgt o₁ | EvOK.tgt o₂ =
      vL-wf sp dx dy (EvOK.ds o₁) (EvOK.dt o₁) (EvOK.dt o₂) (EvOK.dc o₁) (EvOK.dc o₂)

------------------------------------------------------------------------
-- Part 3: well-typed 3-cells with their boundaries; vertical
-- composites; whiskering into a tree.

open P3 using (Dir′; L′; R′; whisk; gstep; vc3; vcs)

record C3OK (Γ : Ctx) (x y : Tm) (c : C3) : Set where
  field
    d0  : Γ ⊢tm h0 c ∶ arr ⋆ x y
    d1  : Γ ⊢tm h1 c ∶ arr ⋆ x y
    dcs : Γ ⊢tm cs c ∶ arr (arr ⋆ x y) (h0 c) (h1 c)
    dcu : Γ ⊢tm cu c ∶ arr (arr ⋆ x y) (h0 c) (h1 c)
    dct : Γ ⊢tm ct c ∶ ty3 x y c

-- (It covers whisk's fall-through clause only at the empty path; the
-- other fall-through cases are misuse.)
-- Where a 3-cell is whiskered in: the path through the tree, the
-- hole's endpoints a, b and the whole's s, t.
data WP (Γ : Ctx) (x y : Tm) (ls : List Leaf) : E → List Dir′ → Tm → Tm → Tm → Tm → Set where
  hereF : ∀ {i a b} → WP Γ x y ls (lf i) [] a b a b
  hereR : ∀ {e₁ e₂ a b} → WP Γ x y ls (vR e₁ e₂) [] a b a b
  hereL : ∀ {e₁ e₂ a b} → WP Γ x y ls (vL e₁ e₂) [] a b a b
  goR : ∀ {e₁ e₂ p a b s m t} → WP Γ x y ls e₁ p a b s m → Tree Γ x y ls e₂ m t →
        WP Γ x y ls (vR e₁ e₂) (L′ ∷ p) a b s t
  goL : ∀ {e₁ e₂ p a b s m t} → Tree Γ x y ls e₁ s m → WP Γ x y ls e₂ p a b m t →
        WP Γ x y ls (vL e₁ e₂) (R′ ∷ p) a b s t

module _ (sp : SidePure) {Γ : Ctx} {x y : Tm} (dx : Γ ⊢tm x ∶ ⋆) (dy : Γ ⊢tm y ∶ ⋆) where

  -- Φ ; Ψ, when Ψ starts where Φ ends.
  vc3-ok : ∀ {Φ Ψ} → C3OK Γ x y Φ → C3OK Γ x y Ψ →
           cs Ψ ≡ cu Φ → h0 Ψ ≡ h0 Φ → h1 Ψ ≡ h1 Φ → C3OK Γ x y (vc3 x y Φ Ψ)
  vc3-ok {Φ} {Ψ} oΦ oΨ e₁ e₂ e₃ = record
    { d0 = C3OK.d0 oΦ ; d1 = C3OK.d1 oΦ ; dcs = C3OK.dcs oΦ ; dcu = dcu′ ; dct = dct′ }
    where
    dcu′ : Γ ⊢tm cu Ψ ∶ arr (arr ⋆ x y) (h0 Φ) (h1 Φ)
    dcu′ = subst (λ z → Γ ⊢tm cu Ψ ∶ z) (cong₂ (λ p q → arr (arr ⋆ x y) p q) e₂ e₃) (C3OK.dcu oΨ)
    dΨ : Γ ⊢tm ct Ψ ∶ arr (arr (arr ⋆ x y) (h0 Φ) (h1 Φ)) (cu Φ) (cu Ψ)
    dΨ = subst (λ z → Γ ⊢tm ct Ψ ∶ z)
           (trans (cong (λ p → arr (arr (arr ⋆ x y) (h0 Ψ) (h1 Ψ)) p (cu Ψ)) e₁)
                  (cong₂ (λ p q → arr (arr (arr ⋆ x y) p q) (cu Φ) (cu Ψ)) e₂ e₃))
           (C3OK.dct oΨ)
    dct′ = v3-wf sp dx dy (C3OK.d0 oΦ) (C3OK.d1 oΦ) (C3OK.dcs oΦ) (C3OK.dcu oΦ) (C3OK.dct oΦ) dcu′ dΨ

  -- Φ whiskered into a tree along a path.
  record WOK (c : C3) (s t : Tm) : Set where
    field
      ok  : C3OK Γ x y c
      e0  : h0 c ≡ s
      e1  : h1 c ≡ t

  whisk-ok : ∀ {ls e p Φ s t} → C3OK Γ x y Φ → WP Γ x y ls e p (h0 Φ) (h1 Φ) s t →
             WOK (whisk x y ls e p Φ) s t
  whisk-ok oΦ hereF = record { ok = oΦ ; e0 = refl ; e1 = refl }
  whisk-ok oΦ hereR = record { ok = oΦ ; e0 = refl ; e1 = refl }
  whisk-ok oΦ hereL = record { ok = oΦ ; e0 = refl ; e1 = refl }
  whisk-ok {ls} {vR e₁ e₂} {L′ ∷ p} {Φ} {s} {t} oΦ (goR {m = m} w T₂) =
    record { ok = record { d0 = C3OK.d0 oΨ ; d1 = subst (λ z → Γ ⊢tm z ∶ arr ⋆ x y) (sym (EvOK.tgt o₂)) (EvOK.dt o₂)
                         ; dcs = dcs′ ; dcu = dcu′ ; dct = dct′ }
           ; e0 = WOK.e0 r ; e1 = EvOK.tgt o₂ }
    where
    r = whisk-ok oΦ w
    Ψ = whisk x y ls e₁ p Φ
    oΨ = WOK.ok r
    o₂ = ev-ok sp dx dy T₂
    bb = trm (ev x y ls e₂)
    tt′ = snd (snd (ev x y ls e₂))
    dβ : Γ ⊢tm bb ∶ arr (arr ⋆ x y) (h1 Ψ) tt′
    dβ = subst (λ z → Γ ⊢tm bb ∶ z) (cong₂ (λ p q → arr (arr ⋆ x y) p q) (sym (WOK.e1 r)) (sym (EvOK.tgt o₂))) (EvOK.dc o₂)
    dh : Γ ⊢tm tt′ ∶ arr ⋆ x y
    dh = subst (λ z → Γ ⊢tm z ∶ arr ⋆ x y) (sym (EvOK.tgt o₂)) (EvOK.dt o₂)
    dcs′ = vR-wf sp dx dy (C3OK.d0 oΨ) (C3OK.d1 oΨ) dh (C3OK.dcs oΨ) dβ
    dcu′ = vR-wf sp dx dy (C3OK.d0 oΨ) (C3OK.d1 oΨ) dh (C3OK.dcu oΨ) dβ
    dct′ = wR-wf sp dx dy (C3OK.d0 oΨ) (C3OK.d1 oΨ) (C3OK.dcs oΨ) (C3OK.dcu oΨ) (C3OK.dct oΨ) dh dβ
  whisk-ok {ls} {vL e₁ e₂} {R′ ∷ p} {Φ} {s} {t} oΦ (goL {m = m} T₁ w) =
    record { ok = record { d0 = subst (λ z → Γ ⊢tm z ∶ arr ⋆ x y) (sym (EvOK.src o₁)) (EvOK.ds o₁) ; d1 = C3OK.d1 oΨ
                         ; dcs = dcs′ ; dcu = dcu′ ; dct = dct′ }
           ; e0 = EvOK.src o₁ ; e1 = WOK.e1 r }
    where
    r = whisk-ok oΦ w
    Ψ = whisk x y ls e₂ p Φ
    oΨ = WOK.ok r
    o₁ = ev-ok sp dx dy T₁
    aa = trm (ev x y ls e₁)
    ss = fst (snd (ev x y ls e₁))
    ds′ : Γ ⊢tm ss ∶ arr ⋆ x y
    ds′ = subst (λ z → Γ ⊢tm z ∶ arr ⋆ x y) (sym (EvOK.src o₁)) (EvOK.ds o₁)
    dα : Γ ⊢tm aa ∶ arr (arr ⋆ x y) ss (h0 Ψ)
    dα = subst (λ z → Γ ⊢tm aa ∶ z) (cong₂ (λ p q → arr (arr ⋆ x y) p q) (sym (EvOK.src o₁)) (sym (WOK.e0 r))) (EvOK.dc o₁)
    dcs′ = vL-wf sp dx dy ds′ (C3OK.d0 oΨ) (C3OK.d1 oΨ) dα (C3OK.dcs oΨ)
    dcu′ = vL-wf sp dx dy ds′ (C3OK.d0 oΨ) (C3OK.d1 oΨ) dα (C3OK.dcu oΨ)
    dct′ = wL-wf sp dx dy ds′ (C3OK.d0 oΨ) dα (C3OK.d1 oΨ) (C3OK.dcs oΨ) (C3OK.dcu oΨ) (C3OK.dct oΨ)

  -- gstep: the whiskered cell, its target restated as the composite of
  -- the new chain ls′ along e′ (which the caller shows equal).
  gstep-ok : ∀ {ls e p Φ s t ls′ e′} → C3OK Γ x y Φ → WP Γ x y ls e p (h0 Φ) (h1 Φ) s t →
             cu (whisk x y ls e p Φ) ≡ trm (ev x y ls′ e′) →
             WOK (gstep x y ls e p Φ ls′ e′) s t
  gstep-ok {ls} {e} {p} {Φ} {ls′ = ls′} {e′} oΦ w q =
    record { ok = record { d0 = C3OK.d0 o ; d1 = C3OK.d1 o ; dcs = C3OK.dcs o
                         ; dcu = subst (λ z → Γ ⊢tm z ∶ _) q (C3OK.dcu o)
                         ; dct = subst (λ z → Γ ⊢tm ct (whisk x y ls e p Φ) ∶ arr _ (cs (whisk x y ls e p Φ)) z) q (C3OK.dct o) }
           ; e0 = WOK.e0 r ; e1 = WOK.e1 r }
    where
    r = whisk-ok oΦ w
    o = WOK.ok r

  -- A list of 3-cells, each starting where the previous one ends, in
  -- the hom between the 1-cells a and b.
  data VCh (a b : Tm) : Tm → List C3 → Set where
    vnil  : ∀ {u} → VCh a b u []
    vcons : ∀ {u c rest} → C3OK Γ x y c → cs c ≡ u → h0 c ≡ a → h1 c ≡ b →
            VCh a b (cu c) rest → VCh a b u (c ∷ rest)

  vcs-ok : ∀ {acc rest} → C3OK Γ x y acc → VCh (h0 acc) (h1 acc) (cu acc) rest →
           C3OK Γ x y (vcs x y acc rest) × (h0 (vcs x y acc rest) ≡ h0 acc) × (h1 (vcs x y acc rest) ≡ h1 acc)
  vcs-ok o vnil = o , refl , refl
  vcs-ok {acc} o (vcons {c = c} oc p q r ch) =
    vcs-ok (vc3-ok o oc p q r) ch
