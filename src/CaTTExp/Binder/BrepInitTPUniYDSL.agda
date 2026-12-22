------------------------------------------------------------------------
-- S52(b4), uni_y item (iii): typing of the cell DSL that
-- CaTTExp.Binder.BrepUniYGenG builds uni_y's generic cell with, in any
-- context, over BREP with BrepCoh, for any side condition accepting
-- pure CaTT's (SidePure) and any mark judgment.
--
-- O1 (a 1-cell with its endpoints) and O2 (a 2-cell with its endpoints
-- and boundary 1-cells) are typed when every component is (`O1OK`,
-- `O2OK`). Composition ⨾, vertical composition ∙, the whiskers ▹ and ◃,
-- the associators asL/asR, identities idO/id2 and the unitors luO/ruO
-- preserve that, given that the pieces meet. Each is a closed pure
-- coherence, certified by the pure checker (by computation) and
-- embedded; only its substitution is typed in Γ.
--
-- `lc-ok` types a local coherence (`lc`) whose statement the pure
-- checker accepts (BrepInitTPAuto.autoB, tt at a concrete statement).
-- Every `lc`/`lcB`-built local coherence of BrepUniYGenG is typed through
-- it here (the end conversions cb/ca are not lc-built and are not here), each with its certificate tt; `lcB-ok` types the forward and
-- reverse pair (`BiOK`). The n-ary distributivity cell `rwDistNB` has a
-- statement depending on the list length, so it is typed at the lengths
-- BrepUniYGenG uses (2, 3, 4, 6; `rwDistN2-ok` .. `rwDistN6-ok`), not
-- for every length.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Derived as Dv
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM
import CaTTExp.Binder.BrepUniYMemoG as MG

module CaTTExp.Binder.BrepInitTPUniYDSL
  (b : CBase) (shape : P.Ctx → Maybe P.Ctx)
  (side : Signature.Ctx (cohSig b shape) → Signature.Ty (cohSig b shape) →
          Signature.Tm (cohSig b shape) → Signature.Tm (cohSig b shape) → Bool)
  (mark : Signature.Ctx (cohSig b shape) → BM.Mark → Signature.Tm (cohSig b shape) → Bool)
  (Δ : Signature.Ctx (cohSig b shape)) (yE : Nat) (Γ₀ : Signature.Ctx (cohSig b shape)) (M : MG.Memo b shape)
  where

open CBase b
open Signature (cohSig b shape) hiding (K; _==K_; ==K-sound; ty; Valid; valid?)
open import CaTTExp.Binder.TypingWith (cohSig b shape) side mark
open import CaTTExp.Binder.PureEmbed (cohSig b shape) side mark using (SidePure)
open import CaTTExp.Binder.BrepInitTPCoh b shape side mark using (tm-ctx; cohP; comp-wf; lu-wf; ru-wf; idT-wf; whisk-wf)
open import CaTTExp.Binder.BrepInitTPPaste3 b shape side mark using (vR-wf)
import CaTTExp.Binder.BrepUniYGenG b shape Δ yE Γ₀ M as GG
open GG using (O1; o1; O2; o2; ty1; ty2; _⨾_; _∙_; _▹_; _◃_; asL; asR; idO; id2; luO; ruO)
open O1; open O2
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Binder.Cyl (cohSig b shape) K₁ as Cy
open CohConstruction K _==K_ ==K-sound top? shape using (c1; aLR; aRL)

record O1OK (Γ : Ctx) (f : O1) : Set where
  field
    dx : Γ ⊢tm x f ∶ ⋆
    dy : Γ ⊢tm y f ∶ ⋆
    df : Γ ⊢tm tm f ∶ ty1 f

record O2OK (Γ : Ctx) (α : O2) : Set where
  field
    dx : Γ ⊢tm x α ∶ ⋆
    dy : Γ ⊢tm y α ∶ ⋆
    ds : Γ ⊢tm s α ∶ arr ⋆ (x α) (y α)
    dt : Γ ⊢tm t α ∶ arr ⋆ (x α) (y α)
    dα : Γ ⊢tm tm α ∶ ty2 α

private
  pv : Nat → P.Tm
  pv = P.var
  pc1 : P.Tm → P.Tm → P.Tm → P.Tm → P.Tm → P.Tm
  pc1 a c z f g = P.coh (Dv.BK 0 0) (Dv.wK 0 0) (Dv.dskSub f (P.arr P.⋆ a c) P.,ₛ z P.,ₛ g)
  pC3 : P.Ctx
  pC3 = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (pv 0) (pv 1) P.▸ P.⋆ P.▸ P.arr P.⋆ (pv 1) (pv 3) P.▸ P.⋆
          P.▸ P.arr P.⋆ (pv 3) (pv 5)
  pL pR : P.Tm
  pL = pc1 (pv 0) (pv 3) (pv 5) (pc1 (pv 0) (pv 1) (pv 3) (pv 2) (pv 4)) (pv 6)
  pR = pc1 (pv 0) (pv 1) (pv 5) (pv 2) (pc1 (pv 1) (pv 3) (pv 5) (pv 4) (pv 6))
  PC1 : P.Ctx
  PC1 = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (pv 0) (pv 1)

  tyEq : ∀ {Γ t A B} → A ≡ B → Γ ⊢tm t ∶ A → Γ ⊢tm t ∶ B
  tyEq refl d = d

module _ (sp : SidePure) where

  -- h ◃ α : h ; a ⇒ h ; b, for h : x → s, α : a ⇒ b (a, b : s → t).
  lwh-wf : ∀ {Γ x s t a b′ h α} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm s ∶ ⋆ → Γ ⊢tm t ∶ ⋆ →
           Γ ⊢tm h ∶ arr ⋆ x s → Γ ⊢tm a ∶ arr ⋆ s t → Γ ⊢tm b′ ∶ arr ⋆ s t →
           Γ ⊢tm α ∶ arr (arr ⋆ s t) a b′ →
           Γ ⊢tm Cy.lwT 0 1 h x α (arr (arr ⋆ s t) a b′)
             ∶ arr (arr ⋆ x t) (c1 x s t h a) (c1 x s t h b′)
  lwh-wf dx ds dt dh da db dα =
    cohP sp (Dv.LK 0 1) _ _ _ tt tt tt tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dx)) dx tt) ds tt) dh tt) dt tt) da tt) db tt) dα tt)

  aL-wf : ∀ {Γ x0 x1 x2 x3 f g k} → Γ ⊢tm x0 ∶ ⋆ → Γ ⊢tm x1 ∶ ⋆ → Γ ⊢tm x2 ∶ ⋆ → Γ ⊢tm x3 ∶ ⋆ →
          Γ ⊢tm f ∶ arr ⋆ x0 x1 → Γ ⊢tm g ∶ arr ⋆ x1 x2 → Γ ⊢tm k ∶ arr ⋆ x2 x3 →
          Γ ⊢tm aLR x0 x1 x2 x3 f g k
            ∶ arr (arr ⋆ x0 x3) (c1 x0 x2 x3 (c1 x0 x1 x2 f g) k) (c1 x0 x1 x3 f (c1 x1 x2 x3 g k))
  aL-wf d0 d1 d2 d3 df dg dk =
    cohP sp pC3 (P.arr P.⋆ (pv 0) (pv 5)) pL pR tt tt tt tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx d0)) d0 tt) d1 tt) df tt) d2 tt) dg tt) d3 tt) dk tt)

  aR-wf : ∀ {Γ x0 x1 x2 x3 f g k} → Γ ⊢tm x0 ∶ ⋆ → Γ ⊢tm x1 ∶ ⋆ → Γ ⊢tm x2 ∶ ⋆ → Γ ⊢tm x3 ∶ ⋆ →
          Γ ⊢tm f ∶ arr ⋆ x0 x1 → Γ ⊢tm g ∶ arr ⋆ x1 x2 → Γ ⊢tm k ∶ arr ⋆ x2 x3 →
          Γ ⊢tm aRL x0 x1 x2 x3 f g k
            ∶ arr (arr ⋆ x0 x3) (c1 x0 x1 x3 f (c1 x1 x2 x3 g k)) (c1 x0 x2 x3 (c1 x0 x1 x2 f g) k)
  aR-wf d0 d1 d2 d3 df dg dk =
    cohP sp pC3 (P.arr P.⋆ (pv 0) (pv 5)) pR pL tt tt tt tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx d0)) d0 tt) d1 tt) df tt) d2 tt) dg tt) d3 tt) dk tt)

  id2-wf : ∀ {Γ x y f} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm y ∶ ⋆ → Γ ⊢tm f ∶ arr ⋆ x y →
           Γ ⊢tm tm (id2 (o1 f x y)) ∶ arr (arr ⋆ x y) f f
  id2-wf dx dy df =
    cohP sp PC1 (P.arr P.⋆ (pv 0) (pv 1)) (pv 2) (pv 2) tt tt tt tt
      (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dx)) dx tt) dy tt) df tt)

  -- The DSL's operations preserve typing, given that the pieces meet.
  module _ {Γ : Ctx} where
    ⨾-ok : ∀ {f g} → O1OK Γ f → O1OK Γ g → y f ≡ x g → O1OK Γ (f ⨾ g)
    ⨾-ok {o1 _ _ _} {o1 _ _ _} of og refl = record
      { dx = O1OK.dx of ; dy = O1OK.dy og
      ; df = comp-wf sp (O1OK.dx of) (O1OK.dy of) (O1OK.dy og) (O1OK.df of) (O1OK.df og) }

    ∙-ok : ∀ {α β} → O2OK Γ α → O2OK Γ β → x β ≡ x α → y β ≡ y α → s β ≡ t α → O2OK Γ (α ∙ β)
    ∙-ok {o2 _ _ _ _ _} {o2 _ _ _ _ _} oα oβ refl refl refl = record
      { dx = O2OK.dx oα ; dy = O2OK.dy oα ; ds = O2OK.ds oα ; dt = O2OK.dt oβ
      ; dα = vR-wf sp (O2OK.dx oα) (O2OK.dy oα) (O2OK.ds oα) (O2OK.dt oα) (O2OK.dt oβ) (O2OK.dα oα) (O2OK.dα oβ) }

    ▹-ok : ∀ {α h} → O2OK Γ α → O1OK Γ h → x h ≡ y α → O2OK Γ (α ▹ h)
    ▹-ok {o2 _ _ _ _ _} {o1 _ _ _} oα oh refl = record
      { dx = O2OK.dx oα ; dy = O1OK.dy oh
      ; ds = comp-wf sp (O2OK.dx oα) (O2OK.dy oα) (O1OK.dy oh) (O2OK.ds oα) (O1OK.df oh)
      ; dt = comp-wf sp (O2OK.dx oα) (O2OK.dy oα) (O1OK.dy oh) (O2OK.dt oα) (O1OK.df oh)
      ; dα = whisk-wf sp (O2OK.dx oα) (O2OK.dy oα) (O1OK.dy oh) (O2OK.ds oα) (O2OK.dt oα) (O2OK.dα oα) (O1OK.df oh) }

    ◃-ok : ∀ {h α} → O1OK Γ h → O2OK Γ α → y h ≡ x α → O2OK Γ (h ◃ α)
    ◃-ok {o1 _ _ _} {o2 _ _ _ _ _} oh oα refl = record
      { dx = O1OK.dx oh ; dy = O2OK.dy oα
      ; ds = comp-wf sp (O1OK.dx oh) (O2OK.dx oα) (O2OK.dy oα) (O1OK.df oh) (O2OK.ds oα)
      ; dt = comp-wf sp (O1OK.dx oh) (O2OK.dx oα) (O2OK.dy oα) (O1OK.df oh) (O2OK.dt oα)
      ; dα = lwh-wf (O1OK.dx oh) (O2OK.dx oα) (O2OK.dy oα) (O1OK.df oh) (O2OK.ds oα) (O2OK.dt oα) (O2OK.dα oα) }

    asL-ok : ∀ {f g k} → O1OK Γ f → O1OK Γ g → O1OK Γ k → y f ≡ x g → y g ≡ x k → O2OK Γ (asL f g k)
    asL-ok {o1 _ _ _} {o1 _ _ _} {o1 _ _ _} of og ok refl refl = record
      { dx = O1OK.dx of ; dy = O1OK.dy ok ; ds = O1OK.df (⨾-ok (⨾-ok of og refl) ok refl)
      ; dt = O1OK.df (⨾-ok of (⨾-ok og ok refl) refl)
      ; dα = aL-wf (O1OK.dx of) (O1OK.dx og) (O1OK.dx ok) (O1OK.dy ok) (O1OK.df of) (O1OK.df og) (O1OK.df ok) }

    asR-ok : ∀ {f g k} → O1OK Γ f → O1OK Γ g → O1OK Γ k → y f ≡ x g → y g ≡ x k → O2OK Γ (asR f g k)
    asR-ok {o1 _ _ _} {o1 _ _ _} {o1 _ _ _} of og ok refl refl = record
      { dx = O1OK.dx of ; dy = O1OK.dy ok ; ds = O1OK.df (⨾-ok of (⨾-ok og ok refl) refl)
      ; dt = O1OK.df (⨾-ok (⨾-ok of og refl) ok refl)
      ; dα = aR-wf (O1OK.dx of) (O1OK.dx og) (O1OK.dx ok) (O1OK.dy ok) (O1OK.df of) (O1OK.df og) (O1OK.df ok) }

    idO-ok : ∀ {a} → Γ ⊢tm a ∶ ⋆ → O1OK Γ (idO a)
    idO-ok da = record { dx = da ; dy = da ; df = idT-wf sp da }

    id2-ok : ∀ {f} → O1OK Γ f → O2OK Γ (id2 f)
    id2-ok {o1 _ _ _} of = record
      { dx = O1OK.dx of ; dy = O1OK.dy of ; ds = O1OK.df of ; dt = O1OK.df of
      ; dα = id2-wf (O1OK.dx of) (O1OK.dy of) (O1OK.df of) }

    luO-ok : ∀ {f} → O1OK Γ f → O2OK Γ (luO f)
    luO-ok {o1 _ _ _} of = record
      { dx = O1OK.dx of ; dy = O1OK.dy of ; ds = O1OK.df of
      ; dt = O1OK.df (⨾-ok (idO-ok (O1OK.dx of)) of refl)
      ; dα = lu-wf sp (O1OK.dx of) (O1OK.dy of) (O1OK.df of) }

    ruO-ok : ∀ {f} → O1OK Γ f → O2OK Γ (ruO f)
    ruO-ok {o1 _ _ _} of = record
      { dx = O1OK.dx of ; dy = O1OK.dy of
      ; ds = O1OK.df (⨾-ok (idO-ok (O1OK.dx of)) of refl) ; dt = O1OK.df of
      ; dα = ru-wf sp (O1OK.dx of) (O1OK.dy of) (O1OK.df of) }

------------------------------------------------------------------------
-- Local coherences (`lc`): a closed pure coherence between two DSL
-- 2-cells over a small context Q, instantiated at τ.

open import CaTTExp.Binder.BrepInitTPAuto b shape side mark using (autoB; coh-auto)
open import CaTTExp.Binder.BrepInitTPPaste3 b shape side mark using (C3OK)
import CaTTExp.Binder.Paste3 (cohSig b shape) as P3

sub2 : O2 → Sub → O2
sub2 α τ = o2 (tm α [ τ ]tm) (x α [ τ ]tm) (y α [ τ ]tm) (s α [ τ ]tm) (t α [ τ ]tm)

module _ (sp : SidePure) where

  -- The coherence is checked by computation (BrepInitTPAuto.autoB; tt
  -- at a concrete Q′, l, r). The boundaries come typed from the caller.
  lc-ok : ∀ {Γ τ} (Q′ : Ctx) (l r : O2) → T (autoB Q′ (arr (ty2 l) (tm l) (tm r))) →
          Γ ⊢sub τ ∶ Q′ → O2OK Γ (sub2 l τ) → Γ ⊢tm tm r [ τ ]tm ∶ ty2 (sub2 l τ) →
          C3OK Γ (x l [ τ ]tm) (y l [ τ ]tm) (GG.lc Q′ τ l r)
  lc-ok Q′ l r c dτ ol dr = record
    { d0 = O2OK.ds ol ; d1 = O2OK.dt ol ; dcs = O2OK.dα ol ; dcu = dr
    ; dct = coh-auto sp Q′ (arr (ty2 l) (tm l) (tm r)) c dτ }

------------------------------------------------------------------------
-- The generic cell's local coherences (BrepUniYGenG), typed.

open GG using (unitIns; unitDel; luruL; luruR; lw3; rw3; idLw; idRw; lwDist; rwDistI)
open P3 using (C3; c3; h0; h1; cs; cu; ct)

module _ (sp : SidePure) {Γ : Ctx} where

  private
    s1 : ∀ {α} → O2OK Γ α → O1OK Γ (o1 (s α) (x α) (y α))
    s1 oα = record { dx = O2OK.dx oα ; dy = O2OK.dy oα ; df = O2OK.ds oα }
    t1 : ∀ {α} → O2OK Γ α → O1OK Γ (o1 (t α) (x α) (y α))
    t1 oα = record { dx = O2OK.dx oα ; dy = O2OK.dy oα ; df = O2OK.dt oα }

  unitIns-ok : ∀ {α} → O2OK Γ α → C3OK Γ (x α) (y α) (unitIns α)
  unitIns-ok {o2 _ _ _ _ _} oα =
    lc-ok sp GG.Q2c GG.αQ2 (id2 (o1 (var 2) (var 0) (var 1)) ∙ GG.αQ2) tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O2OK.dx oα))) (O2OK.dx oα) tt) (O2OK.dy oα) tt) (O2OK.ds oα) tt) (O2OK.dt oα) tt) (O2OK.dα oα) tt)
      oα (O2OK.dα (∙-ok sp (id2-ok sp (s1 oα)) oα refl refl refl))

  private
    v′ : Nat → Tm
    v′ = var
    fQ5 gQ5 : O1
    fQ5 = o1 (v′ 2) (v′ 0) (v′ 1)
    gQ5 = o1 (v′ 4) (v′ 1) (v′ 3)
    τ5 : ∀ {f g} → O1OK Γ f → O1OK Γ g → y f ≡ x g → Γ ⊢sub GG.σ5 f g ∶ GG.Q5
    τ5 {o1 _ _ _} {o1 _ _ _} of og refl =
      ,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O1OK.dx of))) (O1OK.dx of) tt) (O1OK.dy of) tt) (O1OK.df of) tt)
                 (O1OK.dy og) tt) (O1OK.df og) tt
    oc : ∀ {f g} → O1OK Γ f → O1OK Γ g → y f ≡ x g → O1OK Γ (o1 (tm g) (y f) (y g))
    oc {o1 _ _ _} {o1 _ _ _} of og refl = og
    τ2 : ∀ {α} → O2OK Γ α → Γ ⊢sub GG.σ2 α ∶ GG.Q2c
    τ2 oα = ,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O2OK.dx oα))) (O2OK.dx oα) tt) (O2OK.dy oα) tt)
                 (O2OK.ds oα) tt) (O2OK.dt oα) tt) (O2OK.dα oα) tt

  unitDel-ok : ∀ {α} → O2OK Γ α → C3OK Γ (x α) (y α) (unitDel α)
  unitDel-ok {o2 _ _ _ _ _} oα =
    lc-ok sp GG.Q2c (GG.αQ2 ∙ id2 (o1 (var 3) (var 0) (var 1))) GG.αQ2 tt (τ2 oα)
      (∙-ok sp oα (id2-ok sp (t1 oα)) refl refl refl) (O2OK.dα oα)

  luruL-ok : ∀ {f g} → O1OK Γ f → O1OK Γ g → (e : y f ≡ x g) → C3OK Γ (x f) (y g) (luruL f g)
  luruL-ok {o1 _ _ _} {o1 _ _ _} of og refl =
    lc-ok sp GG.Q5 (id2 (fQ5 ⨾ gQ5)) ((fQ5 ◃ luO gQ5) ∙ (fQ5 ◃ ruO gQ5)) tt (τ5 of og refl)
      (id2-ok sp (⨾-ok sp of og refl))
      (O2OK.dα (∙-ok sp (◃-ok sp of (luO-ok sp og) refl) (◃-ok sp of (ruO-ok sp og) refl) refl refl refl))

  luruR-ok : ∀ {f g} → O1OK Γ f → O1OK Γ g → (e : y f ≡ x g) → C3OK Γ (x f) (y g) (luruR f g)
  luruR-ok {o1 _ _ _} {o1 _ _ _} of og refl =
    lc-ok sp GG.Q5 ((luO fQ5 ▹ gQ5) ∙ (ruO fQ5 ▹ gQ5)) (id2 (fQ5 ⨾ gQ5)) tt (τ5 of og refl)
      (∙-ok sp (▹-ok sp (luO-ok sp of) og refl) (▹-ok sp (ruO-ok sp of) og refl) refl refl refl)
      (O2OK.dα (id2-ok sp (⨾-ok sp of og refl)))

  idLw-ok : ∀ {f g} → O1OK Γ f → O1OK Γ g → (e : y f ≡ x g) → C3OK Γ (x f) (y g) (idLw f g)
  idLw-ok {o1 _ _ _} {o1 _ _ _} of og refl =
    lc-ok sp GG.Q5 (id2 (fQ5 ⨾ gQ5)) (fQ5 ◃ id2 gQ5) tt (τ5 of og refl)
      (id2-ok sp (⨾-ok sp of og refl)) (O2OK.dα (◃-ok sp of (id2-ok sp og) refl))

  idRw-ok : ∀ {f g} → O1OK Γ f → O1OK Γ g → (e : y f ≡ x g) → C3OK Γ (x f) (y g) (idRw f g)
  idRw-ok {o1 _ _ _} {o1 _ _ _} of og refl =
    lc-ok sp GG.Q5 (id2 fQ5 ▹ gQ5) (id2 (fQ5 ⨾ gQ5)) tt (τ5 of og refl)
      (▹-ok sp (id2-ok sp of) og refl) (O2OK.dα (id2-ok sp (⨾-ok sp of og refl)))

  -- A 3-cell's source and target 2-cells as DSL 2-cells.
  private
    cs2 cu2 : Tm → Tm → C3 → O2
    cs2 xx yy Θ = o2 (cs Θ) xx yy (h0 Θ) (h1 Θ)
    cu2 xx yy Θ = o2 (cu Θ) xx yy (h0 Θ) (h1 Θ)
    csOK : ∀ {xx yy Θ} → Γ ⊢tm xx ∶ ⋆ → Γ ⊢tm yy ∶ ⋆ → C3OK Γ xx yy Θ → O2OK Γ (cs2 xx yy Θ)
    csOK dx dy oΘ = record { dx = dx ; dy = dy ; ds = C3OK.d0 oΘ ; dt = C3OK.d1 oΘ ; dα = C3OK.dcs oΘ }
    cuOK : ∀ {xx yy Θ} → Γ ⊢tm xx ∶ ⋆ → Γ ⊢tm yy ∶ ⋆ → C3OK Γ xx yy Θ → O2OK Γ (cu2 xx yy Θ)
    cuOK dx dy oΘ = record { dx = dx ; dy = dy ; ds = C3OK.d0 oΘ ; dt = C3OK.d1 oΘ ; dα = C3OK.dcu oΘ }

  -- f ◃ Θ, for Θ in the hom y f → yy.
  lw3-ok : ∀ {f yy Θ} → O1OK Γ f → Γ ⊢tm yy ∶ ⋆ → C3OK Γ (y f) yy Θ → C3OK Γ (x f) yy (lw3 f yy Θ)
  lw3-ok {o1 _ _ _} {yy} {Θ} of dyy oΘ =
    lc-ok sp GG.Q3w (fQ ◃ o2 (v′ 6) (v′ 1) (v′ 3) (v′ 4) (v′ 5)) (fQ ◃ o2 (v′ 7) (v′ 1) (v′ 3) (v′ 4) (v′ 5)) tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O1OK.dx of))) (O1OK.dx of) tt) (O1OK.dy of) tt)
        (O1OK.df of) tt) dyy tt) (C3OK.d0 oΘ) tt) (C3OK.d1 oΘ) tt) (C3OK.dcs oΘ) tt) (C3OK.dcu oΘ) tt) (C3OK.dct oΘ) tt)
      (◃-ok sp of (csOK (O1OK.dy of) dyy oΘ) refl) (O2OK.dα (◃-ok sp of (cuOK (O1OK.dy of) dyy oΘ) refl))
    where fQ = o1 (v′ 2) (v′ 0) (v′ 1)

  -- Θ ▹ g, for Θ in the hom xx → x g.
  rw3-ok : ∀ {xx Θ g} → Γ ⊢tm xx ∶ ⋆ → C3OK Γ xx (x g) Θ → O1OK Γ g → C3OK Γ xx (y g) (rw3 xx Θ g)
  rw3-ok {xx} {Θ} {o1 _ _ _} dxx oΘ og =
    lc-ok sp GG.Q3r (o2 (v′ 4) (v′ 0) (v′ 1) (v′ 2) (v′ 3) ▹ gQ) (o2 (v′ 5) (v′ 0) (v′ 1) (v′ 2) (v′ 3) ▹ gQ) tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dxx)) dxx tt) (O1OK.dx og) tt)
        (C3OK.d0 oΘ) tt) (C3OK.d1 oΘ) tt) (C3OK.dcs oΘ) tt) (C3OK.dcu oΘ) tt) (C3OK.dct oΘ) tt) (O1OK.dy og) tt) (O1OK.df og) tt)
      (▹-ok sp (csOK dxx (O1OK.dx og) oΘ) og refl) (O2OK.dα (▹-ok sp (cuOK dxx (O1OK.dx og) oΘ) og refl))
    where gQ = o1 (v′ 8) (v′ 1) (v′ 7)

  -- f ◃ (α ∙ β) ⇛ (f ◃ α) ∙ (f ◃ β).
  lwDist-ok : ∀ {f α β} → O1OK Γ f → O2OK Γ α → O2OK Γ β → y f ≡ x α →
              x β ≡ x α → y β ≡ y α → s β ≡ t α → C3OK Γ (x f) (y α) (lwDist f α β)
  lwDist-ok {o1 _ _ _} {o2 _ _ _ _ _} {o2 _ _ _ _ _} of oα oβ refl refl refl refl =
    lc-ok sp GG.Qlv (fQ ◃ (aQ ∙ bQ)) ((fQ ◃ aQ) ∙ (fQ ◃ bQ)) tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O1OK.dx of))) (O1OK.dx of) tt) (O1OK.dy of) tt)
        (O1OK.df of) tt) (O2OK.dy oα) tt) (O2OK.ds oα) tt) (O2OK.dt oα) tt) (O2OK.dα oα) tt) (O2OK.dt oβ) tt) (O2OK.dα oβ) tt)
      (◃-ok sp of (∙-ok sp oα oβ refl refl refl) refl)
      (O2OK.dα (∙-ok sp (◃-ok sp of oα refl) (◃-ok sp of oβ refl) refl refl refl))
    where fQ = o1 (v′ 2) (v′ 0) (v′ 1)
          aQ = o2 (v′ 6) (v′ 1) (v′ 3) (v′ 4) (v′ 5)
          bQ = o2 (v′ 8) (v′ 1) (v′ 3) (v′ 5) (v′ 7)

  -- (α ▹ g) ∙ (β ▹ g) ⇛ (α ∙ β) ▹ g.
  rwDistI-ok : ∀ {α β g} → O2OK Γ α → O2OK Γ β → O1OK Γ g →
               x β ≡ x α → y β ≡ y α → s β ≡ t α → x g ≡ y α → C3OK Γ (x α) (y g) (rwDistI α β g)
  rwDistI-ok {o2 _ _ _ _ _} {o2 _ _ _ _ _} {o1 _ _ _} oα oβ og refl refl refl refl =
    lc-ok sp GG.Qrv ((aQ ▹ gQ) ∙ (bQ ▹ gQ)) ((aQ ∙ bQ) ▹ gQ) tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O2OK.dx oα))) (O2OK.dx oα) tt) (O2OK.dy oα) tt)
        (O2OK.ds oα) tt) (O2OK.dt oα) tt) (O2OK.dα oα) tt) (O2OK.dt oβ) tt) (O2OK.dα oβ) tt) (O1OK.dy og) tt) (O1OK.df og) tt)
      (∙-ok sp (▹-ok sp oα og refl) (▹-ok sp oβ og refl) refl refl refl)
      (O2OK.dα (▹-ok sp (∙-ok sp oα oβ refl refl refl) og refl))
    where aQ = o2 (v′ 4) (v′ 0) (v′ 1) (v′ 2) (v′ 3)
          bQ = o2 (v′ 6) (v′ 0) (v′ 1) (v′ 3) (v′ 5)
          gQ = o1 (v′ 8) (v′ 1) (v′ 7)

------------------------------------------------------------------------
-- The reverse of a local coherence (the second half of `lcB`), and the
-- invertible local coherences of BrepUniYGenG.

open GG using (lcB; unitInsRB; unitDelLB; unitInsB; unitDelB; idRwB; idLwB; rwDistIB; lwDistB)

module _ (sp : SidePure) {Γ : Ctx} where

  rev-lc-ok : ∀ {τ} (Q′ : Ctx) (l r : O2) → Γ ⊢sub τ ∶ Q′ → ty2 r ≡ ty2 l →
              T (autoB Q′ (arr (ty2 r) (tm r) (tm l))) →
              C3OK Γ (x l [ τ ]tm) (y l [ τ ]tm) (GG.lc Q′ τ l r) → C3OK Γ (x l [ τ ]tm) (y l [ τ ]tm) (GG.lc Q′ τ r l)
  rev-lc-ok Q′ (o2 _ _ _ _ _) (o2 _ _ _ _ _) dτ refl c o = record
    { d0 = C3OK.d0 o ; d1 = C3OK.d1 o ; dcs = C3OK.dcu o ; dcu = C3OK.dcs o
    ; dct = coh-auto sp Q′ _ c dτ }

  -- Both halves of an invertible local coherence.
  record BiOK (X Y : Tm) (b : C3 × C3) : Set where
    field
      fw : C3OK Γ X Y (fst b)
      bw : C3OK Γ X Y (snd b)

  lcB-ok : ∀ {τ} (Q′ : Ctx) (l r : O2) → T (autoB Q′ (arr (ty2 l) (tm l) (tm r))) → T (autoB Q′ (arr (ty2 r) (tm r) (tm l))) →
           ty2 r ≡ ty2 l → Γ ⊢sub τ ∶ Q′ → O2OK Γ (sub2 l τ) → Γ ⊢tm tm r [ τ ]tm ∶ ty2 (sub2 l τ) →
           BiOK (x l [ τ ]tm) (y l [ τ ]tm) (lcB Q′ τ l r)
  lcB-ok Q′ l r c₁ c₂ e dτ ol dr = record { fw = f ; bw = rev-lc-ok Q′ l r dτ e c₂ f }
    where f = lc-ok sp Q′ l r c₁ dτ ol dr

  private
    τ2′ : ∀ {α} → O2OK Γ α → Γ ⊢sub GG.σ2 α ∶ GG.Q2c
    τ2′ oα = ,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O2OK.dx oα))) (O2OK.dx oα) tt) (O2OK.dy oα) tt)
                  (O2OK.ds oα) tt) (O2OK.dt oα) tt) (O2OK.dα oα) tt
    τ5′ : ∀ {f g} → O1OK Γ f → O1OK Γ g → y f ≡ x g → Γ ⊢sub GG.σ5 f g ∶ GG.Q5
    τ5′ {o1 _ _ _} {o1 _ _ _} of og refl =
      ,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O1OK.dx of))) (O1OK.dx of) tt) (O1OK.dy of) tt) (O1OK.df of) tt)
                 (O1OK.dy og) tt) (O1OK.df og) tt
    w : Nat → Tm
    w = var
    f5 g5 : O1
    f5 = o1 (w 2) (w 0) (w 1)
    g5 = o1 (w 4) (w 1) (w 3)

  unitInsB-ok : ∀ {α} → O2OK Γ α → BiOK (x α) (y α) (unitInsB α)
  unitInsB-ok {o2 _ _ _ _ _} oα = record
    { fw = unitIns-ok sp oα
    ; bw = rev-lc-ok GG.Q2c GG.αQ2 (id2 (o1 (w 2) (w 0) (w 1)) ∙ GG.αQ2) (τ2′ oα) refl tt (unitIns-ok sp oα) }

  unitDelB-ok : ∀ {α} → O2OK Γ α → BiOK (x α) (y α) (unitDelB α)
  unitDelB-ok {o2 _ _ _ _ _} oα = record
    { fw = unitDel-ok sp oα
    ; bw = rev-lc-ok GG.Q2c (GG.αQ2 ∙ id2 (o1 (w 3) (w 0) (w 1))) GG.αQ2 (τ2′ oα) refl tt (unitDel-ok sp oα) }

  -- α ⇛ α ∙ id and id ∙ α ⇛ α, with reverses.
  unitInsRB-ok : ∀ {α} → O2OK Γ α → BiOK (x α) (y α) (unitInsRB α)
  unitInsRB-ok {o2 _ _ _ _ _} oα =
    lcB-ok GG.Q2c GG.αQ2 (GG.αQ2 ∙ id2 (o1 (w 3) (w 0) (w 1))) tt tt refl (τ2′ oα) oα
      (O2OK.dα (∙-ok sp oα (id2-ok sp (record { dx = O2OK.dx oα ; dy = O2OK.dy oα ; df = O2OK.dt oα })) refl refl refl))

  unitDelLB-ok : ∀ {α} → O2OK Γ α → BiOK (x α) (y α) (unitDelLB α)
  unitDelLB-ok {o2 _ _ _ _ _} oα =
    lcB-ok GG.Q2c (id2 (o1 (w 2) (w 0) (w 1)) ∙ GG.αQ2) GG.αQ2 tt tt refl (τ2′ oα)
      (∙-ok sp (id2-ok sp (record { dx = O2OK.dx oα ; dy = O2OK.dy oα ; df = O2OK.ds oα })) oα refl refl refl) (O2OK.dα oα)

  idRwB-ok : ∀ {f g} → O1OK Γ f → O1OK Γ g → (e : y f ≡ x g) → BiOK (x f) (y g) (idRwB f g)
  idRwB-ok {o1 _ _ _} {o1 _ _ _} of og refl = record
    { fw = idRw-ok sp of og refl
    ; bw = rev-lc-ok GG.Q5 (id2 f5 ▹ g5) (id2 (f5 ⨾ g5)) (τ5′ of og refl) refl tt (idRw-ok sp of og refl) }

  idLwB-ok : ∀ {f g} → O1OK Γ f → O1OK Γ g → (e : y f ≡ x g) → BiOK (x f) (y g) (idLwB f g)
  idLwB-ok {o1 _ _ _} {o1 _ _ _} of og refl = record
    { fw = idLw-ok sp of og refl
    ; bw = rev-lc-ok GG.Q5 (id2 (f5 ⨾ g5)) (f5 ◃ id2 g5) (τ5′ of og refl) refl tt (idLw-ok sp of og refl) }

  rwDistIB-ok : ∀ {α β g} → O2OK Γ α → O2OK Γ β → O1OK Γ g →
                x β ≡ x α → y β ≡ y α → s β ≡ t α → x g ≡ y α → BiOK (x α) (y g) (rwDistIB α β g)
  rwDistIB-ok {o2 _ _ _ _ _} {o2 _ _ _ _ _} {o1 _ _ _} oα oβ og refl refl refl refl = record
    { fw = f
    ; bw = rev-lc-ok GG.Qrv ((aQ ▹ gQ) ∙ (bQ ▹ gQ)) ((aQ ∙ bQ) ▹ gQ)
        (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O2OK.dx oα))) (O2OK.dx oα) tt) (O2OK.dy oα) tt)
          (O2OK.ds oα) tt) (O2OK.dt oα) tt) (O2OK.dα oα) tt) (O2OK.dt oβ) tt) (O2OK.dα oβ) tt) (O1OK.dy og) tt) (O1OK.df og) tt)
        refl tt f }
    where f = rwDistI-ok sp oα oβ og refl refl refl refl
          aQ = o2 (w 4) (w 0) (w 1) (w 2) (w 3)
          bQ = o2 (w 6) (w 0) (w 1) (w 3) (w 5)
          gQ = o1 (w 8) (w 1) (w 7)

  lwDistB-ok : ∀ {f α β} → O1OK Γ f → O2OK Γ α → O2OK Γ β → y f ≡ x α →
               x β ≡ x α → y β ≡ y α → s β ≡ t α → BiOK (x f) (y α) (lwDistB f α β)
  lwDistB-ok {o1 _ _ _} {o2 _ _ _ _ _} {o2 _ _ _ _ _} of oα oβ refl refl refl refl = record
    { fw = c
    ; bw = rev-lc-ok GG.Qlv (fQ ◃ (aQ ∙ bQ)) ((fQ ◃ aQ) ∙ (fQ ◃ bQ))
        (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O1OK.dx of))) (O1OK.dx of) tt) (O1OK.dy of) tt)
          (O1OK.df of) tt) (O2OK.dy oα) tt) (O2OK.ds oα) tt) (O2OK.dt oα) tt) (O2OK.dα oα) tt) (O2OK.dt oβ) tt) (O2OK.dα oβ) tt)
        refl tt c }
    where c = lwDist-ok sp of oα oβ refl refl refl refl
          fQ = o1 (w 2) (w 0) (w 1)
          aQ = o2 (w 6) (w 1) (w 3) (w 4) (w 5)
          bQ = o2 (w 8) (w 1) (w 3) (w 5) (w 7)

------------------------------------------------------------------------
-- Φ's local coherences.

open GG using (U2; rwAssocB; asRLB; idAsB; interB; idLαB; A8B; A9B; lrB; rwAssoc2B)

module _ (sp : SidePure) {Γ : Ctx} where

  private
    w : Nat → Tm
    w = var
    f5 g5 : O1
    f5 = o1 (w 2) (w 0) (w 1)
    g5 = o1 (w 4) (w 1) (w 3)
    -- the 1-cells of a 2-cell
    s1′ : ∀ {α} → O2OK Γ α → O1OK Γ (o1 (s α) (x α) (y α))
    s1′ oα = record { dx = O2OK.dx oα ; dy = O2OK.dy oα ; df = O2OK.ds oα }
    t1′ : ∀ {α} → O2OK Γ α → O1OK Γ (o1 (t α) (x α) (y α))
    t1′ oα = record { dx = O2OK.dx oα ; dy = O2OK.dy oα ; df = O2OK.dt oα }
    τ5″ : ∀ {f g} → O1OK Γ f → O1OK Γ g → y f ≡ x g → Γ ⊢sub GG.σ5 f g ∶ GG.Q5
    τ5″ {o1 _ _ _} {o1 _ _ _} of og refl =
      ,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O1OK.dx of))) (O1OK.dx of) tt) (O1OK.dy of) tt) (O1OK.df of) tt)
                 (O1OK.dy og) tt) (O1OK.df og) tt
    τ2″ : ∀ {α} → O2OK Γ α → Γ ⊢sub GG.σ2 α ∶ GG.Q2c
    τ2″ oα = ,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O2OK.dx oα))) (O2OK.dx oα) tt) (O2OK.dy oα) tt)
                  (O2OK.ds oα) tt) (O2OK.dt oα) tt) (O2OK.dα oα) tt

  -- U(f) : f ; id ⇒ id ; f.
  U2-ok : ∀ {f} → O1OK Γ f → O2OK Γ (U2 f)
  U2-ok {o1 _ _ _} of = record
    { dx = O1OK.dx of ; dy = O1OK.dy of
    ; ds = O1OK.df (⨾-ok sp of (idO-ok sp (O1OK.dy of)) refl)
    ; dt = O1OK.df (⨾-ok sp (idO-ok sp (O1OK.dx of)) of refl)
    ; dα = coh-auto sp _ _ tt (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O1OK.dx of))) (O1OK.dx of) tt) (O1OK.dy of) tt) (O1OK.df of) tt) }

  rwAssocB-ok : ∀ {e f k} → O2OK Γ e → O1OK Γ f → O1OK Γ k → x f ≡ y e → x k ≡ y f → BiOK sp (x e) (y k) (rwAssocB e f k)
  rwAssocB-ok {o2 _ _ _ _ _} {o1 _ _ _} {o1 _ _ _} oe of ok refl refl =
    lcB-ok sp GG.Qe3 ((eQ ▹ fQ) ▹ kQ) ((asL iQ fQ kQ ∙ (eQ ▹ (fQ ⨾ kQ))) ∙ asR gQ fQ kQ) tt tt refl
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O2OK.dx oe))) (O2OK.dx oe) tt) (O2OK.dy oe) tt)
        (O2OK.ds oe) tt) (O2OK.dt oe) tt) (O2OK.dα oe) tt) (O1OK.dy of) tt) (O1OK.df of) tt) (O1OK.dy ok) tt) (O1OK.df ok) tt)
      (▹-ok sp (▹-ok sp oe of refl) ok refl)
      (O2OK.dα (∙-ok sp (∙-ok sp (asL-ok sp (s1′ oe) of ok refl refl) (▹-ok sp oe (⨾-ok sp of ok refl) refl) refl refl refl)
                        (asR-ok sp (t1′ oe) of ok refl refl) refl refl refl))
    where eQ = o2 (w 4) (w 0) (w 1) (w 2) (w 3)
          iQ = o1 (w 2) (w 0) (w 1)
          gQ = o1 (w 3) (w 0) (w 1)
          fQ = o1 (w 6) (w 1) (w 5)
          kQ = o1 (w 8) (w 5) (w 7)

  rwAssoc2B-ok : ∀ {e f k} → O2OK Γ e → O1OK Γ f → O1OK Γ k → x f ≡ y e → x k ≡ y f → BiOK sp (x e) (y k) (rwAssoc2B e f k)
  rwAssoc2B-ok {o2 _ _ _ _ _} {o1 _ _ _} {o1 _ _ _} oe of ok refl refl =
    lcB-ok sp GG.Qe3 (eQ ▹ (fQ ⨾ kQ)) ((asR iQ fQ kQ ∙ ((eQ ▹ fQ) ▹ kQ)) ∙ asL gQ fQ kQ) tt tt refl
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O2OK.dx oe))) (O2OK.dx oe) tt) (O2OK.dy oe) tt)
        (O2OK.ds oe) tt) (O2OK.dt oe) tt) (O2OK.dα oe) tt) (O1OK.dy of) tt) (O1OK.df of) tt) (O1OK.dy ok) tt) (O1OK.df ok) tt)
      (▹-ok sp oe (⨾-ok sp of ok refl) refl)
      (O2OK.dα (∙-ok sp (∙-ok sp (asR-ok sp (s1′ oe) of ok refl refl) (▹-ok sp (▹-ok sp oe of refl) ok refl) refl refl refl)
                        (asL-ok sp (t1′ oe) of ok refl refl) refl refl refl))
    where eQ = o2 (w 4) (w 0) (w 1) (w 2) (w 3)
          iQ = o1 (w 2) (w 0) (w 1)
          gQ = o1 (w 3) (w 0) (w 1)
          fQ = o1 (w 6) (w 1) (w 5)
          kQ = o1 (w 8) (w 5) (w 7)

  private
    τch : ∀ {g f k} → O1OK Γ g → O1OK Γ f → O1OK Γ k → x f ≡ y g → x k ≡ y f → Γ ⊢sub GG.σch g f k ∶ GG.Qch
    τch {o1 _ _ _} {o1 _ _ _} {o1 _ _ _} og of ok refl refl =
      ,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O1OK.dx og))) (O1OK.dx og) tt) (O1OK.dy og) tt) (O1OK.df og) tt)
        (O1OK.dy of) tt) (O1OK.df of) tt) (O1OK.dy ok) tt) (O1OK.df ok) tt

  asRLB-ok : ∀ {g f k} → O1OK Γ g → O1OK Γ f → O1OK Γ k → x f ≡ y g → x k ≡ y f → BiOK sp (x g) (y k) (asRLB g f k)
  asRLB-ok {o1 _ _ _} {o1 _ _ _} {o1 _ _ _} og of ok refl refl =
    lcB-ok sp GG.Qch (asR GG.gC GG.fC GG.kC ∙ asL GG.gC GG.fC GG.kC) (id2 (GG.gC ⨾ (GG.fC ⨾ GG.kC))) tt tt refl (τch og of ok refl refl)
      (∙-ok sp (asR-ok sp og of ok refl refl) (asL-ok sp og of ok refl refl) refl refl refl)
      (O2OK.dα (id2-ok sp (⨾-ok sp og (⨾-ok sp of ok refl) refl)))

  idAsB-ok : ∀ {g f k} → O1OK Γ g → O1OK Γ f → O1OK Γ k → x f ≡ y g → x k ≡ y f → BiOK sp (x g) (y k) (idAsB g f k)
  idAsB-ok {o1 _ _ _} {o1 _ _ _} {o1 _ _ _} og of ok refl refl =
    lcB-ok sp GG.Qch (id2 (GG.gC ⨾ (GG.fC ⨾ GG.kC))) ((asR GG.gC GG.fC GG.kC ∙ id2 ((GG.gC ⨾ GG.fC) ⨾ GG.kC)) ∙ asL GG.gC GG.fC GG.kC)
      tt tt refl (τch og of ok refl refl)
      (id2-ok sp (⨾-ok sp og (⨾-ok sp of ok refl) refl))
      (O2OK.dα (∙-ok sp (∙-ok sp (asR-ok sp og of ok refl refl) (id2-ok sp (⨾-ok sp (⨾-ok sp og of refl) ok refl)) refl refl refl)
                        (asL-ok sp og of ok refl refl) refl refl refl))

  -- (e ▹ c) ∙ (g ◃ α) ⇛ (i ◃ α) ∙ (e ▹ d), for e : i ⇒ g, α : c ⇒ d.
  interB-ok : ∀ {e α} → O2OK Γ e → O2OK Γ α → x α ≡ y e → BiOK sp (x e) (y α) (interB e α)
  interB-ok {o2 _ _ _ _ _} {o2 _ _ _ _ _} oe oα refl =
    lcB-ok sp GG.Qint ((eQ ▹ cQ) ∙ (gQ ◃ aQ)) ((iQ ◃ aQ) ∙ (eQ ▹ dQ)) tt tt refl
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O2OK.dx oe))) (O2OK.dx oe) tt) (O2OK.dy oe) tt)
        (O2OK.ds oe) tt) (O2OK.dt oe) tt) (O2OK.dα oe) tt) (O2OK.dy oα) tt) (O2OK.ds oα) tt) (O2OK.dt oα) tt) (O2OK.dα oα) tt)
      (∙-ok sp (▹-ok sp oe (s1′ oα) refl) (◃-ok sp (t1′ oe) oα refl) refl refl refl)
      (O2OK.dα (∙-ok sp (◃-ok sp (s1′ oe) oα refl) (▹-ok sp oe (t1′ oα) refl) refl refl refl))
    where eQ = o2 (w 4) (w 0) (w 1) (w 2) (w 3)
          iQ = o1 (w 2) (w 0) (w 1)
          gQ = o1 (w 3) (w 0) (w 1)
          cQ = o1 (w 6) (w 1) (w 5)
          dQ = o1 (w 7) (w 1) (w 5)
          aQ = o2 (w 8) (w 1) (w 5) (w 6) (w 7)

  idLαB-ok : ∀ {α} → O2OK Γ α → BiOK sp (x α) (y α) (idLαB α)
  idLαB-ok {o2 _ _ _ _ _} oα =
    lcB-ok sp GG.Q2c (idO (w 0) ◃ GG.αQ2) ((ruO cQ ∙ GG.αQ2) ∙ luO dQ) tt tt refl (τ2″ oα)
      (◃-ok sp (idO-ok sp (O2OK.dx oα)) oα refl)
      (O2OK.dα (∙-ok sp (∙-ok sp (ruO-ok sp (s1′ oα)) oα refl refl refl) (luO-ok sp (t1′ oα)) refl refl refl))
    where cQ = o1 (w 2) (w 0) (w 1)
          dQ = o1 (w 3) (w 0) (w 1)

  A8B-ok : ∀ {f k} → O1OK Γ f → O1OK Γ k → y f ≡ x k → BiOK sp (x f) (y k) (A8B f k)
  A8B-ok {o1 _ _ _} {o1 _ _ _} of ok refl =
    lcB-ok sp GG.Q5 ((((U2 f5) ▹ g5) ∙ asL (idO (w 0)) f5 g5) ∙ ruO (f5 ⨾ g5)) (asL f5 (idO (w 1)) g5 ∙ (f5 ◃ ruO g5))
      tt tt refl (τ5″ of ok refl)
      (∙-ok sp (∙-ok sp (▹-ok sp (U2-ok of) ok refl) (asL-ok sp (idO-ok sp (O1OK.dx of)) of ok refl refl) refl refl refl)
               (ruO-ok sp (⨾-ok sp of ok refl)) refl refl refl)
      (O2OK.dα (∙-ok sp (asL-ok sp of (idO-ok sp (O1OK.dy of)) ok refl refl) (◃-ok sp of (ruO-ok sp ok) refl) refl refl refl))

  A9B-ok : ∀ {f k} → O1OK Γ f → O1OK Γ k → y f ≡ x k → BiOK sp (x f) (y k) (A9B f k)
  A9B-ok {o1 _ _ _} {o1 _ _ _} of ok refl =
    lcB-ok sp GG.Q5 ((luO (f5 ⨾ g5) ∙ asR (idO (w 0)) f5 g5) ∙ (ruO f5 ▹ g5)) (id2 (f5 ⨾ g5))
      tt tt refl (τ5″ of ok refl)
      (∙-ok sp (∙-ok sp (luO-ok sp (⨾-ok sp of ok refl)) (asR-ok sp (idO-ok sp (O1OK.dx of)) of ok refl refl) refl refl refl)
               (▹-ok sp (ruO-ok sp of) ok refl) refl refl refl)
      (O2OK.dα (id2-ok sp (⨾-ok sp of ok refl)))

  -- (f ◃ e) ▹ k ⇛ asL(f,i,k) ∙ (f ◃ (e ▹ k)) ∙ asR(f,g,k), e : i ⇒ g.
  lrB-ok : ∀ {f e k} → O1OK Γ f → O2OK Γ e → O1OK Γ k → x e ≡ y f → x k ≡ y e → BiOK sp (x f) (y k) (lrB f e k)
  lrB-ok {o1 _ _ _} {o2 _ _ _ _ _} {o1 _ _ _} of oe ok refl refl =
    lcB-ok sp GG.Qlr ((fQ ◃ eQ) ▹ kQ) ((asL fQ iQ kQ ∙ (fQ ◃ (eQ ▹ kQ))) ∙ asR fQ gQ kQ) tt tt refl
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O1OK.dx of))) (O1OK.dx of) tt) (O1OK.dy of) tt)
        (O1OK.df of) tt) (O2OK.dy oe) tt) (O2OK.ds oe) tt) (O2OK.dt oe) tt) (O2OK.dα oe) tt) (O1OK.dy ok) tt) (O1OK.df ok) tt)
      (▹-ok sp (◃-ok sp of oe refl) ok refl)
      (O2OK.dα (∙-ok sp (∙-ok sp (asL-ok sp of (s1′ oe) ok refl refl) (◃-ok sp of (▹-ok sp oe ok refl) refl) refl refl refl)
                        (asR-ok sp of (t1′ oe) ok refl refl) refl refl refl))
    where fQ = o1 (w 2) (w 0) (w 1)
          iQ = o1 (w 4) (w 1) (w 3)
          gQ = o1 (w 5) (w 1) (w 3)
          eQ = o2 (w 6) (w 1) (w 3) (w 4) (w 5)
          kQ = o1 (w 8) (w 3) (w 7)

open GG using (idAs2B; LuAsB; natLuB; E5B; lr2B; asLRB; CB9; LuAs2B; lr3B; cohAB; cohBB; luruLB)

module _ (sp : SidePure) {Γ : Ctx} where

  private
    w : Nat → Tm
    w = var
    f5 g5 : O1
    f5 = o1 (w 2) (w 0) (w 1)
    g5 = o1 (w 4) (w 1) (w 3)
    s1′ : ∀ {α} → O2OK Γ α → O1OK Γ (o1 (s α) (x α) (y α))
    s1′ oα = record { dx = O2OK.dx oα ; dy = O2OK.dy oα ; df = O2OK.ds oα }
    t1′ : ∀ {α} → O2OK Γ α → O1OK Γ (o1 (t α) (x α) (y α))
    t1′ oα = record { dx = O2OK.dx oα ; dy = O2OK.dy oα ; df = O2OK.dt oα }
    τ5 : ∀ {f g} → O1OK Γ f → O1OK Γ g → y f ≡ x g → Γ ⊢sub GG.σ5 f g ∶ GG.Q5
    τ5 {o1 _ _ _} {o1 _ _ _} of og refl =
      ,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O1OK.dx of))) (O1OK.dx of) tt) (O1OK.dy of) tt) (O1OK.df of) tt)
                 (O1OK.dy og) tt) (O1OK.df og) tt
    τ2 : ∀ {α} → O2OK Γ α → Γ ⊢sub GG.σ2 α ∶ GG.Q2c
    τ2 oα = ,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O2OK.dx oα))) (O2OK.dx oα) tt) (O2OK.dy oα) tt)
                  (O2OK.ds oα) tt) (O2OK.dt oα) tt) (O2OK.dα oα) tt
    τch : ∀ {g f k} → O1OK Γ g → O1OK Γ f → O1OK Γ k → x f ≡ y g → x k ≡ y f → Γ ⊢sub GG.σch g f k ∶ GG.Qch
    τch {o1 _ _ _} {o1 _ _ _} {o1 _ _ _} og of ok refl refl =
      ,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O1OK.dx og))) (O1OK.dx og) tt) (O1OK.dy og) tt) (O1OK.df og) tt)
        (O1OK.dy of) tt) (O1OK.df of) tt) (O1OK.dy ok) tt) (O1OK.df ok) tt
    τlr : ∀ {f e k} → O1OK Γ f → O2OK Γ e → O1OK Γ k → x e ≡ y f → x k ≡ y e →
          Γ ⊢sub (⟨⟩ ,ₛ x f ,ₛ y f ,ₛ tm f ,ₛ y e ,ₛ s e ,ₛ t e ,ₛ tm e ,ₛ y k ,ₛ tm k) ∶ GG.Qlr
    τlr {o1 _ _ _} {o2 _ _ _ _ _} {o1 _ _ _} of oe ok refl refl =
      ,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O1OK.dx of))) (O1OK.dx of) tt) (O1OK.dy of) tt)
        (O1OK.df of) tt) (O2OK.dy oe) tt) (O2OK.ds oe) tt) (O2OK.dt oe) tt) (O2OK.dα oe) tt) (O1OK.dy ok) tt) (O1OK.df ok) tt

  idAs2B-ok : ∀ {g f k} → O1OK Γ g → O1OK Γ f → O1OK Γ k → x f ≡ y g → x k ≡ y f → BiOK sp (x g) (y k) (idAs2B g f k)
  idAs2B-ok {o1 _ _ _} {o1 _ _ _} {o1 _ _ _} og of ok refl refl =
    lcB-ok sp GG.Qch (id2 ((GG.gC ⨾ GG.fC) ⨾ GG.kC)) ((asL GG.gC GG.fC GG.kC ∙ id2 (GG.gC ⨾ (GG.fC ⨾ GG.kC))) ∙ asR GG.gC GG.fC GG.kC)
      tt tt refl (τch og of ok refl refl)
      (id2-ok sp (⨾-ok sp (⨾-ok sp og of refl) ok refl))
      (O2OK.dα (∙-ok sp (∙-ok sp (asL-ok sp og of ok refl refl) (id2-ok sp (⨾-ok sp og (⨾-ok sp of ok refl) refl)) refl refl refl)
                        (asR-ok sp og of ok refl refl) refl refl refl))

  asLRB-ok : ∀ {g f k} → O1OK Γ g → O1OK Γ f → O1OK Γ k → x f ≡ y g → x k ≡ y f → BiOK sp (x g) (y k) (asLRB g f k)
  asLRB-ok {o1 _ _ _} {o1 _ _ _} {o1 _ _ _} og of ok refl refl =
    lcB-ok sp GG.Qch (asL GG.gC GG.fC GG.kC ∙ asR GG.gC GG.fC GG.kC) (id2 ((GG.gC ⨾ GG.fC) ⨾ GG.kC)) tt tt refl (τch og of ok refl refl)
      (∙-ok sp (asL-ok sp og of ok refl refl) (asR-ok sp og of ok refl refl) refl refl refl)
      (O2OK.dα (id2-ok sp (⨾-ok sp (⨾-ok sp og of refl) ok refl)))

  LuAsB-ok : ∀ {f k} → O1OK Γ f → O1OK Γ k → y f ≡ x k → BiOK sp (x f) (y k) (LuAsB f k)
  LuAsB-ok {o1 _ _ _} {o1 _ _ _} of ok refl =
    lcB-ok sp GG.Q5 ((luO f5 ▹ g5) ∙ asL (idO (w 0)) f5 g5) (luO (f5 ⨾ g5)) tt tt refl (τ5 of ok refl)
      (∙-ok sp (▹-ok sp (luO-ok sp of) ok refl) (asL-ok sp (idO-ok sp (O1OK.dx of)) of ok refl refl) refl refl refl)
      (O2OK.dα (luO-ok sp (⨾-ok sp of ok refl)))

  LuAs2B-ok : ∀ {f k} → O1OK Γ f → O1OK Γ k → y f ≡ x k → BiOK sp (x f) (y k) (LuAs2B f k)
  LuAs2B-ok {o1 _ _ _} {o1 _ _ _} of ok refl =
    lcB-ok sp GG.Q5 (luO (f5 ⨾ g5) ∙ asR (idO (w 0)) f5 g5) (luO f5 ▹ g5) tt tt refl (τ5 of ok refl)
      (∙-ok sp (luO-ok sp (⨾-ok sp of ok refl)) (asR-ok sp (idO-ok sp (O1OK.dx of)) of ok refl refl) refl refl refl)
      (O2OK.dα (▹-ok sp (luO-ok sp of) ok refl))

  natLuB-ok : ∀ {α} → O2OK Γ α → BiOK sp (x α) (y α) (natLuB α)
  natLuB-ok {o2 _ _ _ _ _} oα =
    lcB-ok sp GG.Q2c (GG.αQ2 ∙ luO dQ) (luO cQ ∙ (idO (w 0) ◃ GG.αQ2)) tt tt refl (τ2 oα)
      (∙-ok sp oα (luO-ok sp (t1′ oα)) refl refl refl)
      (O2OK.dα (∙-ok sp (luO-ok sp (s1′ oα)) (◃-ok sp (idO-ok sp (O2OK.dx oα)) oα refl) refl refl refl))
    where cQ = o1 (w 2) (w 0) (w 1)
          dQ = o1 (w 3) (w 0) (w 1)

  E5B-ok : ∀ {f k} → O1OK Γ f → O1OK Γ k → y f ≡ x k → BiOK sp (x f) (y k) (E5B f k)
  E5B-ok {o1 _ _ _} {o1 _ _ _} of ok refl =
    lcB-ok sp GG.Q5 (((f5 ◃ ruO g5) ∙ luO (f5 ⨾ g5)) ∙ asR (idO (w 0)) f5 g5) (asR f5 (idO (w 1)) g5 ∙ (U2 f5 ▹ g5))
      tt tt refl (τ5 of ok refl)
      (∙-ok sp (∙-ok sp (◃-ok sp of (ruO-ok sp ok) refl) (luO-ok sp (⨾-ok sp of ok refl)) refl refl refl)
               (asR-ok sp (idO-ok sp (O1OK.dx of)) of ok refl refl) refl refl refl)
      (O2OK.dα (∙-ok sp (asR-ok sp of (idO-ok sp (O1OK.dy of)) ok refl refl) (▹-ok sp (U2-ok sp of) ok refl) refl refl refl))

  CB9-ok : ∀ {f k} → O1OK Γ f → O1OK Γ k → y f ≡ x k → BiOK sp (x f) (y k) (CB9 f k)
  CB9-ok {o1 _ _ _} {o1 _ _ _} of ok refl =
    lcB-ok sp GG.Q5 (((((f5 ◃ luO g5) ∙ asR f5 (idO (w 1)) g5) ∙ (U2 f5 ▹ g5)) ∙ asL (idO (w 0)) f5 g5) ∙ ruO (f5 ⨾ g5))
      (id2 (f5 ⨾ g5)) tt tt refl (τ5 of ok refl)
      (∙-ok sp (∙-ok sp (∙-ok sp (∙-ok sp (◃-ok sp of (luO-ok sp ok) refl) (asR-ok sp of (idO-ok sp (O1OK.dy of)) ok refl refl) refl refl refl)
                                 (▹-ok sp (U2-ok sp of) ok refl) refl refl refl)
                        (asL-ok sp (idO-ok sp (O1OK.dx of)) of ok refl refl) refl refl refl)
               (ruO-ok sp (⨾-ok sp of ok refl)) refl refl refl)
      (O2OK.dα (id2-ok sp (⨾-ok sp of ok refl)))

  cohAB-ok : ∀ {f k} → O1OK Γ f → O1OK Γ k → y f ≡ x k → BiOK sp (x f) (y k) (cohAB f k)
  cohAB-ok {o1 _ _ _} {o1 _ _ _} of ok refl =
    lcB-ok sp GG.Q5 ((U2 f5 ▹ g5) ∙ (ruO f5 ▹ g5)) (asL f5 (idO (w 1)) g5 ∙ (f5 ◃ ruO g5)) tt tt refl (τ5 of ok refl)
      (∙-ok sp (▹-ok sp (U2-ok sp of) ok refl) (▹-ok sp (ruO-ok sp of) ok refl) refl refl refl)
      (O2OK.dα (∙-ok sp (asL-ok sp of (idO-ok sp (O1OK.dy of)) ok refl refl) (◃-ok sp of (ruO-ok sp ok) refl) refl refl refl))

  cohBB-ok : ∀ {f k} → O1OK Γ f → O1OK Γ k → y f ≡ x k → BiOK sp (x f) (y k) (cohBB f k)
  cohBB-ok {o1 _ _ _} {o1 _ _ _} of ok refl =
    lcB-ok sp GG.Q5 ((asR f5 (idO (w 1)) g5 ∙ (U2 f5 ▹ g5)) ∙ (ruO f5 ▹ g5)) (f5 ◃ ruO g5) tt tt refl (τ5 of ok refl)
      (∙-ok sp (∙-ok sp (asR-ok sp of (idO-ok sp (O1OK.dy of)) ok refl refl) (▹-ok sp (U2-ok sp of) ok refl) refl refl refl)
               (▹-ok sp (ruO-ok sp of) ok refl) refl refl refl)
      (O2OK.dα (◃-ok sp of (ruO-ok sp ok) refl))

  luruLB-ok : ∀ {f g} → O1OK Γ f → O1OK Γ g → y f ≡ x g → BiOK sp (x f) (y g) (luruLB f g)
  luruLB-ok {o1 _ _ _} {o1 _ _ _} of og refl =
    lcB-ok sp GG.Q5 (id2 (f5 ⨾ g5)) ((f5 ◃ luO g5) ∙ (f5 ◃ ruO g5)) tt tt refl (τ5 of og refl)
      (id2-ok sp (⨾-ok sp of og refl))
      (O2OK.dα (∙-ok sp (◃-ok sp of (luO-ok sp og) refl) (◃-ok sp of (ruO-ok sp og) refl) refl refl refl))

  lr2B-ok : ∀ {f e k} → O1OK Γ f → O2OK Γ e → O1OK Γ k → x e ≡ y f → x k ≡ y e → BiOK sp (x f) (y k) (lr2B f e k)
  lr2B-ok {o1 _ _ _} {o2 _ _ _ _ _} {o1 _ _ _} of oe ok refl refl =
    lcB-ok sp GG.Qlr (asR fQ iQ kQ ∙ ((fQ ◃ eQ) ▹ kQ)) ((fQ ◃ (eQ ▹ kQ)) ∙ asR fQ gQ kQ) tt tt refl (τlr of oe ok refl refl)
      (∙-ok sp (asR-ok sp of (s1′ oe) ok refl refl) (▹-ok sp (◃-ok sp of oe refl) ok refl) refl refl refl)
      (O2OK.dα (∙-ok sp (◃-ok sp of (▹-ok sp oe ok refl) refl) (asR-ok sp of (t1′ oe) ok refl refl) refl refl refl))
    where fQ = o1 (w 2) (w 0) (w 1)
          iQ = o1 (w 4) (w 1) (w 3)
          gQ = o1 (w 5) (w 1) (w 3)
          eQ = o2 (w 6) (w 1) (w 3) (w 4) (w 5)
          kQ = o1 (w 8) (w 3) (w 7)

  lr3B-ok : ∀ {f e k} → O1OK Γ f → O2OK Γ e → O1OK Γ k → x e ≡ y f → x k ≡ y e → BiOK sp (x f) (y k) (lr3B f e k)
  lr3B-ok {o1 _ _ _} {o2 _ _ _ _ _} {o1 _ _ _} of oe ok refl refl =
    lcB-ok sp GG.Qlr ((asR fQ iQ kQ ∙ ((fQ ◃ eQ) ▹ kQ)) ∙ asL fQ gQ kQ) (fQ ◃ (eQ ▹ kQ)) tt tt refl (τlr of oe ok refl refl)
      (∙-ok sp (∙-ok sp (asR-ok sp of (s1′ oe) ok refl refl) (▹-ok sp (◃-ok sp of oe refl) ok refl) refl refl refl)
               (asL-ok sp of (t1′ oe) ok refl refl) refl refl refl)
      (O2OK.dα (◃-ok sp of (▹-ok sp oe ok refl) refl))
    where fQ = o1 (w 2) (w 0) (w 1)
          iQ = o1 (w 4) (w 1) (w 3)
          gQ = o1 (w 5) (w 1) (w 3)
          eQ = o2 (w 6) (w 1) (w 3) (w 4) (w 5)
          kQ = o1 (w 8) (w 3) (w 7)

------------------------------------------------------------------------
-- The n-ary distributivity cell (lnest of n 2-cells) ▹ k ⇛ lnest of
-- the whiskered 2-cells, at the lengths BrepUniYGenG uses (2, 3, 4, 6).

open GG using (rwDistN; rwDistNB; lnO; varO; mapL; upToL)

module _ (sp : SidePure) {Γ : Ctx} where

  private
    w : Nat → Tm
    w = var
    kQn : Nat → O1
    kQn n = o1 (w (suc (suc (suc (P3.gIx n))))) (w 1) (w (suc (suc (P3.gIx n))))
    lN rN : Nat → O2
    lN n = lnO (mapL varO (upToL n)) ▹ kQn n
    rN n = lnO (mapL (λ a → a ▹ kQn n) (mapL varO (upToL n)))
    Qd : Nat → Ctx
    Qd n = P3.Qn n ▸ ⋆ ▸ arr ⋆ (w 1) (w (suc (suc (P3.gIx n))))

  rwDistN2-ok : ∀ {a b k} → O2OK Γ a → O2OK Γ b → O1OK Γ k →
                x b ≡ x a → y b ≡ y a → s b ≡ t a → x k ≡ y a → BiOK sp (x a) (y k) (rwDistNB (a ∷ b ∷ []) k)
  rwDistN2-ok {o2 _ _ _ _ _} {o2 _ _ _ _ _} {o1 _ _ _} oa ob ok refl refl refl refl =
    lcB-ok sp (Qd 2) (lN 2) (rN 2) tt tt refl
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O2OK.dx oa))) (O2OK.dx oa) tt) (O2OK.dy oa) tt)
        (O2OK.ds oa) tt) (O2OK.dt oa) tt) (O2OK.dα oa) tt) (O2OK.dt ob) tt) (O2OK.dα ob) tt) (O1OK.dy ok) tt) (O1OK.df ok) tt)
      (▹-ok sp (∙-ok sp oa ob refl refl refl) ok refl)
      (O2OK.dα (∙-ok sp (▹-ok sp oa ok refl) (▹-ok sp ob ok refl) refl refl refl))

  rwDistN3-ok : ∀ {a1} {a2} {a3} {k} → O2OK Γ a1 → O2OK Γ a2 → O2OK Γ a3 → O1OK Γ k →
                x a2 ≡ x a1 → y a2 ≡ y a1 → s a2 ≡ t a1 → x a3 ≡ x a1 → y a3 ≡ y a1 → s a3 ≡ t a2 → x k ≡ y a1 →
                BiOK sp (x a1) (y k) (rwDistNB (a1 ∷ a2 ∷ a3 ∷ []) k)
  rwDistN3-ok {o2 _ _ _ _ _} {o2 _ _ _ _ _} {o2 _ _ _ _ _} {o1 _ _ _} q1 q2 q3 ok refl refl refl refl refl refl refl =
    lcB-ok sp (Qd 3) (lN 3) (rN 3) tt tt refl
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O2OK.dx q1))) (O2OK.dx q1) tt) (O2OK.dy q1) tt) (O2OK.ds q1) tt) (O2OK.dt q1) tt) (O2OK.dα q1) tt) (O2OK.dt q2) tt) (O2OK.dα q2) tt) (O2OK.dt q3) tt) (O2OK.dα q3) tt) (O1OK.dy ok) tt) (O1OK.df ok) tt)
      (▹-ok sp (∙-ok sp (∙-ok sp q1 q2 refl refl refl) q3 refl refl refl) ok refl)
      (O2OK.dα (∙-ok sp (∙-ok sp (▹-ok sp q1 ok refl) (▹-ok sp q2 ok refl) refl refl refl) (▹-ok sp q3 ok refl) refl refl refl))

  rwDistN4-ok : ∀ {a1} {a2} {a3} {a4} {k} → O2OK Γ a1 → O2OK Γ a2 → O2OK Γ a3 → O2OK Γ a4 → O1OK Γ k →
                x a2 ≡ x a1 → y a2 ≡ y a1 → s a2 ≡ t a1 → x a3 ≡ x a1 → y a3 ≡ y a1 → s a3 ≡ t a2 → x a4 ≡ x a1 → y a4 ≡ y a1 → s a4 ≡ t a3 → x k ≡ y a1 →
                BiOK sp (x a1) (y k) (rwDistNB (a1 ∷ a2 ∷ a3 ∷ a4 ∷ []) k)
  rwDistN4-ok {o2 _ _ _ _ _} {o2 _ _ _ _ _} {o2 _ _ _ _ _} {o2 _ _ _ _ _} {o1 _ _ _} q1 q2 q3 q4 ok refl refl refl refl refl refl refl refl refl refl =
    lcB-ok sp (Qd 4) (lN 4) (rN 4) tt tt refl
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O2OK.dx q1))) (O2OK.dx q1) tt) (O2OK.dy q1) tt) (O2OK.ds q1) tt) (O2OK.dt q1) tt) (O2OK.dα q1) tt) (O2OK.dt q2) tt) (O2OK.dα q2) tt) (O2OK.dt q3) tt) (O2OK.dα q3) tt) (O2OK.dt q4) tt) (O2OK.dα q4) tt) (O1OK.dy ok) tt) (O1OK.df ok) tt)
      (▹-ok sp (∙-ok sp (∙-ok sp (∙-ok sp q1 q2 refl refl refl) q3 refl refl refl) q4 refl refl refl) ok refl)
      (O2OK.dα (∙-ok sp (∙-ok sp (∙-ok sp (▹-ok sp q1 ok refl) (▹-ok sp q2 ok refl) refl refl refl) (▹-ok sp q3 ok refl) refl refl refl) (▹-ok sp q4 ok refl) refl refl refl))

  rwDistN6-ok : ∀ {a1} {a2} {a3} {a4} {a5} {a6} {k} → O2OK Γ a1 → O2OK Γ a2 → O2OK Γ a3 → O2OK Γ a4 → O2OK Γ a5 → O2OK Γ a6 → O1OK Γ k →
                x a2 ≡ x a1 → y a2 ≡ y a1 → s a2 ≡ t a1 → x a3 ≡ x a1 → y a3 ≡ y a1 → s a3 ≡ t a2 → x a4 ≡ x a1 → y a4 ≡ y a1 → s a4 ≡ t a3 → x a5 ≡ x a1 → y a5 ≡ y a1 → s a5 ≡ t a4 → x a6 ≡ x a1 → y a6 ≡ y a1 → s a6 ≡ t a5 → x k ≡ y a1 →
                BiOK sp (x a1) (y k) (rwDistNB (a1 ∷ a2 ∷ a3 ∷ a4 ∷ a5 ∷ a6 ∷ []) k)
  rwDistN6-ok {o2 _ _ _ _ _} {o2 _ _ _ _ _} {o2 _ _ _ _ _} {o2 _ _ _ _ _} {o2 _ _ _ _ _} {o2 _ _ _ _ _} {o1 _ _ _} q1 q2 q3 q4 q5 q6 ok refl refl refl refl refl refl refl refl refl refl refl refl refl refl refl refl =
    lcB-ok sp (Qd 6) (lN 6) (rN 6) tt tt refl
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx (O2OK.dx q1))) (O2OK.dx q1) tt) (O2OK.dy q1) tt) (O2OK.ds q1) tt) (O2OK.dt q1) tt) (O2OK.dα q1) tt) (O2OK.dt q2) tt) (O2OK.dα q2) tt) (O2OK.dt q3) tt) (O2OK.dα q3) tt) (O2OK.dt q4) tt) (O2OK.dα q4) tt) (O2OK.dt q5) tt) (O2OK.dα q5) tt) (O2OK.dt q6) tt) (O2OK.dα q6) tt) (O1OK.dy ok) tt) (O1OK.df ok) tt)
      (▹-ok sp (∙-ok sp (∙-ok sp (∙-ok sp (∙-ok sp (∙-ok sp q1 q2 refl refl refl) q3 refl refl refl) q4 refl refl refl) q5 refl refl refl) q6 refl refl refl) ok refl)
      (O2OK.dα (∙-ok sp (∙-ok sp (∙-ok sp (∙-ok sp (∙-ok sp (▹-ok sp q1 ok refl) (▹-ok sp q2 ok refl) refl refl refl) (▹-ok sp q3 ok refl) refl refl refl) (▹-ok sp q4 ok refl) refl refl refl) (▹-ok sp q5 ok refl) refl refl refl) (▹-ok sp q6 ok refl) refl refl refl))

-- Whiskering a forward/backward pair, both sides.
open GG using (rw3B; lw3y)

module _ (sp : SidePure) {Γ : Ctx} where

  rw3B-ok : ∀ {xx b g} → Γ ⊢tm xx ∶ ⋆ → BiOK sp xx (x g) b → O1OK Γ g → BiOK sp xx (y g) (rw3B xx b g)
  rw3B-ok dxx ob og = record { fw = rw3-ok sp dxx (BiOK.fw ob) og ; bw = rw3-ok sp dxx (BiOK.bw ob) og }

  lw3y-ok : ∀ {f yy b} → O1OK Γ f → Γ ⊢tm yy ∶ ⋆ → BiOK sp (y f) yy b → BiOK sp (x f) yy (lw3y f yy b)
  lw3y-ok of dyy ob = record { fw = lw3-ok sp of dyy (BiOK.fw ob) ; bw = lw3-ok sp of dyy (BiOK.bw ob) }
