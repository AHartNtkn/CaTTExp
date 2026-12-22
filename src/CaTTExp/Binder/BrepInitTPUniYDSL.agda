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
-- checker accepts (BrepInitTPAuto.autoB, tt at a concrete statement);
-- ten of BrepUniYGenG's local coherences are typed through it here.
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
