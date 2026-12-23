------------------------------------------------------------------------
-- S52(b4), step 2, uni (first block): typing of BrepInit's fixed
-- coherences in any context, over BREP with BrepCoh, for any side
-- condition accepting pure CaTT's (SidePure) and any mark judgment:
-- identities, composition, the unitors, vertical composition of
-- 2-cells and its chains (vcL), and the right whisker of a 2-cell.
-- These are the glue of J2 (BrepInit's j2, e, e⁻). Their pasting
-- contexts, contexts and types are closed pure CaTT, certified by the
-- pure checker (by computation) and embedded; only the substitution is
-- typed in Γ.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Derived as Dv
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPCoh
  (b : CBase) (shape : P.Ctx → Maybe P.Ctx)
  (side : Signature.Ctx (cohSig b shape) → Signature.Ty (cohSig b shape) →
          Signature.Tm (cohSig b shape) → Signature.Tm (cohSig b shape) → Bool)
  (mark : Signature.Ctx (cohSig b shape) → BM.Mark → Signature.Tm (cohSig b shape) → Bool)
  where

open CBase b
open Signature (cohSig b shape) hiding (K; _==K_; ==K-sound; ty; Valid; valid?)
open import CaTTExp.Binder.TypingWith (cohSig b shape) side mark
open import CaTTExp.Binder.PureEmbed (cohSig b shape) side mark
import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  (λ _ _ → var 0) (λ _ → var 0) (λ _ _ → var 0) (λ _ _ → var 0) as BI

open CohConstruction K _==K_ ==K-sound top? shape using (comp)

fromJust : {A : Set} (m : Maybe A) → T (is-just m) → A
fromJust (just a) _ = a

-- The context of a typed term is well formed.
mutual
  tm-ctx : ∀ {Γ t A} → Γ ⊢tm t ∶ A → Γ ⊢ctx
  tm-ctx (var-wf w _)        = w
  tm-ctx (coh-wf _ _ _ _ s)  = sub-ctx s
  tm-ctx (cst-wf w _)        = w
  tm-ctx (bnd-wf _ _ _ _ as) = args-ctx as

  sub-ctx : ∀ {Γ σ Δ} → Γ ⊢sub σ ∶ Δ → Γ ⊢ctx
  sub-ctx (⟨⟩-wf w)    = w
  sub-ctx (,-wf s _ _) = sub-ctx s

  args-ctx : ∀ {Γ ts Θ} → Γ ⊢args ts ∶ Θ → Γ ⊢ctx
  args-ctx (⟨⟩-a w)    = w
  args-ctx (,-a s _ _) = args-ctx s

-- A closed pure coherence Q ⊢ coh : arr A t u, certified by the pure
-- checker, typed at any substitution into its embedded context.
module _ (sp : SidePure) where

  cohP : ∀ {Γ σ} (Q : P.Ctx) (A : P.Ty) (t u : P.Tm) →
         (p : T (is-just (P.checkPs Q))) (w : T (is-just (P.checkCtx Q))) →
         (a : T (is-just (P.checkTy Q (fromJust (P.checkCtx Q) w) (P.arr A t u)))) →
         T (P.cattSide Q A t u) →
         Γ ⊢sub σ ∶ embCtx Q →
         Γ ⊢tm coh (embCtx Q) (embTy (P.arr A t u)) σ ∶ embTy (P.arr A t u) [ σ ]ty
  cohP Q A t u p w a s γ =
    coh-wf (ps-emb₀ (fromJust (P.checkPs Q) p)) (ctx-emb sp (fromJust (P.checkCtx Q) w))
           (ty-emb sp (fromJust (P.checkTy Q (fromJust (P.checkCtx Q) w) (P.arr A t u)) a)) (sp Q A t u s) γ

  idT-wf : ∀ {Γ x} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm BI.idT x ∶ arr ⋆ x x
  idT-wf {Γ} {x} dx =
    cohP (P.ε P.▸ P.⋆) P.⋆ (P.var 0) (P.var 0) tt tt tt tt (,-wf (⟨⟩-wf (tm-ctx dx)) dx tt)

  private
    pIdComp : P.Tm
    pIdComp = P.coh (Dv.BK 0 0) (Dv.wK 0 0)
      (P.⟨⟩ P.,ₛ P.var 0 P.,ₛ P.var 0
            P.,ₛ P.coh (P.ε P.▸ P.⋆) (P.arr P.⋆ (P.var 0) (P.var 0)) (P.⟨⟩ P.,ₛ P.var 0)
            P.,ₛ P.var 1 P.,ₛ P.var 2)
    PC1 : P.Ctx
    PC1 = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (P.var 0) (P.var 1)
    VC : P.Ctx
    VC = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (P.var 0) (P.var 1) P.▸ P.arr P.⋆ (P.var 0) (P.var 1)
           P.▸ P.arr (P.arr P.⋆ (P.var 0) (P.var 1)) (P.var 2) (P.var 3)
           P.▸ P.arr P.⋆ (P.var 0) (P.var 1) P.▸ P.arr (P.arr P.⋆ (P.var 0) (P.var 1)) (P.var 3) (P.var 5)

  -- f ; g : x → z, for f : x → y and g : y → z.
  comp-wf : ∀ {Γ x y z f g} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm y ∶ ⋆ → Γ ⊢tm z ∶ ⋆ →
            Γ ⊢tm f ∶ arr ⋆ x y → Γ ⊢tm g ∶ arr ⋆ y z →
            Γ ⊢tm comp f (arr ⋆ x y) z g ∶ arr ⋆ x z
  comp-wf dx dy dZ df dg =
    cohP (Dv.BK 0 0) P.⋆ (P.var 0) (P.var 3) tt tt tt tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dx)) dx tt) dy tt) df tt) dZ tt) dg tt)

  idComp-wf : ∀ {Γ x y f} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm y ∶ ⋆ → Γ ⊢tm f ∶ arr ⋆ x y →
              Γ ⊢tm BI.idComp x y f ∶ arr ⋆ x y
  idComp-wf dx dy df = comp-wf dx dx dy (idT-wf dx) df

  -- The unitors f ⇒ id ; f and id ; f ⇒ f.
  lu-wf : ∀ {Γ x y f} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm y ∶ ⋆ → Γ ⊢tm f ∶ arr ⋆ x y →
          Γ ⊢tm BI.lu x y f ∶ arr (arr ⋆ x y) f (BI.idComp x y f)
  lu-wf dx dy df =
    cohP PC1 (P.arr P.⋆ (P.var 0) (P.var 1)) (P.var 2) pIdComp tt tt tt tt
      (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dx)) dx tt) dy tt) df tt)

  ru-wf : ∀ {Γ x y f} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm y ∶ ⋆ → Γ ⊢tm f ∶ arr ⋆ x y →
          Γ ⊢tm BI.ru x y f ∶ arr (arr ⋆ x y) (BI.idComp x y f) f
  ru-wf dx dy df =
    cohP PC1 (P.arr P.⋆ (P.var 0) (P.var 1)) pIdComp (P.var 2) tt tt tt tt
      (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dx)) dx tt) dy tt) df tt)

  -- α ; β : f ⇒ h, for α : f ⇒ g and β : g ⇒ h.
  vc2-wf : ∀ {Γ x y f g h α β} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm y ∶ ⋆ →
           Γ ⊢tm f ∶ arr ⋆ x y → Γ ⊢tm g ∶ arr ⋆ x y → Γ ⊢tm h ∶ arr ⋆ x y →
           Γ ⊢tm α ∶ arr (arr ⋆ x y) f g → Γ ⊢tm β ∶ arr (arr ⋆ x y) g h →
           Γ ⊢tm BI.vc2 x y f g h α β ∶ arr (arr ⋆ x y) f h
  vc2-wf dx dy df dg dh dα dβ =
    cohP VC (P.arr P.⋆ (P.var 0) (P.var 1)) (P.var 2) (P.var 5) tt tt tt tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dx)) dx tt) dy tt) df tt) dg tt) dα tt) dh tt) dβ tt)

  -- The right whisker α ▹ h : a ; h ⇒ b ; h, for α : a ⇒ b (a, b : x → x′), h : x′ → z.
  whisk-wf : ∀ {Γ x x′ z a b′ α h} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm x′ ∶ ⋆ → Γ ⊢tm z ∶ ⋆ →
             Γ ⊢tm a ∶ arr ⋆ x x′ → Γ ⊢tm b′ ∶ arr ⋆ x x′ → Γ ⊢tm α ∶ arr (arr ⋆ x x′) a b′ →
             Γ ⊢tm h ∶ arr ⋆ x′ z →
             Γ ⊢tm BI.whisk α x x′ a b′ z h ∶ arr (arr ⋆ x z) (comp a (arr ⋆ x x′) z h) (comp b′ (arr ⋆ x x′) z h)
  whisk-wf dx dx′ dZ da db dα dh =
    cohP (Dv.BK 0 1) _ _ _ tt tt tt tt
      (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dx)) dx tt) dx′ tt) da tt) db tt) dα tt) dZ tt) dh tt)

  -- A chain of 2-cells f₀ ⇒ f₁ ⇒ … ⇒ h between 1-cells x → y, as vcL
  -- takes it: steps (α_i, f_i).
  data Chain (Γ : Ctx) (x y : Tm) : Tm → List (Tm × Tm) → Tm → Set where
    done : ∀ {g} → Chain Γ x y g [] g
    step : ∀ {g β h rest h′} → Γ ⊢tm β ∶ arr (arr ⋆ x y) g h → Γ ⊢tm h ∶ arr ⋆ x y →
           Chain Γ x y h rest h′ → Chain Γ x y g ((β , h) ∷ rest) h′

  vcGo-wf : ∀ {Γ x y f acc g rest h} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm y ∶ ⋆ →
            Γ ⊢tm f ∶ arr ⋆ x y → Γ ⊢tm g ∶ arr ⋆ x y → Γ ⊢tm acc ∶ arr (arr ⋆ x y) f g →
            Chain Γ x y g rest h → Γ ⊢tm BI.vcGo x y f acc g rest ∶ arr (arr ⋆ x y) f h
  vcGo-wf dx dy df dg dacc done            = dacc
  vcGo-wf dx dy df dg dacc (step dβ dh ch) = vcGo-wf dx dy df dh (vc2-wf dx dy df dg dh dacc dβ) ch

  -- The composite of a nonempty chain.
  vcL-wf : ∀ {Γ x y f α g rest h} → Γ ⊢tm x ∶ ⋆ → Γ ⊢tm y ∶ ⋆ → Γ ⊢tm f ∶ arr ⋆ x y →
           Chain Γ x y f ((α , g) ∷ rest) h → Γ ⊢tm BI.vcL x y f ((α , g) ∷ rest) ∶ arr (arr ⋆ x y) f h
  vcL-wf dx dy df (step dα dg ch) = vcGo-wf dx dy df dg dα ch
