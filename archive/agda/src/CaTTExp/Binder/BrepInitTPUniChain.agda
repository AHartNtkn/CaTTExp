------------------------------------------------------------------------
-- S52(b4), step 2, uni (block 6): the chains e⁻ : π_gen ⇒ id_L and
-- e : id_L ⇒ π_gen of BrepInit's step 3 (L = ∀Δ.X_k, k a sort), as
-- vertical composites of their typed binder steps:
--   e⁻ = η⁻(π_gen) ; Λ(cX) ; Λ(lu) ; η(id),
--   e  = η⁻(id) ; Λ(ru) ; Λ(cXI) ; η(π_gen),
-- for the telescopes BrepInitTPGen covers (binder-free Γ, Δ).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPUniChain
  (b : CBase) (shape : P.Ctx → Maybe P.Ctx)
  (side : Signature.Ctx (cohSig b shape) → Signature.Ty (cohSig b shape) →
          Signature.Tm (cohSig b shape) → Signature.Tm (cohSig b shape) → Bool)
  (mark : Signature.Ctx (cohSig b shape) → BM.Mark → Signature.Tm (cohSig b shape) → Bool)
  (triBF : Signature.Ctx (cohSig b shape) → Signature.Sub (cohSig b shape) → Signature.Tm (cohSig b shape))
  (lawEtaLF : Signature.Ctx (cohSig b shape) → Signature.Tm (cohSig b shape))
  (triFF : Signature.Ctx (cohSig b shape) → Signature.Sub (cohSig b shape) → Signature.Tm (cohSig b shape))
  (lawBetaLF : Signature.Ctx (cohSig b shape) → Signature.Sub (cohSig b shape) → Signature.Tm (cohSig b shape))
  where

open CBase b
open Signature (cohSig b shape) hiding (K; _==K_; ==K-sound; ty; Valid; valid?)
open import CaTTExp.Binder.SyntaxLemmas K CF
open import CaTTExp.Binder.TypingWith (cohSig b shape) side mark
open import CaTTExp.Binder.BrepInitTP b shape side mark
open CohConstruction K _==K_ ==K-sound top? shape
  using (shapeOK; ncells; cellTy; comp; okBelowK)
open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
  using (positive; sorts)
open import CaTTExp.Binder.Laws (cohSig b shape) using (Closed)
import CaTTExp.Binder.BrepInitTPRen (cohSig b shape) side mark as R
open import CaTTExp.Binder.PureEmbed (cohSig b shape) side mark using (SidePure)
import CaTTExp.Binder.BrepInitTPCoh b shape side mark as TC
import CaTTExp.Binder.BrepInitTPEta b shape side mark as TE
import CaTTExp.Binder.BrepInitTPLamCell b shape side mark as TL
import CaTTExp.Binder.BrepInitTPGen b shape side mark triBF lawEtaLF triFF lawBetaLF as TG
import CaTTExp.Binder.BrepInitTPEtaGen b shape side mark triBF lawEtaLF triFF lawBetaLF as TEG
import CaTTExp.Binder.BrepInitTPLamCone b shape side mark triBF lawEtaLF triFF lawBetaLF as TLC
import CaTTExp.Binder.BrepInitTPConeArgs b shape side mark triBF lawEtaLF triFF lawBetaLF as TCG
open TCG using (args-len′; pick-in)
open import CaTTExp.Binder.BrepInitTPConeAt b shape side mark using (module AtBrepInitCone; coneArgs; pickOr-++l; pickOr-++r; ++ₛ-assoc)
import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF as BI

------------------------------------------------------------------------
-- Slicing an appended argument list (J2 reads σ, h, h′ off its 3m
-- arguments by position).

upTo-eq : ∀ D τ (f : Nat → Tm) → (∀ i → T (i <ℕ lenₛ τ) → f i ≡ pickOr τ i BI.junk) → BI.upTo D f (lenₛ τ) ≡ τ
upTo-eq D ⟨⟩       f h = refl
upTo-eq D (τ ,ₛ t) f h =
  cong₂ _,ₛ_ (upTo-eq D τ f (λ i p → trans (h i (<-trans i (lenₛ τ) (suc (lenₛ τ)) p (<-self (lenₛ τ)))) (drop i p)))
             (trans (h (lenₛ τ) (<-self (lenₛ τ))) top)
  where
  top : pickOr (τ ,ₛ t) (lenₛ τ) BI.junk ≡ t
  top rewrite ==ℕ-refl′ (lenₛ τ) = refl
  drop : ∀ i → T (i <ℕ lenₛ τ) → pickOr (τ ,ₛ t) i BI.junk ≡ pickOr τ i BI.junk
  drop i p rewrite <→≢ i (lenₛ τ) p = refl

<-plus : ∀ a i n → T (i <ℕ n) → T ((a + i) <ℕ (a + n))
<-plus zero    i n p = p
<-plus (suc a) i n p = <-plus a i n p

slice : ∀ D ρ τ υ → BI.upTo D (λ i → pickOr (ρ ++ₛ τ ++ₛ υ) (lenₛ ρ + i) BI.junk) (lenₛ τ) ≡ τ
slice D ρ τ υ = upTo-eq D τ _ λ i p →
  trans (pickOr-++l (ρ ++ₛ τ) υ (lenₛ ρ + i) BI.junk (subst (λ z → T ((lenₛ ρ + i) <ℕ z)) (sym (lenₛ-++ ρ τ)) (<-plus (lenₛ ρ) i (lenₛ τ) p)))
        (pickOr-++r ρ τ i BI.junk p)

⟨⟩-++ : ∀ σ → ⟨⟩ ++ₛ σ ≡ σ
⟨⟩-++ ⟨⟩       = refl
⟨⟩-++ (σ ,ₛ t) = cong (_,ₛ t) (⟨⟩-++ σ)

-- A sort entry of a typed argument list is typed at ⋆.
args-star : ∀ {G ts Θ i} → G ⊢args ts ∶ Θ → lookup Θ i ≡ just ⋆ → G ⊢tm pickOr ts i BI.junk ∶ ⋆
args-star {i = i} (⟨⟩-a _) ()
args-star {G} {ts ,ₛ t} {Θ ▸[ ms ] B} {i} (,-a s d _) l rewrite args-len′ s with i ==ℕ len Θ
... | true  with l
...   | refl = d
args-star {G} {ts ,ₛ t} {Θ ▸[ ms ] B} {i} (,-a s d _) l | false = args-star s l

module Chains (closed : Closed) (sp : SidePure) (mren : R.MarkRenB closed) (selfm : R.SelfMark)
         (cell0 : ∀ X L → cellTy pt 0 (X ∷ L ∷ []) ≡ arr ⋆ L X)
         {Γ Δ : Ctx} (nΓ : T (R.nbCtx Γ)) (nΔ : T (R.nbCtx Δ)) (e : (Δ ==Ctx Δ) ≡ true)
         (sc : T (scTel? (len Γ) Δ)) (lc : T (lcTel? 1 Δ)) (wf : (Γ ⧺ openTel (len Γ) Δ) ⊢ctx)
         (sh : T (shapeOK pt)) (nc : ncells pt ≡ 1) (pos : T (positive Δ))
         (ents : ∀ i {A} → lookup Δ i ≡ just A → TG.Ent Γ Δ i) (nm : T (TG.noMarks Δ))
         {k : Nat} (km : T (k <ℕ len Δ)) (ks : T (k <ℕ sorts Δ)) (lk : lookup Δ k ≡ just ⋆)
         -- ==Tm reflexivity of the bodies (by computation at each concrete telescope)
         (eg : (BI.πg Δ k ==Tm BI.πg Δ k) ≡ true) (egX : (BI.gX Δ k ==Tm BI.gX Δ k) ≡ true)
         (eπ : (BI.πX Δ k ==Tm BI.πX Δ k) ≡ true)
         (ec : (BI.cX Δ k ==Tm BI.cX Δ k) ≡ true) (ecI : (BI.cXI Δ k ==Tm BI.cXI Δ k) ≡ true) where

  private
    L : Tm
    L = allXt Δ k
    wΓ : Γ ⊢ctx
    wΓ = prefix-wf Γ (openTel (len Γ) Δ) wf
    dL : Γ ⊢tm L ∶ ⋆
    dL = allX-wf {Γ} {Δ} {k} sc lc wf sh pos km ks lk
    module G0 = TG.At closed sp mren selfm cell0 {Γ} {Δ} nΓ nΔ e sc lc wf sh nc pos ents ε wΓ
    module EG = TEG.AtGen closed sp mren selfm cell0 {Γ} {Δ} nΓ nΔ e sc lc wf sh nc pos ents nm {k} km ks lk eg
    module LC = TLC.ConeBody closed sp mren selfm cell0 {Γ} {Δ} {k} nΓ nΔ e sc lc wf sh nc pos ents nm km ks lk

    dπg : Γ ⊢tm BI.πg Δ k ∶ arr ⋆ L L
    dπg = G0.πgen-wf nm km ks lk
    did : Γ ⊢tm BI.idT L ∶ arr ⋆ L L
    did = TC.idT-wf sp dL
    dΛg : Γ ⊢tm BI.lamMap Δ k (BI.gX Δ k) ∶ arr ⋆ L L
    dΛg = EG.lamGen-wf
    dΛπ : Γ ⊢tm BI.lamMap Δ k (BI.πX Δ k) ∶ arr ⋆ L L
    dΛπ = TL.lamπ-wf closed sp mren selfm cell0 nΓ nΔ e sc lc wf sh nc pos km ks lk
    dΛi : Γ ⊢tm BI.lamMap Δ k (BI.iX Δ k) ∶ arr ⋆ L L
    dΛi = TE.lamIdπ-wf closed sp mren selfm cell0 nΓ nΔ e sc lc wf sh nc pos km ks lk

  -- e⁻ : π_gen ⇒ id_L.
  eI-wf : Γ ⊢tm BI.e⁻ Δ k ∶ arr (arr ⋆ L L) (BI.πg Δ k) (BI.idT L)
  eI-wf = TC.vcL-wf sp dL dL dπg
    (TC.step EG.etaIGen-wf dΛg
    (TC.step (LC.lamCone-wf egX eπ ec) dΛπ
    (TC.step (TL.lamLu-wf closed sp mren selfm cell0 nΓ nΔ e sc lc wf sh nc pos km ks lk) dΛi
    (TC.step (TE.etaId-wf closed sp mren nΓ nΔ e sc lc wf sh pos km ks lk) did
     TC.done))))

  -- e : id_L ⇒ π_gen.
  e-wf : Γ ⊢tm BI.e Δ k ∶ arr (arr ⋆ L L) (BI.idT L) (BI.πg Δ k)
  e-wf = TC.vcL-wf sp dL dL did
    (TC.step (TE.etaIId-wf closed sp mren nΓ nΔ e sc lc wf sh pos km ks lk) dΛi
    (TC.step (TL.lamRu-wf closed sp mren selfm cell0 nΓ nΔ e sc lc wf sh nc pos km ks lk) dΛπ
    (TC.step (LC.lamConeI-wf eπ egX ecI) dΛg
    (TC.step EG.etaGen-wf dπg
     TC.done))))

  ----------------------------------------------------------------------
  -- J2 at sort k (BrepInit's j2, the image of uni_k) at arguments
  -- σ ++ h ++ h′: the model σ, and h, h′ such that genModel ++ σ ++ h
  -- and genModel ++ σ ++ h′ are arguments of the cone rule (h, h′
  -- morphisms from the generic model to σ):
  --   h_k ⇒ id ; h_k ⇒ π_gen ; h_k ⇒ π_σ ⇒ π_gen ; h′_k ⇒ id ; h′_k ⇒ h′_k.

  module J2At {σ hs hs′ : Sub} (aσ : Γ ⊢args σ ∶ Δ)
              (lh : lenₛ hs ≡ len Δ) (lh′ : lenₛ hs′ ≡ len Δ)
              (ah  : Γ ⊢args (BI.genModel Δ ++ₛ σ ++ₛ hs)  ∶ coneArgs Δ)
              (ah′ : Γ ⊢args (BI.genModel Δ ++ₛ σ ++ₛ hs′) ∶ coneArgs Δ)
              (dhk  : Γ ⊢tm pickOr hs  k BI.junk ∶ arr ⋆ (allXt Δ k) (pickOr σ k BI.junk))
              (dhk′ : Γ ⊢tm pickOr hs′ k BI.junk ∶ arr ⋆ (allXt Δ k) (pickOr σ k BI.junk)) where

    private
      m = len Δ
      gen = BI.genModel Δ
      ts = σ ++ₛ hs ++ₛ hs′
      σk hk hk′ : Tm
      σk  = pickOr σ k BI.junk
      hk  = pickOr hs k BI.junk
      hk′ = pickOr hs′ k BI.junk
      lσ : lenₛ σ ≡ m
      lσ = args-len′ aσ
      lg : lenₛ gen ≡ m
      lg = TG.lenₛ-genPre Δ m
      module C0 = TCG.At closed sp mren selfm cell0 {Γ} {Δ} nΓ nΔ e sc lc wf sh nc pos ents nm ε wΓ (G0.genModel-args nm)
      ob : T (okBelowK (sorts Δ) (len Δ) Δ)
      ob = C0.okBelow Δ ε refl
      kσ : T (k <ℕ lenₛ σ)
      kσ = subst (λ z → T (k <ℕ z)) (sym lσ) km
      dσk : Γ ⊢tm σk ∶ ⋆
      dσk = args-star aσ lk
      dπσ : Γ ⊢tm legXt Δ k σ ∶ arr ⋆ L σk
      dπσ = subst (Γ ⊢tm legXt Δ k σ ∶_)
        (trans (cong (opTy 0 σ) (cell0 (bvar 0 k) L))
               (cong₂ (arr ⋆) (opTm-lc 0 σ L (∧T (∧T lc tt) tt)) (pick-in σ k (bvar 0 k) BI.junk kσ)))
        (legX-wf {Γ} {Δ} {k} {σ} sc lc wf sh (subst (λ c → T (0 <ℕ c)) (sym nc) tt) pos km ks lk aσ)
      gk : pickOr gen k (bvar 0 k) ≡ L
      gk = TG.pick-sort Δ m k (bvar 0 k) km ks
      pσ : pickOr σ k (bvar 0 (m + k)) ≡ σk
      pσ = pick-in σ k _ _ kσ
      ph : ∀ hs₀ → lenₛ hs₀ ≡ m → pickOr hs₀ k (bvar 0 (m + m + k)) ≡ pickOr hs₀ k BI.junk
      ph hs₀ l = pick-in hs₀ k _ _ (subst (λ z → T (k <ℕ z)) (sym l) km)

      c3 : ∀ {l l′ a a′ h h′} → l ≡ l′ → a ≡ a′ → h ≡ h′ →
           comp (legXt Δ k gen) (arr ⋆ L l) a h ≡ comp (BI.πg Δ k) (arr ⋆ L l′) a′ h′
      c3 refl refl refl = refl
      dcone : Γ ⊢tm BI.coneAt Δ k gen σ hs ∶ arr (arr ⋆ L σk) (comp (BI.πg Δ k) (arr ⋆ L L) σk hk) (legXt Δ k σ)
      dcone = subst (Γ ⊢tm BI.coneAt Δ k gen σ hs ∶_)
        (cong₂ (λ a c → arr (arr ⋆ L a) c (legXt Δ k σ)) pσ
               (c3 gk pσ (ph hs lh)))
        (AtBrepInitCone.coneAt-wf triBF lawEtaLF triFF lawBetaLF {Γ} {Δ} {k} {gen} {σ} {hs} sc lc wf sh pos km ks lk ob
           lg lσ (subst (λ z → T (k <ℕ z)) (sym lh) km) ah)
      dconeI : Γ ⊢tm BI.coneIAt Δ k gen σ hs′ ∶ arr (arr ⋆ L σk) (legXt Δ k σ) (comp (BI.πg Δ k) (arr ⋆ L L) σk hk′)
      dconeI = subst (Γ ⊢tm BI.coneIAt Δ k gen σ hs′ ∶_)
        (cong₂ (λ a c → arr (arr ⋆ L a) (legXt Δ k σ) c) pσ
               (c3 gk pσ (ph hs′ lh′)))
        (AtBrepInitCone.coneIAt-wf triBF lawEtaLF triFF lawBetaLF {Γ} {Δ} {k} {gen} {σ} {hs′} sc lc wf sh pos km ks lk ob
           lg lσ (subst (λ z → T (k <ℕ z)) (sym lh′) km) ah′)

      -- j2 reads σ, h, h′ and their k-th components off ts.
      lσh : lenₛ (σ ++ₛ hs) ≡ m + m
      lσh = trans (lenₛ-++ σ hs) (cong₂ _+_ lσ lh)
      sl0 : BI.upTo Δ (λ i → pickOr ts i BI.junk) m ≡ σ
      sl0 = subst (λ z → BI.upTo Δ (λ i → pickOr ts i BI.junk) z ≡ σ) lσ
              (subst (λ ρ → BI.upTo Δ (λ i → pickOr ρ i BI.junk) (lenₛ σ) ≡ σ)
                     (trans (cong (_++ₛ (hs ++ₛ hs′)) (⟨⟩-++ σ)) (sym (++ₛ-assoc σ hs hs′)))
                     (slice Δ ⟨⟩ σ (hs ++ₛ hs′)))
      sl1 : BI.upTo Δ (λ i → pickOr ts (m + i) BI.junk) m ≡ hs
      sl1 = subst (λ z → BI.upTo Δ (λ i → pickOr ts (m + i) BI.junk) z ≡ hs) lh
              (subst (λ o → BI.upTo Δ (λ i → pickOr ts (o + i) BI.junk) (lenₛ hs) ≡ hs) lσ (slice Δ σ hs hs′))
      sl2 : BI.upTo Δ (λ i → pickOr ts (m + m + i) BI.junk) m ≡ hs′
      sl2 = subst (λ z → BI.upTo Δ (λ i → pickOr ts (m + m + i) BI.junk) z ≡ hs′) lh′
              (subst (λ o → BI.upTo Δ (λ i → pickOr ts (o + i) BI.junk) (lenₛ hs′) ≡ hs′) lσh (slice Δ (σ ++ₛ hs) hs′ ⟨⟩))
      pk0 : pickOr ts k BI.junk ≡ σk
      pk0 = trans (pickOr-++l (σ ++ₛ hs) hs′ k BI.junk (subst (λ z → T (k <ℕ z)) (sym (lenₛ-++ σ hs)) (<-+ k (lenₛ σ) (lenₛ hs) kσ)))
                  (pickOr-++l σ hs k BI.junk kσ)
      pk1 : pickOr ts (m + k) BI.junk ≡ hk
      pk1 = trans (pickOr-++l (σ ++ₛ hs) hs′ (m + k) BI.junk
                     (subst (λ z → T ((m + k) <ℕ z)) (sym lσh) (<-plus m k m km)))
                  (subst (λ o → pickOr (σ ++ₛ hs) (o + k) BI.junk ≡ hk) lσ
                     (pickOr-++r σ hs k BI.junk (subst (λ z → T (k <ℕ z)) (sym lh) km)))
      pk2 : pickOr ts (m + m + k) BI.junk ≡ hk′
      pk2 = subst (λ o → pickOr ts (o + k) BI.junk ≡ hk′) lσh
              (pickOr-++r (σ ++ₛ hs) hs′ k BI.junk (subst (λ z → T (k <ℕ z)) (sym lh′) km))

    -- BrepInit's j2, its arguments read off.
    J2F : Sub → Sub → Sub → Tm → Tm → Tm → Tm
    J2F σ₀ h₀ h₀′ a b c =
      BI.vcL L a b
        ( (BI.lu L a b , BI.idComp L a b)
        ∷ (BI.whisk (BI.e Δ k) L L (BI.idT L) (BI.πg Δ k) a b , comp (BI.πg Δ k) (arr ⋆ L L) a b)
        ∷ (BI.coneAt Δ k (BI.genModel Δ) σ₀ h₀ , legXt Δ k σ₀)
        ∷ (BI.coneIAt Δ k (BI.genModel Δ) σ₀ h₀′ , comp (BI.πg Δ k) (arr ⋆ L L) a c)
        ∷ (BI.whisk (BI.e⁻ Δ k) L L (BI.πg Δ k) (BI.idT L) a c , BI.idComp L a c)
        ∷ (BI.ru L a c , c)
        ∷ [])

    j2-unf : BI.j2 Δ k ts ≡ J2F (BI.upTo Δ (λ i → pickOr ts i BI.junk) m) (BI.upTo Δ (λ i → pickOr ts (m + i) BI.junk) m)
                                (BI.upTo Δ (λ i → pickOr ts (m + m + i) BI.junk) m)
                                (pickOr ts k BI.junk) (pickOr ts (m + k) BI.junk) (pickOr ts (m + m + k) BI.junk)
    j2-unf = refl

    j2≡ : BI.j2 Δ k ts ≡ J2F σ hs hs′ σk hk hk′
    j2≡ = trans j2-unf (trans (cong₃₃ sl0 sl1 sl2) (cong₃₄ pk0 pk1 pk2))
      where
      cong₃₃ : ∀ {a b c a′ b′ c′} → a ≡ a′ → b ≡ b′ → c ≡ c′ →
               J2F a b c (pickOr ts k BI.junk) (pickOr ts (m + k) BI.junk) (pickOr ts (m + m + k) BI.junk)
               ≡ J2F a′ b′ c′ (pickOr ts k BI.junk) (pickOr ts (m + k) BI.junk) (pickOr ts (m + m + k) BI.junk)
      cong₃₃ refl refl refl = refl
      cong₃₄ : ∀ {a b c a′ b′ c′} → a ≡ a′ → b ≡ b′ → c ≡ c′ → J2F σ hs hs′ a b c ≡ J2F σ hs hs′ a′ b′ c′
      cong₃₄ refl refl refl = refl

    -- J2 at sort k :  h_k ⇒ h′_k.
    j2-wf : Γ ⊢tm BI.j2 Δ k ts ∶ arr (arr ⋆ L σk) hk hk′
    j2-wf = subst (Γ ⊢tm_∶ arr (arr ⋆ L σk) hk hk′) (sym j2≡)
      (TC.vcL-wf sp dL dσk dhk
        (TC.step (TC.lu-wf sp dL dσk dhk) (TC.idComp-wf sp dL dσk dhk)
        (TC.step (TC.whisk-wf sp dL dL dσk did dπg e-wf dhk) dgh
        (TC.step dcone dπσ
        (TC.step dconeI dgh′
        (TC.step (TC.whisk-wf sp dL dL dσk dπg did eI-wf dhk′) (TC.idComp-wf sp dL dσk dhk′)
        (TC.step (TC.ru-wf sp dL dσk dhk′) dhk′
         TC.done)))))))
      where
      dgh : Γ ⊢tm comp (BI.πg Δ k) (arr ⋆ L L) σk hk ∶ arr ⋆ L σk
      dgh = TC.comp-wf sp dL dL dσk dπg dhk
      dgh′ : Γ ⊢tm comp (BI.πg Δ k) (arr ⋆ L L) σk hk′ ∶ arr ⋆ L σk
      dgh′ = TC.comp-wf sp dL dL dσk dπg dhk′
