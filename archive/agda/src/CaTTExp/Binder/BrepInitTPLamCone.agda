------------------------------------------------------------------------
-- S52(b4), step 2, uni (block 5): Λ on a 1-cell body α : a ⇒ b
-- (a, b : L → X_k, L = ∀Δ.X_k, k a sort) inside θ_k's telescope,
-- BrepInit's lamCell a b α : Λa ⇒ Λb, for any body whose opening at
-- the fresh variables is typed in Γ ⧺ open Δ ▸ (X_k → X_k) ▸ (L → L);
-- then at the cone bodies lamCell gX πX cX and lamCell πX gX cXI of
-- BrepInit's e and e⁻, for the telescopes BrepInitTPGen covers.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPLamCone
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
open import CaTTExp.Binder.BrepInitTPLam b shape side mark
  using (bvPre-≈; lc-bbTel; lc-mTel; lc-bbTm; lc-mTm; lc-bbSub; bbPre; sct-up; sc-bvPre; lc-bvPre; opSub-bvPre; cong₅)
open CohConstruction K _==K_ ==K-sound top? shape
  using (boundOK; shapeOK; tag; ncells; comp; lamOf; cellTy; bbTy; bbTm; bbTel; bbSub)
open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
  using (positive; sorts; bvPre)
open import CaTTExp.Binder.Laws (cohSig b shape) using (Closed)
import CaTTExp.Binder.BrepInitTPRen (cohSig b shape) side mark as R
open import CaTTExp.Binder.PureEmbed (cohSig b shape) side mark using (SidePure)
import CaTTExp.Binder.BrepInitTPLamCell b shape side mark as LC
open import CaTTExp.Binder.Scoping (cohSig b shape) side mark using (tm-lc; args-lc)
open import CaTTExp.Binder.BrepInitTPEtaGen b shape side mark triBF lawEtaLF triFF lawBetaLF using (tm-sc′; args-sc′)
import CaTTExp.Binder.BrepInitTPGen b shape side mark triBF lawEtaLF triFF lawBetaLF as TG
import CaTTExp.Binder.BrepInitTPConeArgs b shape side mark triBF lawEtaLF triFF lawBetaLF as TCG
import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF as BI

------------------------------------------------------------------------
-- The telescope and the term.

module Names (Δ : Ctx) (k : Nat) where
  L : Tm
  L = allXt Δ k
  θ : Ctx
  θ = Δ ▸ tag ⋆ (bvar 0 k)
  cellA : Tm → Tm → Ty
  cellA a c = arr (arr ⋆ L (bvar 0 k)) a c
  lamCellTel : Tm → Tm → Tm → Ctx
  lamCellTel a c α = θ ▸ tag ⋆ L ▸ tag (cellA a c) α
  lamCellOn : Tm → Tm → Tm → Tm
  lamCellOn a c α = bnd (old (brep kLam pt)) 0 (lamCellTel a c α) ⟨⟩
  Λ : Tm → Tm
  Λ a = lamOf θ L (arr ⋆ L (bvar 0 k)) a

open Names public

lamCell≡ : ∀ Δ k a c α → BI.lamCell Δ k a c α ≡ lamCellOn Δ k a c α
lamCell≡ Δ k a c α = refl

module _ (Δ : Ctx) (k : Nat) (a c α : Tm) (nc : ncells pt ≡ 1) (e : (Δ ==Ctx Δ) ≡ true)
         (ea : (a ==Tm a) ≡ true) (ec : (c ==Tm c) ≡ true) (eα : (α ==Tm α) ≡ true)
         (ba : bbTm 0 (len Δ) a ≡ true) (bc : bbTm 0 (len Δ) c ≡ true) (bα : bbTm 0 (len Δ) α ≡ true)
         (lc : T (lcTel? 1 Δ)) (sh : T (shapeOK pt)) (pos : T (positive Δ)) (km : T (k <ℕ len Δ)) (ks : T (k <ℕ sorts Δ)) where

  lamCellF-side′ : bside (old (brep kLam pt)) 0 (lamCellTel Δ k a c α) ≡ true
  lamCellF-side′
    rewrite nc | e | ==ℕ-refl′ k | ea | ec | eα
          | T→≡ sh | T→≡ (boundOK-pos Δ pos) | T→≡ km | T→≡ ks
          | lc-bbTel 1 (len Δ) Δ lc | lc-mTel 1 Δ lc | ba | bc | bα | e | ==ℕ-refl′ k | ea | ec = refl

  lamCellF-args : bargs (old (brep kLam pt)) 0 (lamCellTel Δ k a c α) ≡ ε
  lamCellF-args rewrite nc | e | ==ℕ-refl′ k | ea | ec | eα = refl

  lamCellF-res : bres (old (brep kLam pt)) 0 (lamCellTel Δ k a c α) ≡ arr (arr ⋆ (L Δ k) (L Δ k)) (Λ Δ k a) (Λ Δ k c)
  lamCellF-res rewrite nc | e | ==ℕ-refl′ k | ea | ec | eα = refl

------------------------------------------------------------------------
-- Scoping, local closure, bound-variable bounds and opening of an
-- appended argument list.

sc-++ : ∀ n σ τ → T (scSub? n σ) → T (scSub? n τ) → T (scSub? n (σ ++ₛ τ))
sc-++ n σ ⟨⟩       a _ = a
sc-++ n σ (τ ,ₛ t) a c = let (c₁ , c₂) = T∧ {scSub? n τ} c in ∧T (sc-++ n σ τ a c₁) c₂

lc-++′ : ∀ d σ τ → T (lcSub? d σ) → T (lcSub? d τ) → T (lcSub? d (σ ++ₛ τ))
lc-++′ d σ ⟨⟩       a _ = a
lc-++′ d σ (τ ,ₛ t) a c = let (c₁ , c₂) = T∧ {lcSub? d τ} c in ∧T (lc-++′ d σ τ a c₁) c₂

bb-++ : ∀ d m σ τ → T (bbSub d m σ) → T (bbSub d m τ) → T (bbSub d m (σ ++ₛ τ))
bb-++ d m σ ⟨⟩       a _ = a
bb-++ d m σ (τ ,ₛ t) a c = let (c₁ , c₂) = T∧ {bbSub d m τ} c in ∧T (bb-++ d m σ τ a c₁) c₂

op-++ : ∀ d ts σ τ → opSub d ts (σ ++ₛ τ) ≡ opSub d ts σ ++ₛ opSub d ts τ
op-++ d ts σ ⟨⟩       = refl
op-++ d ts σ (τ ,ₛ t) = cong (_,ₛ opTm d ts t) (op-++ d ts σ τ)

<-sss : ∀ m → T (m <ℕ suc (suc (suc m)))
<-sss zero    = tt
<-sss (suc m) = <-sss m

-- A typed binder occurrence has a scoped, locally closed telescope.
bnd-inv : ∀ {G t β y Tl ts A} → t ≡ bnd β y Tl ts → G ⊢tm t ∶ A → T (scTel? (len G) Tl) × T (lcTel? 1 Tl)
bnd-inv refl (bnd-wf s l _ _ _) = s , l

-- A binder occurrence over Δ's bound variables, bnd β 0 Tl (bvPre m):
-- scoped, locally closed at depth 1, bounded by m, and opened at the
-- fresh variables to bnd β 0 Tl (fresh n m).
module Pat (n m : Nat) (β : CF) (Tl : Ctx) (s : T (scTel? n Tl)) (l : T (lcTel? 1 Tl)) where
  pat-sc : T (scTm? n (bnd β 0 Tl (bvPre m)))
  pat-sc = ∧T s (≡→T (sc-bvPre n m))
  pat-lc : T (lcTm? 1 (bnd β 0 Tl (bvPre m)))
  pat-lc = ∧T (lcTel-suc Tl l) (≡→T (lc-bvPre 1 m tt))
  pat-bb : T (bbTm 0 m (bnd β 0 Tl (bvPre m)))
  pat-bb = ≡→T (cong₂ _∧_ (lc-bbTel 1 m Tl l) (bbPre m m (<-self m)))
  pat-op : ∀ M → T (m <ℕ suc M) → opTm 0 (fresh n M) (bnd β 0 Tl (bvPre m)) ≡ bnd β 0 Tl (fresh n m)
  pat-op M p = cong₂ (bnd β 0) (opTel-lc 1 (shSub 0 (fresh n M)) Tl l) (opSub-bvPre n M m p)

-- J1's component at every covered entry is a binder occurrence over its
-- model: π_i at a sort, β on η's telescope at an operation.
record J1Sh (D : Ctx) (i : Nat) : Set where
  constructor j1sh
  field
    jβ  : CF
    jT  : Ctx
    jEq : ∀ σ → BI.j1AtC D σ i ≡ bnd jβ 0 jT σ

j1Shape : ∀ {Γ} D i → TG.Ent Γ D i → J1Sh D i
j1Shape D i (TG.eSort l′ s)                      = j1sh _ _ (λ σ → TCG.j1-sort D σ i s)
j1Shape D i (TG.eCst k κ ns ki ks lk l′ _ _ _)   = j1sh _ _ (λ σ → TCG.j1-K D σ i k κ ns ks l′)
j1Shape D i (TG.ePar k c ns ki ks lk l′ _ _)     = j1sh _ _ (λ σ → TCG.j1-C D σ i k c ns ks l′)
j1Shape D i (TG.eSrt k j ns ki ji ks js lk lj l′) = j1sh _ _ (λ σ → TCG.j1-S D σ i k j ns ks js l′)

------------------------------------------------------------------------
-- The binder rule at a cell body.

module _ (closed : Closed) (sp : SidePure) (mren : R.MarkRenB closed) (selfm : R.SelfMark)
         (cell0 : ∀ X L → cellTy pt 0 (X ∷ L ∷ []) ≡ arr ⋆ L X) where

  module CellF {Γ Δ k} (nΓ : T (R.nbCtx Γ)) (nΔ : T (R.nbCtx Δ)) (e : (Δ ==Ctx Δ) ≡ true)
           (sc : T (scTel? (len Γ) Δ)) (lc : T (lcTel? 1 Δ)) (wf : (Γ ⧺ openTel (len Γ) Δ) ⊢ctx)
           (sh : T (shapeOK pt)) (nc : ncells pt ≡ 1) (pos : T (positive Δ))
           (km : T (k <ℕ len Δ)) (ks : T (k <ℕ sorts Δ)) (lk : lookup Δ k ≡ just ⋆) where
    open LC.Opened closed sp mren selfm cell0 {Γ} {Δ} {k} nΓ nΔ sc lc wf sh nc pos km ks lk public

    lamCellF-wf : ∀ {a c α a′ c′ α′} →
                  (a ==Tm a) ≡ true → (c ==Tm c) ≡ true → (α ==Tm α) ≡ true →
                  bbTm 0 m a ≡ true → bbTm 0 m c ≡ true → bbTm 0 m α ≡ true →
                  scTm? n a ≡ true → scTm? n c ≡ true → scTm? n α ≡ true →
                  lcTm? 1 a ≡ true → lcTm? 1 c ≡ true → lcTm? 1 α ≡ true →
                  opTm 0 F2 a ≡ a′ → opTm 0 F2 c ≡ c′ → opTm 0 F2 α ≡ α′ →
                  Γ₂ ⊢tm α′ ∶ arr (arr ⋆ Lt vk) a′ c′ →
                  Γ ⊢tm lamCellOn Δ k a c α ∶ arr (arr ⋆ Lt Lt) (Λ Δ k a) (Λ Δ k c)
    lamCellF-wf {a} {c} {α} {a′} {c′} {α′} ea ec eα ba bc bα sa sc′ sα la lc′ lα oa oc oα dα =
      subst (Γ ⊢tm lamCellOn Δ k a c α ∶_) (trans (cong (opTy 0 ⟨⟩) rs) (opTy-lc 0 ⟨⟩ _ (subst T (sym lR) tt)))
        (bnd-wf (scT (cellA Δ k a c) α scA sα) (lcT (cellA Δ k a c) α lcA lα)
          (subst _⊢ctx (sym (lastE (cellA Δ k a c) α (arr (arr ⋆ Lt vk) a′ c′) α′
              (cong₅ (λ l x p q (_ : Tm) → arr (arr ⋆ l x) p q) oL2 ok2 oa oc (refl {x = Lt})) oα))
            (▸-wf wf₂ (arr-wf dα dα)))
          (subst T (sym (lamCellF-side′ Δ k a c α nc e ea ec eα ba bc bα lc sh pos km ks)) tt)
          (subst (Γ ⊢args ⟨⟩ ∶_) (sym (lamCellF-args Δ k a c α nc e ea ec eα ba bc bα lc sh pos km ks))
                 (⟨⟩-a (prefix-wf Γ (openTel n Δ) wf))))
      where
      rs = lamCellF-res Δ k a c α nc e ea ec eα ba bc bα lc sh pos km ks
      scA : scTy? n (cellA Δ k a c) ≡ true
      scA rewrite T→≡ sc | sa | sc′ = refl
      lcA : lcTy? 1 (cellA Δ k a c) ≡ true
      lcA rewrite T→≡ (lcTel-suc Δ lc) | la | lc′ = refl
      lR : lcTy? 0 (arr (arr ⋆ Lt Lt) (Λ Δ k a) (Λ Δ k c)) ≡ true
      lR rewrite T→≡ lc | T→≡ (lcTel-suc Δ lc) | la | lc′ = refl

  ----------------------------------------------------------------------
  -- The cone bodies: BrepInit's  lamCell gX πX cX : Λ(π_gen ; π_X) ⇒ Λ(π_X)
  -- and  lamCell πX gX cXI : Λ(π_X) ⇒ Λ(π_gen ; π_X), for the telescopes
  -- BrepInitTPGen covers.  cX opened at the fresh variables is the cone
  -- at the generic model and the variable model, typed by
  -- BrepInitTPConeArgs in Γ ⧺ open Δ ▸ (X_k → X_k) ▸ (L → L).

  module ConeBody {Γ Δ k} (nΓ : T (R.nbCtx Γ)) (nΔ : T (R.nbCtx Δ)) (e : (Δ ==Ctx Δ) ≡ true)
           (sc : T (scTel? (len Γ) Δ)) (lc : T (lcTel? 1 Δ)) (wf : (Γ ⧺ openTel (len Γ) Δ) ⊢ctx)
           (sh : T (shapeOK pt)) (nc : ncells pt ≡ 1) (pos : T (positive Δ))
           (ents : ∀ i {A} → lookup Δ i ≡ just A → TG.Ent Γ Δ i) (nm : T (TG.noMarks Δ))
           (km : T (k <ℕ len Δ)) (ks : T (k <ℕ sorts Δ)) (lk : lookup Δ k ≡ just ⋆) where
    open CellF {Γ} {Δ} {k} nΓ nΔ e sc lc wf sh nc pos km ks lk

    private
      gen : Sub
      gen = BI.genModel Δ
      θk : Ctx
      θk = Δ ▸ tag ⋆ (bvar 0 k)
      πg πx gx : Tm
      πg = BI.πg Δ k
      πx = BI.πX Δ k
      gx = BI.gX Δ k
      U : Sub → Nat → Sub
      U σ i = BI.upTo Δ (BI.j1AtC Δ σ) i

      wΓ : Γ ⊢ctx
      wΓ = prefix-wf Γ (openTel n Δ) wf
      module G0 = TG.At closed sp mren selfm cell0 {Γ} {Δ} nΓ nΔ e sc lc wf sh nc pos ents ε wΓ
      gArgs : Γ ⊢args gen ∶ Δ
      gArgs = G0.genModel-args nm
      module C0 = TCG.At closed sp mren selfm cell0 {Γ} {Δ} nΓ nΔ e sc lc wf sh nc pos ents nm ε wΓ gArgs

      scGen : T (scSub? n gen)
      scGen = args-sc′ gArgs
      lcGen : T (lcSub? 0 gen)
      lcGen = args-lc gArgs
      πgT : Γ ⊢tm πg ∶ arr ⋆ Lt Lt
      πgT = G0.πgen-wf nm km ks lk
      scπg : T (scTm? n πg)
      scπg = tm-sc′ πgT
      lcπg : T (lcTm? 0 πg)
      lcπg = tm-lc πgT

      -- J1's components at Δ's bound variables.
      shp : ∀ i {A} → lookup Δ i ≡ just A → J1Sh Δ i
      shp i l = j1Shape Δ i (ents i l)
      okT : ∀ i {A} (l : lookup Δ i ≡ just A) → T (scTel? n (J1Sh.jT (shp i l))) × T (lcTel? 1 (J1Sh.jT (shp i l)))
      okT i l = bnd-inv (J1Sh.jEq (shp i l) gen) (C0.compJ i l)

      cmp-sc : ∀ i {A} → lookup Δ i ≡ just A → T (scTm? n (BI.j1AtC Δ (bvPre m) i))
      cmp-sc i l = let (s , q) = okT i l ; open J1Sh (shp i l) in
        subst (λ t → T (scTm? n t)) (sym (jEq (bvPre m))) (Pat.pat-sc n m jβ jT s q)
      cmp-lc : ∀ i {A} → lookup Δ i ≡ just A → T (lcTm? 1 (BI.j1AtC Δ (bvPre m) i))
      cmp-lc i l = let (s , q) = okT i l ; open J1Sh (shp i l) in
        subst (λ t → T (lcTm? 1 t)) (sym (jEq (bvPre m))) (Pat.pat-lc n m jβ jT s q)
      cmp-bb : ∀ i {A} → lookup Δ i ≡ just A → T (bbTm 0 m (BI.j1AtC Δ (bvPre m) i))
      cmp-bb i l = let (s , q) = okT i l ; open J1Sh (shp i l) in
        subst (λ t → T (bbTm 0 m t)) (sym (jEq (bvPre m))) (Pat.pat-bb n m jβ jT s q)
      cmp-op : ∀ i {A} → lookup Δ i ≡ just A → opTm 0 F2 (BI.j1AtC Δ (bvPre m) i) ≡ BI.j1AtC Δ (fresh n m) i
      cmp-op i l = let (s , q) = okT i l ; open J1Sh (shp i l) in
        trans (cong (opTm 0 F2) (jEq (bvPre m)))
              (trans (Pat.pat-op n m jβ jT s q (suc (suc m)) (<-sss m)) (sym (jEq (fresh n m))))

      down : ∀ i → T (i <ℕ suc m) → T (suc i <ℕ suc m) → T (i <ℕ suc m)
      down i _ p = <-trans i (suc i) (suc m) (<-self i) p

      up-sc : ∀ i → T (i <ℕ suc m) → T (scSub? n (U (bvPre m) i))
      up-sc zero    _ = tt
      up-sc (suc i) p = let (A , l) = TCG.lookup-just Δ i p in ∧T (up-sc i (<-trans i (suc i) (suc m) (<-self i) p)) (cmp-sc i l)
      up-lc : ∀ i → T (i <ℕ suc m) → T (lcSub? 1 (U (bvPre m) i))
      up-lc zero    _ = tt
      up-lc (suc i) p = let (A , l) = TCG.lookup-just Δ i p in ∧T (up-lc i (<-trans i (suc i) (suc m) (<-self i) p)) (cmp-lc i l)
      up-bb : ∀ i → T (i <ℕ suc m) → T (bbSub 0 m (U (bvPre m) i))
      up-bb zero    _ = tt
      up-bb (suc i) p = let (A , l) = TCG.lookup-just Δ i p in ∧T (up-bb i (<-trans i (suc i) (suc m) (<-self i) p)) (cmp-bb i l)
      up-op : ∀ i → T (i <ℕ suc m) → opSub 0 F2 (U (bvPre m) i) ≡ U (fresh n m) i
      up-op zero    _ = refl
      up-op (suc i) p = let (A , l) = TCG.lookup-just Δ i p in
        cong₂ _,ₛ_ (up-op i (<-trans i (suc i) (suc m) (<-self i) p)) (cmp-op i l)

      -- The cone's arguments genModel ++ bvPre m ++ J1(bvPre m).
      ts₀ : Sub
      ts₀ = gen ++ₛ bvPre m ++ₛ U (bvPre m) m
      sc-ts : T (scSub? n ts₀)
      sc-ts = sc-++ n (gen ++ₛ bvPre m) (U (bvPre m) m) (sc-++ n gen (bvPre m) scGen (≡→T (sc-bvPre n m))) (up-sc m (<-self m))
      lc-ts : T (lcSub? 1 ts₀)
      lc-ts = lc-++′ 1 (gen ++ₛ bvPre m) (U (bvPre m) m) (lc-++′ 1 gen (bvPre m) (lcSub-suc gen lcGen) (≡→T (lc-bvPre 1 m tt))) (up-lc m (<-self m))
      bb-ts : T (bbSub 0 m ts₀)
      bb-ts = bb-++ 0 m (gen ++ₛ bvPre m) (U (bvPre m) m) (bb-++ 0 m gen (bvPre m) (≡→T (lc-bbSub 0 m gen lcGen)) (≡→T (bbPre m m (<-self m)))) (up-bb m (<-self m))
      op-ts : opSub 0 F2 ts₀ ≡ gen ++ₛ fresh n m ++ₛ U (fresh n m) m
      op-ts = trans (op-++ 0 F2 (gen ++ₛ bvPre m) (U (bvPre m) m))
                (cong₂ _++ₛ_ (trans (op-++ 0 F2 gen (bvPre m))
                                    (cong₂ _++ₛ_ (opSub-lc 0 F2 gen lcGen) (opSub-bvPre n (suc (suc m)) m (<-sss m))))
                             (up-op m (<-self m)))

      scθ : T (scTel? n θk)
      scθ = subst T (sym eq) tt
        where
        eq : scTel? n θk ≡ true
        eq rewrite T→≡ sc = refl
      bbθ : T (bbTel 1 m θk)
      bbθ = ≡→T (lc-bbTel 1 m θk lcθ)

      -- sc / lc / bb / opening of  πX, gX, cX, cXI.
      scπx : scTm? n πx ≡ true
      scπx rewrite T→≡ sc | sc-bvPre n m = refl
      lcπx : lcTm? 1 πx ≡ true
      lcπx rewrite T→≡ (lcTel-suc Δ lc) | lc-bvPre 1 m tt = refl
      bbπx : bbTm 0 m πx ≡ true
      bbπx = cong₂ _∧_ (lc-bbTel 1 m θk lcθ) (bbPre m m (<-self m))
      scgx : scTm? n gx ≡ true
      scgx rewrite T→≡ sc | T→≡ scGen | sc-bvPre n m = refl
      lcgx : lcTm? 1 gx ≡ true
      lcgx rewrite T→≡ lc | T→≡ (lcTel-suc Δ lc) | T→≡ (lcSub-suc gen lcGen) | lc-bvPre 1 m tt = refl
      bbgx : bbTm 0 m gx ≡ true
      bbgx rewrite lc-bbTel 1 m Δ lc | lc-bbSub 0 m gen lcGen | T→≡ km | bbPre m m (<-self m) = refl
      ogx : opTm 0 F2 gx ≡ comp πg (arr ⋆ Lt Lt) vk h′
      ogx = cong₅ (λ g l c h (_ : Tm) → comp g (arr ⋆ l l) c h) (opTm-lc 0 F2 πg lcπg) oL2 ok2 eh (refl {x = Lt})

      cx cxI cx′ cxI′ : Tm
      cx  = BI.cX Δ k
      cxI = BI.cXI Δ k
      cx′  = BI.coneAt Δ k gen (fresh n m) (BI.j1CompsC Δ (fresh n m))
      cxI′ = BI.coneIAt Δ k gen (fresh n m) (BI.j1CompsC Δ (fresh n m))
      sccx : scTm? n cx ≡ true
      sccx = T→≡ (∧T scθ sc-ts)
      sccxI : scTm? n cxI ≡ true
      sccxI = T→≡ (∧T scθ sc-ts)
      lccx : lcTm? 1 cx ≡ true
      lccx = T→≡ (∧T (lcTel-suc θk lcθ) lc-ts)
      lccxI : lcTm? 1 cxI ≡ true
      lccxI = T→≡ (∧T (lcTel-suc θk lcθ) lc-ts)
      bbcx : bbTm 0 m cx ≡ true
      bbcx = T→≡ (∧T bbθ bb-ts)
      bbcxI : bbTm 0 m cxI ≡ true
      bbcxI = T→≡ (∧T bbθ bb-ts)
      ocx : opTm 0 F2 cx ≡ cx′
      ocx = cong₂ (bnd (old (brep kCone pt)) 0) (opTel-lc 1 (shSub 0 F2) θk lcθ) op-ts
      ocxI : opTm 0 F2 cxI ≡ cxI′
      ocxI = cong₂ (bnd (old (brep kConeI pt)) 0) (opTel-lc 1 (shSub 0 F2) θk lcθ) op-ts

      -- The cone and inverse cone at genModel and the fresh variables,
      -- in Γ₂ = (Γ ⧺ open Δ) ⧺ Ξ₂.
      A₂ : (Γ ⧺ (openTel n Δ ⧺ Ξ₂)) ≡ Γ₂
      A₂ = sym (R.⧺-assoc Γ (openTel n Δ) Ξ₂)
      w₂′ : (Γ ⧺ (openTel n Δ ⧺ Ξ₂)) ⊢ctx
      w₂′ = subst _⊢ctx (sym A₂) wf₂
      a₂′ : (Γ ⧺ (openTel n Δ ⧺ Ξ₂)) ⊢args fresh n m ∶ Δ
      a₂′ = subst (_⊢args fresh n m ∶ Δ) (sym A₂) (R.open-args selfm Γ Δ Ξ₂ wf₂)
      module C2 = TCG.At closed sp mren selfm cell0 {Γ} {Δ} nΓ nΔ e sc lc wf sh nc pos ents nm (openTel n Δ ⧺ Ξ₂) w₂′ a₂′
      pk : pickOr (fresh n m) k (bvar 0 k) ≡ vk
      pk = pickOr-fresh n m k (bvar 0 k) km

      cx-wf : Γ₂ ⊢tm cx′ ∶ arr (arr ⋆ Lt vk) (comp πg (arr ⋆ Lt Lt) vk h′) h′
      cx-wf = subst (λ C → C ⊢tm cx′ ∶ arr (arr ⋆ Lt vk) (comp πg (arr ⋆ Lt Lt) vk h′) h′) A₂
        (subst (λ v → (Γ ⧺ (openTel n Δ ⧺ Ξ₂)) ⊢tm cx′ ∶ arr (arr ⋆ Lt v) (comp πg (arr ⋆ Lt Lt) v h′) h′) pk
          (C2.coneGen-wf km ks lk))
      cxI-wf : Γ₂ ⊢tm cxI′ ∶ arr (arr ⋆ Lt vk) h′ (comp πg (arr ⋆ Lt Lt) vk h′)
      cxI-wf = subst (λ C → C ⊢tm cxI′ ∶ arr (arr ⋆ Lt vk) h′ (comp πg (arr ⋆ Lt Lt) vk h′)) A₂
        (subst (λ v → (Γ ⧺ (openTel n Δ ⧺ Ξ₂)) ⊢tm cxI′ ∶ arr (arr ⋆ Lt v) h′ (comp πg (arr ⋆ Lt Lt) v h′)) pk
          (C2.coneIGen-wf km ks lk))

    -- e's and e⁻'s middle steps (the ==Tm reflexivity of the three
    -- bodies is a hypothesis, as for f in BrepInitTPEtaGen; it holds
    -- by computation at each concrete telescope).
    lamCone-wf : (gx ==Tm gx) ≡ true → (πx ==Tm πx) ≡ true → (cx ==Tm cx) ≡ true →
                 Γ ⊢tm BI.lamCell Δ k gx πx cx ∶ arr (arr ⋆ Lt Lt) (Λ Δ k gx) (Λ Δ k πx)
    lamCone-wf eg eπ ec = lamCellF-wf eg eπ ec bbgx bbπx bbcx scgx scπx sccx lcgx lcπx lccx ogx eh ocx cx-wf

    lamConeI-wf : (πx ==Tm πx) ≡ true → (gx ==Tm gx) ≡ true → (cxI ==Tm cxI) ≡ true →
                  Γ ⊢tm BI.lamCell Δ k πx gx cxI ∶ arr (arr ⋆ Lt Lt) (Λ Δ k πx) (Λ Δ k gx)
    lamConeI-wf eπ eg ec = lamCellF-wf eπ eg ec bbπx bbgx bbcxI scπx scgx sccxI lcπx lcgx lccxI eh ogx ocxI cxI-wf
