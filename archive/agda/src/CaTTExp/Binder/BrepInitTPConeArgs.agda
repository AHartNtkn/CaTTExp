------------------------------------------------------------------------
-- S52(b4), step 2, uni (block 4b, second part): the arguments of the
-- cone at the generic model. For a model τ of Δ (arguments in any
-- extension G of a binder-free Γ), genModel ++ τ ++ J1(τ) are
-- arguments for the cone's telescope Δ ⧺ Δ′ ⧺ Mor(Δ), where J1(τ) =
-- j1CompsC τ are BrepInit's J1 components (the legs π_i at the sorts,
-- β at η's telescope at the operations); hence coneAt k genModel τ J1(τ)
-- : π_gen ; π_{τ,k} ⇒ π_τ. Scope as BrepInitTPGen (binder-free
-- map-only Δ without marks, operations from a constant, a parameter of
-- Γ or a sort).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPConeArgs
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
  using (boundOK; shapeOK; tag; ncells; comp; cellTy; okBelowK; shiftTel; morPre2; morD2; cylTyK)
open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
  using (positive; sorts; entryTy; bvPre; bvFrom)
open import CaTTExp.Binder.BrepInitTPConeAt b shape side mark
  using (module AtBrepInitCone; pickOr-bvFrom; pickOr-++l; pickOr-++r; opSub-pre; pk-σ; pk-τ; pk-h; coneArgs)
open import CaTTExp.Binder.Laws (cohSig b shape) using (Closed)
import CaTTExp.Binder.BrepInitTPRen (cohSig b shape) side mark as R
open import CaTTExp.Binder.PureEmbed (cohSig b shape) side mark using (SidePure)
open import CaTTExp.Binder.BrepInitTPBeta b shape side mark using (betaOn; betaTy; betaK-wf; betaC-wf; betaS-wfO)
open import CaTTExp.Binder.BrepInitTPLam b shape side mark using (lamOpS; lamTelS; lamBodyS; cong₅; lc-bvPre)
import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF as BI
open import CaTTExp.Binder.BrepInitSubst K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF using (genOp-map; j1Cell-map)
import CaTTExp.Binder.BrepInitTPGen b shape side mark triBF lawEtaLF triFF lawBetaLF as TG

------------------------------------------------------------------------
-- The cylinder types of Mor(Δ) at the entries covered.

lenₛ-bvPre′ : ∀ m → lenₛ (bvPre m) ≡ m
lenₛ-bvPre′ zero    = refl
lenₛ-bvPre′ (suc m) = cong suc (lenₛ-bvPre′ m)

pickOr-bvPre-self : ∀ m i → pickOr (bvPre m) i (bvar 0 i) ≡ bvar 0 i
pickOr-bvPre-self zero    i = refl
pickOr-bvPre-self (suc m) i rewrite lenₛ-bvPre′ m with i ==ℕ m in e
... | true  rewrite ==→≡ i m e = refl
... | false = pickOr-bvPre-self m i

module _ (D : Ctx) where
  private
    m = len D
    ns = sorts D

  cyl0 : ∀ i → T (i <ℕ m) → lookup D i ≡ just ⋆ →
         cylTyK ns (morD2 m) (bvar 0 i) (entryTy D i) ≡ arr ⋆ (bvar 0 i) (bvar 0 (m + i))
  cyl0 i im l rewrite l | pickOr-bvPre-self m i | pickOr-bvFrom m m i (bvar 0 i) im = refl

  cylK : ∀ i k κ → T (i <ℕ m) → T (k <ℕ m) → T (k <ℕ ns) → lookup D i ≡ just (arr ⋆ (cst κ) (bvar 0 k)) →
         cylTyK ns (morD2 m) (bvar 0 i) (entryTy D i)
         ≡ arr (arr ⋆ (cst κ) (bvar 0 (m + k)))
               (comp (bvar 0 i) (arr ⋆ (cst κ) (bvar 0 k)) (bvar 0 (m + k)) (bvar 0 (m + m + k)))
               (bvar 0 (m + i))
  cylK i k κ im km ks l
    rewrite l | T→≡ ks | pickOr-bvPre-self m i | pickOr-bvPre-self m k
          | pickOr-bvFrom m m i (bvar 0 i) im | pickOr-bvFrom m m k (bvar 0 k) km = refl

  cylC : ∀ i k c → T (i <ℕ m) → T (k <ℕ m) → T (k <ℕ ns) → lookup D i ≡ just (arr ⋆ (var c) (bvar 0 k)) →
         cylTyK ns (morD2 m) (bvar 0 i) (entryTy D i)
         ≡ arr (arr ⋆ (var c) (bvar 0 (m + k)))
               (comp (bvar 0 i) (arr ⋆ (var c) (bvar 0 k)) (bvar 0 (m + k)) (bvar 0 (m + m + k)))
               (bvar 0 (m + i))
  cylC i k c im km ks l
    rewrite l | T→≡ ks | pickOr-bvPre-self m i | pickOr-bvPre-self m k
          | pickOr-bvFrom m m i (bvar 0 i) im | pickOr-bvFrom m m k (bvar 0 k) km = refl

  cylS : ∀ i k j → T (i <ℕ m) → T (k <ℕ m) → T (j <ℕ m) → T (k <ℕ ns) → T (j <ℕ ns) →
         lookup D i ≡ just (arr ⋆ (bvar 0 j) (bvar 0 k)) →
         cylTyK ns (morD2 m) (bvar 0 i) (entryTy D i)
         ≡ arr (arr ⋆ (bvar 0 j) (bvar 0 (m + k)))
               (comp (bvar 0 i) (arr ⋆ (bvar 0 j) (bvar 0 k)) (bvar 0 (m + k)) (bvar 0 (m + m + k)))
               (comp (bvar 0 (m + m + j)) (arr ⋆ (bvar 0 j) (bvar 0 (m + j))) (bvar 0 (m + k)) (bvar 0 (m + i)))
  cylS i k j im km jm ks js l
    rewrite l | T→≡ ks | T→≡ js | pickOr-bvPre-self m i | pickOr-bvPre-self m k | pickOr-bvPre-self m j
          | pickOr-bvFrom m m i (bvar 0 i) im | pickOr-bvFrom m m k (bvar 0 k) km | pickOr-bvFrom m m j (bvar 0 j) jm = refl

------------------------------------------------------------------------
-- Small facts.

pick-in : ∀ σ j d d′ → T (j <ℕ lenₛ σ) → pickOr σ j d ≡ pickOr σ j d′
pick-in ⟨⟩       j d d′ ()
pick-in (σ ,ₛ t) j d d′ p with j ==ℕ lenₛ σ in e
... | true  = refl
... | false = pick-in σ j d d′ (<suc-≢ j (lenₛ σ) p e)

lenₛ-upTo : ∀ D f i → lenₛ (BI.upTo D f i) ≡ i
lenₛ-upTo D f zero    = refl
lenₛ-upTo D f (suc i) = cong suc (lenₛ-upTo D f i)

pick-upTo : ∀ D f i j d → T (j <ℕ i) → pickOr (BI.upTo D f i) j d ≡ f j
pick-upTo D f zero    j d ()
pick-upTo D f (suc i) j d p rewrite lenₛ-upTo D f i with j ==ℕ i in e
... | true  rewrite ==→≡ j i e = refl
... | false = pick-upTo D f i j d (<suc-≢ j i p e)

args-len′ : ∀ {G ts Θ} → G ⊢args ts ∶ Θ → lenₛ ts ≡ len Θ
args-len′ (⟨⟩-a _)    = refl
args-len′ (,-a a _ _) = cong suc (args-len′ a)

-- J1's component at a sort is the leg.
lookup-<‴ : ∀ Γ i {A} → lookup Γ i ≡ just A → T (i <ℕ len Γ)
lookup-<‴ (Γ ▸[ _ ] B) i eq with i ==ℕ len Γ in e
... | true  rewrite ==→≡ i (len Γ) e = <-self (len Γ)
... | false = <-suc i (len Γ) (lookup-<‴ Γ i eq)

lookup-last′ : ∀ Θ ms A → lookup (Θ ▸[ ms ] A) (len Θ) ≡ just A
lookup-last′ Θ ms A rewrite ==ℕ-refl′ (len Θ) = refl

lookup-just : ∀ D i → T (i <ℕ len D) → Σ Ty (λ A → lookup D i ≡ just A)
lookup-just ε i ()
lookup-just (D ▸[ ms ] B) i p with i ==ℕ len D in e
... | true  = B , refl
... | false = lookup-just D i (<suc-≢ i (len D) p e)

j1-sort : ∀ D τ i → T (i <ℕ sorts D) → BI.j1AtC D τ i ≡ legXt D i τ
j1-sort D τ i s rewrite T→≡ s = refl

-- J1's component at an operation is β on η's telescope.
private
  telOf : Ctx → Tm → Ctx
  telOf _ (bnd _ _ Tl _) = Tl
  telOf d _              = d

  srtK : ∀ D k → T (k <ℕ sorts D) → ConstructionT.srt K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false) (sorts D) (bvar 0 k) ≡ just k
  srtK D k ks rewrite T→≡ ks = refl

  j1-op : ∀ D τ i k s → (i <ℕ sorts D) ≡ false → T (k <ℕ sorts D) → lookup D i ≡ just (arr ⋆ s (bvar 0 k)) →
          BI.j1AtC D τ i ≡ betaOn (telOf ε (BI.genOp D i)) τ
  j1-op D τ i k s ns ks l rewrite ns =
    trans (j1Cell-map D i k s (bvar 0 k) τ l (srtK D k ks))
          (cong (λ Tl → betaOn Tl τ) (cong (telOf ε) (sym (genOp-map D i k s (bvar 0 k) l (srtK D k ks)))))

j1-K : ∀ D τ i k κ → (i <ℕ sorts D) ≡ false → T (k <ℕ sorts D) → lookup D i ≡ just (arr ⋆ (cst κ) (bvar 0 k)) →
       BI.j1AtC D τ i ≡ betaOn (lamTelK D i k κ) τ
j1-K D τ i k κ ns ks l = trans (j1-op D τ i k (cst κ) ns ks l) (cong (λ t → betaOn (telOf ε t) τ) (TG.genOp-K D i k κ ks l))

j1-C : ∀ D τ i k c → (i <ℕ sorts D) ≡ false → T (k <ℕ sorts D) → lookup D i ≡ just (arr ⋆ (var c) (bvar 0 k)) →
       BI.j1AtC D τ i ≡ betaOn (lamTelC D i k c) τ
j1-C D τ i k c ns ks l = trans (j1-op D τ i k (var c) ns ks l) (cong (λ t → betaOn (telOf ε t) τ) (TG.genOp-C D i k c ks l))

j1-S : ∀ D τ i k j → (i <ℕ sorts D) ≡ false → T (k <ℕ sorts D) → T (j <ℕ sorts D) →
       lookup D i ≡ just (arr ⋆ (bvar 0 j) (bvar 0 k)) →
       BI.j1AtC D τ i ≡ betaOn (lamTelS D i k j) τ
j1-S D τ i k j ns ks js l = trans (j1-op D τ i k (bvar 0 j) ns ks l) (cong (λ t → betaOn (telOf ε t) τ) (TG.genOp-S D i k j ks js l))

------------------------------------------------------------------------
-- J1's components at a model τ are the components of a morphism from
-- the generic model to τ (Mor(Δ) at genModel ++ τ).

module _ (closed : Closed) (sp : SidePure) (mren : R.MarkRenB closed) (selfm : R.SelfMark)
         (cell0 : ∀ X L → cellTy pt 0 (X ∷ L ∷ []) ≡ arr ⋆ L X)
         {Γ D : Ctx} (nΓ : T (R.nbCtx Γ)) (nD : T (R.nbCtx D)) (e : (D ==Ctx D) ≡ true)
         (sc : T (scTel? (len Γ) D)) (lc : T (lcTel? 1 D)) (wf : (Γ ⧺ openTel (len Γ) D) ⊢ctx)
         (sh : T (shapeOK pt)) (nc : ncells pt ≡ 1) (pos : T (positive D))
         (ents : ∀ i {A} → lookup D i ≡ just A → TG.Ent Γ D i) (nm : T (TG.noMarks D)) where

  module At (Ξ₀ : Ctx) (wG : (Γ ⧺ Ξ₀) ⊢ctx) {τ : Sub} (aτ : (Γ ⧺ Ξ₀) ⊢args τ ∶ D) where
    open TG.At closed sp mren selfm cell0 {Γ} {D} nΓ nD e sc lc wf sh nc pos ents Ξ₀ wG

    private
      m = len D
      gen = BI.genModel D
      hsP : Nat → Sub
      hsP i = BI.upTo D (BI.j1AtC D τ) i
      ts : Nat → Sub
      ts i = gen ++ₛ τ ++ₛ hsP i
      lg : lenₛ gen ≡ m
      lg = TG.lenₛ-genPre D m
      lτ : lenₛ τ ≡ m
      lτ = args-len′ aτ
      lcθ : ∀ k → T (lcTel? 1 (D ▸ tag ⋆ (bvar 0 k)))
      lcθ k = ∧T lc tt

      -- opening π_k at τ gives π_{τ,k}
      legτ : ∀ k → opTm 0 τ (legXt D k (bvPre m)) ≡ legXt D k τ
      legτ k = cong₂ (bnd (old (brep kLeg pt)) 0) (opTel-lc 1 (shSub 0 τ) (D ▸ tag ⋆ (bvar 0 k)) (lcθ k))
                     (trans (cong (λ j → opSub 0 τ (bvPre j)) (sym lτ)) (opSub-pre τ ⟨⟩))

      -- the picks of ts i
      pG : ∀ i j d → T (j <ℕ m) → pickOr (ts i) j d ≡ pickOr gen j d
      pG i j d jm = pk-σ D j gen τ (hsP i) lg lτ jm lc d
      pT : ∀ i j d → T (j <ℕ m) → pickOr (ts i) (m + j) d ≡ pickOr τ j (bvar 0 j)
      pT i j d jm = trans (pk-τ D j gen τ (hsP i) lg lτ jm lc d) (pick-in τ j d (bvar 0 j) (subst (λ z → T (j <ℕ z)) (sym lτ) jm))
      pH : ∀ i j d → T (j <ℕ m) → T (j <ℕ i) → T (j <ℕ sorts D) → pickOr (ts i) (m + m + j) d ≡ legXt D j τ
      pH i j d jm ji js = trans (pk-h D j gen τ (hsP i) lg lτ jm lc d (subst (λ z → T (j <ℕ z)) (sym (lenₛ-upTo D _ i)) ji))
                                (trans (pick-upTo D (BI.j1AtC D τ) i j d ji) (j1-sort D τ j js))
      pS : ∀ i j d → T (j <ℕ m) → T (j <ℕ sorts D) → pickOr (ts i) j d ≡ allXt D j
      pS i j d jm js = trans (pG i j d jm) (TG.pick-sort D m j d jm js)

      Mor : Nat → Ty
      Mor i = opTy 0 (ts i) (cylTyK (sorts D) (morD2 m) (bvar 0 i) (entryTy D i))

      lcAllX : ∀ j → T (lcTm? 0 (allXt D j))
      lcAllX j = ∧T (lcθ j) tt

    -- At a sort i: the leg π_{τ,i} : ∀Δ.X_i → τ_i.
    compSort : ∀ i → T (i <ℕ m) → T (i <ℕ sorts D) → lookup D i ≡ just ⋆ →
               G ⊢tm BI.j1AtC D τ i ∶ Mor i
    compSort i im s l =
      subst (λ t → G ⊢tm t ∶ Mor i) (sym (j1-sort D τ i s))
        (subst (G ⊢tm legXt D i τ ∶_) eT
          (legX-wf {G} {D} {i} {τ} scG lc wfG sh (subst (λ c → T (0 <ℕ c)) (sym nc) tt) pos im s l aτ))
      where
      eT : opTy 0 τ (cellTy pt 0 (bvar 0 i ∷ allXt D i ∷ [])) ≡ Mor i
      eT = trans (cong (opTy 0 τ) (cell0 (bvar 0 i) (allXt D i)))
             (trans (cong₂ (arr ⋆) (trans (opTm-lc 0 τ (allXt D i) (lcAllX i)) (sym (pS i i (bvar 0 i) im s)))
                                   (sym (pT i i (bvar 0 (m + i)) im)))
                    (sym (cong (opTy 0 (ts i)) (cyl0 D i im l))))

    private
      compEq : ∀ {a a′ x x′ y y′ z z′ g g′} → a ≡ a′ → x ≡ x′ → y ≡ y′ → z ≡ z′ → g ≡ g′ →
               comp a (arr ⋆ x y) z g ≡ comp a′ (arr ⋆ x′ y′) z′ g′
      compEq refl refl refl refl refl = refl
      arrEq : ∀ {A A′ s s′ t t′} → A ≡ A′ → s ≡ s′ → t ≡ t′ → arr A s t ≡ arr A′ s′ t′
      arrEq refl refl refl = refl

      -- the generic model at an operation is η's image
      genOpK : ∀ i k κ → T (i <ℕ m) → (i <ℕ sorts D) ≡ false → T (k <ℕ sorts D) →
               lookup D i ≡ just (arr ⋆ (cst κ) (bvar 0 k)) → pickOr (ts i) i (bvar 0 i) ≡ lamOpK D i k κ
      genOpK i k κ im ns ks l = trans (pG i i (bvar 0 i) im) (trans (TG.pick-genPre D m i (bvar 0 i) im) eq)
        where
        eq : BI.genAtP D (BI.genPre D i) i ≡ lamOpK D i k κ
        eq rewrite ns = TG.genOp-K D i k κ ks l

      lcOpK : ∀ i k κ → T (lcTm? 0 (lamOpK D i k κ))
      lcOpK i k κ = subst T (sym eq) tt
        where
        eq : lcTm? 0 (lamOpK D i k κ) ≡ true
        eq rewrite T→≡ lc = refl

    -- At an operation from a constant: β at η's telescope,
    -- η_i ; π_{τ,k} ⇒ τ_i.
    compK : ∀ i k κ → T (i <ℕ m) → (i <ℕ sorts D) ≡ false → T (k <ℕ i) → T (k <ℕ sorts D) → lookup D k ≡ just ⋆ →
            lookup D i ≡ just (arr ⋆ (cst κ) (bvar 0 k)) → (κ ==K κ) ≡ true → Valid κ → ty κ ≡ ⋆ →
            G ⊢tm BI.j1AtC D τ i ∶ Mor i
    compK i k κ im ns ki ks lk l Kr vκ tyκ =
      subst (λ t → G ⊢tm t ∶ Mor i) (sym (j1-K D τ i k κ ns ks l))
        (subst (G ⊢tm betaOn (lamTelK D i k κ) τ ∶_) eT
          (betaK-wf scG lc wfG sh nc pos ki im ks lk l Kr vκ tyκ aτ))
      where
      km : T (k <ℕ m)
      km = <-trans k i m ki im
      eT : opTy 0 τ (betaTy D k (cst κ) (lamOpK D i k κ) (bvar 0 i)) ≡ Mor i
      eT = trans (arrEq (cong (arr ⋆ (cst κ)) (sym (pT i k (bvar 0 (m + k)) km)))
                        (compEq (trans (opTm-lc 0 τ _ (lcOpK i k κ)) (sym (genOpK i k κ im ns ks l)))
                                (refl {x = cst κ})
                                (trans (opTm-lc 0 τ _ (lcAllX k)) (sym (pS i k (bvar 0 k) km ks)))
                                (sym (pT i k (bvar 0 (m + k)) km))
                                (trans (legτ k) (sym (pH i k (bvar 0 (m + m + k)) km ki ks))))
                        (sym (pT i i (bvar 0 (m + i)) im)))
                 (sym (cong (opTy 0 (ts i)) (cylK D i k κ im km ks l)))

    private
      genOpC : ∀ i k c → T (i <ℕ m) → (i <ℕ sorts D) ≡ false → T (k <ℕ sorts D) →
               lookup D i ≡ just (arr ⋆ (var c) (bvar 0 k)) → pickOr (ts i) i (bvar 0 i) ≡ lamOpC D i k c
      genOpC i k c im ns ks l = trans (pG i i (bvar 0 i) im) (trans (TG.pick-genPre D m i (bvar 0 i) im) eq)
        where
        eq : BI.genAtP D (BI.genPre D i) i ≡ lamOpC D i k c
        eq rewrite ns = TG.genOp-C D i k c ks l

      genOpS : ∀ i k j → T (i <ℕ m) → (i <ℕ sorts D) ≡ false → T (k <ℕ sorts D) → T (j <ℕ sorts D) →
               lookup D i ≡ just (arr ⋆ (bvar 0 j) (bvar 0 k)) → pickOr (ts i) i (bvar 0 i) ≡ lamOpS D i k j
      genOpS i k j im ns ks js l = trans (pG i i (bvar 0 i) im) (trans (TG.pick-genPre D m i (bvar 0 i) im) eq)
        where
        eq : BI.genAtP D (BI.genPre D i) i ≡ lamOpS D i k j
        eq rewrite ns = TG.genOp-S D i k j ks js l

      lcOpC : ∀ i k c → T (lcTm? 0 (lamOpC D i k c))
      lcOpC i k c = subst T (sym eq) tt
        where
        eq : lcTm? 0 (lamOpC D i k c) ≡ true
        eq rewrite T→≡ lc = refl

      lcOpS : ∀ i k j → T (lcTm? 0 (lamOpS D i k j))
      lcOpS i k j = subst T (sym eq) tt
        where
        eq : lcTm? 0 (lamOpS D i k j) ≡ true
        eq rewrite T→≡ lc | T→≡ (lcTel-suc D lc) | lc-bvPre 1 m tt = refl

      bodyS≡ : ∀ i k j → lamBodyS D i k j ≡ comp (legXt D j (bvPre m)) (arr ⋆ (allXt D j) (bvar 0 j)) (bvar 0 k) (bvar 0 i)
      bodyS≡ i k j = refl

    -- At an operation from a parameter c of Γ.
    compC : ∀ i k c → T (i <ℕ m) → (i <ℕ sorts D) ≡ false → T (k <ℕ i) → T (k <ℕ sorts D) → lookup D k ≡ just ⋆ →
            lookup D i ≡ just (arr ⋆ (var c) (bvar 0 k)) → T (c <ℕ len Γ) → lookup Γ c ≡ just ⋆ →
            G ⊢tm BI.j1AtC D τ i ∶ Mor i
    compC i k c im ns ki ks lk l cΓ lcΓ =
      subst (λ t → G ⊢tm t ∶ Mor i) (sym (j1-C D τ i k c ns ks l))
        (subst (G ⊢tm betaOn (lamTelC D i k c) τ ∶_) eT
          (betaC-wf scG lc wfG sh nc pos ki im ks lk l (<G c cΓ) (trans (lookupG c cΓ) lcΓ) aτ))
      where
      km : T (k <ℕ m)
      km = <-trans k i m ki im
      eT : opTy 0 τ (betaTy D k (var c) (lamOpC D i k c) (bvar 0 i)) ≡ Mor i
      eT = trans (arrEq (cong (arr ⋆ (var c)) (sym (pT i k (bvar 0 (m + k)) km)))
                        (compEq (trans (opTm-lc 0 τ _ (lcOpC i k c)) (sym (genOpC i k c im ns ks l)))
                                (refl {x = var c})
                                (trans (opTm-lc 0 τ _ (lcAllX k)) (sym (pS i k (bvar 0 k) km ks)))
                                (sym (pT i k (bvar 0 (m + k)) km))
                                (trans (legτ k) (sym (pH i k (bvar 0 (m + m + k)) km ki ks))))
                        (sym (pT i i (bvar 0 (m + i)) im)))
                 (sym (cong (opTy 0 (ts i)) (cylC D i k c im km ks l)))

    -- At an operation from a sort j: the naturality square
    -- η_i ; π_{τ,k} ⇒ π_{τ,j} ; τ_i.
    compS : ∀ i k j → T (i <ℕ m) → (i <ℕ sorts D) ≡ false → T (k <ℕ i) → T (j <ℕ i) →
            T (k <ℕ sorts D) → T (j <ℕ sorts D) → lookup D k ≡ just ⋆ → lookup D j ≡ just ⋆ →
            lookup D i ≡ just (arr ⋆ (bvar 0 j) (bvar 0 k)) →
            G ⊢tm BI.j1AtC D τ i ∶ Mor i
    compS i k j im ns ki ji ks js lk lj l =
      subst (λ t → G ⊢tm t ∶ Mor i) (sym (j1-S D τ i k j ns ks js l))
        (subst (G ⊢tm betaOn (lamTelS D i k j) τ ∶_) eT
          (betaS-wfO closed sp mren selfm cell0 (TG.reoG closed sp mren selfm cell0 nΓ nD e sc lc wf sh nc pos ents Ξ₀)
             e scG lc wfG sh nc pos ki ji im ks js lk lj l aτ))
      where
      km : T (k <ℕ m)
      km = <-trans k i m ki im
      jm : T (j <ℕ m)
      jm = <-trans j i m ji im
      eAj : opTm 0 τ (allXt D j) ≡ pickOr (ts i) j (bvar 0 j)
      eAj = trans (opTm-lc 0 τ _ (lcAllX j)) (sym (pS i j (bvar 0 j) jm js))
      eT : opTy 0 τ (betaTy D k (allXt D j) (lamOpS D i k j) (lamBodyS D i k j)) ≡ Mor i
      eT = trans (arrEq (cong₂ (arr ⋆) eAj (sym (pT i k (bvar 0 (m + k)) km)))
                        (compEq (trans (opTm-lc 0 τ _ (lcOpS i k j)) (sym (genOpS i k j im ns ks js l)))
                                eAj
                                (trans (opTm-lc 0 τ _ (lcAllX k)) (sym (pS i k (bvar 0 k) km ks)))
                                (sym (pT i k (bvar 0 (m + k)) km))
                                (trans (legτ k) (sym (pH i k (bvar 0 (m + m + k)) km ki ks))))
                        (compEq (trans (legτ j) (sym (pH i j (bvar 0 (m + m + j)) jm ji js)))
                                eAj
                                (sym (pT i j (bvar 0 (m + j)) jm))
                                (sym (pT i k (bvar 0 (m + k)) km))
                                (sym (pT i i (bvar 0 (m + i)) im))))
                 (sym (cong (opTy 0 (ts i)) (cylS D i k j im km jm ks js l)))

    ------------------------------------------------------------------
    -- Assembly.

    -- J1's component at every entry.
    compJ : ∀ i {A} → lookup D i ≡ just A → G ⊢tm BI.j1AtC D τ i ∶ Mor i
    compJ i l with ents i l
    ... | TG.eSort l′ s = compSort i (lookup-<‴ D i l′) s l′
    ... | TG.eCst k κ ns ki ks lk l′ Kr vκ tyκ = compK i k κ (lookup-<‴ D i l′) ns ki ks lk l′ Kr vκ tyκ
    ... | TG.ePar k c ns ki ks lk l′ cΓ lcΓ = compC i k c (lookup-<‴ D i l′) ns ki ks lk l′ cΓ lcΓ
    ... | TG.eSrt k j ns ki ji ks js lk lj l′ = compS i k j (lookup-<‴ D i l′) ns ki ji ks js lk lj l′

    private
      shiftPick : ∀ τ′ k → T (k <ℕ lenₛ τ′) → T (k <ℕ m) →
                  opTm 0 (gen ++ₛ τ′) (opTm 0 (bvFrom m m) (bvar 0 k)) ≡ opTm 0 τ′ (bvar 0 k)
      shiftPick τ′ k kτ km rewrite pickOr-bvFrom m m k (bvar 0 k) km =
        trans (cong (λ j → pickOr (gen ++ₛ τ′) (j + k) (bvar 0 (m + k))) (sym lg))
              (trans (pickOr-++r gen τ′ k (bvar 0 (m + k)) kτ) (pick-in τ′ k (bvar 0 (m + k)) (bvar 0 k) kτ))

      shiftEq : ∀ τ′ i {A} → lenₛ τ′ ≡ i → lookup D i ≡ just A →
                opTy 0 (gen ++ₛ τ′) (opTy 0 (bvFrom m m) A) ≡ opTy 0 τ′ A
      shiftEq τ′ i lτ′ l with ents i l
      ... | TG.eSort l′ s with trans (sym l) l′
      ...   | refl = refl
      shiftEq τ′ i lτ′ l | TG.eCst k κ ns ki ks lk l′ Kr vκ tyκ with trans (sym l) l′
      ... | refl = cong (arr ⋆ (cst κ)) (shiftPick τ′ k (subst (λ z → T (k <ℕ z)) (sym lτ′) ki) (<-trans k i m ki (lookup-<‴ D i l′)))
      shiftEq τ′ i lτ′ l | TG.ePar k c ns ki ks lk l′ cΓ lcΓ with trans (sym l) l′
      ... | refl = cong (arr ⋆ (var c)) (shiftPick τ′ k (subst (λ z → T (k <ℕ z)) (sym lτ′) ki) (<-trans k i m ki (lookup-<‴ D i l′)))
      shiftEq τ′ i lτ′ l | TG.eSrt k j ns ki ji ks js lk lj l′ with trans (sym l) l′
      ... | refl = cong₂ (arr ⋆) (shiftPick τ′ j (subst (λ z → T (j <ℕ z)) (sym lτ′) ji) (<-trans j i m ji (lookup-<‴ D i l′)))
                                 (shiftPick τ′ k (subst (λ z → T (k <ℕ z)) (sym lτ′) ki) (<-trans k i m ki (lookup-<‴ D i l′)))

    -- The model τ, after the generic model, against Δ′ = shiftTel Δ.
    shiftArgs : ∀ {Θ τ′} → G ⊢args τ′ ∶ Θ → ∀ Ξ → D ≡ Θ ⧺ Ξ → G ⊢args (gen ++ₛ τ′) ∶ (D ⧺ opTel 0 (bvFrom m m) Θ)
    shiftArgs (⟨⟩-a _) Ξ eq = genModel-args nm
    shiftArgs {Θ ▸[ ms ] A} {τ′ ,ₛ t} (,-a a d mk) Ξ eq =
      ,-a (shiftArgs a ((ε ▸[ ms ] A) ⧺ Ξ) (trans eq (R.⧺-assoc Θ (ε ▸[ ms ] A) Ξ)))
          (subst (G ⊢tm t ∶_) (sym (shiftEq τ′ (len Θ) (args-len′ a) lD)) d) mk
      where
      lD : lookup D (len Θ) ≡ just A
      lD = trans (cong (λ X → lookup X (len Θ)) eq)
                 (trans (R.lookup-preB closed mren (Θ ▸[ ms ] A) Ξ (len Θ) (<-self (len Θ))) (lookup-last′ Θ ms A))

    -- The cone's arguments: genModel ++ τ ++ J1(τ) against Δ ⧺ Δ′ ⧺ Mor(Δ).
    morArgs : ∀ i → T (i <ℕ suc m) → G ⊢args ts i ∶ (D ⧺ shiftTel m D ⧺ morPre2 D i)
    morArgs zero    _ = shiftArgs aτ ε refl
    morArgs (suc i) p =
      let (A , l) = lookup-just D i p in
      ,-a (morArgs i (<-trans i (suc i) (suc m) (<-self i) p)) (compJ i l) tt

    coneArgs-wf : G ⊢args (gen ++ₛ τ ++ₛ BI.j1CompsC D τ) ∶ coneArgs D
    coneArgs-wf = morArgs m (<-self m)

    -- okBelowK holds for the telescopes covered.
    okBelow : ∀ Θ Ξ → D ≡ Θ ⧺ Ξ → T (okBelowK (sorts D) m Θ)
    okBelow ε Ξ eq = tt
    okBelow (Θ ▸[ ms ] A) Ξ eq = step (ents (len Θ) lD)
      where
      lD : lookup D (len Θ) ≡ just A
      lD = trans (cong (λ X → lookup X (len Θ)) eq)
                 (trans (R.lookup-preB closed mren (Θ ▸[ ms ] A) Ξ (len Θ) (<-self (len Θ))) (lookup-last′ Θ ms A))
      lt : (len Θ <ℕ m) ≡ true
      lt = T→≡ (lookup-<‴ D (len Θ) lD)
      rec : T (okBelowK (sorts D) m Θ)
      rec = okBelow Θ ((ε ▸[ ms ] A) ⧺ Ξ) (trans eq (R.⧺-assoc Θ (ε ▸[ ms ] A) Ξ))
      step : TG.Ent Γ D (len Θ) → T (okBelowK (sorts D) m (Θ ▸[ ms ] A))
      step (TG.eSort l′ _) with trans (sym lD) l′
      ... | refl rewrite lt = ∧T rec tt
      step (TG.eCst _ _ _ _ _ _ l′ _ _ _) with trans (sym lD) l′
      ... | refl rewrite lt = ∧T rec tt
      step (TG.ePar _ _ _ _ _ _ l′ _ _) with trans (sym lD) l′
      ... | refl rewrite lt = ∧T rec tt
      step (TG.eSrt _ _ _ _ _ _ _ _ _ l′) with trans (sym lD) l′
      ... | refl rewrite lt = ∧T rec tt

    -- The cone at the generic model and τ:  π_gen ; π_{τ,k} ⇒ π_τ.
    coneGen-wf : ∀ {k} → T (k <ℕ m) → T (k <ℕ sorts D) → lookup D k ≡ just ⋆ →
                 G ⊢tm BI.coneAt D k gen τ (BI.j1CompsC D τ)
                   ∶ arr (arr ⋆ (allXt D k) (pickOr τ k (bvar 0 k)))
                         (comp (legXt D k gen) (arr ⋆ (allXt D k) (allXt D k)) (pickOr τ k (bvar 0 k)) (legXt D k τ))
                         (legXt D k τ)
    coneGen-wf {k} km ks lk =
      subst (G ⊢tm BI.coneAt D k gen τ (BI.j1CompsC D τ) ∶_) eT
        (AtBrepInitCone.coneAt-wf triBF lawEtaLF triFF lawBetaLF {G} {D} {k} {gen} {τ} {BI.j1CompsC D τ} scG lc wfG sh pos km ks lk (okBelow D ε refl)
           lg lτ (subst (λ z → T (k <ℕ z)) (sym (lenₛ-upTo D _ m)) km) coneArgs-wf)
      where
      eτ : pickOr τ k (bvar 0 (m + k)) ≡ pickOr τ k (bvar 0 k)
      eτ = pick-in τ k _ _ (subst (λ z → T (k <ℕ z)) (sym lτ) km)
      eT : _ ≡ _
      eT = arrEq (cong (arr ⋆ (allXt D k)) eτ)
                 (compEq refl refl (TG.pick-sort D m k (bvar 0 k) km ks) eτ
                         (trans (pick-upTo D (BI.j1AtC D τ) m k _ km) (j1-sort D τ k ks)))
                 refl

    -- The inverse cone:  π_τ ⇒ π_gen ; π_{τ,k}.
    coneIGen-wf : ∀ {k} → T (k <ℕ m) → T (k <ℕ sorts D) → lookup D k ≡ just ⋆ →
                  G ⊢tm BI.coneIAt D k gen τ (BI.j1CompsC D τ)
                    ∶ arr (arr ⋆ (allXt D k) (pickOr τ k (bvar 0 k)))
                          (legXt D k τ)
                          (comp (legXt D k gen) (arr ⋆ (allXt D k) (allXt D k)) (pickOr τ k (bvar 0 k)) (legXt D k τ))
    coneIGen-wf {k} km ks lk =
      subst (G ⊢tm BI.coneIAt D k gen τ (BI.j1CompsC D τ) ∶_) eT
        (AtBrepInitCone.coneIAt-wf triBF lawEtaLF triFF lawBetaLF {G} {D} {k} {gen} {τ} {BI.j1CompsC D τ} scG lc wfG sh pos km ks lk (okBelow D ε refl)
           lg lτ (subst (λ z → T (k <ℕ z)) (sym (lenₛ-upTo D _ m)) km) coneArgs-wf)
      where
      eτ : pickOr τ k (bvar 0 (m + k)) ≡ pickOr τ k (bvar 0 k)
      eτ = pick-in τ k _ _ (subst (λ z → T (k <ℕ z)) (sym lτ) km)
      eT : _ ≡ _
      eT = arrEq (cong (arr ⋆ (allXt D k)) eτ)
                 refl
                 (compEq refl refl (TG.pick-sort D m k (bvar 0 k) km ks) eτ
                         (trans (pick-upTo D (BI.j1AtC D τ) m k _ km) (j1-sort D τ k ks)))
