------------------------------------------------------------------------
-- S52(b4), step 2, uni (block 3): BrepInit's generic model ηL (genPre:
-- ∀Δ.X_i at a sort i, η's image Λ(…) at an operation) is a model of Δ:
-- arguments for Δ in any extension Γ ⧺ Ξ₀ of a binder-free Γ (so also
-- inside the telescopes of J2's binder steps), for a binder-free
-- map-only Δ without marks whose operations come from a constant, a
-- parameter of Γ or a sort. Then π_gen = π_k at ηL is typed.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPGen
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
open AtBrepInitLam triBF lawEtaLF triFF lawBetaLF using (lamOp≡; lamOpK≡)
open import CaTTExp.Binder.BrepInitTPLam b shape side mark
  using (sct-up; module AtBrepInitLamS; lamOpS; Reo; lamOpS-wfO)
open AtBrepInitLamS triBF lawEtaLF triFF lawBetaLF using (lamOpS≡)
open CohConstruction K _==K_ ==K-sound top? shape
  using (boundOK; shapeOK; tag; ncells; cellTy)
open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
  using (positive; sorts; srt; entryTy; bvPre)
open import CaTTExp.Binder.Laws (cohSig b shape) using (Closed)
import CaTTExp.Binder.BrepInitTPRen (cohSig b shape) side mark as R
open import CaTTExp.Binder.PureEmbed (cohSig b shape) side mark using (SidePure)
import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF as BI
open import CaTTExp.Binder.BrepInitSubst K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF using (genOp-map)

------------------------------------------------------------------------
-- The prefix of the generic model picks its own components.

lenₛ-genPre : ∀ D i → lenₛ (BI.genPre D i) ≡ i
lenₛ-genPre D zero    = refl
lenₛ-genPre D (suc i) = cong suc (lenₛ-genPre D i)

pick-genPre : ∀ D i j d → T (j <ℕ i) → pickOr (BI.genPre D i) j d ≡ BI.genAtP D (BI.genPre D j) j
pick-genPre D zero    j d ()
pick-genPre D (suc i) j d p rewrite lenₛ-genPre D i with j ==ℕ i in e
... | true  rewrite ==→≡ j i e = refl
... | false = pick-genPre D i j d (<suc-≢ j i p e)

-- At a sort the component is ∀Δ.X_j.
pick-sort : ∀ D i j d → T (j <ℕ i) → T (j <ℕ sorts D) → pickOr (BI.genPre D i) j d ≡ allXt D j
pick-sort D i j d p s rewrite pick-genPre D i j d p | T→≡ s = refl

------------------------------------------------------------------------
-- The entries covered, at index i of D (Γ the outer context, for
-- parameter sources).

data Ent (Γ D : Ctx) (i : Nat) : Set where
  eSort : lookup D i ≡ just ⋆ → T (i <ℕ sorts D) → Ent Γ D i
  eCst  : ∀ k κ → (i <ℕ sorts D) ≡ false → T (k <ℕ i) → T (k <ℕ sorts D) → lookup D k ≡ just ⋆ →
          lookup D i ≡ just (arr ⋆ (cst κ) (bvar 0 k)) → (κ ==K κ) ≡ true → Valid κ → ty κ ≡ ⋆ → Ent Γ D i
  ePar  : ∀ k c → (i <ℕ sorts D) ≡ false → T (k <ℕ i) → T (k <ℕ sorts D) → lookup D k ≡ just ⋆ →
          lookup D i ≡ just (arr ⋆ (var c) (bvar 0 k)) → T (c <ℕ len Γ) → lookup Γ c ≡ just ⋆ → Ent Γ D i
  eSrt  : ∀ k j → (i <ℕ sorts D) ≡ false → T (k <ℕ i) → T (j <ℕ i) → T (k <ℕ sorts D) → T (j <ℕ sorts D) →
          lookup D k ≡ just ⋆ → lookup D j ≡ just ⋆ →
          lookup D i ≡ just (arr ⋆ (bvar 0 j) (bvar 0 k)) → Ent Γ D i

-- η's image at an operation is the corresponding lamOp.
private
  lkJ : ∀ {D i A} → lookup D i ≡ just A → entryTy D i ≡ A
  lkJ e rewrite e = refl

genOp-K : ∀ D i k κ → T (k <ℕ sorts D) → lookup D i ≡ just (arr ⋆ (cst κ) (bvar 0 k)) → BI.genOp D i ≡ lamOpK D i k κ
genOp-K D i k κ ks e = trans (genOp-map D i k (cst κ) (bvar 0 k) e sk) (lamOpK≡ D i k κ os (lkJ {D} {i} e))
  where
  sk : srt (sorts D) (bvar 0 k) ≡ just k
  sk rewrite T→≡ ks = refl
  os : BI.opShape D i ≡ just (k , cst κ)
  os rewrite e | sk = refl

genOp-C : ∀ D i k c → T (k <ℕ sorts D) → lookup D i ≡ just (arr ⋆ (var c) (bvar 0 k)) → BI.genOp D i ≡ lamOpC D i k c
genOp-C D i k c ks e = trans (genOp-map D i k (var c) (bvar 0 k) e sk) (lamOp≡ D i k c os (lkJ {D} {i} e))
  where
  sk : srt (sorts D) (bvar 0 k) ≡ just k
  sk rewrite T→≡ ks = refl
  os : BI.opShape D i ≡ just (k , var c)
  os rewrite e | sk = refl

genOp-S : ∀ D i k j → T (k <ℕ sorts D) → T (j <ℕ sorts D) → lookup D i ≡ just (arr ⋆ (bvar 0 j) (bvar 0 k)) →
          BI.genOp D i ≡ lamOpS D i k j
genOp-S D i k j ks js e = trans (genOp-map D i k (bvar 0 j) (bvar 0 k) e sk) (lamOpS≡ D i k j os sj (lkJ {D} {i} e))
  where
  sk : srt (sorts D) (bvar 0 k) ≡ just k
  sk rewrite T→≡ ks = refl
  sj : srt (sorts D) (bvar 0 j) ≡ just j
  sj rewrite T→≡ js = refl
  os : BI.opShape D i ≡ just (k , bvar 0 j)
  os rewrite e | sk = refl

------------------------------------------------------------------------
-- No marks.

noMarks : Ctx → Bool
noMarks ε              = true
noMarks (Δ ▸[ [] ] A)    = noMarks Δ
noMarks (Δ ▸[ _ ∷ _ ] A) = false

private
  lookup-<′ : ∀ Δ i {A} → lookup Δ i ≡ just A → T (i <ℕ len Δ)
  lookup-<′ ε i ()
  lookup-<′ (Δ ▸[ _ ] B) i e with i ==ℕ len Δ in q
  ... | true  rewrite ==→≡ i (len Δ) q = <-self (len Δ)
  ... | false = <-trans i (len Δ) (suc (len Δ)) (lookup-<′ Δ i e) (<-self (len Δ))

  lookup-last : ∀ Θ ms A → lookup (Θ ▸[ ms ] A) (len Θ) ≡ just A
  lookup-last Θ ms A rewrite ==ℕ-refl′ (len Θ) = refl

------------------------------------------------------------------------
-- The generic model as arguments, in an extension G = Γ ⧺ Ξ₀ of a
-- binder-free Γ.

module _ (closed : Closed) (sp : SidePure) (mren : R.MarkRenB closed) (selfm : R.SelfMark)
         (cell0 : ∀ X L → cellTy pt 0 (X ∷ L ∷ []) ≡ arr ⋆ L X)
         {Γ D : Ctx} (nΓ : T (R.nbCtx Γ)) (nD : T (R.nbCtx D)) (e : (D ==Ctx D) ≡ true)
         (sc : T (scTel? (len Γ) D)) (lc : T (lcTel? 1 D)) (wf : (Γ ⧺ openTel (len Γ) D) ⊢ctx)
         (sh : T (shapeOK pt)) (nc : ncells pt ≡ 1) (pos : T (positive D))
         (ents : ∀ i {A} → lookup D i ≡ just A → Ent Γ D i) where

  -- Re-opening D after any context of the form Γ ⧺ Ξ′.
  reoC : ∀ C Ξ′ → C ≡ Γ ⧺ Ξ′ → C ⊢ctx → (C ⧺ openTel (len C) D) ⊢ctx
  reoC C Ξ′ refl w = R.reopen closed mren Γ Ξ′ D nΓ nD sc wf w

  scC : ∀ C Ξ′ → C ≡ Γ ⧺ Ξ′ → T (scTel? (len C) D)
  scC C Ξ′ refl = sct-up Γ Ξ′ D sc

  reoG : ∀ Ξ₀ → Reo closed sp mren selfm cell0 (Γ ⧺ Ξ₀) D
  reoG Ξ₀ Ξ w = reoC _ (Ξ₀ ⧺ (openTel (len (Γ ⧺ Ξ₀)) D ⧺ Ξ))
    (trans (R.⧺-assoc (Γ ⧺ Ξ₀) (openTel (len (Γ ⧺ Ξ₀)) D) Ξ) (R.⧺-assoc Γ Ξ₀ (openTel (len (Γ ⧺ Ξ₀)) D ⧺ Ξ))) w

  module At (Ξ₀ : Ctx) (wG : (Γ ⧺ Ξ₀) ⊢ctx) where
    G = Γ ⧺ Ξ₀
    wfG : (G ⧺ openTel (len G) D) ⊢ctx
    wfG = reoC G Ξ₀ refl wG
    scG : T (scTel? (len G) D)
    scG = scC G Ξ₀ refl

    lookupG : ∀ c → T (c <ℕ len Γ) → lookup G c ≡ lookup Γ c
    lookupG c p = R.lookup-preB closed mren Γ Ξ₀ c p
    <G : ∀ c → T (c <ℕ len Γ) → T (c <ℕ len G)
    <G c p = subst (λ z → T (c <ℕ z)) (sym (len-⧺ Γ Ξ₀)) (<-+ c (len Γ) (len Ξ₀) p)

    lcAll : ∀ j → T (lcTm? 0 (allXt D j))
    lcAll j = ∧T (∧T lc tt) tt

    -- Each component has its entry's type at the components before it.
    comp-wf : ∀ i {A} → lookup D i ≡ just A → G ⊢tm BI.genAtP D (BI.genPre D i) i ∶ opTy 0 (BI.genPre D i) A
    comp-wf i l with ents i l
    ... | eSort l′ s with trans (sym l) l′
    ...   | refl = subst (λ t → G ⊢tm t ∶ ⋆) (sym eqT) (allX-wf scG lc wfG sh pos (lookup-<′ D i l′) s l′)
      where
      eqT : BI.genAtP D (BI.genPre D i) i ≡ allXt D i
      eqT rewrite T→≡ s = refl
    comp-wf i l | eCst k κ ns ki ks lk l′ Kr vκ tyκ with trans (sym l) l′
    ... | refl = subst (λ t → G ⊢tm t ∶ opTy 0 (BI.genPre D i) (arr ⋆ (cst κ) (bvar 0 k))) (sym eqT)
                   (subst (G ⊢tm lamOpK D i k κ ∶_)
                     (trans (opTy-lc 0 ⟨⟩ _ (∧T (∧T tt tt) (lcAll k))) (cong (arr ⋆ (cst κ)) (sym (pick-sort D i k (bvar 0 k) ki ks))))
                     (lamOpK-wf scG lc wfG sh nc pos ki (lookup-<′ D i l′) ks lk l′ Kr vκ tyκ))
      where
      eqT : BI.genAtP D (BI.genPre D i) i ≡ lamOpK D i k κ
      eqT rewrite ns = genOp-K D i k κ ks l′
    comp-wf i l | ePar k c ns ki ks lk l′ cΓ lcΓ with trans (sym l) l′
    ... | refl = subst (λ t → G ⊢tm t ∶ opTy 0 (BI.genPre D i) (arr ⋆ (var c) (bvar 0 k))) (sym eqT)
                   (subst (G ⊢tm lamOpC D i k c ∶_)
                     (trans (opTy-lc 0 ⟨⟩ _ (∧T (∧T tt tt) (lcAll k))) (cong (arr ⋆ (var c)) (sym (pick-sort D i k (bvar 0 k) ki ks))))
                     (lamOpC-wf scG lc wfG sh nc pos ki (lookup-<′ D i l′) ks lk l′ (<G c cΓ) (trans (lookupG c cΓ) lcΓ)))
      where
      eqT : BI.genAtP D (BI.genPre D i) i ≡ lamOpC D i k c
      eqT rewrite ns = genOp-C D i k c ks l′
    comp-wf i l | eSrt k j ns ki ji ks js lk lj l′ with trans (sym l) l′
    ... | refl = subst (λ t → G ⊢tm t ∶ opTy 0 (BI.genPre D i) (arr ⋆ (bvar 0 j) (bvar 0 k))) (sym eqT)
                   (subst (G ⊢tm lamOpS D i k j ∶_)
                     (trans (opTy-lc 0 ⟨⟩ _ (∧T (∧T tt (lcAll j)) (lcAll k)))
                            (cong₂ (arr ⋆) (sym (pick-sort D i j (bvar 0 j) ji js)) (sym (pick-sort D i k (bvar 0 k) ki ks))))
                     (lamOpS-wfO closed sp mren selfm cell0 (reoG Ξ₀) e scG lc wfG sh nc pos ki ji (lookup-<′ D i l′) ks js lk lj l′))
      where
      eqT : BI.genAtP D (BI.genPre D i) i ≡ lamOpS D i k j
      eqT rewrite ns = genOp-S D i k j ks js l′

    -- The prefixes of the generic model are arguments for the prefixes of D.
    argsPre : ∀ Θ Ξ → D ≡ Θ ⧺ Ξ → T (noMarks Θ) → G ⊢args BI.genPre D (len Θ) ∶ Θ
    argsPre ε             Ξ eq nm = ⟨⟩-a wG
    argsPre (Θ ▸[ [] ] A) Ξ eq nm =
      ,-a (argsPre Θ ((ε ▸[ [] ] A) ⧺ Ξ) (trans eq (R.⧺-assoc Θ (ε ▸[ [] ] A) Ξ)) nm)
          (comp-wf (len Θ) lD) tt
      where
      lD : lookup D (len Θ) ≡ just A
      lD = trans (cong (λ X → lookup X (len Θ)) eq)
                 (trans (R.lookup-preB closed mren (Θ ▸[ [] ] A) Ξ (len Θ) (<-self (len Θ))) (lookup-last Θ [] A))
    argsPre (Θ ▸[ _ ∷ _ ] A) Ξ eq ()

    genModel-args : T (noMarks D) → G ⊢args BI.genModel D ∶ D
    genModel-args nm = argsPre D ε refl nm

    -- π_gen = π_k at the generic model: an endomap of ∀Δ.X_k.
    πgen-wf : T (noMarks D) → ∀ {k} → T (k <ℕ len D) → T (k <ℕ sorts D) → lookup D k ≡ just ⋆ →
              G ⊢tm legXt D k (BI.genModel D) ∶ arr ⋆ (allXt D k) (allXt D k)
    πgen-wf nm {k} km ks lk = subst (G ⊢tm legXt D k (BI.genModel D) ∶_) eT
      (legX-wf {G} {D} {k} {BI.genModel D} scG lc wfG sh (subst (λ c → T (0 <ℕ c)) (sym nc) tt) pos km ks lk
        (genModel-args nm))
      where
      eT : opTy 0 (BI.genModel D) (cellTy pt 0 (bvar 0 k ∷ allXt D k ∷ [])) ≡ arr ⋆ (allXt D k) (allXt D k)
      eT = trans (cong (opTy 0 (BI.genModel D)) (cell0 (bvar 0 k) (allXt D k)))
                 (cong₂ (arr ⋆) (opTm-lc 0 (BI.genModel D) (allXt D k) (lcAll k)) (pick-sort D (len D) k (bvar 0 k) km ks))
