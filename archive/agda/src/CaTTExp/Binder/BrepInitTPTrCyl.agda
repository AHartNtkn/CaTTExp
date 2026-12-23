------------------------------------------------------------------------
-- S52(b4): the INIT→BREP translation commutes with the cylinder
-- construction (CaTTExp.Binder.Cyl) on binder-free syntax.
--
-- INIT states its model-morphism entries and uni_y's type as cylinders
-- over INIT syntax (Init's `cylTy`, Cyl over the syntax signature 𝕊c),
-- and BrepUniYTr builds the corresponding BREP telescopes as cylinders
-- over BREP syntax. `tr-cylTy`: for binder-free t and A and any datum D,
--
--   tr (cylTy D t A) ≡ cylTy (tr D) (tr t) (tr A),
--
-- where tr D translates D's two model substitutions and its
-- components, which may contain binder occurrences (INIT's η and μ);
-- only t, A and the coherences inside them must be binder-free. The
-- filler is K₁ on both sides; the fillers are embedded pure terms, so
-- they translate to themselves.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (Former; Base; module Construction)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Derived as Dv
open import CaTTExp.Naturality.Raw using (Sel; ◇; _◂_; anyL)

module CaTTExp.Binder.BrepInitTPTrCyl
  (β : Base) (shape : P.Ctx → Maybe P.Ctx)
  (triBF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (lawEtaLF : Syntax.Ctx (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (triFF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (lawBetaLF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (uY : Nat → Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  where

open Base β
module I = Syntax K Former
open Syntax K CF
open import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF using (module Translation)
open Translation uY using (trTy; trTm; trCtx; trSub)
open import CaTTExp.Binder.BrepInitTPStruct K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF uY
  using (bfTy; bfTm; bfCtx; bfSub; dim-tr)
open import CaTTExp.Binder.BrepInitTPBF β shape triBF lawEtaLF triFF lawBetaLF uY
  using (cbase; op-tm; op-ty; tr-[]tm)

module IC = Construction K Former (λ b → b) top?
𝕊B : Signature
𝕊B = cohSig cbase shape

import CaTTExp.Binder.Cyl IC.𝕊c K₁ as CI
import CaTTExp.Binder.Cyl 𝕊B K₁ as CB
import CaTTExp.Binder.Pasting IC.𝕊c as PC
import CaTTExp.Binder.Pasting 𝕊B as PB

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt
  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} p = p
  ∧I : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧I {true} _ q = q

------------------------------------------------------------------------
-- Embedded pure syntax translates to itself and is binder-free.

mutual
  emb-ty : ∀ A → trTy (PC.embTy A) ≡ PB.embTy A
  emb-ty P.⋆           = refl
  emb-ty (P.arr A t u) = cong₂ (λ X (Y : Tm × Tm) → arr X (fst Y) (snd Y)) (emb-ty A) (cong₂ _,_ (emb-tm t) (emb-tm u))

  emb-tm : ∀ t → trTm (PC.embTm t) ≡ PB.embTm t
  emb-tm (P.var i)     = refl
  emb-tm (P.coh Γ A σ) = cong₂ (λ X (Y : Ty × Sub) → coh X (fst Y) (snd Y)) (emb-ctx Γ) (cong₂ _,_ (emb-ty A) (emb-sub σ))
  emb-tm (P.cst ())

  emb-ctx : ∀ Γ → trCtx (PC.embCtx Γ) ≡ PB.embCtx Γ
  emb-ctx P.ε       = refl
  emb-ctx (Γ P.▸ A) = cong₂ (λ X Y → X ▸ Y) (emb-ctx Γ) (emb-ty A)

  emb-sub : ∀ σ → trSub (PC.embSub σ) ≡ PB.embSub σ
  emb-sub P.⟨⟩       = refl
  emb-sub (σ P.,ₛ t) = cong₂ _,ₛ_ (emb-sub σ) (emb-tm t)

mutual
  bf-embTy : ∀ A → T (bfTy (PC.embTy A))
  bf-embTy P.⋆           = tt
  bf-embTy (P.arr A t u) = ∧I (bf-embTy A) (∧I (bf-embTm t) (bf-embTm u))

  bf-embTm : ∀ t → T (bfTm (PC.embTm t))
  bf-embTm (P.var i)     = tt
  bf-embTm (P.coh Γ A σ) = ∧I (bf-embCtx Γ) (∧I (bf-embTy A) (bf-embSub σ))
  bf-embTm (P.cst ())

  bf-embCtx : ∀ Γ → T (bfCtx (PC.embCtx Γ))
  bf-embCtx P.ε       = tt
  bf-embCtx (Γ P.▸ A) = ∧I (bf-embCtx Γ) (bf-embTy A)

  bf-embSub : ∀ σ → T (bfSub (PC.embSub σ))
  bf-embSub P.⟨⟩       = tt
  bf-embSub (σ P.,ₛ t) = ∧I (bf-embSub σ) (bf-embTm t)

------------------------------------------------------------------------
-- Reading pure syntax commutes with tr (over the syntax signature).

toPureTm-c : ∀ t → T (bfTm t) → PB.toPureTm (trTm t) ≡ PC.toPureTm t
toPureTm-c (I.var _)       _ = refl
toPureTm-c (I.bvar _ _)    _ = refl
toPureTm-c (I.coh _ _ _)   _ = refl
toPureTm-c (I.cst _)       _ = refl
toPureTm-c (I.bnd _ _ _ _) ()

toPureTy-c : ∀ A → T (bfTy A) → PB.toPureTy (trTy A) ≡ PC.toPureTy A
toPureTy-c I.⋆           _ = refl
toPureTy-c (I.arr A t u) p rewrite toPureTy-c A (∧-l p) | toPureTm-c t (∧-l (∧-r {bfTy A} p))
                                 | toPureTm-c u (∧-r {bfTm t} (∧-r {bfTy A} p)) = refl

toPure-c : ∀ Γ → T (bfCtx Γ) → PB.toPure (trCtx Γ) ≡ PC.toPure Γ
toPure-c I.ε                 _ = refl
toPure-c (Γ I.▸[ [] ] A)     p rewrite toPure-c Γ (∧-l p) | toPureTy-c A (∧-r {bfCtx Γ} p) = refl
toPure-c (Γ I.▸[ _ ∷ _ ] A)  p = refl

------------------------------------------------------------------------
-- Occurrences, boundaries, whiskers.

mutual
  occ-ty : ∀ d A → T (bfTy A) → CB.occTy d (trTy A) ≡ CI.occTy d A
  occ-ty d I.⋆           _ = refl
  occ-ty d (I.arr A t u) p =
    cong₂ _++_ (occ-ty d A (∧-l p))
      (cong₂ _++_ (occ-tm d t (∧-l (∧-r {bfTy A} p))) (occ-tm d u (∧-r {bfTm t} (∧-r {bfTy A} p))))

  occ-tm : ∀ d t → T (bfTm t) → CB.occTm d (trTm t) ≡ CI.occTm d t
  occ-tm d (I.var _)       _ = refl
  occ-tm d (I.bvar e j)    _ = refl
  occ-tm d (I.coh Γ A σ)   p = occ-sub d σ (∧-r {bfTy A} (∧-r {bfCtx Γ} p))
  occ-tm d (I.cst _)       _ = refl
  occ-tm d (I.bnd _ _ _ _) ()

  occ-sub : ∀ d σ → T (bfSub σ) → CB.occSub d (trSub σ) ≡ CI.occSub d σ
  occ-sub d I.⟨⟩       _ = refl
  occ-sub d (σ I.,ₛ t) p = cong₂ _++_ (occ-sub d σ (∧-l p)) (occ-tm d t (∧-r {bfSub σ} p))

sph-tr : ∀ C → trSub (CI.sphSub C) ≡ CB.sphSub (trTy C)
sph-tr I.⋆           = refl
sph-tr (I.arr C s t) = cong (λ X → X ,ₛ trTm s ,ₛ trTm t) (sph-tr C)

junk-tr : trTm CI.junk ≡ CB.junk
junk-tr = refl

baseAt-tr : ∀ k A → trTy (CI.baseAt k A) ≡ CB.baseAt k (trTy A)
baseAt-tr k I.⋆ = refl
baseAt-tr k (I.arr A s u) rewrite dim-tr A with k ==ℕ suc (I.dim A)
... | true  = refl
... | false = baseAt-tr k A

tgtAt-tr : ∀ k A → trTm (CI.tgtAt k A) ≡ CB.tgtAt k (trTy A)
tgtAt-tr k I.⋆ = refl
tgtAt-tr k (I.arr A s u) rewrite dim-tr A with k ==ℕ I.dim A
... | true  = refl
... | false = tgtAt-tr k A

srcAt-tr : ∀ k A → trTm (CI.srcAt k A) ≡ CB.srcAt k (trTy A)
srcAt-tr k I.⋆ = refl
srcAt-tr k (I.arr A s u) rewrite dim-tr A with k ==ℕ I.dim A
... | true  = refl
... | false = srcAt-tr k A

bf-baseAt : ∀ k A → T (bfTy A) → T (bfTy (CI.baseAt k A))
bf-baseAt k I.⋆ _ = tt
bf-baseAt k (I.arr A s u) p with k ==ℕ suc (I.dim A)
... | true  = p
... | false = bf-baseAt k A (∧-l p)

bf-tgtAt : ∀ k A → T (bfTy A) → T (bfTm (CI.tgtAt k A))
bf-tgtAt k I.⋆ _ = tt
bf-tgtAt k (I.arr A s u) p with k ==ℕ I.dim A
... | true  = ∧-r {bfTm s} (∧-r {bfTy A} p)
... | false = bf-tgtAt k A (∧-l p)

bf-srcAt : ∀ k A → T (bfTy A) → T (bfTm (CI.srcAt k A))
bf-srcAt k I.⋆ _ = tt
bf-srcAt k (I.arr A s u) p with k ==ℕ I.dim A
... | true  = ∧-l (∧-r {bfTy A} p)
... | false = bf-srcAt k A (∧-l p)

hL-tr : ∀ k x C → trTy (CI.hL k x C) ≡ CB.hL k (trTm x) (trTy C)
hL-tr k x C = cong₂ (λ X Y → arr X (trTm x) Y) (baseAt-tr k C) (srcAt-tr k C)

σLp-tr : ∀ k j h x C → trSub (CI.σLp k j h x C) ≡ CB.σLp k j (trTm h) (trTm x) (trTy C)
σLp-tr k zero h x C =
  cong₂ (λ X Y → (X ,ₛ trTm h) ,ₛ Y) (trans (sph-tr (CI.hL k x C)) (cong CB.sphSub (hL-tr k x C))) (tgtAt-tr k C)
σLp-tr k (suc j) h x I.⋆ = refl
σLp-tr k (suc j) h x (I.arr C s t) = cong (λ X → X ,ₛ trTm s ,ₛ trTm t) (σLp-tr k j h x C)

rwI-tr : ∀ k n c C z h b → trTm (CI.rwI k n c C z h b) ≡ CB.rwI k n (trTm c) (trTy C) (trTm z) (trTm h) b
rwI-tr k n c C z h true  rewrite emb-ctx (Dv.BK k (n ∸ suc k)) | emb-ty (Dv.wK k (n ∸ suc k)) | sph-tr C = refl
rwI-tr k n c C z h false = refl

lwI-tr : ∀ k n h x c C b → trTm (CI.lwI k n h x c C b) ≡ CB.lwI k n (trTm h) (trTm x) (trTm c) (trTy C) b
lwI-tr k n h x c C true  rewrite emb-ctx (Dv.LK k (n ∸ suc k)) | emb-ty (Dv.lK k (n ∸ suc k))
                               | σLp-tr k (n ∸ suc k) h x C = refl
lwI-tr k n h x c C false = refl

if-tr : ∀ c (X Y : I.Ty) → trTy (if c then X else Y) ≡ (if c then trTy X else trTy Y)
if-tr true  X Y = refl
if-tr false X Y = refl

arr-≡ : ∀ {A A′ t t′ u u′} → A ≡ A′ → t ≡ t′ → u ≡ u′ → arr A t u ≡ arr A′ t′ u′
arr-≡ refl refl refl = refl

rwI-≡ : ∀ k {n n′ c c′ C C′ z z′ h h′ b b′} → n ≡ n′ → c ≡ c′ → C ≡ C′ → z ≡ z′ → h ≡ h′ → b ≡ b′ →
        CB.rwI k n c C z h b ≡ CB.rwI k n′ c′ C′ z′ h′ b′
rwI-≡ k refl refl refl refl refl refl = refl

lwI-≡ : ∀ k {n n′ h h′ x x′ c c′ C C′ b b′} → n ≡ n′ → h ≡ h′ → x ≡ x′ → c ≡ c′ → C ≡ C′ → b ≡ b′ →
        CB.lwI k n h x c C b ≡ CB.lwI k n′ h′ x′ c′ C′ b′
lwI-≡ k refl refl refl refl refl refl = refl

fillK-tr : ∀ Q B Y → T (bfCtx Q) → T (bfTy B) → trTm (CI.fillK Q B Y) ≡ CB.fillK (trCtx Q) (trTy B) Y
fillK-tr Q B Y q b rewrite toPure-c Q q | toPureTy-c B b with PC.toPure Q | PC.toPureTy B
... | just Q₀ | just B₀ = emb-tm (K₁ Q₀ B₀ Y)
... | just _  | nothing = refl
... | nothing | _       = refl

bf-fillK : ∀ Q B Y → T (bfTm (CI.fillK Q B Y))
bf-fillK Q B Y with PC.toPure Q | PC.toPureTy B
... | just Q₀ | just B₀ = bf-embTm (K₁ Q₀ B₀ Y)
... | just _  | nothing = tt
... | nothing | _       = tt

------------------------------------------------------------------------
-- The datum, translated.

trD : CI.Datum → CB.Datum
trD D = CB.datum (trSub (CI.mm D)) (trSub (CI.mp D)) (CI.sel D) (λ i → trTm (CI.th D i))

module _ (D : CI.Datum) where
  private D′ = trD D

  touched-tr : ∀ t → T (bfTm t) → CB.touched D′ (trTm t) ≡ CI.touched D t
  touched-tr t p = cong (anyL (CI.sel D)) (occ-tm 0 t p)

  mask-tr : ∀ γ → T (bfSub γ) → CB.mask D′ (trSub γ) ≡ CI.mask D γ
  mask-tr I.⟨⟩       _ = refl
  mask-tr (γ I.,ₛ t) p = cong₂ _◂_ (mask-tr γ (∧-l p)) (touched-tr t (∧-r {bfSub γ} p))

  liftOne-tr : ∀ ρ a b c x → trSub (CI.liftOne ρ a b c x) ≡ CB.liftOne (trSub ρ) (trTm a) (trTm b) (trTm c) x
  liftOne-tr ρ a b c true  = refl
  liftOne-tr ρ a b c false = refl

  mutual
    cyl-tr : ∀ t → T (bfTm t) → trTm (CI.cyl D t) ≡ CB.cyl D′ (trTm t)
    cyl-tr (I.var _)       _ = refl
    cyl-tr (I.bvar e i)    _ with e ==ℕ 0
    ... | true  = refl
    ... | false = refl
    cyl-tr (I.coh Q B γ)   p
      rewrite tr-[]tm (CI.fillK Q B (CI.mask D γ)) (CI.liftS D γ) (bf-fillK Q B (CI.mask D γ))
            | fillK-tr Q B (CI.mask D γ) (∧-l p) (∧-l (∧-r {bfCtx Q} p))
            | mask-tr γ (∧-r {bfTy B} (∧-r {bfCtx Q} p))
            | liftS-tr γ (∧-r {bfTy B} (∧-r {bfCtx Q} p)) = refl
    cyl-tr (I.cst _)       _ = refl
    cyl-tr (I.bnd _ _ _ _) ()

    liftS-tr : ∀ γ → T (bfSub γ) → trSub (CI.liftS D γ) ≡ CB.liftS D′ (trSub γ)
    liftS-tr I.⟨⟩       _ = refl
    liftS-tr (γ I.,ₛ t) p
      rewrite liftOne-tr (CI.liftS D γ) (I.opTm 0 (CI.mm D) t) (I.opTm 0 (CI.mp D) t) (CI.cyl D t) (CI.touched D t)
            | liftS-tr γ (∧-l p) | op-tm 0 (CI.mm D) t (∧-r {bfSub γ} p) | op-tm 0 (CI.mp D) t (∧-r {bfSub γ} p)
            | cyl-tr t (∧-r {bfSub γ} p) | touched-tr t (∧-r {bfSub γ} p) = refl

  mutual
    P-tr : ∀ k t A → T (bfTm t) → T (bfTy A) → trTm (CI.P D k t A) ≡ CB.P D′ k (trTm t) (trTy A)
    P-tr zero    t A pt pA = op-tm 0 (CI.mm D) t pt
    P-tr (suc k) t A pt pA =
      trans (rwI-tr k (I.dim A) (CI.P D k t A) (CI.TP D k A) (CI.L D k (CI.tgtAt k A) (CI.baseAt k A))
                    (CI.cyl D (CI.tgtAt k A)) (CI.touched D (CI.tgtAt k A)))
            (rwI-≡ k (sym (dim-tr A)) (P-tr k t A pt pA) (TP-tr k A pA)
              (trans (L-tr k (CI.tgtAt k A) (CI.baseAt k A) (bf-tgtAt k A pA) (bf-baseAt k A pA))
                     (cong₂ (CB.L D′ k) (tgtAt-tr k A) (baseAt-tr k A)))
              (trans (cyl-tr (CI.tgtAt k A) (bf-tgtAt k A pA)) (cong (CB.cyl D′) (tgtAt-tr k A)))
              (trans (sym (touched-tr (CI.tgtAt k A) (bf-tgtAt k A pA))) (cong (CB.touched D′) (tgtAt-tr k A))))

    TP-tr : ∀ k A → T (bfTy A) → trTy (CI.TP D k A) ≡ CB.TP D′ k (trTy A)
    TP-tr zero    A pA = op-ty 0 (CI.mm D) A pA
    TP-tr (suc k) I.⋆ _ = refl
    TP-tr (suc k) (I.arr A s u) p =
      trans (if-tr (k ==ℕ I.dim A) _ _)
      (trans (cong₂ (if_then_else_ (k ==ℕ I.dim A))
               (arr-≡ (TP-tr k A (∧-l p)) (P-tr k s A (∧-l (∧-r {bfTy A} p)) (∧-l p))
                      (L-tr k u A (∧-r {bfTm s} (∧-r {bfTy A} p)) (∧-l p)))
               (arr-≡ (TP-tr (suc k) A (∧-l p)) (P-tr (suc k) s A (∧-l (∧-r {bfTy A} p)) (∧-l p))
                      (P-tr (suc k) u A (∧-r {bfTm s} (∧-r {bfTy A} p)) (∧-l p))))
             (cong (λ c → if c then arr (CB.TP D′ k (trTy A)) (CB.P D′ k (trTm s) (trTy A)) (CB.L D′ k (trTm u) (trTy A))
                                  else arr (CB.TP D′ (suc k) (trTy A)) (CB.P D′ (suc k) (trTm s) (trTy A)) (CB.P D′ (suc k) (trTm u) (trTy A)))
                   (cong (k ==ℕ_) (sym (dim-tr A)))))

    L-tr : ∀ k t A → T (bfTm t) → T (bfTy A) → trTm (CI.L D k t A) ≡ CB.L D′ k (trTm t) (trTy A)
    L-tr zero    t A pt pA = op-tm 0 (CI.mp D) t pt
    L-tr (suc k) t A pt pA =
      trans (lwI-tr k (I.dim A) (CI.cyl D (CI.srcAt k A)) (CI.P D k (CI.srcAt k A) (CI.baseAt k A))
                    (CI.L D k t A) (CI.TL D k A) (CI.touched D (CI.srcAt k A)))
            (lwI-≡ k (sym (dim-tr A))
              (trans (cyl-tr (CI.srcAt k A) (bf-srcAt k A pA)) (cong (CB.cyl D′) (srcAt-tr k A)))
              (trans (P-tr k (CI.srcAt k A) (CI.baseAt k A) (bf-srcAt k A pA) (bf-baseAt k A pA))
                     (cong₂ (CB.P D′ k) (srcAt-tr k A) (baseAt-tr k A)))
              (L-tr k t A pt pA) (TL-tr k A pA)
              (trans (sym (touched-tr (CI.srcAt k A) (bf-srcAt k A pA))) (cong (CB.touched D′) (srcAt-tr k A))))

    TL-tr : ∀ k A → T (bfTy A) → trTy (CI.TL D k A) ≡ CB.TL D′ k (trTy A)
    TL-tr zero    A pA = op-ty 0 (CI.mp D) A pA
    TL-tr (suc k) I.⋆ _ = refl
    TL-tr (suc k) (I.arr A s u) p =
      trans (if-tr (k ==ℕ I.dim A) _ _)
      (trans (cong₂ (if_then_else_ (k ==ℕ I.dim A))
               (arr-≡ (TP-tr k A (∧-l p)) (P-tr k s A (∧-l (∧-r {bfTy A} p)) (∧-l p))
                      (L-tr k u A (∧-r {bfTm s} (∧-r {bfTy A} p)) (∧-l p)))
               (arr-≡ (TL-tr (suc k) A (∧-l p)) (L-tr (suc k) s A (∧-l (∧-r {bfTy A} p)) (∧-l p))
                      (L-tr (suc k) u A (∧-r {bfTm s} (∧-r {bfTy A} p)) (∧-l p))))
             (cong (λ c → if c then arr (CB.TP D′ k (trTy A)) (CB.P D′ k (trTm s) (trTy A)) (CB.L D′ k (trTm u) (trTy A))
                                  else arr (CB.TL D′ (suc k) (trTy A)) (CB.L D′ (suc k) (trTm s) (trTy A)) (CB.L D′ (suc k) (trTm u) (trTy A)))
                   (cong (k ==ℕ_) (sym (dim-tr A)))))

  -- The main lemma.
  tr-cylTy : ∀ t A → T (bfTm t) → T (bfTy A) → trTy (CI.cylTy D t A) ≡ CB.cylTy D′ (trTm t) (trTy A)
  tr-cylTy t A pt pA =
    trans (arr-≡ (TP-tr (I.dim A) A pA) (P-tr (I.dim A) t A pt pA) (L-tr (I.dim A) t A pt pA))
          (cong (λ n → arr (CB.TP D′ n (trTy A)) (CB.P D′ n (trTm t) (trTy A)) (CB.L D′ n (trTm t) (trTy A)))
                (sym (dim-tr A)))
