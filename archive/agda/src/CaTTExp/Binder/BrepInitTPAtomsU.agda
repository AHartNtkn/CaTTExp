------------------------------------------------------------------------
-- S52(b4), uni_y item (ii): uni and uni_y occurrences as atoms.
--
-- `atomU` extends BrepInitTPAtomsC's closed atoms by uni and uni_y
-- occurrences bnd uni y Δ σ, bnd uniY y Δ σ whose telescope is locally
-- closed (and, for uni, whose image's Δ-only parts are: see
-- BrepInitTPJ2Op) and whose arguments σ are again good, recursively.
-- So uni atoms may sit inside the arguments of uni atoms; this is the
-- predicate in which uniYTy's cylinder parts live (modD's components
-- are uni/uni_y occurrences at bvPre arguments, opened by the η-prefix).
--
-- For uni_y the image uY is a parameter; it is asked to commute with
-- opening in its arguments where `uYok` holds.
--
-- Proved here, for atomU:
--   * opU-ty/tm/sub: translation commutes with opening (any depth, any
--     ts) on good syntax, hence the `a-op` that Gen.Op takes;
--   * gdU-op: good syntax opened by good ts is good, hence the
--     `a-gd-op` that Gen.Closure and BrepInitTPGdCyl take;
--   * mono-*: syntax good for closed atoms is good for atomU;
--   * gd≡-*: Gen atomU's predicate is `good`.
------------------------------------------------------------------------

open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (Former; Base; μ; η; rec; recY; uni; uniY)
open import CaTTExp.Binder.BrepCoh

module CaTTExp.Binder.BrepInitTPAtomsU
  (β : Base) (shape : P.Ctx → Maybe P.Ctx)
  (triBF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (lawEtaLF : Syntax.Ctx (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (triFF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (lawBetaLF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (uY : Nat → Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  -- Where uY's image commutes with opening in its arguments.
  (uYok : Nat → Syntax.Ctx (Base.K β) CF → Bool)
  (uY-op : ∀ y D → T (uYok y D) → ∀ d τ σ →
           Syntax.opTm (Base.K β) CF d τ (uY y D σ) ≡ uY y D (Syntax.opSub (Base.K β) CF d τ σ))
  where

open Base β
module I = Syntax K Former
open Syntax K CF
import CaTTExp.Binder.SyntaxLemmas K Former as IL
import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF as BI
open BI.Translation uY using (trTy; trTm; trCtx; trSub)
open import CaTTExp.Binder.BrepInitTPStruct K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF uY
  using (bfTy; bfTm; bfCtx; bfSub)
open import CaTTExp.Binder.BrepInitTPBF β shape triBF lawEtaLF triFF lawBetaLF uY using (pickOr-tr)
open import CaTTExp.Binder.BrepInitTPTrCyl β shape triBF lawEtaLF triFF lawBetaLF uY using (arr-≡)
import CaTTExp.Binder.BrepInitTPTrCylG β shape triBF lawEtaLF triFF lawBetaLF uY as G
open import CaTTExp.Binder.BrepInitTPAtomsC β shape triBF lawEtaLF triFF lawBetaLF uY
  using (closedAtom; c-op)
open import CaTTExp.Binder.BrepInitTPJ2Op β shape triBF lawEtaLF triFF lawBetaLF using (j2-op)

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt
  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} p = p
  ∧I : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧I {true} _ q = q
  ∨-l : ∀ {a b} → T a → T (a ∨ b)
  ∨-l {true} _ = tt
  ∨-r : ∀ {a b} → T b → T (a ∨ b)
  ∨-r {true}  _ = tt
  ∨-r {false} q = q
  ∨-case : ∀ {a b} {C : Set} → T (a ∨ b) → (T a → C) → (T b → C) → C
  ∨-case {true}  p f g = f tt
  ∨-case {false} p f g = g p

  lcI-at : ∀ d t → T (I.lcTm? 0 t) → T (I.lcTm? d t)
  lcI-at zero    t p = p
  lcI-at (suc d) t p = IL.lcTm-suc t (lcI-at d t p)

  lcIT-at : ∀ d Δ → T (I.lcTel? 1 Δ) → T (I.lcTel? (suc d) Δ)
  lcIT-at zero    Δ p = p
  lcIT-at (suc d) Δ p = IL.lcTel-suc Δ (lcIT-at d Δ p)

------------------------------------------------------------------------
-- The side conditions on the telescope.

uniOk : Nat → I.Ctx → Bool
uniOk y Δ = I.lcTel? 1 Δ ∧ (lcTel? 1 D ∧ (lcSub? 0 (BI.genModel D) ∧ (lcTm? 0 (BI.e D y) ∧ lcTm? 0 (BI.e⁻ D y))))
  where D = trCtx Δ

uniYOk : Nat → I.Ctx → Bool
uniYOk y Δ = I.lcTel? 1 Δ ∧ uYok y (trCtx Δ)

------------------------------------------------------------------------
-- Good syntax.

mutual
  goodTy : I.Ty → Bool
  goodTy I.⋆           = true
  goodTy (I.arr A t u) = goodTy A ∧ goodTm t ∧ goodTm u

  goodTm : I.Tm → Bool
  goodTm (I.var _)       = true
  goodTm (I.bvar _ _)    = true
  goodTm (I.coh Γ A σ)   = bfCtx Γ ∧ bfTy A ∧ goodSub σ
  goodTm (I.cst _)       = true
  goodTm (I.bnd b y Δ σ) = closedAtom b y Δ σ ∨ uAtom b y Δ σ

  goodSub : I.Sub → Bool
  goodSub I.⟨⟩       = true
  goodSub (σ I.,ₛ t) = goodSub σ ∧ goodTm t

  uAtom : Former → Nat → I.Ctx → I.Sub → Bool
  uAtom uni  y Δ σ = uniOk y Δ ∧ goodSub σ
  uAtom uniY y Δ σ = uniYOk y Δ ∧ goodSub σ
  uAtom μ    _ _ _ = false
  uAtom η    _ _ _ = false
  uAtom rec  _ _ _ = false
  uAtom recY _ _ _ = false

atomU : Former → Nat → I.Ctx → I.Sub → Bool
atomU b y Δ σ = closedAtom b y Δ σ ∨ uAtom b y Δ σ

module GU = G.Gen atomU
module GC = G.Gen closedAtom

-- Gen atomU's predicate is `good`.
mutual
  gd≡-ty : ∀ A → GU.gdTy A ≡ goodTy A
  gd≡-ty I.⋆           = refl
  gd≡-ty (I.arr A t u) = cong₂ _∧_ (gd≡-ty A) (cong₂ _∧_ (gd≡-tm t) (gd≡-tm u))

  gd≡-tm : ∀ t → GU.gdTm t ≡ goodTm t
  gd≡-tm (I.var _)       = refl
  gd≡-tm (I.bvar _ _)    = refl
  gd≡-tm (I.coh Γ A σ)   = cong (λ z → bfCtx Γ ∧ bfTy A ∧ z) (gd≡-sub σ)
  gd≡-tm (I.cst _)       = refl
  gd≡-tm (I.bnd b y Δ σ) = refl

  gd≡-sub : ∀ σ → GU.gdSub σ ≡ goodSub σ
  gd≡-sub I.⟨⟩       = refl
  gd≡-sub (σ I.,ₛ t) = cong₂ _∧_ (gd≡-sub σ) (gd≡-tm t)

-- Good for closed atoms is good.
mutual
  mono-ty : ∀ A → T (GC.gdTy A) → T (goodTy A)
  mono-ty I.⋆           _ = tt
  mono-ty (I.arr A t u) p =
    ∧I (mono-ty A (∧-l p)) (∧I (mono-tm t (∧-l (∧-r {GC.gdTy A} p))) (mono-tm u (∧-r {GC.gdTm t} (∧-r {GC.gdTy A} p))))

  mono-tm : ∀ t → T (GC.gdTm t) → T (goodTm t)
  mono-tm (I.var _)       _ = tt
  mono-tm (I.bvar _ _)    _ = tt
  mono-tm (I.coh Γ A σ)   p = ∧I {bfCtx Γ} (∧-l {bfCtx Γ} p) (∧I {bfTy A} (∧-l {bfTy A} (∧-r {bfCtx Γ} p)) (mono-sub σ (∧-r {bfTy A} (∧-r {bfCtx Γ} p))))
  mono-tm (I.cst _)       _ = tt
  mono-tm (I.bnd b y Δ σ) p = ∨-l {closedAtom b y Δ σ} p

  mono-sub : ∀ σ → T (GC.gdSub σ) → T (goodSub σ)
  mono-sub I.⟨⟩       _ = tt
  mono-sub (σ I.,ₛ t) p = ∧I (mono-sub σ (∧-l p)) (mono-tm t (∧-r {GC.gdSub σ} p))

------------------------------------------------------------------------
-- Translation commutes with opening on good syntax.

private
  uCase-op : ∀ b y Δ σ d ts → T (uAtom b y Δ σ) →
             (T (goodSub σ) → trSub (I.opSub d ts σ) ≡ opSub d (trSub ts) (trSub σ)) →
             trTm (I.opTm d ts (I.bnd b y Δ σ)) ≡ opTm d (trSub ts) (trTm (I.bnd b y Δ σ))
  uCase-op uni y Δ σ d ts p ih =
    trans (cong₂ (λ Θ s → BI.j2 (trCtx Θ) y s)
                 (IL.opTel-lc (suc d) (I.shSub 0 ts) Δ (lcIT-at d Δ lI)) (ih (∧-r {uniOk y Δ} p)))
          (sym (j2-op (trCtx Δ) y lD lg le le⁻ d (trSub ts) (trSub σ)))
    where
    D = trCtx Δ
    o = ∧-l {uniOk y Δ} p
    lI = ∧-l {I.lcTel? 1 Δ} o
    o1 = ∧-r {I.lcTel? 1 Δ} o
    lD = ∧-l {lcTel? 1 D} o1
    o2 = ∧-r {lcTel? 1 D} o1
    lg = ∧-l {lcSub? 0 (BI.genModel D)} o2
    o3 = ∧-r {lcSub? 0 (BI.genModel D)} o2
    le = ∧-l {lcTm? 0 (BI.e D y)} o3
    le⁻ = ∧-r {lcTm? 0 (BI.e D y)} o3
  uCase-op uniY y Δ σ d ts p ih =
    trans (cong₂ (λ Θ s → uY y (trCtx Θ) s)
                 (IL.opTel-lc (suc d) (I.shSub 0 ts) Δ (lcIT-at d Δ (∧-l {I.lcTel? 1 Δ} o))) (ih (∧-r {uniYOk y Δ} p)))
          (sym (uY-op y (trCtx Δ) (∧-r {I.lcTel? 1 Δ} o) d (trSub ts) (trSub σ)))
    where o = ∧-l {uniYOk y Δ} p
  uCase-op μ    _ _ _ _ _ () _
  uCase-op η    _ _ _ _ _ () _
  uCase-op rec  _ _ _ _ _ () _
  uCase-op recY _ _ _ _ _ () _

mutual
  opU-ty : ∀ d ts A → T (goodTy A) → trTy (I.opTy d ts A) ≡ opTy d (trSub ts) (trTy A)
  opU-ty d ts I.⋆           _ = refl
  opU-ty d ts (I.arr A t u) p =
    arr-≡ (opU-ty d ts A (∧-l p)) (opU-tm d ts t (∧-l (∧-r {goodTy A} p)))
          (opU-tm d ts u (∧-r {goodTm t} (∧-r {goodTy A} p)))

  opU-tm : ∀ d ts t → T (goodTm t) → trTm (I.opTm d ts t) ≡ opTm d (trSub ts) (trTm t)
  opU-tm d ts (I.var _)       _ = refl
  opU-tm d ts (I.bvar e j)    _ with e ==ℕ d
  ... | true  = pickOr-tr ts j (I.bvar e j)
  ... | false = refl
  opU-tm d ts (I.coh Γ A σ)   p = cong (coh (trCtx Γ) (trTy A)) (opU-sub d ts σ (∧-r {bfTy A} (∧-r {bfCtx Γ} p)))
  opU-tm d ts (I.cst _)       _ = refl
  opU-tm d ts (I.bnd b y Δ σ) p =
    ∨-case {closedAtom b y Δ σ} {uAtom b y Δ σ} p
      (λ q → c-op {b} {y} {Δ} {σ} q d ts)
      (λ q → uCase-op b y Δ σ d ts q (opU-sub d ts σ))

  opU-sub : ∀ d ts σ → T (goodSub σ) → trSub (I.opSub d ts σ) ≡ opSub d (trSub ts) (trSub σ)
  opU-sub d ts I.⟨⟩       _ = refl
  opU-sub d ts (σ I.,ₛ t) p = cong₂ _,ₛ_ (opU-sub d ts σ (∧-l p)) (opU-tm d ts t (∧-r {goodSub σ} p))

-- The opening fact as Gen.Op takes it.
a-opU : ∀ b y Δ σ d ts → T (atomU b y Δ σ) →
        trTm (I.opTm d ts (I.bnd b y Δ σ)) ≡ opTm d (trSub ts) (trTm (I.bnd b y Δ σ))
a-opU b y Δ σ d ts p = opU-tm d ts (I.bnd b y Δ σ) p

------------------------------------------------------------------------
-- Good syntax opened by good arguments is good.

private
  good-pick : ∀ ts j t → T (goodSub ts) → T (goodTm t) → T (goodTm (I.pickOr ts j t))
  good-pick I.⟨⟩        j t _ q = q
  good-pick (ts I.,ₛ s) j t p q with j ==ℕ I.lenₛ ts
  ... | true  = ∧-r {goodSub ts} p
  ... | false = good-pick ts j t (∧-l p) q

  closed-op : ∀ b y Δ σ d ts → T (closedAtom b y Δ σ) → T (goodTm (I.opTm d ts (I.bnd b y Δ σ)))
  closed-op b y Δ σ d ts q =
    subst (λ z → T (goodTm z)) (sym (IL.opTm-lc d ts (I.bnd b y Δ σ) (lcI-at d (I.bnd b y Δ σ) (∧-l {I.lcTm? 0 (I.bnd b y Δ σ)} q))))
          (∨-l {closedAtom b y Δ σ} {uAtom b y Δ σ} q)

  uCase-gd : ∀ b y Δ σ d ts → T (uAtom b y Δ σ) →
             (T (goodSub σ) → T (goodSub (I.opSub d ts σ))) →
             T (goodTm (I.opTm d ts (I.bnd b y Δ σ)))
  uCase-gd uni y Δ σ d ts p ih =
    subst (λ Θ → T (goodTm (I.bnd uni y Θ (I.opSub d ts σ))))
          (sym (IL.opTel-lc (suc d) (I.shSub 0 ts) Δ (lcIT-at d Δ (∧-l {I.lcTel? 1 Δ} (∧-l {uniOk y Δ} p)))))
          (∨-r {closedAtom uni y Δ (I.opSub d ts σ)} (∧I {uniOk y Δ} (∧-l {uniOk y Δ} p) (ih (∧-r {uniOk y Δ} p))))
  uCase-gd uniY y Δ σ d ts p ih =
    subst (λ Θ → T (goodTm (I.bnd uniY y Θ (I.opSub d ts σ))))
          (sym (IL.opTel-lc (suc d) (I.shSub 0 ts) Δ (lcIT-at d Δ (∧-l {I.lcTel? 1 Δ} (∧-l {uniYOk y Δ} p)))))
          (∨-r {closedAtom uniY y Δ (I.opSub d ts σ)} (∧I {uniYOk y Δ} (∧-l {uniYOk y Δ} p) (ih (∧-r {uniYOk y Δ} p))))
  uCase-gd μ    _ _ _ _ _ () _
  uCase-gd η    _ _ _ _ _ () _
  uCase-gd rec  _ _ _ _ _ () _
  uCase-gd recY _ _ _ _ _ () _

mutual
  gdU-opTy : ∀ d ts A → T (goodSub ts) → T (goodTy A) → T (goodTy (I.opTy d ts A))
  gdU-opTy d ts I.⋆           _ _ = tt
  gdU-opTy d ts (I.arr A t u) q p =
    ∧I (gdU-opTy d ts A q (∧-l p)) (∧I (gdU-opTm d ts t q (∧-l (∧-r {goodTy A} p))) (gdU-opTm d ts u q (∧-r {goodTm t} (∧-r {goodTy A} p))))

  gdU-opTm : ∀ d ts t → T (goodSub ts) → T (goodTm t) → T (goodTm (I.opTm d ts t))
  gdU-opTm d ts (I.var _)       _ _ = tt
  gdU-opTm d ts (I.bvar e j)    q _ with e ==ℕ d
  ... | true  = good-pick ts j (I.bvar e j) q tt
  ... | false = tt
  gdU-opTm d ts (I.coh Γ A σ)   q p = ∧I {bfCtx Γ} (∧-l {bfCtx Γ} p) (∧I {bfTy A} (∧-l {bfTy A} (∧-r {bfCtx Γ} p)) (gdU-opSub d ts σ q (∧-r {bfTy A} (∧-r {bfCtx Γ} p))))
  gdU-opTm d ts (I.cst _)       _ _ = tt
  gdU-opTm d ts (I.bnd b y Δ σ) q p =
    ∨-case {closedAtom b y Δ σ} {uAtom b y Δ σ} p
      (λ r → closed-op b y Δ σ d ts r)
      (λ r → uCase-gd b y Δ σ d ts r (gdU-opSub d ts σ q))

  gdU-opSub : ∀ d ts σ → T (goodSub ts) → T (goodSub σ) → T (goodSub (I.opSub d ts σ))
  gdU-opSub d ts I.⟨⟩       _ _ = tt
  gdU-opSub d ts (σ I.,ₛ t) q p = ∧I (gdU-opSub d ts σ q (∧-l p)) (gdU-opTm d ts t q (∧-r {goodSub σ} p))

-- The closure fact as Gen.Closure and BrepInitTPGdCyl take it.
a-gd-opU : ∀ b y Δ σ d ts → T (atomU b y Δ σ) → T (GU.gdSub ts) → T (GU.gdTm (I.opTm d ts (I.bnd b y Δ σ)))
a-gd-opU b y Δ σ d ts p q =
  subst T (sym (gd≡-tm (I.opTm d ts (I.bnd b y Δ σ))))
        (gdU-opTm d ts (I.bnd b y Δ σ) (subst T (gd≡-sub ts) q) p)

module OU = GU.Op a-opU
module CU = GU.Closure a-gd-opU
