------------------------------------------------------------------------
-- S52(b4), uni_y item (ii)(a): closed binder occurrences are atoms.
--
-- `BrepInitTPTrCylG.Gen.Atoms` needs three facts per atom. Here they
-- are derived once for the predicate `closedAtom`: a binder occurrence
-- that is locally closed (lcTm? 0) and whose translation is a locally
-- closed binder occurrence. Such terms are fixed by every opening, have
-- no bound-variable occurrences at any depth, and a BREP cylinder sends
-- a binder occurrence to junk. `closedAtom` is decidable, so at a
-- concrete term it holds by computation; at the generic model's
-- components it holds by the local-closure lemmas below.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (Former; Base; module Construction)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Naturality.DimOne using (K₁)

module CaTTExp.Binder.BrepInitTPAtomsC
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
open import CaTTExp.Binder.SyntaxLemmas K CF using (lcTm-suc; opTm-lc)
import CaTTExp.Binder.SyntaxLemmas K Former as IL
open import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF using (module Translation)
open Translation uY using (trTy; trTm; trCtx; trSub)
open import CaTTExp.Binder.BrepInitTPTrCyl β shape triBF lawEtaLF triFF lawBetaLF uY using (module IC; 𝕊B)
import CaTTExp.Binder.BrepInitTPTrCylG β shape triBF lawEtaLF triFF lawBetaLF uY as G
import CaTTExp.Binder.Cyl IC.𝕊c K₁ as CI
import CaTTExp.Binder.Cyl 𝕊B K₁ as CB
import CaTTExp.Binder.CylLaws IC.𝕊c K₁ as LI
import CaTTExp.Binder.CylLaws 𝕊B K₁ as LB

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt
  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} p = p

isBnd : Tm → Bool
isBnd (bnd _ _ _ _) = true
isBnd _             = false

-- A locally closed binder occurrence whose image is one.
closedAtom : Former → Nat → I.Ctx → I.Sub → Bool
closedAtom b y Δ σ = I.lcTm? 0 (I.bnd b y Δ σ) ∧ (lcTm? 0 (trTm (I.bnd b y Δ σ)) ∧ isBnd (trTm (I.bnd b y Δ σ)))

private
  lcI-at : ∀ d t → T (I.lcTm? 0 t) → T (I.lcTm? d t)
  lcI-at zero    t p = p
  lcI-at (suc d) t p = IL.lcTm-suc t (lcI-at d t p)

  lcB-at : ∀ d t → T (lcTm? 0 t) → T (lcTm? d t)
  lcB-at zero    t p = p
  lcB-at (suc d) t p = lcTm-suc t (lcB-at d t p)

  cyl-isBnd : ∀ D′ t → T (isBnd t) → CB.cyl D′ t ≡ CB.junk
  cyl-isBnd D′ (bnd _ _ _ _) _ = refl

open G.Gen closedAtom

module _ {b y Δ σ} (p : T (closedAtom b y Δ σ)) where
  private
    x = I.bnd b y Δ σ
    pI = ∧-l {I.lcTm? 0 x} p
    pB = ∧-l {lcTm? 0 (trTm x)} (∧-r {I.lcTm? 0 x} p)
    pb = ∧-r {lcTm? 0 (trTm x)} (∧-r {I.lcTm? 0 x} p)

  c-cyl : ∀ D′ → CB.cyl D′ (trTm x) ≡ CB.junk
  c-cyl D′ = cyl-isBnd D′ (trTm x) pb

  c-occ : ∀ d → CB.occTm d (trTm x) ≡ CI.occTm d x
  c-occ d = trans (LB.occ-lcTm 0 d (trTm x) pB) (sym (LI.occ-lcTm 0 d x pI))

  c-op : ∀ d ts → trTm (I.opTm d ts x) ≡ opTm d (trSub ts) (trTm x)
  c-op d ts = trans (cong trTm (IL.opTm-lc d ts x (lcI-at d x pI)))
                    (sym (opTm-lc d (trSub ts) (trTm x) (lcB-at d (trTm x) pB)))

  c-gd-op : ∀ d ts → T (gdSub ts) → T (gdTm (I.opTm d ts x))
  c-gd-op d ts _ = subst (λ z → T (gdTm z)) (sym (IL.opTm-lc d ts x (lcI-at d x pI))) p

-- The three facts, as `Gen.Atoms` and `Gen.Closure` take them.
module CA = Atoms (λ b y Δ σ p → c-cyl {b} {y} {Δ} {σ} p) (λ b y Δ σ d p → c-occ {b} {y} {Δ} {σ} p d)
                  (λ b y Δ σ d ts p → c-op {b} {y} {Δ} {σ} p d ts)
module CC = Closure (λ b y Δ σ d ts p q → c-gd-op {b} {y} {Δ} {σ} p d ts q)
