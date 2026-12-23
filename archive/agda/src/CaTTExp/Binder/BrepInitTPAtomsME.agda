------------------------------------------------------------------------
-- S52(b4), uni_y item (ii)(a): the generic model's components are
-- closed atoms. For a binder-free, locally closed INIT telescope Δ and
-- an entry k of one of the four kinds (`IShape`: a sort, or an
-- operation into a sort from a constant, a parameter or a sort), INIT's
-- η-component ηAt Δ k (μ_k at a sort, η_k at an operation) satisfies
-- `BrepInitTPAtomsC.closedAtom`: it is locally closed, and its image
-- (∀Δ.X_k, resp. Λ of the operation's body) is a locally closed binder
-- occurrence. Hence the whole η-prefix does (`gd-ηPre`).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (Former; Base; μ; η; module Construction)
open import CaTTExp.Binder.BrepCoh

module CaTTExp.Binder.BrepInitTPAtomsME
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
open import CaTTExp.Binder.SyntaxLemmas K CF using (T→≡; lcTel-suc)
open import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF using (module Translation)
open Translation uY using (trTy; trTm; trCtx; trSub)
open import CaTTExp.Binder.BrepInitTPStruct K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF uY using (bfCtx)
open import CaTTExp.Binder.BrepInitTPBF β shape triBF lawEtaLF triFF lawBetaLF uY using (cbase)
open import CaTTExp.Binder.BrepInitTPRecY β shape triBF lawEtaLF triFF lawBetaLF uY
  using (genOp-K; genOp-C; genOp-S; lc-trTel)
open import CaTTExp.Binder.BrepInitTPLam cbase shape (λ _ _ _ _ → true) (λ _ _ _ → true) using (lc-bvPre)
open import CaTTExp.Binder.BrepInitTPUniArgs β shape triBF lawEtaLF triFF lawBetaLF uY
  using (IShape; iSort; iCst; iPar; iSrt)
open import CaTTExp.Binder.BrepInitTPTrCyl β shape triBF lawEtaLF triFF lawBetaLF uY using (module IC)
open import CaTTExp.Binder.BrepInitTPAtomsC β shape triBF lawEtaLF triFF lawBetaLF uY using (closedAtom)
import CaTTExp.Binder.BrepInitTPTrCylG β shape triBF lawEtaLF triFF lawBetaLF uY as G
open G.Gen closedAtom using (gdTm; gdSub)

private
  ∧I : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧I {true} _ q = q

module _ (Δ : I.Ctx) (bf : T (bfCtx Δ)) (lcI : T (I.lcTel? 1 Δ)) where
  private
    D = trCtx Δ
    lcB : T (lcTel? 1 D)
    lcB = subst T (sym (lc-trTel 1 Δ bf)) lcI
    lcB2 : T (lcTel? 2 D)
    lcB2 = lcTel-suc D lcB

  gd-ηAt : ∀ k → IShape Δ k → T (gdTm (IC.ηAt Δ k))
  gd-ηAt k (iSort _ s) rewrite T→≡ s = subst T (sym eq) tt
    where
    eq : closedAtom μ k Δ I.⟨⟩ ≡ true
    eq rewrite T→≡ lcI | T→≡ lcB = refl
  gd-ηAt k (iCst j κ ns _ js _ l) rewrite ns = subst T (sym eq) tt
    where
    eq : closedAtom η k Δ I.⟨⟩ ≡ true
    eq rewrite genOp-K Δ k j κ l js | T→≡ lcI | T→≡ lcB = refl
  gd-ηAt k (iPar j c ns _ js _ l) rewrite ns = subst T (sym eq) tt
    where
    eq : closedAtom η k Δ I.⟨⟩ ≡ true
    eq rewrite genOp-C Δ k j c l js | T→≡ lcI | T→≡ lcB = refl
  gd-ηAt k (iSrt j i ns _ _ js is _ _ l) rewrite ns = subst T (sym eq) tt
    where
    eq : closedAtom η k Δ I.⟨⟩ ≡ true
    eq rewrite genOp-S Δ k j i l js is | T→≡ lcI | T→≡ lcB | T→≡ lcB2 | lc-bvPre 1 (len D) tt = refl

  -- The generic model's prefix.
  gd-ηPre : ∀ M → (∀ k → T (k <ℕ M) → IShape Δ k) → T (gdSub (IC.ηPre Δ M))
  gd-ηPre zero    _  = tt
  gd-ηPre (suc M) sh = ∧I (gd-ηPre M (λ k p → sh k (lt k M p))) (gd-ηAt M (sh M (self M)))
    where
    lt : ∀ k M → T (k <ℕ M) → T (k <ℕ suc M)
    lt zero    M       _ = tt
    lt (suc k) (suc M) p = lt k M p
    self : ∀ M → T (M <ℕ suc M)
    self zero    = tt
    self (suc M) = self M
