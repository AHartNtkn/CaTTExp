------------------------------------------------------------------------
-- S52(b4), uni_y item (ii)(b): a cylinder output satisfies the atom
-- predicate of `BrepInitTPTrCylG.Gen` when its datum's substitutions
-- and components, and its inputs t, A, do (given that opening an atom
-- by atoms gives an atom). So `tr-cylTyG` and `op-tyG` iterate, as
-- uni_y's type (a cylinder of a cylinder output) needs.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (Former; Base; module Construction)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Derived as Dv

module CaTTExp.Binder.BrepInitTPGdCyl
  (β : Base) (shape : P.Ctx → Maybe P.Ctx)
  (triBF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (lawEtaLF : Syntax.Ctx (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (triFF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (lawBetaLF : Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  (uY : Nat → Syntax.Ctx (Base.K β) CF → Syntax.Sub (Base.K β) CF → Syntax.Tm (Base.K β) CF)
  where

open Base β
module I = Syntax K Former
open import CaTTExp.Binder.BrepInitTPStruct K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
  triBF lawEtaLF triFF lawBetaLF uY using (bfTy; bfTm; bfCtx; bfSub)
open import CaTTExp.Binder.BrepInitTPTrCyl β shape triBF lawEtaLF triFF lawBetaLF uY
  using (module IC; bf-embCtx; bf-embTy; bf-fillK)
import CaTTExp.Binder.BrepInitTPTrCylG β shape triBF lawEtaLF triFF lawBetaLF uY as G
import CaTTExp.Binder.Cyl IC.𝕊c K₁ as CI

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt
  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} p = p
  ∧I : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧I {true} _ q = q

module _ (atom : Former → Nat → I.Ctx → I.Sub → Bool)
  (a-gd-op : ∀ b y Δ σ d ts → T (atom b y Δ σ) → T (G.Gen.gdSub atom ts) →
             T (G.Gen.gdTm atom (I.opTm d ts (I.bnd b y Δ σ))))
  where

  open G.Gen atom using (gdTy; gdTm; gdSub)
  open G.Gen.Closure atom a-gd-op using (gd-opTy; gd-opTm; gd-[]tm)

  gd-junk : T (gdTm CI.junk)
  gd-junk = tt

  gd-sph : ∀ C → T (gdTy C) → T (gdSub (CI.sphSub C))
  gd-sph I.⋆           _ = tt
  gd-sph (I.arr C s t) p = ∧I (∧I (gd-sph C (∧-l p)) (∧-l (∧-r {gdTy C} p))) (∧-r {gdTm s} (∧-r {gdTy C} p))

  gd-baseAt : ∀ k A → T (gdTy A) → T (gdTy (CI.baseAt k A))
  gd-baseAt k I.⋆ _ = tt
  gd-baseAt k (I.arr A s u) p with k ==ℕ suc (I.dim A)
  ... | true  = p
  ... | false = gd-baseAt k A (∧-l p)

  gd-tgtAt : ∀ k A → T (gdTy A) → T (gdTm (CI.tgtAt k A))
  gd-tgtAt k I.⋆ _ = tt
  gd-tgtAt k (I.arr A s u) p with k ==ℕ I.dim A
  ... | true  = ∧-r {gdTm s} (∧-r {gdTy A} p)
  ... | false = gd-tgtAt k A (∧-l p)

  gd-srcAt : ∀ k A → T (gdTy A) → T (gdTm (CI.srcAt k A))
  gd-srcAt k I.⋆ _ = tt
  gd-srcAt k (I.arr A s u) p with k ==ℕ I.dim A
  ... | true  = ∧-l (∧-r {gdTy A} p)
  ... | false = gd-srcAt k A (∧-l p)

  gd-rwI : ∀ k n c C z h b → T (gdTm c) → T (gdTy C) → T (gdTm z) → T (gdTm h) → T (gdTm (CI.rwI k n c C z h b))
  gd-rwI k n c C z h true  pc pC pz ph =
    ∧I (bf-embCtx (Dv.BK k (n ∸ suc k))) (∧I (bf-embTy (Dv.wK k (n ∸ suc k)))
       (∧I (∧I (∧I (gd-sph C pC) pc) pz) ph))
  gd-rwI k n c C z h false pc _ _ _ = pc

  gd-hL : ∀ k x C → T (gdTm x) → T (gdTy C) → T (gdTy (CI.hL k x C))
  gd-hL k x C px pC = ∧I (gd-baseAt k C pC) (∧I px (gd-srcAt k C pC))

  gd-σLp : ∀ k j h x C → T (gdTm h) → T (gdTm x) → T (gdTy C) → T (gdSub (CI.σLp k j h x C))
  gd-σLp k zero    h x C ph px pC = ∧I (∧I (gd-sph (CI.hL k x C) (gd-hL k x C px pC)) ph) (gd-tgtAt k C pC)
  gd-σLp k (suc j) h x I.⋆ _ _ _ = tt
  gd-σLp k (suc j) h x (I.arr C s t) ph px pC =
    ∧I (∧I (gd-σLp k j h x C ph px (∧-l pC)) (∧-l (∧-r {gdTy C} pC))) (∧-r {gdTm s} (∧-r {gdTy C} pC))

  gd-lwI : ∀ k n h x c C b → T (gdTm h) → T (gdTm x) → T (gdTm c) → T (gdTy C) → T (gdTm (CI.lwI k n h x c C b))
  gd-lwI k n h x c C true  ph px pc pC =
    ∧I (bf-embCtx (Dv.LK k (n ∸ suc k))) (∧I (bf-embTy (Dv.lK k (n ∸ suc k)))
       (∧I (gd-σLp k (n ∸ suc k) h x C ph px pC) pc))
  gd-lwI k n h x c C false _ _ pc _ = pc

  gd-if : ∀ c (X Y : I.Ty) → T (gdTy X) → T (gdTy Y) → T (gdTy (if c then X else Y))
  gd-if true  X Y p _ = p
  gd-if false X Y _ q = q

  module _ (D : CI.Datum) (gmm : T (gdSub (CI.mm D))) (gmp : T (gdSub (CI.mp D)))
           (gth : ∀ i → T (gdTm (CI.th D i))) where

    gd-liftOne : ∀ ρ a b c x → T (gdSub ρ) → T (gdTm a) → T (gdTm b) → T (gdTm c) →
                 T (gdSub (CI.liftOne ρ a b c x))
    gd-liftOne ρ a b c true  pρ pa pb pc = ∧I (∧I (∧I pρ pa) pb) pc
    gd-liftOne ρ a b c false pρ pa _ _   = ∧I pρ pa

    mutual
      gd-cyl : ∀ t → T (gdTm t) → T (gdTm (CI.cyl D t))
      gd-cyl (I.var _)       _ = tt
      gd-cyl (I.bvar e i)    _ with e ==ℕ 0
      ... | true  = gth i
      ... | false = tt
      gd-cyl (I.coh Q B γ)   p =
        gd-[]tm (CI.fillK Q B (CI.mask D γ)) (CI.liftS D γ) (bf-fillK Q B (CI.mask D γ))
                (gd-liftS γ (∧-r {bfTy B} (∧-r {bfCtx Q} p)))
      gd-cyl (I.cst _)       _ = tt
      gd-cyl (I.bnd _ _ _ _) _ = tt

      gd-liftS : ∀ γ → T (gdSub γ) → T (gdSub (CI.liftS D γ))
      gd-liftS I.⟨⟩       _ = tt
      gd-liftS (γ I.,ₛ t) p =
        gd-liftOne (CI.liftS D γ) (I.opTm 0 (CI.mm D) t) (I.opTm 0 (CI.mp D) t) (CI.cyl D t) (CI.touched D t)
          (gd-liftS γ (∧-l p)) (gd-opTm 0 (CI.mm D) t gmm (∧-r {gdSub γ} p))
          (gd-opTm 0 (CI.mp D) t gmp (∧-r {gdSub γ} p)) (gd-cyl t (∧-r {gdSub γ} p))

    mutual
      gd-P : ∀ k t A → T (gdTm t) → T (gdTy A) → T (gdTm (CI.P D k t A))
      gd-P zero    t A pt pA = gd-opTm 0 (CI.mm D) t gmm pt
      gd-P (suc k) t A pt pA =
        gd-rwI k (I.dim A) (CI.P D k t A) (CI.TP D k A) (CI.L D k (CI.tgtAt k A) (CI.baseAt k A))
          (CI.cyl D (CI.tgtAt k A)) (CI.touched D (CI.tgtAt k A))
          (gd-P k t A pt pA) (gd-TP k A pA)
          (gd-L k (CI.tgtAt k A) (CI.baseAt k A) (gd-tgtAt k A pA) (gd-baseAt k A pA))
          (gd-cyl (CI.tgtAt k A) (gd-tgtAt k A pA))

      gd-TP : ∀ k A → T (gdTy A) → T (gdTy (CI.TP D k A))
      gd-TP zero    A pA = gd-opTy 0 (CI.mm D) A gmm pA
      gd-TP (suc k) I.⋆ _ = tt
      gd-TP (suc k) (I.arr A s u) p =
        gd-if (k ==ℕ I.dim A) _ _
          (∧I (gd-TP k A (∧-l p)) (∧I (gd-P k s A (∧-l (∧-r {gdTy A} p)) (∧-l p))
                                      (gd-L k u A (∧-r {gdTm s} (∧-r {gdTy A} p)) (∧-l p))))
          (∧I (gd-TP (suc k) A (∧-l p)) (∧I (gd-P (suc k) s A (∧-l (∧-r {gdTy A} p)) (∧-l p))
                                            (gd-P (suc k) u A (∧-r {gdTm s} (∧-r {gdTy A} p)) (∧-l p))))

      gd-L : ∀ k t A → T (gdTm t) → T (gdTy A) → T (gdTm (CI.L D k t A))
      gd-L zero    t A pt pA = gd-opTm 0 (CI.mp D) t gmp pt
      gd-L (suc k) t A pt pA =
        gd-lwI k (I.dim A) (CI.cyl D (CI.srcAt k A)) (CI.P D k (CI.srcAt k A) (CI.baseAt k A))
          (CI.L D k t A) (CI.TL D k A) (CI.touched D (CI.srcAt k A))
          (gd-cyl (CI.srcAt k A) (gd-srcAt k A pA))
          (gd-P k (CI.srcAt k A) (CI.baseAt k A) (gd-srcAt k A pA) (gd-baseAt k A pA))
          (gd-L k t A pt pA) (gd-TL k A pA)

      gd-TL : ∀ k A → T (gdTy A) → T (gdTy (CI.TL D k A))
      gd-TL zero    A pA = gd-opTy 0 (CI.mp D) A gmp pA
      gd-TL (suc k) I.⋆ _ = tt
      gd-TL (suc k) (I.arr A s u) p =
        gd-if (k ==ℕ I.dim A) _ _
          (∧I (gd-TP k A (∧-l p)) (∧I (gd-P k s A (∧-l (∧-r {gdTy A} p)) (∧-l p))
                                      (gd-L k u A (∧-r {gdTm s} (∧-r {gdTy A} p)) (∧-l p))))
          (∧I (gd-TL (suc k) A (∧-l p)) (∧I (gd-L (suc k) s A (∧-l (∧-r {gdTy A} p)) (∧-l p))
                                            (gd-L (suc k) u A (∧-r {gdTm s} (∧-r {gdTy A} p)) (∧-l p))))

    -- The output of a cylinder satisfies the predicate.
    gd-cylTy : ∀ t A → T (gdTm t) → T (gdTy A) → T (gdTy (CI.cylTy D t A))
    gd-cylTy t A pt pA = ∧I (gd-TP (I.dim A) A pA) (∧I (gd-P (I.dim A) t A pt pA) (gd-L (I.dim A) t A pt pA))
