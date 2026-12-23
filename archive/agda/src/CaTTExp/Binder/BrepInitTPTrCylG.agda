------------------------------------------------------------------------
-- S52(b4): `BrepInitTPTrCyl.tr-cylTy` for terms with binder
-- occurrences ("atoms").
--
-- INIT's uni_y type is a cylinder (over the modification datum) of a
-- type that is itself a cylinder output and so contains binder
-- occurrences: η and μ from the generic model, uni and uni_y from the
-- modification's components. `Gen` proves tr (cylTy D t A) ≡
-- cylTy (tr D) (tr t) (tr A) for t, A whose binder occurrences all
-- satisfy a predicate `atom`, given three facts about atoms: the BREP
-- cylinder of a translated atom is junk (as INIT's cylinder of a binder
-- occurrence is), translation preserves an atom's occurrences of bound
-- variables, and translation commutes with opening an atom. Coherence
-- contexts and types stay binder-free. `Op` (opening) needs only the
-- third fact, and `Occ` only the second. `Closure` proves the predicate
-- is closed under opening by atoms and under substituting atoms into
-- binder-free syntax; that a cylinder output satisfies it (needed to
-- iterate) is not proved here.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (Former; Base; module Construction)
open import CaTTExp.Binder.BrepCoh
open import CaTTExp.Naturality.DimOne using (K₁)
open import CaTTExp.Naturality.Raw using (Sel; ◇; _◂_; anyL)

module CaTTExp.Binder.BrepInitTPTrCylG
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
  using (cbase; tr-[]tm; pickOr-tr)
open import CaTTExp.Binder.BrepInitTPTrCyl β shape triBF lawEtaLF triFF lawBetaLF uY
  using (module IC; 𝕊B; trD; tr-cylTy; baseAt-tr; tgtAt-tr; srcAt-tr; rwI-tr; lwI-tr; rwI-≡; lwI-≡;
         arr-≡; if-tr; fillK-tr; bf-fillK)

import CaTTExp.Binder.Cyl IC.𝕊c K₁ as CI
import CaTTExp.Binder.Cyl 𝕊B K₁ as CB

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} _ = tt
  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} p = p
  ∧I : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧I {true} _ q = q

module Gen (atom : Former → Nat → I.Ctx → I.Sub → Bool) where

  -- Syntax whose binder occurrences are atoms (coherence contexts and
  -- types binder-free).
  mutual
    gdTy : I.Ty → Bool
    gdTy I.⋆           = true
    gdTy (I.arr A t u) = gdTy A ∧ gdTm t ∧ gdTm u

    gdTm : I.Tm → Bool
    gdTm (I.var _)       = true
    gdTm (I.bvar _ _)    = true
    gdTm (I.coh Γ A σ)   = bfCtx Γ ∧ bfTy A ∧ gdSub σ
    gdTm (I.cst _)       = true
    gdTm (I.bnd b y Δ σ) = atom b y Δ σ

    gdSub : I.Sub → Bool
    gdSub I.⟨⟩       = true
    gdSub (σ I.,ₛ t) = gdSub σ ∧ gdTm t

  -- Translation preserves bound-variable occurrences.
  module Occ
    (a-occ : ∀ b y Δ σ d → T (atom b y Δ σ) → CB.occTm d (trTm (I.bnd b y Δ σ)) ≡ CI.occTm d (I.bnd b y Δ σ))
    where

    mutual
      occ-tyG : ∀ d A → T (gdTy A) → CB.occTy d (trTy A) ≡ CI.occTy d A
      occ-tyG d I.⋆           _ = refl
      occ-tyG d (I.arr A t u) p =
        cong₂ _++_ (occ-tyG d A (∧-l p))
          (cong₂ _++_ (occ-tmG d t (∧-l (∧-r {gdTy A} p))) (occ-tmG d u (∧-r {gdTm t} (∧-r {gdTy A} p))))

      occ-tmG : ∀ d t → T (gdTm t) → CB.occTm d (trTm t) ≡ CI.occTm d t
      occ-tmG d (I.var _)       _ = refl
      occ-tmG d (I.bvar e j)    _ = refl
      occ-tmG d (I.coh Γ A σ)   p = occ-subG d σ (∧-r {bfTy A} (∧-r {bfCtx Γ} p))
      occ-tmG d (I.cst _)       _ = refl
      occ-tmG d (I.bnd b y Δ σ) p = a-occ b y Δ σ d p

      occ-subG : ∀ d σ → T (gdSub σ) → CB.occSub d (trSub σ) ≡ CI.occSub d σ
      occ-subG d I.⟨⟩       _ = refl
      occ-subG d (σ I.,ₛ t) p = cong₂ _++_ (occ-subG d σ (∧-l p)) (occ-tmG d t (∧-r {gdSub σ} p))

  -- Translation commutes with opening (needs only a-op; this is what
  -- opening uni_y's type uses, whose uni and uni_y atoms satisfy no
  -- cylinder fact).
  module Op
    (a-op  : ∀ b y Δ σ d ts → T (atom b y Δ σ) →
             trTm (I.opTm d ts (I.bnd b y Δ σ)) ≡ opTm d (trSub ts) (trTm (I.bnd b y Δ σ)))
    where

    mutual
      op-tyG : ∀ d ts A → T (gdTy A) → trTy (I.opTy d ts A) ≡ opTy d (trSub ts) (trTy A)
      op-tyG d ts I.⋆           _ = refl
      op-tyG d ts (I.arr A t u) p =
        arr-≡ (op-tyG d ts A (∧-l p)) (op-tmG d ts t (∧-l (∧-r {gdTy A} p)))
              (op-tmG d ts u (∧-r {gdTm t} (∧-r {gdTy A} p)))

      op-tmG : ∀ d ts t → T (gdTm t) → trTm (I.opTm d ts t) ≡ opTm d (trSub ts) (trTm t)
      op-tmG d ts (I.var _)       _ = refl
      op-tmG d ts (I.bvar e j)    _ with e ==ℕ d
      ... | true  = pickOr-tr ts j (I.bvar e j)
      ... | false = refl
      op-tmG d ts (I.coh Γ A σ)   p = cong (coh (trCtx Γ) (trTy A)) (op-subG d ts σ (∧-r {bfTy A} (∧-r {bfCtx Γ} p)))
      op-tmG d ts (I.cst _)       _ = refl
      op-tmG d ts (I.bnd b y Δ σ) p = a-op b y Δ σ d ts p

      op-subG : ∀ d ts σ → T (gdSub σ) → trSub (I.opSub d ts σ) ≡ opSub d (trSub ts) (trSub σ)
      op-subG d ts I.⟨⟩       _ = refl
      op-subG d ts (σ I.,ₛ t) p = cong₂ _,ₛ_ (op-subG d ts σ (∧-l p)) (op-tmG d ts t (∧-r {gdSub σ} p))

  module Atoms
    (a-cyl : ∀ b y Δ σ → T (atom b y Δ σ) → ∀ D′ → CB.cyl D′ (trTm (I.bnd b y Δ σ)) ≡ CB.junk)
    (a-occ : ∀ b y Δ σ d → T (atom b y Δ σ) → CB.occTm d (trTm (I.bnd b y Δ σ)) ≡ CI.occTm d (I.bnd b y Δ σ))
    (a-op  : ∀ b y Δ σ d ts → T (atom b y Δ σ) →
             trTm (I.opTm d ts (I.bnd b y Δ σ)) ≡ opTm d (trSub ts) (trTm (I.bnd b y Δ σ)))
    where

    open Occ a-occ
    open Op a-op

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

    module _ (D : CI.Datum) where
      private D′ = trD D

      touched-tr : ∀ t → T (gdTm t) → CB.touched D′ (trTm t) ≡ CI.touched D t
      touched-tr t p = cong (anyL (CI.sel D)) (occ-tmG 0 t p)

      mask-tr : ∀ γ → T (gdSub γ) → CB.mask D′ (trSub γ) ≡ CI.mask D γ
      mask-tr I.⟨⟩       _ = refl
      mask-tr (γ I.,ₛ t) p = cong₂ _◂_ (mask-tr γ (∧-l p)) (touched-tr t (∧-r {gdSub γ} p))

      liftOne-tr : ∀ ρ a b c x → trSub (CI.liftOne ρ a b c x) ≡ CB.liftOne (trSub ρ) (trTm a) (trTm b) (trTm c) x
      liftOne-tr ρ a b c true  = refl
      liftOne-tr ρ a b c false = refl

      mutual
        cyl-tr : ∀ t → T (gdTm t) → trTm (CI.cyl D t) ≡ CB.cyl D′ (trTm t)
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
        cyl-tr (I.bnd b y Δ σ) p = sym (a-cyl b y Δ σ p D′)

        liftS-tr : ∀ γ → T (gdSub γ) → trSub (CI.liftS D γ) ≡ CB.liftS D′ (trSub γ)
        liftS-tr I.⟨⟩       _ = refl
        liftS-tr (γ I.,ₛ t) p
          rewrite liftOne-tr (CI.liftS D γ) (I.opTm 0 (CI.mm D) t) (I.opTm 0 (CI.mp D) t) (CI.cyl D t) (CI.touched D t)
                | liftS-tr γ (∧-l p) | op-tmG 0 (CI.mm D) t (∧-r {gdSub γ} p) | op-tmG 0 (CI.mp D) t (∧-r {gdSub γ} p)
                | cyl-tr t (∧-r {gdSub γ} p) | touched-tr t (∧-r {gdSub γ} p) = refl

      mutual
        P-tr : ∀ k t A → T (gdTm t) → T (gdTy A) → trTm (CI.P D k t A) ≡ CB.P D′ k (trTm t) (trTy A)
        P-tr zero    t A pt pA = op-tmG 0 (CI.mm D) t pt
        P-tr (suc k) t A pt pA =
          trans (rwI-tr k (I.dim A) (CI.P D k t A) (CI.TP D k A) (CI.L D k (CI.tgtAt k A) (CI.baseAt k A))
                        (CI.cyl D (CI.tgtAt k A)) (CI.touched D (CI.tgtAt k A)))
                (rwI-≡ k (sym (dim-tr A)) (P-tr k t A pt pA) (TP-tr k A pA)
                  (trans (L-tr k (CI.tgtAt k A) (CI.baseAt k A) (gd-tgtAt k A pA) (gd-baseAt k A pA))
                         (cong₂ (CB.L D′ k) (tgtAt-tr k A) (baseAt-tr k A)))
                  (trans (cyl-tr (CI.tgtAt k A) (gd-tgtAt k A pA)) (cong (CB.cyl D′) (tgtAt-tr k A)))
                  (trans (sym (touched-tr (CI.tgtAt k A) (gd-tgtAt k A pA))) (cong (CB.touched D′) (tgtAt-tr k A))))

        TP-tr : ∀ k A → T (gdTy A) → trTy (CI.TP D k A) ≡ CB.TP D′ k (trTy A)
        TP-tr zero    A pA = op-tyG 0 (CI.mm D) A pA
        TP-tr (suc k) I.⋆ _ = refl
        TP-tr (suc k) (I.arr A s u) p =
          trans (if-tr (k ==ℕ I.dim A) _ _)
          (trans (cong₂ (if_then_else_ (k ==ℕ I.dim A))
                   (arr-≡ (TP-tr k A (∧-l p)) (P-tr k s A (∧-l (∧-r {gdTy A} p)) (∧-l p))
                          (L-tr k u A (∧-r {gdTm s} (∧-r {gdTy A} p)) (∧-l p)))
                   (arr-≡ (TP-tr (suc k) A (∧-l p)) (P-tr (suc k) s A (∧-l (∧-r {gdTy A} p)) (∧-l p))
                          (P-tr (suc k) u A (∧-r {gdTm s} (∧-r {gdTy A} p)) (∧-l p))))
                 (cong (λ c → if c then arr (CB.TP D′ k (trTy A)) (CB.P D′ k (trTm s) (trTy A)) (CB.L D′ k (trTm u) (trTy A))
                                      else arr (CB.TP D′ (suc k) (trTy A)) (CB.P D′ (suc k) (trTm s) (trTy A)) (CB.P D′ (suc k) (trTm u) (trTy A)))
                       (cong (k ==ℕ_) (sym (dim-tr A)))))

        L-tr : ∀ k t A → T (gdTm t) → T (gdTy A) → trTm (CI.L D k t A) ≡ CB.L D′ k (trTm t) (trTy A)
        L-tr zero    t A pt pA = op-tmG 0 (CI.mp D) t pt
        L-tr (suc k) t A pt pA =
          trans (lwI-tr k (I.dim A) (CI.cyl D (CI.srcAt k A)) (CI.P D k (CI.srcAt k A) (CI.baseAt k A))
                        (CI.L D k t A) (CI.TL D k A) (CI.touched D (CI.srcAt k A)))
                (lwI-≡ k (sym (dim-tr A))
                  (trans (cyl-tr (CI.srcAt k A) (gd-srcAt k A pA)) (cong (CB.cyl D′) (srcAt-tr k A)))
                  (trans (P-tr k (CI.srcAt k A) (CI.baseAt k A) (gd-srcAt k A pA) (gd-baseAt k A pA))
                         (cong₂ (CB.P D′ k) (srcAt-tr k A) (baseAt-tr k A)))
                  (L-tr k t A pt pA) (TL-tr k A pA)
                  (trans (sym (touched-tr (CI.srcAt k A) (gd-srcAt k A pA))) (cong (CB.touched D′) (srcAt-tr k A))))

        TL-tr : ∀ k A → T (gdTy A) → trTy (CI.TL D k A) ≡ CB.TL D′ k (trTy A)
        TL-tr zero    A pA = op-tyG 0 (CI.mp D) A pA
        TL-tr (suc k) I.⋆ _ = refl
        TL-tr (suc k) (I.arr A s u) p =
          trans (if-tr (k ==ℕ I.dim A) _ _)
          (trans (cong₂ (if_then_else_ (k ==ℕ I.dim A))
                   (arr-≡ (TP-tr k A (∧-l p)) (P-tr k s A (∧-l (∧-r {gdTy A} p)) (∧-l p))
                          (L-tr k u A (∧-r {gdTm s} (∧-r {gdTy A} p)) (∧-l p)))
                   (arr-≡ (TL-tr (suc k) A (∧-l p)) (L-tr (suc k) s A (∧-l (∧-r {gdTy A} p)) (∧-l p))
                          (L-tr (suc k) u A (∧-r {gdTm s} (∧-r {gdTy A} p)) (∧-l p))))
                 (cong (λ c → if c then arr (CB.TP D′ k (trTy A)) (CB.P D′ k (trTm s) (trTy A)) (CB.L D′ k (trTm u) (trTy A))
                                      else arr (CB.TL D′ (suc k) (trTy A)) (CB.L D′ (suc k) (trTm s) (trTy A)) (CB.L D′ (suc k) (trTm u) (trTy A)))
                       (cong (k ==ℕ_) (sym (dim-tr A)))))

      -- The main lemma, with atoms.
      tr-cylTyG : ∀ t A → T (gdTm t) → T (gdTy A) → trTy (CI.cylTy D t A) ≡ CB.cylTy D′ (trTm t) (trTy A)
      tr-cylTyG t A pt pA =
        trans (arr-≡ (TP-tr (I.dim A) A pA) (P-tr (I.dim A) t A pt pA) (L-tr (I.dim A) t A pt pA))
              (cong (λ n → arr (CB.TP D′ n (trTy A)) (CB.P D′ n (trTm t) (trTy A)) (CB.L D′ n (trTm t) (trTy A)))
                    (sym (dim-tr A)))

  ----------------------------------------------------------------------
  -- Closure of the predicate under opening by atoms (given that opening
  -- an atom by atoms gives an atom), lookup, and substituting atoms into
  -- binder-free syntax.

  module Closure
    (a-gd-op : ∀ b y Δ σ d ts → T (atom b y Δ σ) → T (gdSub ts) → T (gdTm (I.opTm d ts (I.bnd b y Δ σ))))
    where

    gd-pick : ∀ ts j d → T (gdSub ts) → T (gdTm d) → T (gdTm (I.pickOr ts j d))
    gd-pick I.⟨⟩        j d _ q = q
    gd-pick (ts I.,ₛ t) j d p q with j ==ℕ I.lenₛ ts
    ... | true  = ∧-r {gdSub ts} p
    ... | false = gd-pick ts j d (∧-l p) q

    mutual
      gd-opTy : ∀ d ts A → T (gdSub ts) → T (gdTy A) → T (gdTy (I.opTy d ts A))
      gd-opTy d ts I.⋆           _ _ = tt
      gd-opTy d ts (I.arr A t u) q p =
        ∧I (gd-opTy d ts A q (∧-l p)) (∧I (gd-opTm d ts t q (∧-l (∧-r {gdTy A} p))) (gd-opTm d ts u q (∧-r {gdTm t} (∧-r {gdTy A} p))))

      gd-opTm : ∀ d ts t → T (gdSub ts) → T (gdTm t) → T (gdTm (I.opTm d ts t))
      gd-opTm d ts (I.var _)       _ _ = tt
      gd-opTm d ts (I.bvar e j)    q _ with e ==ℕ d
      ... | true  = gd-pick ts j (I.bvar e j) q tt
      ... | false = tt
      gd-opTm d ts (I.coh Γ A σ)   q p = ∧I {bfCtx Γ} (∧-l {bfCtx Γ} p) (∧I {bfTy A} (∧-l {bfTy A} (∧-r {bfCtx Γ} p)) (gd-opSub d ts σ q (∧-r {bfTy A} (∧-r {bfCtx Γ} p))))
      gd-opTm d ts (I.cst _)       _ _ = tt
      gd-opTm d ts (I.bnd b y Δ σ) q p = a-gd-op b y Δ σ d ts p q

      gd-opSub : ∀ d ts σ → T (gdSub ts) → T (gdSub σ) → T (gdSub (I.opSub d ts σ))
      gd-opSub d ts I.⟨⟩       _ _ = tt
      gd-opSub d ts (σ I.,ₛ t) q p = ∧I (gd-opSub d ts σ q (∧-l p)) (gd-opTm d ts t q (∧-r {gdSub σ} p))

    gd-lookup : ∀ σ i → T (gdSub σ) → T (gdTm (I.lookupₛ σ i))
    gd-lookup I.⟨⟩       i _ = tt
    gd-lookup (σ I.,ₛ t) i p with i ==ℕ I.lenₛ σ
    ... | true  = ∧-r {gdSub σ} p
    ... | false = gd-lookup σ i (∧-l p)

    -- Substituting atoms into binder-free syntax.
    mutual
      gd-[]ty : ∀ A σ → T (bfTy A) → T (gdSub σ) → T (gdTy (A I.[ σ ]ty))
      gd-[]ty I.⋆           σ _ _ = tt
      gd-[]ty (I.arr A t u) σ p q =
        ∧I (gd-[]ty A σ (∧-l p) q) (∧I (gd-[]tm t σ (∧-l (∧-r {bfTy A} p)) q) (gd-[]tm u σ (∧-r {bfTm t} (∧-r {bfTy A} p)) q))

      gd-[]tm : ∀ t σ → T (bfTm t) → T (gdSub σ) → T (gdTm (t I.[ σ ]tm))
      gd-[]tm (I.var i)       σ _ q = gd-lookup σ i q
      gd-[]tm (I.bvar _ _)    σ _ _ = tt
      gd-[]tm (I.coh Γ A τ)   σ p q = ∧I {bfCtx Γ} (∧-l {bfCtx Γ} p) (∧I {bfTy A} (∧-l {bfTy A} (∧-r {bfCtx Γ} p)) (gd-∘ τ σ (∧-r {bfTy A} (∧-r {bfCtx Γ} p)) q))
      gd-[]tm (I.cst _)       σ _ _ = tt
      gd-[]tm (I.bnd _ _ _ _) σ () _

      gd-∘ : ∀ τ σ → T (bfSub τ) → T (gdSub σ) → T (gdSub (τ I.∘ σ))
      gd-∘ I.⟨⟩       σ _ _ = tt
      gd-∘ (τ I.,ₛ t) σ p q = ∧I (gd-∘ τ σ (∧-l p) q) (gd-[]tm t σ (∧-r {bfSub τ} p) q)
