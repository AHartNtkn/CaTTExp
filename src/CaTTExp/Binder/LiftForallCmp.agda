------------------------------------------------------------------------
-- The ∀-comparison and the Λ-clause, for any two closures of one open
-- ∀ at Φ = pt (ledger S79 (c′); notes/catt-aesthetic-audit.md §3.5,
-- §3.7). A construction, not a theorem: the module builds closed BREP
-- terms from its inputs, and the examples
-- (CaTTExp.Binder.LiftForallCmpExamples) check by `refl`, with the
-- certified checker of `liftSig`, that they have the intended types.
--
-- Inputs: an open context Γ and two closed ∀-occurrences T₁, T₂ over
-- (closeCtx Γ) with the same unclose ∀Δ.X_j (Φ = pt). Everything is
-- built over the parameter context P := Γ (all of it, arguments the
-- variables), so both closures can be named as declared targets.
-- Δ's entries are lifted over P once (`liftTel₀`), which gives the
-- generic model that every Λ here abstracts over.
--
--  * φ := Λ_{T₂}(π^{T₁}) : T₁ → T₂ and ψ := Λ_{T₁}(π^{T₂}) : T₂ → T₁;
--    their β and β⁻ (`βOfᵢ`, `βOfIᵢ` inside an index; checked only at
--    the generic model, as parts of the cells; the top-level `βOf`,
--    `βOfI` are provided but not checked);
--  * the four cells φ;ψ ⇒ id, id ⇒ φ;ψ, ψ;φ ⇒ id, id ⇒ ψ;φ, each
--    η⁻ ∗ Λ(α) ∗ η as in CaTTExp.Binder.LiftCompositeExamples, whose
--    construction this generalises from one telescope to any;
--  * the Λ-clause: for closed g₁ : W → T₁ and g₂ : W → T₂ with the same
--    unclose (two closures of one Λ, possibly with different targets),
--    θ : g₁ ; φ ⇒ g₂, as  η⁻_{g₁;φ} ∗ Λ_{T₂}(α)  with α over the generic
--    model, (g₁;φ);π² ⇒ g₁;(φ;π²) ⇒ g₁;π¹ ⇒ b₁ (associator, g₁ ◃ β_φ,
--    β_{g₁}); the Λ on α declares g₂ as its target. This is the cell
--    over φ that CaTTExp.Binder.LiftNestedRepair builds by hand. Only
--    exercised with W a variable (W an occurrence, `occW`, is untested).
--
-- Scope (what the construction assumes and does not check itself):
--  * Δ's entries are read from T₁; the generic model is typed by
--    Δ lifted over Γ, and the legs and β's of T₁, T₂, g₁ are applied
--    to it. So the construction is accepted only when the closures of
--    Δ's entry types agree with that lift, in particular when Δ is
--    binder-free. A telescope with a nested binder closed differently
--    in T₁ and T₂ needs the comparison of the model itself first (the
--    recursive case of (c′), not built).
--  * The Λ-clause needs g₁'s body at the generic model to unclose to
--    g₂'s (true when g₁, g₂ are closures of one Λ); g₁ must have no
--    declared targets (its β reuses its index).
--  * Φ = pt only (β, η at a general Θ are S52(b2′)).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep
import CaTTExp.Binder.BrepExamples as BE
import CaTTExp.Naturality.DimOne as D1
open import CaTTExp.Binder.LiftExamples using (module O; module C)

module CaTTExp.Binder.LiftForallCmp where

import CaTTExp.Binder.Lift as Lift
open Lift BE.𝕊 using (liftSig; uTm; fromMaybe; liftTel₀; refsP)
open import CaTTExp.Binder.LiftClose BE.𝕊 using (closeCtx; asIdx; vars)

module Cmp (Γ : O.Ctx) (T₁ T₂ : C.Tm) where
  open C
  import CaTTExp.Binder.Cyl liftSig D1.K₁ as Cy

  n : Nat
  n = O.len Γ

  Γᶜ Pᶜ : Ctx
  Γᶜ = closeCtx Γ
  Pᶜ = asIdx n Γᶜ

  -- References to P's entries inside an index.
  Pn : Sub
  Pn = refsP 0 n

  iTm : Tm → Tm
  iTm t = t [ Pn ]tm

  iTy : Ty → Ty
  iTy A = A [ Pn ]ty

  tg : Ty → Tm → Ty
  tg A t = arr A t t

  ----------------------------------------------------------------------
  -- Reading closed occurrences.

  idxOf : Tm → Ctx
  idxOf (bnd _ _ Δ _) = Δ
  idxOf _             = ε

  argsOf : Tm → Sub
  argsOf (bnd _ _ _ ts) = ts
  argsOf _              = ⟨⟩

  pOf : Tm → Nat
  pOf (bnd (_ , p , _) _ _ _) = p
  pOf _                       = 0

  mOf : Tm → Nat
  mOf (bnd (_ , _ , m) _ _ _) = m
  mOf _                       = 0

  isOcc : Tm → Bool
  isOcc (bnd _ _ _ _) = true
  isOcc _             = false

  -- The open telescope Δ of T₁, the model length, the result sort.
  Δo : O.Ctx
  Δo = telOf (uTm T₁)
    where
    telOf : O.Tm → O.Ctx
    telOf (O.bnd _ _ Δ _) = Δ
    telOf _               = O.ε

  k : Nat
  k = O.len Δo ∸ 1

  sortOf : O.Ctx → Nat
  sortOf (_ O.▸[ _ ] O.arr _ (O.bvar _ j) _) = j
  sortOf _                                   = 0

  j : Nat
  j = sortOf Δo

  -- Δ lifted over P, own entries from n; shifted to start at q.
  ΔL : Ctx
  ΔL = fromMaybe ε (liftTel₀ n Pᶜ Δo)

  mutual
    upTy : Nat → Ty → Ty
    upTy m ⋆           = ⋆
    upTy m (arr A t u) = arr (upTy m A) (upTm m t) (upTm m u)

    -- Entries ≥ n of the index (depth 0) move up by m; nested closed
    -- indices mention nothing outside, so only arguments are shifted.
    upTm : Nat → Tm → Tm
    upTm m (var i)       = var i
    upTm m (bvar d i)    = if (d ==ℕ 0) ∧ not (i <ℕ n) then bvar d (i + m) else bvar d i
    upTm m (coh Θ A σ)   = coh Θ A (upSub m σ)
    upTm m (cst c)       = cst c
    upTm m (bnd b y Δ σ) = bnd b y Δ (upSub m σ)

    upSub : Nat → Sub → Sub
    upSub m ⟨⟩       = ⟨⟩
    upSub m (σ ,ₛ t) = upSub m σ ,ₛ upTm m t

    upTel : Nat → Ctx → Ctx
    upTel m ε             = ε
    upTel m (Δ ▸[ ms ] A) = upTel m Δ ▸[ ms ] upTy m A

  TΔ : Nat → Ctx
  TΔ q = upTel (q ∸ n) ΔL

  -- The generic model (entries q … q + k - 1) and its result sort.
  mdl : Nat → Sub
  mdl q = go k
    where
    go : Nat → Sub
    go zero    = ⟨⟩
    go (suc i) = go i ,ₛ bvar 0 (q + i)

  Xs : Nat → Tm
  Xs q = bvar 0 (q + j)

  -- The leg of a closed ∀ T at a model, inside an index over P.
  leg : Tm → Sub → Tm
  leg T σ = bnd (brep kLeg pt , pOf T , 0) 0 (idxOf T) ((argsOf T ∘ Pn) ++ₛ σ)

  ----------------------------------------------------------------------
  -- Formers over P with declared targets.

  lenL : List Tm → Nat
  lenL []       = 0
  lenL (_ ∷ ts) = suc (lenL ts)

  tgtsE : List Tm → Ctx
  tgtsE = go ε
    where
    go : Ctx → List Tm → Ctx
    go Δ []       = Δ
    go Δ (t ∷ ts) = go (Δ ▸ tg (iTy (fromMaybe ⋆ (tyOf Γᶜ t))) (iTm t)) ts

  occ occI : Kind → List Tm → (Nat → Ctx) → Sub → Tm
  occ  b ts body args = bnd (brep b pt , n , lenL ts) 0 (Pᶜ ⧺ tgtsE ts ⧺ body (n + lenL ts)) (vars n ++ₛ args)
  occI b ts body args = bnd (brep b pt , n , lenL ts) 0 (Pᶜ ⧺ tgtsE ts ⧺ body (n + lenL ts)) (Pn ++ₛ args)

  -- Λ_T(π^S) : S → T (weight S, target T), its β and β⁻ at a model.
  -- β's output occurrences: the weight (twice), the ∀, Λ, the leg of
  -- the ∀, the leg of the weight; β⁻ puts the last one second.
  lamTel : Tm → Nat → Ctx
  lamTel S q = TΔ q ▸ tg ⋆ (iTm S) ▸ tg (arr ⋆ (iTm S) (Xs q)) (leg S (mdl q))

  lamOf : Tm → Tm → Tm
  lamOf S T = occ kLam (S ∷ T ∷ []) (lamTel S) ⟨⟩

  βOf βOfI βOfᵢ βOfIᵢ : Tm → Tm → Sub → Tm
  βOf   S T σ = occ  kBeta  (S ∷ S ∷ T ∷ lamOf S T ∷ T ∷ S ∷ []) (lamTel S) σ
  βOfI  S T σ = occ  kBetaI (S ∷ S ∷ S ∷ T ∷ lamOf S T ∷ T ∷ []) (lamTel S) σ
  βOfᵢ  S T σ = occI kBeta  (S ∷ S ∷ T ∷ lamOf S T ∷ T ∷ S ∷ []) (lamTel S) σ
  βOfIᵢ S T σ = occI kBetaI (S ∷ S ∷ S ∷ T ∷ lamOf S T ∷ T ∷ []) (lamTel S) σ

  φ ψ : Tm
  φ = lamOf T₁ T₂
  ψ = lamOf T₂ T₁

  ----------------------------------------------------------------------
  -- Coherences.

  cmpC : Tm → Ty → Tm → Tm → Tm
  cmpC f Cc z g = Cy.rwT 0 0 f Cc z g

  vc : Tm → Ty → Tm → Tm → Tm
  vc c Cc z h = Cy.rwT 1 0 c Cc z h

  lwh : Tm → Tm → Tm → Ty → Tm
  lwh h x c Cc = Cy.lwT 0 1 h x c Cc

  Ps3 Ps1 : Ctx
  Ps3 = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3) ▸ ⋆ ▸ arr ⋆ (var 3) (var 5)
  Ps1 = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)

  aL aR idf : Tm
  aL  = cmpC (cmpC (var 2) (arr ⋆ (var 0) (var 1)) (var 3) (var 4)) (arr ⋆ (var 0) (var 3)) (var 5) (var 6)
  aR  = cmpC (var 2) (arr ⋆ (var 0) (var 1)) (var 5) (cmpC (var 4) (arr ⋆ (var 1) (var 3)) (var 5) (var 6))
  idf = cmpC (coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ var 0)) (arr ⋆ (var 0) (var 0)) (var 1) (var 2)

  assoc assocI : Sub → Tm
  assoc  σ = coh Ps3 (arr (arr ⋆ (var 0) (var 5)) aL aR) σ
  assocI σ = coh Ps3 (arr (arr ⋆ (var 0) (var 5)) aR aL) σ

  lu luI : Tm → Tm → Tm → Tm
  lu  x y h = coh Ps1 (arr (arr ⋆ (var 0) (var 1)) idf (var 2)) (⟨⟩ ,ₛ x ,ₛ y ,ₛ h)
  luI x y h = coh Ps1 (arr (arr ⋆ (var 0) (var 1)) (var 2) idf) (⟨⟩ ,ₛ x ,ₛ y ,ₛ h)

  ----------------------------------------------------------------------
  -- The comparison h ; k ≅ id_W for W, V ∈ {T₁, T₂}, h := Λ_V(π^W),
  -- k := Λ_W(π^V) (LiftCompositeExamples' OnSide, for any Δ).

  module OnSide (Wc Vc : Tm) where
    hc kc : Tm
    hc = lamOf Wc Vc
    kc = lamOf Vc Wc

    WV WW : Ty
    WV = arr ⋆ Wc Vc
    WW = arr ⋆ Wc Wc

    hk idW : Tm
    hk  = cmpC hc WV Wc kc
    idW = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ Wc)

    module Bq (q : Nat) where
      Wi Vi hi ki x πW πV s0 s1 s2 s4 : Tm
      Wi = iTm Wc
      Vi = iTm Vc
      hi = iTm hc
      ki = iTm kc
      x  = Xs q
      πW = leg Wc (mdl q)
      πV = leg Vc (mdl q)
      s0 = cmpC (iTm hk) (arr ⋆ Wi Wi) x πW
      s1 = cmpC hi (arr ⋆ Wi Vi) x (cmpC ki (arr ⋆ Vi Wi) x πW)
      s2 = cmpC hi (arr ⋆ Wi Vi) x πV
      s4 = cmpC (iTm idW) (arr ⋆ Wi Wi) x πW

      NX : Ty
      NX = arr ⋆ Wi x

      α αI : Tm
      α =
        let b1   = assoc (⟨⟩ ,ₛ Wi ,ₛ Vi ,ₛ hi ,ₛ Wi ,ₛ ki ,ₛ x ,ₛ πW)
            b2   = lwh hi Wi (βOfᵢ Vc Wc (mdl q)) (arr (arr ⋆ Vi x) (cmpC ki (arr ⋆ Vi Wi) x πW) πV)
            c12  = vc b1 (arr NX s0 s1) s2 b2
            c123 = vc c12 (arr NX s0 s2) πW (βOfᵢ Wc Vc (mdl q))
        in vc c123 (arr NX s0 πW) s4 (luI Wi x πW)
      αI =
        let b3   = lwh hi Wi (βOfIᵢ Vc Wc (mdl q)) (arr (arr ⋆ Vi x) πV (cmpC ki (arr ⋆ Vi Wi) x πW))
            b4   = assocI (⟨⟩ ,ₛ Wi ,ₛ Vi ,ₛ hi ,ₛ Wi ,ₛ ki ,ₛ x ,ₛ πW)
            c12  = vc (lu Wi x πW) (arr NX s4 πW) s2 (βOfIᵢ Wc Vc (mdl q))
            c123 = vc c12 (arr NX s4 s2) s1 b3
        in vc c123 (arr NX s4 s1) s0 b4

    lamBody : (Nat → Ty) → (Nat → Tm) → Nat → Ctx
    lamBody A t q = TΔ q ▸ tg ⋆ (Bq.Wi q) ▸ tg (A q) (t q)

    L0 L4 lamα lamαI : Tm
    L0    = occ kLam (Wc ∷ Wc ∷ []) (lamBody Bq.NX Bq.s0) ⟨⟩
    L4    = occ kLam (Wc ∷ Wc ∷ []) (lamBody Bq.NX Bq.s4) ⟨⟩
    lamα  = occ kLam (Wc ∷ Wc ∷ L0 ∷ L4 ∷ []) (lamBody (λ q → arr (Bq.NX q) (Bq.s0 q) (Bq.s4 q)) Bq.α) ⟨⟩
    lamαI = occ kLam (Wc ∷ Wc ∷ L4 ∷ L0 ∷ []) (lamBody (λ q → arr (Bq.NX q) (Bq.s4 q) (Bq.s0 q)) Bq.αI) ⟨⟩

    etaBody : Tm → Nat → Ctx
    etaBody t q = TΔ q ▸ tg ⋆ (Bq.Wi q) ▸ tg (arr ⋆ (Bq.Wi q) (Bq.Wi q)) (iTm t)

    hkOccs : List Tm
    hkOccs = Wc ∷ Vc ∷ hc ∷ Wc ∷ kc ∷ []

    ηIhk ηhk ηIid ηid : Tm
    ηIhk = occ kEtaI (Wc ∷ Wc ∷ (hkOccs ++ (L0 ∷ []))) (etaBody hk) ⟨⟩
    ηhk  = occ kEta  (Wc ∷ Wc ∷ L0 ∷ hkOccs) (etaBody hk) ⟨⟩
    ηIid = occ kEtaI (Wc ∷ Wc ∷ Wc ∷ L4 ∷ []) (etaBody idW) ⟨⟩
    ηid  = occ kEta  (Wc ∷ Wc ∷ L4 ∷ Wc ∷ []) (etaBody idW) ⟨⟩

    -- h ; k ⇒ id_W and id_W ⇒ h ; k.
    cmp cmpI : Tm
    cmp  = vc (vc ηIhk (arr WW hk L0) L4 lamα) (arr WW hk L4) idW ηid
    cmpI = vc (vc ηIid (arr WW idW L4) L0 lamαI) (arr WW idW L0) hk ηhk

  module S12 = OnSide T₁ T₂
  module S21 = OnSide T₂ T₁

  ----------------------------------------------------------------------
  -- The Λ-clause: θ : g₁ ; φ ⇒ g₂ for g₁ : W → T₁, g₂ : W → T₂.

  module LamClause (W g₁ g₂ : Tm) where
    occW : List Tm
    occW = if isOcc W then W ∷ [] else []

    -- β_{g₁} at the generic model, at top level over Γ ⧺ (Δ opened),
    -- to read its target; then moved into an index at q.
    Γm : O.Ctx
    Γm = Γ O.⧺ O.openTel n Δo

    βg₁top : Tm
    βg₁top = bnd (brep kBeta pt , pOf g₁ , 0) 0 (idxOf g₁) (argsOf g₁ ++ₛ fresh n k)

    b₁top : Tm
    b₁top = tgtOf (fromMaybe ⋆ (tyOf (closeCtx Γm) βg₁top))
      where
      tgtOf : Ty → Tm
      tgtOf (arr _ _ t) = t
      tgtOf ⋆           = var 0

    absSub : Nat → Sub
    absSub q = Pn ++ₛ go (O.len Δo)
      where
      go : Nat → Sub
      go zero    = ⟨⟩
      go (suc i) = go i ,ₛ bvar 0 (q + i)

    hc : Tm
    hc = cmpC g₁ (arr ⋆ W T₁) T₂ φ

    module Bq (q : Nat) where
      Wi x T₁i T₂i g₁i φi π¹ π² h s0 s1 s2 s3 : Tm
      Wi  = iTm W
      x   = Xs q
      T₁i = iTm T₁
      T₂i = iTm T₂
      g₁i = iTm g₁
      φi  = iTm φ
      π¹  = leg T₁ (mdl q)
      π²  = leg T₂ (mdl q)
      h   = cmpC g₁i (arr ⋆ Wi T₁i) T₂i φi
      s0  = cmpC h (arr ⋆ Wi T₂i) x π²
      s1  = cmpC g₁i (arr ⋆ Wi T₁i) x (cmpC φi (arr ⋆ T₁i T₂i) x π²)
      s2  = cmpC g₁i (arr ⋆ Wi T₁i) x π¹
      s3  = b₁top [ absSub q ]tm

      NX : Ty
      NX = arr ⋆ Wi x

      α : Tm
      α =
        let b1  = assoc (⟨⟩ ,ₛ Wi ,ₛ T₁i ,ₛ g₁i ,ₛ T₂i ,ₛ φi ,ₛ x ,ₛ π²)
            b2  = lwh g₁i Wi (βOfᵢ T₁ T₂ (mdl q)) (arr (arr ⋆ T₁i x) (cmpC φi (arr ⋆ T₁i T₂i) x π²) π¹)
            b3  = bnd (brep kBeta pt , pOf g₁ , 0) 0 (idxOf g₁) ((argsOf g₁ ∘ Pn) ++ₛ mdl q)
            c12 = vc b1 (arr NX s0 s1) s2 b2
        in vc c12 (arr NX s0 s2) s3 b3

    lamBody : (Nat → Ty) → (Nat → Tm) → Nat → Ctx
    lamBody A t q = TΔ q ▸ tg ⋆ (iTm W) ▸ tg (A q) (t q)

    L0 lamα : Tm
    L0   = occ kLam (occW ++ (T₂ ∷ [])) (lamBody Bq.NX Bq.s0) ⟨⟩
    lamα = occ kLam (occW ++ (T₂ ∷ L0 ∷ g₂ ∷ [])) (lamBody (λ q → arr (Bq.NX q) (Bq.s0 q) (Bq.s3 q)) Bq.α) ⟨⟩

    etaBody : Nat → Ctx
    etaBody q = TΔ q ▸ tg ⋆ (iTm W) ▸ tg (arr ⋆ (iTm W) (iTm T₂)) (iTm hc)

    ηI : Tm
    ηI = occ kEtaI (occW ++ (T₂ ∷ (occW ++ (T₁ ∷ g₁ ∷ T₂ ∷ φ ∷ L0 ∷ [])))) etaBody ⟨⟩

    θ : Tm
    θ = vc ηI (arr (arr ⋆ W T₂) hc L0) g₂ lamα
