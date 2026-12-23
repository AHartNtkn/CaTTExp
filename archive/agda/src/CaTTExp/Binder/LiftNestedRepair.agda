------------------------------------------------------------------------
-- Repairing β ∗ β⁻″ with a comparison cell (ledger S79 (b′), repair
-- R3; notes/catt-aesthetic-audit.md §3.4.1, §3.7). Every statement is
-- `refl`.
--
-- CaTTExp.Binder.LiftNestedExamples (end) shows that closing does not
-- preserve typing: over ΓA = (A : ⋆), β_S(c) at (S, Λ_S(c)) and
-- β⁻″ := β⁻ for Λ_{S″}(c″) at (S, S, Λ_S(c)) are typed in closed form,
-- the open composite β ∗ β⁻″ is typed, but its closed counterpart is
-- rejected: the middle 1-cell c[S, Λ_S(c)] is forced in two different
-- closed forms (β's target and β⁻″'s source), which differ only in how
-- the nested ∀ U_S := ∀(Y, y : S → Y).Y, and the Λ g into it, are
-- closed.
--
-- Here the closed counterpart is repaired by inserting a comparison
-- cell κ between the two forced forms: β ∗ κ ∗ β⁻″ is accepted by the
-- checker of `liftSig`.
--
-- How κ is built. It is built once, over the generic model
--   Γg := (A : ⋆, W : ⋆, X : ⋆, x : A → X)
-- of S″'s telescope, and then substituted (A, S, S, Λ_S(c)); closed
-- substitution touches only parameter arguments, so the instance
-- should be typed by substitution stability (liftSig-laws; that σi is a
-- well-typed closed substitution is not checked). The instance is
-- checked directly by `refl`. Over Γg, β at (X, x) and β⁻″ at (W, X, x) force
--   c₁ = g₁ ; π^{U₁}_{(X, id_X)}   (β's target;  U₁ := U closed over (A, X), params (A, X))
--   c₂ = g₂ ; π^{U₂}_{(X, id_X)}   (β⁻″'s source; U₂ := U closed over (A, W, X), params (A, W, X))
-- with g_i := Λ_{U_i}(x ; y) : A → U_i. (These are read off the
-- checker's output, not written by hand.) Then, with
-- φ := Λ_{U₂}(π^{U₁}) : U₁ → U₂ the ∀-comparison
-- (LiftCompositeExamples' f, here between the two closures of U),
--   κ : g₁;π¹ ⇒ g₁;(φ;π²) ⇒ (g₁;φ);π² ⇒ g₂;π²
-- is  (g₁ ◃ β⁻_φ) ∗ assoc⁻ ∗ (θ ▹ π²),  where θ : g₁;φ ⇒ g₂ is
--   η⁻_{g₁;φ} ∗ Λ_{U₂}(α),   α : (g₁;φ);π² ⇒ g₁;(φ;π²) ⇒ g₁;π¹ ⇒ x;y
-- over U's generic model (Y, y) (associator, g₁ ◃ β_φ, β_{g₁}). The Λ
-- on α declares g₂ as its target (CaTTExp.Binder.Lift, declared heads),
-- which is how θ lands exactly on β⁻″'s form of g. κ⁻ : c₂ ⇒ c₁ is the
-- same construction with the roles of the two closures exchanged
-- (ψ := Λ_{U₁}(π^{U₂})).
--
-- So κ is "∀-comparisons whiskered": one ∀-comparison φ, its β, and a
-- comparison θ between the two closures of the Λ g into U, built by η
-- and Λ from φ's β and g₁'s β. This is the shape (c′) asks for, on
-- this instance.
--
-- Checked:
--  * κ : c₁ ⇒ c₂ and κ⁻ : c₂ ⇒ c₁ over Γg, at exactly these types;
--  * β ∗ κ ∗ β⁻″ is typed over Γg, from β's closed source to β⁻″'s
--    closed target, and at the instance at that type substituted;
--  * the shapes of c₁, c₂: U₁ has parameters (A, X), U₂ has (A, W, X),
--    g₁ is closed over (A, X, x), g₂ over (A, W, X, x), and π_i is the
--    leg of U_i at (X, id_X);
--  * substituting (A, S, S, Λ_S(c)) gives exactly the closed β, β⁻″
--    and the two middle 1-cells of LiftNestedExamples, and the
--    repaired composite is typed over ΓA;
--  * unclosed, κ and κ⁻ are typed openly, as endo-cells c ⇒ c, and the
--    repaired composite unclosed is the open β ∗ uTm(κ) ∗ β⁻″.
--
-- Not checked here: that κ and κ⁻ are mutually inverse (that needs
-- BREP's inverse laws for β/β⁻ and η/η⁻, which are not encoded, item
-- (c″)), and that uTm κ is the identity up to a higher cell in the open
-- system (it is an endo-cell built from inverse pairs; the 3-cell is
-- part of (c″)). The construction is for this instance; a uniform
-- construction (c′) is not given here.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep
import CaTTExp.Binder.BrepExamples as BE
import CaTTExp.Naturality.DimOne as D1
open import CaTTExp.Binder.LiftExamples using (module O; module C; ΓA)
open import CaTTExp.Binder.LiftNestedExamples using (module Open; module Two; module Counter; module Directed; module TwoC)

module CaTTExp.Binder.LiftNestedRepair where

import CaTTExp.Binder.Lift as Lift
open Lift BE.𝕊 using (liftSig; uTm; fromMaybe)
open import CaTTExp.Binder.LiftClose BE.𝕊 using (closeIn; closeCtx)

------------------------------------------------------------------------
-- The generic model of S″'s telescope, and β, β⁻″ at it.

Γg : O.Ctx
Γg = ΓA O.▸ O.⋆ O.▸ O.⋆ O.▸ O.arr O.⋆ (O.var 0) (O.var 2)

βg β″g : O.Tm
βg  = O.bnd (brep kBeta pt) 0 Open.lamTel (O.⟨⟩ O.,ₛ O.var 2 O.,ₛ O.var 3)
β″g = O.bnd (brep kBetaI pt) 0 Two.lamTel″ (O.⟨⟩ O.,ₛ O.var 1 O.,ₛ O.var 2 O.,ₛ O.var 3)

module K where
  open C
  import CaTTExp.Binder.Cyl liftSig D1.K₁ as Cy

  Γgᶜ : Ctx
  Γgᶜ = closeCtx Γg

  βgᶜ β″gᶜ : Tm
  βgᶜ  = closeIn Γg βg
  β″gᶜ = closeIn Γg β″g

  tyβ ty″ : Ty
  tyβ = fromMaybe ⋆ (tyOf Γgᶜ βgᶜ)
  ty″ = fromMaybe ⋆ (tyOf Γgᶜ β″gᶜ)

  src tgt : Ty → Tm
  src (arr _ s _) = s
  src ⋆           = var 0
  tgt (arr _ _ t) = t
  tgt ⋆           = var 0

  -- The two forced closed forms of c over Γg, as the checker computes them.
  c₁ c₂ : Tm
  c₁ = tgt tyβ
  c₂ = src ty″

  -- c = comp (A, U, g, X, π^U_{(X, id_X)}); its parts U, g, π.
  part : Nat → Tm → Tm
  part n (coh _ _ (⟨⟩ ,ₛ _ ,ₛ u ,ₛ g ,ₛ _ ,ₛ l)) =
    if n ==ℕ 0 then u else (if n ==ℕ 1 then g else l)
  part n _ = var 0

  U₁ g₁ π₁ U₂ g₂ π₂ : Tm
  U₁ = part 0 c₁
  g₁ = part 1 c₁
  π₁ = part 2 c₁
  U₂ = part 0 c₂
  g₂ = part 1 c₂
  π₂ = part 2 c₂

  -- The index, parameter count and parameter arguments of a closed occurrence.
  idxOf : Tm → Ctx
  idxOf (bnd _ _ Δ _) = Δ
  idxOf _             = ε

  argsOf : Tm → Sub
  argsOf (bnd _ _ _ ts) = ts
  argsOf _              = ⟨⟩

  pOf : Tm → Nat
  pOf (bnd (_ , p , _) _ _ _) = p
  pOf _                       = 0

  ----------------------------------------------------------------------
  -- Formers over P = Γg (4 parameters) with declared targets, at top
  -- level and inside an index.

  tg : Ty → Tm → Ty
  tg A t = arr A t t

  P4 : Sub
  P4 = ⟨⟩ ,ₛ bvar 0 0 ,ₛ bvar 0 1 ,ₛ bvar 0 2 ,ₛ bvar 0 3

  iTm : Tm → Tm
  iTm t = t [ P4 ]tm

  iTy : Ty → Ty
  iTy A = A [ P4 ]ty

  tgtsE : List Tm → Ctx
  tgtsE = go ε
    where
    go : Ctx → List Tm → Ctx
    go Δ []       = Δ
    go Δ (t ∷ ts) = go (Δ ▸ tg (iTy (fromMaybe ⋆ (tyOf Γgᶜ t))) (iTm t)) ts

  lenL : List Tm → Nat
  lenL []       = 0
  lenL (_ ∷ ts) = suc (lenL ts)

  PG : Ctx
  PG = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (bvar 0 0) (bvar 0 2)

  occ occI : Kind → List Tm → (Nat → Ctx) → Sub → Tm
  occ  k ts body args = bnd (brep k pt , 4 , lenL ts) 0 (PG ⧺ tgtsE ts ⧺ body (4 + lenL ts))
                            ((⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2 ,ₛ var 3) ++ₛ args)
  occI k ts body args = bnd (brep k pt , 4 , lenL ts) 0 (PG ⧺ tgtsE ts ⧺ body (4 + lenL ts)) (P4 ++ₛ args)

  -- U's telescope over P, its own entries from q: (Y, y : X → Y, θ-tag Y).
  TU : Nat → Ctx
  TU q = ε ▸ ⋆ ▸ arr ⋆ (bvar 0 2) (bvar 0 q) ▸ tg ⋆ (bvar 0 q)

  -- The leg of a closed ∀ U at a model, inside an index over P.
  legI : Tm → Tm → Tm → Tm
  legI U y z = bnd (brep kLeg pt , pOf U , 0) 0 (idxOf U) ((argsOf U ∘ P4) ,ₛ y ,ₛ z)

  ----------------------------------------------------------------------
  -- Coherences.

  cmpC : Tm → Ty → Tm → Tm → Tm
  cmpC f Cc z g = Cy.rwT 0 0 f Cc z g

  vc : Tm → Ty → Tm → Tm → Tm
  vc c Cc z h = Cy.rwT 1 0 c Cc z h

  lwh : Tm → Tm → Tm → Ty → Tm
  lwh h x c Cc = Cy.lwT 0 1 h x c Cc

  rwh : Tm → Ty → Tm → Tm → Tm
  rwh c Cc z h = Cy.rwT 0 1 c Cc z h

  Ps3 : Ctx
  Ps3 = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3) ▸ ⋆ ▸ arr ⋆ (var 3) (var 5)

  aL aR : Tm
  aL = cmpC (cmpC (var 2) (arr ⋆ (var 0) (var 1)) (var 3) (var 4)) (arr ⋆ (var 0) (var 3)) (var 5) (var 6)
  aR = cmpC (var 2) (arr ⋆ (var 0) (var 1)) (var 5) (cmpC (var 4) (arr ⋆ (var 1) (var 3)) (var 5) (var 6))

  assoc assocI : Sub → Tm
  assoc  σ = coh Ps3 (arr (arr ⋆ (var 0) (var 5)) aL aR) σ
  assocI σ = coh Ps3 (arr (arr ⋆ (var 0) (var 5)) aR aL) σ

  idX : Tm
  idX = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ var 2)

  AX : Ty
  AX = arr ⋆ (var 0) (var 2)

  ----------------------------------------------------------------------
  -- One direction: from the closure (Ua, ga, πa) to (Ub, gb, πb).

  module Dir (Ua ga πa Ub gb πb : Tm) where

    -- φ := Λ_{Ub}(π^{Ua}) : Ua → Ub (weight Ua, target Ub).
    lamOfLeg : Nat → Ctx
    lamOfLeg q = TU q ▸ tg ⋆ (iTm Ua) ▸ tg (arr ⋆ (iTm Ua) (bvar 0 q)) (legI Ua (bvar 0 q) (bvar 0 (suc q)))

    φ : Tm
    φ = occ kLam (Ua ∷ Ub ∷ []) lamOfLeg ⟨⟩

    -- β_φ : φ ; π^{Ub}_σ ⇒ π^{Ua}_σ and β⁻_φ, at a model σ = (y, z).
    -- The nested occurrences of the output, in order: the weight
    -- (twice), the ∀, φ, the leg of the ∀ and the leg of the weight
    -- (β⁻ puts the last one second); the legs are declared by their
    -- heads Ub, Ua.
    βφi βφI : Tm → Tm → Tm
    βφi y z = occI kBeta  (Ua ∷ Ua ∷ Ub ∷ φ ∷ Ub ∷ Ua ∷ []) lamOfLeg (⟨⟩ ,ₛ y ,ₛ z)
    βφI y z = occ  kBetaI (Ua ∷ Ua ∷ Ua ∷ Ub ∷ φ ∷ Ub ∷ []) lamOfLeg (⟨⟩ ,ₛ y ,ₛ z)

    AUa AUb : Ty
    AUa = arr ⋆ (var 0) Ua
    AUb = arr ⋆ (var 0) Ub

    hc : Tm
    hc = cmpC ga AUa Ub φ

    -- The body cell α over U's generic model (Y, y), inside an index:
    --   (ga;φ);πb ⇒ ga;(φ;πb) ⇒ ga;πa ⇒ x;y.
    module Bq (q : Nat) where
      A x X Y y Uai Ubi gai φi πai πbi h s0 s1 s2 s3 : Tm
      A   = bvar 0 0
      X   = bvar 0 2
      x   = bvar 0 3
      Y   = bvar 0 q
      y   = bvar 0 (suc q)
      Uai = iTm Ua
      Ubi = iTm Ub
      gai = iTm ga
      φi  = iTm φ
      πai = legI Ua Y y
      πbi = legI Ub Y y
      h   = cmpC gai (arr ⋆ A Uai) Ubi φi
      s0  = cmpC h (arr ⋆ A Ubi) Y πbi
      s1  = cmpC gai (arr ⋆ A Uai) Y (cmpC φi (arr ⋆ Uai Ubi) Y πbi)
      s2  = cmpC gai (arr ⋆ A Uai) Y πai
      s3  = cmpC x (arr ⋆ A X) Y y

      NY : Ty
      NY = arr ⋆ A Y

      α : Tm
      α =
        let b1  = assoc (⟨⟩ ,ₛ A ,ₛ Uai ,ₛ gai ,ₛ Ubi ,ₛ φi ,ₛ Y ,ₛ πbi)
            b2  = lwh gai A (βφi Y y) (arr (arr ⋆ Uai Y) (cmpC φi (arr ⋆ Uai Ubi) Y πbi) πai)
            -- β_{ga} at (Y, y): ga's own index and parameters; its
            -- output's occurrences are closed again (no targets).
            b3  = bnd (brep kBeta pt , pOf ga , 0) 0 (idxOf ga) ((argsOf ga ∘ P4) ,ₛ Y ,ₛ y)
            c12 = vc b1 (arr NY s0 s1) s2 b2
        in vc c12 (arr NY s0 s2) s3 b3

    lamBody : (Nat → Ty) → (Nat → Tm) → Nat → Ctx
    lamBody A t q = TU q ▸ tg ⋆ (bvar 0 0) ▸ tg (A q) (t q)

    -- Λ_{Ub}((ga;φ);πb), and Λ on α, declared to land on gb.
    L0 lamα : Tm
    L0   = occ kLam (Ub ∷ []) (lamBody Bq.NY Bq.s0) ⟨⟩
    lamα = occ kLam (Ub ∷ L0 ∷ gb ∷ []) (lamBody (λ q → arr (Bq.NY q) (Bq.s0 q) (Bq.s3 q)) Bq.α) ⟨⟩

    -- η⁻ at ga ; φ (the occurrences of its output: Ub, then those of
    -- ga ; φ, i.e. Ua, ga, Ub, φ, then L0).
    etaBody : Nat → Ctx
    etaBody q = TU q ▸ tg ⋆ (bvar 0 0) ▸ tg (arr ⋆ (bvar 0 0) (iTm Ub)) (iTm hc)

    ηI : Tm
    ηI = occ kEtaI (Ub ∷ Ua ∷ ga ∷ Ub ∷ φ ∷ L0 ∷ []) etaBody ⟨⟩

    -- θ : ga ; φ ⇒ gb.
    θ : Tm
    θ = vc ηI (arr AUb hc L0) gb lamα

    -- κ : ga;πa ⇒ ga;(φ;πb) ⇒ (ga;φ);πb ⇒ gb;πb, at the model (X, id_X).
    ca cb t1 t2 k1 k2 k3 κ : Tm
    ca = cmpC ga AUa (var 2) πa
    cb = cmpC gb AUb (var 2) πb
    t1 = cmpC ga AUa (var 2) (cmpC φ (arr ⋆ Ua Ub) (var 2) πb)
    t2 = cmpC hc AUb (var 2) πb
    k1 = lwh ga (var 0) (βφI (var 2) idX) (arr (arr ⋆ Ua (var 2)) πa (cmpC φ (arr ⋆ Ua Ub) (var 2) πb))
    k2 = assocI (⟨⟩ ,ₛ var 0 ,ₛ Ua ,ₛ ga ,ₛ Ub ,ₛ φ ,ₛ var 2 ,ₛ πb)
    k3 = rwh θ (arr AUb hc gb) (var 2) πb
    κ  = vc (vc k1 (arr AX ca t1) t2 k2) (arr AX ca t2) cb k3

  module D12 = Dir U₁ g₁ π₁ U₂ g₂ π₂
  module D21 = Dir U₂ g₂ π₂ U₁ g₁ π₁

  κ κ⁻ : Tm
  κ  = D12.κ
  κ⁻ = D21.κ

  -- The repaired composite, generically: β ∗ κ ∗ β⁻″.
  rep : Tm
  rep = vc (vc βgᶜ tyβ c₂ κ) (arr AX (src tyβ) c₂) (tgt ty″) β″gᶜ

  -- The instance (A, S, S, Λ_S(c)) over ΓA.
  σi : Sub
  σi = ⟨⟩ ,ₛ var 0 ,ₛ closeIn ΓA Open.S ,ₛ closeIn ΓA Open.S ,ₛ closeIn ΓA Open.lam

  eqTy : Maybe Ty → Ty → Bool
  eqTy (just A) B = A ==Ty B
  eqTy nothing  _ = false

open K using (Γgᶜ; c₁; c₂; κ; κ⁻; rep; σi; eqTy; AX; tyβ; ty″; src; tgt; βgᶜ; β″gᶜ)

------------------------------------------------------------------------
-- The pieces are what they are said to be: c₁ and c₂ are the
-- composites of their parts, and differ only in the closures.

_ : (c₁ C.==Tm K.D12.ca) ∷ (c₂ C.==Tm K.D12.cb) ∷ (c₁ C.==Tm c₂)
  ∷ (K.U₁ C.==Tm K.U₂) ∷ (uTm K.U₁ O.==Tm uTm K.U₂) ∷ (uTm c₁ O.==Tm uTm c₂) ∷ []
    ≡ true ∷ true ∷ false ∷ false ∷ true ∷ true ∷ []
_ = refl

-- The shapes of the two closures (parameter counts and arguments; the
-- legs at (X, id_X)).
_ : K.pOf K.U₁ ∷ K.pOf K.U₂ ∷ K.pOf K.g₁ ∷ K.pOf K.g₂ ∷ []
    ≡ 2 ∷ 3 ∷ 3 ∷ 4 ∷ []
_ = refl

_ : K.argsOf K.U₁ ∷ K.argsOf K.U₂ ∷ K.argsOf K.g₁ ∷ K.argsOf K.g₂ ∷ []
    ≡ (C.⟨⟩ C.,ₛ C.var 0 C.,ₛ C.var 2) ∷ (C.⟨⟩ C.,ₛ C.var 0 C.,ₛ C.var 1 C.,ₛ C.var 2)
    ∷ (C.⟨⟩ C.,ₛ C.var 0 C.,ₛ C.var 2 C.,ₛ C.var 3) ∷ (C.⟨⟩ C.,ₛ C.var 0 C.,ₛ C.var 1 C.,ₛ C.var 2 C.,ₛ C.var 3) ∷ []
_ = refl

_ : (K.π₁ C.==Tm C.bnd (brep kLeg pt , 2 , 0) 0 (K.idxOf K.U₁) (K.argsOf K.U₁ C.,ₛ C.var 2 C.,ₛ K.idX))
  ∷ (K.π₂ C.==Tm C.bnd (brep kLeg pt , 3 , 0) 0 (K.idxOf K.U₂) (K.argsOf K.U₂ C.,ₛ C.var 2 C.,ₛ K.idX)) ∷ []
    ≡ true ∷ true ∷ []
_ = refl

-- κ : c₁ ⇒ c₂ and κ⁻ : c₂ ⇒ c₁ over Γg.
_ : eqTy (C.tyOf Γgᶜ κ) (C.arr AX c₁ c₂) ∷ eqTy (C.tyOf Γgᶜ κ⁻) (C.arr AX c₂ c₁) ∷ []
    ≡ true ∷ true ∷ []
_ = refl

-- The repaired composite over Γg, from β's source to β⁻″'s target.
_ : eqTy (C.tyOf Γgᶜ rep) (C.arr AX (src tyβ) (tgt ty″)) ≡ true
_ = refl

------------------------------------------------------------------------
-- The instance: substituting (A, S, S, Λ_S(c)) gives exactly the closed
-- β, β⁻″ and middle 1-cells of LiftNestedExamples, and the repaired
-- composite is accepted over ΓA (where the unrepaired one is rejected,
-- LiftNestedExamples, last check).

_ : ((βgᶜ C.[ σi ]tm) C.==Tm Directed.β2ᶜ) ∷ ((β″gᶜ C.[ σi ]tm) C.==Tm TwoC.β3ᶜ)
  ∷ ((c₁ C.[ σi ]tm) C.==Tm Directed.cσᶜ) ∷ ((c₂ C.[ σi ]tm) C.==Tm TwoC.src3 TwoC.ty3ᶜ) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

_ : is-just (C.tyOf (closeCtx ΓA) (rep C.[ σi ]tm)) ∷ is-just (C.tyOf (closeCtx ΓA) TwoC.vc2ᶜ) ∷ []
    ≡ true ∷ false ∷ []
_ = refl

-- At the instance, the repaired composite has the generic type substituted.
_ : eqTy (C.tyOf (closeCtx ΓA) (rep C.[ σi ]tm)) (C.arr AX (src tyβ) (tgt ty″) C.[ σi ]ty) ≡ true
_ = refl

------------------------------------------------------------------------
-- Unclosed: κ and κ⁻ are open endo-cells c ⇒ c, and the repaired
-- composite is the open β ∗ uTm κ ∗ β⁻″.

module U where
  open O
  import CaTTExp.Binder.Cyl BE.𝕊 D1.K₁ as Cy

  srcO tgtO : Ty → Tm
  srcO (arr _ s _) = s
  srcO ⋆           = var 0
  tgtO (arr _ _ t) = t
  tgtO ⋆           = var 0

  c : Tm
  c = uTm c₁

  AXo tyβo : Ty
  AXo  = arr ⋆ (var 0) (var 2)
  tyβo = fromMaybe ⋆ (tyOf Γg βg)

  repO : Tm
  repO = Cy.rwT 1 0 (Cy.rwT 1 0 βg tyβo c (uTm κ)) (arr AXo (srcO tyβo) c)
                    (tgtO (fromMaybe ⋆ (tyOf Γg β″g))) β″g

_ : O.tyOf Γg (uTm κ) ∷ O.tyOf Γg (uTm κ⁻) ∷ []
    ≡ just (O.arr U.AXo U.c U.c) ∷ just (O.arr U.AXo U.c U.c) ∷ []
_ = refl

_ : (uTm rep O.==Tm U.repO) ∷ is-just (O.tyOf Γg U.repO) ∷ []
    ≡ true ∷ true ∷ []
_ = refl
