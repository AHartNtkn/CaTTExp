{-# OPTIONS --erasure #-}
-- LiftPRCompositeExamples: `LiftCompositeExamples` re-run under closed binders with positional
-- outputs and checked declarations (`Binder/LiftPD`; ledger S79,
-- notes/conjectures/closed-binder-translation-verification.md §10a).
-- Identical to `LiftCompositeExamples` except for the signature (and the imports of
-- sibling suites, which point at their LiftPR copies). Library modules
-- it imports (term constructions) still name `Lift`'s signature; only
-- the syntax they build is used here. The header below is `LiftCompositeExamples`'s.
------------------------------------------------------------------------
-- The comparison cells between close-then-substitute and
-- substitute-then-close (ledger S79 (c), notes/catt-aesthetic-audit.md
-- §3.3, §3.5), built and checked by the certified checkers of BREP and
-- of its closed-binder signature `liftSigD` (CaTTExp.Binder.LiftPD). Every
-- statement is `refl`.
--
-- The instance. Over (A, B : ⋆) take the open ∀
--   S := ∀(X, g : A → X, k : B → X). X,
-- closed (minimally) over (A, B): S_{A,B}. Substitute B := A:
--   close-then-substitute   Sc  := S_{A,B}[A, A]           (P = (A, B))
--   substitute-then-close   S′c := ∀(X, g k : A → X).X closed over (A)
-- Both are typed over ΓA = (A : ⋆), they are different closed terms,
-- and they unclose to the same open ∀ (checked below, together with
-- the fact that they really are the two orders of closing and
-- substituting).
--
-- Checked here:
--  * the comparison maps f := Λ_{S′c}(π^{Sc}) : Sc → S′c and
--    g := Λ_{Sc}(π^{S′c}) : S′c → Sc (Λ of the other one's leg at the
--    generic model; each declares the ∀ it is about, §3.5);
--  * f ; g ⇒ id and id ⇒ f ; g at Sc, and g ; f ⇒ id and id ⇒ g ; f at
--    S′c, as  η⁻_{f;g} ∗ Λ(α) ∗ η_{id}  and  η⁻_{id} ∗ Λ(α⁻) ∗ η_{f;g},
--    with α the body cell over the generic model (X, x, y) of Δ,
--      (f;g);π ⇒ f;(g;π) ⇒ f;π′ ⇒ π ⇒ id;π
--    (associator, f ◃ β_g, β_f, left unitor⁻) and α⁻ its reverse. ∗ is
--    vertical composition (the coherence rwT 1 0); Λ(α) is BREP's Λ on
--    a 2-cell body;
--  * each closed composite unclosed is exactly the open composite on
--    the open ∀ (where f and g are both the open Λ(π)), which BREP
--    types.
--
-- What makes the closed terms typable is that the closed formers
-- declare the heads of the nested occurrences of their outputs
-- (CaTTExp.Binder.Lift, "Declared targets"). β_g's output contains the
-- leg π_σ at β's own argument σ: its head (the index of S_{A,B} with
-- parameters A, A) is declared, and lift writes the leg with that head
-- and the lifted σ.
--
-- What "≅" means here. The composites are cells in both directions,
-- each a vertical composite of cells that come in inverse pairs: η/η⁻
-- and β/β⁻ (BREP gives them as pairs; their inverse laws are not
-- encoded, Brep's scope notes), CaTT coherences, and Λ on a body cell
-- whose components are such. That the two composites are mutually
-- inverse (3-cells cmp ∗ cmp⁻ ⇛ id), and an inv mark on them, are not
-- checked: the binder-level mark judgments have no mark for
-- coherence composites (CaTTExp.Binder.LamInvMarkExamples, lamC-*).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
import CaTTExp.Binder.BrepExamples as BE
open import CaTTExp.Binder.LiftPRExamples
import CaTTExp.Naturality.DimOne as D1

module CaTTExp.Binder.LiftPRCompositeExamples where

open import CaTTExp.Binder.Signature
import CaTTExp.Binder.LiftP as Lift
open Lift BE.𝕊 using (liftSigP; uTm; fromMaybe)
open import CaTTExp.Binder.LiftClose BE.𝕊 using () renaming (closeIn to closeIn′)

open BrepConstruction BE.NK BF (λ _ _ → true) (λ { BE.⊤c BE.⊤c _ → refl }) _==BF_ ==BF-sound
       (λ x → x) (λ _ → true) coneShape (limSrcO (λ x → x) limBF)
  using (comp; tag)

------------------------------------------------------------------------
-- The open construction, on S′ = ∀(X, g k : A → X).X over
-- ΓA = (A : ⋆). Here f = g is the open Λ(π_X) : S′ → S′.

module Open where
  open O
  import CaTTExp.Binder.Cyl BE.𝕊 D1.K₁ as Cy

  vc : Tm → Ty → Tm → Tm → Tm
  vc c C z h = Cy.rwT 1 0 c C z h

  lwh : Tm → Tm → Tm → Ty → Tm
  lwh h x c C = Cy.lwT 0 1 h x c C

  -- S over (A, B) (var 0, var 1), and S′ = S[B := A] over (A).
  TθS TθS′ : Ctx
  TθS  = ε ▸ ⋆ ▸ arr ⋆ (var 0) (bvar 0 0) ▸ arr ⋆ (var 1) (bvar 0 0) ▸ tag ⋆ (bvar 0 0)
  TθS′ = ε ▸ ⋆ ▸ arr ⋆ (var 0) (bvar 0 0) ▸ arr ⋆ (var 0) (bvar 0 0) ▸ tag ⋆ (bvar 0 0)

  S S′ : Tm
  S  = bnd (brep kAll pt) 0 TθS ⟨⟩
  S′ = bnd (brep kAll pt) 0 TθS′ ⟨⟩

  πat : Tm → Tm → Tm → Tm
  πat x y z = bnd (brep kLeg pt) 0 TθS′ (⟨⟩ ,ₛ x ,ₛ y ,ₛ z)

  X0 X1 X2 : Tm
  X0 = bvar 0 0
  X1 = bvar 0 1
  X2 = bvar 0 2

  fTel : Ctx
  fTel = TθS′ ▸ tag ⋆ S′ ▸ tag (arr ⋆ S′ X0) (πat X0 X1 X2)

  f : Tm
  f = bnd (brep kLam pt) 0 fTel ⟨⟩

  βat βIat : Tm → Tm → Tm → Tm
  βat  x y z = bnd (brep kBeta pt) 0 fTel (⟨⟩ ,ₛ x ,ₛ y ,ₛ z)
  βIat x y z = bnd (brep kBetaI pt) 0 fTel (⟨⟩ ,ₛ x ,ₛ y ,ₛ z)

  NN : Ty
  NN = arr ⋆ S′ S′

  NX : Tm → Ty
  NX x = arr ⋆ S′ x

  fg idN : Tm
  fg  = comp f NN S′ f
  idN = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ S′)

  Ps3 Ps1 : Ctx
  Ps3 = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3) ▸ ⋆ ▸ arr ⋆ (var 3) (var 5)
  Ps1 = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)

  aL aR idf : Tm
  aL  = comp (comp (var 2) (arr ⋆ (var 0) (var 1)) (var 3) (var 4)) (arr ⋆ (var 0) (var 3)) (var 5) (var 6)
  aR  = comp (var 2) (arr ⋆ (var 0) (var 1)) (var 5) (comp (var 4) (arr ⋆ (var 1) (var 3)) (var 5) (var 6))
  idf = comp (coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ var 0)) (arr ⋆ (var 0) (var 0)) (var 1) (var 2)

  assoc assocI : Sub → Tm
  assoc  σ = coh Ps3 (arr (arr ⋆ (var 0) (var 5)) aL aR) σ
  assocI σ = coh Ps3 (arr (arr ⋆ (var 0) (var 5)) aR aL) σ

  lu luI : Tm → Tm → Tm → Tm
  lu  x y h = coh Ps1 (arr (arr ⋆ (var 0) (var 1)) idf (var 2)) (⟨⟩ ,ₛ x ,ₛ y ,ₛ h)
  luI x y h = coh Ps1 (arr (arr ⋆ (var 0) (var 1)) (var 2) idf) (⟨⟩ ,ₛ x ,ₛ y ,ₛ h)

  module At (x y z : Tm) where
    π s0 s1 s2 s4 : Tm
    π  = πat x y z
    s0 = comp fg NN x π
    s1 = comp f NN x (comp f NN x π)
    s2 = comp f NN x π
    s4 = comp idN NN x π

    α αI : Tm
    α =
      let b1 = assoc (⟨⟩ ,ₛ S′ ,ₛ S′ ,ₛ f ,ₛ S′ ,ₛ f ,ₛ x ,ₛ π)
          b2 = lwh f S′ (βat x y z) (arr (NX x) (comp f NN x π) π)
          c12  = vc b1 (arr (NX x) s0 s1) s2 b2
          c123 = vc c12 (arr (NX x) s0 s2) π (βat x y z)
      in vc c123 (arr (NX x) s0 π) s4 (luI S′ x π)
    αI =
      let b3 = lwh f S′ (βIat x y z) (arr (NX x) π (comp f NN x π))
          b4 = assocI (⟨⟩ ,ₛ S′ ,ₛ S′ ,ₛ f ,ₛ S′ ,ₛ f ,ₛ x ,ₛ π)
          c12  = vc (lu S′ x π) (arr (NX x) s4 π) s2 (βIat x y z)
          c123 = vc c12 (arr (NX x) s4 s2) s1 b3
      in vc c123 (arr (NX x) s4 s1) s0 b4

  module G = At X0 X1 X2

  -- Λ over the generic model.
  lamOn : Ty → Tm → Tm
  lamOn A t = bnd (brep kLam pt) 0 (TθS′ ▸ tag ⋆ S′ ▸ tag A t) ⟨⟩

  L0 L4 lamα lamαI : Tm
  L0    = lamOn (NX X0) G.s0
  L4    = lamOn (NX X0) G.s4
  lamα  = lamOn (arr (NX X0) G.s0 G.s4) G.α
  lamαI = lamOn (arr (NX X0) G.s4 G.s0) G.αI

  etaAt : Kind → Tm → Tm
  etaAt k h = bnd (brep k pt) 0 (TθS′ ▸ tag ⋆ S′ ▸ tag NN h) ⟨⟩

  cmp cmpI : Tm
  cmp  = vc (vc (etaAt kEtaI fg) (arr NN fg L0) L4 lamα) (arr NN fg L4) idN (etaAt kEta idN)
  cmpI = vc (vc (etaAt kEtaI idN) (arr NN idN L4) L0 lamαI) (arr NN idN L0) fg (etaAt kEta fg)

  -- A model in context, for the body cells.
  Γm : Ctx
  Γm = ΓA ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ arr ⋆ (var 0) (var 1)

  module M = At (var 1) (var 2) (var 3)

-- The open composites are typed, at the expected types.
_ : O.tyOf ΓA Open.cmp ∷ O.tyOf ΓA Open.cmpI ∷ []
    ≡ just (O.arr Open.NN Open.fg Open.idN) ∷ just (O.arr Open.NN Open.idN Open.fg) ∷ []
_ = refl

_ : O.tyOf Open.Γm Open.M.α ∷ O.tyOf Open.Γm Open.M.αI ∷ []
    ≡ just (O.arr (Open.NX (O.var 1)) Open.M.s0 Open.M.s4) ∷ just (O.arr (Open.NX (O.var 1)) Open.M.s4 Open.M.s0) ∷ []
_ = refl

------------------------------------------------------------------------
-- The closed construction, over ΓA.

module Closed where
  open C
  import CaTTExp.Binder.Cyl liftSigP D1.K₁ as Cy

  cmpC : Tm → Ty → Tm → Tm → Tm
  cmpC f Cc z g = Cy.rwT 0 0 f Cc z g

  vc : Tm → Ty → Tm → Tm → Tm
  vc c Cc z h = Cy.rwT 1 0 c Cc z h

  lwh : Tm → Tm → Tm → Ty → Tm
  lwh h x c Cc = Cy.lwT 0 1 h x c Cc

  tg : Ty → Tm → Ty
  tg A t = arr A t t

  ty1 : Tm → Maybe Ty
  ty1 = tyOf ΓA′

  -- P = (A), as an index prefix; S's own index has P = (A, B).
  PA : Ctx
  PA = ε ▸ ⋆

  P1 : Sub
  P1 = ⟨⟩ ,ₛ bvar 0 0

  -- The bound part (X at entry q, x y : A → X, θ-tag X), A = entry 0.
  Tθq : Nat → Ctx
  Tθq q = ε ▸ ⋆ ▸ arr ⋆ (bvar 0 0) (bvar 0 q) ▸ arr ⋆ (bvar 0 0) (bvar 0 q) ▸ tg ⋆ (bvar 0 q)

  -- S's index over (A, B), and the two closed forms.
  idxS idxS′ : Ctx
  idxS  = PAB ⧺ (ε ▸ ⋆ ▸ arr ⋆ (bvar 0 0) (bvar 0 2) ▸ arr ⋆ (bvar 0 1) (bvar 0 2) ▸ tg ⋆ (bvar 0 2))
  idxS′ = PA ⧺ Tθq 1

  Sc S′c : Tm
  Sc  = bnd (brep kAll pt , 2 , 0) 0 idxS  (⟨⟩ ,ₛ var 0 ,ₛ var 0)
  S′c = bnd (brep kAll pt , 1 , 0) 0 idxS′ (⟨⟩ ,ₛ var 0)

  -- A top-level term inside an index over P = (A).
  iTm : Tm → Tm
  iTm t = t [ P1 ]tm

  iTy : Ty → Ty
  iTy A = A [ P1 ]ty

  tgtsE : List Tm → Ctx
  tgtsE = go ε
    where
    go : Ctx → List Tm → Ctx
    go Δ []       = Δ
    go Δ (t ∷ ts) = go (Δ ▸ tg (iTy (fromMaybe ⋆ (ty1 t))) (iTm t)) ts

  lenL : List Tm → Nat
  lenL []       = 0
  lenL (_ ∷ ts) = suc (lenL ts)

  -- A BREP former at pt over P = (A), with declared targets and body
  -- entries, at top level and inside an index.
  occ occI : Kind → List Tm → (Nat → Ctx) → Sub → Tm
  occ  k ts body args = bnd (brep k pt , 1 , lenL ts) 0 (PA ⧺ tgtsE ts ⧺ body (1 + lenL ts)) ((⟨⟩ ,ₛ var 0) ++ₛ args)
  occI k ts body args = bnd (brep k pt , 1 , lenL ts) 0 (PA ⧺ tgtsE ts ⧺ body (1 + lenL ts)) (P1 ++ₛ args)

  -- The legs at a model, inside an index.
  legS legS′ : Tm → Tm → Tm → Tm
  legS  x y z = bnd (brep kLeg pt , 2 , 0) 0 idxS  (⟨⟩ ,ₛ bvar 0 0 ,ₛ bvar 0 0 ,ₛ x ,ₛ y ,ₛ z)
  legS′ x y z = bnd (brep kLeg pt , 1 , 0) 0 idxS′ (⟨⟩ ,ₛ bvar 0 0 ,ₛ x ,ₛ y ,ₛ z)

  -- Λ entries after the targets: weight W, body the leg at the generic model.
  lamOfLeg : Tm → (Tm → Tm → Tm → Tm) → Nat → Ctx
  lamOfLeg W l q = Tθq q ▸ tg ⋆ (iTm W) ▸ tg (arr ⋆ (iTm W) (bvar 0 q)) (l (bvar 0 q) (bvar 0 (suc q)) (bvar 0 (suc (suc q))))

  -- The comparison maps.
  fc gc : Tm
  fc = occ kLam (Sc ∷ S′c ∷ []) (lamOfLeg Sc legS) ⟨⟩
  gc = occ kLam (S′c ∷ Sc ∷ []) (lamOfLeg S′c legS′) ⟨⟩

  -- β, β⁻ for f and g at a model, inside an index. β_g's output is
  -- g ; π^{Sc}_σ ⇒ π^{S′c}_σ; its nested occurrences, in order, are the
  -- weight (twice), the ∀, g, the leg π^{Sc}_σ and the leg π^{S′c}_σ;
  -- β⁻ puts the last one second. The legs are declared by their heads
  -- (Sc, S′c: an index with parameters) and get β's own argument σ.
  βg βgI βf βfI : Tm → Tm → Tm → Tm
  βg  x y z = occI kBeta  (S′c ∷ S′c ∷ Sc ∷ gc ∷ Sc ∷ S′c ∷ []) (lamOfLeg S′c legS′) (⟨⟩ ,ₛ x ,ₛ y ,ₛ z)
  βgI x y z = occI kBetaI (S′c ∷ S′c ∷ S′c ∷ Sc ∷ gc ∷ Sc ∷ []) (lamOfLeg S′c legS′) (⟨⟩ ,ₛ x ,ₛ y ,ₛ z)
  βf  x y z = occI kBeta  (Sc ∷ Sc ∷ S′c ∷ fc ∷ S′c ∷ Sc ∷ []) (lamOfLeg Sc legS) (⟨⟩ ,ₛ x ,ₛ y ,ₛ z)
  βfI x y z = occI kBetaI (Sc ∷ Sc ∷ Sc ∷ S′c ∷ fc ∷ S′c ∷ []) (lamOfLeg Sc legS) (⟨⟩ ,ₛ x ,ₛ y ,ₛ z)

  -- Coherences.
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

  -- One side: W (the ∀ whose identity is compared), V the other one,
  -- h : W → V, k : V → W, βk : k ; π^W ⇒ π^V, βh : h ; π^V ⇒ π^W, and
  -- the legs of W and V. The comparison is h ; k ≅ id_W.
  record Side : Set where
    field
      Wc Vc hc kc       : Tm
      βk βkI βh βhI     : Tm → Tm → Tm → Tm
      lW lV             : Tm → Tm → Tm → Tm

  module OnSide (sd : Side) where
    open Side sd

    WV VW WW : Ty
    WV = arr ⋆ Wc Vc
    VW = arr ⋆ Vc Wc
    WW = arr ⋆ Wc Wc

    hk idW : Tm
    hk  = cmpC hc WV Wc kc
    idW = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ Wc)

    -- The body cell at the generic model (X at entry q), inside an index.
    module Bq (q : Nat) where
      Wi Vi hi ki x y z πW πV : Tm
      Wi = iTm Wc
      Vi = iTm Vc
      hi = iTm hc
      ki = iTm kc
      x  = bvar 0 q
      y  = bvar 0 (suc q)
      z  = bvar 0 (suc (suc q))
      πW = lW x y z
      πV = lV x y z

      NX : Ty
      NX = arr ⋆ Wi x

      s0 s1 s2 s4 : Tm
      s0 = cmpC (iTm hk) (arr ⋆ Wi Wi) x πW
      s1 = cmpC hi (arr ⋆ Wi Vi) x (cmpC ki (arr ⋆ Vi Wi) x πW)
      s2 = cmpC hi (arr ⋆ Wi Vi) x πV
      s4 = cmpC (iTm idW) (arr ⋆ Wi Wi) x πW

      α αI : Tm
      α =
        let b1 = assoc (⟨⟩ ,ₛ Wi ,ₛ Vi ,ₛ hi ,ₛ Wi ,ₛ ki ,ₛ x ,ₛ πW)
            b2 = lwh hi Wi (βk x y z) (arr (arr ⋆ Vi x) (cmpC ki (arr ⋆ Vi Wi) x πW) πV)
            c12  = vc b1 (arr NX s0 s1) s2 b2
            c123 = vc c12 (arr NX s0 s2) πW (βh x y z)
        in vc c123 (arr NX s0 πW) s4 (luI Wi x πW)
      αI =
        let b3 = lwh hi Wi (βkI x y z) (arr (arr ⋆ Vi x) πV (cmpC ki (arr ⋆ Vi Wi) x πW))
            b4 = assocI (⟨⟩ ,ₛ Wi ,ₛ Vi ,ₛ hi ,ₛ Wi ,ₛ ki ,ₛ x ,ₛ πW)
            c12  = vc (lu Wi x πW) (arr NX s4 πW) s2 (βhI x y z)
            c123 = vc c12 (arr NX s4 s2) s1 b3
        in vc c123 (arr NX s4 s1) s0 b4

    lamBody : (Nat → Ty) → (Nat → Tm) → Nat → Ctx
    lamBody A t q = Tθq q ▸ tg ⋆ (Bq.Wi q) ▸ tg (A q) (t q)

    -- Λ declares W as its weight and as its ∀; Λ on the cell also
    -- declares the two Λ's of its type.
    L0 L4 lamα lamαI : Tm
    L0    = occ kLam (Wc ∷ Wc ∷ []) (lamBody Bq.NX Bq.s0) ⟨⟩
    L4    = occ kLam (Wc ∷ Wc ∷ []) (lamBody Bq.NX Bq.s4) ⟨⟩
    lamα  = occ kLam (Wc ∷ Wc ∷ L0 ∷ L4 ∷ []) (lamBody (λ q → arr (Bq.NX q) (Bq.s0 q) (Bq.s4 q)) Bq.α) ⟨⟩
    lamαI = occ kLam (Wc ∷ Wc ∷ L4 ∷ L0 ∷ []) (lamBody (λ q → arr (Bq.NX q) (Bq.s4 q) (Bq.s0 q)) Bq.αI) ⟨⟩

    -- η and η⁻ at h ; k and at id_W (the nested occurrences of h ; k
    -- are W, V, h, W, k).
    etaBody : Tm → Nat → Ctx
    etaBody t q = Tθq q ▸ tg ⋆ (Bq.Wi q) ▸ tg (arr ⋆ (Bq.Wi q) (Bq.Wi q)) (iTm t)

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

  sideS sideS′ : Side
  sideS  = record { Wc = Sc ; Vc = S′c ; hc = fc ; kc = gc
                  ; βk = βg ; βkI = βgI ; βh = βf ; βhI = βfI ; lW = legS ; lV = legS′ }
  sideS′ = record { Wc = S′c ; Vc = Sc ; hc = gc ; kc = fc
                  ; βk = βf ; βkI = βfI ; βh = βg ; βhI = βgI ; lW = legS′ ; lV = legS }

  module SA = OnSide sideS
  module SB = OnSide sideS′

open Closed using (ty1; Sc; S′c; fc; gc)
module SA = Closed.SA
module SB = Closed.SB

------------------------------------------------------------------------
-- The instance: Sc and S′c are the two orders of closing and
-- substituting B := A, different closed terms with one open form.

_ : Sc ≡ closeIn′ ΓAB Open.S C.[ C.⟨⟩ C.,ₛ C.var 0 C.,ₛ C.var 0 ]tm
_ = refl

_ : S′c ≡ closeIn′ ΓA (Open.S O.[ O.⟨⟩ O.,ₛ O.var 0 O.,ₛ O.var 0 ]tm)
_ = refl

_ : (Sc C.==Tm S′c) ∷ (uTm Sc O.==Tm uTm S′c) ∷ [] ≡ false ∷ true ∷ []
_ = refl

_ : ty1 Sc ∷ ty1 S′c ∷ ty1 fc ∷ ty1 gc ∷ []
    ≡ just C.⋆ ∷ just C.⋆ ∷ just (C.arr C.⋆ Sc S′c) ∷ just (C.arr C.⋆ S′c Sc) ∷ []
_ = refl

-- f ; g ⇒ id and id ⇒ f ; g at Sc.
_ : ty1 SA.cmp ∷ ty1 SA.cmpI ∷ []
    ≡ just (C.arr SA.WW SA.hk SA.idW) ∷ just (C.arr SA.WW SA.idW SA.hk) ∷ []
_ = refl

-- g ; f ⇒ id and id ⇒ g ; f at S′c.
_ : ty1 SB.cmp ∷ ty1 SB.cmpI ∷ []
    ≡ just (C.arr SB.WW SB.hk SB.idW) ∷ just (C.arr SB.WW SB.idW SB.hk) ∷ []
_ = refl

-- The composites are of f and g.
_ : SA.hk ∷ SB.hk ∷ []
    ≡ Closed.cmpC fc (C.arr C.⋆ Sc S′c) Sc gc ∷ Closed.cmpC gc (C.arr C.⋆ S′c Sc) S′c fc ∷ []
_ = refl

-- Each piece has its expected type (η⁻, Λ on the cell, η).
_ : ty1 SA.ηIhk ∷ ty1 SA.lamα ∷ ty1 SA.ηid ∷ []
    ≡ just (C.arr SA.WW SA.hk SA.L0) ∷ just (C.arr SA.WW SA.L0 SA.L4) ∷ just (C.arr SA.WW SA.L4 SA.idW) ∷ []
_ = refl

-- Unclosed, the closed composites are exactly the open ones.
_ : uTm SA.cmp ∷ uTm SA.cmpI ∷ uTm SB.cmp ∷ uTm SB.cmpI ∷ []
    ≡ Open.cmp ∷ Open.cmpI ∷ Open.cmp ∷ Open.cmpI ∷ []
_ = refl
