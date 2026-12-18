------------------------------------------------------------------------
-- The comparison cells between close-then-substitute and
-- substitute-then-close (ledger S79 (c), notes/catt-aesthetic-audit.md
-- §3.5), built and checked by the certified checkers of BREP and of
-- its closed-binder signature `liftSig` (CaTTExp.Binder.Lift). Every
-- statement is `refl`.
--
-- Over ΓAB = (A, B : ⋆), let A := ℕ_A = ∀(X, g : A → X).X closed over
-- (A), and B := the same ∀ closed over (A, B) (`ℕAB` of
-- CaTTExp.Binder.LiftExamples). Both unclose to the same open ∀. The
-- comparison maps of LiftExamples are f := Λ_B(π_A) : A → B and
-- g := Λ_A(π_B) : B → A (Λ of the other one's leg at the generic
-- model; each declares the ∀ it is about, §3.5).
--
-- Checked here:
--  * f ; g ⇒ id_A and id_A ⇒ f ; g are well typed, as
--      η⁻_{f;g} ∗ Λ(α) ∗ η_{id}     and     η⁻_{id} ∗ Λ(α⁻) ∗ η_{f;g},
--    with α the body cell, over the generic model (X, x) of Δ,
--      (f;g);π^A ⇒ f;(g;π^A) ⇒ f;π^B ⇒ π^A ⇒ id;π^A
--    (associator, f ◃ β_g, β_f, left unitor⁻) and α⁻ its reverse
--    (left unitor, β⁻_f, f ◃ β⁻_g, associator⁻). ∗ is vertical
--    composition (the coherence rwT 1 0), Λ(α) is BREP's Λ on a 2-cell
--    body.
--  * g ; f ⇒ id_B and id_B ⇒ g ; f likewise (roles of A, B swapped).
--  * Each closed composite unclosed is exactly the open composite on
--    the open ∀ (where f and g are both the open Λ(π_X)), which is
--    itself well typed in BREP (checked in ΓA; it does not mention B,
--    and its type in ΓAB is the same).
--
-- What makes the closed terms typable is that every closed former
-- here declares the heads of the nested occurrences of its output
-- (CaTTExp.Binder.Lift, "Declared targets"). In particular β_g's
-- output contains the leg π^A_σ at β's own argument σ: its head (the
-- index of ℕ_A and its parameter A) is declared, and lift writes the
-- leg with that head and the lifted argument σ.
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
open import CaTTExp.Binder.LiftExamples
import CaTTExp.Naturality.DimOne as D1

module CaTTExp.Binder.LiftCompositeExamples where

open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Lift as Lift
open Lift BE.𝕊 using (liftSig; uTm; fromMaybe)

open BrepConstruction BE.NK BF (λ _ _ → true) (λ { BE.⊤c BE.⊤c _ → refl }) _==BF_ ==BF-sound
       (λ x → x) (λ _ → true) coneShape (limSrcO (λ x → x) limBF)
  using (comp; tag)

------------------------------------------------------------------------
-- The open construction, on ℕ_A over ΓA = (A : ⋆). Here f = g is the
-- open Λ(π_X) : ℕ_A → ℕ_A.

module Open where
  open O
  import CaTTExp.Binder.Cyl BE.𝕊 D1.K₁ as Cy

  vc : Tm → Ty → Tm → Tm → Tm
  vc c C z h = Cy.rwT 1 0 c C z h

  lwh : Tm → Tm → Tm → Ty → Tm
  lwh h x c C = Cy.lwT 0 1 h x c C

  πat : Tm → Tm → Tm
  πat x y = bnd (brep kLeg pt) 0 TθA (⟨⟩ ,ₛ x ,ₛ y)

  fTel : Ctx
  fTel = TθA ▸ tag ⋆ ℕA ▸ tag (arr ⋆ ℕA (bvar 0 0)) (πat (bvar 0 0) (bvar 0 1))

  f : Tm
  f = bnd (brep kLam pt) 0 fTel ⟨⟩

  βat βIat : Tm → Tm → Tm
  βat  x y = bnd (brep kBeta pt) 0 fTel (⟨⟩ ,ₛ x ,ₛ y)
  βIat x y = bnd (brep kBetaI pt) 0 fTel (⟨⟩ ,ₛ x ,ₛ y)

  NN : Ty
  NN = arr ⋆ ℕA ℕA

  NX : Tm → Ty
  NX x = arr ⋆ ℕA x

  fg idN : Tm
  fg  = comp f NN ℕA f
  idN = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ ℕA)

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

  s0 s1 s2 s4 : Tm → Tm → Tm
  s0 x y = comp fg NN x (πat x y)
  s1 x y = comp f NN x (comp f NN x (πat x y))
  s2 x y = comp f NN x (πat x y)
  s4 x y = comp idN NN x (πat x y)

  α αI : Tm → Tm → Tm
  α x y =
    let b1 = assoc (⟨⟩ ,ₛ ℕA ,ₛ ℕA ,ₛ f ,ₛ ℕA ,ₛ f ,ₛ x ,ₛ πat x y)
        b2 = lwh f ℕA (βat x y) (arr (NX x) (comp f NN x (πat x y)) (πat x y))
        c12  = vc b1 (arr (NX x) (s0 x y) (s1 x y)) (s2 x y) b2
        c123 = vc c12 (arr (NX x) (s0 x y) (s2 x y)) (πat x y) (βat x y)
    in vc c123 (arr (NX x) (s0 x y) (πat x y)) (s4 x y) (luI ℕA x (πat x y))
  αI x y =
    let b3 = lwh f ℕA (βIat x y) (arr (NX x) (πat x y) (comp f NN x (πat x y)))
        b4 = assocI (⟨⟩ ,ₛ ℕA ,ₛ ℕA ,ₛ f ,ₛ ℕA ,ₛ f ,ₛ x ,ₛ πat x y)
        c12  = vc (lu ℕA x (πat x y)) (arr (NX x) (s4 x y) (πat x y)) (s2 x y) (βIat x y)
        c123 = vc c12 (arr (NX x) (s4 x y) (s2 x y)) (s1 x y) b3
    in vc c123 (arr (NX x) (s4 x y) (s1 x y)) (s0 x y) b4

  -- Λ over the generic model (X, x) = (bvar 0 0, bvar 0 1).
  lamOn : Ty → Tm → Tm
  lamOn A t = bnd (brep kLam pt) 0 (TθA ▸ tag ⋆ ℕA ▸ tag A t) ⟨⟩

  Xg Yg : Tm
  Xg = bvar 0 0
  Yg = bvar 0 1

  L0 L4 lamα lamαI : Tm
  L0    = lamOn (NX Xg) (s0 Xg Yg)
  L4    = lamOn (NX Xg) (s4 Xg Yg)
  lamα  = lamOn (arr (NX Xg) (s0 Xg Yg) (s4 Xg Yg)) (α Xg Yg)
  lamαI = lamOn (arr (NX Xg) (s4 Xg Yg) (s0 Xg Yg)) (αI Xg Yg)

  etaAt : Kind → Tm → Tm
  etaAt k h = bnd (brep k pt) 0 (TθA ▸ tag ⋆ ℕA ▸ tag NN h) ⟨⟩

  cmp cmpI : Tm
  cmp  = vc (vc (etaAt kEtaI fg) (arr NN fg L0) L4 lamα) (arr NN fg L4) idN (etaAt kEta idN)
  cmpI = vc (vc (etaAt kEtaI idN) (arr NN idN L4) L0 lamαI) (arr NN idN L0) fg (etaAt kEta fg)

  -- The body cells, at a model in context (the generic model, opened).
  Γm : Ctx
  Γm = ΓA ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)

-- The open composites are typed, at the expected types.
_ : O.tyOf ΓA Open.cmp ∷ O.tyOf ΓA Open.cmpI ∷ []
    ≡ just (O.arr Open.NN Open.fg Open.idN) ∷ just (O.arr Open.NN Open.idN Open.fg) ∷ []
_ = refl

_ : O.tyOf Open.Γm (Open.α (O.var 1) (O.var 2)) ∷ O.tyOf Open.Γm (Open.αI (O.var 1) (O.var 2)) ∷ []
    ≡ just (O.arr (Open.NX (O.var 1)) (Open.s0 (O.var 1) (O.var 2)) (Open.s4 (O.var 1) (O.var 2)))
    ∷ just (O.arr (Open.NX (O.var 1)) (Open.s4 (O.var 1) (O.var 2)) (Open.s0 (O.var 1) (O.var 2))) ∷ []
_ = refl

_ : O.tyOf ΓAB Open.cmp ≡ O.tyOf ΓA Open.cmp
_ = refl

------------------------------------------------------------------------
-- The closed construction, over ΓAB, every former with parameter
-- context P = (A, B) and declared heads.

module Closed where
  open C
  import CaTTExp.Binder.Cyl liftSig D1.K₁ as Cy

  cmpC : Tm → Ty → Tm → Tm → Tm
  cmpC f Cc z g = Cy.rwT 0 0 f Cc z g

  vc : Tm → Ty → Tm → Tm → Tm
  vc c Cc z h = Cy.rwT 1 0 c Cc z h

  lwh : Tm → Tm → Tm → Ty → Tm
  lwh h x c Cc = Cy.lwT 0 1 h x c Cc

  tg : Ty → Tm → Ty
  tg A t = arr A t t

  ty2 : Tm → Maybe Ty
  ty2 = tyOf ΓAB′

  -- The two closed ∀s and the comparison maps of LiftExamples.
  Ac Bc fc gc : Tm
  Ac = ℕAᶜ
  Bc = ℕAB
  fc = fAB
  gc = gAB

  -- A top-level term inside an index: its parameter arguments var j
  -- become P's entries bvar 0 j (closed indices contain no var).
  P2 : Sub
  P2 = ⟨⟩ ,ₛ bvar 0 0 ,ₛ bvar 0 1

  iTm : Tm → Tm
  iTm t = t [ P2 ]tm

  iTy : Ty → Ty
  iTy A = A [ P2 ]ty

  -- The tag entry declaring a top-level term as a target (its type
  -- computed by the checker).
  tgtsE : List Tm → Ctx
  tgtsE = go ε
    where
    go : Ctx → List Tm → Ctx
    go Δ []       = Δ
    go Δ (t ∷ ts) = go (Δ ▸ tg (iTy (fromMaybe ⋆ (ty2 t))) (iTm t)) ts

  lenL : List Tm → Nat
  lenL []       = 0
  lenL (_ ∷ ts) = suc (lenL ts)

  -- The bound part (X at entry q, x : A → X) and its θ-tag.
  Tθq : Nat → Ctx
  Tθq q = ε ▸ ⋆ ▸ arr ⋆ (bvar 0 0) (bvar 0 q) ▸ tg ⋆ (bvar 0 q)

  -- A BREP former at pt over P = (A, B), with declared targets ts and
  -- body entries (given the offset of the bound part), at top level
  -- and inside an index.
  occ occI : Kind → List Tm → (Nat → Ctx) → Sub → Tm
  occ  k ts body args = bnd (brep k pt , 2 , lenL ts) 0 (PAB ⧺ tgtsE ts ⧺ body (2 + lenL ts)) (vars 2 ++ₛ args)
  occI k ts body args = bnd (brep k pt , 2 , lenL ts) 0 (PAB ⧺ tgtsE ts ⧺ body (2 + lenL ts)) (P2 ++ₛ args)

  -- The legs of A and B at a model, inside an index.
  legA legB : Tm → Tm → Tm
  legA x y = legOf ℕAᶜ (⟨⟩ ,ₛ bvar 0 0) (⟨⟩ ,ₛ x ,ₛ y)
  legB x y = legOf ℕAB P2 (⟨⟩ ,ₛ x ,ₛ y)

  -- f's and g's Λ entries after the targets.
  fBody gBody : Nat → Ctx
  fBody q = Tθq q ▸ tg ⋆ (iTm Ac) ▸ tg (arr ⋆ (iTm Ac) (bvar 0 q)) (legA (bvar 0 q) (bvar 0 (suc q)))
  gBody q = Tθq q ▸ tg ⋆ (iTm Bc) ▸ tg (arr ⋆ (iTm Bc) (bvar 0 q)) (legB (bvar 0 q) (bvar 0 (suc q)))

  -- β, β⁻ for f and g at a model, inside an index. β_g's output is
  -- g ; π^A_σ ⇒ π^B_σ; its nested occurrences, in order, are the
  -- weight (twice), the ∀, g, the leg π^A_σ and the leg π^B_σ; β⁻
  -- puts the target π^B_σ second. The legs are declared by their
  -- heads (ℕ_A, ℕ_AB) and get β's own argument σ.
  βg βgI βf βfI : Tm → Tm → Tm
  βg  x y = occI kBeta  (Bc ∷ Bc ∷ Ac ∷ gc ∷ Ac ∷ Bc ∷ []) gBody (⟨⟩ ,ₛ x ,ₛ y)
  βgI x y = occI kBetaI (Bc ∷ Bc ∷ Bc ∷ Ac ∷ gc ∷ Ac ∷ []) gBody (⟨⟩ ,ₛ x ,ₛ y)
  βf  x y = occI kBeta  (Ac ∷ Ac ∷ Bc ∷ fc ∷ Bc ∷ Ac ∷ []) fBody (⟨⟩ ,ₛ x ,ₛ y)
  βfI x y = occI kBetaI (Ac ∷ Ac ∷ Ac ∷ Bc ∷ fc ∷ Bc ∷ []) fBody (⟨⟩ ,ₛ x ,ₛ y)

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
      βk βkI βh βhI     : Tm → Tm → Tm
      lW lV             : Tm → Tm → Tm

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
      Wi Vi hi ki x y πW πV : Tm
      Wi = iTm Wc
      Vi = iTm Vc
      hi = iTm hc
      ki = iTm kc
      x  = bvar 0 q
      y  = bvar 0 (suc q)
      πW = lW x y
      πV = lV x y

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
            b2 = lwh hi Wi (βk x y) (arr (arr ⋆ Vi x) (cmpC ki (arr ⋆ Vi Wi) x πW) πV)
            c12  = vc b1 (arr NX s0 s1) s2 b2
            c123 = vc c12 (arr NX s0 s2) πW (βh x y)
        in vc c123 (arr NX s0 πW) s4 (luI Wi x πW)
      αI =
        let b3 = lwh hi Wi (βkI x y) (arr (arr ⋆ Vi x) πV (cmpC ki (arr ⋆ Vi Wi) x πW))
            b4 = assocI (⟨⟩ ,ₛ Wi ,ₛ Vi ,ₛ hi ,ₛ Wi ,ₛ ki ,ₛ x ,ₛ πW)
            c12  = vc (lu Wi x πW) (arr NX s4 πW) s2 (βhI x y)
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

  sideA sideB : Side
  sideA = record { Wc = Ac ; Vc = Bc ; hc = fc ; kc = gc
                 ; βk = βg ; βkI = βgI ; βh = βf ; βhI = βfI ; lW = legA ; lV = legB }
  sideB = record { Wc = Bc ; Vc = Ac ; hc = gc ; kc = fc
                 ; βk = βf ; βkI = βfI ; βh = βg ; βhI = βgI ; lW = legB ; lV = legA }

  module SA = OnSide sideA
  module SB = OnSide sideB

open Closed using (ty2)
module SA = Closed.SA
module SB = Closed.SB

-- f ; g ⇒ id_A and id_A ⇒ f ; g.
_ : ty2 SA.cmp ∷ ty2 SA.cmpI ∷ []
    ≡ just (C.arr SA.WW SA.hk SA.idW) ∷ just (C.arr SA.WW SA.idW SA.hk) ∷ []
_ = refl

-- g ; f ⇒ id_B and id_B ⇒ g ; f.
_ : ty2 SB.cmp ∷ ty2 SB.cmpI ∷ []
    ≡ just (C.arr SB.WW SB.hk SB.idW) ∷ just (C.arr SB.WW SB.idW SB.hk) ∷ []
_ = refl

-- The composites are composites of f and g of LiftExamples, at A and B.
_ : SA.hk ∷ SB.hk ∷ []
    ≡ Closed.cmpC fAB (C.arr C.⋆ ℕAᶜ ℕAB) ℕAᶜ gAB ∷ Closed.cmpC gAB (C.arr C.⋆ ℕAB ℕAᶜ) ℕAB fAB ∷ []
_ = refl

-- Each piece has its expected type (η⁻, Λ on the cell, η).
_ : ty2 SA.ηIhk ∷ ty2 SA.lamα ∷ ty2 SA.ηid ∷ []
    ≡ just (C.arr SA.WW SA.hk SA.L0) ∷ just (C.arr SA.WW SA.L0 SA.L4) ∷ just (C.arr SA.WW SA.L4 SA.idW) ∷ []
_ = refl

-- Unclosed, the closed composites are exactly the open ones.
_ : uTm SA.cmp ∷ uTm SA.cmpI ∷ uTm SB.cmp ∷ uTm SB.cmpI ∷ []
    ≡ Open.cmp ∷ Open.cmpI ∷ Open.cmp ∷ Open.cmpI ∷ []
_ = refl
