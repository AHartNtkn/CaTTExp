------------------------------------------------------------------------
-- Composition and inverses of shape maps (ledger E16, increment 2b).
--
-- `MapFacts θ`: a shape map θ acts on all chains by f c = Σ c_k θ(k)
-- (CaTTExp.Strict.NuMap.LinHom.hom); f is additive, commutes with
-- ∂⁺/∂⁻ in the form f∂⁺a + ∂⁻fa = f∂⁻a + ∂⁺fa, with the projections
-- onto each degree, and preserves the augmentation.
--
-- `ψ ∘M θ`: the composite S → T → U, matrix θ(k) ↦ f_ψ(θ(k)). Its
-- ChainQ is obtained from θ's ChainQ pushed through f_ψ and ψ's chain
-- condition at θ(k), by cancellation in ℕ-chains.
--
-- `invM θ ψ linv rinv`: if the matrix ψ is a two-sided inverse of θ on
-- chains (f_ψ ∘ f_θ = id and f_θ ∘ f_ψ = id), then ψ is a shape map
-- T → S: its three checks follow from θ's by injectivity of f_θ. So an
-- isomorphism of shapes needs only its forward checks.
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Compose where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega using (_≤_; s≤s; _<_)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at; unit)
open import CaTTExp.Strict.BasisCheck using (mapV; at-map; lin-lin)
open import CaTTExp.Strict.NuMap using (module LinHom; Hom)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap)
open import CaTTExp.Strict.GrayTensor.Assoc using (lin-unit; augm-unit)
open import CaTTExp.Strict.GrayTensor.ShapeMaps using (prj-unit)

private
  swap4 : ∀ {m} (x y z w : Vec Nat m) → (x +c y) +c (z +c w) ≡ (x +c z) +c (y +c w)
  swap4 x y z w =
    trans (+c-assoc x y (z +c w))
      (trans (cong (x +c_) (trans (sym (+c-assoc y z w)) (trans (cong (_+c w) (+c-comm y z)) (+c-assoc z y w))))
             (sym (+c-assoc x z (y +c w))))

------------------------------------------------------------------------
-- The action of a shape map on chains.

module MapFacts {S T : Shape} (θ : ShapeMap S T) where
  private
    module S = Shape S
    module T = Shape T
    module SB = Basis S.B
    module TB = Basis T.B
    Q = ShapeMap.Q θ
    h = LinHom.hom S.B T.B Q (ShapeMap.ch θ) (ShapeMap.dq θ) (ShapeMap.aq θ)

  f : Chn S.N → Chn T.N
  f c = lin c Q

  f-+ : ∀ a b → f (a +c b) ≡ f a +c f b
  f-+ a b = lin-+ a b Q

  f-∂ : ∀ a → f (lin a SB.bplus) +c lin (f a) TB.bminus ≡ f (lin a SB.bminus) +c lin (f a) TB.bplus
  f-∂ = Hom.f-∂ h

  f-π : ∀ j a → f (prj j SB.gdeg a) ≡ prj j TB.gdeg (f a)
  f-π = Hom.f-π h

  f-aug : ∀ a → augm TB.gdeg (f a) ≡ augm SB.gdeg a
  f-aug = Hom.f-aug h

------------------------------------------------------------------------
-- Composition.

module CompM {S T U : Shape} (ψ : ShapeMap T U) (θ : ShapeMap S T) where
  private
    module S = Shape S
    module SB = Basis S.B
    module TB = Basis (Shape.B T)
    module UB = Basis (Shape.B U)
    module Fθ = MapFacts θ
    module Fψ = MapFacts ψ
    Qθ = ShapeMap.Q θ
    Qψ = ShapeMap.Q ψ

  Qc : Vec (Chn (Shape.N U)) S.N
  Qc = mapV Fψ.f Qθ

  lin-Qc : ∀ c → lin c Qc ≡ Fψ.f (Fθ.f c)
  lin-Qc c = sym (lin-lin c Qθ Qψ)

  at-Qc : ∀ i → at 0c Qc i ≡ Fψ.f (at 0c Qθ i)
  at-Qc i = at-map Fψ.f 0c 0c (lin-0 Qψ) Qθ i

  ch : LinHom.ChainQ S.B (Shape.B U) Qc
  ch i l =
    trans (cong₂ _+c_ (lin-Qc (at 0c SB.bplus i)) (cong (λ v → lin v UB.bminus) (at-Qc i)))
      (trans core
        (sym (cong₂ _+c_ (lin-Qc (at 0c SB.bminus i)) (cong (λ v → lin v UB.bplus) (at-Qc i)))))
    where
    a = at 0c Qθ i
    P = Fθ.f (at 0c SB.bplus i)
    M = Fθ.f (at 0c SB.bminus i)
    ∂⁺a = lin a TB.bplus
    ∂⁻a = lin a TB.bminus
    ∂⁺ψa = lin (Fψ.f a) UB.bplus
    ∂⁻ψa = lin (Fψ.f a) UB.bminus
    ψθ : Fψ.f P +c Fψ.f ∂⁻a ≡ Fψ.f M +c Fψ.f ∂⁺a
    ψθ = trans (sym (Fψ.f-+ P ∂⁻a)) (trans (cong Fψ.f (ShapeMap.ch θ i l)) (Fψ.f-+ M ∂⁺a))
    w = Fψ.f ∂⁻a +c Fψ.f ∂⁺a
    core : Fψ.f P +c ∂⁻ψa ≡ Fψ.f M +c ∂⁺ψa
    core = +c-cancel _ _ w
      (trans (swap4 (Fψ.f P) ∂⁻ψa (Fψ.f ∂⁻a) (Fψ.f ∂⁺a))
      (trans (cong₂ _+c_ ψθ (+c-comm ∂⁻ψa (Fψ.f ∂⁺a)))
      (trans (cong ((Fψ.f M +c Fψ.f ∂⁺a) +c_) (Fψ.f-∂ a))
      (trans (cong ((Fψ.f M +c Fψ.f ∂⁺a) +c_) (+c-comm (Fψ.f ∂⁻a) ∂⁺ψa))
      (trans (swap4 (Fψ.f M) (Fψ.f ∂⁺a) ∂⁺ψa (Fψ.f ∂⁻a))
             (cong ((Fψ.f M +c ∂⁺ψa) +c_) (+c-comm (Fψ.f ∂⁺a) (Fψ.f ∂⁻a))))))))

  dq : LinHom.DegQ S.B (Shape.B U) Qc
  dq i l =
    trans (cong (prj (at 0 SB.gdeg i) UB.gdeg) (at-Qc i))
      (trans (sym (Fψ.f-π (at 0 SB.gdeg i) (at 0c Qθ i)))
        (trans (cong Fψ.f (ShapeMap.dq θ i l)) (sym (at-Qc i))))

  aq : LinHom.AugQ S.B (Shape.B U) Qc
  aq i l = trans (cong (augm UB.gdeg) (at-Qc i)) (trans (Fψ.f-aug (at 0c Qθ i)) (ShapeMap.aq θ i l))

infixr 9 _∘M_
_∘M_ : ∀ {S T U} → ShapeMap T U → ShapeMap S T → ShapeMap S U
ShapeMap.Q  (ψ ∘M θ) = CompM.Qc ψ θ
ShapeMap.ch (ψ ∘M θ) = CompM.ch ψ θ
ShapeMap.dq (ψ ∘M θ) = CompM.dq ψ θ
ShapeMap.aq (ψ ∘M θ) = CompM.aq ψ θ

------------------------------------------------------------------------
-- Inverses.

module InvM {S T : Shape} (θ : ShapeMap S T) (ψ : Vec (Chn (Shape.N S)) (Shape.N T))
            (linv : ∀ c → lin (lin c (ShapeMap.Q θ)) ψ ≡ c)
            (rinv : ∀ d → lin (lin d ψ) (ShapeMap.Q θ) ≡ d) where
  private
    module SB = Basis (Shape.B S)
    module TB = Basis (Shape.B T)
    module Fθ = MapFacts θ
    g : Chn (Shape.N T) → Chn (Shape.N S)
    g d = lin d ψ

  inj : ∀ {c c′} → Fθ.f c ≡ Fθ.f c′ → c ≡ c′
  inj {c} {c′} e = trans (sym (linv c)) (trans (cong g e) (linv c′))

  θa : ∀ i → i < Shape.N T → Fθ.f (at 0c ψ i) ≡ unit i
  θa i l = trans (cong Fθ.f (sym (lin-unit i l ψ))) (rinv (unit i))

  ch : LinHom.ChainQ (Shape.B T) (Shape.B S) ψ
  ch i l = inj
    (trans (Fθ.f-+ (g b⁺) ∂⁻a)
    (trans (cong (_+c Fθ.f ∂⁻a) (rinv b⁺))
    (trans (+c-comm b⁺ (Fθ.f ∂⁻a))
    (trans (sym E)
    (trans (+c-comm (Fθ.f ∂⁺a) b⁻)
    (trans (cong (_+c Fθ.f ∂⁺a) (sym (rinv b⁻)))
           (sym (Fθ.f-+ (g b⁻) ∂⁺a))))))))
    where
    a = at 0c ψ i
    b⁺ = at 0c TB.bplus i
    b⁻ = at 0c TB.bminus i
    ∂⁺a = lin a SB.bplus
    ∂⁻a = lin a SB.bminus
    bd : ∀ vs → lin (Fθ.f a) vs ≡ at 0c vs i
    bd vs = trans (cong (λ v → lin v vs) (θa i l)) (lin-unit i l vs)
    E : Fθ.f ∂⁺a +c b⁻ ≡ Fθ.f ∂⁻a +c b⁺
    E = trans (cong (Fθ.f ∂⁺a +c_) (sym (bd TB.bminus)))
          (trans (Fθ.f-∂ a) (cong (Fθ.f ∂⁻a +c_) (bd TB.bplus)))

  dq : LinHom.DegQ (Shape.B T) (Shape.B S) ψ
  dq i l = inj
    (trans (Fθ.f-π (at 0 TB.gdeg i) (at 0c ψ i))
    (trans (cong (prj (at 0 TB.gdeg i) TB.gdeg) (θa i l))
    (trans (prj-unit TB.gdeg i (at 0 TB.gdeg i) l refl) (sym (θa i l)))))

  aq : LinHom.AugQ (Shape.B T) (Shape.B S) ψ
  aq i l = trans (sym (Fθ.f-aug (at 0c ψ i)))
             (trans (cong (augm TB.gdeg) (θa i l)) (augm-unit TB.gdeg i l))

invM : ∀ {S T} (θ : ShapeMap S T) (ψ : Vec (Chn (Shape.N S)) (Shape.N T)) →
       (∀ c → lin (lin c (ShapeMap.Q θ)) ψ ≡ c) → (∀ d → lin (lin d ψ) (ShapeMap.Q θ) ≡ d) →
       ShapeMap T S
ShapeMap.Q  (invM θ ψ li ri) = ψ
ShapeMap.ch (invM θ ψ li ri) = InvM.ch θ ψ li ri
ShapeMap.dq (invM θ ψ li ri) = InvM.dq θ ψ li ri
ShapeMap.aq (invM θ ψ li ri) = InvM.aq θ ψ li ri
