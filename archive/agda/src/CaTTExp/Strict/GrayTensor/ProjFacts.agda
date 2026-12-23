------------------------------------------------------------------------
-- Identities between the projections of tensors, on chains (ledger
-- E16, increment 4).
--
-- With πL(u ⊗ v) = ε(v)·u and πR(u ⊗ v) = ε(u)·v (`projL-f′`,
-- `projR-f′`):
--   natL-L : πL ∘ (θ ⊗ id) = θ ∘ πL        natL-R : πR ∘ (θ ⊗ id) = πR
--   natR-L : πL ∘ (id ⊗ φ) = πL            natR-R : πR ∘ (id ⊗ φ) = φ ∘ πR
--   as-1   : πL ∘ πL = πL ∘ α              ((S ⊗ T) ⊗ U → S)
--   as-2   : πR ∘ πL = πL ∘ πR ∘ α         (→ T)
--   as-3   : πR = πR ∘ πR ∘ α              (→ U)
--   un-l   : πR ∘ λ = id                    un-r : πL ∘ ρ = id
-- The two- and three-fold statements are checked on tensors of chains
-- and extended to all chains through the unit chains (`tensor-ext`,
-- `tensor3-ext`). Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.ProjFacts where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Steiner.Arith using (*-comm)
open import Agda.Builtin.Nat using (_*_)
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at; unit)
open import CaTTExp.Strict.BasisCheck using (mapV; lin-⊙)
open import CaTTExp.Strict.TensorBasis
open import CaTTExp.Strict.Cylinder using (lin-units)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap)
open import CaTTExp.Strict.GrayTensor.ShapeMaps
open import CaTTExp.Strict.GrayTensor.Assoc using (module Assoc)
open import CaTTExp.Strict.GrayTensor.Unitors
open import CaTTExp.Strict.GrayTensor.Compose
open import CaTTExp.Strict.GrayTensor.Inverses using (module LeftInv; module RightInv; module AssocInv)
open import CaTTExp.Strict.GrayTensor.Functor using (module TF; comp-f; lin-ext)
open import CaTTExp.Strict.GrayTensor.Bang

------------------------------------------------------------------------
-- Scalars.

⊙-cons : ∀ {m} a x (u : Vec Nat m) → a ⊙ (x ∷ u) ≡ (a * x) ∷ (a ⊙ u)
⊙-cons zero    x u = refl
⊙-cons (suc a) x u = cong ((x ∷ u) +c_) (⊙-cons a x u)

mul-sc : ∀ {m} (u : Vec Nat m) a → mapV (λ x → x * a) u ≡ a ⊙ u
mul-sc []      a = sym (⊙-nil a)
  where
  ⊙-nil : ∀ a → a ⊙ [] ≡ []
  ⊙-nil zero    = refl
  ⊙-nil (suc a) = cong ([] +c_) (⊙-nil a)
mul-sc (x ∷ u) a = trans (cong₂ _∷_ (*-comm x a) (mul-sc u a)) (sym (⊙-cons a x u))

⊙⊙ : ∀ {m} a b (u : Vec Nat m) → a ⊙ (b ⊙ u) ≡ (a * b) ⊙ u
⊙⊙ zero    b u = refl
⊙⊙ (suc a) b u = trans (cong ((b ⊙ u) +c_) (⊙⊙ a b u)) (sym (⊙-+ b (a * b) u))

1⊙ : ∀ {m} (u : Vec Nat m) → 1 ⊙ u ≡ u
1⊙ u = trans (+c-comm u 0c) (+c-id u)

------------------------------------------------------------------------
-- Projections on tensors of chains.

projL-f′ : ∀ S T (u : Chn (Shape.N S)) (v : Chn (Shape.N T)) →
           MapFacts.f {S ⊗S T} {S} (projL S T) (flatA (Basis.gdeg (Shape.B S)) (outer u v))
           ≡ augm (Basis.gdeg (Shape.B T)) v ⊙ u
projL-f′ S T u v = trans (projL-f S T u v) (mul-sc u (augm (Basis.gdeg (Shape.B T)) v))

projR-f′ : ∀ S T (u : Chn (Shape.N S)) (v : Chn (Shape.N T)) →
           MapFacts.f {S ⊗S T} {T} (projR S T) (flatA (Basis.gdeg (Shape.B S)) (outer u v))
           ≡ augm (Basis.gdeg (Shape.B S)) u ⊙ v
projR-f′ = projR-f

aug⊗ : ∀ S T (u : Chn (Shape.N S)) (v : Chn (Shape.N T)) →
       augm (Basis.gdeg (Shape.B (S ⊗S T))) (flatA (Basis.gdeg (Shape.B S)) (outer u v))
       ≡ augm (Basis.gdeg (Shape.B S)) u * augm (Basis.gdeg (Shape.B T)) v
aug⊗ S T u v = trans (TensorLay.augm-flat (Shape.B S) (Shape.B T) (outer u v))
                     (augM-outer (Basis.gdeg (Shape.B S)) (Basis.gdeg (Shape.B T)) u v)

------------------------------------------------------------------------
-- Extension from tensors of chains.

tensor-ext : ∀ {S T V} (A B : ShapeMap (S ⊗S T) V) →
             (∀ u v → MapFacts.f {S ⊗S T} {V} A (flatA (Basis.gdeg (Shape.B S)) (outer u v))
                    ≡ MapFacts.f {S ⊗S T} {V} B (flatA (Basis.gdeg (Shape.B S)) (outer u v))) →
             ∀ c → MapFacts.f {S ⊗S T} {V} A c ≡ MapFacts.f {S ⊗S T} {V} B c
tensor-ext {S} {T} {V} A B h c = lin-ext (ShapeMap.Q A) (ShapeMap.Q B) on-unit c
  where
  on-unit : ∀ i → i < Shape.N S * Shape.N T → lin (unit i) (ShapeMap.Q A) ≡ lin (unit i) (ShapeMap.Q B)
  on-unit i l =
    trans (cong (MapFacts.f {S ⊗S T} {V} A) (sym G.fl))
      (trans (h (unit G.k) (unit G.m)) (cong (MapFacts.f {S ⊗S T} {V} B) G.fl))
    where module G = TensorM.Gen (idM S) (idM T) i l

tensor3-ext : ∀ {S T U V} (A B : ShapeMap ((S ⊗S T) ⊗S U) V) →
              (∀ u v w → MapFacts.f {(S ⊗S T) ⊗S U} {V} A (flatA (Basis.gdeg (Shape.B (S ⊗S T))) (outer (flatA (Basis.gdeg (Shape.B S)) (outer u v)) w))
                       ≡ MapFacts.f {(S ⊗S T) ⊗S U} {V} B (flatA (Basis.gdeg (Shape.B (S ⊗S T))) (outer (flatA (Basis.gdeg (Shape.B S)) (outer u v)) w))) →
              ∀ c → MapFacts.f {(S ⊗S T) ⊗S U} {V} A c ≡ MapFacts.f {(S ⊗S T) ⊗S U} {V} B c
tensor3-ext {S} {T} {U} {V} A B h c = lin-ext (ShapeMap.Q A) (ShapeMap.Q B) on-unit c
  where
  on-unit : ∀ i → i < (Shape.N S * Shape.N T) * Shape.N U → lin (unit i) (ShapeMap.Q A) ≡ lin (unit i) (ShapeMap.Q B)
  on-unit i l =
    trans (cong (MapFacts.f {(S ⊗S T) ⊗S U} {V} A) G.e-i)
      (trans (h (unit G.k) (unit G.l) (unit G.m)) (cong (MapFacts.f {(S ⊗S T) ⊗S U} {V} B) (sym G.e-i)))
    where module G = Assoc.Gen3 S T U i l

------------------------------------------------------------------------
-- Naturality of the projections.

module NatProj {S S′ T T′ : Shape} where
  private
    gS  = Basis.gdeg (Shape.B S)
    gS′ = Basis.gdeg (Shape.B S′)
    gT  = Basis.gdeg (Shape.B T)
    gT′ = Basis.gdeg (Shape.B T′)

  natL-L : (θ : ShapeMap S S′) → ∀ c →
           MapFacts.f {S ⊗S T} {S′} (_∘M_ {S ⊗S T} {S′ ⊗S T} {S′} (projL S′ T) (_⊗M_ {S} {S′} {T} {T} θ (idM T))) c
           ≡ MapFacts.f {S ⊗S T} {S′} (_∘M_ {S ⊗S T} {S} {S′} θ (projL S T)) c
  natL-L θ = tensor-ext {S} {T} {S′} (_∘M_ {S ⊗S T} {S′ ⊗S T} {S′} (projL S′ T) (_⊗M_ {S} {S′} {T} {T} θ (idM T))) (_∘M_ {S ⊗S T} {S} {S′} θ (projL S T)) λ u v →
    trans (comp-f {S ⊗S T} {S′ ⊗S T} {S′} (projL S′ T) (_⊗M_ {S} {S′} {T} {T} θ (idM T)) (flatA gS (outer u v)))
      (trans (cong (MapFacts.f {S′ ⊗S T} {S′} (projL S′ T))
                   (trans (TF.f⊗-outer {S} {S′} {T} {T} θ (idM T) u v)
                          (cong (λ b → flatA gS′ (outer (MapFacts.f {S} {S′} θ u) b)) (lin-units v))))
        (trans (projL-f′ S′ T (MapFacts.f {S} {S′} θ u) v)
          (sym (trans (comp-f {S ⊗S T} {S} {S′} θ (projL S T) (flatA gS (outer u v)))
                 (trans (cong (MapFacts.f {S} {S′} θ) (projL-f′ S T u v))
                        (lin-⊙ (augm gT v) u (ShapeMap.Q θ)))))))

  natL-R : (θ : ShapeMap S S′) → ∀ c →
           MapFacts.f {S ⊗S T} {T} (_∘M_ {S ⊗S T} {S′ ⊗S T} {T} (projR S′ T) (_⊗M_ {S} {S′} {T} {T} θ (idM T))) c
           ≡ MapFacts.f {S ⊗S T} {T} (projR S T) c
  natL-R θ = tensor-ext {S} {T} {T} (_∘M_ {S ⊗S T} {S′ ⊗S T} {T} (projR S′ T) (_⊗M_ {S} {S′} {T} {T} θ (idM T))) (projR S T) λ u v →
    trans (comp-f {S ⊗S T} {S′ ⊗S T} {T} (projR S′ T) (_⊗M_ {S} {S′} {T} {T} θ (idM T)) (flatA gS (outer u v)))
      (trans (cong (MapFacts.f {S′ ⊗S T} {T} (projR S′ T))
                   (trans (TF.f⊗-outer {S} {S′} {T} {T} θ (idM T) u v)
                          (cong (λ b → flatA gS′ (outer (MapFacts.f {S} {S′} θ u) b)) (lin-units v))))
        (trans (projR-f′ S′ T (MapFacts.f {S} {S′} θ u) v)
          (trans (cong (_⊙ v) (MapFacts.f-aug θ u)) (sym (projR-f′ S T u v)))))

  natR-L : (φ : ShapeMap T T′) → ∀ c →
           MapFacts.f {S ⊗S T} {S} (_∘M_ {S ⊗S T} {S ⊗S T′} {S} (projL S T′) (_⊗M_ {S} {S} {T} {T′} (idM S) φ)) c
           ≡ MapFacts.f {S ⊗S T} {S} (projL S T) c
  natR-L φ = tensor-ext {S} {T} {S} (_∘M_ {S ⊗S T} {S ⊗S T′} {S} (projL S T′) (_⊗M_ {S} {S} {T} {T′} (idM S) φ)) (projL S T) λ u v →
    trans (comp-f {S ⊗S T} {S ⊗S T′} {S} (projL S T′) (_⊗M_ {S} {S} {T} {T′} (idM S) φ) (flatA gS (outer u v)))
      (trans (cong (MapFacts.f {S ⊗S T′} {S} (projL S T′))
                   (trans (TF.f⊗-outer {S} {S} {T} {T′} (idM S) φ u v)
                          (cong (λ a → flatA gS (outer a (MapFacts.f {T} {T′} φ v))) (lin-units u))))
        (trans (projL-f′ S T′ u (MapFacts.f {T} {T′} φ v))
          (trans (cong (_⊙ u) (MapFacts.f-aug φ v)) (sym (projL-f′ S T u v)))))

  natR-R : (φ : ShapeMap T T′) → ∀ c →
           MapFacts.f {S ⊗S T} {T′} (_∘M_ {S ⊗S T} {S ⊗S T′} {T′} (projR S T′) (_⊗M_ {S} {S} {T} {T′} (idM S) φ)) c
           ≡ MapFacts.f {S ⊗S T} {T′} (_∘M_ {S ⊗S T} {T} {T′} φ (projR S T)) c
  natR-R φ = tensor-ext {S} {T} {T′} (_∘M_ {S ⊗S T} {S ⊗S T′} {T′} (projR S T′) (_⊗M_ {S} {S} {T} {T′} (idM S) φ)) (_∘M_ {S ⊗S T} {T} {T′} φ (projR S T)) λ u v →
    trans (comp-f {S ⊗S T} {S ⊗S T′} {T′} (projR S T′) (_⊗M_ {S} {S} {T} {T′} (idM S) φ) (flatA gS (outer u v)))
      (trans (cong (MapFacts.f {S ⊗S T′} {T′} (projR S T′))
                   (trans (TF.f⊗-outer {S} {S} {T} {T′} (idM S) φ u v)
                          (cong (λ a → flatA gS (outer a (MapFacts.f {T} {T′} φ v))) (lin-units u))))
        (trans (projR-f′ S T′ u (MapFacts.f {T} {T′} φ v))
          (sym (trans (comp-f {S ⊗S T} {T} {T′} φ (projR S T) (flatA gS (outer u v)))
                 (trans (cong (MapFacts.f {T} {T′} φ) (projR-f′ S T u v))
                        (lin-⊙ (augm gS u) v (ShapeMap.Q φ)))))))

------------------------------------------------------------------------
-- Projections and the associator.

module AssocProj (S T U : Shape) where
  private
    gS = Basis.gdeg (Shape.B S)
    gT = Basis.gdeg (Shape.B T)
    gU = Basis.gdeg (Shape.B U)
    gST = Basis.gdeg (Shape.B (S ⊗S T))
    gTU = Basis.gdeg (Shape.B (T ⊗S U))
    a = Assoc.assocM S T U
    SU = (S ⊗S T) ⊗S U
    flat3 : Chn (Shape.N S) → Chn (Shape.N T) → Chn (Shape.N U) → Chn ((Shape.N S * Shape.N T) * Shape.N U)
    flat3 u v w = flatA gST (outer (flatA gS (outer u v)) w)

    α-on : ∀ u v w → MapFacts.f {SU} {S ⊗S (T ⊗S U)} a (flat3 u v w) ≡ flatA gS (outer u (flatA gT (outer v w)))
    α-on u v w = trans (AssocInv.linα S T U (flat3 u v w)) (Assoc.α-tri S T U u v w)

    -- πL and πR commute with scalars
    sL : ∀ {A B} n (c : Chn (Shape.N A * Shape.N B)) → MapFacts.f {A ⊗S B} {A} (projL A B) (n ⊙ c) ≡ n ⊙ MapFacts.f {A ⊗S B} {A} (projL A B) c
    sL {A} {B} n c = lin-⊙ n c (ShapeMap.Q (projL A B))
    sR : ∀ {A B} n (c : Chn (Shape.N A * Shape.N B)) → MapFacts.f {A ⊗S B} {B} (projR A B) (n ⊙ c) ≡ n ⊙ MapFacts.f {A ⊗S B} {B} (projR A B) c
    sR {A} {B} n c = lin-⊙ n c (ShapeMap.Q (projR A B))

  as-1 : ∀ c → MapFacts.f {SU} {S} (_∘M_ {SU} {S ⊗S T} {S} (projL S T) (projL (S ⊗S T) U)) c
             ≡ MapFacts.f {SU} {S} (_∘M_ {SU} {S ⊗S (T ⊗S U)} {S} (projL S (T ⊗S U)) a) c
  as-1 = tensor3-ext {S} {T} {U} {S} (_∘M_ {SU} {S ⊗S T} {S} (projL S T) (projL (S ⊗S T) U)) (_∘M_ {SU} {S ⊗S (T ⊗S U)} {S} (projL S (T ⊗S U)) a) λ u v w →
    trans (comp-f {SU} {S ⊗S T} {S} (projL S T) (projL (S ⊗S T) U) (flat3 u v w))
      (trans (cong (MapFacts.f {S ⊗S T} {S} (projL S T)) (projL-f′ (S ⊗S T) U (flatA gS (outer u v)) w))
        (trans (sL {S} {T} (augm gU w) (flatA gS (outer u v)))
          (trans (cong (augm gU w ⊙_) (projL-f′ S T u v))
            (trans (⊙⊙ (augm gU w) (augm gT v) u)
              (sym (trans (comp-f {SU} {S ⊗S (T ⊗S U)} {S} (projL S (T ⊗S U)) a (flat3 u v w))
                     (trans (cong (MapFacts.f {S ⊗S (T ⊗S U)} {S} (projL S (T ⊗S U))) (α-on u v w))
                       (trans (projL-f′ S (T ⊗S U) u (flatA gT (outer v w)))
                              (cong (_⊙ u) (trans (aug⊗ T U v w) (*-comm (augm gT v) (augm gU w))))))))))))

  as-2 : ∀ c → MapFacts.f {SU} {T} (_∘M_ {SU} {S ⊗S T} {T} (projR S T) (projL (S ⊗S T) U)) c
             ≡ MapFacts.f {SU} {T} (_∘M_ {SU} {T ⊗S U} {T} (projL T U) (_∘M_ {SU} {S ⊗S (T ⊗S U)} {T ⊗S U} (projR S (T ⊗S U)) a)) c
  as-2 = tensor3-ext {S} {T} {U} {T} (_∘M_ {SU} {S ⊗S T} {T} (projR S T) (projL (S ⊗S T) U)) (_∘M_ {SU} {T ⊗S U} {T} (projL T U) (_∘M_ {SU} {S ⊗S (T ⊗S U)} {T ⊗S U} (projR S (T ⊗S U)) a)) λ u v w →
    trans (comp-f {SU} {S ⊗S T} {T} (projR S T) (projL (S ⊗S T) U) (flat3 u v w))
      (trans (cong (MapFacts.f {S ⊗S T} {T} (projR S T)) (projL-f′ (S ⊗S T) U (flatA gS (outer u v)) w))
        (trans (sR {S} {T} (augm gU w) (flatA gS (outer u v)))
          (trans (cong (augm gU w ⊙_) (projR-f′ S T u v))
            (trans (⊙⊙ (augm gU w) (augm gS u) v)
              (sym (trans (comp-f {SU} {T ⊗S U} {T} (projL T U) (_∘M_ {SU} {S ⊗S (T ⊗S U)} {T ⊗S U} (projR S (T ⊗S U)) a) (flat3 u v w))
                     (trans (cong (MapFacts.f {T ⊗S U} {T} (projL T U))
                                  (trans (comp-f {SU} {S ⊗S (T ⊗S U)} {T ⊗S U} (projR S (T ⊗S U)) a (flat3 u v w))
                                    (trans (cong (MapFacts.f {S ⊗S (T ⊗S U)} {T ⊗S U} (projR S (T ⊗S U))) (α-on u v w))
                                           (projR-f′ S (T ⊗S U) u (flatA gT (outer v w))))))
                       (trans (sL {T} {U} (augm gS u) (flatA gT (outer v w)))
                         (trans (cong (augm gS u ⊙_) (projL-f′ T U v w))
                           (trans (⊙⊙ (augm gS u) (augm gU w) v)
                                  (cong (_⊙ v) (*-comm (augm gS u) (augm gU w)))))))))))))

  as-3 : ∀ c → MapFacts.f {SU} {U} (projR (S ⊗S T) U) c
             ≡ MapFacts.f {SU} {U} (_∘M_ {SU} {T ⊗S U} {U} (projR T U) (_∘M_ {SU} {S ⊗S (T ⊗S U)} {T ⊗S U} (projR S (T ⊗S U)) a)) c
  as-3 = tensor3-ext {S} {T} {U} {U} (projR (S ⊗S T) U) (_∘M_ {SU} {T ⊗S U} {U} (projR T U) (_∘M_ {SU} {S ⊗S (T ⊗S U)} {T ⊗S U} (projR S (T ⊗S U)) a)) λ u v w →
    trans (projR-f′ (S ⊗S T) U (flatA gS (outer u v)) w)
      (trans (cong (_⊙ w) (aug⊗ S T u v))
        (sym (trans (comp-f {SU} {T ⊗S U} {U} (projR T U) (_∘M_ {SU} {S ⊗S (T ⊗S U)} {T ⊗S U} (projR S (T ⊗S U)) a) (flat3 u v w))
               (trans (cong (MapFacts.f {T ⊗S U} {U} (projR T U))
                            (trans (comp-f {SU} {S ⊗S (T ⊗S U)} {T ⊗S U} (projR S (T ⊗S U)) a (flat3 u v w))
                              (trans (cong (MapFacts.f {S ⊗S (T ⊗S U)} {T ⊗S U} (projR S (T ⊗S U))) (α-on u v w))
                                     (projR-f′ S (T ⊗S U) u (flatA gT (outer v w))))))
                 (trans (sR {T} {U} (augm gS u) (flatA gT (outer v w)))
                   (trans (cong (augm gS u ⊙_) (projR-f′ T U v w))
                          (⊙⊙ (augm gS u) (augm gT v) w)))))))

------------------------------------------------------------------------
-- Projections and the unitors.

un-l : ∀ T (c : Chn (Shape.N T)) →
       MapFacts.f {T} {T} (_∘M_ {T} {pointS ⊗S T} {T} (projR pointS T) (Left.lunitM T)) c ≡ c
un-l T c =
  trans (comp-f {T} {pointS ⊗S T} {T} (projR pointS T) (Left.lunitM T) c)
    (trans (cong (MapFacts.f {pointS ⊗S T} {T} (projR pointS T)) (LeftInv.linλ T c))
      (trans (projR-f′ pointS T (unit 0) c) (1⊙ c)))

un-r : ∀ S (c : Chn (Shape.N S)) →
       MapFacts.f {S} {S} (_∘M_ {S} {S ⊗S pointS} {S} (projL S pointS) (Right.runitM S)) c ≡ c
un-r S c =
  trans (comp-f {S} {S ⊗S pointS} {S} (projL S pointS) (Right.runitM S) c)
    (trans (cong (MapFacts.f {S ⊗S pointS} {S} (projL S pointS)) (RightInv.linρ S c))
      (trans (projL-f′ S pointS c (unit 0)) (1⊙ c)))
