------------------------------------------------------------------------
-- Functoriality of ⊗ on shape maps and naturality of α, λ, ρ, on
-- chains (ledger E16, increment 2b, part 2).
--
-- All statements are about the actions on chains (`MapFacts.f`), which
-- determine their matrices (a matrix is its action on unit chains,
-- `lin-ext`); the proof fields of a ShapeMap are not compared.
--
--   * `f⊗-outer`: (θ ⊗ φ)(u ⊗ v) = θ(u) ⊗ φ(v) for all chains u, v;
--   * `∘M-idl`, `∘M-idr`, `∘M-assoc`: identity and associativity of
--     composition of shape maps;
--   * `⊗-id`: id ⊗ id = id;  `Funct.⊗-comp`: (ψ∘θ) ⊗ (ψ′∘φ) = (ψ⊗ψ′) ∘ (θ⊗φ);
--   * `λ-nat`, `ρ-nat`: (id_pt ⊗ φ) ∘ λ = λ ∘ φ and (θ ⊗ id_pt) ∘ ρ = ρ ∘ θ;
--   * `ANat.α-nat`: α′ ∘ ((θ ⊗ φ) ⊗ χ) = (θ ⊗ (φ ⊗ χ)) ∘ α (α′ at the
--     target shapes).
-- Implicit shape arguments are given explicitly in the statements:
-- left to unification, Agda tries to invert Shape.N on tensor shapes and
-- does not finish. Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Functor where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at; unit)
open import CaTTExp.Strict.BasisCheck using (mapV; lin-⊙; lin-lin)
open import CaTTExp.Strict.TensorBasis
open import CaTTExp.Strict.Cylinder using (units; lin-units)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap)
open import CaTTExp.Strict.GrayTensor.ShapeMaps
open import CaTTExp.Strict.GrayTensor.Assoc using (module Assoc; lin-unit)
open import CaTTExp.Strict.GrayTensor.Unitors
open import CaTTExp.Strict.GrayTensor.Compose
open import CaTTExp.Strict.GrayTensor.Inverses using (module LeftInv; module RightInv; module AssocInv)

------------------------------------------------------------------------
-- Generic lemmas.

vec-ext : ∀ {A : Set} {N} (d : A) (xs ys : Vec A N) → (∀ i → i < N → at d xs i ≡ at d ys i) → xs ≡ ys
vec-ext d []       []       h = refl
vec-ext d (x ∷ xs) (y ∷ ys) h = cong₂ _∷_ (h zero (s≤s z≤n)) (vec-ext d xs ys (λ i l → h (suc i) (s≤s l)))

-- a matrix is determined by its action on unit chains
lin-ext : ∀ {N R} (A B : Vec (Chn R) N) → (∀ i → i < N → lin (unit i) A ≡ lin (unit i) B) →
          ∀ c → lin c A ≡ lin c B
lin-ext A B h c = cong (lin c) (vec-ext 0c A B (λ i l → trans (sym (lin-unit i l A)) (trans (h i l) (lin-unit i l B))))

private
  map-ext : ∀ {A B : Set} (f g : A → B) → (∀ x → f x ≡ g x) → ∀ {m} (xs : Vec A m) → mapV f xs ≡ mapV g xs
  map-ext f g h []       = refl
  map-ext f g h (x ∷ xs) = cong₂ _∷_ (h x) (map-ext f g h xs)

  map-map : ∀ {A B C : Set} (f : B → C) (g : A → B) {m} (xs : Vec A m) → mapV f (mapV g xs) ≡ mapV (λ x → f (g x)) xs
  map-map f g []       = refl
  map-map f g (x ∷ xs) = cong (f (g x) ∷_) (map-map f g xs)

  map-id : ∀ {A : Set} (f : A → A) → (∀ x → f x ≡ x) → ∀ {m} (xs : Vec A m) → mapV f xs ≡ xs
  map-id f h []       = refl
  map-id f h (x ∷ xs) = cong₂ _∷_ (h x) (map-id f h xs)


------------------------------------------------------------------------
-- The action of θ ⊗ φ on chains.

module TF {S S′ T T′ : Shape} (θ : ShapeMap S S′) (φ : ShapeMap T T′) where
  private
    gK  = Basis.gdeg (Shape.B S)
    gK′ = Basis.gdeg (Shape.B S′)
    Qθ = ShapeMap.Q θ
    Qφ = ShapeMap.Q φ
    module M = TensorM θ φ

  f⊗ : Chn (Shape.N S * Shape.N T) → Chn (Shape.N S′ * Shape.N T′)
  f⊗ = MapFacts.f (θ ⊗M φ)

  f⊗-flat : ∀ X → f⊗ (flatA gK X) ≡ flatA gK′ (M.Fm X)
  f⊗-flat X = trans (M.linQ (flatA gK X)) (cong (λ Y → flatA gK′ (M.Fm Y)) (unflat-flat gK X))

  mapV-outer : ∀ {P} (u : Vec Nat P) (v : Chn (Shape.N T)) → mapV (λ x → lin x Qφ) (outer u v) ≡ outer u (lin v Qφ)
  mapV-outer []      v = refl
  mapV-outer (a ∷ u) v = cong₂ _∷_ (lin-⊙ a v Qφ) (mapV-outer u v)

  Fm-outer : ∀ u v → M.Fm (outer u v) ≡ outer (lin u Qθ) (lin v Qφ)
  Fm-outer u v = trans (cong (osum Qθ) (mapV-outer u v)) (osum-outer Qθ u (lin v Qφ))

  f⊗-outer : ∀ u v → f⊗ (flatA gK (outer u v)) ≡ flatA gK′ (outer (MapFacts.f θ u) (MapFacts.f φ v))
  f⊗-outer u v = trans (f⊗-flat (outer u v)) (cong (flatA gK′) (Fm-outer u v))

------------------------------------------------------------------------
-- Composition laws.

comp-f : ∀ {S T U} (ψ : ShapeMap T U) (θ : ShapeMap S T) c → MapFacts.f (ψ ∘M θ) c ≡ MapFacts.f ψ (MapFacts.f θ c)
comp-f ψ θ c = CompM.lin-Qc ψ θ c

∘M-idl : ∀ {S T} (θ : ShapeMap S T) c → MapFacts.f (idM T ∘M θ) c ≡ MapFacts.f θ c
∘M-idl {S} {T} θ c = trans (CompM.lin-Qc (idM T) θ c) (lin-units (MapFacts.f θ c))

∘M-idr : ∀ {S T} (θ : ShapeMap S T) c → MapFacts.f (θ ∘M idM S) c ≡ MapFacts.f θ c
∘M-idr {S} {T} θ c = trans (CompM.lin-Qc θ (idM S) c) (cong (MapFacts.f θ) (lin-units c))

∘M-assoc : ∀ {S T U V} (χ : ShapeMap U V) (ψ : ShapeMap T U) (θ : ShapeMap S T) c →
           MapFacts.f ((χ ∘M ψ) ∘M θ) c ≡ MapFacts.f (χ ∘M (ψ ∘M θ)) c
∘M-assoc χ ψ θ c =
  trans (CompM.lin-Qc (χ ∘M ψ) θ c)
    (trans (CompM.lin-Qc χ ψ (MapFacts.f θ c))
      (sym (trans (CompM.lin-Qc χ (ψ ∘M θ) c) (cong (MapFacts.f χ) (CompM.lin-Qc ψ θ c)))))

------------------------------------------------------------------------
-- Functoriality of ⊗.

⊗-id : ∀ S T c → MapFacts.f (idM S ⊗M idM T) c ≡ c
⊗-id S T c =
  trans (TensorM.linQ (idM S) (idM T) c)
    (trans (cong (flatA gK) (trans (cong (osum (units (Shape.N S))) (map-id (λ x → lin x (units (Shape.N T))) lin-units (unflat gK c)))
                                   (osum-units (unflat gK c))))
           (flat-unflat gK c))
  where gK = Basis.gdeg (Shape.B S)

module Funct {S S′ S″ T T′ T″ : Shape} (θ : ShapeMap S S′) (ψ : ShapeMap S′ S″)
             (φ : ShapeMap T T′) (ψ′ : ShapeMap T′ T″) where
  private
    gK  = Basis.gdeg (Shape.B S)
    gK″ = Basis.gdeg (Shape.B S″)
    Qθ = ShapeMap.Q θ
    Qψ = ShapeMap.Q ψ
    Qφ = ShapeMap.Q φ
    Qψ′ = ShapeMap.Q ψ′
    module M  = TensorM θ φ
    module M′ = TensorM ψ ψ′
    module Mc = TensorM (ψ ∘M θ) (ψ′ ∘M φ)

  Fm-comp′ : ∀ X → M′.Fm (M.Fm X) ≡ osum (mapV (λ g → lin g Qψ) Qθ) (mapV (λ v → lin v (mapV (λ w → lin w Qψ′) Qφ)) X)
  Fm-comp′ X =
    trans (cong (osum Qψ) (M′.mapV-osum Qθ (mapV (λ x → lin x Qφ) X)))
      (trans (osum-osum Qψ Qθ (mapV (λ x → lin x Qψ′) (mapV (λ x → lin x Qφ) X)))
        (cong (osum (mapV (λ g → lin g Qψ) Qθ))
          (trans (map-map (λ x → lin x Qψ′) (λ x → lin x Qφ) X)
                 (map-ext (λ x → lin (lin x Qφ) Qψ′) (λ v → lin v (mapV (λ w → lin w Qψ′) Qφ))
                          (λ v → lin-lin v Qφ Qψ′) X))))

  Fm-comp : ∀ X → M′.Fm (M.Fm X) ≡ Mc.Fm X
  Fm-comp X = Fm-comp′ X

  ψψ : ShapeMap (S′ ⊗S T′) (S″ ⊗S T″)
  ψψ = _⊗M_ {S′} {S″} {T′} {T″} ψ ψ′
  θφ : ShapeMap (S ⊗S T) (S′ ⊗S T′)
  θφ = _⊗M_ {S} {S′} {T} {T′} θ φ

  step1 : ∀ (c : Chn (Shape.N S * Shape.N T)) →
          MapFacts.f {S ⊗S T} {S″ ⊗S T″} (_∘M_ {S ⊗S T} {S′ ⊗S T′} {S″ ⊗S T″} ψψ θφ) c
          ≡ MapFacts.f {S′ ⊗S T′} {S″ ⊗S T″} ψψ (MapFacts.f {S ⊗S T} {S′ ⊗S T′} θφ c)
  step1 c = comp-f {S ⊗S T} {S′ ⊗S T′} {S″ ⊗S T″} ψψ θφ c


  step2 : ∀ (c : Chn (Shape.N S * Shape.N T)) →
          MapFacts.f {S′ ⊗S T′} {S″ ⊗S T″} ψψ (MapFacts.f {S ⊗S T} {S′ ⊗S T′} θφ c)
          ≡ flatA gK″ (M′.Fm (M.Fm (unflat gK c)))
  step2 c = trans (cong (MapFacts.f {S′ ⊗S T′} {S″ ⊗S T″} ψψ) (M.linQ c)) (TF.f⊗-flat ψ ψ′ (M.Fm (unflat gK c)))

  ⊗-comp : ∀ (c : Chn (Shape.N S * Shape.N T)) →
           MapFacts.f {S ⊗S T} {S″ ⊗S T″} (_⊗M_ {S} {S″} {T} {T″} (_∘M_ {S} {S′} {S″} ψ θ) (_∘M_ {T} {T′} {T″} ψ′ φ)) c
           ≡ MapFacts.f {S ⊗S T} {S″ ⊗S T″} (_∘M_ {S ⊗S T} {S′ ⊗S T′} {S″ ⊗S T″} ψψ θφ) c
  ⊗-comp c = trans (Mc.linQ c) (sym (trans (step1 c) (trans (step2 c) (cong (flatA gK″) (Fm-comp (unflat gK c))))))

------------------------------------------------------------------------
-- Naturality of the unitors.

λ-nat : ∀ {T T′} (φ : ShapeMap T T′) (c : Chn (Shape.N T)) →
        MapFacts.f {pointS ⊗S T} {pointS ⊗S T′} (_⊗M_ {pointS} {pointS} {T} {T′} (idM pointS) φ) (MapFacts.f {T} {pointS ⊗S T} (Left.lunitM T) c)
        ≡ MapFacts.f {T′} {pointS ⊗S T′} (Left.lunitM T′) (MapFacts.f {T} {T′} φ c)
λ-nat {T} {T′} φ c =
  trans (cong (MapFacts.f {pointS ⊗S T} {pointS ⊗S T′} (_⊗M_ {pointS} {pointS} {T} {T′} (idM pointS) φ)) (LeftInv.linλ T c))
    (trans (TF.f⊗-outer {pointS} {pointS} {T} {T′} (idM pointS) φ (unit 0) c)
      (sym (LeftInv.linλ T′ (MapFacts.f {T} {T′} φ c))))

ρ-nat : ∀ {S S′} (θ : ShapeMap S S′) (c : Chn (Shape.N S)) →
        MapFacts.f {S ⊗S pointS} {S′ ⊗S pointS} (_⊗M_ {S} {S′} {pointS} {pointS} θ (idM pointS)) (MapFacts.f {S} {S ⊗S pointS} (Right.runitM S) c)
        ≡ MapFacts.f {S′} {S′ ⊗S pointS} (Right.runitM S′) (MapFacts.f {S} {S′} θ c)
ρ-nat {S} {S′} θ c =
  trans (cong (MapFacts.f {S ⊗S pointS} {S′ ⊗S pointS} (_⊗M_ {S} {S′} {pointS} {pointS} θ (idM pointS))) (RightInv.linρ S c))
    (trans (TF.f⊗-outer {S} {S′} {pointS} {pointS} θ (idM pointS) c (unit 0))
      (sym (RightInv.linρ S′ (MapFacts.f {S} {S′} θ c))))

------------------------------------------------------------------------
-- Naturality of the associator.

module ANat {S S′ T T′ U U′ : Shape} (θ : ShapeMap S S′) (φ : ShapeMap T T′) (χ : ShapeMap U U′) where
  private
    gB  = Basis.gdeg (Shape.B S)
    gC  = Basis.gdeg (Shape.B T)
    gB′ = Basis.gdeg (Shape.B S′)
    gC′ = Basis.gdeg (Shape.B T′)
    gBC′ = Basis.gdeg (Shape.B (S′ ⊗S T′))
    fθ = MapFacts.f {S} {S′} θ
    fφ = MapFacts.f {T} {T′} φ
    fχ = MapFacts.f {U} {U′} χ

  θφ : ShapeMap (S ⊗S T) (S′ ⊗S T′)
  θφ = _⊗M_ {S} {S′} {T} {T′} θ φ
  φχ : ShapeMap (T ⊗S U) (T′ ⊗S U′)
  φχ = _⊗M_ {T} {T′} {U} {U′} φ χ
  ⊗L : ShapeMap ((S ⊗S T) ⊗S U) ((S′ ⊗S T′) ⊗S U′)
  ⊗L = _⊗M_ {S ⊗S T} {S′ ⊗S T′} {U} {U′} θφ χ
  ⊗R : ShapeMap (S ⊗S (T ⊗S U)) (S′ ⊗S (T′ ⊗S U′))
  ⊗R = _⊗M_ {S} {S′} {T ⊗S U} {T′ ⊗S U′} θ φχ
  a  = Assoc.assocM S T U
  a′ = Assoc.assocM S′ T′ U′
  L : ShapeMap ((S ⊗S T) ⊗S U) (S′ ⊗S (T′ ⊗S U′))
  L = _∘M_ {(S ⊗S T) ⊗S U} {(S′ ⊗S T′) ⊗S U′} {S′ ⊗S (T′ ⊗S U′)} a′ ⊗L
  R : ShapeMap ((S ⊗S T) ⊗S U) (S′ ⊗S (T′ ⊗S U′))
  R = _∘M_ {(S ⊗S T) ⊗S U} {S ⊗S (T ⊗S U)} {S′ ⊗S (T′ ⊗S U′)} ⊗R a

  on-unit : ∀ i → i < (Shape.N S * Shape.N T) * Shape.N U →
            MapFacts.f {(S ⊗S T) ⊗S U} {S′ ⊗S (T′ ⊗S U′)} L (unit i) ≡ MapFacts.f {(S ⊗S T) ⊗S U} {S′ ⊗S (T′ ⊗S U′)} R (unit i)
  on-unit i il =
    trans (comp-f {(S ⊗S T) ⊗S U} {(S′ ⊗S T′) ⊗S U′} {S′ ⊗S (T′ ⊗S U′)} a′ ⊗L (unit i))
      (trans (cong (λ x → MapFacts.f {(S′ ⊗S T′) ⊗S U′} {S′ ⊗S (T′ ⊗S U′)} a′ (MapFacts.f {(S ⊗S T) ⊗S U} {(S′ ⊗S T′) ⊗S U′} ⊗L x)) G.e-i)
        (trans (cong (MapFacts.f {(S′ ⊗S T′) ⊗S U′} {S′ ⊗S (T′ ⊗S U′)} a′)
                     (trans (TF.f⊗-outer {S ⊗S T} {S′ ⊗S T′} {U} {U′} θφ χ (flatA gB (outer ek el)) em)
                            (cong (λ x → flatA gBC′ (outer x (fχ em))) (TF.f⊗-outer {S} {S′} {T} {T′} θ φ ek el))))
          (trans (AssocInv.linα S′ T′ U′ (flatA gBC′ (outer (flatA gB′ (outer (fθ ek) (fφ el))) (fχ em))))
            (trans (Assoc.α-tri S′ T′ U′ (fθ ek) (fφ el) (fχ em))
              (sym (trans (comp-f {(S ⊗S T) ⊗S U} {S ⊗S (T ⊗S U)} {S′ ⊗S (T′ ⊗S U′)} ⊗R a (unit i))
                     (trans (cong (MapFacts.f {S ⊗S (T ⊗S U)} {S′ ⊗S (T′ ⊗S U′)} ⊗R) (trans (AssocInv.linα S T U (unit i)) G.α-i))
                       (trans (TF.f⊗-outer {S} {S′} {T ⊗S U} {T′ ⊗S U′} θ φχ ek (flatA gC (outer el em)))
                              (cong (λ x → flatA gB′ (outer (fθ ek) x)) (TF.f⊗-outer {T} {T′} {U} {U′} φ χ el em))))))))))
    where
    module G = Assoc.Gen3 S T U i il
    ek = unit {Shape.N S} G.k
    el = unit {Shape.N T} G.l
    em = unit {Shape.N U} G.m

  α-nat : ∀ (c : Chn ((Shape.N S * Shape.N T) * Shape.N U)) →
          MapFacts.f {(S′ ⊗S T′) ⊗S U′} {S′ ⊗S (T′ ⊗S U′)} a′ (MapFacts.f {(S ⊗S T) ⊗S U} {(S′ ⊗S T′) ⊗S U′} ⊗L c)
          ≡ MapFacts.f {S ⊗S (T ⊗S U)} {S′ ⊗S (T′ ⊗S U′)} ⊗R (MapFacts.f {(S ⊗S T) ⊗S U} {S ⊗S (T ⊗S U)} a c)
  α-nat c =
    trans (sym (comp-f {(S ⊗S T) ⊗S U} {(S′ ⊗S T′) ⊗S U′} {S′ ⊗S (T′ ⊗S U′)} a′ ⊗L c))
      (trans (lin-ext (ShapeMap.Q L) (ShapeMap.Q R) on-unit c)
             (comp-f {(S ⊗S T) ⊗S U} {S ⊗S (T ⊗S U)} {S′ ⊗S (T′ ⊗S U′)} ⊗R a c))
