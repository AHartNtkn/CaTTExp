------------------------------------------------------------------------
-- Every category enriched in (setoid ω-categories, ×) is Gray-enriched
-- (ledger E16, increment 4a).
--
-- `CartCat`: hom setoid ω-categories, composition functors
-- Hom(a,b) × Hom(b,c) → Hom(a,c), identities as 0-cells, and the
-- associativity and unit laws up to ≈.
--
-- `toGray`: the composition bimorphism sends cells x : ν(S) → Hom(a,b),
-- y : ν(T) → Hom(b,c) to
--     ν(S ⊗ T) --(x ∘ νπL, y ∘ νπR)--> Hom(a,b) × Hom(b,c) --comp--> Hom(a,c)
-- with the projections πL, πR of CaTTExp.Strict.GrayTensor.Bang
-- (Steiner's comparison ν(K ⊗ L) → ν(K) × ν(L)). Naturality, the
-- associativity law along α and the unit laws along λ, ρ follow from the
-- projection identities on chains (ProjFacts), lifted to ν by νM-cong,
-- νM-comp and νM-id (NuFunctor), and from the laws of the cartesian category.
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.Cartesian where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; ≤-refl)
open import CaTTExp.Strict.FreeADC using (Chn)
open import CaTTExp.Strict.GrayTensor.OmegaS
open import CaTTExp.Strict.GrayTensor.Prod
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu
open import CaTTExp.Strict.GrayTensor.ShapeMaps
open import CaTTExp.Strict.GrayTensor.Compose
open import CaTTExp.Strict.GrayTensor.Assoc using (module Assoc)
open import CaTTExp.Strict.GrayTensor.Unitors
open import CaTTExp.Strict.GrayTensor.Enriched
open import CaTTExp.Strict.GrayTensor.Bang
open import CaTTExp.Strict.GrayTensor.ProjFacts
open import CaTTExp.Strict.GrayTensor.NuFunctor
open import CaTTExp.Strict.Cylinder using (lin-units)

------------------------------------------------------------------------
-- Categories enriched in (ωCat≈, ×).

record CartCat : Set₁ where
  field
    Ob     : Set
    Hom    : Ob → Ob → ωCat≈
    comp   : ∀ {a b c} → Functor≈ (Hom a b ×≈ Hom b c) (Hom a c)
    idc    : ∀ a → ωCat≈.C (Hom a a)
    idc-0  : ∀ a → ωCat≈._≈_ (Hom a a) (ωCat≈.src (Hom a a) 0 (idc a)) (idc a)
    assoc  : ∀ {a b c d} (x : ωCat≈.C (Hom a b)) (y : ωCat≈.C (Hom b c)) (z : ωCat≈.C (Hom c d)) →
             ωCat≈._≈_ (Hom a d) (F comp (F comp (x , y) , z)) (F comp (x , F comp (y , z)))
    unit-l : ∀ {a b} (y : ωCat≈.C (Hom a b)) → ωCat≈._≈_ (Hom a b) (F comp (idc a , y)) y
    unit-r : ∀ {a b} (x : ωCat≈.C (Hom a b)) → ωCat≈._≈_ (Hom a b) (F comp (x , idc b)) x

-- the constant functor at a 0-cell
constF : ∀ (𝒳 𝒜 : ωCat≈) (e : ωCat≈.C 𝒜) → ωCat≈._≈_ 𝒜 (ωCat≈.src 𝒜 0 e) e → Functor≈ 𝒳 𝒜
constF 𝒳 𝒜 e h = record
  { F = λ _ → e
  ; F-cong = λ _ → ≈-refl
  ; F-src = λ n _ → ≈-sym (s-e n)
  ; F-tgt = λ n _ → ≈-sym (t-e n)
  ; F-comp = λ n _ _ _ q →
      ≈-sym (≈-trans (comp-cong n q (tgt-src-≥ e (≤-refl n)) (≈-sym (s-e n)) ≈-refl) (unit-l n e (tgt-src-≥ e (≤-refl n))))
  }
  where
  open ωCat≈ 𝒜
  s-e : ∀ n → src n e ≈ e
  s-e n = ≈-trans (src-cong n (≈-sym h)) (≈-trans (src-src-≥ e z≤n) h)
  t-e : ∀ n → tgt n e ≈ e
  t-e n = ≈-trans (tgt-cong n (≈-sym h)) (≈-trans (tgt-src-≥ e z≤n) h)

------------------------------------------------------------------------
-- From chain identities to ν.

νpath : ∀ {A B C} (p : ShapeMap B C) (q : ShapeMap A B) (r : ShapeMap A C) →
        (∀ c → MapFacts.f {A} {C} (_∘M_ {A} {B} {C} p q) c ≡ MapFacts.f {A} {C} r c) →
        ∀ x → Functor≈.F (νM {B} {C} p) (Functor≈.F (νM {A} {B} q) x) ≡ Functor≈.F (νM {A} {C} r) x
νpath {A} {B} {C} p q r h x = trans (sym (νM-comp {A} {B} {C} p q x)) (νM-cong {A} {C} (_∘M_ {A} {B} {C} p q) r h x)

------------------------------------------------------------------------
-- The Gray structure.

module ToGray (𝒦 : CartCat) where
  open CartCat 𝒦

  -- the composite of x and y, on cells of shape S ⊗ T
  G : ∀ {a b c} S T → CellOf S (Hom a b) → CellOf T (Hom b c) → CellOf (S ⊗S T) (Hom a c)
  G {a} {b} {c} S T x y =
    _∘F_ {νS (S ⊗S T)} {Hom a b ×≈ Hom b c} {Hom a c} comp
      (pairF {νS (S ⊗S T)} {Hom a b} {Hom b c}
        (_⟨_⟩ {Hom a b} {S ⊗S T} {S} x (projL S T)) (_⟨_⟩ {Hom b c} {S ⊗S T} {T} y (projR S T)))

  G-app : ∀ {a b c} S T (x : CellOf S (Hom a b)) (y : CellOf T (Hom b c)) c′ →
          Functor≈.F (G {a} {b} {c} S T x y) c′
          ≡ F comp (Functor≈.F x (Functor≈.F (νM {S ⊗S T} {S} (projL S T)) c′) ,
                    Functor≈.F y (Functor≈.F (νM {S ⊗S T} {T} (projR S T)) c′))
  G-app {a} {b} {c} S T x y c′ =
    cong (F comp) (cong₂ _,_ (⟨⟩-app {Hom a b} {S ⊗S T} {S} x (projL S T) c′) (⟨⟩-app {Hom b c} {S ⊗S T} {T} y (projR S T) c′))

  private
    module H {a} {b} = ωCat≈ (Hom a b)
    ≈≡ : ∀ {a b} {u v : ωCat≈.C (Hom a b)} → u ≡ v → ωCat≈._≈_ (Hom a b) u v
    ≈≡ {a} {b} = ωCat≈.≈-reflexive (Hom a b)

  natLp : ∀ {a b c} {S S′ T} (θ : ShapeMap S S′) (x : CellOf S′ (Hom a b)) (y : CellOf T (Hom b c)) →
         _≃F_ {νS (S ⊗S T)} {Hom a c} (G {a} {b} {c} S T (_⟨_⟩ {Hom a b} {S} {S′} x θ) y)
              (_⟨_⟩ {Hom a c} {S ⊗S T} {S′ ⊗S T} (G {a} {b} {c} S′ T x y) (_⊗M_ {S} {S′} {T} {T} θ (idM T)))
  natLp {a} {b} {c} {S} {S′} {T} θ x y c′ =
    ≈≡ {a} {c} (trans (G-app {a} {b} {c} S T (_⟨_⟩ {Hom a b} {S} {S′} x θ) y c′)
       (trans (cong₂ (λ u v → F comp (u , v))
                 (trans (⟨⟩-app {Hom a b} {S} {S′} x θ (Functor≈.F (νM {S ⊗S T} {S} (projL S T)) c′))
                   (cong (Functor≈.F x)
                     (trans (νpath {S ⊗S T} {S} {S′} θ (projL S T) (_∘M_ {S ⊗S T} {S′ ⊗S T} {S′} (projL S′ T) θ⊗) (λ d → sym (NatProj.natL-L {S} {S′} {T} {T} θ d)) c′)
                            (sym (νpath {S ⊗S T} {S′ ⊗S T} {S′} (projL S′ T) θ⊗ (_∘M_ {S ⊗S T} {S′ ⊗S T} {S′} (projL S′ T) θ⊗) (λ _ → refl) c′)))))
                 (cong (Functor≈.F y)
                   (sym (νpath {S ⊗S T} {S′ ⊗S T} {T} (projR S′ T) θ⊗ (projR S T) (NatProj.natL-R {S} {S′} {T} {T} θ) c′))))
       (trans (sym (G-app {a} {b} {c} S′ T x y (Functor≈.F (νM {S ⊗S T} {S′ ⊗S T} θ⊗) c′)))
              (sym (⟨⟩-app {Hom a c} {S ⊗S T} {S′ ⊗S T} (G {a} {b} {c} S′ T x y) θ⊗ c′)))))
    where θ⊗ = _⊗M_ {S} {S′} {T} {T} θ (idM T)

  natRp : ∀ {a b c} {S T T′} (φ : ShapeMap T T′) (x : CellOf S (Hom a b)) (y : CellOf T′ (Hom b c)) →
         _≃F_ {νS (S ⊗S T)} {Hom a c} (G {a} {b} {c} S T x (_⟨_⟩ {Hom b c} {T} {T′} y φ))
              (_⟨_⟩ {Hom a c} {S ⊗S T} {S ⊗S T′} (G {a} {b} {c} S T′ x y) (_⊗M_ {S} {S} {T} {T′} (idM S) φ))
  natRp {a} {b} {c} {S} {T} {T′} φ x y c′ =
    ≈≡ {a} {c} (trans (G-app {a} {b} {c} S T x (_⟨_⟩ {Hom b c} {T} {T′} y φ) c′)
       (trans (cong₂ (λ u v → F comp (u , v))
                 (cong (Functor≈.F x)
                   (sym (νpath {S ⊗S T} {S ⊗S T′} {S} (projL S T′) ⊗φ (projL S T) (NatProj.natR-L {S} {S} {T} {T′} φ) c′)))
                 (trans (⟨⟩-app {Hom b c} {T} {T′} y φ (Functor≈.F (νM {S ⊗S T} {T} (projR S T)) c′))
                   (cong (Functor≈.F y)
                     (trans (νpath {S ⊗S T} {T} {T′} φ (projR S T) (_∘M_ {S ⊗S T} {S ⊗S T′} {T′} (projR S T′) ⊗φ) (λ d → sym (NatProj.natR-R {S} {S} {T} {T′} φ d)) c′)
                            (sym (νpath {S ⊗S T} {S ⊗S T′} {T′} (projR S T′) ⊗φ (_∘M_ {S ⊗S T} {S ⊗S T′} {T′} (projR S T′) ⊗φ) (λ _ → refl) c′))))))
       (trans (sym (G-app {a} {b} {c} S T′ x y (Functor≈.F (νM {S ⊗S T} {S ⊗S T′} ⊗φ) c′)))
              (sym (⟨⟩-app {Hom a c} {S ⊗S T} {S ⊗S T′} (G {a} {b} {c} S T′ x y) ⊗φ c′)))))
    where ⊗φ = _⊗M_ {S} {S} {T} {T′} (idM S) φ

  bim : ∀ {a b c} → Bimorphism (Hom a b) (Hom b c) (Hom a c)
  bim {a} {b} {c} = record
    { F = G {a} {b} {c}
    ; F-cong = λ {S} {T} {x} {x′} {y} {y′} ex ey c′ →
        ≈-trans (≈≡ (G-app S T x y c′))
          (≈-trans (F-cong comp (ex (Functor≈.F (νM {S ⊗S T} {S} (projL S T)) c′) , ey (Functor≈.F (νM {S ⊗S T} {T} (projR S T)) c′)))
                   (≈≡ (sym (G-app S T x′ y′ c′))))
    ; natL = λ {S} {S′} {T} θ x y → natLp {a} {b} {c} {S} {S′} {T} θ x y
    ; natR = λ {S} {T} {T′} φ x y → natRp {a} {b} {c} {S} {T} {T′} φ x y
    }
    where
    open ωCat≈ (Hom a c) using (≈-trans)

  idG : ∀ a → CellOf pointS (Hom a a)
  idG a = constF (νS pointS) (Hom a a) (idc a) (idc-0 a)

  private
    ν2 : ∀ {A B C} (p : ShapeMap B C) (q : ShapeMap A B) x →
         Functor≈.F (νM {B} {C} p) (Functor≈.F (νM {A} {B} q) x) ≡ Functor≈.F (νM {A} {C} (_∘M_ {A} {B} {C} p q)) x
    ν2 {A} {B} {C} p q x = νpath {A} {B} {C} p q (_∘M_ {A} {B} {C} p q) (λ _ → refl) x

  assocG : ∀ {a b c d} S T U (x : CellOf S (Hom a b)) (y : CellOf T (Hom b c)) (z : CellOf U (Hom c d)) →
           _≃F_ {νS ((S ⊗S T) ⊗S U)} {Hom a d}
             (G {a} {c} {d} (S ⊗S T) U (G {a} {b} {c} S T x y) z)
             (_⟨_⟩ {Hom a d} {(S ⊗S T) ⊗S U} {S ⊗S (T ⊗S U)} (G {a} {b} {d} S (T ⊗S U) x (G {b} {c} {d} T U y z)) (assocS S T U))
  assocG {a} {b} {c} {d} S T U x y z c′ =
    ≈-trans (≈≡ {a} {d} (trans (G-app {a} {c} {d} (S ⊗S T) U (G {a} {b} {c} S T x y) z c′)
                               (cong (λ w → F comp (w , Functor≈.F z (νF πR₁ c′))) (G-app {a} {b} {c} S T x y (νF πL₁ c′)))))
      (≈-trans (assoc (Functor≈.F x (νF πL₂ (νF πL₁ c′))) (Functor≈.F y (νF πR₂ (νF πL₁ c′))) (Functor≈.F z (νF πR₁ c′)))
        (≈≡ {a} {d} (sym (trans (⟨⟩-app {Hom a d} {SU} {S ⊗S (T ⊗S U)} (G {a} {b} {d} S (T ⊗S U) x (G {b} {c} {d} T U y z)) α c′)
                          (trans (G-app {a} {b} {d} S (T ⊗S U) x (G {b} {c} {d} T U y z) (νF α c′))
                            (trans (cong (λ w → F comp (Functor≈.F x (νF πL₃ (νF α c′)) , w)) (G-app {b} {c} {d} T U y z (νF πR₃ (νF α c′))))
                              (sym (cong₂ (λ u w → F comp (u , w))
                                     (cong (Functor≈.F x) eqX)
                                     (cong₂ (λ u v → F comp (u , v)) (cong (Functor≈.F y) eqY) (cong (Functor≈.F z) eqZ))))))))))
    where
    open ωCat≈ (Hom a d) using (≈-trans)
    SU = (S ⊗S T) ⊗S U
    α = assocS S T U
    πL₁ = projL (S ⊗S T) U
    πR₁ = projR (S ⊗S T) U
    πL₂ = projL S T
    πR₂ = projR S T
    πL₃ = projL S (T ⊗S U)
    πR₃ = projR S (T ⊗S U)
    πL₄ = projL T U
    πR₄ = projR T U
    νF : ∀ {A B} → ShapeMap A B → _
    νF {A} {B} θ = Functor≈.F (νM {A} {B} θ)
    πR₃α = _∘M_ {SU} {S ⊗S (T ⊗S U)} {T ⊗S U} πR₃ α
    eqX : νF {S ⊗S T} {S} πL₂ (νF {SU} {S ⊗S T} πL₁ c′) ≡ νF {S ⊗S (T ⊗S U)} {S} πL₃ (νF {SU} {S ⊗S (T ⊗S U)} α c′)
    eqX = trans (ν2 {SU} {S ⊗S T} {S} πL₂ πL₁ c′)
            (trans (νM-cong {SU} {S} (_∘M_ {SU} {S ⊗S T} {S} πL₂ πL₁) (_∘M_ {SU} {S ⊗S (T ⊗S U)} {S} πL₃ α) (AssocProj.as-1 S T U) c′)
                   (sym (ν2 {SU} {S ⊗S (T ⊗S U)} {S} πL₃ α c′)))
    eqY : νF {S ⊗S T} {T} πR₂ (νF {SU} {S ⊗S T} πL₁ c′) ≡ νF {T ⊗S U} {T} πL₄ (νF {S ⊗S (T ⊗S U)} {T ⊗S U} πR₃ (νF {SU} {S ⊗S (T ⊗S U)} α c′))
    eqY = trans (ν2 {SU} {S ⊗S T} {T} πR₂ πL₁ c′)
            (trans (νM-cong {SU} {T} (_∘M_ {SU} {S ⊗S T} {T} πR₂ πL₁) (_∘M_ {SU} {T ⊗S U} {T} πL₄ πR₃α) (AssocProj.as-2 S T U) c′)
              (trans (sym (ν2 {SU} {T ⊗S U} {T} πL₄ πR₃α c′))
                     (cong (νF {T ⊗S U} {T} πL₄) (sym (ν2 {SU} {S ⊗S (T ⊗S U)} {T ⊗S U} πR₃ α c′)))))
    eqZ : νF {SU} {U} πR₁ c′ ≡ νF {T ⊗S U} {U} πR₄ (νF {S ⊗S (T ⊗S U)} {T ⊗S U} πR₃ (νF {SU} {S ⊗S (T ⊗S U)} α c′))
    eqZ = trans (νM-cong {SU} {U} πR₁ (_∘M_ {SU} {T ⊗S U} {U} πR₄ πR₃α) (AssocProj.as-3 S T U) c′)
            (trans (sym (ν2 {SU} {T ⊗S U} {U} πR₄ πR₃α c′))
                   (cong (νF {T ⊗S U} {U} πR₄) (sym (ν2 {SU} {S ⊗S (T ⊗S U)} {T ⊗S U} πR₃ α c′))))

  unitLG : ∀ {a b} T (y : CellOf T (Hom a b)) →
           _≃F_ {νS T} {Hom a b} (_⟨_⟩ {Hom a b} {T} {pointS ⊗S T} (G {a} {a} {b} pointS T (idG a) y) (lunitS T)) y
  unitLG {a} {b} T y c′ =
    ≈-trans (≈≡ {a} {b} (trans (⟨⟩-app {Hom a b} {T} {pointS ⊗S T} (G {a} {a} {b} pointS T (idG a) y) λT c′)
                               (G-app {a} {a} {b} pointS T (idG a) y (νF {T} {pointS ⊗S T} λT c′))))
      (≈-trans (unit-l {a} {b} (Functor≈.F y (νF {pointS ⊗S T} {T} πR (νF {T} {pointS ⊗S T} λT c′))))
        (≈-trans (≈≡ {a} {b} (cong (Functor≈.F y) eq))
                 (Functor≈.F-cong y (νM-id T c′))))
    where
    open ωCat≈ (Hom a b) using (≈-trans)
    λT = lunitS T
    πR = projR pointS T
    νF : ∀ {A B} → ShapeMap A B → _
    νF {A} {B} θ = Functor≈.F (νM {A} {B} θ)
    eq : νF {pointS ⊗S T} {T} πR (νF {T} {pointS ⊗S T} λT c′) ≡ νF {T} {T} (idM T) c′
    eq = trans (ν2 {T} {pointS ⊗S T} {T} πR λT c′)
               (νM-cong {T} {T} (_∘M_ {T} {pointS ⊗S T} {T} πR λT) (idM T)
                  (λ d → trans (un-l T d) (sym (lin-units d))) c′)

  unitRG : ∀ {a b} S (x : CellOf S (Hom a b)) →
           _≃F_ {νS S} {Hom a b} (_⟨_⟩ {Hom a b} {S} {S ⊗S pointS} (G {a} {b} {b} S pointS x (idG b)) (runitS S)) x
  unitRG {a} {b} S x c′ =
    ≈-trans (≈≡ {a} {b} (trans (⟨⟩-app {Hom a b} {S} {S ⊗S pointS} (G {a} {b} {b} S pointS x (idG b)) ρS c′)
                               (G-app {a} {b} {b} S pointS x (idG b) (νF {S} {S ⊗S pointS} ρS c′))))
      (≈-trans (unit-r {a} {b} (Functor≈.F x (νF {S ⊗S pointS} {S} πL (νF {S} {S ⊗S pointS} ρS c′))))
        (≈-trans (≈≡ {a} {b} (cong (Functor≈.F x) eq))
                 (Functor≈.F-cong x (νM-id S c′))))
    where
    open ωCat≈ (Hom a b) using (≈-trans)
    ρS = runitS S
    πL = projL S pointS
    νF : ∀ {A B} → ShapeMap A B → _
    νF {A} {B} θ = Functor≈.F (νM {A} {B} θ)
    eq : νF {S ⊗S pointS} {S} πL (νF {S} {S ⊗S pointS} ρS c′) ≡ νF {S} {S} (idM S) c′
    eq = trans (ν2 {S} {S ⊗S pointS} {S} πL ρS c′)
               (νM-cong {S} {S} (_∘M_ {S} {S ⊗S pointS} {S} πL ρS) (idM S)
                  (λ d → trans (un-r S d) (sym (lin-units d))) c′)

toGray : CartCat → GrayCat
toGray 𝒦 = record
  { Ob = Ob
  ; Hom = Hom
  ; comp = λ {a} {b} {c} → bim {a} {b} {c}
  ; idc = idG
  ; assoc = λ {a} {b} {c} {d} → assocG {a} {b} {c} {d}
  ; unit-l = λ {a} {b} → unitLG {a} {b}
  ; unit-r = λ {a} {b} → unitRG {a} {b}
  }
  where
  open CartCat 𝒦 using (Ob; Hom)
  open ToGray 𝒦
