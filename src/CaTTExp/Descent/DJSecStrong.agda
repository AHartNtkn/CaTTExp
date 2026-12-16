------------------------------------------------------------------------
-- Ledger S58(i) (notes/dj-over-l.md §5.1): the Riehl–Verity map
--   h := t ∘ ℓ ∘ (e ×_C 1) : a ↓ C → E
-- of DJ-sec_L is strongly cocartesian, for every CF-L fibration
-- p : E → C between locally posetal antisymmetric 2-categories.
--
-- Setting.  C is a `PosCat` (DJCocartLaxSlice): a strict 2-category
-- whose 2-cells form a proof-irrelevant, antisymmetric preorder on each
-- hom, with composition monotone.  E is the same kind of structure with
-- objects Σ (Ob C) Fib, so that p on objects is `fst` (this only fixes
-- a presentation: any E over C is isomorphic to one of this form, with
-- Fib c the objects over c), and p on 1-cells is a functor `pH` that
-- is monotone on 2-cells.
--
-- CF-L, read in this setting (spec §9.2; dj-over-l.md §2.3, §1 for the
-- orientation).  Comma objects X = (x, c, s : p x → c); comma 1-cells
-- (u, w) with w ∘ s ≤ s′ ∘ p u (the lax comma p ↓ C).  Objects of the
-- lax cotensor [D¹, E] are 1-cells z of E; its 1-cells z → z′ are
-- (u, ū) with ū ∘ z ≤ z′ ∘ u.  r z = (src z, p z).  The data:
--   * ℓ on objects: ℓo X : x → T X, with T X over c and p (ℓo X) ≡ s
--     (so r ∘ ℓ = 1 on objects: identity unit);
--   * ℓ on 1-cells: ℓa F, the top edge of the square ℓ(F), with
--     p (ℓa F) ≡ w F and ℓa F ∘ ℓo X ≤ ℓo Y ∘ u F; ℓ is a 2-functor
--     (ℓa-id, ℓa-∘, monotone on 2-cells: ℓa-mono);
--   * counit: ε z : T (r z) → tgt z over the identity, with
--     ε z ∘ ℓo (r z) ≤ z (a square with identity bottom edge);
--     lax natural (ε-nat, the kernel's orientation); triangle
--     identities (r ε = 1 is ε-over; ε_{ℓX} ∘ ℓ(η_X) = 1 is `tri`,
--     where η_X : X → r (ℓo X) is the identity comma 1-cell);
--   * the marked clause (♮): ℓ sends pseudo comma 1-cells to pseudo
--     squares (ℓa-ps); ℓ^♮ ⊣ r^♮ with the same unit and a counit ε♮
--     with pseudo components (ε♮-ps), triangle identity (tri♮) and
--     naturality cells that are equalities at pseudo squares
--     (ε♮-nat-ps).  That ε♮ = ε and that ε has pseudo components are
--     derived (ε≡ε♮, ε-ps), not assumed.
-- In an antisymmetric locally posetal setting an invertible 2-cell
-- (between 1-cells) is an equality.  The comparison j ℓ^♮ ≅ ℓ j of CF-L
-- is an invertible transformation whose components are invertible
-- 1-cells of [D¹, E] (squares with invertible top edge), not
-- identities; conjugating ℓ^♮ and ε^♮ along it, we may and do take
-- ℓ^♮ to agree with ℓ on objects and on pseudo comma 1-cells.  With
-- that normalisation these are the CF-L clauses with nothing weakened.
--
-- Proved: `strongly-cocartesian`.  For every lax square of a ↓ C
-- between cocartesian 1-cells (1-cells with invertible filler, the
-- cocartesian cells by DJ-cocart_L), the naturality cell of ε along
-- its image under h is an equality; and `component-inv`: the components
-- ε_{hσ} at h of cocartesian 1-cells are invertible (explicit inverse
-- ℓ(χ_φ, 1); lemma contributed by the independent review).  Together
-- these are the definition of "h strongly cocartesian"
-- ([D¹, h] ℓ ≅ ℓ (h ↓ C), components and naturality cells) in this
-- setting.
-- Also `h-functor` (h is a functor; h-mono: monotone on 2-cells).
--
-- No postulates.  The general (non-posetal) 2-category case is not
-- covered (note §5.1, sketch only).
------------------------------------------------------------------------
module CaTTExp.Descent.DJSecStrong where

open import CaTTExp.Prelude
open import CaTTExp.Descent.DJCocartLaxSlice using (PosCat)

infixr 2 _≡⟨_⟩_
infix  3 _∎
_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ p ⟩ q = trans p q
_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

-- A locally posetal antisymmetric 2-category E over C, objects Σ Ob Fib.
record PosFib (C : PosCat) : Set₁ where
  open PosCat C
  infixr 9 _∘E_
  field
    Fib    : Ob → Set
    HomE   : Σ Ob Fib → Σ Ob Fib → Set
    idE    : ∀ {x} → HomE x x
    _∘E_   : ∀ {x y z} → HomE y z → HomE x y → HomE x z
    idlE   : ∀ {x y} (f : HomE x y) → idE ∘E f ≡ f
    idrE   : ∀ {x y} (f : HomE x y) → f ∘E idE ≡ f
    assocE : ∀ {w x y z} (h : HomE y z) (g : HomE x y) (f : HomE w x)
           → (h ∘E g) ∘E f ≡ h ∘E (g ∘E f)
    leE      : ∀ {x y} → HomE x y → HomE x y → Set
    le-irrE  : ∀ {x y} {f g : HomE x y} (p q : leE f g) → p ≡ q
    le-reflE : ∀ {x y} {f : HomE x y} → leE f f
    le-trE   : ∀ {x y} {f g h : HomE x y} → leE f g → leE g h → leE f h
    le-antiE : ∀ {x y} {f g : HomE x y} → leE f g → leE g f → f ≡ g
    whiskˡE  : ∀ {x y z} (h : HomE y z) {f g : HomE x y}
             → leE f g → leE (h ∘E f) (h ∘E g)
    whiskʳE  : ∀ {x y z} {f g : HomE y z} (h : HomE x y)
             → leE f g → leE (f ∘E h) (g ∘E h)
    -- the projection on 1-cells (on objects it is fst)
    pH      : ∀ {x y} → HomE x y → Hom (fst x) (fst y)
    pH-id   : ∀ {x} → pH (idE {x}) ≡ id
    pH-∘    : ∀ {x y z} (g : HomE y z) (f : HomE x y) → pH (g ∘E f) ≡ pH g ∘ pH f
    pH-mono : ∀ {x y} {f g : HomE x y} → leE f g → le (pH f) (pH g)

module Setting (C : PosCat) (P : PosFib C) where
  open PosCat C
  open PosFib P

  EOb : Set
  EOb = Σ Ob Fib

  -- order reasoning helpers
  ≡→le : ∀ {x y} {f g : Hom x y} → f ≡ g → le f g
  ≡→le refl = le-refl
  ≡→leE : ∀ {x y} {f g : HomE x y} → f ≡ g → leE f g
  ≡→leE refl = le-reflE

  -- comma p ↓ C
  record CObj : Set where
    constructor cobj
    field
      ob  : EOb
      cod : Ob
      arr : Hom (fst ob) cod
  open CObj public

  record CHom (X Y : CObj) : Set where
    constructor chom
    field
      u  : HomE (ob X) (ob Y)
      w  : Hom (cod X) (cod Y)
      sq : le (w ∘ arr X) (arr Y ∘ pH u)
  open CHom public

  CHom-≡ : ∀ {X Y} {F G : CHom X Y} → u F ≡ u G → w F ≡ w G → F ≡ G
  CHom-≡ {F = chom u₁ w₁ s₁} {G = chom .u₁ .w₁ s₂} refl refl =
    cong (chom u₁ w₁) (le-irr s₁ s₂)

  idCH : ∀ X → CHom X X
  idCH X = chom idE id
    (le-tr (≡→le (idl (arr X)))
           (≡→le (sym (trans (cong (arr X ∘_) pH-id) (idr (arr X))))))

  _∘CH_ : ∀ {X Y Z} → CHom Y Z → CHom X Y → CHom X Z
  _∘CH_ {X} {Y} {Z} (chom u₂ w₂ s₂) (chom u₁ w₁ s₁) = chom (u₂ ∘E u₁) (w₂ ∘ w₁)
    (le-tr (≡→le (assoc w₂ w₁ (arr X)))
    (le-tr (whiskˡ w₂ s₁)
    (le-tr (≡→le (sym (assoc w₂ (arr Y) (pH u₁))))
    (le-tr (whiskʳ (pH u₁) s₂)
    (le-tr (≡→le (assoc (arr Z) (pH u₂) (pH u₁)))
           (≡→le (cong (arr Z ∘_) (sym (pH-∘ u₂ u₁)))))))))

  -- r : [D¹, E] → p ↓ C on objects and 1-cells
  r : ∀ {x y} → HomE x y → CObj
  r {x} {y} z = cobj x (fst y) (pH z)

  rV : ∀ {x y x′ y′} (z : HomE x y) (z′ : HomE x′ y′)
       (uu : HomE x x′) (ub : HomE y y′) → leE (ub ∘E z) (z′ ∘E uu)
     → CHom (r z) (r z′)
  rV z z′ uu ub s = chom uu (pH ub)
    (le-tr (≡→le (sym (pH-∘ ub z)))
    (le-tr (pH-mono s) (≡→le (pH-∘ z′ uu))))

-- CF-L data for p (see the header).
record CFL (C : PosCat) (P : PosFib C) : Set where
  open PosCat C
  open PosFib P
  open Setting C P
  field
    t       : (X : CObj) → Fib (cod X)
    ℓo      : (X : CObj) → HomE (ob X) (cod X , t X)
    ℓo-over : ∀ X → pH (ℓo X) ≡ arr X
    ℓa      : ∀ {X Y} → CHom X Y → HomE (cod X , t X) (cod Y , t Y)
    ℓa-over : ∀ {X Y} (F : CHom X Y) → pH (ℓa F) ≡ w F
    ℓa-sq   : ∀ {X Y} (F : CHom X Y) → leE (ℓa F ∘E ℓo X) (ℓo Y ∘E u F)
    ℓa-id   : ∀ X → ℓa (idCH X) ≡ idE
    ℓa-∘    : ∀ {X Y Z} (G : CHom Y Z) (F : CHom X Y) → ℓa (G ∘CH F) ≡ ℓa G ∘E ℓa F
    ℓa-mono : ∀ {X Y} {F G : CHom X Y} → leE (u F) (u G) → le (w F) (w G)
            → leE (ℓa F) (ℓa G)
    ε       : ∀ {x y} (z : HomE x y) → HomE (fst y , t (r z)) y
    ε-over  : ∀ {x y} (z : HomE x y) → pH (ε z) ≡ id
    ε-sq    : ∀ {x y} (z : HomE x y) → leE (ε z ∘E ℓo (r z)) z
    ε-nat   : ∀ {x y x′ y′} (z : HomE x y) (z′ : HomE x′ y′)
              (uu : HomE x x′) (ub : HomE y y′) (s : leE (ub ∘E z) (z′ ∘E uu))
            → leE (ub ∘E ε z) (ε z′ ∘E ℓa (rV z z′ uu ub s))
    -- triangle: ε_{ℓ X} ∘ ℓ(η_X) = 1, with η_X : X → r (ℓo X) the
    -- identity comma 1-cell
    tri     : ∀ X (s : le (id ∘ arr X) (pH (ℓo X) ∘ pH idE))
            → ε (ℓo X) ∘E ℓa {X} {r (ℓo X)} (chom idE id s) ≡ idE
    -- marked clause (♮): ℓ restricts to the marked comma and cotensor
    -- (after conjugating along the comparison iso j ℓ^♮ ≅ ℓ j, whose
    -- components are invertible squares, ℓ^♮ is ℓ itself on pseudo
    -- comma 1-cells, which it sends to pseudo squares; see the header) and ℓ^♮ ⊣ r^♮ with the same (identity)
    -- unit and a counit ε♮ with pseudo components whose naturality cells
    -- at pseudo squares are equalities.
    ℓa-ps     : ∀ {X Y} (F : CHom X Y) → w F ∘ arr X ≡ arr Y ∘ pH (u F)
              → ℓa F ∘E ℓo X ≡ ℓo Y ∘E u F
    ε♮        : ∀ {x y} (z : HomE x y) → HomE (fst y , t (r z)) y
    ε♮-over   : ∀ {x y} (z : HomE x y) → pH (ε♮ z) ≡ id
    ε♮-ps     : ∀ {x y} (z : HomE x y) → ε♮ z ∘E ℓo (r z) ≡ z
    ε♮-nat-ps : ∀ {x y x′ y′} (z : HomE x y) (z′ : HomE x′ y′)
                (uu : HomE x x′) (ub : HomE y y′) (s : leE (ub ∘E z) (z′ ∘E uu))
              → ub ∘E z ≡ z′ ∘E uu
              → ub ∘E ε♮ z ≡ ε♮ z′ ∘E ℓa (rV z z′ uu ub s)
    tri♮      : ∀ X (s : le (id ∘ arr X) (pH (ℓo X) ∘ pH idE))
              → ε♮ (ℓo X) ∘E ℓa {X} {r (ℓo X)} (chom idE id s) ≡ idE

module Theorem (C : PosCat) (P : PosFib C) (L : CFL C P) where
  open PosCat C
  open PosFib P
  open Setting C P
  open CFL L

  TT : CObj → EOb
  TT X = cod X , t X

  ℓa-cong : ∀ {X Y} {F G : CHom X Y} → u F ≡ u G → w F ≡ w G → ℓa F ≡ ℓa G
  ℓa-cong p q = cong ℓa (CHom-≡ p q)

  ----------------------------------------------------------------------
  -- Step 0: precomposition with a cocartesian 1-cell ℓo X is injective
  -- on 1-cells over the same base 1-cell.

  private
    sq-rep : ∀ {X Y} (a : HomE (TT X) Y)
           → le ((pH a ∘ id) ∘ arr X) (pH (a ∘E ℓo X) ∘ pH (idE {ob X}))
    sq-rep {X} a =
      ≡→le ((pH a ∘ id) ∘ arr X     ≡⟨ cong (_∘ arr X) (idr (pH a)) ⟩
            pH a ∘ arr X            ≡⟨ cong (pH a ∘_) (sym (ℓo-over X)) ⟩
            pH a ∘ pH (ℓo X)        ≡⟨ sym (pH-∘ a (ℓo X)) ⟩
            pH (a ∘E ℓo X)          ≡⟨ sym (idr _) ⟩
            pH (a ∘E ℓo X) ∘ id     ≡⟨ cong (pH (a ∘E ℓo X) ∘_) (sym pH-id) ⟩
            pH (a ∘E ℓo X) ∘ pH (idE {ob X}) ∎)


    -- a = ε♮ (a ∘ ℓo X) ∘ ℓa (1, p a): the representation used in step 0
    rep : ∀ {X Y} (a : HomE (TT X) Y)
        → a ≡ ε♮ (a ∘E ℓo X) ∘E ℓa {X} {r (a ∘E ℓo X)}
                   (chom idE (pH a ∘ id) (sq-rep a))
    rep {X} a =
      a                                                       ≡⟨ sym (idrE a) ⟩
      a ∘E idE                                                ≡⟨ cong (a ∘E_) (sym (tri♮ X s₀)) ⟩
      a ∘E (ε♮ (ℓo X) ∘E ℓa η)                                 ≡⟨ sym (assocE a (ε♮ (ℓo X)) (ℓa η)) ⟩
      (a ∘E ε♮ (ℓo X)) ∘E ℓa η                                 ≡⟨ cong (_∘E ℓa η) nat ⟩
      (ε♮ z ∘E ℓa V) ∘E ℓa η                                   ≡⟨ assocE (ε♮ z) (ℓa V) (ℓa η) ⟩
      ε♮ z ∘E (ℓa V ∘E ℓa η)                                   ≡⟨ cong (ε♮ z ∘E_) (sym (ℓa-∘ V η)) ⟩
      ε♮ z ∘E ℓa (V ∘CH η)                                     ≡⟨ cong (ε♮ z ∘E_) (ℓa-cong (idlE idE) refl) ⟩
      ε♮ z ∘E ℓa (chom idE (pH a ∘ id) (sq-rep a))             ∎
      where
        z = a ∘E ℓo X
        s₀ : le (id ∘ arr X) (pH (ℓo X) ∘ pH (idE {ob X}))
        s₀ = le-tr (≡→le (idl (arr X)))
               (≡→le (sym (trans (cong (_∘ pH (idE {ob X})) (ℓo-over X))
                              (trans (cong (arr X ∘_) pH-id) (idr (arr X))))))
        η = chom {X} {r (ℓo X)} idE id s₀
        sV : leE (a ∘E ℓo X) (z ∘E idE)
        sV = ≡→leE (sym (idrE z))
        V = rV (ℓo X) z idE a sV
        nat : a ∘E ε♮ (ℓo X) ≡ ε♮ z ∘E ℓa V
        nat = ε♮-nat-ps (ℓo X) z idE a sV (sym (idrE z))

  inj : ∀ {X Y} (a b : HomE (TT X) Y) → pH a ≡ pH b
      → a ∘E ℓo X ≡ b ∘E ℓo X → a ≡ b
  inj {X} {Y} a b pq e = trans (rep a) (trans (lem (a ∘E ℓo X) (b ∘E ℓo X) e (pH a ∘ id) (pH b ∘ id)
                                                  (cong (_∘ id) pq) (sq-rep a) (sq-rep b))
                                           (sym (rep b)))
    where
      lem : ∀ (z z′ : HomE (ob X) Y) → z ≡ z′ → (w₁ w₂ : Hom (cod X) (fst Y)) → w₁ ≡ w₂
          → (s₁ : le (w₁ ∘ arr X) (pH z ∘ pH (idE {ob X}))) (s₂ : le (w₂ ∘ arr X) (pH z′ ∘ pH (idE {ob X})))
          → ε♮ z ∘E ℓa {X} {r z} (chom idE w₁ s₁) ≡ ε♮ z′ ∘E ℓa {X} {r z′} (chom idE w₂ s₂)
      lem z .z refl w₁ .w₁ refl s₁ s₂ = cong (λ s → ε♮ z ∘E ℓa {X} {r z} (chom idE w₁ s)) (le-irr s₁ s₂)

  ----------------------------------------------------------------------
  -- The lax counit ε has pseudo components and agrees with ε♮
  -- (only antisymmetry and the axioms above are used).

  ε♮≤ε : ∀ {x y} (z : HomE x y) → leE (ε♮ z) (ε z)
  ε♮≤ε {x} {y} z =
    le-trE (≡→leE (sym lhs)) (le-trE (whiskʳE (ℓa η) nat) (≡→leE rhs))
    where
      X = r z
      s₀ : le (id ∘ arr X) (pH (ℓo X) ∘ pH idE)
      s₀ = le-tr (≡→le (idl (arr X)))
             (≡→le (sym (trans (cong (_∘ pH idE) (ℓo-over X))
                            (trans (cong (arr X ∘_) pH-id) (idr (arr X))))))
      η = chom {X} {r (ℓo X)} idE id s₀
      sV : leE (ε♮ z ∘E ℓo X) (z ∘E idE)
      sV = ≡→leE (trans (ε♮-ps z) (sym (idrE z)))
      V = rV (ℓo X) z idE (ε♮ z) sV
      nat : leE (ε♮ z ∘E ε (ℓo X)) (ε z ∘E ℓa V)
      nat = ε-nat (ℓo X) z idE (ε♮ z) sV
      lhs : (ε♮ z ∘E ε (ℓo X)) ∘E ℓa η ≡ ε♮ z
      lhs = trans (assocE (ε♮ z) (ε (ℓo X)) (ℓa η))
                  (trans (cong (ε♮ z ∘E_) (tri X s₀)) (idrE (ε♮ z)))
      rhs : (ε z ∘E ℓa V) ∘E ℓa η ≡ ε z
      rhs = trans (assocE (ε z) (ℓa V) (ℓa η))
            (trans (cong (ε z ∘E_) (sym (ℓa-∘ V η)))
            (trans (cong (ε z ∘E_) (trans (ℓa-cong {F = V ∘CH η} {G = idCH X}
                                              (idlE idE)
                                              (trans (idr _) (ε♮-over z)))
                                          (ℓa-id X)))
                   (idrE (ε z))))

  ε-ps : ∀ {x y} (z : HomE x y) → ε z ∘E ℓo (r z) ≡ z
  ε-ps z = le-antiE (ε-sq z)
             (le-trE (≡→leE (sym (ε♮-ps z))) (whiskʳE (ℓo (r z)) (ε♮≤ε z)))

  ε≡ε♮ : ∀ {x y} (z : HomE x y) → ε z ≡ ε♮ z
  ε≡ε♮ z = inj {r z} (ε z) (ε♮ z) (trans (ε-over z) (sym (ε♮-over z)))
             (trans (ε-ps z) (sym (ε♮-ps z)))

  ----------------------------------------------------------------------
  -- The Riehl–Verity h on the lax slice a ↓ C, a = fst e.

  module _ (e : EOb) where
    a₀ : Ob
    a₀ = fst e

    S : ∀ {c} → Hom a₀ c → CObj
    S {c} φ = cobj e c φ

    -- h on a slice 1-cell (k, θ) : (c, φ) → (d, ψ), θ : k ∘ φ ≤ ψ
    sqh : ∀ {c d} {φ : Hom a₀ c} {ψ : Hom a₀ d} (k : Hom c d)
        → le (k ∘ φ) ψ → le (k ∘ φ) (ψ ∘ pH (idE {e}))
    sqh {ψ = ψ} k θ = le-tr θ (≡→le (sym (trans (cong (ψ ∘_) pH-id) (idr ψ))))

    Fh : ∀ {c d} {φ : Hom a₀ c} {ψ : Hom a₀ d} (k : Hom c d) → le (k ∘ φ) ψ
       → CHom (S φ) (S ψ)
    Fh k θ = chom idE k (sqh k θ)

    h : ∀ {c d} {φ : Hom a₀ c} {ψ : Hom a₀ d} (k : Hom c d) → le (k ∘ φ) ψ
      → HomE (TT (S φ)) (TT (S ψ))
    h k θ = ℓa (Fh k θ)

    h-functor : ∀ {c d d′} {φ : Hom a₀ c} {ψ : Hom a₀ d} {ψ′ : Hom a₀ d′}
                (k : Hom c d) (θ : le (k ∘ φ) ψ) (k′ : Hom d d′) (θ′ : le (k′ ∘ ψ) ψ′)
                (θ″ : le ((k′ ∘ k) ∘ φ) ψ′)
              → h (k′ ∘ k) θ″ ≡ h k′ θ′ ∘E h k θ
    h-functor k θ k′ θ′ θ″ = trans (ℓa-cong (sym (idlE idE)) refl) (ℓa-∘ (Fh k′ θ′) (Fh k θ))

    h-id : ∀ {c} {φ : Hom a₀ c} (θ : le (id ∘ φ) φ) → h id θ ≡ idE
    h-id {φ = φ} θ = trans (ℓa-cong refl refl) (ℓa-id (S φ))

    h-mono : ∀ {c d} {φ : Hom a₀ c} {ψ : Hom a₀ d} (k k′ : Hom c d)
             (θ : le (k ∘ φ) ψ) (θ′ : le (k′ ∘ φ) ψ) → le k k′ → leE (h k θ) (h k′ θ′)
    h-mono k k′ θ θ′ kk = ℓa-mono le-reflE kk

    --------------------------------------------------------------------
    -- Strong cocartesianness.
    --
    -- A lax square of a ↓ C between cocartesian 1-cells:
    --   t₁ = σ : (c, φ) → (c′, φ′) with σ ∘ φ ≡ φ′   (invertible filler)
    --   t₂ = τ : (d, ψ) → (d′, ψ′) with τ ∘ ψ ≡ ψ′
    --   u  = (k, θ) : (c, φ) → (d, ψ),  ū = (k′, θ′) : (c′, φ′) → (d′, ψ′)
    --   lax : k′ ∘ σ ≤ τ ∘ k.
    -- Its image under h is the 1-cell (h k, h k′) of [D¹, E] from h σ to
    -- h τ.  Claim: ε's naturality cell there is an equality.

    strongly-cocartesian :
      ∀ {c c′ d d′} {φ : Hom a₀ c} {φ′ : Hom a₀ c′} {ψ : Hom a₀ d} {ψ′ : Hom a₀ d′}
        (σ : Hom c c′) (eσ : σ ∘ φ ≡ φ′) (τ : Hom d d′) (eτ : τ ∘ ψ ≡ ψ′)
        (k : Hom c d) (θ : le (k ∘ φ) ψ) (k′ : Hom c′ d′) (θ′ : le (k′ ∘ φ′) ψ′)
        (lax : le (k′ ∘ σ) (τ ∘ k))
        (s : leE (h k′ θ′ ∘E h σ (≡→le eσ)) (h τ (≡→le eτ) ∘E h k θ))
      → h k′ θ′ ∘E ε (h σ (≡→le eσ))
        ≡ ε (h τ (≡→le eτ)) ∘E ℓa (rV (h σ (≡→le eσ)) (h τ (≡→le eτ)) (h k θ) (h k′ θ′) s)
    strongly-cocartesian {c} {c′} {d} {d′} {φ} {.(σ ∘ φ)} {ψ} {.(τ ∘ ψ)}
                         σ refl τ refl k θ k′ θ′ lax s =
      inj {Xσ} aa bb pH-eq (le-antiE (whiskʳE χσ step1) step3)
      where
        hσ = h σ (≡→le refl)
        hτ = h τ (≡→le refl)
        hk = h k θ
        hk′ = h k′ θ′
        χφ = ℓo (S φ)
        χψ = ℓo (S ψ)
        Xσ = r hσ
        Xτ = r hτ
        χσ = ℓo Xσ
        e₁ = ε hσ
        e₂ = ε hτ
        Z = rV hσ hτ hk hk′ s
        aa = hk′ ∘E e₁
        bb = e₂ ∘E ℓa Z

        pHhσ : pH hσ ≡ σ
        pHhσ = ℓa-over (Fh σ (≡→le refl))
        pHhτ : pH hτ ≡ τ
        pHhτ = ℓa-over (Fh τ (≡→le refl))

        -- step 1: lax naturality of ε
        step1 : leE aa bb
        step1 = ε-nat hσ hτ hk hk′ s

        -- p aa ≡ p bb (both are k′)
        pH-eq : pH aa ≡ pH bb
        pH-eq =
          pH (hk′ ∘E e₁)        ≡⟨ pH-∘ hk′ e₁ ⟩
          pH hk′ ∘ pH e₁        ≡⟨ cong (pH hk′ ∘_) (ε-over hσ) ⟩
          pH hk′ ∘ id           ≡⟨ idr _ ⟩
          pH hk′                ≡⟨ sym (idl _) ⟩
          id ∘ pH hk′           ≡⟨ cong (id ∘_) (sym (ℓa-over Z)) ⟩
          id ∘ pH (ℓa Z)        ≡⟨ cong (_∘ pH (ℓa Z)) (sym (ε-over hτ)) ⟩
          pH e₂ ∘ pH (ℓa Z)     ≡⟨ sym (pH-∘ e₂ (ℓa Z)) ⟩
          pH (e₂ ∘E ℓa Z)       ∎

        -- step 2a: ℓa G₁ ≡ χσ, G₁ = (χφ, σ) : S φ → Xσ
        eG₁ : σ ∘ φ ≡ pH hσ ∘ pH χφ
        eG₁ = sym (trans (cong (_∘ pH χφ) pHhσ) (cong (σ ∘_) (ℓo-over (S φ))))
        G₁ : CHom (S φ) Xσ
        G₁ = chom χφ σ (≡→le eG₁)
        ℓG₁ : ℓa G₁ ≡ χσ
        ℓG₁ = inj {S φ} (ℓa G₁) χσ
                (trans (ℓa-over G₁) (sym (trans (ℓo-over Xσ) pHhσ)))
                (ℓa-ps G₁ eG₁)

        -- step 2b: e₂ ∘ ℓa G₂ ≡ 1, G₂ = (χψ, 1) : S (τ ∘ ψ) → Xτ
        eG₂ : id ∘ (τ ∘ ψ) ≡ pH hτ ∘ pH χψ
        eG₂ = trans (idl _) (sym (trans (cong (_∘ pH χψ) pHhτ) (cong (τ ∘_) (ℓo-over (S ψ)))))
        G₂ : CHom (S (τ ∘ ψ)) Xτ
        G₂ = chom χψ id (≡→le eG₂)
        hτχψ : hτ ∘E χψ ≡ ℓo (S (τ ∘ ψ))
        hτχψ = trans (ℓa-ps (Fh τ (≡→le refl))
                       (sym (trans (cong ((τ ∘ ψ) ∘_) pH-id) (idr _))))
                     (idrE _)
        e₂G₂ : e₂ ∘E ℓa G₂ ≡ idE
        e₂G₂ = inj {S (τ ∘ ψ)} (e₂ ∘E ℓa G₂) idE
                 (trans (pH-∘ e₂ (ℓa G₂))
                   (trans (cong₂ _∘_ (ε-over hτ) (ℓa-over G₂))
                     (trans (idl id) (sym pH-id))))
                 ((e₂ ∘E ℓa G₂) ∘E ℓo (S (τ ∘ ψ))   ≡⟨ assocE e₂ (ℓa G₂) _ ⟩
                  e₂ ∘E (ℓa G₂ ∘E ℓo (S (τ ∘ ψ)))   ≡⟨ cong (e₂ ∘E_) (ℓa-ps G₂ eG₂) ⟩
                  e₂ ∘E (ℓo Xτ ∘E χψ)               ≡⟨ sym (assocE e₂ (ℓo Xτ) χψ) ⟩
                  (e₂ ∘E ℓo Xτ) ∘E χψ               ≡⟨ cong (_∘E χψ) (ε-ps hτ) ⟩
                  hτ ∘E χψ                          ≡⟨ hτχψ ⟩
                  ℓo (S (τ ∘ ψ))                    ≡⟨ sym (idlE _) ⟩
                  idE ∘E ℓo (S (τ ∘ ψ))             ∎)

        -- step 3: A₁ = Z ∘ G₁ ≤ A₂ = G₂ ∘ F₃ in the comma, F₃ = (1, k′ ∘ σ)
        θ₃ : le ((k′ ∘ σ) ∘ φ) (τ ∘ ψ)
        θ₃ = le-tr (≡→le (assoc k′ σ φ)) θ′
        F₃ = Fh (k′ ∘ σ) θ₃
        A₁ = Z ∘CH G₁
        A₂ = G₂ ∘CH F₃
        uA : leE (u A₁) (u A₂)
        uA = ℓa-sq (Fh k θ)
        wA : le (w A₁) (w A₂)
        wA = ≡→le (trans (cong (_∘ σ) (ℓa-over (Fh k′ θ′))) (sym (idl _)))
        ℓA₁ : ℓa A₁ ≡ ℓa Z ∘E χσ
        ℓA₁ = trans (ℓa-∘ Z G₁) (cong (ℓa Z ∘E_) ℓG₁)
        ℓA₂ : ℓa A₂ ≡ ℓa G₂ ∘E (hk′ ∘E hσ)
        ℓA₂ = trans (ℓa-∘ G₂ F₃) (cong (ℓa G₂ ∘E_) (h-functor σ (≡→le refl) k′ θ′ θ₃))

        step3 : leE (bb ∘E χσ) (aa ∘E χσ)
        step3 =
          le-trE (≡→leE (assocE e₂ (ℓa Z) χσ))
          (le-trE (whiskˡE e₂ (le-trE (≡→leE (sym ℓA₁))
                              (le-trE (ℓa-mono uA wA) (≡→leE ℓA₂))))
          (≡→leE
            (e₂ ∘E (ℓa G₂ ∘E (hk′ ∘E hσ))     ≡⟨ sym (assocE e₂ (ℓa G₂) _) ⟩
             (e₂ ∘E ℓa G₂) ∘E (hk′ ∘E hσ)     ≡⟨ cong (_∘E (hk′ ∘E hσ)) e₂G₂ ⟩
             idE ∘E (hk′ ∘E hσ)               ≡⟨ idlE _ ⟩
             hk′ ∘E hσ                        ≡⟨ cong (hk′ ∘E_) (sym (ε-ps hσ)) ⟩
             hk′ ∘E (e₁ ∘E χσ)                ≡⟨ sym (assocE hk′ e₁ χσ) ⟩
             (hk′ ∘E e₁) ∘E χσ                ∎)))

    -- Components: ε is invertible at h σ for σ cocartesian (h preserves
    -- cocartesian 1-cells), with explicit inverse ℓ(χφ, 1).
    component-inv :
      ∀ {c c′} {φ : Hom a₀ c} (σ : Hom c c′)
      → Σ (HomE (TT (S (σ ∘ φ))) (TT (r (h {φ = φ} σ (≡→le refl))))) λ g →
          (ε (h σ (≡→le refl)) ∘E g ≡ idE) × (g ∘E ε (h σ (≡→le refl)) ≡ idE)
    component-inv {c} {c′} {φ} σ = g , left , right
      where
        hσ = h {φ = φ} σ (≡→le refl)
        χφ = ℓo (S φ)
        Xσ = r hσ
        pHhσ : pH hσ ≡ σ
        pHhσ = ℓa-over (Fh σ (≡→le refl))
        eG : id ∘ (σ ∘ φ) ≡ pH hσ ∘ pH χφ
        eG = trans (idl _) (sym (trans (cong (_∘ pH χφ) pHhσ) (cong (σ ∘_) (ℓo-over (S φ)))))
        G : CHom (S (σ ∘ φ)) Xσ
        G = chom χφ id (≡→le eG)
        g = ℓa G
        hσχφ : hσ ∘E χφ ≡ ℓo (S (σ ∘ φ))
        hσχφ = trans (ℓa-ps (Fh σ (≡→le refl))
                       (sym (trans (cong ((σ ∘ φ) ∘_) pH-id) (idr _))))
                     (idrE _)
        left : ε hσ ∘E g ≡ idE
        left = inj {S (σ ∘ φ)} (ε hσ ∘E g) idE
                 (trans (pH-∘ (ε hσ) g)
                   (trans (cong₂ _∘_ (ε-over hσ) (ℓa-over G))
                     (trans (idl id) (sym pH-id))))
                 (trans (assocE (ε hσ) g _)
                 (trans (cong (ε hσ ∘E_) (ℓa-ps G eG))
                 (trans (sym (assocE (ε hσ) (ℓo Xσ) χφ))
                 (trans (cong (_∘E χφ) (ε-ps hσ))
                 (trans hσχφ (sym (idlE _)))))))
        -- g ∘ hσ = ℓa (G ∘ Fh σ) = ℓa (χφ, σ) = ℓo Xσ
        eG₁ : σ ∘ φ ≡ pH hσ ∘ pH χφ
        eG₁ = sym (trans (cong (_∘ pH χφ) pHhσ) (cong (σ ∘_) (ℓo-over (S φ))))
        G₁ : CHom (S φ) Xσ
        G₁ = chom χφ σ (≡→le eG₁)
        ℓG₁ : ℓa G₁ ≡ ℓo Xσ
        ℓG₁ = inj {S φ} (ℓa G₁) (ℓo Xσ)
                (trans (ℓa-over G₁) (sym (trans (ℓo-over Xσ) pHhσ)))
                (ℓa-ps G₁ eG₁)
        ghσ : g ∘E hσ ≡ ℓo Xσ
        ghσ = trans (sym (ℓa-∘ G (Fh σ (≡→le refl))))
                    (trans (ℓa-cong (idrE χφ) (idl σ)) ℓG₁)
        right : g ∘E ε hσ ≡ idE
        right = inj {Xσ} (g ∘E ε hσ) idE
                  (trans (pH-∘ g (ε hσ))
                    (trans (cong₂ _∘_ (ℓa-over G) (ε-over hσ))
                      (trans (idl id) (sym pH-id))))
                  (trans (assocE g (ε hσ) (ℓo Xσ))
                  (trans (cong (g ∘E_) (ε-ps hσ))
                  (trans ghσ (sym (idlE _)))))

    -- The square hypothesis s is derivable from lax, so the theorem
    -- covers every lax square of a ↓ C between cocartesian 1-cells.
    square-of-lax :
      ∀ {c c′ d d′} {φ : Hom a₀ c} {ψ : Hom a₀ d}
        (σ : Hom c c′) (τ : Hom d d′)
        (k : Hom c d) (θ : le (k ∘ φ) ψ) (k′ : Hom c′ d′) (θ′ : le (k′ ∘ (σ ∘ φ)) (τ ∘ ψ))
      → le (k′ ∘ σ) (τ ∘ k)
      → leE (h k′ θ′ ∘E h σ (≡→le refl)) (h τ (≡→le refl) ∘E h k θ)
    square-of-lax {φ = φ} {ψ = ψ} σ τ k θ k′ θ′ lax =
      le-trE (≡→leE (sym (h-functor σ (≡→le refl) k′ θ′ θ₁)))
      (le-trE (h-mono (k′ ∘ σ) (τ ∘ k) θ₁ θ₂ lax)
              (≡→leE (h-functor k θ τ (≡→le refl) θ₂)))
      where
        θ₁ : le ((k′ ∘ σ) ∘ φ) (τ ∘ ψ)
        θ₁ = le-tr (≡→le (assoc k′ σ φ)) θ′
        θ₂ : le ((τ ∘ k) ∘ φ) (τ ∘ ψ)
        θ₂ = le-tr (≡→le (assoc τ k φ)) (whiskˡ τ θ)

    strongly-cocartesian′ :
      ∀ {c c′ d d′} {φ : Hom a₀ c} {ψ : Hom a₀ d}
        (σ : Hom c c′) (τ : Hom d d′)
        (k : Hom c d) (θ : le (k ∘ φ) ψ) (k′ : Hom c′ d′) (θ′ : le (k′ ∘ (σ ∘ φ)) (τ ∘ ψ))
        (lax : le (k′ ∘ σ) (τ ∘ k))
      → h k′ θ′ ∘E ε (h σ (≡→le refl))
        ≡ ε (h τ (≡→le refl)) ∘E ℓa (rV (h σ (≡→le refl)) (h τ (≡→le refl)) (h k θ) (h k′ θ′)
                                        (square-of-lax σ τ k θ k′ θ′ lax))
    strongly-cocartesian′ σ τ k θ k′ θ′ lax =
      strongly-cocartesian σ refl τ refl k θ k′ θ′ lax (square-of-lax σ τ k θ k′ θ′ lax)

------------------------------------------------------------------------
-- Non-vacuity: the CF-L hypotheses are satisfiable for every C, by the
-- identity fibration 1 : C → C (Fib c = ⊤, ℓ(x, s) = s, ε = 1).

module IdentityInstance (C : PosCat) where
  open PosCat C

  private
    ≡→le′ : ∀ {x y} {f g : Hom x y} → f ≡ g → le f g
    ≡→le′ refl = le-refl

  P : PosFib C
  P = record
    { Fib = λ _ → ⊤ ; HomE = λ x y → Hom (fst x) (fst y)
    ; idE = id ; _∘E_ = _∘_ ; idlE = idl ; idrE = idr ; assocE = assoc
    ; leE = le ; le-irrE = le-irr ; le-reflE = le-refl ; le-trE = le-tr
    ; le-antiE = le-anti ; whiskˡE = whiskˡ ; whiskʳE = whiskʳ
    ; pH = λ f → f ; pH-id = refl ; pH-∘ = λ _ _ → refl ; pH-mono = λ p → p }

  open Setting C P

  L : CFL C P
  L = record
    { t = λ _ → tt
    ; ℓo = λ X → arr X ; ℓo-over = λ _ → refl
    ; ℓa = λ F → w F ; ℓa-over = λ _ → refl ; ℓa-sq = λ F → sq F
    ; ℓa-id = λ _ → refl ; ℓa-∘ = λ _ _ → refl ; ℓa-mono = λ _ q → q
    ; ε = λ _ → id ; ε-over = λ _ → refl ; ε-sq = λ z → ≡→le′ (idl z)
    ; ε-nat = λ z z′ uu ub s → ≡→le′ (trans (idr ub) (sym (idl ub)))
    ; tri = λ X s → idl id
    ; ℓa-ps = λ F e → e
    ; ε♮ = λ _ → id ; ε♮-over = λ _ → refl ; ε♮-ps = λ z → idl z
    ; ε♮-nat-ps = λ z z′ uu ub s e → trans (idr ub) (sym (idl ub))
    ; tri♮ = λ X s → idl id }

  -- the theorem applies to it
  open Theorem C P L using (strongly-cocartesian′) public
