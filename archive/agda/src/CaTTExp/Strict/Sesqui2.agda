------------------------------------------------------------------------
-- A setoid sesquicategory with a strict interchange law is a strict
-- 2-category (open-issues E15; `notes/archive/gray-enrichment-agda.md`, H2).
--
-- `Sesq2≈` is single-set, like `CatT≈ 2` (CaTTExp.Strict.TruncCat):
-- cells of every dimension in one setoid, with faces src n, tgt n
-- (n < 2) satisfying the globular laws, and
--   * a vertical composite c1 (composition along 1-faces), with units
--     and associativity;
--   * a horizontal composite h along 0-faces, required to behave only
--     when one of its two arguments has dimension ≤ 1 (`D1 x`:
--     src 1 x ≈ x), i.e. whiskering and the composite of 1-cells, with
--     the sesquicategory laws: boundaries, units, associativity when two
--     of the three arguments have dimension ≤ 1, and whiskering
--     preserves vertical composites. We write x ▷ g := h x g and
--     f ◁ y := h f y for g, f of dimension ≤ 1. The unit laws
--     unit-l0/unit-r0 carry no hypothesis because src 0 x and tgt 0 x
--     have dimension ≤ 1, so they are whiskerings;
--   * the interchange law for cells x, y composable along 0 (it has
--     content only when both are 2-cells):
--     (x ▷ s₁y) · (t₁x ◁ y) ≈ (s₁x ◁ y) · (x ▷ t₁y).
-- No horizontal composite of two 2-cells is given. `Derived.c0` defines
-- it by whiskering, c0 x y = (x ▷ s₁y) · (t₁x ◁ y), and
-- `Derived.toCat` proves every axiom of `CatT≈ 2` for (c0, c1), so
-- `ToOmega.toω (toCat 𝒮)` is a setoid strict ω-category. Every axiom
-- of c0 (faces, units, associativity) uses only the sesquicategory
-- laws; the interchange field is used once, in the interchange of c0
-- and c1 (`ic-c0`). This is the classical (folklore) fact that a
-- sesquicategory with interchange is a 2-category (sesquicategories:
-- Street, "Categorical structures", Handbook of Algebra 1, 1996).
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.Sesqui2 where

open import CaTTExp.Prelude
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂)
open import CaTTExp.Strict.Omega using (_≤_; _<_; z≤n; s≤s)
open import CaTTExp.Strict.TruncCat using (CatT≈)

private
  0<1 : 0 < 1
  0<1 = s≤s z≤n
  0<2 : 0 < 2
  0<2 = s≤s z≤n
  1<2 : 1 < 2
  1<2 = s≤s (s≤s z≤n)
  0≤1 : 0 ≤ 1
  0≤1 = z≤n
  1≤1 : 1 ≤ 1
  1≤1 = s≤s z≤n

record Sesq2≈ : Set₁ where
  infix 4 _≈_
  field
    C       : Set
    _≈_     : C → C → Set
    ≈-refl  : ∀ {x} → x ≈ x
    ≈-sym   : ∀ {x y} → x ≈ y → y ≈ x
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z

    src : Nat → C → C
    tgt : Nat → C → C

    -- the globular part, as in CatT≈ 2
    src-cong  : ∀ n {x y} → n < 2 → x ≈ y → src n x ≈ src n y
    tgt-cong  : ∀ n {x y} → n < 2 → x ≈ y → tgt n x ≈ tgt n y
    src-src-< : ∀ {m n} x → m < n → n < 2 → src m (src n x) ≈ src m x
    src-tgt-< : ∀ {m n} x → m < n → n < 2 → src m (tgt n x) ≈ src m x
    tgt-src-< : ∀ {m n} x → m < n → n < 2 → tgt m (src n x) ≈ tgt m x
    tgt-tgt-< : ∀ {m n} x → m < n → n < 2 → tgt m (tgt n x) ≈ tgt m x
    src-src-≥ : ∀ {m n} x → n ≤ m → m < 2 → src m (src n x) ≈ src n x
    tgt-src-≥ : ∀ {m n} x → n ≤ m → m < 2 → tgt m (src n x) ≈ src n x
    src-tgt-≥ : ∀ {m n} x → n ≤ m → m < 2 → src m (tgt n x) ≈ tgt n x
    tgt-tgt-≥ : ∀ {m n} x → n ≤ m → m < 2 → tgt m (tgt n x) ≈ tgt n x

  -- dimension ≤ 1
  D1 : C → Set
  D1 x = src 1 x ≈ x

  -- at least two of three cells have dimension ≤ 1
  Two : C → C → C → Set
  Two x y z = (D1 x × D1 y) ⊎ ((D1 x × D1 z) ⊎ (D1 y × D1 z))

  field
    -- vertical composition
    c1      : ∀ x y → tgt 1 x ≈ src 1 y → C
    c1-cong : ∀ {x x′ y y′} (p : tgt 1 x ≈ src 1 y) (p′ : tgt 1 x′ ≈ src 1 y′) →
              x ≈ x′ → y ≈ y′ → c1 x y p ≈ c1 x′ y′ p′
    src-c1  : ∀ x y p → src 1 (c1 x y p) ≈ src 1 x
    tgt-c1  : ∀ x y p → tgt 1 (c1 x y p) ≈ tgt 1 y
    src0-c1 : ∀ x y p → src 0 (c1 x y p) ≈ src 0 x
    tgt0-c1 : ∀ x y p → tgt 0 (c1 x y p) ≈ tgt 0 y
    unit-l1 : ∀ x p → c1 (src 1 x) x p ≈ x
    unit-r1 : ∀ x p → c1 x (tgt 1 x) p ≈ x
    assoc1  : ∀ x y z p q p′ q′ → c1 (c1 x y p) z q ≈ c1 x (c1 y z p′) q′

    -- horizontal composition with a cell of dimension ≤ 1 (whiskering)
    h       : ∀ x y → tgt 0 x ≈ src 0 y → C
    h-cong  : ∀ {x x′ y y′} → D1 x ⊎ D1 y → (p : tgt 0 x ≈ src 0 y) (p′ : tgt 0 x′ ≈ src 0 y′) →
              x ≈ x′ → y ≈ y′ → h x y p ≈ h x′ y′ p′
    src-h   : ∀ x y p → D1 x ⊎ D1 y → src 0 (h x y p) ≈ src 0 x
    tgt-h   : ∀ x y p → D1 x ⊎ D1 y → tgt 0 (h x y p) ≈ tgt 0 y
    src1-h  : ∀ x y p → D1 x ⊎ D1 y → ∀ q → src 1 (h x y p) ≈ h (src 1 x) (src 1 y) q
    tgt1-h  : ∀ x y p → D1 x ⊎ D1 y → ∀ q → tgt 1 (h x y p) ≈ h (tgt 1 x) (tgt 1 y) q
    unit-l0 : ∀ x p → h (src 0 x) x p ≈ x
    unit-r0 : ∀ x p → h x (tgt 0 x) p ≈ x
    assoc0  : ∀ x y z → Two x y z → ∀ p q p′ q′ → h (h x y p) z q ≈ h x (h y z p′) q′
    h-c1-l  : ∀ f x y p → D1 f → ∀ q q₁ q₂ r → h f (c1 x y p) q ≈ c1 (h f x q₁) (h f y q₂) r
    h-c1-r  : ∀ x y f p → D1 f → ∀ q q₁ q₂ r → h (c1 x y p) f q ≈ c1 (h x f q₁) (h y f q₂) r

    -- interchange
    interchange : ∀ x y q₁ q₂ q₃ q₄ r r′ →
                  c1 (h x (src 1 y) q₁) (h (tgt 1 x) y q₂) r ≈ c1 (h (src 1 x) y q₃) (h x (tgt 1 y) q₄) r′

module Derived (𝒮 : Sesq2≈) where
  open Sesq2≈ 𝒮

  infixr 5 _∙_
  _∙_ : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
  _∙_ = ≈-trans
  ! : ∀ {x y} → x ≈ y → y ≈ x
  ! = ≈-sym

  -- dimension facts
  D1-s1 : ∀ x → D1 (src 1 x)
  D1-s1 x = src-src-≥ x 1≤1 1<2
  D1-t1 : ∀ x → D1 (tgt 1 x)
  D1-t1 x = src-tgt-≥ x 1≤1 1<2
  D1-s0 : ∀ x → D1 (src 0 x)
  D1-s0 x = src-src-≥ x 0≤1 1<2
  D1-t0 : ∀ x → D1 (tgt 0 x)
  D1-t0 x = src-tgt-≥ x 0≤1 1<2

  D1-h : ∀ {x y} p → D1 x → D1 y → D1 (h x y p)
  D1-h {x} {y} p dx dy = src1-h x y p (inj₁ dx) q′ ∙ h-cong (inj₁ (D1-s1 x)) q′ p dx dy
    where q′ = tgt-src-< x 0<1 1<2 ∙ (p ∙ ! (src-src-< y 0<1 1<2))

  t1-of-D1 : ∀ {x} → D1 x → tgt 1 x ≈ x
  t1-of-D1 {x} dx = ! (tgt-cong 1 1<2 dx) ∙ (tgt-src-≥ x 1≤1 1<2 ∙ dx)

  s0s1 : ∀ x → src 0 (src 1 x) ≈ src 0 x
  s0s1 x = src-src-< x 0<1 1<2
  t0t1 : ∀ x → tgt 0 (tgt 1 x) ≈ tgt 0 x
  t0t1 x = tgt-tgt-< x 0<1 1<2
  t0s1 : ∀ x → tgt 0 (src 1 x) ≈ tgt 0 x
  t0s1 x = tgt-src-< x 0<1 1<2
  s0t1 : ∀ x → src 0 (tgt 1 x) ≈ src 0 x
  s0t1 x = src-tgt-< x 0<1 1<2

  -- composability proofs used by c0
  a-ok : ∀ {x y} → tgt 0 x ≈ src 0 y → tgt 0 x ≈ src 0 (src 1 y)
  a-ok {y = y} p = p ∙ ! (s0s1 y)
  b-ok : ∀ {x y} → tgt 0 x ≈ src 0 y → tgt 0 (tgt 1 x) ≈ src 0 y
  b-ok {x} p = t0t1 x ∙ p
  ab-ok : ∀ {x y} → tgt 0 x ≈ src 0 y → tgt 0 (tgt 1 x) ≈ src 0 (src 1 y)
  ab-ok {x} {y} p = t0t1 x ∙ (p ∙ ! (s0s1 y))

  c-ok : ∀ {x y} (p : tgt 0 x ≈ src 0 y) →
         tgt 1 (h x (src 1 y) (a-ok p)) ≈ src 1 (h (tgt 1 x) y (b-ok p))
  c-ok {x} {y} p =
    tgt1-h x (src 1 y) (a-ok p) (inj₂ (D1-s1 y)) q₁
    ∙ (h-cong (inj₁ (D1-t1 x)) q₁ (ab-ok p) ≈-refl (tgt-src-≥ y 1≤1 1<2)
    ∙ ! (src1-h (tgt 1 x) y (b-ok p) (inj₁ (D1-t1 x)) q₃
         ∙ h-cong (inj₂ (D1-s1 y)) q₃ (ab-ok p) (D1-t1 x) ≈-refl))
    where
    q₁ : tgt 0 (tgt 1 x) ≈ src 0 (tgt 1 (src 1 y))
    q₁ = t0t1 x ∙ (p ∙ ! (s0t1 (src 1 y) ∙ s0s1 y))
    q₃ : tgt 0 (src 1 (tgt 1 x)) ≈ src 0 (src 1 y)
    q₃ = t0s1 (tgt 1 x) ∙ ab-ok p

  c0 : ∀ x y → tgt 0 x ≈ src 0 y → C
  c0 x y p = c1 (h x (src 1 y) (a-ok p)) (h (tgt 1 x) y (b-ok p)) (c-ok p)

  ----------------------------------------------------------------------
  -- moving composability proofs along ≈

  mv1 : ∀ {A A′ B B′} → A ≈ A′ → B ≈ B′ → tgt 1 A ≈ src 1 B → tgt 1 A′ ≈ src 1 B′
  mv1 e1 e2 r = ! (tgt-cong 1 1<2 e1) ∙ (r ∙ src-cong 1 1<2 e2)

  mv0 : ∀ {A A′ B B′} → A ≈ A′ → B ≈ B′ → tgt 0 A ≈ src 0 B → tgt 0 A′ ≈ src 0 B′
  mv0 e1 e2 r = ! (tgt-cong 0 0<2 e1) ∙ (r ∙ src-cong 0 0<2 e2)

  c1≈ : ∀ {A A′ B B′} r (e1 : A ≈ A′) (e2 : B ≈ B′) → c1 A B r ≈ c1 A′ B′ (mv1 e1 e2 r)
  c1≈ r e1 e2 = c1-cong r _ e1 e2

  -- the composability of two whiskered cells
  whisk-ok-r : ∀ {A B f} → tgt 1 A ≈ src 1 B → D1 f → ∀ q₁ q₂ → tgt 1 (h A f q₁) ≈ src 1 (h B f q₂)
  whisk-ok-r {A} {B} {f} ρ df q₁ q₂ =
    tgt1-h A f q₁ (inj₂ df) w1 ∙ (h-cong (inj₂ (D1-t1 f)) w1 w2 ρ (t1-of-D1 df ∙ ! df) ∙ ! (src1-h B f q₂ (inj₂ df) w2))
    where
    w1 : tgt 0 (tgt 1 A) ≈ src 0 (tgt 1 f)
    w1 = t0t1 A ∙ (q₁ ∙ ! (s0t1 f))
    w2 : tgt 0 (src 1 B) ≈ src 0 (src 1 f)
    w2 = t0s1 B ∙ (q₂ ∙ ! (s0s1 f))

  whisk-ok-l : ∀ {f A B} → tgt 1 A ≈ src 1 B → D1 f → ∀ q₁ q₂ → tgt 1 (h f A q₁) ≈ src 1 (h f B q₂)
  whisk-ok-l {f} {A} {B} ρ df q₁ q₂ =
    tgt1-h f A q₁ (inj₁ df) w1 ∙ (h-cong (inj₁ (D1-t1 f)) w1 w2 (t1-of-D1 df ∙ ! df) ρ ∙ ! (src1-h f B q₂ (inj₁ df) w2))
    where
    w1 : tgt 0 (tgt 1 f) ≈ src 0 (tgt 1 A)
    w1 = t0t1 f ∙ (q₁ ∙ ! (s0t1 A))
    w2 : tgt 0 (src 1 f) ≈ src 0 (src 1 B)
    w2 = t0s1 f ∙ (q₂ ∙ ! (s0s1 B))

  -- a cell of dimension ≤ 1 composed with itself vertically
  c1-self : ∀ {z} → D1 z → ∀ p → c1 z z p ≈ z
  c1-self {z} dz p = c1-cong p p′ (! dz) ≈-refl ∙ unit-l1 z p′
    where p′ = tgt-src-≥ z 1≤1 1<2

  ----------------------------------------------------------------------
  -- the axioms of c0

  c0-cong : ∀ {x x′ y y′} (p : tgt 0 x ≈ src 0 y) (p′ : tgt 0 x′ ≈ src 0 y′) →
            x ≈ x′ → y ≈ y′ → c0 x y p ≈ c0 x′ y′ p′
  c0-cong {x} {x′} {y} {y′} p p′ ex ey =
    c1-cong (c-ok p) (c-ok p′)
      (h-cong (inj₂ (D1-s1 y)) (a-ok p) (a-ok p′) ex (src-cong 1 1<2 ey))
      (h-cong (inj₁ (D1-t1 x)) (b-ok p) (b-ok p′) (tgt-cong 1 1<2 ex) ey)

  src0-c0 : ∀ x y p → src 0 (c0 x y p) ≈ src 0 x
  src0-c0 x y p = src0-c1 _ _ _ ∙ src-h x (src 1 y) (a-ok p) (inj₂ (D1-s1 y))

  tgt0-c0 : ∀ x y p → tgt 0 (c0 x y p) ≈ tgt 0 y
  tgt0-c0 x y p = tgt0-c1 _ _ _ ∙ tgt-h (tgt 1 x) y (b-ok p) (inj₁ (D1-t1 x))

  -- the vertical faces of a horizontal composite
  src1-c0 : ∀ x y p q → src 1 (c0 x y p) ≈ c0 (src 1 x) (src 1 y) q
  src1-c0 x y p q = L ∙ ! R
    where
    sx = src 1 x ; sy = src 1 y
    q′ : tgt 0 sx ≈ src 0 (src 1 sy)
    q′ = q ∙ ! (s0s1 sy)
    H : C
    H = h sx sy q
    dH : D1 H
    dH = D1-h q (D1-s1 x) (D1-s1 y)
    L : src 1 (c0 x y p) ≈ H
    L = src-c1 _ _ _ ∙ (src1-h x sy (a-ok p) (inj₂ (D1-s1 y)) q′ ∙ h-cong (inj₂ (D1-s1 sy)) q′ q ≈-refl (D1-s1 y))
    R : c0 sx sy q ≈ H
    R = c1-cong (c-ok q) (t1-of-D1 dH ∙ ! dH)
          (h-cong (inj₂ (D1-s1 sy)) (a-ok q) q ≈-refl (D1-s1 y))
          (h-cong (inj₁ (D1-t1 sx)) (b-ok q) q (tgt-src-≥ x 1≤1 1<2) ≈-refl)
        ∙ c1-self dH _

  tgt1-c0 : ∀ x y p q → tgt 1 (c0 x y p) ≈ c0 (tgt 1 x) (tgt 1 y) q
  tgt1-c0 x y p q = L ∙ ! R
    where
    tx = tgt 1 x ; ty = tgt 1 y
    q′ : tgt 0 (tgt 1 tx) ≈ src 0 ty
    q′ = t0t1 tx ∙ q
    H : C
    H = h tx ty q
    dH : D1 H
    dH = D1-h q (D1-t1 x) (D1-t1 y)
    L : tgt 1 (c0 x y p) ≈ H
    L = tgt-c1 _ _ _ ∙ (tgt1-h tx y (b-ok p) (inj₁ (D1-t1 x)) q′ ∙ h-cong (inj₁ (D1-t1 tx)) q′ q (tgt-tgt-≥ x 1≤1 1<2) ≈-refl)
    R : c0 tx ty q ≈ H
    R = c1-cong (c-ok q) (t1-of-D1 dH ∙ ! dH)
          (h-cong (inj₂ (D1-s1 ty)) (a-ok q) q ≈-refl (src-tgt-≥ y 1≤1 1<2))
          (h-cong (inj₁ (D1-t1 tx)) (b-ok q) q (tgt-tgt-≥ x 1≤1 1<2) ≈-refl)
        ∙ c1-self dH _

  unit-l0′ : ∀ x p → c0 (src 0 x) x p ≈ x
  unit-l0′ x p =
    c1-cong (c-ok p) r′
      (h-cong (inj₁ (D1-s0 x)) (a-ok p) u1 (! (s0s1 x)) ≈-refl ∙ unit-l0 (src 1 x) u1)
      (h-cong (inj₁ (D1-t1 (src 0 x))) (b-ok p) u2 (tgt-src-≥ x 0≤1 1<2) ≈-refl ∙ unit-l0 x u2)
    ∙ unit-l1 x r′
    where
    r′ = tgt-src-≥ x 1≤1 1<2
    u1 : tgt 0 (src 0 (src 1 x)) ≈ src 0 (src 1 x)
    u1 = tgt-src-≥ (src 1 x) z≤n 0<2
    u2 : tgt 0 (src 0 x) ≈ src 0 x
    u2 = tgt-src-≥ x z≤n 0<2

  unit-r0′ : ∀ x p → c0 x (tgt 0 x) p ≈ x
  unit-r0′ x p =
    c1-cong (c-ok p) r′
      (h-cong (inj₂ (D1-s1 (tgt 0 x))) (a-ok p) u1 ≈-refl (D1-t0 x) ∙ unit-r0 x u1)
      (h-cong (inj₁ (D1-t1 x)) (b-ok p) u2 ≈-refl (! (t0t1 x)) ∙ unit-r0 (tgt 1 x) u2)
    ∙ unit-r1 x r′
    where
    r′ = ! (src-tgt-≥ x 1≤1 1<2)
    u1 : tgt 0 x ≈ src 0 (tgt 0 x)
    u1 = ! (src-tgt-≥ x z≤n 0<2)
    u2 : tgt 0 (tgt 1 x) ≈ src 0 (tgt 0 (tgt 1 x))
    u2 = ! (src-tgt-≥ (tgt 1 x) z≤n 0<2)

  -- associativity of c0, from the sesquicategory laws alone
  assoc-c0 : ∀ x y z p q p′ q′ → c0 (c0 x y p) z q ≈ c0 x (c0 y z p′) q′
  assoc-c0 x y z p q p′ q′ = LHS≈ ∙ (assoc1 P Q R r₁ r₂ r₃ r₄ ∙ ! RHS≈)
    where
    sy = src 1 y ; sz = src 1 z ; tx = tgt 1 x ; ty = tgt 1 y
    X1 = h x sy (a-ok p) ; X2 = h tx y (b-ok p)
    Y1 = h y sz (a-ok p′) ; Y2 = h ty z (b-ok p′)

    -- the three pieces
    f1 : tgt 0 sy ≈ src 0 sz
    f1 = t0s1 y ∙ (p′ ∙ ! (s0s1 z))
    f2 : tgt 0 x ≈ src 0 (h sy sz f1)
    f2 = p ∙ (! (s0s1 y) ∙ ! (src-h sy sz f1 (inj₁ (D1-s1 y))))
    g2 : tgt 0 tx ≈ src 0 Y1
    g2 = b-ok p ∙ ! (src-h y sz (a-ok p′) (inj₂ (D1-s1 z)))
    k1 : tgt 0 tx ≈ src 0 ty
    k1 = t0t1 x ∙ (p ∙ ! (s0t1 y))
    k3 : tgt 0 tx ≈ src 0 Y2
    k3 = k1 ∙ ! (src-h ty z (b-ok p′) (inj₁ (D1-t1 y)))
    P = h x (h sy sz f1) f2
    Q = h tx Y1 g2
    R = h tx Y2 k3

    -- left side
    e1 : tgt 0 X1 ≈ src 0 sz
    e1 = tgt-h x sy (a-ok p) (inj₂ (D1-s1 y)) ∙ (t0s1 y ∙ (p′ ∙ ! (s0s1 z)))
    e2 : tgt 0 X2 ≈ src 0 sz
    e2 = tgt-h tx y (b-ok p) (inj₁ (D1-t1 x)) ∙ (p′ ∙ ! (s0s1 z))
    r12 : tgt 1 (h X1 sz e1) ≈ src 1 (h X2 sz e2)
    r12 = whisk-ok-r (c-ok p) (D1-s1 z) e1 e2
    A1 : h (c0 x y p) sz (a-ok q) ≈ c1 (h X1 sz e1) (h X2 sz e2) r12
    A1 = h-c1-r X1 X2 sz (c-ok p) (D1-s1 z) (a-ok q) e1 e2 r12
    B1 : h X1 sz e1 ≈ P
    B1 = assoc0 x sy sz (inj₂ (inj₂ (D1-s1 y , D1-s1 z))) (a-ok p) e1 f1 f2
    C1 : h X2 sz e2 ≈ Q
    C1 = assoc0 tx y sz (inj₂ (inj₁ (D1-t1 x , D1-s1 z))) (b-ok p) e2 (a-ok p′) g2
    k1′ : tgt 0 (tgt 1 tx) ≈ src 0 (tgt 1 y)
    k1′ = t0t1 tx ∙ k1
    Tt : tgt 1 (c0 x y p) ≈ h tx ty k1
    Tt = tgt-c1 _ _ _ ∙ (tgt1-h tx y (b-ok p) (inj₁ (D1-t1 x)) k1′
          ∙ h-cong (inj₁ (D1-t1 tx)) k1′ k1 (tgt-tgt-≥ x 1≤1 1<2) ≈-refl)
    k2 : tgt 0 (h tx ty k1) ≈ src 0 z
    k2 = tgt-h tx ty k1 (inj₁ (D1-t1 x)) ∙ (t0t1 y ∙ p′)
    D1′ : h (tgt 1 (c0 x y p)) z (b-ok q) ≈ R
    D1′ = h-cong (inj₁ (D1-t1 (c0 x y p))) (b-ok q) k2 Tt ≈-refl
          ∙ assoc0 tx ty z (inj₁ (D1-t1 x , D1-t1 y)) k1 k2 (b-ok p′) k3
    r₁ : tgt 1 P ≈ src 1 Q
    r₁ = mv1 B1 C1 r12
    L1 : h (c0 x y p) sz (a-ok q) ≈ c1 P Q r₁
    L1 = A1 ∙ c1≈ r12 B1 C1
    r₂ : tgt 1 (c1 P Q r₁) ≈ src 1 R
    r₂ = mv1 L1 D1′ (c-ok q)
    LHS≈ : c0 (c0 x y p) z q ≈ c1 (c1 P Q r₁) R r₂
    LHS≈ = c1≈ (c-ok q) L1 D1′

    -- right side
    l1 : tgt 0 sy ≈ src 0 (src 1 sz)
    l1 = t0s1 y ∙ (p′ ∙ ! (s0s1 sz ∙ s0s1 z))
    S : src 1 (c0 y z p′) ≈ h sy sz f1
    S = src-c1 _ _ _ ∙ (src1-h y sz (a-ok p′) (inj₂ (D1-s1 z)) l1 ∙ h-cong (inj₁ (D1-s1 y)) l1 f1 ≈-refl (D1-s1 z))
    E1 : h x (src 1 (c0 y z p′)) (a-ok q′) ≈ P
    E1 = h-cong (inj₂ (D1-s1 _)) (a-ok q′) f2 ≈-refl S
    r₃ : tgt 1 Q ≈ src 1 R
    r₃ = whisk-ok-l (c-ok p′) (D1-t1 x) g2 k3
    F1 : h tx (c0 y z p′) (b-ok q′) ≈ c1 Q R r₃
    F1 = h-c1-l tx Y1 Y2 (c-ok p′) (D1-t1 x) (b-ok q′) g2 k3 r₃
    r₄ : tgt 1 P ≈ src 1 (c1 Q R r₃)
    r₄ = mv1 E1 F1 (c-ok q′)
    RHS≈ : c0 x (c0 y z p′) q′ ≈ c1 P (c1 Q R r₃) r₄
    RHS≈ = c1≈ (c-ok q′) E1 F1

  -- interchange of c0 and c1
  ic-c0 : ∀ x y z w p q r r₁ r₂ r₃ →
          c0 (c1 x y p) (c1 z w q) r ≈ c1 (c0 x z r₁) (c0 y w r₂) r₃
  ic-c0 x y z w p q r r₁ r₂ r₃ = LHS≈ ∙ (step ∙ ! RHS≈)
    where
    sz = src 1 z ; sw = src 1 w ; tx = tgt 1 x ; ty = tgt 1 y ; sy = src 1 y ; tz = tgt 1 z
    -- the four whiskers of the left side
    u1 : tgt 0 x ≈ src 0 sz
    u1 = r₁ ∙ ! (s0s1 z)
    u2 : tgt 0 y ≈ src 0 sz
    u2 = ! (t0s1 y) ∙ (! (tgt-cong 0 0<2 p) ∙ (t0t1 x ∙ u1))
    u3 : tgt 0 ty ≈ src 0 z
    u3 = t0t1 y ∙ (u2 ∙ s0s1 z)
    u4 : tgt 0 ty ≈ src 0 w
    u4 = u3 ∙ (! (s0t1 z) ∙ (src-cong 0 0<2 q ∙ s0s1 w))
    A = h x sz u1 ; B = h y sz u2 ; Cc = h ty z u3 ; Dd = h ty w u4
    rAB : tgt 1 A ≈ src 1 B
    rAB = whisk-ok-r p (D1-s1 z) u1 u2
    rCD : tgt 1 Cc ≈ src 1 Dd
    rCD = whisk-ok-l q (D1-t1 y) u3 u4
    SL : src 1 (c1 z w q) ≈ sz
    SL = src-c1 z w q
    TL : tgt 1 (c1 x y p) ≈ ty
    TL = tgt-c1 x y p
    L1 : h (c1 x y p) (src 1 (c1 z w q)) (a-ok r) ≈ c1 A B rAB
    L1 = h-cong (inj₂ (D1-s1 _)) (a-ok r) (mv0 ≈-refl SL (a-ok r)) ≈-refl SL
         ∙ h-c1-r x y sz p (D1-s1 z) _ u1 u2 rAB
    L2 : h (tgt 1 (c1 x y p)) (c1 z w q) (b-ok r) ≈ c1 Cc Dd rCD
    L2 = h-cong (inj₁ (D1-t1 _)) (b-ok r) (mv0 TL ≈-refl (b-ok r)) TL ≈-refl
         ∙ h-c1-l ty z w q (D1-t1 y) _ u3 u4 rCD
    LHS≈ : c0 (c1 x y p) (c1 z w q) r ≈ c1 (c1 A B rAB) (c1 Cc Dd rCD) (mv1 L1 L2 (c-ok r))
    LHS≈ = c1≈ (c-ok r) L1 L2

    -- the right side
    A′ = h x (src 1 z) (a-ok r₁) ; C′ = h tx z (b-ok r₁)
    B′ = h y (src 1 w) (a-ok r₂) ; D′ = h ty w (b-ok r₂)
    RHS≈ : c1 (c0 x z r₁) (c0 y w r₂) r₃ ≈ c1 (c1 A′ C′ (c-ok r₁)) (c1 B′ D′ (c-ok r₂)) r₃
    RHS≈ = ≈-refl

    -- B · Cc ≈ C′ · B′ by the interchange law for (y, z)
    v3 : tgt 0 sy ≈ src 0 z
    v3 = t0s1 y ∙ (u2 ∙ s0s1 z)
    v4 : tgt 0 y ≈ src 0 tz
    v4 = u2 ∙ (s0s1 z ∙ ! (s0t1 z))
    rBC : tgt 1 B ≈ src 1 Cc
    rBC = tgt1-h y sz u2 (inj₂ (D1-s1 z)) (t0t1 y ∙ (u2 ∙ ! (s0t1 sz)))
          ∙ (h-cong (inj₁ (D1-t1 y)) _ (u3 ∙ ! (s0s1 z)) ≈-refl (tgt-src-≥ z 1≤1 1<2)
          ∙ ! (src1-h ty z u3 (inj₁ (D1-t1 y)) (t0s1 ty ∙ (u3 ∙ ! (s0s1 z))) ∙ h-cong (inj₂ (D1-s1 z)) _ (u3 ∙ ! (s0s1 z)) (D1-t1 y) ≈-refl))
    rC′B′ : tgt 1 (h sy z v3) ≈ src 1 (h y tz v4)
    rC′B′ = tgt1-h sy z v3 (inj₁ (D1-s1 y)) (t0t1 sy ∙ (v3 ∙ ! (s0t1 z)))
            ∙ (h-cong (inj₁ (D1-t1 sy)) _ (v3 ∙ ! (s0t1 z)) (tgt-src-≥ y 1≤1 1<2) ≈-refl
            ∙ ! (src1-h y tz v4 (inj₂ (D1-t1 z)) (t0s1 y ∙ (v4 ∙ ! (s0s1 tz))) ∙ h-cong (inj₂ (D1-s1 tz)) _ (v3 ∙ ! (s0t1 z)) ≈-refl (D1-t1 z)))
    IC : c1 B Cc rBC ≈ c1 (h sy z v3) (h y tz v4) rC′B′
    IC = interchange y z u2 u3 v3 v4 rBC rC′B′
    eC : h sy z v3 ≈ C′
    eC = h-cong (inj₁ (D1-s1 y)) v3 (b-ok r₁) (! p) ≈-refl
    eB : h y tz v4 ≈ B′
    eB = h-cong (inj₂ (D1-t1 z)) v4 (a-ok r₂) ≈-refl q
    eA : A ≈ A′
    eA = h-cong (inj₂ (D1-s1 z)) u1 (a-ok r₁) ≈-refl ≈-refl
    eD : Dd ≈ D′
    eD = h-cong (inj₁ (D1-t1 y)) u4 (b-ok r₂) ≈-refl ≈-refl

    -- reassociate: (A·B)·(Cc·Dd) ≈ A·((B·Cc)·Dd) ≈ A·((C′·B′)·Dd) ≈ (A·C′)·(B′·Dd)
    step : c1 (c1 A B rAB) (c1 Cc Dd rCD) (mv1 L1 L2 (c-ok r))
           ≈ c1 (c1 A′ C′ (c-ok r₁)) (c1 B′ D′ (c-ok r₂)) r₃
    step =
      assoc1 A B (c1 Cc Dd rCD) rAB (mv1 L1 L2 (c-ok r)) j1 j2
      ∙ (c1-cong j2 j3 ≈-refl (! (assoc1 B Cc Dd rBC j4 rCD j1))
      ∙ (c1-cong j3 j5 ≈-refl (c1-cong j4 j6 (IC ∙ c1-cong rC′B′ j7 eC eB) eD)
      ∙ (c1-cong j5 j8 eA ≈-refl
      ∙ (c1-cong j8 j11 ≈-refl (assoc1 C′ B′ D′ j7 j6 (c-ok r₂) j10)
      ∙ (! (assoc1 A′ C′ (c1 B′ D′ (c-ok r₂)) (c-ok r₁) j9 j10 j11)
      ∙ c1-cong j9 r₃ ≈-refl ≈-refl)))))
      where
      j1 : tgt 1 B ≈ src 1 (c1 Cc Dd rCD)
      j1 = rBC ∙ ! (src-c1 Cc Dd rCD)
      j2 : tgt 1 A ≈ src 1 (c1 B (c1 Cc Dd rCD) j1)
      j2 = rAB ∙ ! (src-c1 _ _ _)
      j4 : tgt 1 (c1 B Cc rBC) ≈ src 1 Dd
      j4 = tgt-c1 _ _ _ ∙ rCD
      j3 : tgt 1 A ≈ src 1 (c1 (c1 B Cc rBC) Dd j4)
      j3 = rAB ∙ ! (src-c1 _ _ _ ∙ src-c1 _ _ _)
      j7 : tgt 1 C′ ≈ src 1 B′
      j7 = mv1 eC eB rC′B′
      j6 : tgt 1 (c1 C′ B′ j7) ≈ src 1 D′
      j6 = mv1 (IC ∙ c1-cong rC′B′ j7 eC eB) eD j4
      j5 : tgt 1 A ≈ src 1 (c1 (c1 C′ B′ j7) D′ j6)
      j5 = mv1 ≈-refl (c1-cong j4 j6 (IC ∙ c1-cong rC′B′ j7 eC eB) eD) j3
      j8 : tgt 1 A′ ≈ src 1 (c1 (c1 C′ B′ j7) D′ j6)
      j8 = mv1 eA ≈-refl j5
      j10 : tgt 1 C′ ≈ src 1 (c1 B′ D′ (c-ok r₂))
      j10 = j7 ∙ ! (src-c1 _ _ _)
      j9 : tgt 1 (c1 A′ C′ (c-ok r₁)) ≈ src 1 (c1 B′ D′ (c-ok r₂))
      j9 = tgt-c1 _ _ _ ∙ j10
      j11 : tgt 1 A′ ≈ src 1 (c1 C′ (c1 B′ D′ (c-ok r₂)) j10)
      j11 = j8 ∙ (src-c1 _ _ _ ∙ (src-c1 _ _ _ ∙ ! (src-c1 _ _ _)))

  ----------------------------------------------------------------------
  -- the strict 2-category

  compAt : ∀ n (x y : C) → tgt n x ≈ src n y → C
  compAt zero          = c0
  compAt (suc zero)    = c1
  compAt (suc (suc n)) x y p = x

  toCat : CatT≈ 2
  toCat = record
    { C = C ; _≈_ = _≈_ ; ≈-refl = ≈-refl ; ≈-sym = ≈-sym ; ≈-trans = ≈-trans
    ; src = src ; tgt = tgt ; comp = compAt
    ; src-cong = src-cong ; tgt-cong = tgt-cong ; comp-cong = ccong
    ; src-src-< = src-src-< ; src-tgt-< = src-tgt-< ; tgt-src-< = tgt-src-< ; tgt-tgt-< = tgt-tgt-<
    ; src-src-≥ = src-src-≥ ; tgt-src-≥ = tgt-src-≥ ; src-tgt-≥ = src-tgt-≥ ; tgt-tgt-≥ = tgt-tgt-≥
    ; src-comp = scomp ; tgt-comp = tcomp ; src-comp-< = scomp< ; tgt-comp-< = tcomp<
    ; src-comp-> = scomp> ; tgt-comp-> = tcomp>
    ; unit-l = ul ; unit-r = ur ; assoc = as ; interchange = ic
    }
    where
    ccong : ∀ n {x x′ y y′} → n < 2 → (p : tgt n x ≈ src n y) (p′ : tgt n x′ ≈ src n y′) →
            x ≈ x′ → y ≈ y′ → compAt n x y p ≈ compAt n x′ y′ p′
    ccong zero          _ = c0-cong
    ccong (suc zero)    _ = c1-cong
    ccong (suc (suc n)) (s≤s (s≤s ()))

    scomp : ∀ n x y p → n < 2 → src n (compAt n x y p) ≈ src n x
    scomp zero          x y p _ = src0-c0 x y p
    scomp (suc zero)    x y p _ = src-c1 x y p
    scomp (suc (suc n)) x y p (s≤s (s≤s ()))

    tcomp : ∀ n x y p → n < 2 → tgt n (compAt n x y p) ≈ tgt n y
    tcomp zero          x y p _ = tgt0-c0 x y p
    tcomp (suc zero)    x y p _ = tgt-c1 x y p
    tcomp (suc (suc n)) x y p (s≤s (s≤s ()))

    scomp< : ∀ {m n} x y p → m < n → n < 2 → src m (compAt n x y p) ≈ src m x
    scomp< {zero} {suc zero} x y p _ _ = src0-c1 x y p
    scomp< {suc m} {suc zero} x y p (s≤s ()) _
    scomp< {m} {suc (suc n)} x y p _ (s≤s (s≤s ()))

    tcomp< : ∀ {m n} x y p → m < n → n < 2 → tgt m (compAt n x y p) ≈ tgt m y
    tcomp< {zero} {suc zero} x y p _ _ = tgt0-c1 x y p
    tcomp< {suc m} {suc zero} x y p (s≤s ()) _
    tcomp< {m} {suc (suc n)} x y p _ (s≤s (s≤s ()))

    scomp> : ∀ {m n} x y p → n < m → m < 2 → ∀ q → src m (compAt n x y p) ≈ compAt n (src m x) (src m y) q
    scomp> {suc zero} {zero} x y p _ _ q = src1-c0 x y p q
    scomp> {suc zero} {suc n} x y p (s≤s ()) _ q
    scomp> {suc (suc m)} {n} x y p _ (s≤s (s≤s ())) q

    tcomp> : ∀ {m n} x y p → n < m → m < 2 → ∀ q → tgt m (compAt n x y p) ≈ compAt n (tgt m x) (tgt m y) q
    tcomp> {suc zero} {zero} x y p _ _ q = tgt1-c0 x y p q
    tcomp> {suc zero} {suc n} x y p (s≤s ()) _ q
    tcomp> {suc (suc m)} {n} x y p _ (s≤s (s≤s ())) q

    ul : ∀ n x p → n < 2 → compAt n (src n x) x p ≈ x
    ul zero          x p _ = unit-l0′ x p
    ul (suc zero)    x p _ = unit-l1 x p
    ul (suc (suc n)) x p (s≤s (s≤s ()))

    ur : ∀ n x p → n < 2 → compAt n x (tgt n x) p ≈ x
    ur zero          x p _ = unit-r0′ x p
    ur (suc zero)    x p _ = unit-r1 x p
    ur (suc (suc n)) x p (s≤s (s≤s ()))

    as : ∀ n x y z p q p′ q′ → n < 2 → compAt n (compAt n x y p) z q ≈ compAt n x (compAt n y z p′) q′
    as zero          x y z p q p′ q′ _ = assoc-c0 x y z p q p′ q′
    as (suc zero)    x y z p q p′ q′ _ = assoc1 x y z p q p′ q′
    as (suc (suc n)) x y z p q p′ q′ (s≤s (s≤s ()))

    ic : ∀ {m n} x y z w → m < n → n < 2 → ∀ p q r r₁ r₂ r₃ →
         compAt m (compAt n x y p) (compAt n z w q) r ≈ compAt n (compAt m x z r₁) (compAt m y w r₂) r₃
    ic {zero} {suc zero} x y z w _ _ p q r r₁ r₂ r₃ = ic-c0 x y z w p q r r₁ r₂ r₃
    ic {suc m} {suc zero} x y z w (s≤s ()) _ p q r r₁ r₂ r₃
    ic {m} {suc (suc n)} x y z w _ (s≤s (s≤s ())) p q r r₁ r₂ r₃
