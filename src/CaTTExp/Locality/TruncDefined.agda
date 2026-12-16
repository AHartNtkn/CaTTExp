------------------------------------------------------------------------
-- The J-replacement step of the definition of `trunc n` as data
-- (notes/trunc-definable.md §3; ledger S74).
--
-- Setting.  Fix W, C, a level m = n + 1 ≥ 0 and the hom of level-m
-- cells of 𝒦(W, C) with a fixed boundary.  Read it as a groupoid G:
--   Ob G  = level-m cells a, b, … of 𝒦(W, C) with that boundary,
--   Hom   = level-(m+1) cells a → b,
--   _≈_   = "an invertible level-(m+2) cell exists",
--   _·_   = composition at level m (diagrammatic order).
-- G is a groupoid up to ≈ because C is grpd_{n+1}: every cell of
-- level ≥ m + 1 is invertible by (OBJ-k).  This is a HYPOTHESIS
-- (the record HomGrpd), i.e. the 1-truncated shadow of (OBJ-k).
--
-- The datum (the definition of `trunc n`, note §2) is a cell variable
-- sq : u₀ → v₀ over the object of parallel pairs; at the pair (a, b)
-- it gives sq a b : a → b.  Its Gray naturality along the 1-cell
-- w_p = (1_a, p) of parallel pairs (built from p : b → b′ through the
-- collapse D¹ ⊗ Dᵐ → Dᵐ⁺¹, note §3) is a directed level-(m+2) cell
-- N : sq a b · p ⇛ sq a b′, which is invertible by (OBJ-k).  So the
-- record NatFill assumes `nat : sq a b · p ≈ sq a b′`.  That the
-- naturality cell exists with this boundary is the paper step of
-- note §3 (Gray naturality of a cell variable plus the collapse); it
-- is NOT derived here.
--
-- PROVED: fill-unique: any two parallel level-(m+1) cells are related
-- by ≈, i.e. have an invertible level-(m+2) filler.  This is the next
-- level's datum (T-fill one level up), with no new hypothesis: the
-- HoTT argument "p = c(a)⁻¹ · c(b)" with the naturality cell N in the
-- place of path induction.
-- NON-VACUITY: a model of NatFill (the trivial groupoid), and a
-- groupoid with no NatFill structure (ℤ/2 on one object).
-- No postulates.
------------------------------------------------------------------------
module CaTTExp.Locality.TruncDefined where

open import CaTTExp.Prelude

record HomGrpd : Set₁ where
  infixl 6 _·_
  infix  4 _≈_
  field
    Ob  : Set
    Hom : Ob → Ob → Set
    _≈_ : ∀ {a b} → Hom a b → Hom a b → Set
    ≈-refl  : ∀ {a b} {p : Hom a b} → p ≈ p
    ≈-sym   : ∀ {a b} {p q : Hom a b} → p ≈ q → q ≈ p
    ≈-trans : ∀ {a b} {p q r : Hom a b} → p ≈ q → q ≈ r → p ≈ r
    _·_  : ∀ {a b c} → Hom a b → Hom b c → Hom a c
    ·-cong : ∀ {a b c} {p p′ : Hom a b} {q q′ : Hom b c}
           → p ≈ p′ → q ≈ q′ → p · q ≈ p′ · q′
    id   : ∀ {a} → Hom a a
    assoc : ∀ {a b c d} (p : Hom a b) (q : Hom b c) (r : Hom c d)
          → (p · q) · r ≈ p · (q · r)
    idl  : ∀ {a b} (p : Hom a b) → id · p ≈ p
    -- (OBJ-k) at grpd_{n+1}: every level-(m+1) cell is invertible
    inv  : ∀ {a b} → Hom a b → Hom b a
    invl : ∀ {a b} (p : Hom a b) → inv p · p ≈ id

module _ (G : HomGrpd) where
  open HomGrpd G

  -- the definition of `trunc n`, restricted to one hom: a filler for
  -- every parallel pair, natural along (1_a, p)
  record NatFill : Set where
    field
      sq  : ∀ a b → Hom a b
      nat : ∀ {a b b′} (p : Hom b b′) → sq a b · p ≈ sq a b′

  module _ (F : NatFill) where
    open NatFill F

    -- every p : a → b is the canonical one, c(a)⁻¹ · c(b)
    canon : ∀ {a b} (p : Hom a b) → p ≈ inv (sq a a) · sq a b
    canon {a} {b} p =
      ≈-trans (≈-sym (idl p))
     (≈-trans (·-cong (≈-sym (invl (sq a a))) ≈-refl)
     (≈-trans (assoc (inv (sq a a)) (sq a a) p)
              (·-cong ≈-refl (nat p))))

    -- T-fill one level up: parallel level-(m+1) cells are ≈
    fill-unique : ∀ {a b} (p q : Hom a b) → p ≈ q
    fill-unique p q = ≈-trans (canon p) (≈-sym (canon q))

------------------------------------------------------------------------
-- Non-vacuity

-- (1) the hypotheses are satisfiable: the trivial groupoid
data One : Set where
  ⋆ : One

trivial : HomGrpd
trivial = record
  { Ob = One ; Hom = λ _ _ → One ; _≈_ = _≡_
  ; ≈-refl = refl ; ≈-sym = sym ; ≈-trans = trans
  ; _·_ = λ _ _ → ⋆ ; ·-cong = λ _ _ → refl ; id = ⋆
  ; assoc = λ _ _ _ → refl ; idl = λ { ⋆ → refl }
  ; inv = λ _ → ⋆ ; invl = λ _ → refl }

trivial-fill : NatFill trivial
trivial-fill = record { sq = λ _ _ → ⋆ ; nat = λ _ → refl }

-- (2) NatFill is a real condition: ℤ/2 on one object has none
xor : Bool → Bool → Bool
xor false b = b
xor true  b = not b

xor-assoc : ∀ a b c → xor (xor a b) c ≡ xor a (xor b c)
xor-assoc false b c = refl
xor-assoc true false c = refl
xor-assoc true true false = refl
xor-assoc true true true = refl

xor-self : ∀ a → xor a a ≡ false
xor-self false = refl
xor-self true  = refl

Z2 : HomGrpd
Z2 = record
  { Ob = One ; Hom = λ _ _ → Bool ; _≈_ = _≡_
  ; ≈-refl = refl ; ≈-sym = sym ; ≈-trans = trans
  ; _·_ = xor ; ·-cong = cong₂ xor ; id = false
  ; assoc = xor-assoc ; idl = λ _ → refl
  ; inv = λ b → b ; invl = xor-self }

true≢false : ¬ (true ≡ false)
true≢false ()

Z2-no-fill : ¬ NatFill Z2
Z2-no-fill F = true≢false (fill-unique Z2 F {⋆} {⋆} true false)
