------------------------------------------------------------------------
-- BREP under a change of the bound context: the comparison is
-- invertible (ledger S66(c); notes/r222-full-kernel.md §3.6, Lemma 2 of
-- notes/archive/reviews/brep-bound-context-2026-12-22.md and its conclusion).
--
-- Setting, 1-truncated. ∀Δ₁.Φ₁ = L₁ and ∀Δ₂.Φ₂ = L₂. A conjugation-type
-- substitution s (a model of Δ₁ over Γ, Δ₂) has a section r (a model of
-- Δ₂ over Γ, Δ₁) and a strong model morphism m : s ∘ r ≅ id. Cones are
-- setoids, contravariant in the apex. The comparison is
--   c := Λ₂ (R π_s) : L₁ → L₂,
-- and its candidate left inverse is c′ := Λ₁ (Q π_r), where
-- Q := Φ₁(m) ∘ R[r]⁻¹.
--
-- What is checked:
-- * `left-inverse`: c′ ∘ c ~ 1. The chain is BREP-β at the identity
--   model, naturality of Q in the apex, BREP-β at r, stability of R and
--   of the legs under substitution by r, R[r] ∘ R[r]⁻¹ ~ id,
--   BREP-cone along m, and then BREP-η.
-- * `two-sided`: if c has a left inverse c₁ and c₁ has a left inverse c₂,
--   then c₁ is also a right inverse of c. This is the review's
--   conclusion: c₁ = c_{r,Q} is of the same form as c, so the first
--   point applies to it again.
--
-- Scope (what is assumed, not derived):
-- * Only BREP's rules, as an interface at one level: the legs, Λ, β, η,
--   the cone rule along the one morphism m (`cone-m`), and Λ being
--   congruent. Cells above the level of ~ are not modelled
--   (1-truncated); "Higher levels are the same" is not checked.
-- * At r, R is given with a retraction up to ~ (`Rinv`, with
--   Rinv ∘ R[r] ~ id; only this direction is used). The retraction is
--   assumed natural in the apex (`Rinv-nat`); the review derives that
--   from R's injective half. That R is essentially bijective is §3.5's
--   transport T, not proved here.
-- * The action Φm of m on cones is assumed congruent and natural in the
--   apex (`Φm-cong`, `Φm-nat`). This is automatic, because the action is
--   postcomposition.
-- * Lemma 1 of the review (existence of r and m) is assumed: r and m
--   enter only through `_[r]`, `π-sr`, `Φm` and `cone-m`.
-- * That c₁ is again of the form c_{s,R} is the paper step that lets
--   `left-inverse` be applied to it a second time. `two-sided` takes
--   both left inverses as hypotheses.
------------------------------------------------------------------------
{-# OPTIONS --safe #-}
module CaTTExp.Surface.BREPBoundContext where

-- the 1-category of objects over Γ, up to ~
record Cat : Set₁ where
  infixr 9 _∘_
  infix  4 _~_
  field
    Ob   : Set
    Hom  : Ob → Ob → Set
    _~_  : ∀ {a b} → Hom a b → Hom a b → Set
    ~refl  : ∀ {a b} {f : Hom a b} → f ~ f
    ~sym   : ∀ {a b} {f g : Hom a b} → f ~ g → g ~ f
    ~trans : ∀ {a b} {f g h : Hom a b} → f ~ g → g ~ h → f ~ h
    id   : ∀ {a} → Hom a a
    _∘_  : ∀ {a b c} → Hom b c → Hom a b → Hom a c
    ∘-cong : ∀ {a b c} {f f′ : Hom b c} {g g′ : Hom a b}
           → f ~ f′ → g ~ g′ → f ∘ g ~ f′ ∘ g′
    assoc : ∀ {a b c d} {f : Hom c d} {g : Hom b c} {h : Hom a b}
          → (f ∘ g) ∘ h ~ f ∘ (g ∘ h)
    idl : ∀ {a b} {f : Hom a b} → id ∘ f ~ f
    idr : ∀ {a b} {f : Hom a b} → f ∘ id ~ f

-- the conclusion: two left inverses in a row make an inverse
module TwoSided (𝒞 : Cat) where
  open Cat 𝒞

  two-sided : ∀ {a b} {c : Hom a b} {c₁ : Hom b a} {c₂ : Hom a b}
            → c₁ ∘ c ~ id → c₂ ∘ c₁ ~ id → c ∘ c₁ ~ id
  two-sided {c = c} {c₁} {c₂} p q =
    ~trans (~sym idl)
    (~trans (∘-cong (~sym q) ~refl)
    (~trans assoc
    (~trans (∘-cong ~refl (~sym assoc))
    (~trans (∘-cong ~refl (∘-cong p ~refl))
    (~trans (∘-cong ~refl idl) q)))))

  -- and then c₂ ~ c, so c₁ is a two-sided inverse of c
  same : ∀ {a b} {c : Hom a b} {c₁ : Hom b a} {c₂ : Hom a b}
       → c₁ ∘ c ~ id → c₂ ∘ c₁ ~ id → c₂ ~ c
  same {c = c} {c₁} {c₂} p q =
    ~trans (~sym idr)
    (~trans (∘-cong ~refl (~sym p))
    (~trans (~sym assoc)
    (~trans (∘-cong q ~refl) idl)))

-- a family of cone setoids, contravariant in the apex
record Cones (𝒞 : Cat) : Set₁ where
  open Cat 𝒞
  infix 4 _≈_
  infixl 8 _·_
  field
    K    : Ob → Set
    _≈_  : ∀ {W} → K W → K W → Set
    ≈refl  : ∀ {W} {x : K W} → x ≈ x
    ≈sym   : ∀ {W} {x y : K W} → x ≈ y → y ≈ x
    ≈trans : ∀ {W} {x y z : K W} → x ≈ y → y ≈ z → x ≈ z
    _·_  : ∀ {V W} → K V → Hom W V → K W
    ·-cong : ∀ {V W} {x y : K V} {f g : Hom W V} → x ≈ y → f ~ g → x · f ≈ y · g
    ·-∘  : ∀ {U V W} {x : K U} {f : Hom V U} {g : Hom W V} → x · (f ∘ g) ≈ (x · f) · g
    ·-id : ∀ {W} {x : K W} → x · id ≈ x

module BoundContext (𝒞 : Cat) where
  open Cat 𝒞

  record Data : Set₁ where
    field
      L₁ L₂ : Ob
      -- cones over Γ, Δ₁ with target θ₁, and the same after s ∘ r, and over θ₂[r]
      K₁ K₁sr K₂r : Cones 𝒞
      -- cones over Γ, Δ₂ with target θ₁[s], and with target θ₂
      K₁s K₂ : Cones 𝒞
    open Cones K₁   renaming (K to C₁;   _≈_ to _≈₁_;   _·_ to _·₁_)   public
    open Cones K₁sr renaming (K to C₁sr; _≈_ to _≈₁sr_; _·_ to _·₁sr_) public
    open Cones K₂r  renaming (K to C₂r;  _≈_ to _≈₂r_;  _·_ to _·₂r_)  public
    open Cones K₁s  renaming (K to C₁s;  _≈_ to _≈₁s_;  _·_ to _·₁s_)  public
    open Cones K₂   renaming (K to C₂;   _≈_ to _≈₂_;   _·_ to _·₂_)   public
    field
      -- BREP for Δ₁: generic leg, Λ, β at the identity model, η, Λ congruent
      π₁  : C₁ L₁
      Λ₁  : ∀ {W} → C₁ W → Hom W L₁
      β₁  : ∀ {W} {x : C₁ W} → π₁ ·₁ Λ₁ x ≈₁ x
      η₁  : ∀ {W} {f : Hom W L₁} → Λ₁ (π₁ ·₁ f) ~ f
      Λ₁-cong : ∀ {W} {x y : C₁ W} → x ≈₁ y → Λ₁ x ~ Λ₁ y
      -- BREP for Δ₂: Λ, and β at the model r (leg π-r over Γ, Δ₁)
      Λ₂  : ∀ {W} → C₂ W → Hom W L₂
      π-r : C₂r L₂
      _[r]₂ : ∀ {W} → C₂ W → C₂r W
      β₂r : ∀ {W} {x : C₂ W} → π-r ·₂r Λ₂ x ≈₂r x [r]₂
      -- legs of Δ₁ at s (over Γ, Δ₂) and at s ∘ r (over Γ, Δ₁), and π_s[r] = π_{s∘r}
      π-s  : C₁s L₁
      π-sr : C₁sr L₁
      _[r]₁ : ∀ {W} → C₁s W → C₁sr W
      π-s[r] : π-s [r]₁ ≈₁sr π-sr
      -- the map R over Γ, Δ₂ and its substitution instance at r, with an inverse
      R    : ∀ {W} → C₁s W → C₂ W
      R[r] : ∀ {W} → C₁sr W → C₂r W
      R-sub : ∀ {W} {x : C₁s W} → (R x) [r]₂ ≈₂r R[r] (x [r]₁)
      R[r]-cong : ∀ {W} {x y : C₁sr W} → x ≈₁sr y → R[r] x ≈₂r R[r] y
      Rinv : ∀ {W} → C₂r W → C₁sr W
      Rinv-cong : ∀ {W} {x y : C₂r W} → x ≈₂r y → Rinv x ≈₁sr Rinv y
      Rinv-R : ∀ {W} {x : C₁sr W} → Rinv (R[r] x) ≈₁sr x
      Rinv-nat : ∀ {V W} {x : C₂r V} {f : Hom W V} → Rinv (x ·₂r f) ≈₁sr Rinv x ·₁sr f
      -- the action of m on cones, natural in the apex, and BREP-cone along m
      Φm : ∀ {W} → C₁sr W → C₁ W
      Φm-cong : ∀ {W} {x y : C₁sr W} → x ≈₁sr y → Φm x ≈₁ Φm y
      Φm-nat : ∀ {V W} {x : C₁sr V} {f : Hom W V} → Φm (x ·₁sr f) ≈₁ Φm x ·₁ f
      cone-m : Φm π-sr ≈₁ π₁

    Q : ∀ {W} → C₂r W → C₁ W
    Q y = Φm (Rinv y)

    c : Hom L₁ L₂
    c = Λ₂ (R π-s)

    c′ : Hom L₂ L₁
    c′ = Λ₁ (Q π-r)

  module Proof (D : Data) where
    open Data D
    open Cones K₁ using () renaming (≈refl to ≈₁refl; ≈sym to ≈₁sym; ≈trans to ≈₁trans;
                                     ·-∘ to ·₁-∘; ·-id to ·₁-id; ·-cong to ·₁-cong)

    -- Q is natural in the apex
    Q-nat : ∀ {V W} {y : C₂r V} {f : Hom W V} → Q (y ·₂r f) ≈₁ Q y ·₁ f
    Q-nat = ≈₁trans (Φm-cong Rinv-nat) Φm-nat

    -- π₁ · (c′ ∘ c) ≈ π₁
    key : π₁ ·₁ (c′ ∘ c) ≈₁ π₁
    key =
      ≈₁trans ·₁-∘                                     -- (π₁ · c′) · c
      (≈₁trans (·₁-cong β₁ ~refl)                      -- Q π_r · c          (β at the identity)
      (≈₁trans (≈₁sym Q-nat)                           -- Q (π_r · c)        (naturality of Q)
      (≈₁trans (Φm-cong (Rinv-cong β₂r))               -- Q ((R π_s)[r])     (β at r)
      (≈₁trans (Φm-cong (Rinv-cong R-sub))             -- Q (R[r] (π_s[r]))
      (≈₁trans (Φm-cong (Rinv-cong (R[r]-cong π-s[r]))) -- Q (R[r] π_{s∘r})
      (≈₁trans (Φm-cong Rinv-R)                        -- Φm π_{s∘r}
      cone-m))))))                                     -- π₁                 (cone rule along m)

    left-inverse : c′ ∘ c ~ id
    left-inverse =
      ~trans (~sym η₁)
      (~trans (Λ₁-cong (≈₁trans key (≈₁sym ·₁-id)))
      η₁)
