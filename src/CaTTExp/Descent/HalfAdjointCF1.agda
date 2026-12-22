------------------------------------------------------------------------
-- τ_r is derived for CF-1's restriction (spec §9.2, CF-1; ledger S59 (E);
-- argued in notes/reviews/comparison-triangles-check-2026-12-22.md §4, and
-- in a variant in notes/reviews/desc-by-construction-check-2026-12-22.md §5;
-- the module uses a source-only form of the argument).
--
-- The 1-categorical shadow over the point base X = ⊤. In that case the
-- marked comma (p ↓ ⊤)^♮ is E, the marked cotensor [D¹, E]^♮ is the arrow
-- category Arr(E) (commuting squares), and r^♮ : Arr(E) → E is the source
-- map dom. The data of CF-1 with one triangle are:
--   * ℓ : E → Arr(E), a functor (L0 on objects, L1 on maps; only its
--     source components are used, and their functoriality is assumed);
--   * η_e : e → dom(ℓ e), invertible and natural;
--   * ε_g : ℓ(dom g) → g, a square, natural in squares s : g → h
--     (stated on source components, which is all r^♮ sees);
--   * τ_ℓ : the source component of ε_{ℓ e} ∘ ℓ(η_e) is the identity.
-- Proved:
--   * rε-iso : r^♮ε_g (the source component of ε_g) is invertible for
--     every arrow g. The proof uses the connection squares (1, g) : 1 → g
--     and (1, ℓ e) : 1 → ℓ e, which exist because the marked cotensor
--     contains the identity arrows;
--   * u-iso : u_g := r^♮ε_g ∘ η_{r g} is invertible;
--   * τr : u_g = 1 strictly, since εa(1_e) = η_e⁻¹ by naturality at
--     (η_e, η_e) and τ_ℓ, and εa g = εa(1_{src g}) by the connection square
--     (1, g). In this shadow no idempotence argument is needed.
-- Squares used: (1, g) : 1 → g, (1, ℓ e) : 1 → ℓ e and (η_e, η_e) : 1_e → 1_{e0}.
-- Descent/HalfAdjointGeneral shows that the same data for a general
-- functor r need not give τ_r. The connection squares are what is used.
--
-- Scope (not hidden): a 1-categorical shadow over X = ⊤, with strict
-- equalities of components. The general base (the comma E ×_X Arr(X)),
-- the higher levels of CF-hom, and the
-- contractibility of half-adjoint data are argued in the reviews and not
-- formalized.
------------------------------------------------------------------------
module CaTTExp.Descent.HalfAdjointCF1 where

open import CaTTExp.Prelude

record Cat : Set₁ where
  infixr 9 _∘_
  field
    Ob   : Set
    Hom  : Ob → Ob → Set
    id   : ∀ {x} → Hom x x
    _∘_  : ∀ {x y z} → Hom y z → Hom x y → Hom x z
    idl  : ∀ {x y} (f : Hom x y) → id ∘ f ≡ f
    idr  : ∀ {x y} (f : Hom x y) → f ∘ id ≡ f
    assoc : ∀ {w x y z} (h : Hom y z) (g : Hom x y) (f : Hom w x) →
            (h ∘ g) ∘ f ≡ h ∘ (g ∘ f)

module _ (C : Cat) where
  open Cat C

  IsIso : ∀ {x y} → Hom x y → Set
  IsIso {x} {y} f = Σ (Hom y x) (λ g → (g ∘ f ≡ id) × (f ∘ g ≡ id))

  iso-∘ : ∀ {x y z} {g : Hom y z} {f : Hom x y} → IsIso g → IsIso f → IsIso (g ∘ f)
  iso-∘ {g = g} {f} (g′ , gl , gr) (f′ , fl , fr) =
    (f′ ∘ g′) ,
    (trans (assoc f′ g′ (g ∘ f))
      (trans (cong (f′ ∘_) (sym (assoc g′ g f)))
        (trans (cong (λ q → f′ ∘ (q ∘ f)) gl)
          (trans (cong (f′ ∘_) (idl f)) fl)))) ,
    (trans (assoc g f (f′ ∘ g′))
      (trans (cong (g ∘_) (sym (assoc f f′ g′)))
        (trans (cong (λ q → g ∘ (q ∘ g′)) fr)
          (trans (cong (g ∘_) (idl g′)) gr))))

  iso-≡ : ∀ {x y} {f f′ : Hom x y} → f ≡ f′ → IsIso f → IsIso f′
  iso-≡ refl i = i

  iso-id : ∀ {x} → IsIso (id {x})
  iso-id = id , idl id , idl id

  inv-iso : ∀ {x y} {f : Hom x y} (i : IsIso f) → IsIso (fst i)
  inv-iso {f = f} (g , gl , gr) = f , gr , gl

  -- Arrows and squares (the 1-cells and 2-cells of the marked cotensor).
  record Arr : Set where
    constructor arr
    field src tgt : Ob
          map : Hom src tgt
  open Arr

  idArr : Ob → Arr
  idArr e = arr e e id

  record Sq (g h : Arr) : Set where
    field a : Hom (src g) (src h)
          b : Hom (tgt g) (tgt h)
          comm : b ∘ map g ≡ map h ∘ a
  open Sq

  -- Connection square (1, g) : 1_{src g} → g.
  conn : (g : Arr) → Sq (idArr (src g)) g
  conn g = record { a = id ; b = map g ; comm = refl }

  -- Square (f, f) : 1_x → 1_y for f : x → y.
  idSq : ∀ {x y} (f : Hom x y) → Sq (idArr x) (idArr y)
  idSq f = record { a = f ; b = f ; comm = trans (idr f) (sym (idl f)) }

  -- CF-1's data over X = ⊤, on source components (what r^♮ = src sees).
  record HalfAdj : Set where
    field
      L0   : Ob → Arr
      L1a  : ∀ {x y} → Hom x y → Hom (src (L0 x)) (src (L0 y))
      L1-id : ∀ {x} → L1a (id {x}) ≡ id
      L1-∘  : ∀ {x y z} (g : Hom y z) (f : Hom x y) → L1a (g ∘ f) ≡ L1a g ∘ L1a f
      η     : ∀ e → Hom e (src (L0 e))
      η-iso : ∀ e → IsIso (η e)
      εa    : ∀ (g : Arr) → Hom (src (L0 (src g))) (src g)
      -- naturality of ε at a square s : g → h, on source components
      ε-nat : ∀ {g h} (s : Sq g h) → a s ∘ εa g ≡ εa h ∘ L1a (a s)
      -- τ_ℓ on source components: ε_{ℓ e} ∘ ℓ(η_e) = 1
      τℓ    : ∀ e → εa (L0 e) ∘ L1a (η e) ≡ id

  module Derive (H : HalfAdj) where
    open HalfAdj H

    L1-iso : ∀ {x y} {f : Hom x y} → IsIso f → IsIso (L1a f)
    L1-iso {f = f} (g , gl , gr) =
      L1a g ,
      trans (sym (L1-∘ g f)) (trans (cong L1a gl) L1-id) ,
      trans (sym (L1-∘ f g)) (trans (cong L1a gr) L1-id)

    -- (i) ε at ℓ e is invertible: it is the inverse of ℓ(η_e).
    ε-at-ℓ : ∀ e → IsIso (εa (L0 e))
    ε-at-ℓ e = iso-≡ (sym lem) (inv-iso (L1-iso (η-iso e)))
      where
      m  = L1a (fst (η-iso e))
      mr : L1a (η e) ∘ m ≡ id
      mr = snd (snd (L1-iso (η-iso e)))
      -- εa (L0 e) ≡ m, from τℓ and mr
      lem : εa (L0 e) ≡ m
      lem = trans (sym (idr (εa (L0 e))))
              (trans (cong (εa (L0 e) ∘_) (sym mr))
                (trans (sym (assoc (εa (L0 e)) (L1a (η e)) m))
                  (trans (cong (_∘ m) (τℓ e)) (idl m))))

    -- (iii) for any g, εa g ≡ εa (1_{src g}), by the connection square.
    ε-at-any : ∀ g → εa g ≡ εa (idArr (src g))
    ε-at-any g =
      trans (sym (idr (εa g)))
        (trans (cong (εa g ∘_) (sym L1-id))
          (trans (sym (ε-nat (conn g))) (idl _)))

    -- (ii) ε at an identity on src (ℓ e) is invertible: connection (1, ℓ e).
    ε-at-id-ℓ : ∀ e → IsIso (εa (idArr (src (L0 e))))
    ε-at-id-ℓ e = iso-≡ (ε-at-any (L0 e)) (ε-at-ℓ e)

    -- (iv) ε at any identity is invertible, by naturality at (η, η).
    ε-at-id : ∀ e → IsIso (εa (idArr e))
    ε-at-id e = iso-≡ eq big
      where
      ηi = fst (η-iso e)
      -- η ∘ εa 1_e ≡ εa 1_{e0} ∘ L1a η
      nat : η e ∘ εa (idArr e) ≡ εa (idArr (src (L0 e))) ∘ L1a (η e)
      nat = ε-nat (idSq (η e))
      big : IsIso (ηi ∘ (εa (idArr (src (L0 e))) ∘ L1a (η e)))
      big = iso-∘ (inv-iso (η-iso e)) (iso-∘ (ε-at-id-ℓ e) (L1-iso (η-iso e)))
      eq : ηi ∘ (εa (idArr (src (L0 e))) ∘ L1a (η e)) ≡ εa (idArr e)
      eq = trans (cong (ηi ∘_) (sym nat))
             (trans (sym (assoc ηi (η e) (εa (idArr e))))
               (trans (cong (_∘ εa (idArr e)) (fst (snd (η-iso e)))) (idl _)))

    -- r^♮ε is invertible at every arrow.
    rε-iso : ∀ g → IsIso (εa g)
    rε-iso g = iso-≡ (sym (ε-at-any g)) (ε-at-id (src g))

    -- u_g = r^♮ε_g ∘ η_{r g} is invertible.
    u-iso : ∀ g → IsIso (εa g ∘ η (src g))
    u-iso g = iso-∘ (rε-iso g) (η-iso (src g))

    ε-id-inv : ∀ e → εa (idArr e) ≡ fst (η-iso e)
    ε-id-inv e = trans (sym (idl _))
      (trans (cong (_∘ εa (idArr e)) (sym (fst (snd (η-iso e)))))
        (trans (assoc ηi (η e) (εa (idArr e)))
          (trans (cong (ηi ∘_) nat2) (idr ηi))))
      where
      ηi = fst (η-iso e)
      lemℓ : εa (idArr (src (L0 e))) ∘ L1a (η e) ≡ id
      lemℓ = trans (cong (_∘ L1a (η e)) (sym (ε-at-any (L0 e)))) (τℓ e)
      nat2 : η e ∘ εa (idArr e) ≡ id
      nat2 = trans (ε-nat (idSq (η e))) lemℓ

    τr : ∀ g → εa g ∘ η (src g) ≡ id
    τr g = trans (cong (_∘ η (src g)) (trans (ε-at-any g) (ε-id-inv (src g))))
                 (fst (snd (η-iso (src g))))
