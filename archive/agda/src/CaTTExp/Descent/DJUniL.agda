------------------------------------------------------------------------
-- Ledger S58(iii) (notes/dj-over-l.md §3.2, §4.2, §5): in locally
-- posetal antisymmetric 2-categories,
--   * Part A, `CommaCFL`: the comma projection π_a : a ↓ C → C satisfies
--     CF-L (the CFL record of DJSecStrong), with ℓ(x, σ) = (σ, refl) and
--     the strictly natural counit of the note's §3.2;
--   * Part B, `DJ-uni`: DJ-uni_L.  For a CF-L fibration p : E → C and
--     maps h, h′ : a ↓ C → E over C with h strongly cocartesian, every
--     ρ : h ι → h′ ι over 1_a extends to a lax transformation κ : h ⇒ h′
--     over C whose square against the universal cocartesian family
--     φ̃_X : ι → X is pseudo (κ_X ∘ h φ̃_X ≡ h′ φ̃_X ∘ ρ); κ is unique
--     among families with that pseudo square (lax naturality is not even
--     needed for uniqueness); κ ι = ρ; if ρ is invertible and h′ is also
--     strongly cocartesian, κ is invertible, and conversely.
--   * Part C, `DJ-sec`: DJSecStrong's Riehl–Verity h is a map over C
--     with h ι = t ℓ(e, 1) and is strongly cocartesian in the sense of
--     Part B, so Part B applies to it.
--
-- "Strongly cocartesian" (note §4.2) is taken in full: at the image of
-- every cocartesian 1-cell of a ↓ C the counit component is invertible,
-- and along the image of every lax square between cocartesian 1-cells
-- the counit's naturality cell is an equality.
-- Global elements only (1-cells of a ↓ C); the general (non-posetal)
-- case is not covered.  No postulates.
------------------------------------------------------------------------
module CaTTExp.Descent.DJUniL where

open import CaTTExp.Prelude
open import CaTTExp.Descent.DJCocartLaxSlice using (PosCat)
open import CaTTExp.Descent.DJSecStrong
  using (PosFib; module Setting; CFL; module Theorem)

------------------------------------------------------------------------
-- The lax slice a ↓ C (objects (c, f : a → c), 1-cells (g, g ∘ f ≤ f′)).

module SliceOf (C : PosCat) (a : PosCat.Ob C) where
  open PosCat C

  ≡→le : ∀ {x y} {f g : Hom x y} → f ≡ g → le f g
  ≡→le refl = le-refl

  record SHom (c : Ob) (f : Hom a c) (c′ : Ob) (f′ : Hom a c′) : Set where
    constructor sh
    field
      g : Hom c c′
      θ : le (g ∘ f) f′
  open SHom public

  SHom-≡ : ∀ {c f c′ f′} {u v : SHom c f c′ f′} → g u ≡ g v → u ≡ v
  SHom-≡ {u = sh g₁ θ₁} {v = sh .g₁ θ₂} refl = cong (sh g₁) (le-irr θ₁ θ₂)

  sid : ∀ {c f} → SHom c f c f
  sid {f = f} = sh id (≡→le (idl f))

  _∘s_ : ∀ {c f c′ f′ c″ f″} → SHom c′ f′ c″ f″ → SHom c f c′ f′ → SHom c f c″ f″
  _∘s_ {f = f} (sh g₂ θ₂) (sh g₁ θ₁) =
    sh (g₂ ∘ g₁) (le-tr (≡→le (assoc g₂ g₁ f)) (le-tr (whiskˡ g₂ θ₁) θ₂))

  -- ι = (a, 1_a) and the universal cocartesian family φ̃_X : ι → X
  φ̃ : ∀ {c} (f : Hom a c) → SHom a id c f
  φ̃ f = sh f (≡→le (idr f))

------------------------------------------------------------------------
-- Part A: π_a satisfies CF-L.

module CommaCFL (C : PosCat) (a : PosCat.Ob C) where
  open PosCat C
  open SliceOf C a hiding (≡→le)

  P : PosFib C
  P = record
    { Fib = λ c → Hom a c
    ; HomE = λ X Y → SHom (fst X) (snd X) (fst Y) (snd Y)
    ; idE = sid ; _∘E_ = _∘s_
    ; idlE = λ u → SHom-≡ (idl (g u)) ; idrE = λ u → SHom-≡ (idr (g u))
    ; assocE = λ u v w → SHom-≡ (assoc (g u) (g v) (g w))
    ; leE = λ u v → le (g u) (g v) ; le-irrE = le-irr ; le-reflE = le-refl
    ; le-trE = le-tr ; le-antiE = λ p q → SHom-≡ (le-anti p q)
    ; whiskˡE = λ h p → whiskˡ (g h) p ; whiskʳE = λ h p → whiskʳ (g h) p
    ; pH = g ; pH-id = refl ; pH-∘ = λ _ _ → refl ; pH-mono = λ p → p }

  open Setting C P

  -- ℓ(x, σ) := (σ, refl): x → (c, σ ∘ f_x)
  ℓa′ : ∀ {X Y} (F : CHom X Y) → le (w F ∘ (arr X ∘ snd (ob X))) (arr Y ∘ snd (ob Y))
  ℓa′ {X} {Y} F =
    le-tr (≡→le (sym (assoc (w F) (arr X) (snd (ob X)))))
    (le-tr (whiskʳ (snd (ob X)) (sq F))
    (le-tr (≡→le (assoc (arr Y) (g (u F)) (snd (ob X))))
           (whiskˡ (arr Y) (θ (u F)))))

  -- ε_z := (1, θ_z) : (c₁, g ∘ f₀) → (c₁, f₁)
  εθ : ∀ {x y} (z : SHom (fst x) (snd x) (fst y) (snd y)) → le (id ∘ (g z ∘ snd x)) (snd y)
  εθ z = le-tr (≡→le (idl _)) (θ z)

  L : CFL C P
  L = record
    { t = λ X → arr X ∘ snd (ob X)
    ; ℓo = λ X → sh (arr X) le-refl
    ; ℓo-over = λ _ → refl
    ; ℓa = λ F → sh (w F) (ℓa′ F)
    ; ℓa-over = λ _ → refl
    ; ℓa-sq = λ F → sq F
    ; ℓa-id = λ _ → SHom-≡ refl
    ; ℓa-∘ = λ _ _ → SHom-≡ refl
    ; ℓa-mono = λ _ q → q
    ; ε = λ z → sh id (εθ z)
    ; ε-over = λ _ → refl
    ; ε-sq = λ z → ≡→le (idl (g z))
    ; ε-nat = λ z z′ uu ub s → ≡→le (trans (idr (g ub)) (sym (idl (g ub))))
    ; tri = λ X s → SHom-≡ (idl id)
    ; ℓa-ps = λ F e → SHom-≡ e
    ; ε♮ = λ z → sh id (εθ z)
    ; ε♮-over = λ _ → refl
    ; ε♮-ps = λ z → SHom-≡ (idl (g z))
    ; ε♮-nat-ps = λ z z′ uu ub s e → SHom-≡ (trans (idr (g ub)) (sym (idl (g ub))))
    ; tri♮ = λ X s → SHom-≡ (idl id) }

------------------------------------------------------------------------
-- Part B: DJ-uni_L.

module DJUni (C : PosCat) (P : PosFib C) (L : CFL C P) (a : PosCat.Ob C) where
  open PosCat C
  open PosFib P
  open Setting C P
  open CFL L
  open Theorem C P L using (inj; ε-ps; ℓa-cong)
  open SliceOf C a hiding (≡→le)

  -- a map h : a ↓ C → E over C (on objects: (c, f) ↦ (c, Ho f))
  record OverMap : Set where
    field
      Ho    : ∀ {c} → Hom a c → Fib c
      Ha    : ∀ {c f c′ f′} → SHom c f c′ f′ → HomE (c , Ho f) (c′ , Ho f′)
      Ha-over : ∀ {c f c′ f′} (u : SHom c f c′ f′) → pH (Ha u) ≡ g u
      Ha-id : ∀ {c f} → Ha (sid {c} {f}) ≡ idE
      Ha-∘  : ∀ {c f c′ f′ c″ f″} (v : SHom c′ f′ c″ f″) (u : SHom c f c′ f′)
            → Ha (v ∘s u) ≡ Ha v ∘E Ha u
      Ha-mono : ∀ {c f c′ f′} (u v : SHom c f c′ f′) → le (g u) (g v) → leE (Ha u) (Ha v)

  module _ (H : OverMap) where
    open OverMap H

    -- a 1-cell of a ↓ C is cocartesian iff its filler is invertible
    -- (DJ-cocart_L; Agda: DJCocartLaxSlice); here: g ∘ f ≡ f′.
    -- The image of a square (t₁, t₂, u, ū) of [D¹, a ↓ C] under h, as a
    -- 1-cell of [D¹, E]:
    sqImg : ∀ {c f c′ f′ d e d′ e′}
              (t₁ : SHom c f c′ f′) (t₂ : SHom d e d′ e′) (uu : SHom c f d e) (ub : SHom c′ f′ d′ e′)
          → le (g ub ∘ g t₁) (g t₂ ∘ g uu) → leE (Ha ub ∘E Ha t₁) (Ha t₂ ∘E Ha uu)
    sqImg t₁ t₂ uu ub lx =
      le-trE (≡→leE (sym (Ha-∘ ub t₁)))
      (le-trE (Ha-mono (ub ∘s t₁) (t₂ ∘s uu) lx) (≡→leE (Ha-∘ t₂ uu)))

    record StronglyCocart : Set where
      field
        -- components: ε invertible at h of every cocartesian 1-cell
        comp-inv : ∀ {c f c′ f′} (v : SHom c f c′ f′) → g v ∘ f ≡ f′
                 → Σ (HomE (c′ , Ho f′) (c′ , t (r (Ha v)))) λ k →
                     (ε (Ha v) ∘E k ≡ idE) × (k ∘E ε (Ha v) ≡ idE)
        -- naturality: an equality along h of every lax square between
        -- cocartesian 1-cells
        nat-eq : ∀ {c f c′ f′ d e d′ e′}
                   (t₁ : SHom c f c′ f′) (t₂ : SHom d e d′ e′)
                   (uu : SHom c f d e) (ub : SHom c′ f′ d′ e′)
               → g t₁ ∘ f ≡ f′ → g t₂ ∘ e ≡ e′
               → (lx : le (g ub ∘ g t₁) (g t₂ ∘ g uu))
               → Ha ub ∘E ε (Ha t₁)
                 ≡ ε (Ha t₂) ∘E ℓa (rV (Ha t₁) (Ha t₂) (Ha uu) (Ha ub) (sqImg t₁ t₂ uu ub lx))

  -- A transformation κ : h ⇒ h′ over C (components over identities).
  record Trans (H H′ : OverMap) : Set where
    open OverMap H
    open OverMap H′ renaming (Ho to Ho′; Ha to Ha′)
    field
      κ      : ∀ {c} (f : Hom a c) → HomE (c , Ho f) (c , Ho′ f)
      κ-over : ∀ {c} (f : Hom a c) → pH (κ f) ≡ id
  open Trans public

  module Uni (H H′ : OverMap) (sc : StronglyCocart H)
             (ρ : HomE (a , OverMap.Ho H id) (a , OverMap.Ho H′ id)) (ρ-over : pH ρ ≡ id) where
    open OverMap H
    open OverMap H′ renaming (Ho to Ho′; Ha to Ha′; Ha-over to Ha′-over; Ha-id to Ha′-id;
                              Ha-∘ to Ha′-∘; Ha-mono to Ha′-mono)
    open StronglyCocart sc

    -- h φ̃_X and its counit component, with inverse
    hφ : ∀ {c} (f : Hom a c) → HomE (a , Ho id) (c , Ho f)
    hφ f = Ha (φ̃ f)
    hφ′ : ∀ {c} (f : Hom a c) → HomE (a , Ho′ id) (c , Ho′ f)
    hφ′ f = Ha′ (φ̃ f)

    cocφ : ∀ {c} (f : Hom a c) → g (φ̃ f) ∘ id ≡ f
    cocφ f = idr f

    inv : ∀ {c} (f : Hom a c) → HomE (c , Ho f) (c , t (r (hφ f)))
    inv f = fst (comp-inv (φ̃ f) (cocφ f))
    inv-l : ∀ {c} (f : Hom a c) → ε (hφ f) ∘E inv f ≡ idE
    inv-l f = fst (snd (comp-inv (φ̃ f) (cocφ f)))
    inv-r : ∀ {c} (f : Hom a c) → inv f ∘E ε (hφ f) ≡ idE
    inv-r f = snd (snd (comp-inv (φ̃ f) (cocφ f)))

    -- ρ♯_X : r (h φ̃_X) = (h ι, f) → r (h′ φ̃_X) = (h′ ι, f), the comma
    -- 1-cell (ρ, 1); it is pseudo
    ρeq : ∀ {c} (f : Hom a c) → id ∘ pH (hφ f) ≡ pH (hφ′ f) ∘ pH ρ
    ρeq f = trans (idl _) (trans (Ha-over (φ̃ f))
              (sym (trans (cong (pH (hφ′ f) ∘_) ρ-over) (trans (idr _) (Ha′-over (φ̃ f))))))
    ρ♯ : ∀ {c} (f : Hom a c) → CHom (r (hφ f)) (r (hφ′ f))
    ρ♯ f = chom ρ id (≡→le (ρeq f))

    -- the extension: κ_X := ε (h′ φ̃_X) ∘ ℓ(ρ♯_X) ∘ ε (h φ̃_X)⁻¹
    κ₀ : ∀ {c} (f : Hom a c) → HomE (c , Ho f) (c , Ho′ f)
    κ₀ f = ε (hφ′ f) ∘E (ℓa (ρ♯ f) ∘E inv f)

    κ₀-over : ∀ {c} (f : Hom a c) → pH (κ₀ f) ≡ id
    κ₀-over f =
      trans (pH-∘ _ _) (trans (cong₂ _∘_ (ε-over _) (pH-∘ _ _))
      (trans (idl _) (trans (cong (_∘ pH (inv f)) (ℓa-over (ρ♯ f)))
      (trans (idl _) inv-over))))
      where
        inv-over : pH (inv f) ≡ id
        inv-over = trans (sym (idl _))
                   (trans (cong (_∘ pH (inv f)) (sym (ε-over (hφ f))))
                   (trans (sym (pH-∘ _ _)) (trans (cong pH (inv-l f)) pH-id)))

    ext : Trans H H′
    ext = record { κ = κ₀ ; κ-over = κ₀-over }

    -- inv_X ∘ h φ̃_X ≡ ℓo (r (h φ̃_X))
    inv-hφ : ∀ {c} (f : Hom a c) → inv f ∘E hφ f ≡ ℓo (r (hφ f))
    inv-hφ f =
      inv f ∘E hφ f                               ≡⟨ cong (inv f ∘E_) (sym (ε-ps (hφ f))) ⟩
      inv f ∘E (ε (hφ f) ∘E ℓo (r (hφ f)))        ≡⟨ sym (assocE _ _ _) ⟩
      (inv f ∘E ε (hφ f)) ∘E ℓo (r (hφ f))        ≡⟨ cong (_∘E ℓo (r (hφ f))) (inv-r f) ⟩
      idE ∘E ℓo (r (hφ f))                        ≡⟨ idlE _ ⟩
      ℓo (r (hφ f))                               ∎
      where
        infixr 2 _≡⟨_⟩_
        infix 3 _∎
        _≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
        x ≡⟨ p ⟩ q = trans p q
        _∎ : ∀ {A : Set} (x : A) → x ≡ x
        x ∎ = refl

    -- the square (ρ !, κ) from h φ̃ to h′ φ̃ is pseudo
    pseudo-sq : ∀ {c} (f : Hom a c) → κ₀ f ∘E hφ f ≡ hφ′ f ∘E ρ
    pseudo-sq f =
      trans (assocE _ _ _)
      (trans (cong (ε (hφ′ f) ∘E_) (trans (assocE _ _ _)
                                     (trans (cong (ℓa (ρ♯ f) ∘E_) (inv-hφ f))
                                            (ℓa-ps (ρ♯ f) (ρeq f)))))
      (trans (sym (assocE _ _ _)) (cong (_∘E ρ) (ε-ps (hφ′ f)))))

    -- κ restricts to ρ at ι
    at-ι : κ₀ id ≡ ρ
    at-ι = trans (sym (idrE _)) (trans (cong (κ₀ id ∘E_) (sym Ha-id′))
             (trans (pseudo-sq id) (trans (cong (_∘E ρ) Ha′-id′) (idlE ρ))))
      where
        Ha-id′ : hφ id ≡ idE
        Ha-id′ = trans (cong Ha (SHom-≡ refl)) Ha-id
        Ha′-id′ : hφ′ id ≡ idE
        Ha′-id′ = trans (cong Ha′ (SHom-≡ refl)) Ha′-id

    -- κ is lax natural (kernel orientation: h′ k ∘ κ_X ≤ κ_Y ∘ h k)
    lax-nat : ∀ {c f d f′} (k : SHom c f d f′) → leE (Ha′ k ∘E κ₀ f) (κ₀ f′ ∘E Ha k)
    lax-nat {c} {f} {d} {f′} k =
      le-trE (≡→leE (sym (assocE _ _ _)))
      (le-trE (whiskʳE (ℓa (ρ♯ f) ∘E inv f) nat′)
      (≡→leE eq))
      where
        lx : le (g k ∘ g (φ̃ f)) (g (φ̃ f′) ∘ g (sid {a} {id}))
        lx = le-tr (θ k) (≡→le (sym (idr f′)))
        s′ = sqImg H′ (φ̃ f) (φ̃ f′) sid k lx
        s  = sqImg H (φ̃ f) (φ̃ f′) sid k lx
        Z′ = rV (hφ′ f) (hφ′ f′) (Ha′ sid) (Ha′ k) s′
        Z  = rV (hφ f) (hφ f′) (Ha sid) (Ha k) s
        nat′ : leE (Ha′ k ∘E ε (hφ′ f)) (ε (hφ′ f′) ∘E ℓa Z′)
        nat′ = ε-nat (hφ′ f) (hφ′ f′) (Ha′ sid) (Ha′ k) s′
        -- strong cocartesianness of h at the same square
        natH : Ha k ∘E ε (hφ f) ≡ ε (hφ f′) ∘E ℓa Z
        natH = nat-eq (φ̃ f) (φ̃ f′) sid k (idr f) (idr f′) lx
        -- inv f′ ∘ h k ≡ ℓa Z ∘ inv f
        invnat : inv f′ ∘E Ha k ≡ ℓa Z ∘E inv f
        invnat =
          trans (sym (idrE _))
          (trans (cong ((inv f′ ∘E Ha k) ∘E_) (sym (inv-l f)))
          (trans (sym (assocE _ _ _))
          (trans (cong (_∘E inv f) (trans (assocE _ _ _) (trans (cong (inv f′ ∘E_) natH)
                    (trans (sym (assocE _ _ _)) (trans (cong (_∘E ℓa Z) (inv-r f′)) (idlE _))))))
          refl)))
        -- comma 1-cells Z′ ∘ ρ♯_f and ρ♯_f′ ∘ Z agree
        commaEq : ℓa Z′ ∘E ℓa (ρ♯ f) ≡ ℓa (ρ♯ f′) ∘E ℓa Z
        commaEq =
          trans (sym (ℓa-∘ Z′ (ρ♯ f)))
          (trans (ℓa-cong
                   (trans (cong (_∘E ρ) Ha′-sid) (trans (idlE ρ) (sym (trans (cong (ρ ∘E_) Ha-sid) (idrE ρ)))))
                   (trans (idr _) (sym (trans (idl _) (trans (Ha-over k) (sym (Ha′-over k)))))))
                 (ℓa-∘ (ρ♯ f′) Z))
          where
            Ha-sid : Ha (sid {a} {id}) ≡ idE
            Ha-sid = Ha-id
            Ha′-sid : Ha′ (sid {a} {id}) ≡ idE
            Ha′-sid = Ha′-id
        eq : (ε (hφ′ f′) ∘E ℓa Z′) ∘E (ℓa (ρ♯ f) ∘E inv f) ≡ κ₀ f′ ∘E Ha k
        eq =
          trans (assocE _ _ _)
          (trans (cong (ε (hφ′ f′) ∘E_) (trans (sym (assocE _ _ _))
                   (trans (cong (_∘E inv f) commaEq)
                   (trans (assocE _ _ _)
                   (trans (cong (ℓa (ρ♯ f′) ∘E_) (sym invnat))
                          (sym (assocE _ _ _)))))))
          (sym (assocE _ _ _)))

    -- uniqueness among families over identities with pseudo square
    unique : (κ′ : ∀ {c} (f : Hom a c) → HomE (c , Ho f) (c , Ho′ f))
           → (∀ {c} (f : Hom a c) → pH (κ′ f) ≡ id)
           → (∀ {c} (f : Hom a c) → κ′ f ∘E hφ f ≡ hφ′ f ∘E ρ)
           → ∀ {c} (f : Hom a c) → κ′ f ≡ κ₀ f
    unique κ′ κ′-over κ′-ps f =
      trans (sym (idrE _)) (trans (cong (κ′ f ∘E_) (sym (inv-l f)))
      (trans (sym (assocE _ _ _))
      (trans (cong (_∘E inv f) step)
      (trans (assocE _ _ _) (trans (cong (κ₀ f ∘E_) (inv-l f)) (idrE _))))))
      where
        -- κ′ ∘ ε and κ₀ ∘ ε agree after ℓo (r (h φ̃_X)), hence agree
        pre : ∀ (q : HomE (_ , Ho f) (_ , Ho′ f)) → q ∘E hφ f ≡ hφ′ f ∘E ρ
            → (q ∘E ε (hφ f)) ∘E ℓo (r (hφ f)) ≡ hφ′ f ∘E ρ
        pre q e = trans (assocE _ _ _) (trans (cong (q ∘E_) (ε-ps (hφ f))) e)
        step : κ′ f ∘E ε (hφ f) ≡ κ₀ f ∘E ε (hφ f)
        step = inj {r (hφ f)} _ _
                 (trans (pH-∘ _ _) (trans (cong₂ _∘_ (κ′-over f) (ε-over _))
                   (sym (trans (pH-∘ _ _) (cong₂ _∘_ (κ₀-over f) (ε-over _))))))
                 (trans (pre (κ′ f) (κ′-ps f)) (sym (pre (κ₀ f) (pseudo-sq f))))

  -- κ is invertible iff ρ is (for the converse direction both maps must
  -- be strongly cocartesian, since κ′ below extends ρ⁻¹ from h′ to h).
  module Inv (H H′ : OverMap) (sc : StronglyCocart H) (sc′ : StronglyCocart H′)
             (ρ : HomE (a , OverMap.Ho H id) (a , OverMap.Ho H′ id)) (ρ-over : pH ρ ≡ id)
             (ρ⁻ : HomE (a , OverMap.Ho H′ id) (a , OverMap.Ho H id)) (ρ⁻-over : pH ρ⁻ ≡ id)
             (l : ρ⁻ ∘E ρ ≡ idE) (rr : ρ ∘E ρ⁻ ≡ idE) where
    module U  = Uni H H′ sc ρ ρ-over
    module U′ = Uni H′ H sc′ ρ⁻ ρ⁻-over
    module I  = Uni H H sc idE pH-id
    module I′ = Uni H′ H′ sc′ idE pH-id

    κ-inv-l : ∀ {c} (f : Hom a c) → U′.κ₀ f ∘E U.κ₀ f ≡ idE
    κ-inv-l f =
      trans (I.unique (λ f → U′.κ₀ f ∘E U.κ₀ f)
                      (λ f → trans (pH-∘ _ _) (trans (cong₂ _∘_ (U′.κ₀-over f) (U.κ₀-over f)) (idl id)))
                      (λ f → trans (assocE _ _ _) (trans (cong (U′.κ₀ f ∘E_) (U.pseudo-sq f))
                             (trans (sym (assocE _ _ _)) (trans (cong (_∘E ρ) (U′.pseudo-sq f))
                             (trans (assocE _ _ _) (cong (U.hφ f ∘E_) l))))))
                      f)
            (sym (I.unique (λ _ → idE) (λ _ → pH-id)
                   (λ f → trans (idlE _) (sym (idrE _))) f))

    κ-inv-r : ∀ {c} (f : Hom a c) → U.κ₀ f ∘E U′.κ₀ f ≡ idE
    κ-inv-r f =
      trans (I′.unique (λ f → U.κ₀ f ∘E U′.κ₀ f)
                       (λ f → trans (pH-∘ _ _) (trans (cong₂ _∘_ (U.κ₀-over f) (U′.κ₀-over f)) (idl id)))
                       (λ f → trans (assocE _ _ _) (trans (cong (U.κ₀ f ∘E_) (U′.pseudo-sq f))
                              (trans (sym (assocE _ _ _)) (trans (cong (_∘E ρ⁻) (U.pseudo-sq f))
                              (trans (assocE _ _ _) (cong (U′.hφ f ∘E_) rr))))))
                       f)
             (sym (I′.unique (λ _ → idE) (λ _ → pH-id)
                    (λ f → trans (idlE _) (sym (idrE _))) f))

  -- conversely, κ invertible at ι gives ρ invertible, since κ ι = ρ
  inv-at-ι : (H H′ : OverMap) (sc : StronglyCocart H)
             (ρ : HomE (a , OverMap.Ho H id) (a , OverMap.Ho H′ id)) (ρ-over : pH ρ ≡ id)
           → Uni.κ₀ H H′ sc ρ ρ-over id ≡ ρ
  inv-at-ι H H′ sc ρ ρ-over = Uni.at-ι H H′ sc ρ ρ-over

------------------------------------------------------------------------
-- Part C: DJSecStrong's h is an OverMap and strongly cocartesian.

module DJSec (C : PosCat) (P : PosFib C) (L : CFL C P) (e : Σ (PosCat.Ob C) (PosFib.Fib P)) where
  open PosCat C
  open PosFib P
  open Setting C P
  open CFL L
  open Theorem C P L using (h; h-functor; h-id; h-mono; strongly-cocartesian; component-inv)
  open SliceOf C (fst e) hiding (≡→le)
  open DJUni C P L (fst e)

  hRV : OverMap
  hRV = record
    { Ho = λ {c} φ → t (cobj e c φ)
    ; Ha = λ u → h e (g u) (θ u)
    ; Ha-over = λ u → ℓa-over _
    ; Ha-id = λ {c} {f} → h-id e (θ (sid {c} {f}))
    ; Ha-∘ = λ v u → h-functor e (g u) (θ u) (g v) (θ v) (θ (v ∘s u))
    ; Ha-mono = λ u v p → h-mono e (g u) (g v) (θ u) (θ v) p }

  sc : StronglyCocart hRV
  sc = record
    { comp-inv = λ { (sh σ θσ) refl → subst-inv σ θσ }
    ; nat-eq = λ { (sh σ θσ) (sh τ θτ) (sh k θ) (sh k′ θ′) refl refl lx →
        nat σ θσ τ θτ k θ k′ θ′ lx _ } }
    where
      ≡h : ∀ {c c′} {φ : Hom (fst e) c} (σ : Hom c c′) (θσ : le (σ ∘ φ) (σ ∘ φ))
         → h e σ θσ ≡ h e σ (≡→le refl)
      ≡h σ θσ = cong (h e σ) (le-irr _ _)
      subst-inv : ∀ {c c′} {φ : Hom (fst e) c} (σ : Hom c c′) (θσ : le (σ ∘ φ) (σ ∘ φ))
                → Σ (HomE (c′ , t (cobj e c′ (σ ∘ φ))) (c′ , t (r (h e σ θσ)))) λ k →
                    (ε (h e σ θσ) ∘E k ≡ idE) × (k ∘E ε (h e σ θσ) ≡ idE)
      subst-inv {φ = φ} σ θσ rewrite ≡h {φ = φ} σ θσ = component-inv e {φ = φ} σ
      nat : ∀ {c c′ d d′} {φ : Hom (fst e) c} {ψ : Hom (fst e) d}
              (σ : Hom c c′) (θσ : le (σ ∘ φ) (σ ∘ φ)) (τ : Hom d d′) (θτ : le (τ ∘ ψ) (τ ∘ ψ))
              (k : Hom c d) (θ : le (k ∘ φ) ψ) (k′ : Hom c′ d′) (θ′ : le (k′ ∘ (σ ∘ φ)) (τ ∘ ψ))
              (lx : le (k′ ∘ σ) (τ ∘ k))
              (s : leE (h e k′ θ′ ∘E h e σ θσ) (h e τ θτ ∘E h e k θ))
            → h e k′ θ′ ∘E ε (h e σ θσ)
              ≡ ε (h e τ θτ) ∘E ℓa (rV (h e σ θσ) (h e τ θτ) (h e k θ) (h e k′ θ′) s)
      nat {φ = φ} {ψ = ψ} σ θσ τ θτ k θ k′ θ′ lx s
        rewrite ≡h {φ = φ} σ θσ | ≡h {φ = ψ} τ θτ =
          strongly-cocartesian e σ refl τ refl k θ k′ θ′ lx s

  -- DJ-sec_L: h ι is the target of ℓ(e, 1_a), and h is strongly cocartesian;
  -- so DJ-uni_L (Part B) applies to h.
  module UniForRV (H′ : OverMap) (ρ : HomE (fst e , t (cobj e (fst e) id)) (fst e , OverMap.Ho H′ id))
                  (ρ-over : pH ρ ≡ id) = Uni hRV H′ sc ρ ρ-over
