------------------------------------------------------------------------
-- Lax adjunctions with identity unit and strict triangles: when is the
-- hom-wise adjunction available?  (notes/dj-over-l.md §5.1, step (a);
-- ledger S58.)
--
-- Step (a) of the general sketch of Theorem 5.1 uses the hom-wise
-- adjunction r ⊣ Φ, Φ = ε_z ∘ ℓ(–), whose unit at V is the counit's
-- naturality cell ε_V.  For a lax adjunction ℓ ⊣ r with identity unit,
-- lax natural counit ε and strict triangles (εℓ = 1 and rε = 1 as lax
-- transformations), the one hom-adjunction triangle that is not
-- automatic holds iff the cell
--
--     θ_z := ε_{ε_z} : ε_z ⇒ ε_z
--
-- (the counit's naturality cell at its own component) is the identity
-- (the "swallowtail").  This file checks, for an arbitrary strict
-- 2-category 𝓑 and the case where the other side is the terminal
-- 2-category (ℓ : 1 → 𝓑 picks an object t, r = !), that is, for
-- lax-initial objects:
--
--   * θ_z is always idempotent (`θ-idem`), so it is the identity as soon
--     as it has a left inverse (`θ-inv→id`);
--   * θ_z = 1 for all z iff every component ε_z is terminal in the hom
--     category 𝓑(t, z), with the canonical cell ε_V as the unique cell
--     (`swallowtail→terminal`, `terminal→swallowtail`); this is the
--     hom-adjunction ! ⊣ Φ;
--   * the swallowtail does NOT follow from the lax adjunction axioms
--     (`Counterexample`): a 2-category with two objects and one
--     non-identity 1-cell, whose endo-cells form the monoid {1, m} with
--     m·x = m, carries a lax adjunction 1 ⇄ 𝓑 with identity unit and
--     strict triangles, with θ = m ≠ 1, and has no lax-initial object in
--     the hom-adjunction sense at all (`no-hom-adjunction`).
--
-- The paper argument for general ℓ ⊣ r is the same computation (notes
-- §5.1 (a)); the CF-L clause "ε restricts to ε^♮" makes θ_z invertible,
-- hence the identity, which is how the notes close step (a).
--
-- Scope: the lax transformation ε : Δ_t ⇒ Id is stated with all its
-- axioms (units, composition, 2-cell naturality), for the constant
-- 2-functor Δ_t (Δ_t f = 1_t, Δ_t α = 1).  The triangle εℓ = 1 is
-- `tri` together with `εn-id` at 1_t; rε = 1 and the identity unit are
-- vacuous because the other side is terminal.  `Strict2` is the record
-- of `Locality.LaxInvertible` (only the laws used there; every law holds
-- in every strict 2-category).  No postulates.
------------------------------------------------------------------------
module CaTTExp.Descent.LaxAdjSwallowtail where

open import CaTTExp.Prelude
open import CaTTExp.Locality.LaxInvertible using (Strict2; module Lemma; cast2)

------------------------------------------------------------------------
-- General part

module General (𝓑 : Strict2) where
  open Strict2 𝓑
  open Lemma 𝓑 using (cast; _≅_; ≅-of-≡; ≅-to-≡; ≅-refl; ≅-sym; ≅-trans;
                      cast-≅; ·-cong; ◁-at; id2-≅)

  -- A lax adjunction ℓ ⊣ ! : 𝓑 → 1 with identity unit and strict
  -- triangles: an object t and a lax transformation ε : Δ_t ⇒ Id with
  -- ε_t = 1 (and ε at ℓ's only 1-cell 1_t the identity, by εn-id).
  record LaxInitial : Set where
    field
      t     : Ob
      εc    : ∀ a → t ⇒ a
      -- naturality cell, direction G f ∘ ε_a ⇒ ε_b ∘ F f with F = Δ_t
      εn    : ∀ {a b} (f : a ⇒ b) → (f ∘ εc a) ⇛ (εc b ∘ id1)
      εn-id : ∀ {a} → εn (id1 {a}) ≅ id2 {f = εc a}
      εn-∘  : ∀ {a b c} (g : b ⇒ c) (f : a ⇒ b) →
              εn (g ∘ f) ≅ ((εn g ◁ id1) · cast refl assoc (g ▷ εn f))
      εn-2  : ∀ {a b} {f g : a ⇒ b} (α : f ⇛ g) →
              εn g · (α ◁ εc a) ≡ (εc b ▷ id2) · εn f
      tri   : εc t ≡ id1

  module _ (L : LaxInitial) where
    open LaxInitial L

    private
      e1 : ∀ {z} (V : t ⇒ z) → V ∘ εc t ≡ V
      e1 V = trans (cong (V ∘_) tri) rid

      -- whiskering by ε_t = 1 is trivial
      ◁t : ∀ {z} {V W : t ⇒ z} (α : V ⇛ W) → (α ◁ εc t) ≅ α
      ◁t α = ≅-trans (◁-at α tri)
               (≅-trans (≅-of-≡ (◁-id1 α)) (cast-≅ (sym rid) (sym rid) α))

    -- the canonical cell V ⇒ ε_z (the unit of the would-be
    -- hom-adjunction at V)
    u : ∀ {z} (V : t ⇒ z) → V ⇛ εc z
    u V = cast (e1 V) rid (εn V)

    -- θ_z = ε_{ε_z}
    θ : ∀ z → εc z ⇛ εc z
    θ z = u (εc z)

    private
      u≅ : ∀ {z} (V : t ⇒ z) → εn V ≅ u V
      u≅ V = ≅-sym (cast-≅ (e1 V) rid (εn V))

      -- the 2-cell naturality axiom at α : V ⇒ ε_z, read as θ·α = u V
      key : ∀ {z} {V : t ⇒ z} (α : V ⇛ εc z) → (θ z · α) ≅ u V
      key {z} {V} α =
        ≅-trans (·-cong (≅-sym (u≅ (εc z))) (≅-sym (◁t α)))
          (≅-trans (≅-of-≡ (εn-2 α))
            (≅-trans (·-cong (≅-trans (≅-of-≡ (▷-id2 (εc z))) (id2-≅ rid)) (u≅ V))
              (≅-of-≡ (·-lid (u V)))))

    θ-idem : ∀ z → θ z · θ z ≡ θ z
    θ-idem z = ≅-to-≡ (key (θ z))

    θ-inv→id : ∀ z (ψ : εc z ⇛ εc z) → ψ · θ z ≡ id2 → θ z ≡ id2
    θ-inv→id z ψ p =
      trans (sym (·-lid (θ z)))
        (trans (cong (_· θ z) (sym p))
          (trans (sym (·-assoc ψ (θ z) (θ z)))
            (trans (cong (ψ ·_) (θ-idem z)) p)))

    -- ε_z is terminal in the hom category 𝓑(t, z)
    HomTerminal : Ob → Set
    HomTerminal z = (V : t ⇒ z) → Σ (V ⇛ εc z) (λ c → (α : V ⇛ εc z) → α ≡ c)

    swallowtail→terminal : (∀ z → θ z ≡ id2) → ∀ z → HomTerminal z
    swallowtail→terminal sw z V = u V , λ α →
      ≅-to-≡ (≅-trans (≅-sym (≅-of-≡ (·-lid α)))
               (≅-trans (·-cong (≅-of-≡ (sym (sw z))) ≅-refl) (key α)))

    terminal→swallowtail : ∀ z → HomTerminal z → θ z ≡ id2
    terminal→swallowtail z T with T (εc z)
    ... | c , uniq = trans (uniq (θ z)) (sym (uniq id2))

------------------------------------------------------------------------
-- Counterexample: the swallowtail is not automatic

module Counterexample where

  data O : Set where
    tO zO : O

  data H : O → O → Set where
    it : H tO tO
    iz : H zO zO
    e  : H tO zO

  idH : ∀ {a} → H a a
  idH {tO} = it
  idH {zO} = iz

  infixr 9 _∘H_
  _∘H_ : ∀ {a b c} → H b c → H a b → H a c
  it ∘H it = it
  e  ∘H it = e
  iz ∘H e  = e
  iz ∘H iz = iz

  assocH : ∀ {a b c d} {h : H c d} {g : H b c} {f : H a b} →
           h ∘H (g ∘H f) ≡ (h ∘H g) ∘H f
  assocH {h = it} {it} {it} = refl
  assocH {h = e}  {it} {it} = refl
  assocH {h = iz} {e}  {it} = refl
  assocH {h = iz} {iz} {e}  = refl
  assocH {h = iz} {iz} {iz} = refl

  lidH : ∀ {a b} {f : H a b} → idH ∘H f ≡ f
  lidH {f = it} = refl
  lidH {f = iz} = refl
  lidH {f = e}  = refl

  ridH : ∀ {a b} {f : H a b} → f ∘H idH ≡ f
  ridH {f = it} = refl
  ridH {f = iz} = refl
  ridH {f = e}  = refl

  -- the endo-cells of e: the monoid {one, m} with m·x = m
  data M : Set where
    one m : M

  _*_ : M → M → M
  one * x = x
  m   * _ = m

  one≢m : ¬ (one ≡ m)
  one≢m ()

  C : ∀ {a b} → H a b → H a b → Set
  C it it = ⊤
  C iz iz = ⊤
  C e  e  = M

  idC : ∀ {a b} {f : H a b} → C f f
  idC {f = it} = tt
  idC {f = iz} = tt
  idC {f = e}  = one

  _·C_ : ∀ {a b} {f g h : H a b} → C g h → C f g → C f h
  _·C_ {f = it} {it} {it} _ _ = tt
  _·C_ {f = iz} {iz} {iz} _ _ = tt
  _·C_ {f = e}  {e}  {e}  β α = β * α

  _▷C_ : ∀ {a b c} (h : H b c) {f g : H a b} → C f g → C (h ∘H f) (h ∘H g)
  _▷C_ it {it} {it} _ = tt
  _▷C_ iz {iz} {iz} _ = tt
  _▷C_ iz {e}  {e}  α = α
  _▷C_ e  {it} {it} _ = one

  _◁C_ : ∀ {z a b} {f g : H a b} → C f g → (k : H z a) → C (f ∘H k) (g ∘H k)
  _◁C_ {f = it} {it} _ it = tt
  _◁C_ {f = iz} {iz} _ iz = tt
  _◁C_ {f = iz} {iz} _ e  = one
  _◁C_ {f = e}  {e}  α it = α

  𝓑 : Strict2
  𝓑 = record
    { Ob = O ; _⇒_ = H ; id1 = idH ; _∘_ = _∘H_
    ; assoc = assocH ; lid = lidH ; rid = ridH
    ; _⇛_ = C ; id2 = idC ; _·_ = _·C_ ; _▷_ = _▷C_ ; _◁_ = _◁C_
    ; ·-lid = ·-lid ; ·-rid = ·-rid ; ·-assoc = ·-assoc
    ; ▷-· = ▷-· ; ◁-· = ◁-· ; ▷-id2 = ▷-id2 ; ◁-id2 = ◁-id2
    ; ◁◁ = ◁◁ ; ▷◁ = ▷◁ ; ▷▷ = ▷▷ ; ◁-id1 = ◁-id1 ; ▷-id1 = ▷-id1 }
    where
    ·-lid : ∀ {a b} {f g : H a b} (α : C f g) → idC ·C α ≡ α
    ·-lid {f = it} {it} _ = refl
    ·-lid {f = iz} {iz} _ = refl
    ·-lid {f = e}  {e}  _ = refl

    ·-rid : ∀ {a b} {f g : H a b} (α : C f g) → α ·C idC ≡ α
    ·-rid {f = it} {it} _ = refl
    ·-rid {f = iz} {iz} _ = refl
    ·-rid {f = e}  {e}  one = refl
    ·-rid {f = e}  {e}  m   = refl

    ·-assoc : ∀ {a b} {f g h i : H a b} (γ : C h i) (β : C g h) (α : C f g) →
              γ ·C (β ·C α) ≡ (γ ·C β) ·C α
    ·-assoc {f = it} {it} {it} {it} _ _ _ = refl
    ·-assoc {f = iz} {iz} {iz} {iz} _ _ _ = refl
    ·-assoc {f = e}  {e}  {e}  {e}  one _ _ = refl
    ·-assoc {f = e}  {e}  {e}  {e}  m   _ _ = refl

    ▷-· : ∀ {a b c} (h : H b c) {f g i : H a b} (β : C g i) (α : C f g) →
          h ▷C (β ·C α) ≡ (h ▷C β) ·C (h ▷C α)
    ▷-· it {it} {it} {it} _ _ = refl
    ▷-· iz {iz} {iz} {iz} _ _ = refl
    ▷-· iz {e}  {e}  {e}  _ _ = refl
    ▷-· e  {it} {it} {it} _ _ = refl

    ◁-· : ∀ {z a b} {f g i : H a b} (β : C g i) (α : C f g) (k : H z a) →
          (β ·C α) ◁C k ≡ (β ◁C k) ·C (α ◁C k)
    ◁-· {f = it} {it} {it} _ _ it = refl
    ◁-· {f = iz} {iz} {iz} _ _ iz = refl
    ◁-· {f = iz} {iz} {iz} _ _ e  = refl
    ◁-· {f = e}  {e}  {e}  _ _ it = refl

    ▷-id2 : ∀ {a b c} (h : H b c) {f : H a b} → h ▷C idC {f = f} ≡ idC
    ▷-id2 it {it} = refl
    ▷-id2 iz {iz} = refl
    ▷-id2 iz {e}  = refl
    ▷-id2 e  {it} = refl

    ◁-id2 : ∀ {z a b} {f : H a b} (k : H z a) → idC {f = f} ◁C k ≡ idC
    ◁-id2 {f = it} it = refl
    ◁-id2 {f = iz} iz = refl
    ◁-id2 {f = iz} e  = refl
    ◁-id2 {f = e}  it = refl

    ◁◁ : ∀ {y z a b} {f g : H a b} (α : C f g) (k : H z a) (k′ : H y z) →
         (α ◁C k) ◁C k′ ≡ cast2 C assocH assocH (α ◁C (k ∘H k′))
    ◁◁ {f = it} {it} _ it it = refl
    ◁◁ {f = iz} {iz} _ iz iz = refl
    ◁◁ {f = iz} {iz} _ iz e  = refl
    ◁◁ {f = iz} {iz} _ e  it = refl
    ◁◁ {f = e}  {e}  _ it it = refl

    ▷◁ : ∀ {z a b c} (h : H b c) {f g : H a b} (α : C f g) (k : H z a) →
         (h ▷C α) ◁C k ≡ cast2 C assocH assocH (h ▷C (α ◁C k))
    ▷◁ it {it} {it} _ it = refl
    ▷◁ iz {iz} {iz} _ iz = refl
    ▷◁ iz {iz} {iz} _ e  = refl
    ▷◁ iz {e}  {e}  _ it = refl
    ▷◁ e  {it} {it} _ it = refl

    ▷▷ : ∀ {a b c d} (h : H c d) (h′ : H b c) {f g : H a b} (α : C f g) →
         h ▷C (h′ ▷C α) ≡ cast2 C (sym assocH) (sym assocH) ((h ∘H h′) ▷C α)
    ▷▷ it it {it} {it} _ = refl
    ▷▷ e  it {it} {it} _ = refl
    ▷▷ iz e  {it} {it} _ = refl
    ▷▷ iz iz {iz} {iz} _ = refl
    ▷▷ iz iz {e}  {e}  _ = refl

    ◁-id1 : ∀ {a b} {f g : H a b} (α : C f g) →
            α ◁C idH ≡ cast2 C (sym ridH) (sym ridH) α
    ◁-id1 {f = it} {it} _ = refl
    ◁-id1 {f = iz} {iz} _ = refl
    ◁-id1 {f = e}  {e}  _ = refl

    ▷-id1 : ∀ {a b} {f g : H a b} (α : C f g) →
            idH ▷C α ≡ cast2 C (sym lidH) (sym lidH) α
    ▷-id1 {f = it} {it} _ = refl
    ▷-id1 {f = iz} {iz} _ = refl
    ▷-id1 {f = e}  {e}  _ = refl

  open General 𝓑
  open Lemma 𝓑 using (hq)

  εcX : ∀ a → H tO a
  εcX tO = it
  εcX zO = e

  εnX : ∀ {a b} (f : H a b) → C (f ∘H εcX a) (εcX b ∘H it)
  εnX it = tt
  εnX iz = one
  εnX e  = m

  L : LaxInitial
  L = record
    { t = tO ; εc = εcX ; εn = εnX
    ; εn-id = εn-id ; εn-∘ = εn-∘ ; εn-2 = εn-2 ; tri = refl }
    where
    εn-id : ∀ {a} → Lemma._≅_ 𝓑 (εnX (idH {a})) (idC {f = εcX a})
    εn-id {tO} = hq refl refl refl
    εn-id {zO} = hq refl refl refl

    εn-∘ : ∀ {a b c} (g : H b c) (f : H a b) →
           Lemma._≅_ 𝓑 (εnX (g ∘H f))
             ((εnX g ◁C it) ·C Lemma.cast 𝓑 refl assocH (g ▷C εnX f))
    εn-∘ it it = hq refl refl refl
    εn-∘ e  it = hq refl refl refl
    εn-∘ iz e  = hq refl refl refl
    εn-∘ iz iz = hq refl refl refl

    εn-2 : ∀ {a b} {f g : H a b} (α : C f g) →
           εnX g ·C (α ◁C εcX a) ≡ (εcX b ▷C idC {f = it}) ·C εnX f
    εn-2 {f = it} {it} _ = refl
    εn-2 {f = iz} {iz} _ = refl
    εn-2 {f = e}  {e}  _ = refl

  -- θ at zO is the non-identity idempotent m
  θ-is-m : θ L zO ≡ m
  θ-is-m = refl

  swallowtail-fails : ¬ (θ L zO ≡ idC)
  swallowtail-fails ()

  not-terminal : ¬ HomTerminal L zO
  not-terminal T with T e
  ... | c , uniq = one≢m (trans (uniq one) (sym (uniq m)))

  -- No object of 𝓑 is lax-initial in the hom-adjunction sense, for any
  -- choice of components: 𝓑 has no lax left adjoint to ! : 𝓑 → 1 in
  -- that sense at all.
  no-hom-adjunction :
    ∀ (t′ : O) (c : ∀ a → H t′ a) →
    ¬ (∀ a (V : H t′ a) → Σ (C V (c a)) (λ k → (α : C V (c a)) → α ≡ k))
  no-hom-adjunction tO c T with c zO | T zO e
  ... | e | k , uniq = one≢m (trans (uniq one) (sym (uniq m)))
  no-hom-adjunction zO c T with c tO
  ... | ()
