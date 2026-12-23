------------------------------------------------------------------------
-- Soundness of (LAM-inv) (ledger S67(a); spec §3.3, "Λ on cells"),
-- 1-categorical shadow.
--
-- The clause: Λ on cells is inv when every body cell is inv. The paper
-- argument (spec §3.3) has three steps:
--   (1) BREP's universal property makes post-composition with the
--       universal cone, E : 𝒦(W, ∀Δ.Φ) → Cone(W), an equivalence, and Λ
--       on cells is its inverse on cells: β on cells says E(Λc) is c up
--       to the invertible β cells of the boundary, η and the higher clauses say Λ
--       inverts E on cells. Such an E reflects invertibility;
--   (2) Cone(W) is a lax limit of hom categories (over the models of Δ
--       along their strong morphisms, and over the entries of Θ), and a
--       cell of a lax limit whose components are all invertible is
--       invertible;
--   (3) the components of the body are the body cells at each model.
-- This module checks the consequence of (1) that is used (a functor
-- that is full and faithful onto Λ's image, with Λ as the chosen
-- preimage, reflects isos) and (2), with categories in place of
-- (∞,ω)-categories, hom-setoids for cells-between-cells, and functors
-- for the action of model morphisms and diagram arrows on cones:
--   * `LaxLim`: the category of lax cones over a graph of functors: categories
--     C_i with functors F_e : C_{s e} → C_{t e} along edges e. An
--     object is a family u_i with *non-invertible* comparison maps
--     γ_e : F_e(u_{s e}) → u_{t e}; a map is a family α_i with the
--     naturality square for every e. No edge: the product        (LaxLim)
--   * a map of LaxLim with every component an iso is an iso (the inverse
--     family is again natural)                                   (lim-iso)
--   * `Brep`: a functor E : K → Cone with Λ on objects and cells, β on
--     objects (an iso β_u : E(Λu) → u), β on cells
--     (β_v ∘ E(Λc) ≈ c ∘ β_u), the field `ΛE` (Λ(β_v ∘ E f ∘ β_u⁻¹) ≈ f)
--     and Λ respecting ≈. `β₁` and `ΛE` together say that E is full and
--     faithful onto the objects Λ₀ u, with Λ₁ the chosen preimage:
--     step (1) is ASSUMED here, as a consequence of BREP's universal
--     property. `ΛE` is not BREP's syntactic η on cells (the cylinder
--     η_{f₁}·Λ(Eγ) ≈ γ·η_{f₀}, encoded in CaTTExp.Binder.Brep for
--     2-cells only); deriving `ΛE` from that would also need Λ to
--     preserve composites with β and a triangle law Λ(β_u) ≈ η_{Λu},
--     which Brep.agda does not encode (its inverse laws are not
--     encoded either). No functoriality of Λ is assumed beyond `ΛE`
--                                                                (Brep)
--   * Λc is an iso whenever c is                                 (lam-iso)
--   * together: Λ of a lax-cone map with iso components is an iso
--                                                                (lam-inv-sound)
--
-- Scope and honesty notes.
--   * 1-categorical: cells between cells are a setoid, so the higher
--     components of a cell of lax cones (its naturality cells, which
--     in the (∞,ω) setting must be invertible too) are equations here
--     and invertible for free. The (∞,ω) form of step (2), that a cell
--     of Fun^lax is invertible iff every component, naturality cells
--     included, is invertible, is the verified answer
--     notes/conjectures/answered/lax-functor-invertibility-2026-12-14.md
--     (Q1), cited in spec §3.3, not formalised. In the kernel the body
--     of Λ on cells lists all these components, so (LAM-inv)'s premise
--     asks for all of them.
--   * Step (3), and the link between this semantics and the binder
--     syntax of CaTTExp.Binder.LamInvMark (an interpretation of the
--     kernel's terms), are not formalised.
--   * `Brep` is an interface: nothing here constructs a BREP object.
--   * No postulates; no function extensionality (equality of cone
--     maps is componentwise by definition of the setoid).
------------------------------------------------------------------------
open import CaTTExp.Prelude

module CaTTExp.Binder.LamInvSound where

------------------------------------------------------------------------
-- Categories with hom-setoids, isos, functors.

record Cat : Set₁ where
  infixr 9 _∘_
  infix  4 _≈_
  field
    Ob    : Set
    Hom   : Ob → Ob → Set
    _≈_   : ∀ {a b} → Hom a b → Hom a b → Set
    id    : ∀ {a} → Hom a a
    _∘_   : ∀ {a b c} → Hom b c → Hom a b → Hom a c
    ≈-refl  : ∀ {a b} {f : Hom a b} → f ≈ f
    ≈-sym   : ∀ {a b} {f g : Hom a b} → f ≈ g → g ≈ f
    ≈-trans : ∀ {a b} {f g h : Hom a b} → f ≈ g → g ≈ h → f ≈ h
    ∘-cong  : ∀ {a b c} {f f′ : Hom b c} {g g′ : Hom a b} → f ≈ f′ → g ≈ g′ → f ∘ g ≈ f′ ∘ g′
    assoc   : ∀ {a b c d} (f : Hom c d) (g : Hom b c) (h : Hom a b) → (f ∘ g) ∘ h ≈ f ∘ (g ∘ h)
    idl     : ∀ {a b} (f : Hom a b) → id ∘ f ≈ f
    idr     : ∀ {a b} (f : Hom a b) → f ∘ id ≈ f

  record Iso {a b} (f : Hom a b) : Set where
    field
      inv  : Hom b a
      linv : inv ∘ f ≈ id
      rinv : f ∘ inv ≈ id

  -- Reasoning helpers.
  _⟩≈⟨_ : ∀ {a b} {f g h : Hom a b} → f ≈ g → g ≈ h → f ≈ h
  _⟩≈⟨_ = ≈-trans
  infixr 2 _⟩≈⟨_

  ∘l : ∀ {a b c} {f f′ : Hom b c} (g : Hom a b) → f ≈ f′ → f ∘ g ≈ f′ ∘ g
  ∘l g p = ∘-cong p ≈-refl

  ∘r : ∀ {a b c} (f : Hom b c) {g g′ : Hom a b} → g ≈ g′ → f ∘ g ≈ f ∘ g′
  ∘r f p = ∘-cong ≈-refl p

  -- f ∘ (g ∘ h) with g ∘ h ≈ id.
  cancelʳ : ∀ {a b c} (f : Hom a c) {g : Hom b a} {h : Hom a b} → g ∘ h ≈ id → (f ∘ g) ∘ h ≈ f
  cancelʳ f {g} {h} p = assoc f g h ⟩≈⟨ ∘r f p ⟩≈⟨ idr f

  cancelˡ : ∀ {a b c} {g : Hom c b} {h : Hom b c} (f : Hom a b) → g ∘ h ≈ id → g ∘ (h ∘ f) ≈ f
  cancelˡ {g = g} {h} f p = ≈-sym (assoc g h f) ⟩≈⟨ ∘l f p ⟩≈⟨ idl f

  iso-resp : ∀ {a b} {f g : Hom a b} → f ≈ g → Iso f → Iso g
  iso-resp p i = record
    { inv  = Iso.inv i
    ; linv = ∘r (Iso.inv i) (≈-sym p) ⟩≈⟨ Iso.linv i
    ; rinv = ∘l (Iso.inv i) (≈-sym p) ⟩≈⟨ Iso.rinv i }

  iso-∘ : ∀ {a b c} {f : Hom b c} {g : Hom a b} → Iso f → Iso g → Iso (f ∘ g)
  iso-∘ {f = f} {g} i j = record
    { inv  = Iso.inv j ∘ Iso.inv i
    ; linv = assoc (Iso.inv j) (Iso.inv i) (f ∘ g)
             ⟩≈⟨ ∘r (Iso.inv j) (≈-sym (assoc (Iso.inv i) f g) ⟩≈⟨ ∘l g (Iso.linv i) ⟩≈⟨ idl g)
             ⟩≈⟨ Iso.linv j
    ; rinv = assoc f g (Iso.inv j ∘ Iso.inv i)
             ⟩≈⟨ ∘r f (≈-sym (assoc g (Iso.inv j) (Iso.inv i)) ⟩≈⟨ ∘l (Iso.inv i) (Iso.rinv j) ⟩≈⟨ idl (Iso.inv i))
             ⟩≈⟨ Iso.rinv i }

  iso-inv : ∀ {a b} {f : Hom a b} (i : Iso f) → Iso (Iso.inv i)
  iso-inv {f = f} i = record { inv = f ; linv = Iso.rinv i ; rinv = Iso.linv i }

open Cat using (Ob; Hom; Iso)

record Functor (C D : Cat) : Set where
  private
    module C = Cat C
    module D = Cat D
  field
    F₀     : C.Ob → D.Ob
    F₁     : ∀ {a b} → C.Hom a b → D.Hom (F₀ a) (F₀ b)
    F-cong : ∀ {a b} {f g : C.Hom a b} → f C.≈ g → F₁ f D.≈ F₁ g
    F-id   : ∀ {a} → F₁ (C.id {a}) D.≈ D.id
    F-∘    : ∀ {a b c} (f : C.Hom b c) (g : C.Hom a b) → F₁ (f C.∘ g) D.≈ F₁ f D.∘ F₁ g

------------------------------------------------------------------------
-- Step (2): lax limits of categories.

module LaxLimit
  (I : Set) (C : I → Cat)
  (Ed : Set) (s t : Ed → I)
  (F : (e : Ed) → Functor (C (s e)) (C (t e)))
  where

  private
    module Ci (i : I) = Cat (C i)
    module Fe (e : Ed) = Functor (F e)

  -- A lax cone: a family of objects with comparison maps along edges.
  record LOb : Set where
    field
      u : (i : I) → Ob (C i)
      γ : (e : Ed) → Hom (C (t e)) (Fe.F₀ e (u (s e))) (u (t e))
  open LOb

  record LHom (x y : LOb) : Set where
    field
      α   : (i : I) → Hom (C i) (u x i) (u y i)
      nat : (e : Ed) → Ci._≈_ (t e) (Ci._∘_ (t e) (γ y e) (Fe.F₁ e (α (s e))))
                                    (Ci._∘_ (t e) (α (t e)) (γ x e))
  open LHom

  LaxLim : Cat
  LaxLim = record
    { Ob    = LOb
    ; Hom   = LHom
    ; _≈_   = λ f g → (i : I) → Ci._≈_ i (α f i) (α g i)
    ; id    = λ {x} → record { α = λ i → Ci.id i ; nat = idNat {x} }
    ; _∘_   = compH
    ; ≈-refl  = λ i → Ci.≈-refl i
    ; ≈-sym   = λ p i → Ci.≈-sym i (p i)
    ; ≈-trans = λ p q i → Ci.≈-trans i (p i) (q i)
    ; ∘-cong  = λ p q i → Ci.∘-cong i (p i) (q i)
    ; assoc   = λ f g h i → Ci.assoc i (α f i) (α g i) (α h i)
    ; idl     = λ f i → Ci.idl i (α f i)
    ; idr     = λ f i → Ci.idr i (α f i)
    }
    where
    idNat : ∀ {x} (e : Ed) → _
    idNat {x} e =
      let open Cat (C (t e)) in
      ∘r (γ x e) (Fe.F-id e) ⟩≈⟨ idr (γ x e) ⟩≈⟨ ≈-sym (idl (γ x e))

    compH : ∀ {x y z} → LHom y z → LHom x y → LHom x z
    compH {x} {y} {z} f g = record
      { α   = λ i → Ci._∘_ i (α f i) (α g i)
      ; nat = λ e →
          let open Cat (C (t e)) in
          ∘r (γ z e) (Fe.F-∘ e (α f (s e)) (α g (s e)))
          ⟩≈⟨ ≈-sym (assoc (γ z e) (Fe.F₁ e (α f (s e))) (Fe.F₁ e (α g (s e))))
          ⟩≈⟨ ∘l (Fe.F₁ e (α g (s e))) (nat f e)
          ⟩≈⟨ assoc (α f (t e)) (γ y e) (Fe.F₁ e (α g (s e)))
          ⟩≈⟨ ∘r (α f (t e)) (nat g e)
          ⟩≈⟨ ≈-sym (assoc (α f (t e)) (α g (t e)) (γ x e)) }

  -- A map of lax cones whose components are all isos is an iso.
  lim-iso : ∀ {x y} (f : LHom x y) → ((i : I) → Iso (C i) (α f i)) → Iso LaxLim f
  lim-iso {x} {y} f isos = record
    { inv  = record { α = λ i → Iso.inv (isos i) ; nat = invNat }
    ; linv = λ i → Iso.linv (isos i)
    ; rinv = λ i → Iso.rinv (isos i) }
    where
    -- γ_x ∘ F(α_s⁻¹) ≈ α_t⁻¹ ∘ γ_y, from α's square γ_y ∘ F α_s ≈ α_t ∘ γ_x.
    invNat : (e : Ed) → _
    invNat e =
      let open Cat (C (t e))
          a⁻ = Iso.inv (isos (t e))
          b  = α f (s e)
          b⁻ = Iso.inv (isos (s e))
          Fb  = Fe.F₁ e b
          Fb⁻ = Fe.F₁ e b⁻
          -- F b ∘ F b⁻ ≈ id
          FbFb⁻ : Fb ∘ Fb⁻ ≈ id
          FbFb⁻ = ≈-sym (Fe.F-∘ e b b⁻) ⟩≈⟨ Fe.F-cong e (Iso.rinv (isos (s e))) ⟩≈⟨ Fe.F-id e
      in
      ≈-sym (cancelˡ (γ x e ∘ Fb⁻) (Iso.linv (isos (t e))))
      ⟩≈⟨ ∘r a⁻ ( ≈-sym (assoc (α f (t e)) (γ x e) Fb⁻)
                ⟩≈⟨ ∘l Fb⁻ (≈-sym (nat f e))
                ⟩≈⟨ cancelʳ (γ y e) FbFb⁻ )

------------------------------------------------------------------------
-- Step (1), consequence: if Λ on cells inverts E on cells (assumed,
-- from BREP's universal property), Λ sends isos to isos.

record Brep (K Cone : Cat) : Set where
  private
    module K = Cat K
    module Q = Cat Cone
  field
    E    : Functor K Cone
  open Functor E public
  field
    Λ₀   : Q.Ob → K.Ob
    β₀   : ∀ u → Q.Hom (F₀ (Λ₀ u)) u
    β₀-iso : ∀ u → Q.Iso (β₀ u)
    -- Λ on cells.
    Λ₁   : ∀ {u v} → Q.Hom u v → K.Hom (Λ₀ u) (Λ₀ v)
    Λ-cong : ∀ {u v} {c c′ : Q.Hom u v} → c Q.≈ c′ → Λ₁ c K.≈ Λ₁ c′
    -- β on cells: the cylinder of the body along β.
    β₁   : ∀ {u v} (c : Q.Hom u v) → β₀ v Q.∘ F₁ (Λ₁ c) Q.≈ c Q.∘ β₀ u
    -- Λ inverts E on cells (up to the β cells): with β₁, E is full
    -- and faithful onto Λ's image (see the header; not BREP's
    -- syntactic η on cells).
    ΛE   : ∀ {u v} (f : K.Hom (Λ₀ u) (Λ₀ v)) →
           Λ₁ (β₀ v Q.∘ (F₁ f Q.∘ Q.Iso.inv (β₀-iso u))) K.≈ f

module _ {K Cone : Cat} (B : Brep K Cone) where
  private
    module K = Cat K
    module Q = Cat Cone
  open Brep B

  private
    b⁻ : ∀ u → Q.Hom u (F₀ (Λ₀ u))
    b⁻ u = Q.Iso.inv (β₀-iso u)

  -- E is faithful on maps between objects of the form Λ₀ u.
  faithful : ∀ {u v} {f f′ : K.Hom (Λ₀ u) (Λ₀ v)} → F₁ f Q.≈ F₁ f′ → f K.≈ f′
  faithful {u} {v} {f} {f′} p =
    K.≈-sym (ΛE f) K.⟩≈⟨ Λ-cong (Q.∘r (β₀ v) (Q.∘l (b⁻ u) p)) K.⟩≈⟨ ΛE f′

  -- E(Λc) ≈ β_v⁻¹ ∘ c ∘ β_u.
  EΛ : ∀ {u v} (c : Q.Hom u v) → F₁ (Λ₁ c) Q.≈ b⁻ v Q.∘ (c Q.∘ β₀ u)
  EΛ {u} {v} c =
    Q.≈-sym (Q.cancelˡ (F₁ (Λ₁ c)) (Q.Iso.linv (β₀-iso v)))
    Q.⟩≈⟨ Q.∘r (b⁻ v) (β₁ c)

  -- Λ on cells preserves isos.
  lam-iso : ∀ {u v} {c : Q.Hom u v} → Q.Iso c → K.Iso (Λ₁ c)
  lam-iso {u} {v} {c} ic = record
    { inv  = Λ₁ c⁻
    ; linv = faithful (side c⁻ c (Q.Iso.linv ic))
    ; rinv = faithful (side c c⁻ (Q.Iso.rinv ic)) }
    where
    c⁻ = Q.Iso.inv ic
    -- E(Λd ∘ Λe) ≈ E id whenever d ∘ e ≈ id.
    side : ∀ {x y} (d : Q.Hom y x) (e : Q.Hom x y) → d Q.∘ e Q.≈ Q.id →
           F₁ (Λ₁ d K.∘ Λ₁ e) Q.≈ F₁ K.id
    side {x} {y} d e p =
      F-∘ (Λ₁ d) (Λ₁ e)
      Q.⟩≈⟨ Q.∘-cong (EΛ d) (EΛ e)
      Q.⟩≈⟨ Q.assoc (b⁻ x) (d Q.∘ β₀ y) (b⁻ y Q.∘ (e Q.∘ β₀ x))
      Q.⟩≈⟨ Q.∘r (b⁻ x) ( Q.assoc d (β₀ y) (b⁻ y Q.∘ (e Q.∘ β₀ x))
                        Q.⟩≈⟨ Q.∘r d (Q.cancelˡ (e Q.∘ β₀ x) (Q.Iso.rinv (β₀-iso y)))
                        Q.⟩≈⟨ Q.≈-sym (Q.assoc d e (β₀ x))
                        Q.⟩≈⟨ Q.∘l (β₀ x) p
                        Q.⟩≈⟨ Q.idl (β₀ x) )
      Q.⟩≈⟨ Q.Iso.linv (β₀-iso x)
      Q.⟩≈⟨ Q.≈-sym F-id

------------------------------------------------------------------------
-- (LAM-inv): Λ on a cell of lax cones whose components are all isos is
-- an iso.

module _ (I : Set) (C : I → Cat) (Ed : Set) (s t : Ed → I)
         (F : (e : Ed) → Functor (C (s e)) (C (t e))) where
  open LaxLimit I C Ed s t F

  lam-inv-sound : ∀ {K} (B : Brep K LaxLim) {x y} (c : LHom x y) →
                  ((i : I) → Iso (C i) (LHom.α c i)) → Iso K (Brep.Λ₁ B c)
  lam-inv-sound B c isos = lam-iso B (lim-iso c isos)
