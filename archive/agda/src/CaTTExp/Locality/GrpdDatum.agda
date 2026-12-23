------------------------------------------------------------------------
-- (OBJ-k) from the retract datum over the core (notes/grpd-datum.md §3;
-- ledger S78(b)).
--
-- Setting (1-truncated).  One hom H = 𝒦(W, C) at one level, read as a category up to
-- a relation ≈ ("an invertible cell one level up exists"), as in
-- CaTTExp.Locality.TruncDefined.  IsInv f is a two-sided inverse up to
-- ≈ (bi-invertibility, the Inv scheme's level-0 data).
--
-- The datum (the definition of `grpd_k`, note §1), restricted to H:
--   * the core Core(H): same objects, morphisms the pairs (f, IsInv f);
--     ι forgets the proof.  "A cell of 𝒦(W, Sub(L; π)) above level n is
--     inv" (SUB-tail) is, in this shadow, the second component: a
--     morphism of the core is invertible after ι.  This is the only
--     source of invertibility below.
--   * s : H → Core(H) on objects and morphisms (postcomposition with
--     s_C).  No functoriality is needed.
--   * ε a : ι (s a) → a, invertible (ε_C inv, whiskered by a point:
--     (INV-fac)), and natural up to ≈:
--        nat θ : ε a · θ ≈ ι (s θ) · ε b
--     (the Gray cell θ ⊗ ε_C, invertible by (INV-fac), read one level
--     down as ≈).  That the Gray cell has this boundary is Lemma B of
--     the note at j = 1; it is a HYPOTHESIS here.
--
-- PROVED:
--   * Lemma C (conjugation): P · X · P′ ≈ B with P, P′, B invertible
--     gives X invertible (note §3.1), with the explicit inverse
--     P′⁻¹-free form X⁻¹ := P′ · B⁻¹ · P.
--   * obj-k: every morphism of H is invertible (note §3.3 at j = 1:
--     P := ε a, P′ := id, B := ι (s θ) · ε b).
-- NOT shadowed: whisker reflection (Lemma WR, needs whiskers at lower
-- dimensions) and the higher levels j ≥ 2; the level-1 derivation is
-- also checked as kernel terms in checker/vignettes/24-grpd-datum.ktt.
--
-- NON-VACUITY: a model of the datum (ℤ/2 on one object, s the identity
-- into its core), and a category with no datum (the walking arrow
-- 0 → 1), so the datum is a real condition.
-- No postulates.
------------------------------------------------------------------------
module CaTTExp.Locality.GrpdDatum where

open import CaTTExp.Prelude

record Cat : Set₁ where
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
    idr  : ∀ {a b} (p : Hom a b) → p · id ≈ p

module Theory (H : Cat) where
  open Cat H

  IsInv : ∀ {a b} → Hom a b → Set
  IsInv {a} {b} f = Σ (Hom b a) (λ g → (g · f ≈ id) × (f · g ≈ id))

  private
    infixr 1 _■_
    _■_ : ∀ {a b} {p q r : Hom a b} → p ≈ q → q ≈ r → p ≈ r
    _■_ = ≈-trans

    ⟨_⟩· : ∀ {a b c} {p p′ : Hom a b} {q : Hom b c} → p ≈ p′ → p · q ≈ p′ · q
    ⟨ e ⟩· = ·-cong e ≈-refl

    ·⟨_⟩ : ∀ {a b c} {p : Hom a b} {q q′ : Hom b c} → q ≈ q′ → p · q ≈ p · q′
    ·⟨ e ⟩ = ·-cong ≈-refl e

  -- invertibility is invariant under ≈
  inv-resp : ∀ {a b} {f g : Hom a b} → f ≈ g → IsInv f → IsInv g
  inv-resp e (h , l , r) = h , (·⟨ ≈-sym e ⟩ ■ l) , (⟨ ≈-sym e ⟩· ■ r)

  -- invertible morphisms compose
  inv-comp : ∀ {a b c} {f : Hom a b} {g : Hom b c} → IsInv f → IsInv g → IsInv (f · g)
  inv-comp {f = f} {g} (f⁻ , fl , fr) (g⁻ , gl , gr) = (g⁻ · f⁻) , l , r
    where
      l : (g⁻ · f⁻) · (f · g) ≈ id
      l = assoc g⁻ f⁻ (f · g)
        ■ ·⟨ ≈-sym (assoc f⁻ f g) ⟩
        ■ ·⟨ ⟨ fl ⟩· ⟩
        ■ ·⟨ idl g ⟩
        ■ gl
      r : (f · g) · (g⁻ · f⁻) ≈ id
      r = assoc f g (g⁻ · f⁻)
        ■ ·⟨ ≈-sym (assoc g g⁻ f⁻) ⟩
        ■ ·⟨ ⟨ gr ⟩· ⟩
        ■ ·⟨ idl f⁻ ⟩
        ■ fr

  -- the inverse of an invertible morphism is invertible
  inv-inv : ∀ {a b} {f : Hom a b} (i : IsInv f) → IsInv (fst i)
  inv-inv {f = f} (g , l , r) = f , r , l

  ----------------------------------------------------------------------
  -- Lemma C (conjugation), note §3.1, one level down.

  module _ {p a b q} (P : Hom p a) (X : Hom a b) (P′ : Hom b q) (B : Hom p q)
           (N : (P · X) · P′ ≈ B) (iP : IsInv P) (iP′ : IsInv P′) (iB : IsInv B) where

    private
      P⁻  = fst iP
      P′⁻ = fst iP′

    -- X is P⁻¹ · B · P′⁻¹ up to ≈
    conj : X ≈ (P⁻ · B) · P′⁻
    conj = ≈-sym (idr X)
         ■ ·⟨ ≈-sym (snd (snd iP′)) ⟩
         ■ ≈-sym (idl (X · (P′ · P′⁻)))
         ■ ⟨ ≈-sym (fst (snd iP)) ⟩·
         ■ assoc P⁻ P (X · (P′ · P′⁻))
         ■ ·⟨ ≈-sym (assoc P X (P′ · P′⁻)) ⟩
         ■ ·⟨ ≈-sym (assoc (P · X) P′ P′⁻) ⟩
         ■ ·⟨ ⟨ N ⟩· ⟩
         ■ ≈-sym (assoc P⁻ B P′⁻)

    lemmaC : IsInv X
    lemmaC = inv-resp (≈-sym conj) (inv-comp (inv-comp (inv-inv iP) iB) (inv-inv iP′))

  ----------------------------------------------------------------------
  -- The core and the retract datum.

  CoreHom : Ob → Ob → Set
  CoreHom x y = Σ (Hom x y) IsInv

  ι : ∀ {x y} → CoreHom x y → Hom x y
  ι = fst

  -- (SUB-tail) in this shadow: a morphism of the core is invertible
  -- after ι
  sub-tail : ∀ {x y} (c : CoreHom x y) → IsInv (ι c)
  sub-tail = snd

  record Datum : Set where
    field
      s₀    : Ob → Ob
      s₁    : ∀ {a b} → Hom a b → CoreHom (s₀ a) (s₀ b)
      ε     : ∀ a → Hom (s₀ a) a
      ε-inv : ∀ a → IsInv (ε a)
      nat   : ∀ {a b} (θ : Hom a b) → ε a · θ ≈ ι (s₁ θ) · ε b

  -- (OBJ-k) from the datum: every morphism is invertible
  obj-k : Datum → ∀ {a b} (θ : Hom a b) → IsInv θ
  obj-k D {a} {b} θ =
    lemmaC (ε a) θ id (ι (s₁ θ) · ε b)
           (idr (ε a · θ) ■ nat θ)
           (ε-inv a) (id , idl id , idl id)
           (inv-comp (sub-tail (s₁ θ)) (ε-inv b))
    where open Datum D

  -- conversely, a category in which every morphism is invertible has
  -- the datum (s the identity into its core): the datum holds exactly
  -- for groupoids-up-to-≈ (note §5, one level down)
  datum-of-grpd : (∀ {a b} (f : Hom a b) → IsInv f) → Datum
  datum-of-grpd all = record
    { s₀ = λ a → a ; s₁ = λ f → f , all f ; ε = λ a → id
    ; ε-inv = λ a → id , idl id , idl id
    ; nat = λ θ → idl θ ■ ≈-sym (idr θ) }

------------------------------------------------------------------------
-- Non-vacuity

data One : Set where
  ⋆ : One

xor : Bool → Bool → Bool
xor false b = b
xor true  b = not b

xor-assoc : ∀ a b c → xor (xor a b) c ≡ xor a (xor b c)
xor-assoc false b c = refl
xor-assoc true false c = refl
xor-assoc true true false = refl
xor-assoc true true true = refl

xor-false : ∀ a → xor a false ≡ a
xor-false false = refl
xor-false true  = refl

xor-self : ∀ a → xor a a ≡ false
xor-self false = refl
xor-self true  = refl

-- (1) ℤ/2 on one object: a groupoid, so it has the datum
Z2 : Cat
Z2 = record
  { Ob = One ; Hom = λ _ _ → Bool ; _≈_ = _≡_
  ; ≈-refl = refl ; ≈-sym = sym ; ≈-trans = trans
  ; _·_ = xor ; ·-cong = cong₂ xor ; id = false
  ; assoc = xor-assoc ; idl = λ _ → refl ; idr = xor-false }

Z2-datum : Theory.Datum Z2
Z2-datum = Theory.datum-of-grpd Z2 (λ f → f , xor-self f , xor-self f)

-- (2) the walking arrow 0 → 1 has no datum: the datum is a condition
data Two : Set where
  o i : Two

data Le : Two → Two → Set where
  refl-o : Le o o
  refl-i : Le i i
  o≤i    : Le o i

le-comp : ∀ {a b c} → Le a b → Le b c → Le a c
le-comp refl-o q = q
le-comp refl-i q = q
le-comp o≤i refl-i = o≤i

le-refl : ∀ {a} → Le a a
le-refl {o} = refl-o
le-refl {i} = refl-i

-- thin: any two parallel arrows are related
data Rel {a b : Two} (p q : Le a b) : Set where
  rel : Rel p q

Arrow : Cat
Arrow = record
  { Ob = Two ; Hom = Le ; _≈_ = Rel
  ; ≈-refl = rel ; ≈-sym = λ _ → rel ; ≈-trans = λ _ _ → rel
  ; _·_ = le-comp ; ·-cong = λ _ _ → rel ; id = le-refl
  ; assoc = λ _ _ _ → rel ; idl = λ _ → rel ; idr = λ _ → rel }

no-back : ¬ (Le i o)
no-back ()

Arrow-no-datum : ¬ (Theory.Datum Arrow)
Arrow-no-datum D = no-back (fst (Theory.obj-k Arrow D o≤i))
