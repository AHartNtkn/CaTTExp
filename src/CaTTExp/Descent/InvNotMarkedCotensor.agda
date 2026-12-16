------------------------------------------------------------------------
-- Ledger S64(c′) (notes/full-subobjects.md §1).  The full sub-object
-- Inv(Y) of the lax arrow object [D¹, Y] on the invertible arrows is
-- not a marked (partially lax) cotensor [A, Y]^m, for ANY marked shape
-- A.  Every kernel limit of a diagram all of whose vertices are Y (with
-- the maps natural in Y) is such a cotensor, so none of them is Inv(Y).
--
-- The obstruction is a count.  Let 𝟚 be the walking 2-cell
-- (f ⇒ g : 0 → 1) and D¹ the walking arrow.
--
--   * Inv(𝟚)(1₀, 1₁) has three 1-cells: the squares (u, ū) = (f, f),
--     (g, g), (f, g).  Inv(D¹) has two objects, 1₀ and 1₁.
--   * For every marked A, the 1-cells of [A, 𝟚]^m from Δ0 to Δ1 are
--     in injective correspondence with the objects of [A, D¹]^m
--     (`bridge`): both are the monotone maps from A's objects, ordered
--     by its arrows, to a two-element chain, with marked arrows forcing
--     equality.
--
-- An iso Inv(Y) ≅ [A, Y]^m natural in Y restricts (along the two points
-- 0, 1 : ⊤ → 𝟚, which send the unique object of Inv(⊤) = [A, ⊤]^m to
-- 1₀, 1₁ and to Δ0, Δ1) to a bijection Inv(𝟚)(1₀,1₁) ≅ [A,𝟚]^m(Δ0,Δ1)
-- of 1-cells, and at Y = D¹ to a bijection of objects.  Hence injections
-- 3 ↪ 2: `no-marked-cotensor`.  Only the injective halves are assumed.
--
-- What is formalised and what is on paper.  A is given by its marked
-- underlying graph (objects, arrows, a predicate "marked" on arrows).
-- Higher cells of A carry no information here: D¹ and 𝟚 have at most
-- one cell between parallel cells in every dimension ≥ 2 (and D¹ also in
-- dimension 1), so a strict functor out of an ω-category A into either,
-- and a lax transformation between functors into 𝟚, is determined by,
-- and exists for exactly, the graph data below (paper step, §1.2 of the
-- note).  Composition in A is likewise irrelevant: the targets are
-- locally posetal, so every functoriality and naturality law for
-- composites holds automatically.  The marking clause is the kernel's
-- (chapter 6): a marked arrow goes to an invertible arrow, and the cone
-- cell over it is invertible, which in a locally posetal antisymmetric
-- target is an equality.  Equalities on objects and cells (the `≈`
-- relations) compare object data only; this is faithful because the
-- remaining data are propositions (`H1-prop`, `Le-irr`).
--
-- `hyp1-alone`, `hyp2-alone` show that each hypothesis of the theorem
-- is satisfiable on its own (by A = the arrow, and A = the point), so
-- the contradiction comes from asking for both.
--
-- Orientation as in FullSubInvArrows: the cell of a lax transformation
-- c : F ⇒ G at α : a → b is G α ∘ c_a ⇒ c_b ∘ F α, and a square of
-- [D¹, Y] from ζ₁ to ζ₂ is (u, ū, Σ : ζ₂ ∘ u ⇒ ū ∘ ζ₁).  The opposite
-- convention reverses the chain order, which changes no count.
-- No postulates.
------------------------------------------------------------------------
module CaTTExp.Descent.InvNotMarkedCotensor where

open import CaTTExp.Prelude
open import CaTTExp.Descent.DJCocartLaxSlice using (PosCat)
open import CaTTExp.Descent.FullSubInvArrows
  using (O; o0; o1; H; i0; i1; f; g; _∙_; Le; rfl; fg; Le-irr; Wk)

------------------------------------------------------------------------
-- Marked shapes and generic constructions.

record MGraph : Set₁ where
  field
    Ob   : Set
    Hom  : Ob → Ob → Set
    mark : ∀ {a b} → Hom a b → Set

module Iso (Y : PosCat) where
  open PosCat Y
  IsIso : ∀ {x y} → Hom x y → Set
  IsIso {x} {y} h = Σ (Hom y x) (λ k → (k ∘ h ≡ id) × (h ∘ k ≡ id))

-- Objects and 1-cells of the marked cotensor [A, Y]^m.
module Cot (A : MGraph) (Y : PosCat) where
  private module A = MGraph A
  open PosCat Y
  open Iso Y

  record MFun : Set where
    field
      ob     : A.Ob → Ob
      ar     : ∀ {a b} → A.Hom a b → Hom (ob a) (ob b)
      ar-inv : ∀ {a b} (α : A.Hom a b) → A.mark α → IsIso (ar α)
  open MFun

  record MTr (F G : MFun) : Set where
    field
      c       : ∀ a → Hom (ob F a) (ob G a)
      nat     : ∀ {a b} (α : A.Hom a b) → le (ar G α ∘ c a) (c b ∘ ar F α)
      nat-inv : ∀ {a b} (α : A.Hom a b) → A.mark α
              → ar G α ∘ c a ≡ c b ∘ ar F α

  -- The constant functor at an object.
  Δ : Ob → MFun
  Δ x = record { ob = λ _ → x ; ar = λ _ → id
               ; ar-inv = λ _ _ → id , idl id , idl id }

-- Objects and 1-cells of Inv(Y) ⊂ [D¹, Y] (full: any lax square).
module InvOf (Y : PosCat) where
  open PosCat Y
  open Iso Y

  record InvOb : Set where
    field
      x y : Ob
      h   : Hom x y
      inv : IsIso h
  open InvOb public

  record ISq (P Q : InvOb) : Set where
    field
      u  : Hom (x P) (x Q)
      ū  : Hom (y P) (y Q)
      Σc : le (h Q ∘ u) (ū ∘ h P)
  open ISq public

  idOb : Ob → InvOb
  idOb z = record { x = z ; y = z ; h = id ; inv = id , idl id , idl id }

------------------------------------------------------------------------
-- The walking arrow D¹ as a locally discrete PosCat.

data H1 : O → O → Set where
  j0 : H1 o0 o0
  j1 : H1 o1 o1
  e  : H1 o0 o1

idH1 : ∀ {x} → H1 x x
idH1 {o0} = j0
idH1 {o1} = j1

_⊙_ : ∀ {x y z} → H1 y z → H1 x y → H1 x z
j0 ⊙ k = k
j1 ⊙ k = k
e ⊙ j0 = e

H1-prop : ∀ {x y} (p q : H1 x y) → p ≡ q
H1-prop j0 j0 = refl
H1-prop j1 j1 = refl
H1-prop e  e  = refl

D1 : PosCat
D1 = record
  { Ob = O ; Hom = H1 ; id = idH1 ; _∘_ = _⊙_
  ; idl = λ p → H1-prop _ p ; idr = λ p → H1-prop _ p
  ; assoc = λ _ _ _ → H1-prop _ _
  ; le = _≡_ ; le-irr = irr ; le-refl = refl ; le-tr = trans
  ; le-anti = λ p _ → p ; whiskˡ = λ h p → cong (h ⊙_) p
  ; whiskʳ = λ h p → cong (_⊙ h) p }
  where
    irr : ∀ {x y} {p q : H1 x y} (r s : p ≡ q) → r ≡ s
    irr refl refl = refl

-- In D¹ an invertible arrow is an identity: its ends agree.
iso-diag : ∀ {x y} {p : H1 x y} → Iso.IsIso D1 p → x ≡ y
iso-diag {o0} {o0} _ = refl
iso-diag {o1} {o1} _ = refl
iso-diag {o0} {o1} (() , _)

-- Conversely an endo-arrow of D¹ is invertible.
iso-of : ∀ {x y} (p : H1 x y) → x ≡ y → Iso.IsIso D1 p
iso-of j0 _ = j0 , refl , refl
iso-of j1 _ = j1 , refl , refl
iso-of e  ()

------------------------------------------------------------------------
-- The relations compared (object data only; see header).

module Rel (A : MGraph) where
  module CW = Cot A Wk
  module CD = Cot A D1
  module IW = InvOf Wk
  module ID = InvOf D1

  Δ0 Δ1 : CW.MFun
  Δ0 = CW.Δ o0
  Δ1 = CW.Δ o1

  Tr : Set
  Tr = CW.MTr Δ0 Δ1

  _≈Tr_ : Tr → Tr → Set
  t ≈Tr t′ = ∀ a → CW.MTr.c t a ≡ CW.MTr.c t′ a

  _≈Fun_ : CD.MFun → CD.MFun → Set
  F ≈Fun G = ∀ a → CD.MFun.ob F a ≡ CD.MFun.ob G a

  Sq : Set
  Sq = IW.ISq (IW.idOb o0) (IW.idOb o1)

  _≈Sq_ : Sq → Sq → Set
  s ≈Sq s′ = (IW.u s ≡ IW.u s′) × (IW.ū s ≡ IW.ū s′)

  _≈Inv_ : ID.InvOb → ID.InvOb → Set
  P ≈Inv Q = (ID.x P ≡ ID.x Q) × (ID.y P ≡ ID.y Q)

-- An injection relative to two relations.
record Inj {X Z : Set} (_≈X_ : X → X → Set) (_≈Z_ : Z → Z → Set) : Set where
  field
    to      : X → Z
    reflect : ∀ {x x′} → to x ≈Z to x′ → x ≈X x′

------------------------------------------------------------------------
-- The bridge: 1-cells Δ0 ⇒ Δ1 of [A, 𝟚]^m inject into objects of
-- [A, D¹]^m (in fact they correspond bijectively; injectivity is what
-- the count needs).

code : H o0 o1 → O
code f = o0
code g = o1

code-inj : ∀ {h k} → code h ≡ code k → h ≡ k
code-inj {f} {f} _ = refl
code-inj {g} {g} _ = refl
code-inj {f} {g} ()
code-inj {g} {f} ()

fix0 : (h : H o0 o1) → h ∙ i0 ≡ h
fix0 f = refl
fix0 g = refl

le→H1 : ∀ {h k : H o0 o1} → Le h k → H1 (code h) (code k)
le→H1 {f} rfl = j0
le→H1 {g} rfl = j1
le→H1 fg = e

module Bridge (A : MGraph) where
  open Rel A
  private module A = MGraph A

  -- the naturality cell at α, read in Wk, is c_a ≤ c_b
  monotone : (t : Tr) → ∀ {a b} (α : A.Hom a b)
           → Le (CW.MTr.c t a) (CW.MTr.c t b)
  monotone t {a} {b} α =
    subst (λ z → Le (CW.MTr.c t a) z) (fix0 (CW.MTr.c t b)) (CW.MTr.nat t α)

  marked-eq : (t : Tr) → ∀ {a b} (α : A.Hom a b) → A.mark α
            → CW.MTr.c t a ≡ CW.MTr.c t b
  marked-eq t {a} {b} α m = trans (CW.MTr.nat-inv t α m) (fix0 (CW.MTr.c t b))

  toFun : Tr → CD.MFun
  toFun t = record
    { ob = λ a → code (CW.MTr.c t a)
    ; ar = λ α → le→H1 (monotone t α)
    ; ar-inv = λ α m → iso-of _ (cong code (marked-eq t α m)) }

  bridge : Inj _≈Tr_ _≈Fun_
  bridge = record { to = toFun ; reflect = λ p a → code-inj (p a) }

------------------------------------------------------------------------
-- The two counts on the Inv side.

module Counts (A : MGraph) where
  open Rel A

  sff sgg sfg : Sq
  sff = record { u = f ; ū = f ; Σc = rfl }
  sgg = record { u = g ; ū = g ; Σc = rfl }
  sfg = record { u = f ; ū = g ; Σc = fg }

  -- three pairwise distinct 1-cells of Inv(𝟚) from 1₀ to 1₁
  d1 : ¬ (sff ≈Sq sgg)
  d1 (() , _)
  d2 : ¬ (sff ≈Sq sfg)
  d2 (_ , ())
  d3 : ¬ (sgg ≈Sq sfg)
  d3 (() , _)

  -- objects of Inv(D¹) are classified by one bit (their source)
  classify : ∀ (P Q : ID.InvOb) → ID.x P ≡ ID.x Q → P ≈Inv Q
  classify P Q p =
    p , trans (sym (iso-diag (ID.inv P))) (trans p (iso-diag (ID.inv Q)))

------------------------------------------------------------------------
-- The theorem.

data Coll (a b c : O) : Set where
  ab : a ≡ b → Coll a b c
  ac : a ≡ c → Coll a b c
  bc : b ≡ c → Coll a b c

pigeon : (a b c : O) → Coll a b c
pigeon o0 o0 _  = ab refl
pigeon o1 o1 _  = ab refl
pigeon o0 o1 o0 = ac refl
pigeon o0 o1 o1 = bc refl
pigeon o1 o0 o0 = bc refl
pigeon o1 o0 o1 = ac refl

module _ (A : MGraph) where
  open Rel A
  open Counts A
  open Bridge A using (bridge)

  -- hyp1: 1-cells of Inv(𝟚) from 1₀ to 1₁ inject into 1-cells of
  --       [A, 𝟚]^m from Δ0 to Δ1;
  -- hyp2: objects of [A, D¹]^m inject into objects of Inv(D¹).
  no-marked-cotensor : Inj _≈Sq_ _≈Tr_ → Inj _≈Fun_ _≈Inv_ → ⊥
  no-marked-cotensor h1 h2 = go (pigeon (bit sff) (bit sgg) (bit sfg))
    where
      φ : Sq → ID.InvOb
      φ s = Inj.to h2 (Inj.to bridge (Inj.to h1 s))
      back : ∀ {s s′} → φ s ≈Inv φ s′ → s ≈Sq s′
      back {s} {s′} p =
        Inj.reflect h1 {s} {s′}
          (Inj.reflect bridge {Inj.to h1 s} {Inj.to h1 s′}
            (Inj.reflect h2 {Inj.to bridge (Inj.to h1 s)}
                            {Inj.to bridge (Inj.to h1 s′)} p))
      bit : Sq → O
      bit s = ID.x (φ s)
      go : Coll (bit sff) (bit sgg) (bit sfg) → ⊥
      go (ab p) = d1 (back (classify (φ sff) (φ sgg) p))
      go (ac p) = d2 (back (classify (φ sff) (φ sfg) p))
      go (bc p) = d3 (back (classify (φ sgg) (φ sfg) p))

------------------------------------------------------------------------
-- Each hypothesis alone is satisfiable.

-- A = the walking arrow (one unmarked edge): [A, 𝟚]^m(Δ0, Δ1) receives
-- the three squares (it is the lax arrow object's hom, exactly 3).
data EH : O → O → Set where
  ed : EH o0 o1

ArrowG : MGraph
ArrowG = record { Ob = O ; Hom = EH ; mark = λ _ → ⊥ }

hyp1-alone : Inj (Rel._≈Sq_ ArrowG) (Rel._≈Tr_ ArrowG)
hyp1-alone = record { to = to ; reflect = λ p → p o0 , p o1 }
  where
    open Rel ArrowG
    cc : Sq → O → H o0 o1
    cc s o0 = IW.u s
    cc s o1 = IW.ū s
    to : Sq → Tr
    to s = record
      { c = cc s
      -- the naturality cell at the edge is the square's filler
      ; nat = λ { ed → IW.Σc s }
      ; nat-inv = λ _ () }

-- A = the point: [A, D¹]^m = D¹, whose objects inject into Inv(D¹) by
-- identities.
PointG : MGraph
PointG = record { Ob = ⊤ ; Hom = λ _ _ → ⊥ ; mark = λ _ → ⊥ }

hyp2-alone : Inj (Rel._≈Fun_ PointG) (Rel._≈Inv_ PointG)
hyp2-alone = record
  { to = λ F → ID.idOb (CD.MFun.ob F tt)
  ; reflect = λ { p tt → fst p } }
  where open Rel PointG
