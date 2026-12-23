------------------------------------------------------------------------
-- Ledger S64(c⁗)(ii) (notes/groupoid-core.md): semantics of the wide
-- comprehension former SUB, and of its `inv` case, the groupoid core,
-- in locally posetal 2-categories (the 2-truncated shape of the
-- kernel's ambient, as in FullSemantic and FullSubInvArrows).
--
--   * `Wide L Π`: for a locally posetal 2-category L and a closed level
--     profile Π (a proposition P on 1-cells, closed under identities
--     and composition, and a sub-relation Q of the 2-cells, reflexive,
--     transitive and closed under whiskering by P-cells, all of this
--     asked only among P-cells), the wide sub-2-category with all
--     objects, the P-cells, and the Q-cells between them. Closure is
--     exactly what makes it a sub-2-category; nothing else about P and
--     Q is used beyond their proof-irrelevance (`P-irr`, `Q-irr`).
--       - (SUB-mark): every 1-cell of Wide maps to a P-cell, every
--         2-cell to a Q-cell (`mark₁`, `mark₂`).
--       - (SUB-uni), level 0: a 2-functor h : W → L that sends every
--         1-cell to a P-cell and every 2-cell to a Q-cell factors as
--         ι ∘ ⟨h⟩ = h (`eps₀`, `eps₁`, strict) and the factorisation
--         is unique (`ι-faithful`; ι is the identity on objects);
--         (SUB-η) on 1-cells (`sub-η`).
--       - level 1: lax transformations F ⇒ G : W → Wide are exactly
--         the lax transformations ι F ⇒ ι G whose components are
--         P-cells and whose naturality cells are Q-cells (`lowerTr`,
--         `liftTr`, `lower-comp`, `lower-nat`, `lift-lower`, `lower-lift`). So ι is NOT full on
--         cells: the higher clause is SUB-uni at W ⊗ D¹, whose cells
--         w ⊗ e are the components (unlike FULL, where `liftTr` needs
--         no premise).
--   * The core, `Core L := Wide L (inv, inv)`: P = invertible 1-cell,
--     Q = invertible 2-cell (f ≤ g and g ≤ f).
--       - it is a groupoid (grpd_1): every 1-cell and every 2-cell of
--         Core L is invertible in Core L (`core-grpd₁`, `core-grpd₂`);
--       - every 2-functor from a groupoid W factors through it
--         (`core-from-grpd`): the premise of SUB-uni holds because
--         2-functors preserve invertibility;
--       - the locally full variant `Wide L (inv, all)` keeps the
--         non-invertible 2-cells (Sub(L; [inv]; ∅), spec §6.9 Instances).
--   * The obstruction to deriving the core from 2-functorial formers
--     (notes/groupoid-core.md, Proposition N1): in the walking 2-cell
--     Wk (FullSubInvArrows), the two maps ⊤ → Wk at o0 and o1 are
--     related by a lax transformation (`σ`, component f), but their
--     lifts to Core Wk are related by no lax transformation, in
--     either direction (`no-lift`, `no-lift-op`): Core Wk has no
--     1-cell between o0 and o1 (`core-wk-no-cell`, `core-wk-no-cell-op`).
--     A former that acts on lax transformations (limits, cotensors,
--     FULL, residuals in their covariant argument) would have to
--     provide one.
--
-- What this does not check: the ω-dimensional statement (cells of
-- every dimension, and the generic-X form of the premise via Lemma L),
-- which is the note's paper argument; anything about the syntax; and
-- that every 2-functorial former really is 2-functorial (paper,
-- Proposition N1). No postulates.
------------------------------------------------------------------------
module CaTTExp.Descent.WideSemantic where

open import CaTTExp.Prelude
open import CaTTExp.Descent.DJCocartLaxSlice using (PosCat)
open import CaTTExp.Descent.FullSemantic using (PFun; LaxTr; _∘F_)
import CaTTExp.Descent.FullSubInvArrows as FSI
open PFun
open LaxTr

-- UIP (K is available: the library is --safe, not --without-K).
uip : ∀ {a} {A : Set a} {x y : A} (p q : x ≡ y) → p ≡ q
uip refl refl = refl

------------------------------------------------------------------------
-- Closed level profiles.

record Profile (L : PosCat) : Set₁ where
  open PosCat L
  field
    P      : ∀ {x y} → Hom x y → Set
    P-irr  : ∀ {x y} {f : Hom x y} (p q : P f) → p ≡ q
    P-id   : ∀ {x} → P (id {x})
    P-∘    : ∀ {x y z} {g : Hom y z} {f : Hom x y} → P g → P f → P (g ∘ f)
    Q      : ∀ {x y} → Hom x y → Hom x y → Set
    Q-le   : ∀ {x y} {f g : Hom x y} → Q f g → le f g
    Q-irr  : ∀ {x y} {f g : Hom x y} (p q : Q f g) → p ≡ q
    -- closure is asked only among cells of the sub-object (P-cells)
    Q-refl : ∀ {x y} {f : Hom x y} → P f → Q f f
    Q-tr   : ∀ {x y} {f g h : Hom x y} → P f → P g → P h → Q f g → Q g h → Q f h
    Q-wl   : ∀ {x y z} (h : Hom y z) → P h → ∀ {f g : Hom x y} → P f → P g → Q f g → Q (h ∘ f) (h ∘ g)
    Q-wr   : ∀ {x y z} {f g : Hom y z} (h : Hom x y) → P h → P f → P g → Q f g → Q (f ∘ h) (g ∘ h)

------------------------------------------------------------------------
-- SUB.

module Wide (L : PosCat) (Π : Profile L) where
  private module L = PosCat L
  open Profile Π

  WHom : L.Ob → L.Ob → Set
  WHom x y = Σ (L.Hom x y) P

  wh-≡ : ∀ {x y} {a b : WHom x y} → fst a ≡ fst b → a ≡ b
  wh-≡ {a = f , p} {b = .f , q} refl = cong (f ,_) (P-irr p q)

  WideC : PosCat
  WideC = record
    { Ob = L.Ob ; Hom = WHom
    ; id = L.id , P-id
    ; _∘_ = λ { (g , p) (f , q) → (g L.∘ f) , P-∘ p q }
    ; idl = λ { (f , _) → wh-≡ (L.idl f) }
    ; idr = λ { (f , _) → wh-≡ (L.idr f) }
    ; assoc = λ { (h , _) (g , _) (f , _) → wh-≡ (L.assoc h g f) }
    ; le = λ a b → Q (fst a) (fst b)
    ; le-irr = Q-irr
    ; le-refl = λ { {f = _ , p} → Q-refl p }
    ; le-tr = λ { {f = _ , p} {_ , q} {_ , r} → Q-tr p q r }
    ; le-anti = λ p q → wh-≡ (L.le-anti (Q-le p) (Q-le q))
    ; whiskˡ = λ { (h , ph) {_ , pf} {_ , pg} p → Q-wl h ph pf pg p }
    ; whiskʳ = λ { {f = _ , pf} {_ , pg} (h , ph) p → Q-wr h ph pf pg p } }

  ι : PFun WideC L
  ι = record { F₀ = λ x → x ; F₁ = fst ; F-id = refl ; F-∘ = λ _ _ → refl
             ; F-le = Q-le }

  -- (SUB-mark)
  mark₁ : ∀ {x y} (a : PosCat.Hom WideC x y) → P (F₁ ι a)
  mark₁ a = snd a

  mark₂ : ∀ {x y} {a b : PosCat.Hom WideC x y} → PosCat.le WideC a b → Q (F₁ ι a) (F₁ ι b)
  mark₂ p = p

  -- (SUB-uni), level 0.
  module _ {W : PosCat} (h : PFun W L)
           (prem₁ : ∀ {w w′} (k : PosCat.Hom W w w′) → P (F₁ h k))
           (prem₂ : ∀ {w w′} {k l : PosCat.Hom W w w′} → PosCat.le W k l → Q (F₁ h k) (F₁ h l)) where
    intro : PFun W WideC
    intro = record
      { F₀ = F₀ h ; F₁ = λ k → F₁ h k , prem₁ k
      ; F-id = wh-≡ (F-id h) ; F-∘ = λ g f → wh-≡ (F-∘ h g f) ; F-le = prem₂ }

    eps₀ : ∀ w → F₀ (ι ∘F intro) w ≡ F₀ h w
    eps₀ w = refl

    eps₁ : ∀ {x y} (k : PosCat.Hom W x y) → F₁ (ι ∘F intro) k ≡ F₁ h k
    eps₁ k = refl

  -- Uniqueness: ι is the identity on objects (F₀ ι x = x by
  -- definition) and faithful on 1-cells (P is a proposition), so a
  -- factorisation through ι is determined by its composite with ι.
  ι-faithful : ∀ {x y} (a b : PosCat.Hom WideC x y) → F₁ ι a ≡ F₁ ι b → a ≡ b
  ι-faithful a b e = wh-≡ e

  -- Level 1: lax transformations into Wide are the lax transformations
  -- into L with P components and Q naturality cells.
  module _ {W : PosCat} {F G : PFun W WideC} where
    lowerTr : LaxTr F G → LaxTr (ι ∘F F) (ι ∘F G)
    lowerTr α = record { c = λ w → fst (c α w) ; nat = λ k → Q-le (nat α k) }

    lower-comp : ∀ (α : LaxTr F G) w → P (c (lowerTr α) w)
    lower-comp α w = snd (c α w)

    lower-nat : ∀ (α : LaxTr F G) {w w′} (k : PosCat.Hom W w w′)
              → Q (fst (F₁ G k) L.∘ c (lowerTr α) w) (c (lowerTr α) w′ L.∘ fst (F₁ F k))
    lower-nat α k = nat α k

    liftTr : (α : LaxTr (ι ∘F F) (ι ∘F G))
           → (∀ w → P (c α w))
           → (∀ {w w′} (k : PosCat.Hom W w w′) → Q (fst (F₁ G k) L.∘ c α w) (c α w′ L.∘ fst (F₁ F k)))
           → LaxTr F G
    liftTr α pc qn = record { c = λ w → c α w , pc w ; nat = qn }

    lift-lower : ∀ (α : LaxTr F G) w
               → c (liftTr (lowerTr α) (lower-comp α) (lower-nat α)) w ≡ c α w
    lift-lower α w = refl

    lower-lift : ∀ (α : LaxTr (ι ∘F F) (ι ∘F G))
                   (pc : ∀ w → P (c α w))
                   (qn : ∀ {w w′} (k : PosCat.Hom W w w′) → Q (fst (F₁ G k) L.∘ c α w) (c α w′ L.∘ fst (F₁ F k)))
                   w → c (lowerTr (liftTr α pc qn)) w ≡ c α w
    lower-lift α pc qn w = refl

  -- (SUB-η) on 1-cells: re-factoring ι ∘ F gives back F.
  sub-η : ∀ {W : PosCat} (F : PFun W WideC) {x y} (k : PosCat.Hom W x y)
        → F₁ (intro (ι ∘F F) (λ k′ → snd (F₁ F k′)) (F-le F)) k ≡ F₁ F k
  sub-η F k = refl

------------------------------------------------------------------------
-- The core: P = invertible 1-cell, Q = invertible 2-cell.

module IsoIn (L : PosCat) where
  open PosCat L

  IsIso : ∀ {x y} → Hom x y → Set
  IsIso {x} {y} h = Σ (Hom y x) (λ k → (k ∘ h ≡ id) × (h ∘ k ≡ id))

  iso-irr : ∀ {x y} {h : Hom x y} (p q : IsIso h) → p ≡ q
  iso-irr {h = h} (k , kh , hk) (k′ , k′h , hk′) = go k≡k′
    where
      k≡k′ : k ≡ k′
      k≡k′ = trans (sym (idr k))
             (trans (cong (k ∘_) (sym hk′))
             (trans (sym (assoc k h k′))
             (trans (cong (_∘ k′) kh) (idl k′))))
      go : k ≡ k′ → (k , kh , hk) ≡ (k′ , k′h , hk′)
      go refl = cong₂ (λ a b → k , a , b) (uip kh k′h) (uip hk hk′)

  iso-id : ∀ {x} → IsIso (id {x})
  iso-id = id , idl id , idl id

  iso-∘ : ∀ {x y z} {g : Hom y z} {f : Hom x y} → IsIso g → IsIso f → IsIso (g ∘ f)
  iso-∘ {g = g} {f} (g′ , g′g , gg′) (f′ , f′f , ff′) =
    (f′ ∘ g′) ,
    trans (assoc f′ g′ (g ∘ f))
      (trans (cong (f′ ∘_) (sym (assoc g′ g f)))
      (trans (cong (λ u → f′ ∘ (u ∘ f)) g′g)
      (trans (cong (f′ ∘_) (idl f)) f′f))) ,
    trans (assoc g f (f′ ∘ g′))
      (trans (cong (g ∘_) (sym (assoc f f′ g′)))
      (trans (cong (λ u → g ∘ (u ∘ g′)) ff′)
      (trans (cong (g ∘_) (idl g′)) gg′)))

  iso-inv : ∀ {x y} {h : Hom x y} (p : IsIso h) → IsIso (fst p)
  iso-inv {h = h} (k , kh , hk) = h , hk , kh


module CoreOf (L : PosCat) where
  open PosCat L
  open IsoIn L

  -- invertible 2-cells (locally posetal: both directions)
  Le2 : ∀ {x y} → Hom x y → Hom x y → Set
  Le2 f g = le f g × le g f

  le2-irr : ∀ {x y} {f g : Hom x y} (p q : Le2 f g) → p ≡ q
  le2-irr (a , b) (c , d) = cong₂ _,_ (le-irr a c) (le-irr b d)

  coreΠ : Profile L
  coreΠ = record
    { P = IsIso ; P-irr = iso-irr ; P-id = iso-id ; P-∘ = iso-∘
    ; Q = Le2 ; Q-le = fst ; Q-irr = le2-irr ; Q-refl = λ _ → le-refl , le-refl
    ; Q-tr = λ { _ _ _ (a , b) (c , d) → le-tr a c , le-tr d b }
    ; Q-wl = λ h _ _ _ (a , b) → whiskˡ h a , whiskˡ h b
    ; Q-wr = λ h _ _ _ (a , b) → whiskʳ h a , whiskʳ h b }

  -- the locally full variant: invertible 1-cells, every 2-cell
  locΠ : Profile L
  locΠ = record
    { P = IsIso ; P-irr = iso-irr ; P-id = iso-id ; P-∘ = iso-∘
    ; Q = le ; Q-le = λ p → p ; Q-irr = le-irr ; Q-refl = λ _ → le-refl
    ; Q-tr = λ _ _ _ → le-tr
    ; Q-wl = λ h _ _ _ → whiskˡ h ; Q-wr = λ h _ _ _ → whiskʳ h }

  open Wide L coreΠ public renaming (WideC to Core; ι to ιC)
  module Loc = Wide L locΠ

  -- Core L is a groupoid: every 1-cell has an inverse in Core L …
  core-grpd₁ : ∀ {x y} (a : PosCat.Hom Core x y) → IsoIn.IsIso Core a
  core-grpd₁ (h , (k , kh , hk)) =
    (k , iso-inv (k , kh , hk)) , wh-≡ kh , wh-≡ hk

  -- … and every 2-cell is invertible.
  core-grpd₂ : ∀ {x y} {a b : PosCat.Hom Core x y} → PosCat.le Core a b → PosCat.le Core b a
  core-grpd₂ (p , q) = q , p

  -- Maps out of a groupoid factor through the core.
  module _ {W : PosCat} (h : PFun W L)
           (W-grpd₁ : ∀ {w w′} (k : PosCat.Hom W w w′) → IsoIn.IsIso W k)
           (W-grpd₂ : ∀ {w w′} {k l : PosCat.Hom W w w′} → PosCat.le W k l → PosCat.le W l k) where
    private module W = PosCat W

    pres-iso : ∀ {w w′} {k : W.Hom w w′} → IsoIn.IsIso W k → IsIso (F₁ h k)
    pres-iso {k = k} (k′ , k′k , kk′) =
      F₁ h k′ ,
      trans (sym (F-∘ h k′ k)) (trans (cong (F₁ h) k′k) (F-id h)) ,
      trans (sym (F-∘ h k k′)) (trans (cong (F₁ h) kk′) (F-id h))

    core-from-grpd : PFun W Core
    core-from-grpd = intro h (λ k → pres-iso (W-grpd₁ k))
                             (λ p → F-le h p , F-le h (W-grpd₂ p))

    core-from-grpd-ε : ∀ {x y} (k : W.Hom x y) → F₁ (ιC ∘F core-from-grpd) k ≡ F₁ h k
    core-from-grpd-ε k = refl

------------------------------------------------------------------------
-- The obstruction (Proposition N1): the core does not act on lax
-- transformations.

-- The terminal locally posetal 2-category.
data Pt : Set where
  ⋆ : Pt

data PtH : Pt → Pt → Set where
  pid : PtH ⋆ ⋆

data PtLe : PtH ⋆ ⋆ → PtH ⋆ ⋆ → Set where
  prfl : PtLe pid pid

One : PosCat
One = record
  { Ob = Pt ; Hom = PtH ; id = λ { {⋆} → pid } ; _∘_ = λ { pid pid → pid }
  ; idl = λ { pid → refl } ; idr = λ { pid → refl }
  ; assoc = λ { pid pid pid → refl }
  ; le = λ { pid pid → PtLe pid pid } ; le-irr = λ { {⋆} {⋆} {pid} {pid} prfl prfl → refl }
  ; le-refl = λ { {⋆} {⋆} {pid} → prfl } ; le-tr = λ { {⋆} {⋆} {pid} {pid} {pid} prfl prfl → prfl }
  ; le-anti = λ { {⋆} {⋆} {pid} {pid} _ _ → refl }
  ; whiskˡ = λ { pid {pid} {pid} prfl → prfl } ; whiskʳ = λ { {f = pid} {pid} pid prfl → prfl } }

module Obstruction where
  open CoreOf FSI.Wk

  const : FSI.O → PFun One FSI.Wk
  const o = record
    { F₀ = λ _ → o ; F₁ = λ { pid → FSI.idH } ; F-id = λ { {⋆} → refl }
    ; F-∘ = λ { pid pid → sym (PosCat.idl FSI.Wk FSI.idH) }
    ; F-le = λ { {⋆} {⋆} {pid} {pid} prfl → FSI.rfl } }

  -- the arrow f is a lax transformation const o0 ⇒ const o1
  σ : LaxTr (const FSI.o0) (const FSI.o1)
  σ = record { c = λ _ → FSI.f ; nat = λ { pid → FSI.rfl } }

  -- Core Wk has no 1-cell o0 → o1, nor o1 → o0
  core-wk-no-cell : ¬ (PosCat.Hom Core FSI.o0 FSI.o1)
  core-wk-no-cell (FSI.f , (() , _ , _))
  core-wk-no-cell (FSI.g , (() , _ , _))

  core-wk-no-cell-op : ¬ (PosCat.Hom Core FSI.o1 FSI.o0)
  core-wk-no-cell-op (() , _)

  -- any lifts of const o0 and const o1 to Core Wk …
  module _ (F G : PFun One Core)
           (F≡ : F₀ F ⋆ ≡ FSI.o0) (G≡ : F₀ G ⋆ ≡ FSI.o1) where
    -- … are related by no lax transformation in either direction,
    -- although σ relates their images under ι.
    no-lift : ¬ (LaxTr F G)
    no-lift α = core-wk-no-cell (subst (λ o → PosCat.Hom Core o FSI.o1) F≡
                                 (subst (λ o → PosCat.Hom Core (F₀ F ⋆) o) G≡ (c α ⋆)))

    no-lift-op : ¬ (LaxTr G F)
    no-lift-op α = core-wk-no-cell-op (subst (λ o → PosCat.Hom Core o FSI.o0) G≡
                                       (subst (λ o → PosCat.Hom Core (F₀ G ⋆) o) F≡ (c α ⋆)))

  -- For contrast: the locally full variant has the same 1-cells here
  -- (f, g are not invertible), so it fails the same test (no-lift's
  -- proof applies verbatim to `loc-wk-no-cell`); FULL lifts every lax
  -- transformation with no premise, by FullSemantic's `liftTr`.
  loc-wk-no-cell : ¬ (PosCat.Hom Loc.WideC FSI.o0 FSI.o1)
  loc-wk-no-cell (FSI.f , (() , _ , _))
  loc-wk-no-cell (FSI.g , (() , _ , _))
