------------------------------------------------------------------------
-- Ledger S64(a′), Agda under standard 9: the frame-space argument of the
-- universe-free deloopings answer
-- (notes/conjectures/answered/universe-free-deloopings-analysis-2026-12-22.md,
-- §3, §4, §5 "independent check", §6), 1-truncated.
--
-- Model.  A groupoid A (record `Groupoid` of
-- CaTTExp.Descent.EffectiveGroupoidQuotient), a family of sets E over A
-- (a functor A → Set, record `Fam`), and a set F.  Equivalences of sets
-- are bijections with both inverse laws (record `Bij`); two bijections
-- are compared pointwise (_≈_), so no function extensionality is used.
-- κ p : E x ≅ E y is transport along p : x → y.  The *frame space* T has
-- objects (a, q : E a ≅ F) and arrows (x, r) → (y, q) the base arrows
-- p : x → y with q ∘ κ p ≈ r.
--
-- How much this checks.  At h-level 1, with the base already a groupoid,
-- each statement is a short unfolding of the definitions:
-- `transport-fibre` is left cancellation of a bijection, and the two
-- directions of contractible ⇔ univalent are a few lines each.  What is
-- checked is that, with transport out of a moving fibre written as
-- precomposition by the inverse (built into `THom` and `ApexHom`), the
-- twist algebra and fibre cancellation go through, not that the
-- theorems are hard.
--
-- Checked:
--   * The twist of §3, as a map of groupoid spans.  The apex has objects
--     (a, e, u) with e, u : E a ≅ F, and arrows over p : a → a′ that
--     transport both frames (`ApexHom`).  The legs are (a,e,u) ↦ (a,u) and
--     (a,e,u) ↦ u ∘ e⁻¹.  `twist` and `twist⁻` relate the apex to the
--     product TOb × G (G = F ≅ F, a set), on objects and on arrows
--     (`twist-arr`, `twist⁻-arr`).  On objects, twist ∘ twist⁻ is the
--     identity by `twist-leg₁` (≡) and `twist-leg₂` (≈), and twist⁻ ∘ twist
--     by `twist-round` (base ≡, first frame ≈, second frame ≡).  On arrows,
--     each of twist-arr and twist⁻-arr keeps the base arrow
--     (`twist-arr-base`, `twist⁻-arr-base`), so both composites do.  This is the algebra feeding the flattening step
--     T_{k+1} ≃ T_k * G.  Arrow-level round trips beyond the base arrow are
--     not compared, since they consist of ≈-proofs.
--   * `transport-fibre`: §4's identification at the level available
--     here.  For q : E y ≅ F and d : E x ≅ E y, a base arrow p underlies
--     an arrow (x, q ∘ d) → (y, q) of T iff κ p ≈ d.  This is a logical
--     equivalence for each p; ≈-proofs are not compared.
--   * `contr⇒univalent`: the final step of §5's independent check.  If T
--     is contractible in the 1-truncated sense (an object, an arrow
--     between any two objects, any two parallel arrows have the same base
--     arrow) and every object carries a frame, then E is univalent: each
--     κ_{x,y} is surjective up to ≈ and injective on base arrows.
--   * `univalent⇒contr`: a special case of §6's classification
--     proposition, with H i = F and I = 1, the equivalence reversed.  A
--     point a₀ with one frame and univalence make T contractible.
--
-- Not checked here:
--   * pushouts of groupoids, the join, and its connectivity estimate
--     (§2); hence T_{k+1} ≃ T_k * G itself, "T_k is (k−1)-connected", and
--     §4's boxed claim that κ_k is (k−2)-connected;
--   * the first step of §5's independent check, contracting S from
--     T_k's connectivity, and §5's main route (δ_y, the canonical
--     extension lemma, conjugation by α);
--   * the descent rules (pushout descent, truncation descent), the
--     truncation step B = ‖A_{n+2}‖_{n+1}, and §4's paths of a
--     truncation;
--   * §6's uniformity in n (the finite iteration of stages), and the
--     general classification isContr(Σ_{f : I → B} Π_i (H i ≃ El (f i)));
--   * mere existence: frames are chosen, and contractibility uses chosen
--     arrows.  The answer only needs mere frames and mere connectedness;
--   * T, the apex and T × G are not packaged as `Groupoid` records,
--     though composition and inverses exist, and functoriality of the
--     twist on arrows is not stated; contractibility is stated directly;
--   * further claims of §3, §5, §6: each stage is merely F fibrewise,
--     ‖A_{k+1}‖₀ and ‖B‖₀ are contractible, the specified framed point at
--     each stage, S is an (n+1)-type, loops at the base point are G with
--     its composition law, every pullback of El is merely F, the n = −1
--     remark;
--   * higher h-levels: everything is 1-truncated (every Agda Set is a set
--     under K), so only n = 0 appears, with T contractible as a
--     1-groupoid;
--   * thinness is stated on base arrows.  An arrow of T is a base arrow
--     with a pointwise proof, and pointwise proofs are not compared:
--     they are proof-irrelevant pointwise under K, but functions into
--     them are not identified without function extensionality.
------------------------------------------------------------------------
module CaTTExp.Descent.FrameUnivalence where

open import CaTTExp.Prelude
open import CaTTExp.Descent.EffectiveGroupoidQuotient
  using (Groupoid; Fam; module Fam)

------------------------------------------------------------------------
-- Bijections of sets, compared pointwise.

record Bij (X Y : Set) : Set where
  field
    to   : X → Y
    from : Y → X
    to-from : ∀ y → to (from y) ≡ y
    from-to : ∀ x → from (to x) ≡ x
open Bij public

infix 4 _≈_
_≈_ : ∀ {X Y} → Bij X Y → Bij X Y → Set
f ≈ g = ∀ x → to f x ≡ to g x

idB : ∀ {X} → Bij X X
idB = record { to = λ x → x ; from = λ x → x
             ; to-from = λ _ → refl ; from-to = λ _ → refl }

-- g ∘B f : first f, then g.
infixr 9 _∘B_
_∘B_ : ∀ {X Y Z} → Bij Y Z → Bij X Y → Bij X Z
g ∘B f = record
  { to = λ x → to g (to f x) ; from = λ z → from f (from g z)
  ; to-from = λ z → trans (cong (to g) (to-from f (from g z))) (to-from g z)
  ; from-to = λ x → trans (cong (from f) (from-to g (to f x))) (from-to f x) }

invB : ∀ {X Y} → Bij X Y → Bij Y X
invB f = record { to = from f ; from = to f
                ; to-from = from-to f ; from-to = to-from f }

≈-refl : ∀ {X Y} {f : Bij X Y} → f ≈ f
≈-refl _ = refl

≈-sym : ∀ {X Y} {f g : Bij X Y} → f ≈ g → g ≈ f
≈-sym h x = sym (h x)

≈-trans : ∀ {X Y} {f g h : Bij X Y} → f ≈ g → g ≈ h → f ≈ h
≈-trans a b x = trans (a x) (b x)

-- Post-composition with a bijection is cancellable.
cancel-left : ∀ {X Y Z} (q : Bij Y Z) {f g : Bij X Y} →
              (q ∘B f) ≈ (q ∘B g) → f ≈ g
cancel-left q {f} {g} h x =
  trans (sym (from-to q (to f x)))
        (trans (cong (from q) (h x)) (from-to q (to g x)))

------------------------------------------------------------------------
-- Frames of a family over a groupoid.

module Frames (A : Groupoid) (E : Fam A) (F : Set) where
  open Groupoid A
  open Fam E

  -- Transport along an arrow.
  κ : ∀ {x y} → Hom x y → Bij (F₀ x) (F₀ y)
  κ p = record
    { to = F₁ p ; from = F₁ (inv p)
    ; to-from = λ y → trans (sym (F-⨾ (inv p) p y))
                            (trans (cong (λ h → F₁ h y) (inv-l p)) (F-id y))
    ; from-to = λ x → trans (sym (F-⨾ p (inv p) x))
                            (trans (cong (λ h → F₁ h x) (inv-r p)) (F-id x)) }

  Frame : Ob → Set
  Frame a = Bij (F₀ a) F

  G : Set
  G = Bij F F

  -- The frame space T.
  TOb : Set
  TOb = Σ Ob Frame

  THom : TOb → TOb → Set
  THom (x , r) (y , q) = Σ (Hom x y) λ p → (q ∘B κ p) ≈ r

  --------------------------------------------------------------------
  -- §3: the twist.  The apex of the span computing T_{k+1}, and its
  -- isomorphism with the product span T × G.

  Apex : Set
  Apex = Σ Ob λ a → Frame a × Frame a     -- (a, e, u)

  leg₁ : Apex → TOb
  leg₁ (a , e , u) = a , u

  leg₂ : Apex → G
  leg₂ (a , e , u) = u ∘B invB e

  twist : Apex → TOb × G
  twist t = leg₁ t , leg₂ t

  twist⁻ : TOb × G → Apex
  twist⁻ ((a , u) , g) = a , (invB g ∘B u) , u

  twist-leg₁ : ∀ s → leg₁ (twist⁻ s) ≡ fst s
  twist-leg₁ ((a , u) , g) = refl

  -- leg₂ ∘ twist⁻ is the second projection, up to ≈.
  twist-leg₂ : ∀ s → leg₂ (twist⁻ s) ≈ snd s
  twist-leg₂ ((a , u) , g) z = to-from u (to g z)

  -- twist⁻ ∘ twist: the same base object and second frame, and a first
  -- frame pointwise equal to e.
  twist-round : ∀ (t : Apex) →
    let (a , e , u) = t ; (a′ , e′ , u′) = twist⁻ (twist t) in
    (a′ ≡ a) × (e′ ≈ e) × (u′ ≡ u)
  twist-round (a , e , u) =
    refl , (λ x → cong (to e) (from-to u x)) , refl

  -- The twist on arrows.  Arrows of the apex over p : a → a′ transport
  -- both frames; arrows of T × G are arrows of T with equal (≈) group
  -- elements, G being a set.
  ApexHom : Apex → Apex → Set
  ApexHom (a , e , u) (a′ , e′ , u′) =
    Σ (Hom a a′) λ p → ((e′ ∘B κ p) ≈ e) × ((u′ ∘B κ p) ≈ u)

  ProdHom : TOb × G → TOb × G → Set
  ProdHom (o , g) (o′ , g′) = THom o o′ × (g ≈ g′)

  -- An inverse is determined by the forward map.
  from-≈ : ∀ {X Y} {f g : Bij X Y} → f ≈ g → ∀ y → from f y ≡ from g y
  from-≈ {f = f} {g} h y =
    trans (sym (from-to g (from f y)))
          (cong (from g) (trans (sym (h (from f y))) (to-from f y)))

  twist-arr : ∀ {t t′} → ApexHom t t′ → ProdHom (twist t) (twist t′)
  twist-arr {a , e , u} {a′ , e′ , u′} (p , he , hu) = (p , hu) , hg
    where
    -- from e′ z = κ p (from e z)
    fe : ∀ z → from e′ z ≡ to (κ p) (from e z)
    fe z = trans (cong (from e′) (sym (trans (he (from e z)) (to-from e z))))
                 (from-to e′ (to (κ p) (from e z)))
    hg : (u ∘B invB e) ≈ (u′ ∘B invB e′)
    hg z = sym (trans (cong (to u′) (fe z)) (hu (from e z)))

  twist⁻-arr : ∀ {s s′} → ProdHom s s′ → ApexHom (twist⁻ s) (twist⁻ s′)
  twist⁻-arr {(a , u) , g} {(a′ , u′) , g′} ((p , hu) , hg) = p , he , hu
    where
    he : ((invB g′ ∘B u′) ∘B κ p) ≈ (invB g ∘B u)
    he x = trans (cong (from g′) (hu x)) (sym (from-≈ {f = g} {g = g′} hg (to u x)))

  -- On arrows both round trips keep the base arrow.
  twist-arr-base : ∀ {t t′} (h : ApexHom t t′) →
                   fst (fst (twist-arr {t} {t′} h)) ≡ fst h
  twist-arr-base h = refl

  twist⁻-arr-base : ∀ {s s′} (h : ProdHom s s′) →
                    fst (twist⁻-arr {s} {s′} h) ≡ fst (fst h)
  twist⁻-arr-base h = refl

  --------------------------------------------------------------------
  -- §4: fibres of transport are arrow sets of T.

  transport-fibre : ∀ {x y} (q : Frame y) (d : Bij (F₀ x) (F₀ y))
                    (p : Hom x y) →
    (((q ∘B κ p) ≈ (q ∘B d)) → κ p ≈ d) × (κ p ≈ d → (q ∘B κ p) ≈ (q ∘B d))
  transport-fibre q d p =
    cancel-left q {κ p} {d} , λ h x → cong (to q) (h x)

  --------------------------------------------------------------------
  -- §5–§6: contractible frame space ⇔ univalence (with frames).

  Contractible : Set
  Contractible =
    TOb ×
    (∀ o o′ → THom o o′) ×
    (∀ o o′ (h h′ : THom o o′) → fst h ≡ fst h′)

  Univalent : Set
  Univalent = ∀ x y →
    (∀ (d : Bij (F₀ x) (F₀ y)) → Σ (Hom x y) λ p → κ p ≈ d) ×
    (∀ (p p′ : Hom x y) → κ p ≈ κ p′ → p ≡ p′)

  contr⇒univalent : (∀ a → Frame a) → Contractible → Univalent
  contr⇒univalent fr (_ , conn , thin) x y = surj , inj
    where
    q = fr y
    surj : ∀ d → Σ (Hom x y) λ p → κ p ≈ d
    surj d with conn (x , q ∘B d) (y , q)
    ... | p , h = p , cancel-left q {κ p} {d} h
    inj : ∀ p p′ → κ p ≈ κ p′ → p ≡ p′
    inj p p′ h =
      thin (x , q ∘B κ p) (y , q)
           (p , ≈-refl {f = q ∘B κ p})
           (p′ , λ z → cong (to q) (sym (h z)))

  univalent⇒contr : (a₀ : Ob) → Frame a₀ → Univalent → Contractible
  univalent⇒contr a₀ q₀ uv = (a₀ , q₀) , conn , thin
    where
    conn : ∀ o o′ → THom o o′
    conn (x , r) (y , q) with fst (uv x y) (invB q ∘B r)
    ... | p , h = p , λ z →
      trans (cong (to q) (h z)) (to-from q (to r z))
    thin : ∀ o o′ (h h′ : THom o o′) → fst h ≡ fst h′
    thin (x , r) (y , q) (p , a) (p′ , b) =
      snd (uv x y) p p′
        (cancel-left q {κ p} {κ p′} (≈-trans {f = q ∘B κ p} {g = r} {h = q ∘B κ p′} a (≈-sym {f = q ∘B κ p′} {g = r} b)))
