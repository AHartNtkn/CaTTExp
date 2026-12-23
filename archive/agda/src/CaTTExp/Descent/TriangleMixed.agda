------------------------------------------------------------------------
-- Ledger S59 (notes/dj-over-l.md §16; independent check
-- notes/reviews/lax-straightening-round2-verification-2026-12-22.md,
-- R2): all-map descent holds, on objects, over the free directed triangle when
-- the comparison is read *mixed* (an arrow of L(I, D²), i.e. a lax
-- transformation r₀ ⇒ const r₁), and fails when it is read
-- cartesianly (a natural transformation).  Companion to
-- `Descent/TriangleDescent`, whose types S and D² are reused.
--
-- Proved (no postulates):
--   * Dir, the maps S → D² over S (E = S, E′ = S × D²), presented by
--     the images of the generators a, p, q and of the filler:
--     dir→fun turns each into a 2-functor in TriangleDescent's sense
--     (F-∘ on every composable pair, F-2 on every 2-cell), fun→dir
--     restricts a 2-functor back, and fun→dir ∘ dir→fun is the identity.
--   * Mixed, the descent data with mixed comparison: r₀ : I → D² (an
--     arrow), r₁ a point, and a lax transformation r₀ ⇒ const r₁.
--     restrict : Dir → Mixed is a bijection (restrict-iso₁, ₂).  It is
--     a relabelling: the content is that Dir presents the 2-functors
--     S → D² (above; only fun→dir ∘ dir→fun is checked, the other
--     round trip needs funext on G₁) and that the lax transformation is the mixed
--     comparison; the paper step is the identification of the pieces.
--   * Dir ≅ Eight and Cart ≅ Six (explicit bijections with both
--     round trips), so Mixed has 8 elements and Cart has 6, as counted
--     by the answer's script and the check.
--   * cart→mixed misses TriangleDescent's F (cart-misses-F): no
--     cartesian datum has F's restriction as its mixed image.
-- Not encoded: that the oriented colimit of I → 1 is S, and that the
-- restriction of a map over S to the pieces is `restrict` (paper:
-- the cylinder presentation of §16, step 1).
------------------------------------------------------------------------
module CaTTExp.Descent.TriangleMixed where

open import CaTTExp.Prelude
open import CaTTExp.Descent.TriangleDescent

------------------------------------------------------------------------
-- Maps S → D², by generators.

record Dir : Set where
  constructor dir
  field
    {x0 x1 x2} : Tg
    A    : DH x0 x1
    P    : DH x0 x2
    Q    : DH x1 x2
    cell : DLe P (Q ∘D A)

-- A 2-functor S → D² in TriangleDescent's sense.
record Fun2 : Set where
  field
    G₀  : O → Tg
    G₁  : ∀ {x y} → SH x y → DH (G₀ x) (G₀ y)
    G-id : ∀ {x} → G₁ (sid {x}) ≡ did
    G-∘ : ∀ {x y z} (k : SH y z) (h : SH x y) → G₁ (k ∘S h) ≡ G₁ k ∘D G₁ h
    G-2 : ∀ {x y} {h k : SH x y} → SLe h k → DLe (G₁ h) (G₁ k)

fun→dir : Fun2 → Dir
fun→dir G = dir (G₁ a) (G₁ p) (G₁ q)
                (subst (λ h → DLe (G₁ p) h) (G-∘ q a) (G-2 fill))
  where open Fun2 G

module _ (d : Dir) where
  open Dir d
  H₀ : O → Tg
  H₀ s0 = x0
  H₀ s1 = x1
  H₀ s2 = x2

  H₁ : ∀ {x y} → SH x y → DH (H₀ x) (H₀ y)
  H₁ sid = did
  H₁ a = A
  H₁ p = P
  H₁ q = Q
  H₁ qa = Q ∘D A

  -- Composition in D² with an identity on either side.
  idl : ∀ {x y} (h : DH x y) → did ∘D h ≡ h
  idl h = refl
  idr : ∀ {x y} (h : DH x y) → h ∘D did ≡ h
  idr did = refl
  idr f = refl
  idr g = refl

  H-∘ : ∀ {x y z} (k : SH y z) (h : SH x y) → H₁ (k ∘S h) ≡ H₁ k ∘D H₁ h
  H-∘ sid h = refl
  H-∘ a sid = sym (idr A)
  H-∘ p sid = sym (idr P)
  H-∘ q sid = sym (idr Q)
  H-∘ qa sid = sym (idr (Q ∘D A))
  H-∘ q a = refl

  H-2 : ∀ {x y} {h k : SH x y} → SLe h k → DLe (H₁ h) (H₁ k)
  H-2 srefl = drefl
  H-2 fill = cell

dir→fun : Dir → Fun2
dir→fun d = record { G₀ = H₀ d ; G₁ = H₁ d ; G-id = refl
                   ; G-∘ = H-∘ d ; G-2 = H-2 d }

-- Round trip.  The only non-syntactic component is the cell, whose
-- transport is along H-∘ d q a = refl.
fun→dir∘dir→fun : ∀ d → fun→dir (dir→fun d) ≡ d
fun→dir∘dir→fun d = refl

------------------------------------------------------------------------
-- Descent data over the index I → 1, mixed and cartesian.

-- A lax transformation from the arrow r₀ : x0 → x1 to the constant
-- functor at r₁ (lax orientation: c₀ ≤ c₁ ∘ r₀).
record LaxTo {x0 x1 : Tg} (r₀ : DH x0 x1) (r₁ : Tg) : Set where
  constructor lax
  field
    c₀  : DH x0 r₁
    c₁  : DH x1 r₁
    nat : DLe c₀ (c₁ ∘D r₀)

record Mixed : Set where
  constructor mixed
  field
    {y0 y1} : Tg
    r₀ : DH y0 y1
    r₁ : Tg
    cmp : LaxTo r₀ r₁

-- The cartesian reading: a natural transformation (strict square).
record Cart : Set where
  constructor cart
  field
    {y0 y1} : Tg
    r₀ : DH y0 y1
    r₁ : Tg
    c₀ : DH y0 r₁
    c₁ : DH y1 r₁
    nat : c₀ ≡ c₁ ∘D r₀

-- Restriction of a map over S to the pieces: the I-leg is a, the point
-- is s2, and the cone's components are p and q.
restrict : Dir → Mixed
restrict (dir A P Q c) = mixed A _ (lax P Q c)

extend : Mixed → Dir
extend (mixed r₀ r₁ (lax c₀ c₁ n)) = dir r₀ c₀ c₁ n

restrict-iso₁ : ∀ d → extend (restrict d) ≡ d
restrict-iso₁ d = refl

restrict-iso₂ : ∀ m → restrict (extend m) ≡ m
restrict-iso₂ m = refl

cart→mixed : Cart → Mixed
cart→mixed (cart r₀ r₁ c₀ c₁ e) =
  mixed r₀ r₁ (lax c₀ c₁ (subst (DLe c₀) e drefl))

-- TriangleDescent's F, as mixed data, is not cartesian.
F-dir : Dir
F-dir = dir g f did α

-- A mixed datum is strict when its lax cell is an equality.
Strict : Mixed → Set
Strict (mixed r₀ r₁ (lax c₀ c₁ _)) = c₀ ≡ c₁ ∘D r₀

cart-strict : ∀ x → Strict (cart→mixed x)
cart-strict (cart r₀ r₁ c₀ c₁ e) = e

F-not-strict : ¬ Strict (restrict F-dir)
F-not-strict ()

cart-misses-F : ∀ x → ¬ (cart→mixed x ≡ restrict F-dir)
cart-misses-F x e = F-not-strict (subst Strict e (cart-strict x))

------------------------------------------------------------------------
-- The counts: Dir (= Mixed) has 8 elements, Cart has 6.

data Eight : Set where
  e-0 e-1 e-ff e-gg e-fg e-ff′ e-gg′ e-fg′ : Eight

-- e-0, e-1: everything at one object.  e-ff, e-gg, e-fg: A = id, (P, Q).
-- e-ff′, e-gg′, e-fg′: Q = id, (P, A), with P ≤ A.
dec8 : Eight → Dir
dec8 e-0   = dir {t0} did did did drefl
dec8 e-1   = dir {t1} did did did drefl
dec8 e-ff  = dir did f f drefl
dec8 e-gg  = dir did g g drefl
dec8 e-fg  = dir did f g α
dec8 e-ff′ = dir f f did drefl
dec8 e-gg′ = dir g g did drefl
dec8 e-fg′ = dir g f did α

enc8 : Dir → Eight
enc8 (dir {t0} did did did drefl) = e-0
enc8 (dir {t1} did did did drefl) = e-1
enc8 (dir did f f drefl) = e-ff
enc8 (dir did g g drefl) = e-gg
enc8 (dir did f g α) = e-fg
enc8 (dir f f did drefl) = e-ff′
enc8 (dir g g did drefl) = e-gg′
enc8 (dir g f did α) = e-fg′

enc8∘dec8 : ∀ e → enc8 (dec8 e) ≡ e
enc8∘dec8 e-0 = refl
enc8∘dec8 e-1 = refl
enc8∘dec8 e-ff = refl
enc8∘dec8 e-gg = refl
enc8∘dec8 e-fg = refl
enc8∘dec8 e-ff′ = refl
enc8∘dec8 e-gg′ = refl
enc8∘dec8 e-fg′ = refl

dec8∘enc8 : ∀ d → dec8 (enc8 d) ≡ d
dec8∘enc8 (dir {t0} did did did drefl) = refl
dec8∘enc8 (dir {t1} did did did drefl) = refl
dec8∘enc8 (dir did f f drefl) = refl
dec8∘enc8 (dir did g g drefl) = refl
dec8∘enc8 (dir did f g α) = refl
dec8∘enc8 (dir f f did drefl) = refl
dec8∘enc8 (dir g g did drefl) = refl
dec8∘enc8 (dir g f did α) = refl

data Six : Set where
  c-0 c-1 c-f c-g c-f′ c-g′ : Six

dec6 : Six → Cart
dec6 c-0  = cart {t0} did t0 did did refl
dec6 c-1  = cart {t1} did t1 did did refl
dec6 c-f  = cart did t1 f f refl
dec6 c-g  = cart did t1 g g refl
dec6 c-f′ = cart f t1 f did refl
dec6 c-g′ = cart g t1 g did refl

enc6 : Cart → Six
enc6 (cart {t0} did t0 did did refl) = c-0
enc6 (cart {t1} did t1 did did refl) = c-1
enc6 (cart did t1 f f refl) = c-f
enc6 (cart did t1 g g refl) = c-g
enc6 (cart f t1 f did refl) = c-f′
enc6 (cart g t1 g did refl) = c-g′

enc6∘dec6 : ∀ c → enc6 (dec6 c) ≡ c
enc6∘dec6 c-0 = refl
enc6∘dec6 c-1 = refl
enc6∘dec6 c-f = refl
enc6∘dec6 c-g = refl
enc6∘dec6 c-f′ = refl
enc6∘dec6 c-g′ = refl

dec6∘enc6 : ∀ c → dec6 (enc6 c) ≡ c
dec6∘enc6 (cart {t0} did t0 did did refl) = refl
dec6∘enc6 (cart {t1} did t1 did did refl) = refl
dec6∘enc6 (cart did t1 f f refl) = refl
dec6∘enc6 (cart did t1 g g refl) = refl
dec6∘enc6 (cart f t1 f did refl) = refl
dec6∘enc6 (cart g t1 g did refl) = refl
