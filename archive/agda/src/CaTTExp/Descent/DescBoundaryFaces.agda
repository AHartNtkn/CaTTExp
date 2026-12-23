------------------------------------------------------------------------
-- DESC₀ at a 3-cell index with two independent face identifications
-- (spec §9.2, check F2, notes/reviews/desc-by-construction-check-
-- 2026-12-22.md §2; ledger S59 (E)).
--
-- Index: the walking 3-cell (x, y, f, g, α, β : f ⇒ g, v : α ⇛ β), nothing
-- marked, γ = ⊤, so S = D³. Fibres: E_x = ⊤ and E_y = BG with G = ℤ/2
-- (generator φ). So E_f = E_g = the point. E_α and E_β are arrows of BG,
-- i.e. elements of G. E_v : D² → BG is constant at the arrow 1.
-- A face identification on the face w ∈ {α, β} is an invertible cell from
-- the arrow 1 (E_v restricted to w) to E_w, as maps D¹ → BG. That is a
-- commuting square with ends a_w, b_w ∈ G: b_w · 1 ≡ E_w · a_w. Its ends
-- lie over the common boundary of the two faces (the two points f, g).
--   * Old wording: two independent identifications, one per face.
--   * Corrected wording (F2): one identification over ∂D² together, so
--     the two faces' ends agree: a_α ≡ a_β and b_α ≡ b_β.
--   * A restriction of a fibration over D³ has a 2-cell between its
--     transports along α and β. In BG that makes them equal:
--     E_α ≡ E_β (a necessary condition on a restriction, which is the
--     direction no-glue needs).
--   * An isomorphism of data with framed poles acts by a pair (a, b) at f
--     and g: E_w ↦ b · E_w · a⁻¹ (G is abelian of exponent 2, so
--     a⁻¹ = a). Autoequivalences of E_y = BG add nothing, since
--     Aut(ℤ/2) = 1 and G is abelian; act ignores how the Face records are
--     transported, which only weakens no-glue's hypothesis.
--
-- Proved:
--   * bad-old : bad inhabits Datum (the two Face records, with ends
--     (1, 1) and (1, φ)), which is all the old wording asks;
--   * new-forces-equal : the corrected wording forces E_α ≡ E_β, so it
--     rejects that datum (bad-not-new);
--   * iso-preserves-equal, iso-reflects-equal : the isomorphism action
--     preserves and reflects E_α ≡ E_β;
--   * no-glue : no restriction is isomorphic to the bad datum.
--
-- Scope (not hidden): a shadow, at one index, with γ = ⊤ and 1-truncated
-- groupoid fibres. The restriction and the isomorphism action are modelled
-- by hand, as stated above.
------------------------------------------------------------------------
module CaTTExp.Descent.DescBoundaryFaces where

open import CaTTExp.Prelude

-- G = ℤ/2: false = 1, true = φ; the product is xor.
G : Set
G = Bool

_·_ : G → G → G
false · y = y
true  · y = not y

one φ : G
one = false
φ   = true

·-cancelʳ : ∀ x y a → x · a ≡ y · a → x ≡ y
·-cancelʳ false false a e = refl
·-cancelʳ true  true  a e = refl
·-cancelʳ false true  false ()
·-cancelʳ false true  true  ()
·-cancelʳ true  false false ()
·-cancelʳ true  false true  ()

·-cancelˡ : ∀ b x y → b · x ≡ b · y → x ≡ y
·-cancelˡ false x y e = e
·-cancelˡ true false false e = refl
·-cancelˡ true true  true  e = refl
·-cancelˡ true false true  ()
·-cancelˡ true true  false ()

-- A face identification: ends a, b with b · 1 ≡ E_w · a.
record Face (Ew : G) : Set where
  constructor face
  field a b : G
        sq  : b · one ≡ Ew · a
open Face

record Datum : Set where
  constructor datum
  field Eα Eβ : G
        Fα : Face Eα
        Fβ : Face Eβ
open Datum

-- Old wording: the two Face records, independently (already in Datum).
OldOK : Datum → Set
OldOK d = ⊤

-- Corrected wording: one identification over ∂D², so the ends agree.
NewOK : Datum → Set
NewOK d = (a (Fα d) ≡ a (Fβ d)) × (b (Fα d) ≡ b (Fβ d))

bad : Datum
bad = datum one φ (face one one refl) (face one φ refl)

bad-old : OldOK bad
bad-old = tt

·-one : ∀ x → x · one ≡ x
·-one false = refl
·-one true  = refl

new-forces-equal : ∀ d → NewOK d → Eα d ≡ Eβ d
new-forces-equal (datum eα eβ (face aα bα sα) (face aβ bβ sβ)) (refl , refl) =
  ·-cancelʳ eα eβ aα (trans (sym sα) sβ)

bad-not-new : ¬ NewOK bad
bad-not-new n with new-forces-equal bad n
... | ()

-- Restrictions: E_α ≡ E_β (a 2-cell between transports in BG).
Restr : Datum → Set
Restr d = Eα d ≡ Eβ d

-- Isomorphism action of (a, b) at f, g: E_w ↦ b · E_w · a.
act : G → G → G → G
act a b x = b · (x · a)

iso-preserves-equal : ∀ a b x y → x ≡ y → act a b x ≡ act a b y
iso-preserves-equal a b x y e = cong (act a b) e

iso-reflects-equal : ∀ a b x y → act a b x ≡ act a b y → x ≡ y
iso-reflects-equal a b x y e = ·-cancelʳ x y a (·-cancelˡ b _ _ e)

-- No restriction is isomorphic to bad: an isomorphism (a, b) from a
-- restriction d would send its equal E_α, E_β to bad's 1 and φ.
no-glue : ∀ d → Restr d → ∀ a b →
          act a b (Eα d) ≡ Eα bad → act a b (Eβ d) ≡ Eβ bad → ⊥
no-glue d r a b eα eβ with trans (sym eα) (trans (iso-preserves-equal a b _ _ r) eβ)
... | ()
