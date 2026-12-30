------------------------------------------------------------------------
-- S52(b2′), notes/archive/brep-compound-faces.md §3: the smallest nontrivial
-- comparison ν, at the composite face s = f ∗ g.
--
-- Q = (f : x → y, g : y → z). J(Q) is the cone on Q with apex c,
-- glued at end 0 to the forward cylinder on Q. Orientations follow
-- specified-cones.md §2:
--     p_f : p_y ⇒ p_x ; f        f̃ : f ; ỹ ⇒ x̃ ; f¹.
-- In the hom c → z¹, the transport formula at f ∗ g (L₀) and the
-- composite of the transported components (R₀) differ by the Gray
-- square of p_f with g̃ (reviews/brep-compound-faces-2026-12-22.md §3).
-- Their middle parts are
--     βα = (p_y ◁ g̃) ; (p_f ▷ ỹ;g¹)        (in R₀: g̃ first, then p_f)
--     αβ = (p_f ▷ g;z̃) ; ((p_x;f) ◁ g̃)     (in L₀: p_f first, then g̃)
-- and the core of ν is the interchanger of Gray.Examples substituted
-- into J(Q).
--
-- Checked by the certified Gray checker (`infer`, at type-checking time):
--   * J(Q) and the cells p_f, g̃, βα and αβ are well typed;
--   * ν₀ := ich[σ] : βα ⇛ αβ is well typed, in this direction only. The
--     Gray checker rejects the reverse coh, as for any Gray interchanger;
--     an inverse comes only from the inv mark (DES), not built here.
-- Checked by the mark judgment (CaTTExp.Gray.Marks):
--   * ν₀ is `inv` once g̃ is marked `inv` (INV-fac), as the cylinder of
--     BREP's transport is;
--   * ν₀ is not `inv` with no marks, so the mark matters.
--
-- Scope and honesty notes.
--   * This is the core interchanger only. L₀ and R₀ themselves, i.e.
--     ν₀ whiskered by p_g z̃ and p_x f̃ g¹ with the associators, are
--     not built here. Lemma N for general s is on paper (the note §3).
--   * ν goes R₀ ⇒ L₀ as a directed cell. The direction L₀ ⇒ R₀ used by
--     the note comes from the inv mark, by (DES), and is not built here.
------------------------------------------------------------------------
module CaTTExp.Binder.BrepNuSquare where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Pure
open import CaTTExp.Gray.Marks ∅
open import CaTTExp.Gray.Examples using (HComp; ichTy; ichTy⁻; comp; vcomp; lw; rw)

v : Nat → Tm
v = var

-- Levels: x0 y1 f2 z3 g4 c5 p_x6 p_y7 p_f8 p_z9 p_g10
--         x¹11 y¹12 f¹13 z¹14 g¹15 x̃16 ỹ17 z̃18 f̃19 g̃20
x y f z g c px py pf pz pg x1 y1 f1 z1 g1 xt yt zt ft gt : Tm
x = v 0 ; y = v 1 ; f = v 2 ; z = v 3 ; g = v 4 ; c = v 5
px = v 6 ; py = v 7 ; pf = v 8 ; pz = v 9 ; pg = v 10
x1 = v 11 ; y1 = v 12 ; f1 = v 13 ; z1 = v 14 ; g1 = v 15
xt = v 16 ; yt = v 17 ; zt = v 18 ; ft = v 19 ; gt = v 20

JQ : Ctx
JQ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ x y ▸ ⋆ ▸ arr ⋆ y z
       ▸ ⋆ ▸ arr ⋆ c x ▸ arr ⋆ c y ▸ arr (arr ⋆ c y) py (comp c x px y f)
       ▸ arr ⋆ c z ▸ arr (arr ⋆ c z) pz (comp c y py z g)
       ▸ ⋆ ▸ ⋆ ▸ arr ⋆ x1 y1 ▸ ⋆ ▸ arr ⋆ y1 z1
       ▸ arr ⋆ x x1 ▸ arr ⋆ y y1 ▸ arr ⋆ z z1
       ▸ arr (arr ⋆ x y1) (comp x y f y1 yt) (comp x x1 xt y1 f1)
       ▸ arr (arr ⋆ y z1) (comp y z g z1 zt) (comp y y1 yt z1 g1)

-- The substitution HComp → J(Q): x ↦ c, y ↦ y, f ↦ p_y, f′ ↦ p_x;f,
-- α ↦ p_f, z ↦ z¹, g ↦ g;z̃, g′ ↦ ỹ;g¹, β ↦ g̃.
pxf gzt ytg1 : Tm
pxf  = comp c x px y f
gzt  = comp y z g z1 zt
ytg1 = comp y y1 yt z1 g1

σ : Sub
σ = ⟪ c ∷ y ∷ py ∷ pxf ∷ pf ∷ z1 ∷ gzt ∷ ytg1 ∷ gt ∷ [] ⟫

-- The middle parts of R₀ and L₀.
βα αβ : Tm
βα = vcomp c z1 (comp c y py z1 gzt) (comp c y py z1 ytg1) (lw c y py z1 gzt ytg1 gt)
           (comp c y pxf z1 ytg1) (rw c y py pxf pf z1 ytg1)
αβ = vcomp c z1 (comp c y py z1 gzt) (comp c y pxf z1 gzt) (rw c y py pxf pf z1 gzt)
           (comp c y pxf z1 ytg1) (lw c y pxf z1 gzt ytg1 gt)

ν₀ ν₀⁻ : Tm
ν₀  = coh HComp ichTy  σ
ν₀⁻ = coh HComp ichTy⁻ σ

ν₀Ty : Ty
ν₀Ty = arr (arr (arr ⋆ c z1) (comp c y py z1 gzt) (comp c y pxf z1 ytg1)) βα αβ

-- The cells and the comparison are well typed, with the stated type.
_ : is-just (infer JQ pf) ∷ is-just (infer JQ gt) ∷ is-just (infer JQ βα) ∷ is-just (infer JQ αβ) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

_ : (infer JQ ν₀ >>= λ r → just (fst r)) ≡ just ν₀Ty
_ = refl

-- The reverse interchanger is not a Gray coherence.
_ : is-just (infer JQ ν₀⁻) ≡ false
_ = refl

-- Marks: inv once g̃ (level 20) is inv; not inv unmarked.
_ : (((20 , minv) ∷ []) , JQ) ⊢ ν₀ inv ≡ true
_ = refl

_ : (([] , JQ) ⊢ ν₀ inv) ≡ false
_ = refl
