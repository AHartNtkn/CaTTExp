------------------------------------------------------------------------
-- Cells into a based sort, with their companion one level up (spec
-- §9.3; ledger S26c, the case left after step 2). Every statement is
-- `refl`.
--
-- In context (B : ⋆, s : ⊤ → B), the sort X over B with a point a
-- over s and a loop l : a ⇒ a over the identity of a ; p:
--
--   μ(X, p : X → B, a : ⊤ → X, c : a ; p ⇒ s inv,
--        l : a ⇒ a, c_l : (l ▹ p) ⇛ 1_{a ; p} inv).
--
-- c_l is l's companion: its source is the right whisker l ▹ p
-- (CaTTExp.Derived's BK 0 1, wK 0 1), its target a term, the cell over
-- B that l's boundary already has. Checked: μ admits it and is typed,
-- η at every entry, rec into a model that certifies both companions
-- (and not into one that leaves c_l unmarked), rec_y at the vertex and
-- the loop. Not available: rec_y at c_l, uni and uni_y, since c_l's
-- type contains the 2-dimensional coherence l ▹ p, whose cylinder needs
-- C1d (2) (`goodTy`; pinned below). Rejections by positivity: the loop
-- with no companion (as before), the companion unmarked, a companion
-- whose source whiskers another cell, a companion one level too high
-- (rejected by the whisker's shape), and a whisker by a instead of the
-- structure map p.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Init
open import CaTTExp.Binder.InitExamples using (𝕊; X; one; Γb; Δb; sideOf; ok; tyOf; wfTy)

module CaTTExp.Binder.InitCellBasedExamples where

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Binder.Cyl 𝕊 K₁ as Cy

-- The identity 2-cell on a map u : S → T.
idc : Tm → Tm → Tm → Tm
idc S T u = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)) (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 2))
                (⟨⟩ ,ₛ S ,ₛ T ,ₛ u)

-- For a loop r : u ⇒ u at a map u : ⊤ → Y and q : Y → Z: the whisker
-- u ; q, the whisker r ▹ q, and the companion type (r ▹ q) ⇛ 1_{u ; q}.
w0 : Tm → Tm → Tm → Tm → Tm
w0 Y Z u q = Cy.rwT 0 0 u (arr ⋆ one Y) Z q

w1 : Tm → Tm → Tm → Tm → Tm → Tm
w1 Y Z u r q = Cy.rwT 0 1 r (arr (arr ⋆ one Y) u u) Z q

compTy : Tm → Tm → Tm → Tm → Tm → Ty
compTy Y Z u r q = arr (arr (arr ⋆ one Z) (w0 Y Z u q) (w0 Y Z u q)) (w1 Y Z u r q) (idc one Z (w0 Y Z u q))

-- Δb = (X, p : X → B, a : ⊤ → X, c inv); then l (entry 4), c_l (5).
loopTy : Ty
loopTy = arr (arr ⋆ one X) (bvar 0 2) (bvar 0 2)

Δl : Ctx
Δl = Δb ▸ loopTy ▸[ minv ∷ [] ] compTy X (var 0) (bvar 0 2) (bvar 0 4) (bvar 0 1)

-- A model: (A, q, a′, c′ inv, l′ : a′ ⇒ a′, c_l′ (marked ms)).
Γlm : List Mark → Ctx
Γlm ms = Γb ▸ ⋆ ▸ arr ⋆ (var 2) (var 0) ▸ arr ⋆ one (var 2)
            ▸[ minv ∷ [] ] arr (arr ⋆ one (var 0)) (Cy.rwT 0 0 (var 4) (arr ⋆ one (var 2)) (var 0) (var 3)) (var 1)
            ▸ arr (arr ⋆ one (var 2)) (var 4) (var 4)
            ▸[ ms ] compTy (var 2) (var 0) (var 4) (var 6) (var 3)

σlm : Sub
σlm = ⟨⟩ ,ₛ var 2 ,ₛ var 3 ,ₛ var 4 ,ₛ var 5 ,ₛ var 6 ,ₛ var 7

_ : ( sideOf μ 0 Δl
    ∷ ok (tyOf Γb (bnd μ 0 Δl ⟨⟩))
    ∷ ok (tyOf Γb (bnd η 4 Δl ⟨⟩))
    ∷ ok (tyOf Γb (bnd η 5 Δl ⟨⟩))
    ∷ ok (tyOf (Γlm (minv ∷ [])) (bnd rec 0 Δl σlm))
    ∷ ok (tyOf (Γlm []) (bnd rec 0 Δl σlm))
    ∷ wfTy (Γlm (minv ∷ [])) (bnd recY 2 Δl σlm)
    ∷ wfTy (Γlm (minv ∷ [])) (bnd recY 4 Δl σlm)
    ∷ []) ≡ (true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ true ∷ true ∷ [])
_ = refl

-- Rejections.
_ : ( sideOf μ 0 (Δb ▸ loopTy)
    ∷ sideOf μ 0 (Δb ▸ loopTy ▸ compTy X (var 0) (bvar 0 2) (bvar 0 4) (bvar 0 1))
    -- the companion's source whiskers the companion c of a (entry 3), not l
    ∷ sideOf μ 0 (Δb ▸ loopTy ▸[ minv ∷ [] ] compTy X (var 0) (bvar 0 2) (bvar 0 3) (bvar 0 1))
    -- a companion one level too high: a 4-cell on the companion's source
    -- (its source is a 2-cell whisker, not BK 0 2's, so the shape fails)
    ∷ sideOf μ 0 (Δb ▸ loopTy ▸[ minv ∷ [] ]
                    arr (compTy X (var 0) (bvar 0 2) (bvar 0 4) (bvar 0 1))
                        (w1 X (var 0) (bvar 0 2) (bvar 0 4) (bvar 0 1)) (w1 X (var 0) (bvar 0 2) (bvar 0 4) (bvar 0 1)))
    -- whiskered by a, not by the structure map p
    ∷ sideOf μ 0 (Δb ▸ loopTy ▸[ minv ∷ [] ] compTy X (var 0) (bvar 0 2) (bvar 0 4) (bvar 0 2))
    ∷ []) ≡ (false ∷ false ∷ false ∷ false ∷ false ∷ [])
_ = refl

-- rec_y at c_l, uni and uni_y wait on C1d (2).
_ : sideOf recY 5 Δl ∷ sideOf uni 0 Δl ∷ sideOf uniY 2 Δl ∷ sideOf uniY 4 Δl ∷ [] ≡ false ∷ false ∷ false ∷ false ∷ []
_ = refl
