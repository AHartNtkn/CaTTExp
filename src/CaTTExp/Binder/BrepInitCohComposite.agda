------------------------------------------------------------------------
-- J1 and J2 at 2-cells with composite boundaries, and η at cells of
-- dimension 3 and 4 over such 2-cells, over BREP with its
-- coherence formers (ledger S52 (b3)): the translation of
-- CaTTExp.Binder.BrepInit with BrepCoh's β–η triangles and the laws of
-- η and β. `checks` lists, for each example, `agree` (INIT's checker
-- types the INIT term at A, BrepCoh's certified checker types the
-- translation at exactly tr A, CaTTExp.Binder.BrepInitCohExamples).
-- These Bools are too expensive for `refl` in 15 GB as a whole: they
-- are evaluated by the compiled GHC run tools/agda-run/BrepCompositeRun
-- (all 35 true, 2026-12-16); the refl tests here are J1 at z ⇒ z ; s
-- and η at a 3-cell over f ⇒ f ; g.
--
-- J1 at a composite source uses the reverse triangle and η's law; at a
-- composite target, the forward triangle and the inverse law of the
-- target's two cylinders (CaTTExp.Binder.CylInv, from β's law
-- β⁻ ; β ⇒ id); at both, both. J2 (uni) over each telescope uses J1 at
-- the variable model inside its cone rule.
--
-- Examples: a composite target over a parameter source (z ⇒ z ; s),
-- a composite source there (z ; s ⇒ z, J2 here; η and J1 are in
-- BrepInitCohExamples), over a sort source a composite source
-- (f ; g ⇒ f), a composite target (f ⇒ f ; g), both (f ; g ⇒ g ; f),
-- identities (id_X ⇒ f, f ⇒ id_X), a ternary composite, a nested
-- composite, and a composite with an untouched edge (id_⊤); then η at
-- 3-cells d : c ⇛ c and d : c ⇛ c′ over z ; s ⇒ z, d : a ⇛ a over
-- f ; g ⇒ f, f ; g ⇒ g ; f and f ⇒ f ; g, and at 4-cells on two of them
-- (J1/J2 at the 3-cells: CaTTExp.Binder.BrepInitJ1Cell).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Init using (Former; μ; η; rec; recY; uni; uniY)
import CaTTExp.Binder.InitExamples as IE
open import CaTTExp.Binder.BrepInitCohExamples

module CaTTExp.Binder.BrepInitCohComposite where

open IE using (NK; ⊤c)
import CaTTExp.Binder.Syntax NK Former as S
open CompositeSource using (Δc′)

idc : S.Tm → S.Tm
idc x = S.coh (S.ε S.▸ S.⋆) (S.arr S.⋆ (S.var 0) (S.var 0)) (S.⟨⟩ S.,ₛ x)
Δc : S.Ctx
Δc = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ one X S.▸ S.arr S.⋆ X X
       S.▸ S.arr (S.arr S.⋆ one X) (S.bvar 0 1) (cmp one X X (S.bvar 0 1) (S.bvar 0 2))
Δfg : S.Ctx
Δfg = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ X X S.▸ S.arr S.⋆ X X
        S.▸ S.arr (S.arr S.⋆ X X) (cmp X X X (S.bvar 0 1) (S.bvar 0 2)) (cmp X X X (S.bvar 0 2) (S.bvar 0 1))
Δu : S.Ctx
Δu = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ X X S.▸ S.arr (S.arr S.⋆ X X) (idc X) (S.bvar 0 1)
-- (X, f, g : X → X, a : f ; g ⇒ f)
Δfs : S.Ctx
Δfs = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ X X S.▸ S.arr S.⋆ X X
        S.▸ S.arr (S.arr S.⋆ X X) (cmp X X X (S.bvar 0 1) (S.bvar 0 2)) (S.bvar 0 1)
-- (X, f, g : X → X, a : f ⇒ f ; g)
Δft : S.Ctx
Δft = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ X X S.▸ S.arr S.⋆ X X
        S.▸ S.arr (S.arr S.⋆ X X) (S.bvar 0 1) (cmp X X X (S.bvar 0 1) (S.bvar 0 2))
-- (X, f : X → X, u : f ⇒ id_X)
Δu′ : S.Ctx
Δu′ = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ X X S.▸ S.arr (S.arr S.⋆ X X) (S.bvar 0 1) (idc X)

-- (X, f, g, h : X → X, a : f ⇒ f ; g ; h), a ternary composite
PC3 : S.Ctx
PC3 = S.ε S.▸ S.⋆ S.▸ S.⋆ S.▸ S.arr S.⋆ (S.var 0) (S.var 1) S.▸ S.⋆ S.▸ S.arr S.⋆ (S.var 1) (S.var 3)
        S.▸ S.⋆ S.▸ S.arr S.⋆ (S.var 3) (S.var 5)
Δ3 : S.Ctx
Δ3 = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ X X S.▸ S.arr S.⋆ X X S.▸ S.arr S.⋆ X X
       S.▸ S.arr (S.arr S.⋆ X X) (S.bvar 0 1)
                 (S.coh PC3 (S.arr S.⋆ (S.var 0) (S.var 5))
                        (S.⟨⟩ S.,ₛ X S.,ₛ X S.,ₛ S.bvar 0 1 S.,ₛ X S.,ₛ S.bvar 0 2 S.,ₛ X S.,ₛ S.bvar 0 3))
-- (X, f, g, h : X → X, a : (f ; g) ; h ⇒ f), a nested composite (an edge
-- of the outer composite is itself a composite)
Δn : S.Ctx
Δn = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ X X S.▸ S.arr S.⋆ X X S.▸ S.arr S.⋆ X X
       S.▸ S.arr (S.arr S.⋆ X X) (cmp X X X (cmp X X X (S.bvar 0 1) (S.bvar 0 2)) (S.bvar 0 3)) (S.bvar 0 1)
-- (X, z : ⊤ → X, a : z ⇒ id_⊤ ; z), an untouched edge (id_⊤) before a
-- touched one
Δi : S.Ctx
Δi = S.ε S.▸ S.⋆ S.▸ S.arr S.⋆ one X
       S.▸ S.arr (S.arr S.⋆ one X) (S.bvar 0 1) (cmp one one X (idc one) (S.bvar 0 1))

-- J1 at the cell (entry y), J2, and η, over Δ with the variable model.
j1 j2 : S.Ctx → Nat → Bool
j1 Δ y = agree (S.openTel 0 Δ) (S.bnd recY y Δ (S.fresh 0 (S.len Δ)))
j2 Δ _ = agree (uniArgs Δ) (S.bnd uni 0 Δ (S.fresh 0 (S.len Δ + S.len Δ + S.len Δ)))
et : S.Ctx → Nat → Bool
et Δ k = agree S.ε (S.bnd η k Δ S.⟨⟩)

-- Cells of dimension ≥ 3 over corrected 2-cells (η here; J1 and J2 at
-- the 3-cells are checked in CaTTExp.Binder.BrepInitJ1Cell). cT is the type of c : z ; s ⇒ z in Δc′.
cT : S.Ty
cT = S.arr (S.arr S.⋆ one X) (cmp one X X (S.bvar 0 1) (S.bvar 0 2)) (S.bvar 0 1)
-- (X, z, s, c, d : c ⇛ c), a composite source
Δd : S.Ctx
Δd = Δc′ S.▸ S.arr cT (S.bvar 0 3) (S.bvar 0 3)
-- (…, d : c ⇛ c, e : d ⇛ d), a 4-cell
Δd4 : S.Ctx
Δd4 = Δd S.▸ S.arr (S.arr cT (S.bvar 0 3) (S.bvar 0 3)) (S.bvar 0 4) (S.bvar 0 4)
-- (X, z, s, c, c′ : z ; s ⇒ z, d : c ⇛ c′), distinct boundaries
Δd2 : S.Ctx
Δd2 = Δc′ S.▸ cT S.▸ S.arr cT (S.bvar 0 3) (S.bvar 0 4)
-- (X, f, g, a : f ; g ⇒ f, d : a ⇛ a), a sort source
Δe : S.Ctx
Δe = Δfs S.▸ S.arr (S.arr (S.arr S.⋆ X X) (cmp X X X (S.bvar 0 1) (S.bvar 0 2)) (S.bvar 0 1)) (S.bvar 0 3) (S.bvar 0 3)
-- (X, f, g, a : f ; g ⇒ g ; f, d : a ⇛ a), composites on both sides
Δg : S.Ctx
Δg = Δfg S.▸ S.arr (S.arr (S.arr S.⋆ X X) (cmp X X X (S.bvar 0 1) (S.bvar 0 2)) (cmp X X X (S.bvar 0 2) (S.bvar 0 1))) (S.bvar 0 3) (S.bvar 0 3)
-- (X, f, g, a : f ⇒ f ; g, d : a ⇛ a) and a 4-cell on it, a composite target
aT : S.Ty
aT = S.arr (S.arr S.⋆ X X) (S.bvar 0 1) (cmp X X X (S.bvar 0 1) (S.bvar 0 2))
Δt Δt4 : S.Ctx
Δt  = Δft S.▸ S.arr aT (S.bvar 0 3) (S.bvar 0 3)
Δt4 = Δt S.▸ S.arr (S.arr aT (S.bvar 0 3) (S.bvar 0 3)) (S.bvar 0 4) (S.bvar 0 4)

-- The checks, one per (telescope, former).
checks : List Bool
checks = j1 Δc 3 ∷ j2 Δc 0 ∷                       -- z ⇒ z ; s
         j2 Δc′ 0 ∷                                -- z ; s ⇒ z
         et Δfs 3 ∷ j1 Δfs 3 ∷ j2 Δfs 0 ∷          -- f ; g ⇒ f
         et Δft 3 ∷ j1 Δft 3 ∷ j2 Δft 0 ∷          -- f ⇒ f ; g
         et Δfg 3 ∷ j1 Δfg 1 ∷ j1 Δfg 3 ∷ j2 Δfg 0 ∷ -- f ; g ⇒ g ; f
         et Δu 2 ∷ j1 Δu 2 ∷ j2 Δu 0 ∷             -- id_X ⇒ f
         et Δu′ 2 ∷ j1 Δu′ 2 ∷ j2 Δu′ 0 ∷            -- f ⇒ id_X
         et Δ3 4 ∷ j1 Δ3 4 ∷ j2 Δ3 0 ∷               -- f ⇒ f ; g ; h
         et Δn 4 ∷ j1 Δn 4 ∷ j2 Δn 0 ∷               -- (f ; g) ; h ⇒ f
         et Δi 2 ∷ j1 Δi 2 ∷ j2 Δi 0 ∷               -- z ⇒ id_⊤ ; z
         et Δd 4 ∷ et Δd4 5 ∷ et Δd2 5 ∷ et Δe 4 ∷   -- cells of dimension ≥ 3
         et Δg 4 ∷ et Δt 4 ∷ et Δt4 5 ∷ []

-- J1 at z ⇒ z ; s (composite target) by refl (about 7 minutes).
_ : j1 Δc 3 ≡ true
_ = refl

-- η at a 3-cell over f ⇒ f ; g (composite target, a cell after the
-- hole) by refl.
_ : et Δt 4 ≡ true
_ = refl
