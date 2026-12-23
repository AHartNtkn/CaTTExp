------------------------------------------------------------------------
-- (SLOT-coh) in the integrated kernel (former kh; notes/slot-coherence.md):
-- a nest instance type-checks, its head is inv under the kernel's mark
-- judgment (DES gives its inverse), and the planar reordering is
-- refused. All by refl.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Kernel
open import CaTTExp.Binder.Syntax K KF
import CaTTExp.Binder.Des as Des

module CaTTExp.KernelSlotCohExamples where

lstT : List Tm → Tm
lstT = MMC.lstT

actT : List Tm → List Tm → Tm → List Tm → Tm → Tm
actT = MMC.actT

cmp : Tm → Tm → Tm → Tm → Tm → Tm
cmp A B C f g = MMC.comp f (arr ⋆ A B) C g

b : Nat → Tm
b = bvar 0

-- Π = (A B C D : ⋆, f : B → C, g : C → D); nest's functoriality case
-- ⟪A, f ; g⟫ ⇒ ⟪A, f⟫ ; ⟪A, g⟫.
Π : Ctx
Π = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (b 1) (b 2) ▸ arr ⋆ (b 2) (b 3)

src tgt mid lhs rhs : Tm
src = lstT (b 0 ∷ b 1 ∷ [])
mid = lstT (b 0 ∷ b 2 ∷ [])
tgt = lstT (b 0 ∷ b 3 ∷ [])
lhs = actT (b 0 ∷ []) (b 1 ∷ []) (b 3) [] (cmp (b 1) (b 2) (b 3) (b 4) (b 5))
rhs = cmp src mid tgt (actT (b 0 ∷ []) (b 1 ∷ []) (b 2) [] (b 4)) (actT (b 0 ∷ []) (b 2 ∷ []) (b 3) [] (b 5))

nestA : Ty
nestA = arr (arr ⋆ src tgt) lhs rhs

Γ : Ctx
Γ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 1) (var 2) ▸ arr ⋆ (var 2) (var 3)

σ : Sub
σ = ⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2 ,ₛ var 3 ,ₛ var 4 ,ₛ var 5

nestK : Tm
nestK = bnd kh 0 (Π ▸ nestA) σ

-- The same type read in Γ.
src′ tgt′ lhs′ rhs′ : Tm
src′ = lstT (var 0 ∷ var 1 ∷ [])
tgt′ = lstT (var 0 ∷ var 3 ∷ [])
lhs′ = actT (var 0 ∷ []) (var 1 ∷ []) (var 3) [] (cmp (var 1) (var 2) (var 3) (var 4) (var 5))
rhs′ = cmp src′ (lstT (var 0 ∷ var 2 ∷ [])) tgt′ (actT (var 0 ∷ []) (var 1 ∷ []) (var 2) [] (var 4))
         (actT (var 0 ∷ []) (var 2 ∷ []) (var 3) [] (var 5))

nest-type : tyOf Γ nestK ≡ just (arr (arr ⋆ src′ tgt′) lhs′ rhs′)
nest-type = refl

-- inv: (DES)'s left inverse of the head type-checks.
nestInv : Tm
nestInv = bnd (kd (Des.linv 2)) 0 ε (⟨⟩ ,ₛ src′ ,ₛ tgt′ ,ₛ lhs′ ,ₛ rhs′ ,ₛ nestK)

nest-inv : tyOf Γ nestInv ≡ just (arr (arr ⋆ src′ tgt′) rhs′ lhs′)
nest-inv = refl

-- A non-coherence 2-cell in the same position has no inverse: with a
-- 2-cell variable θ : lhs′ ⇒ rhs′ in place of the head, DES refuses.
Γθ : Ctx
Γθ = Γ ▸ arr (arr ⋆ src′ tgt′) lhs′ rhs′

no-inv : is-just (tyOf Γθ (bnd (kd (Des.linv 2)) 0 ε (⟨⟩ ,ₛ src′ ,ₛ tgt′ ,ₛ lhs′ ,ₛ rhs′ ,ₛ var 6))) ≡ false
no-inv = refl

-- The planar reordering: Π₂ = (x Z : ⋆, a c : ⟪⟫ → x, h : ⟪x, x⟫ → Z).
e₀ xx : Tm
e₀ = lstT []
xx = lstT (b 0 ∷ b 0 ∷ [])

Π₂ : Ctx
Π₂ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ e₀ (b 0) ▸ arr ⋆ e₀ (b 0) ▸ arr ⋆ xx (b 1)

hac hca : Tm
hac = cmp e₀ xx (b 1) (cmp e₀ (b 0) xx (b 3) (actT [] [] (b 0) (b 0 ∷ []) (b 2))) (b 4)
hca = cmp e₀ xx (b 1) (cmp e₀ (b 0) xx (b 2) (actT [] [] (b 0) (b 0 ∷ []) (b 3))) (b 4)

reorder : kside kh 0 (Π₂ ▸ arr (arr ⋆ e₀ (b 1)) hac hac) ∷ kside kh 0 (Π₂ ▸ arr (arr ⋆ e₀ (b 1)) hac hca) ∷ []
        ≡ true ∷ false ∷ []
reorder = refl

-- With an inv cell: Πc = (B C : ⋆, f g : B → C, α : f ⇒ g inv, A : ⋆);
-- ⟪A, f⟫ ⇒ ⟪A, g⟫ is an instance. Its argument for α must be inv.
Πc : Ctx
Πc = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (b 0) (b 1) ▸ arr ⋆ (b 0) (b 1)
       ▸[ minv ∷ [] ] arr (arr ⋆ (b 0) (b 1)) (b 2) (b 3) ▸ ⋆

cellA : Ty
cellA = arr (arr ⋆ (lstT (b 5 ∷ b 0 ∷ [])) (lstT (b 5 ∷ b 1 ∷ [])))
            (actT (b 5 ∷ []) (b 0 ∷ []) (b 1) [] (b 2)) (actT (b 5 ∷ []) (b 0 ∷ []) (b 1) [] (b 3))

Γc Γcu : Ctx
Γc  = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ arr ⋆ (var 0) (var 1)
        ▸[ minv ∷ [] ] arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3) ▸ ⋆
Γcu = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ arr ⋆ (var 0) (var 1)
        ▸ arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3) ▸ ⋆

σc : Sub
σc = ⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2 ,ₛ var 3 ,ₛ var 4 ,ₛ var 5

cell-kernel : is-just (tyOf Γc (bnd kh 0 (Πc ▸ cellA) σc)) ∷ is-just (tyOf Γcu (bnd kh 0 (Πc ▸ cellA) σc)) ∷ []
            ≡ true ∷ false ∷ []
cell-kernel = refl

-- The rewriting form (notes/slot-coherence.md §2.5), at the cylinder of
-- (x y : ⋆, c : ⟪⟫ → x, g : x → y). Entries: 0 x₀, 1 x₁, 2 y₀, 3 y₁,
-- 4 eₓ, 5 e_y, 6 c₀, 7 g₀, 8 c₁, 9 g₁, 10 s_c : c₁ ⇒ eₓ ∘ c₀ (inv),
-- 11 s_g : g₁ ∘ eₓ ⇒ e_y ∘ g₀ (inv). The head is the (HR) comparison
-- g₁ ∘ c₁ ⇒ e_y ∘ g₀ ∘ c₀; read at the context of the same shape.
module CylK (v : Nat → Tm) where
  cylT : Ctx
  cylT = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (v 0) (v 1) ▸ arr ⋆ (v 2) (v 3)
           ▸ arr ⋆ e₀ (v 0) ▸ arr ⋆ (v 0) (v 2) ▸ arr ⋆ e₀ (v 1) ▸ arr ⋆ (v 1) (v 3)
           ▸[ minv ∷ [] ] arr (arr ⋆ e₀ (v 1)) (v 8) (cmp e₀ (v 0) (v 1) (v 6) (v 4))
           ▸[ minv ∷ [] ] arr (arr ⋆ (v 0) (v 3)) (cmp (v 0) (v 1) (v 3) (v 4) (v 9)) (cmp (v 0) (v 2) (v 3) (v 7) (v 5))

  hrK : Ty
  hrK = arr (arr ⋆ e₀ (v 3)) (cmp e₀ (v 1) (v 3) (v 8) (v 9))
            (cmp e₀ (v 2) (v 3) (cmp e₀ (v 0) (v 2) (v 6) (v 7)) (v 5))

module CB = CylK b
module CV = CylK var

σcyl : Sub
σcyl = ⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2 ,ₛ var 3 ,ₛ var 4 ,ₛ var 5 ,ₛ var 6 ,ₛ var 7 ,ₛ var 8 ,ₛ var 9 ,ₛ var 10 ,ₛ var 11

cyl-kernel : kside kh 0 (CB.cylT ▸ CB.hrK) ∷ is-just (tyOf CV.cylT (bnd kh 0 (CB.cylT ▸ CB.hrK) σcyl)) ∷ []
           ≡ true ∷ true ∷ []
cyl-kernel = refl

cyl-type : tyOf CV.cylT (bnd kh 0 (CB.cylT ▸ CB.hrK) σcyl) ≡ just CV.hrK
cyl-type = refl
