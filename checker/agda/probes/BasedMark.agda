-- Ledger S82, D3: object marks of a sort over a base (spec §9.3, Marks).
-- The initial model of Δ is B itself, B a variable. The integrated
-- kernel reads the mark grpd_1 of the based sort X as absolute, both on
-- μΔ and, inside Δ, on X. So it accepts an inv cell built from an
-- arbitrary 2-cell f of B. The list `r` pins that DEFECT. After the
-- repair its entries 2 and 4 must be false (or the marked Δ rejected).
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Kernel
open import CaTTExp.Binder.Syntax K KF
open import CaTTExp.Binder.Brep using (brep; kAll; kLam; pt)
module probes.BasedMark where
tag : Ty → Tm → Ty
tag A t = arr A t t
one X BB : Tm
one = bnd (kb (brep kAll P.ε)) 0 ε ⟨⟩
X = bvar 0 0
BB = var 0
cmp : Tm → Tm → Tm → Tm → Tm → Tm
cmp S Y Z x q =
  coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3))
      (arr ⋆ (var 0) (var 3)) (⟨⟩ ,ₛ S ,ₛ Y ,ₛ x ,ₛ Z ,ₛ q)
idm : Tm → Tm
idm S = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ S)
-- (B, x y : ⊤ → B, f : x ⇒ y unmarked)
Γ : Ctx
Γ = ε ▸ ⋆ ▸ arr ⋆ one (var 0) ▸ arr ⋆ one (var 0) ▸ arr (arr ⋆ one (var 0)) (var 1) (var 2)
-- X (marks ms) over B with i : B → X, i ; p ≅ 1_B
Δ : List Mark → Ctx
Δ ms = ε ▸[ ms ] ⋆ ▸ arr ⋆ X BB ▸ arr ⋆ BB X ▸[ minv ∷ [] ] arr (arr ⋆ BB BB) (cmp BB X BB (bvar 0 2) (bvar 0 1)) (idm BB)
mu : List Mark → Tm
mu ms = bnd (kb (brep kAll pt)) 0 (Δ ms ▸ tag ⋆ X) ⟨⟩
-- f ▹ i, a 2-cell into X
rw : Tm → Tm → Tm → Tm → Tm → Tm → Tm
rw S Y a b r q = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ arr ⋆ (var 0) (var 1) ▸ arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3) ▸ ⋆ ▸ arr ⋆ (var 1) (var 5))
   (arr (arr ⋆ (var 0) (var 5)) (cmp (var 0) (var 1) (var 5) (var 2) (var 6)) (cmp (var 0) (var 1) (var 5) (var 3) (var 6)))
   (⟨⟩ ,ₛ S ,ₛ Y ,ₛ a ,ₛ b ,ₛ r ,ₛ X ,ₛ q)
lam : List Mark → Tm
lam ms = bnd (kb (brep kLam pt)) 0
   (Δ ms ▸ tag ⋆ X ▸ tag ⋆ one ▸ tag (arr (arr ⋆ one X) (cmp one BB X (var 1) (bvar 0 2)) (cmp one BB X (var 2) (bvar 0 2)))
                                    (rw one BB (var 1) (var 2) (var 3) (bvar 0 2))) ⟨⟩
r : List Bool
r = is-just (tyOf Γ (mu (mgrpd 1 ∷ []))) ∷ mark Γ (mgrpd 1) (mu (mgrpd 1 ∷ []))
  ∷ is-just (tyOf Γ (lam (mgrpd 1 ∷ []))) ∷ mark Γ minv (lam (mgrpd 1 ∷ []))
  ∷ is-just (tyOf Γ (lam [])) ∷ mark Γ minv (lam []) ∷ []

-- μ typed; μ grpd_1 (DEFECT); Λ(f ▹ i) typed; Λ(f ▹ i) inv (DEFECT);
-- the same without the mark: typed, not inv.
_ : r ≡ true ∷ true ∷ true ∷ true ∷ true ∷ false ∷ []
_ = refl
