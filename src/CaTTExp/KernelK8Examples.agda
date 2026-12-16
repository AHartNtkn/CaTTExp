------------------------------------------------------------------------
-- Initial models whose operations have finite-limit sources, in the
-- integrated kernel (CaTTExp.Kernel; ledger S77(k), seam K-I16).
-- Spec §9.3 lets the sort X occur in an operation's source under a
-- finite limit. The kernel's BREP takes a source that is a sort, is
-- free of Δ, or is lim_{Θ′}(θ′) with object components again such
-- sources and other components free of Δ or coherences over sorts
-- (CaTTExp.Binder.Brep, `srcK`). Every statement is `refl` on the
-- kernel's certified checker.
--
--   * binary trees, μ(X, leaf : ⊤ → X, node : X × X → X), form;
--   * μ(X, i : A → X, o : Ar(X) → X) with Ar(X) = lim{x y f | X, X,
--     id(X)} forms (22-trunc:152 of the native checker's vignettes);
--   * μ(X, e : X → X, node : lim{a c f | X, X, e} → X), a source over
--     an operation of Δ, is rejected (13-trees:72), and so is
--     o : (X → X) → X written through a limit whose arrow component is
--     an operation (the same check);
--   * the cone rule at a node : X × X → X is still rejected (its
--     cylinder needs the source action of X × X: seam K-I17).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Kernel
open import CaTTExp.Binder.Syntax K KF
open import CaTTExp.Binder.Brep using (brep; kAll; kCone; pt)

module CaTTExp.KernelK8Examples where

tag : Ty → Tm → Ty
tag A t = arr A t t

-- ⊤ = lim_ε.
one : Tm
one = bnd (kb (brep kAll P.ε)) 0 ε ⟨⟩

Θ2 Θar : P.Ctx
Θ2  = P.ε P.▸ P.⋆ P.▸ P.⋆
Θar = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (P.var 0) (P.var 1)

-- The sort X of a μ telescope, seen one binder deeper (inside the
-- telescope of a source limit).
X′ : Tm
X′ = bvar 1 0

prodXX : Tm
prodXX = bnd (kb (brep kAll Θ2)) 0 (ε ▸ tag ⋆ X′ ▸ tag ⋆ X′) ⟨⟩

idX′ : Tm
idX′ = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ X′)

arX : Tm
arX = bnd (kb (brep kAll Θar)) 0 (ε ▸ tag ⋆ X′ ▸ tag ⋆ X′ ▸ tag (arr ⋆ X′ X′) idX′) ⟨⟩

-- μ(Δ) = ∀ at pt with θ = X.
mu : Ctx → Tm
mu Δ = bnd (kb (brep kAll pt)) 0 (Δ ▸ tag ⋆ (bvar 0 0)) ⟨⟩

------------------------------------------------------------------------
-- Binary trees.

Δtree : Ctx
Δtree = ε ▸ ⋆ ▸ arr ⋆ one (bvar 0 0) ▸ arr ⋆ prodXX (bvar 0 0)

_ : tyOf ε (mu Δtree) ≡ just ⋆
_ = refl

------------------------------------------------------------------------
-- Ar(X) as a source (Γ = (A : ⋆)).

ΓA : Ctx
ΓA = ε ▸ ⋆

ΔarM : Ctx
ΔarM = ε ▸ ⋆ ▸ arr ⋆ (var 0) (bvar 0 0) ▸ arr ⋆ arX (bvar 0 0)

_ : tyOf ΓA (mu ΔarM) ≡ just ⋆
_ = refl

------------------------------------------------------------------------
-- Rejected: a source limit whose arrow component is an operation e.

e′ : Tm
e′ = bvar 1 1

arE : Tm
arE = bnd (kb (brep kAll Θar)) 0 (ε ▸ tag ⋆ X′ ▸ tag ⋆ X′ ▸ tag (arr ⋆ X′ X′) e′) ⟨⟩

ΔarE : Ctx
ΔarE = ε ▸ ⋆ ▸ arr ⋆ (bvar 0 0) (bvar 0 0) ▸ arr ⋆ arE (bvar 0 0)

_ : tyOf ε (mu ΔarE) ≡ nothing
_ = refl

-- the same limit with id(X) for e forms
ΔarI : Ctx
ΔarI = ε ▸ ⋆ ▸ arr ⋆ (bvar 0 0) (bvar 0 0) ▸ arr ⋆ arX (bvar 0 0)

_ : tyOf ε (mu ΔarI) ≡ just ⋆
_ = refl

------------------------------------------------------------------------
-- The cone rule at binary trees is not in the kernel yet (K-I17): its
-- side condition rejects every telescope over Δtree, because node's
-- cylinder needs X × X's action on maps.

_ : MMC.side (brep kCone pt) 0 (Δtree ▸ tag ⋆ (bvar 0 0)) ≡ false
_ = refl

-- control: with node : X → X in place of X × X → X the same side
-- condition holds
_ : MMC.side (brep kCone pt) 0
      (ε ▸ ⋆ ▸ arr ⋆ one (bvar 0 0) ▸ arr ⋆ (bvar 0 0) (bvar 0 0) ▸ tag ⋆ (bvar 0 0)) ≡ true
_ = refl
