-- Twist controls for η over a lax pullback (seam K-I21): the exported
-- check (probes/KC04Eta.agda, 04-limits.ktt:79) holds, and two twisted claims fail.
module probes.EtaTwist where

open import CaTTExp.Prelude
open import CaTTExp.Kernel
open import CaTTExp.Binder.Syntax K KF
import CaTTExp.Pure as P
open import CaTTExp.Binder.Brep using (brep; kLam)
open import probes.KC04Eta

-- the claim reversed (h ⇒ Λ(cone of h))
tw-rev : Bool
tw-rev = checks f0c1-Γ f0c1-t (arr (arr ⋆ (var 0) f0n22) (var 6) f0n49)

-- the first arrow's component replaced by the second's
lamTw : Tm
lamTw = (bnd (kb (brep kLam (((((P.ε P.▸ P.⋆) P.▸ P.⋆) P.▸ P.⋆) P.▸ (P.arr P.⋆ (P.var 0) (P.var 1))) P.▸ (P.arr P.⋆ (P.var 2) (P.var 1))))) 0 (((((((((((ε ▸ (arr ⋆ (var 1) (var 1))) ▸ (arr ⋆ (var 3) (var 3))) ▸ (arr ⋆ (var 2) (var 2))) ▸ (arr (arr ⋆ (var 1) (var 3)) (var 4) (var 4))) ▸ (arr (arr ⋆ (var 2) (var 3)) (var 5) (var 5))) ▸ (arr ⋆ (var 0) (var 0))) ▸ (arr (arr ⋆ (var 0) (var 1)) f0n25 f0n25)) ▸ (arr (arr ⋆ (var 0) (var 3)) f0n27 f0n27)) ▸ (arr (arr ⋆ (var 0) (var 2)) f0n29 f0n29)) ▸ (arr (arr (arr ⋆ (var 0) (var 3)) f0n27 f0n30) f0n48 f0n48)) ▸ (arr (arr (arr ⋆ (var 0) (var 3)) f0n27 f0n42) f0n48 f0n48)) ⟨⟩)

tw-body : Bool
tw-body = checks f0c1-Γ f0c1-t (arr (arr ⋆ (var 0) f0n22) lamTw (var 6))

ok : Bool
ok = checks f0c1-Γ f0c1-t f0c1-A

result : (ok ∷ tw-rev ∷ tw-body ∷ []) ≡ (true ∷ false ∷ false ∷ [])
result = refl
