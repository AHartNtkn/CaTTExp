------------------------------------------------------------------------
-- Eilenberg–Kelly closed structure as unary kernel heads
-- (ledger S40(j), notes/residuals-unary.md §3.4, worked examples 3–4).
--
-- Under S2^cl the residuals' structure maps are unary head instances
-- whose side condition runs the biclosed checker. Here, with the
-- existing mm heads (CaTTExp.Binder.Multimap, the unary-entry fragment
-- of ccoh), we check that
--  * internal composition L : Y\Z → (X\Y)\(X\Z) is a kernel 1-cell
--    (an mm instance with empty Φ), and
--  * functoriality A\g : A\C → A\C′ for a kernel 1-cell g : C → C′ is a
--    kernel 1-cell (an mm instance over Φ = (g)).
-- Every statement is `refl`. Type-checked locally with Agda 2.6.3.
--
-- Not covered (the S40(j) work left): cells between such heads whose
-- boundaries are kernel composites of heads, e.g. A\(g ∘ h) ≅ A\g ∘ A\h
-- with the right side the kernel composite of two mm instances. mmc
-- types boundaries only as canonical heads on variables, so this needs
-- the readback of notes/residuals-unary.md §3.2–3.3 in the side
-- condition.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Multimap
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Embed using (extend)
import CaTTExp.Gray.Biclosed.Syntax as GB

module CaTTExp.Binder.ClosedExamples where

𝕊 : Signature
𝕊 = extend P.∅ (multimapBinders P.K)

open Signature 𝕊
open GMInterface K using (_⊗ᵗ_; _\\ᵗ_; _//ᵗ_; mmApp)
open import CaTTExp.Binder.Typing 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark

inferTy : Ctx → Tm → Maybe Ty
inferTy Γ t = infer Γ t >>= λ r → just (fst r)

wellTyped : Ctx → Tm → Bool
wellTyped Γ t with ctx? Γ | inferTy Γ t
... | just w | just A = is-just (checkTy (sizeTy A) Γ w A)
... | _      | _      = false

x y z : Tm
x = var 0
y = var 1
z = var 2

o0 o1 o2 o3 : GB.Fm
o0 = GB.obj 0
o1 = GB.obj 1
o2 = GB.obj 2
o3 = GB.obj 3

------------------------------------------------------------------------
-- Internal composition L : Y\Z → (X\Y)\(X\Z), atoms X = 0, Y = 1, Z = 2.

-- e^ℓ_{Y,Z} ∘ (e^ℓ_{X,Y}, 1) : (X, X\Y, Y\Z ▸ Z)
ev2 : GB.Tm
ev2 = GB.comp (GB.eL o1 o2) (GB.eL o0 o1 ∷ GB.idt (o1 GB.\\ o2) ∷ [])

-- curry X: (X\Y, Y\Z ▸ X\Z); template A = obj 0, Φ = (obj 1, obj 2), C = obj 3
cur1 : GB.Tm
cur1 = GB.here (GB.tmpl (GB.evLR (o1 ∷ o2 ∷ []) o0 o3) 2 GB.inv 0) GB.gc
               (o0 ∷ (o0 GB.\\ o1) ∷ (o1 GB.\\ o2) ∷ o2 ∷ []) (ev2 ∷ [])

-- curry X\Y: (Y\Z ▸ (X\Y)\(X\Z))
Lt : GB.Tm
Lt = GB.here (GB.tmpl (GB.evLR (o1 ∷ []) o0 o2) 1 GB.inv 0) GB.gc
             ((o0 GB.\\ o1) ∷ (o1 GB.\\ o2) ∷ (o0 GB.\\ o2) ∷ []) (cur1 ∷ [])

ΓL : Ctx
ΓL = ε ▸ ⋆ ▸ ⋆ ▸ ⋆

L-ty : inferTy ΓL (mmApp (mmi 3 [] Lt) (⟨⟩ ,ₛ x ,ₛ y ,ₛ z))
     ≡ just (arr ⋆ (y \\ᵗ z) ((x \\ᵗ y) \\ᵗ (x \\ᵗ z)))
L-ty = refl

L-wf : wellTyped ΓL (mmApp (mmi 3 [] Lt) (⟨⟩ ,ₛ x ,ₛ y ,ₛ z)) ≡ true
L-wf = refl

------------------------------------------------------------------------
-- Functoriality A\g : A\C → A\C′ for g : C → C′, atoms A = 0, C = 1, C′ = 2.

Γg : Ctx
Γg = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ y z

Φg : GB.Ctx
Φg = GB.op ((o1 ∷ []) GB.▸ o2) ∷ []

-- g ∘ e^ℓ_{A,C} : (A, A\C ▸ C′)
gev : GB.Tm
gev = GB.comp (GB.var 0) (GB.eL o0 o1 ∷ [])

-- curry A: (A\C ▸ A\C′)
Ag : GB.Tm
Ag = GB.here (GB.tmpl (GB.evLR (o1 ∷ []) o0 o2) 1 GB.inv 0) GB.gc
             (o0 ∷ (o0 GB.\\ o1) ∷ o2 ∷ []) (gev ∷ [])

Ag-ty : inferTy Γg (mmApp (mmi 3 Φg Ag) (⟨⟩ ,ₛ x ,ₛ y ,ₛ z ,ₛ var 3))
      ≡ just (arr ⋆ (x \\ᵗ y) (x \\ᵗ z))
Ag-ty = refl

Ag-wf : wellTyped Γg (mmApp (mmi 3 Φg Ag) (⟨⟩ ,ₛ x ,ₛ y ,ₛ z ,ₛ var 3)) ≡ true
Ag-wf = refl
