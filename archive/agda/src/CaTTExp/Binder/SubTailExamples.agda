------------------------------------------------------------------------
-- CaTTExp.Binder.SubTail instantiated as CaTTExp.Binder.SubOnlyExamples
-- (CaTT + SUB over one constant ⊤ : ⋆, under MarksBG). Every check is
-- `refl`.
--
--   * (SUB-grpd) is gone: Core(L) := Sub(L; ; inv) does not carry the
--     grpd_1 atom under markT (it did under SubOnly's mark), and a
--     grpd-marked variable still does.
--   * (SUB-tail) holds: for θ : u ⇒ v between maps Y → Core(L), θ is
--     inv, with the atom absent; so is θ ▹ ι.
--   * Negative controls: a 2-cell between maps Y → L is not inv, and a
--     2-cell into Loc(L) := Sub(L; [inv]; ∅) is not inv (no tail), over
--     any domain. SUB-mark's domain check: θ ▹ ι into Loc(L) is inv over
--     the point ⊤ and not over Y.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.FullBGExamples using (𝕊₀; ccV; NK; ⊤c)
open import CaTTExp.Binder.Sub using (SKind)

module CaTTExp.Binder.SubTailExamples where

open import CaTTExp.Binder.SubTail 𝕊₀ (λ _ → tt) (λ _ → true) ccV
import CaTTExp.Binder.Syntax as NSyn
open NSyn NK SKind
open SC using (tag; subOf; iotaOf; wh)

one : Tm
one = cst ⊤c

Γ : Ctx
Γ = ε ▸ ⋆ ▸[ mgrpd 1 ∷ [] ] ⋆ ▸ ⋆ ▸ arr ⋆ (var 1) (var 0) ▸ arr ⋆ (var 2) (var 0)

L G : Tm
L = var 0
G = var 1

TbC TbL : Ctx
TbC = ε ▸ tag ⋆ one ▸ tag ⋆ L ▸[ minv ∷ [] ] tag ⋆ L
TbL = ε ▸ tag ⋆ one ▸ tag ⋆ L ▸[ minv ∷ [] ] tag ⋆ one ▸ tag ⋆ L

CoreL ιC LocL : Tm
CoreL = subOf 0 TbC
ιC    = iotaOf 0 TbC
LocL  = subOf 1 TbL

-- (SUB-grpd) gone: the atom is withheld from Core(L) (SubOnly gave it),
-- a declared grpd_1 variable keeps it
_ : markT Γ (mgrpd 1) CoreL ∷ SO.mark Γ (mgrpd 1) CoreL ∷ markT Γ (mgrpd 1) G ∷ []
  ≡ false ∷ true ∷ true ∷ []
_ = refl

-- cells into an object S over a generic Y : ⋆ (var 5): u, v : Y → S, θ : u ⇒ v
cellsInto : Tm → Ctx
cellsInto S = Γ ▸ ⋆ ▸ arr ⋆ (var 5) S ▸ arr ⋆ (var 5) S ▸ arr (arr ⋆ (var 5) S) (var 6) (var 7)

θ : Tm
θ = var 8

θι : Tm
θι = wh θ (arr (arr ⋆ (var 5) CoreL) (var 6) (var 7)) L ιC

-- (SUB-tail): θ into Core(L) is inv, and so is θ ▹ ι
_ : markT (cellsInto CoreL) minv θ ∷ markT (cellsInto CoreL) minv θι ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- negative controls: into L, and into Loc(L) (no tail)
_ : markT (cellsInto L) minv θ ∷ markT (cellsInto LocL) minv θ ∷ [] ≡ false ∷ false ∷ []
_ = refl

-- cells into S over the point ⊤ (the constant): u, v : ⊤ → S, θ : u ⇒ v
pointsInto : Tm → Ctx
pointsInto S = Γ ▸ arr ⋆ one S ▸ arr ⋆ one S ▸ arr (arr ⋆ one S) (var 5) (var 6)

θp : Tm
θp = var 7

ιL : Tm
ιL = iotaOf 1 TbL

-- SUB-mark at Loc(L): θ ▹ ι is inv over ⊤, not over Y; bare θ is not
-- inv over ⊤ either (only the missing tail matters for θ itself)
_ : markT (pointsInto LocL) minv (wh θp (arr (arr ⋆ one LocL) (var 5) (var 6)) L ιL)
  ∷ markT (cellsInto LocL) minv (wh θ (arr (arr ⋆ (var 5) LocL) (var 6) (var 7)) L ιL)
  ∷ markT (pointsInto LocL) minv θp ∷ []
  ≡ true ∷ false ∷ false ∷ []
_ = refl
