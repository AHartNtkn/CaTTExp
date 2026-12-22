------------------------------------------------------------------------
-- (LIFT-inv) in the integrated kernel (CaTTExp.Kernel; spec §3.3,
-- notes/marks-soundness.md §11): FULL's ⟨α⟩ and SUB's ⟨β⟩ on cells
-- are inv when the lifted cell is, through MarksBGL's selected body
-- cells (lamBodies with lamSkip). Every statement is `refl` on the
-- kernel's certified checker and mark judgment.
--
--   * FULL: SubL := Full(L; x. x ; f inv); for points p, p′ of SubL and
--     a cell α : p ; ι ⇒ p′ ; ι (its premise holds by (FULL-mark)),
--     ⟨α⟩ is typed whether or not α is marked, and is inv iff α is
--     marked inv. The map lift ⟨p ; ι⟩ is not marked inv (the clause
--     lifts cells, not maps).
--   * SUB, outside (SUB-cons): Loc(L) = Sub(L; [inv]; ∅) at level 1
--     (component form: the premise is x ▹ β inv for a generic point x)
--     and Sub(L; ; ∅) (empty profile, no premise). ⟨β⟩ is inv iff β is
--     marked inv. Before this clause neither was inv: subFormerMarks
--     marks ⟨β⟩ only when the telescope has the single premise "β inv"
--     ((SUB-cons)), which these do not.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Kernel
open import CaTTExp.Binder.Syntax K KF
open import CaTTExp.Binder.Brep using (brep; kAll)
import CaTTExp.Binder.Full as Fu
import CaTTExp.Binder.Sub as Su

module CaTTExp.KernelLiftExamples where

one : Tm
one = bnd (kb (brep kAll P.ε)) 0 ε ⟨⟩

-- Γ = (L, G grpd_1, W, g : G → L, h : W → L, Y, f : L → Y)
Γ : Ctx
Γ = ε ▸ ⋆ ▸[ mgrpd 1 ∷ [] ] ⋆ ▸ ⋆ ▸ arr ⋆ (var 1) (var 0) ▸ arr ⋆ (var 2) (var 0)
      ▸ ⋆ ▸ arr ⋆ (var 0) (var 5)

L G W g h Y f : Tm
L = var 0
G = var 1
W = var 2
g = var 3
h = var 4
Y = var 5
f = var 6

------------------------------------------------------------------------
-- FULL.

TbF : Ctx
TbF = ε ▸ FC.tag ⋆ one ▸ FC.tag ⋆ L ▸ arr ⋆ one L
        ▸[ minv ∷ [] ] FC.tag (arr ⋆ one Y) (FC.comp (bvar 0 2) (arr ⋆ one L) Y f)

SubL ιF : Tm
SubL = FC.fullOf TbF
ιF   = FC.iotaOf TbF

-- Γ, p p′ : ⊤ → SubL, α : p ; ι ⇒ p′ ; ι (marks ms). The premise of
-- ⟨α⟩ holds by (FULL-mark), as in Binder/FullBGExamples; α need not be
-- inv for ⟨α⟩ to be typed.
hp hp′ : Tm
hp  = FC.comp (var 7) (arr ⋆ one SubL) L ιF
hp′ = FC.comp (var 8) (arr ⋆ one SubL) L ιF

Γα : List Mark → Ctx
Γα ms = Γ ▸ arr ⋆ one SubL ▸ arr ⋆ one SubL ▸[ ms ] arr (arr ⋆ one L) hp hp′

αTy : Ty
αTy = arr (arr ⋆ one L) hp hp′

liftα liftp : Tm
liftα = fullIntroK Fu.kIntro TbF one αTy (var 9)
liftp = fullIntroK Fu.kIntro TbF one (arr ⋆ one L) hp

_ : is-just (tyOf (Γα (minv ∷ [])) liftα) ∷ is-just (tyOf (Γα []) liftα)
  ∷ is-just (tyOf (Γα []) liftp) ∷ []
  ≡ true ∷ true ∷ true ∷ []
_ = refl

-- (FULL-inv): ⟨α⟩ inv iff α inv
_ : mark (Γα (minv ∷ [])) minv liftα ∷ mark (Γα []) minv liftα
  ∷ mark (Γα (minv ∷ [])) minv liftp ∷ []
  ≡ true ∷ false ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- SUB.

introCAt : Su.SKind → Nat → Ctx → Tm → Ty → Tm → Tm → Tm → Tm
introCAt k n Tb V B₀ s t β with SC.baseOf n Tb
... | just b  = bnd (ks k) n (SC.introCTelOf Tb b V B₀ s t β) ⟨⟩
... | nothing = bvar 0 0

TbL TbE : Ctx
TbL = ε ▸ SC.tag ⋆ one ▸ SC.tag ⋆ L ▸[ minv ∷ [] ] SC.tag ⋆ one ▸ SC.tag ⋆ L
TbE = ε ▸ SC.tag ⋆ one ▸ SC.tag ⋆ L ▸ SC.tag ⋆ L

LocL ιL EmpL ιE : Tm
LocL = SC.subOf 1 TbL
ιL   = SC.iotaOf 1 TbL
EmpL = SC.subOf 0 TbE
ιE   = SC.iotaOf 0 TbE

-- Γ, u v : W → S, β : u ▹ ι ⇒ v ▹ ι (β marked with ms)
cellsCtx : Tm → Tm → List Mark → Ctx
cellsCtx S ι ms =
  Γ ▸ arr ⋆ W S ▸ arr ⋆ W S
    ▸[ ms ] arr (arr ⋆ W L) (SC.wh (var 7) (arr ⋆ W S) L ι) (SC.wh (var 8) (arr ⋆ W S) L ι)

βL βE : Tm
βL = introCAt Su.sIntroC 1 TbL W (arr ⋆ W LocL) (var 7) (var 8) (var 9)
βE = introCAt Su.sIntroC 0 TbE W (arr ⋆ W EmpL) (var 7) (var 8) (var 9)

-- typed (Loc(L) needs β inv for its premise; Sub(L; ; ∅) does not)
_ : is-just (tyOf (cellsCtx LocL ιL (minv ∷ [])) βL)
  ∷ is-just (tyOf (cellsCtx EmpL ιE (minv ∷ [])) βE) ∷ is-just (tyOf (cellsCtx EmpL ιE []) βE) ∷ []
  ≡ true ∷ true ∷ true ∷ []
_ = refl

-- (LIFT-inv) for ⟨β⟩ outside (SUB-cons): inv iff β inv
_ : mark (cellsCtx LocL ιL (minv ∷ [])) minv βL
  ∷ mark (cellsCtx EmpL ιE (minv ∷ [])) minv βE ∷ mark (cellsCtx EmpL ιE []) minv βE ∷ []
  ≡ true ∷ true ∷ false ∷ []
_ = refl

-- these are not (SUB-cons) occurrences: the former marks alone do not
-- give inv (subFormerMarks needs the single premise "β inv")
telOf : Tm → Ctx
telOf (bnd _ _ T _) = T
telOf _             = ε

_ : formerMarks (ks Su.sIntroC) 1 (telOf βL) ∷ formerMarks (ks Su.sIntroC) 0 (telOf βE) ∷ []
  ≡ [] ∷ [] ∷ []
_ = refl
