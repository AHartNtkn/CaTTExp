------------------------------------------------------------------------
-- FULL and SUB inside the integrated kernel (CaTTExp.Kernel, ledger
-- S77(f)): the comprehensions of CaTTExp.Binder.FullOnlyExamples and
-- CaTTExp.Binder.SubOnlyExamples, restated over the kernel's ⊤ = lim_ε
-- (∀ at the empty diagram) instead of a constant, with the kernel's
-- whole mark judgment (BREP, DES, DESC₀ and chapter 8 beside them).
-- Every statement is `refl` on the kernel's certified checker.
--
--   Γ = (L : ⋆, G : ⋆ marked grpd_1, W : ⋆, g : G → L, h : W → L, Y : ⋆,
--        f : L → Y)
--
--   * FULL: SubL := Full(L; x. x ; f inv) and ι are typed; for a point
--     p of SubL, (p ; ι) ; f is inv (FULL-mark through the term hook),
--     and for a point q of L, q ; f is not.
--   * SUB: Core(L) := Sub(L; ; inv) and ι are typed; Core(L) is grpd_1
--     (SUB-grpd); ⟨g⟩ : G → Core(L) is typed, ⟨h⟩ is rejected.
--   * Both read ⊤ through the kernel's topB (lim_ε): with a non-⊤ base
--     object in place of ⊤ the same telescopes are rejected.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Kernel
open import CaTTExp.Binder.Syntax K KF
open import CaTTExp.Binder.Brep using (brep; kAll)
import CaTTExp.Binder.Full as Fu
import CaTTExp.Binder.Sub as Su

module CaTTExp.KernelFullSubExamples where

-- ⊤ = lim_ε.
one : Tm
one = bnd (kb (brep kAll P.ε)) 0 ε ⟨⟩

_ : tyOf ε one ≡ just ⋆
_ = refl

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

cOf : Tm → Tm
cOf x = FC.comp x (arr ⋆ one L) Y f

TbF : Tm → Ctx
TbF top = ε ▸ FC.tag ⋆ top ▸ FC.tag ⋆ L ▸ arr ⋆ top L
            ▸[ minv ∷ [] ] FC.tag (arr ⋆ top Y) (FC.comp (bvar 0 2) (arr ⋆ top L) Y f)

SubL ιF : Tm
SubL = FC.fullOf (TbF one)
ιF   = FC.iotaOf (TbF one)

_ : tyOf Γ SubL ∷ tyOf Γ ιF ∷ [] ≡ just ⋆ ∷ just (arr ⋆ SubL L) ∷ []
_ = refl

-- with W in place of ⊤ the base is rejected
_ : tyOf Γ (FC.fullOf (TbF W)) ≡ nothing
_ = refl

Γp : Ctx
Γp = Γ ▸ arr ⋆ one SubL ▸ arr ⋆ one L

p q pι : Tm
p  = var 7
q  = var 8
pι = FC.comp p (arr ⋆ one SubL) L ιF

_ : tyOf Γp (cOf pι) ≡ just (arr ⋆ one Y)
_ = refl

-- (FULL-mark): c(p ; ι) is inv; c(q) is not.
_ : mark Γp minv (cOf pι) ∷ mark Γp minv (cOf q) ∷ [] ≡ true ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- SUB.

TbC : Tm → Ctx
TbC top = ε ▸ SC.tag ⋆ top ▸ SC.tag ⋆ L ▸[ minv ∷ [] ] SC.tag ⋆ L

CoreL ιC : Tm
CoreL = SC.subOf 0 (TbC one)
ιC    = SC.iotaOf 0 (TbC one)

_ : tyOf Γ CoreL ∷ tyOf Γ ιC ∷ [] ≡ just ⋆ ∷ just (arr ⋆ CoreL L) ∷ []
_ = refl

-- with W in place of ⊤ the base is rejected
_ : tyOf Γ (SC.subOf 0 (TbC W)) ≡ nothing
_ = refl

-- (SUB-grpd)
_ : mark Γ (mgrpd 1) CoreL ∷ mark Γ (mgrpd 1) L ∷ [] ≡ true ∷ false ∷ []
_ = refl

introAt : Nat → Ctx → Tm → Tm → Tm
introAt n Tb V k with SC.baseOf n Tb
... | just b  = bnd (ks Su.sIntro) n (SC.introTelOf Tb b V k) ⟨⟩
... | nothing = one

-- ⟨g⟩ typed (its premise discharged by (OBJ-1) at G), ⟨h⟩ rejected.
_ : tyOf Γ (introAt 0 (TbC one) G g) ∷ tyOf Γ (introAt 0 (TbC one) W h) ∷ []
  ≡ just (arr ⋆ G CoreL) ∷ nothing ∷ []
_ = refl
