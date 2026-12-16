------------------------------------------------------------------------
-- CaTTExp.Binder.SubOnly instantiated (CaTT + SUB over one constant
-- ⊤ : ⋆, under MarksBG): the groupoid core and a locally full
-- sub-object on inv 1-cells, checked by the certified checker. Every
-- statement is `refl`.
--
--   Γ = (L : ⋆, G : ⋆ marked grpd_1, W : ⋆, g : G → L, h : W → L)
--
--   * Core(L) := Sub(L; ; inv) and ι are typed; Core(L) is grpd_1
--     (SUB-grpd).
--   * ⟨g⟩ : G → Core(L) is typed: the tail premise (α ▹ g) inv, for a
--     generic X and a generic 1-cell α of 𝒦(X, G), is discharged by
--     (OBJ-1) at G and the whisker clause. ⟨h⟩ is rejected (W is not
--     marked), and so are a telescope without the premise entry and
--     one whose premise asks mk^[] instead of mk^[inv].
--   * ε_g, ε⁻_g typed; η_f, η⁻_f for f : W → Core(L) typed. η's
--     telescope has no premise entries and the checker does not judge
--     result types, so SUB-η's well-formedness is tested separately:
--     ⟨f ; ι⟩ is typed, its premise (α ▹ (f ; ι)) inv discharged by the
--     tail's use rule through the term hook (with the hook off it is
--     rejected; checked during review, not here).
--   * for θ : u ⇒ v between maps Y → Core(L), θ and θ ▹ ι are inv
--     (by (OBJ-1) at Core(L) and the whisker clause; the hook agrees).
--   * Loc(L) := Sub(L; [inv]; ∅): ⟨g⟩ typed (level-1 premise over the
--     points of G); SUB-mark: θ ▹ ι inv for θ between points of Loc(L),
--     not for θ between maps Y → Loc(L) (domain check), and θ ▹ ι not
--     inv when the profile is empty.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.FullBGExamples using (𝕊₀; ccV; NK; ⊤c)
open import CaTTExp.Binder.Sub using (SKind; sSub; sIota; sIntro; sEps; sEpsI; sEta; sEtaI)

module CaTTExp.Binder.SubOnlyExamples where

-- top? = λ _ → true is correct here: 𝕊₀ has the one constant ⊤c.
open import CaTTExp.Binder.SubOnly 𝕊₀ (λ _ → true) ccV
open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 sideD mark
open SC using (tag; comp; subOf; iotaOf; premEntriesOf; Base; baseOf; wh; introTelOf)

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = infer Γ t >>= λ r → just (fst r)

one : Tm
one = cst ⊤c

Γ : Ctx
Γ = ε ▸ ⋆ ▸[ mgrpd 1 ∷ [] ] ⋆ ▸ ⋆ ▸ arr ⋆ (var 1) (var 0) ▸ arr ⋆ (var 2) (var 0)

L G W g h : Tm
L = var 0
G = var 1
W = var 2
g = var 3
h = var 4

-- Core(L): profile with no levels, tail [inv].
TbC : Ctx
TbC = ε ▸ tag ⋆ one ▸ tag ⋆ L ▸[ minv ∷ [] ] tag ⋆ L

CoreL ιC : Tm
CoreL = subOf TbC
ιC    = iotaOf TbC

_ : tyOf Γ CoreL ∷ tyOf Γ ιC ∷ [] ≡ just ⋆ ∷ just (arr ⋆ CoreL L) ∷ []
_ = refl

-- (SUB-grpd)
_ : mark Γ (mgrpd 1) CoreL ∷ mark Γ (mgrpd 1) L ∷ [] ≡ true ∷ false ∷ []
_ = refl

introAt : Ctx → Tm → Tm → Tm
introAt Tb V k with baseOf Tb
... | just b  = bnd sIntro 0 (introTelOf Tb b V k) ⟨⟩
... | nothing = one

epsAt epsIAt : Ctx → Tm → Tm → Tm
epsAt Tb V k with baseOf Tb
... | just b  = bnd sEps 0 (introTelOf Tb b V k) ⟨⟩
... | nothing = one
epsIAt Tb V k with baseOf Tb
... | just b  = bnd sEpsI 0 (introTelOf Tb b V k) ⟨⟩
... | nothing = one

-- ⟨g⟩ typed, ⟨h⟩ rejected.
_ : tyOf Γ (introAt TbC G g) ≡ just (arr ⋆ G CoreL)
_ = refl

_ : tyOf Γ (introAt TbC W h) ≡ nothing
_ = refl

-- ε_g, ε⁻_g typed.
_ : is-just (tyOf Γ (epsAt TbC G g)) ∷ is-just (tyOf Γ (epsIAt TbC G g)) ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- a non-canonical premise entry (the premise dropped) is rejected
introBad : Tm
introBad = bnd sIntro 0 (TbC ▸ tag ⋆ G ▸ tag (arr ⋆ G L) g) ⟨⟩

_ : tyOf Γ introBad ≡ nothing
_ = refl

-- η_f for f : W → Core(L).
Γf : Ctx
Γf = Γ ▸ arr ⋆ W CoreL

f : Tm
f = var 5

etaTel : Ctx
etaTel = TbC ▸ tag ⋆ W ▸ tag (arr ⋆ W CoreL) f

_ : is-just (tyOf Γf (bnd sEta 0 etaTel ⟨⟩)) ∷ is-just (tyOf Γf (bnd sEtaI 0 etaTel ⟨⟩)) ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- The use rule: θ : u ⇒ v between maps Y → Core(L).
Γθ : Ctx
Γθ = Γ ▸ ⋆ ▸ arr ⋆ (var 5) CoreL ▸ arr ⋆ (var 5) CoreL ▸ arr (arr ⋆ (var 5) CoreL) (var 6) (var 7)

θ : Tm
θ = var 8

θι : Tm
θι = wh θ (arr (arr ⋆ (var 5) CoreL) (var 6) (var 7)) L ιC

_ : is-just (tyOf Γθ θι) ≡ true
_ = refl

_ : mark Γθ minv θι ∷ mark Γθ minv θ ∷ [] ≡ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- Loc(L) := Sub(L; [inv]; ∅), and the empty profile.

TbL TbE : Ctx
TbL = ε ▸ tag ⋆ one ▸ tag ⋆ L ▸[ minv ∷ [] ] tag ⋆ one ▸ tag ⋆ L
TbE = ε ▸ tag ⋆ one ▸ tag ⋆ L ▸ tag ⋆ L

LocL ιL EmpL ιE : Tm
LocL = subOf TbL
ιL   = iotaOf TbL
EmpL = subOf TbE
ιE   = iotaOf TbE

_ : tyOf Γ LocL ∷ tyOf Γ (introAt TbL G g) ∷ tyOf Γ (introAt TbL W h) ∷ []
  ≡ just ⋆ ∷ just (arr ⋆ G LocL) ∷ nothing ∷ []
_ = refl

-- Loc(L) is not grpd_1 (no tail).
_ : mark Γ (mgrpd 1) LocL ≡ false
_ = refl

-- SUB-mark at points: θ : p ⇒ q between points of Loc(L) (and of the
-- empty-profile sub-object), and between maps Y → Loc(L).
cellsInto : Tm → Tm → Ctx
cellsInto D S = Γ ▸ ⋆ ▸ arr ⋆ D S ▸ arr ⋆ D S ▸ arr (arr ⋆ D S) (var 6) (var 7)

θAt : Tm → Tm → Tm → Tm
θAt D S ι = wh (var 8) (arr (arr ⋆ D S) (var 6) (var 7)) L ι

_ : mark (cellsInto one LocL) minv (θAt one LocL ιL)
  ∷ mark (cellsInto (var 5) LocL) minv (θAt (var 5) LocL ιL)
  ∷ mark (cellsInto one EmpL) minv (θAt one EmpL ιE)
  ∷ [] ≡ true ∷ false ∷ false ∷ []
_ = refl

_ : is-just (tyOf (cellsInto one LocL) (θAt one LocL ιL)) ≡ true
_ = refl

-- SUB-η's premise: ⟨f ; ι⟩ is typed (Core and Loc).
_ : is-just (tyOf Γf (introAt TbC W (comp f (arr ⋆ W CoreL) L ιC))) ≡ true
_ = refl

ΓfL : Ctx
ΓfL = Γ ▸ arr ⋆ W LocL

_ : is-just (tyOf ΓfL (introAt TbL W (comp (var 5) (arr ⋆ W LocL) L ιL))) ≡ true
_ = refl

-- a premise weakened to mk^[] is rejected (it is not the canonical entry)
introWeak : Tm
introWeak = bnd sIntro 0
  (TbC ▸ tag ⋆ G ▸ tag (arr ⋆ G L) g ▸ ⋆ ▸ arr ⋆ (bvar 0 5) G ▸ arr ⋆ (bvar 0 5) G
       ▸ SC.premE-ty [] (bvar 0 8) (arr (arr ⋆ (bvar 0 5) G) (bvar 0 6) (bvar 0 7)) L g) ⟨⟩

_ : tyOf Γ introWeak ≡ nothing
_ = refl

-- level 0 gets no hook mark: a point p ; ι of Loc(L) is not judged inv
Γpt : Ctx
Γpt = Γ ▸ arr ⋆ one LocL

_ : SC.subMarksOf (comp (var 5) (arr ⋆ one LocL) L ιL) ≡ []
_ = refl

-- Only closed built-in marks: a profile with ps is rejected (its
-- closure is not certified).
TbP : Ctx
TbP = ε ▸ tag ⋆ one ▸ tag ⋆ L ▸[ mps ∷ [] ] tag ⋆ one ▸ tag ⋆ L

_ : tyOf Γ (subOf TbP) ≡ nothing
_ = refl
