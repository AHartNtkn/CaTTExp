------------------------------------------------------------------------
-- CaTTExp.Binder.SubOnly instantiated (CaTT + SUB over one constant
-- ⊤ : ⋆, under MarksBG): the groupoid core and a locally full
-- sub-object on inv 1-cells, checked by the certified checker. Every
-- check is `refl`.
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
--   * Sub(⊤; []; ∅) is typed with the level count 1 as selector, and
--     not with 0 (the count is the selector, not found by matching L).
--   * the inverse laws of ε and η are typed at ε's and η's telescopes,
--     ε's law is a 3-cell, the laws and ε, η are inv and intro is not,
--     and a law at a telescope that is not ε's is rejected.
--   * the (higher) clause on k-cells between maps W → Sub, fixed
--     boundary s, t, β : s ▹ ι ⇒ t ▹ ι in 𝒦(W, L). At k = 1: ⟨β⟩ into
--     Core(L) typed when β is inv (premise mk^[inv] β, k = 1 > n = 0)
--     and rejected otherwise; into Loc(L) (n = 1, k = 1) the same, the
--     premise being the left whisker x ▹ β at a generic point x, inv;
--     into Sub(L; ; ∅) always typed (no premises). εC, εC⁻, εC's left law
--     typed and εC inv; ηC, ηC⁻, ηC's right law typed and inv; ⟨θ ▹ ι⟩
--     typed for θ : u ⇒ v between maps W → Core(L), and at Loc(L) for θ
--     unmarked (k ≤ n: the premise x ▹ (θ ▹ ι) is read by the hook as
--     (x ▹ θ) ▹ ι; the domain is checked: x : W → W gets no mark). At
--     Sub(L; [inv]; inv), k = 1 (an inv tail with k ≤ n, where the
--     component form does not apply), ⟨β⟩ is (SUB-cons): typed iff β is
--     inv; εC typed there, ηC rejected. At
--     k = 2: Sub(L; [], [inv]; ∅) typed iff β inv, Loc(L) for any β, εC
--     there typed and inv; Sub(L; [], [inv]; inv) (k ≤ n, inv tail) is
--     (SUB-cons): typed iff β inv, then marked inv, εC typed.
--   * components at 1-cells (k = 1, level 2), into Sub(L; [], [inv]; ∅):
--     ⟨β⟩ from G (grpd_1) for any β, from W (unmarked) only for β inv;
--     εC typed there, ηC rejected (the hook does not discharge the
--     component premise of ⟨θ ▹ ι⟩).
--   * the constant has a closed type, so MarkSub and MarkRen hold for
--     this kernel (markSub′, markRen′).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.FullBGExamples using (𝕊₀; ccV; NK; ⊤c)
open import CaTTExp.Binder.Sub using (SKind; sSub; sIota; sIntro; sEps; sEpsI; sEta; sEtaI; sEpsL; sEpsR; sEtaL; sEtaR; sIntroC; sEpsC; sEpsCI; sEpsCL; sEtaC; sEtaCI; sEtaCR)

module CaTTExp.Binder.SubOnlyExamples where

-- top? = λ _ → true is correct here: 𝕊₀ has the one constant ⊤c.
open import CaTTExp.Binder.SubOnly 𝕊₀ (λ _ → tt) (λ _ → true) ccV
open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 sideD mark
open import CaTTExp.Binder.Laws 𝕊 using (Closed)
open SC using (tag; comp; subOf; iotaOf; premEntriesOf; Base; baseOf; wh; whTy; introTelOf)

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
CoreL = subOf 0 TbC
ιC    = iotaOf 0 TbC

_ : tyOf Γ CoreL ∷ tyOf Γ ιC ∷ [] ≡ just ⋆ ∷ just (arr ⋆ CoreL L) ∷ []
_ = refl

-- (SUB-grpd)
_ : mark Γ (mgrpd 1) CoreL ∷ mark Γ (mgrpd 1) L ∷ [] ≡ true ∷ false ∷ []
_ = refl

-- n is the number of profile levels (the occurrence's selector)
introAt : Nat → Ctx → Tm → Tm → Tm
introAt n Tb V k with baseOf n Tb
... | just b  = bnd sIntro n (introTelOf Tb b V k) ⟨⟩
... | nothing = bvar 0 0

epsAt epsIAt : Nat → Ctx → Tm → Tm → Tm
epsAt n Tb V k with baseOf n Tb
... | just b  = bnd sEps n (introTelOf Tb b V k) ⟨⟩
... | nothing = bvar 0 0
epsIAt n Tb V k with baseOf n Tb
... | just b  = bnd sEpsI n (introTelOf Tb b V k) ⟨⟩
... | nothing = bvar 0 0

-- ⟨g⟩ typed, ⟨h⟩ rejected.
_ : tyOf Γ (introAt 0 TbC G g) ≡ just (arr ⋆ G CoreL)
_ = refl

_ : tyOf Γ (introAt 0 TbC W h) ≡ nothing
_ = refl

-- ε_g, ε⁻_g typed.
_ : is-just (tyOf Γ (epsAt 0 TbC G g)) ∷ is-just (tyOf Γ (epsIAt 0 TbC G g)) ∷ [] ≡ true ∷ true ∷ []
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

-- the hook gives θ ▹ ι inv by itself
_ : SC.subMarksOf θι ≡ minv ∷ []
_ = refl

------------------------------------------------------------------------
-- Loc(L) := Sub(L; [inv]; ∅), and the empty profile.

TbL TbE : Ctx
TbL = ε ▸ tag ⋆ one ▸ tag ⋆ L ▸[ minv ∷ [] ] tag ⋆ one ▸ tag ⋆ L
TbE = ε ▸ tag ⋆ one ▸ tag ⋆ L ▸ tag ⋆ L

LocL ιL EmpL ιE : Tm
LocL = subOf 1 TbL
ιL   = iotaOf 1 TbL
EmpL = subOf 0 TbE
ιE   = iotaOf 0 TbE

_ : tyOf Γ LocL ∷ tyOf Γ (introAt 1 TbL G g) ∷ tyOf Γ (introAt 1 TbL W h) ∷ []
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
_ : is-just (tyOf Γf (introAt 0 TbC W (comp f (arr ⋆ W CoreL) L ιC))) ≡ true
_ = refl

ΓfL : Ctx
ΓfL = Γ ▸ arr ⋆ W LocL

_ : is-just (tyOf ΓfL (introAt 1 TbL W (comp (var 5) (arr ⋆ W LocL) L ιL))) ≡ true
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

_ : tyOf Γ (subOf 1 TbP) ≡ nothing
_ = refl

-- The profile is counted by the selector, not found by matching L, so
-- Sub(⊤; []; ∅) is expressible (the substitution instance L := ⊤ of
-- Sub(L; []; ∅); CaTTExp.Binder.SubSideUnstable): read with one level it
-- is typed, read with none it is not.
TbT : Ctx
TbT = ε ▸ tag ⋆ one ▸ tag ⋆ one ▸ tag ⋆ one ▸ tag ⋆ one

_ : is-just (tyOf Γ (subOf 1 TbT)) ∷ is-just (tyOf Γ (subOf 0 TbT)) ∷ [] ≡ true ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- The inverse laws of ε and η (ledger S64(c⁗)(ii″)): ε ∗ ε⁻ ⇛ 1 and
-- ε⁻ ∗ ε ⇛ 1, and the same for η, are formers typed at the telescopes
-- of ε and η and marked inv.

lawAt : SKind → Nat → Ctx → Tm → Tm → Tm
lawAt k n Tb V h′ with baseOf n Tb
... | just b  = bnd k n (introTelOf Tb b V h′) ⟨⟩
... | nothing = bvar 0 0

_ : is-just (tyOf Γ (lawAt sEpsL 0 TbC G g)) ∷ is-just (tyOf Γ (lawAt sEpsR 0 TbC G g))
  ∷ is-just (tyOf Γ (lawAt sEpsL 1 TbL G g)) ∷ is-just (tyOf Γf (bnd sEtaL 0 etaTel ⟨⟩))
  ∷ is-just (tyOf Γf (bnd sEtaR 0 etaTel ⟨⟩)) ∷ [] ≡ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- ε is a 2-cell between maps, so its law is a 3-cell
_ : (tyOf Γ (lawAt sEpsL 0 TbC G g) >>= λ A → just (SC.dimT A)) ≡ just 3
_ = refl

-- they and ε, η are inv; intro is not
_ : mark Γ minv (lawAt sEpsL 0 TbC G g) ∷ mark Γf minv (bnd sEtaR 0 etaTel ⟨⟩)
  ∷ mark Γ minv (epsAt 0 TbC G g) ∷ mark Γf minv (bnd sEta 0 etaTel ⟨⟩)
  ∷ mark Γ minv (introAt 0 TbC G g) ∷ []
  ≡ true ∷ true ∷ true ∷ true ∷ false ∷ []
_ = refl

-- a law at a telescope that is not ε's is rejected
_ : tyOf Γ (bnd sEpsL 0 (TbC ▸ tag ⋆ G ▸ tag (arr ⋆ G L) g) ⟨⟩) ≡ nothing
_ = refl

------------------------------------------------------------------------
-- The instance's hypotheses are met (the constant has a closed type),
-- so renaming and substitution hold for this kernel.

closed : Closed
closed ⊤c = tt

markSub′ = markSub closed
markRen′ = markRen closed

------------------------------------------------------------------------
-- The higher clause (ledger S64(c⁗)(ii‴)): ⟨β⟩ : u ⇒ v for a 1-cell β
-- of 𝒦(W, L) between the ι-images of u, v : W → Sub, with fixed
-- boundary, and εC, ηC and their laws.

introCAt : SKind → Nat → Ctx → Tm → Ty → Tm → Tm → Tm → Tm
introCAt k n Tb V B₀ s t β with baseOf n Tb
... | just b  = bnd k n (SC.introCTelOf Tb b V B₀ s t β) ⟨⟩
... | nothing = bvar 0 0

-- Γ, u v : W → S, β : u ▹ ι ⇒ v ▹ ι (β marked with ms)
cellsCtx : Tm → Tm → List Mark → Ctx
cellsCtx S ι ms =
  Γ ▸ arr ⋆ W S ▸ arr ⋆ W S
    ▸[ ms ] arr (arr ⋆ W L) (wh (var 5) (arr ⋆ W S) L ι) (wh (var 6) (arr ⋆ W S) L ι)

-- Core(L): β must be inv (tail at level ≥ 1); ⟨β⟩ : u ⇒ v
_ : tyOf (cellsCtx CoreL ιC (minv ∷ [])) (introCAt sIntroC 0 TbC W (arr ⋆ W CoreL) (var 5) (var 6) (var 7))
  ∷ tyOf (cellsCtx CoreL ιC []) (introCAt sIntroC 0 TbC W (arr ⋆ W CoreL) (var 5) (var 6) (var 7))
  ∷ [] ≡ just (arr (arr ⋆ W CoreL) (var 5) (var 6)) ∷ nothing ∷ []
_ = refl

-- Loc(L) = Sub(L; [inv]; ∅): the level-1 premise is x ▹ β inv for a
-- generic point x : ⊤ → W (discharged when β is inv; not otherwise)
_ : is-just (tyOf (cellsCtx LocL ιL (minv ∷ [])) (introCAt sIntroC 1 TbL W (arr ⋆ W LocL) (var 5) (var 6) (var 7)))
  ∷ is-just (tyOf (cellsCtx LocL ιL []) (introCAt sIntroC 1 TbL W (arr ⋆ W LocL) (var 5) (var 6) (var 7)))
  ∷ [] ≡ true ∷ false ∷ []
_ = refl

-- the empty profile restricts nothing: ⟨β⟩ for any β
_ : is-just (tyOf (cellsCtx EmpL ιE []) (introCAt sIntroC 0 TbE W (arr ⋆ W EmpL) (var 5) (var 6) (var 7))) ≡ true
_ = refl

-- εC, εC⁻ and their laws, typed and inv
_ : is-just (tyOf (cellsCtx CoreL ιC (minv ∷ [])) (introCAt sEpsC 0 TbC W (arr ⋆ W CoreL) (var 5) (var 6) (var 7)))
  ∷ is-just (tyOf (cellsCtx CoreL ιC (minv ∷ [])) (introCAt sEpsCI 0 TbC W (arr ⋆ W CoreL) (var 5) (var 6) (var 7)))
  ∷ is-just (tyOf (cellsCtx CoreL ιC (minv ∷ [])) (introCAt sEpsCL 0 TbC W (arr ⋆ W CoreL) (var 5) (var 6) (var 7)))
  ∷ mark (cellsCtx CoreL ιC (minv ∷ [])) minv (introCAt sEpsC 0 TbC W (arr ⋆ W CoreL) (var 5) (var 6) (var 7))
  ∷ [] ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- ηC for θ : u ⇒ v between maps W → Core(L)
Γθc : Ctx
Γθc = Γ ▸ arr ⋆ W CoreL ▸ arr ⋆ W CoreL ▸ arr (arr ⋆ W CoreL) (var 5) (var 6)

etaCTel : Ctx
etaCTel = TbC ▸ tag ⋆ W ▸ tag (arr ⋆ W CoreL) (var 5) ▸ tag (arr ⋆ W CoreL) (var 6)
              ▸ tag (arr (arr ⋆ W CoreL) (var 5) (var 6)) (var 7)

_ : is-just (tyOf Γθc (bnd sEtaC 0 etaCTel ⟨⟩)) ∷ is-just (tyOf Γθc (bnd sEtaCI 0 etaCTel ⟨⟩))
  ∷ is-just (tyOf Γθc (bnd sEtaCR 0 etaCTel ⟨⟩)) ∷ mark Γθc minv (bnd sEtaC 0 etaCTel ⟨⟩)
  ∷ [] ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- SUB-η on cells is well formed at Core(L): ⟨θ ▹ ι⟩ is typed (θ ▹ ι is
-- inv by (OBJ-1) at Core(L) and whiskering)
_ : is-just (tyOf Γθc (introCAt sIntroC 0 TbC W (arr ⋆ W CoreL) (var 5) (var 6)
                        (wh (var 7) (arr (arr ⋆ W CoreL) (var 5) (var 6)) L ιC))) ≡ true
_ = refl

-- ηC at Loc(L) (k = 1 ≤ n = 1), θ : u ⇒ v unmarked: ⟨θ ▹ ι⟩'s premise
-- is x ▹ (θ ▹ ι) inv for a generic point x, which the hook reads as
-- (x ▹ θ) ▹ ι, a 1-cell between points of Loc(L) whiskered by ι (inv
-- by SUB-mark). So ηC, ηC⁻, ηC's right law and ⟨θ ▹ ι⟩ are typed.
Γθl : Ctx
Γθl = Γ ▸ arr ⋆ W LocL ▸ arr ⋆ W LocL ▸ arr (arr ⋆ W LocL) (var 5) (var 6)

etaCTelL : Ctx
etaCTelL = TbL ▸ tag ⋆ W ▸ tag (arr ⋆ W LocL) (var 5) ▸ tag (arr ⋆ W LocL) (var 6)
               ▸ tag (arr (arr ⋆ W LocL) (var 5) (var 6)) (var 7)

θιL : Tm
θιL = wh (var 7) (arr (arr ⋆ W LocL) (var 5) (var 6)) L ιL

_ : is-just (tyOf Γθl (bnd sEtaC 1 etaCTelL ⟨⟩))
  ∷ is-just (tyOf Γθl (bnd sEtaCI 1 etaCTelL ⟨⟩))
  ∷ is-just (tyOf Γθl (bnd sEtaCR 1 etaCTelL ⟨⟩))
  ∷ is-just (tyOf Γθl (introCAt sIntroC 1 TbL W (arr ⋆ W LocL) (var 5) (var 6) θιL))
  ∷ [] ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- the reassociated clause checks the domain (a pure function of the
-- term): x ▹ (θ ▹ ι) with domain W (not a point) gets no mark, with
-- domain ⊤ it gets inv, while (θ ▹ ι) for θ between maps from
-- W into Loc(L) is not inv either (level 1 ≤ n, domain W ≠ ⊤)
_ : SC.subMarksOf (SC.lwh W (var 8) θιL (SC.whTy (arr (arr ⋆ W LocL) (var 5) (var 6)) L ιL))
  ∷ SC.subMarksOf (SC.lwh one (var 8) θιL (SC.whTy (arr (arr ⋆ W LocL) (var 5) (var 6)) L ιL))
  ∷ SC.subMarksOf θιL
  ∷ [] ≡ [] ∷ (minv ∷ []) ∷ [] ∷ []
_ = refl

-- Sub(L; [inv]; inv): k = 1 ≤ n = 1 with an inv tail. The component
-- form does not apply; (SUB-cons) does: ⟨β⟩ iff β inv.
TbI TbR : Ctx
TbI = ε ▸ tag ⋆ one ▸ tag ⋆ L ▸[ minv ∷ [] ] tag ⋆ one ▸[ minv ∷ [] ] tag ⋆ L
-- Sub(L; [], [inv]; ∅): n = 2, level 2 restricted
TbR = ε ▸ tag ⋆ one ▸ tag ⋆ L ▸ tag ⋆ one ▸[ minv ∷ [] ] tag ⋆ one ▸ tag ⋆ L

SubI ιI SubR ιR : Tm
SubI = subOf 1 TbI
ιI   = iotaOf 1 TbI
SubR = subOf 2 TbR
ιR   = iotaOf 2 TbR

_ : tyOf Γ SubI ∷ tyOf Γ SubR ∷ [] ≡ just ⋆ ∷ just ⋆ ∷ []
_ = refl

_ : is-just (tyOf (cellsCtx SubI ιI (minv ∷ [])) (introCAt sIntroC 1 TbI W (arr ⋆ W SubI) (var 5) (var 6) (var 7)))
  ∷ is-just (tyOf (cellsCtx SubI ιI []) (introCAt sIntroC 1 TbI W (arr ⋆ W SubI) (var 5) (var 6) (var 7)))
  ∷ is-just (tyOf (cellsCtx SubI ιI (minv ∷ [])) (introCAt sEpsC 1 TbI W (arr ⋆ W SubI) (var 5) (var 6) (var 7)))
  ∷ [] ≡ true ∷ false ∷ true ∷ []
_ = refl

-- ⟨β⟩ is inv exactly when its only premise is "β inv": (SUB-cons) at
-- Sub(L; [inv]; inv) and Core(L) (k > n, tail inv); not with the
-- component-form premise (Loc(L) at k = 1, Sub(L; [], [inv]; ∅) at
-- k = 2) nor with no premise (the empty profile)
_ : mark (cellsCtx SubI ιI (minv ∷ [])) minv (introCAt sIntroC 1 TbI W (arr ⋆ W SubI) (var 5) (var 6) (var 7))
  ∷ mark (cellsCtx CoreL ιC (minv ∷ [])) minv (introCAt sIntroC 0 TbC W (arr ⋆ W CoreL) (var 5) (var 6) (var 7))
  ∷ mark (cellsCtx LocL ιL (minv ∷ [])) minv (introCAt sIntroC 1 TbL W (arr ⋆ W LocL) (var 5) (var 6) (var 7))
  ∷ mark (cellsCtx EmpL ιE []) minv (introCAt sIntroC 0 TbE W (arr ⋆ W EmpL) (var 5) (var 6) (var 7))
  ∷ [] ≡ true ∷ true ∷ false ∷ false ∷ []
_ = refl

ΓθI : Ctx
ΓθI = Γ ▸ arr ⋆ W SubI ▸ arr ⋆ W SubI ▸ arr (arr ⋆ W SubI) (var 5) (var 6)

_ : is-just (tyOf ΓθI (bnd sEtaC 1 (TbI ▸ tag ⋆ W ▸ tag (arr ⋆ W SubI) (var 5) ▸ tag (arr ⋆ W SubI) (var 6)
                                     ▸ tag (arr (arr ⋆ W SubI) (var 5) (var 6)) (var 7)) ⟨⟩)) ≡ false
_ = refl

-- 2-cells: Γ, u v : W → S, f g : u ⇒ v, β : f ▹ ι ⇛ g ▹ ι (marked ms)
cells2Ctx : Tm → Tm → List Mark → Ctx
cells2Ctx S ι ms =
  Γ ▸ arr ⋆ W S ▸ arr ⋆ W S ▸ arr (arr ⋆ W S) (var 5) (var 6) ▸ arr (arr ⋆ W S) (var 5) (var 6)
    ▸[ ms ] whTy (arr (arr (arr ⋆ W S) (var 5) (var 6)) (var 7) (var 8)) L ι

intro2 : Nat → Ctx → Tm → Tm
intro2 n Tb S = introCAt sIntroC n Tb W (arr (arr ⋆ W S) (var 5) (var 6)) (var 7) (var 8) (var 9)

-- Sub(L; [], [inv]; ∅) at k = 2 = n: premise x ▹ β inv, so typed iff β
-- inv; Loc(L) at k = 2 > n = 1, τ = ∅: no premise, any β
_ : is-just (tyOf (cells2Ctx SubR ιR (minv ∷ [])) (intro2 2 TbR SubR))
  ∷ is-just (tyOf (cells2Ctx SubR ιR []) (intro2 2 TbR SubR))
  ∷ is-just (tyOf (cells2Ctx LocL ιL []) (intro2 1 TbL LocL))
  ∷ [] ≡ true ∷ false ∷ true ∷ []
_ = refl

-- and at k = 2: Core(L) (k > n, tail inv) is inv, Sub(L; [], [inv]; ∅)
-- (component form) is not
_ : is-just (tyOf (cells2Ctx CoreL ιC (minv ∷ [])) (intro2 0 TbC CoreL))
  ∷ mark (cells2Ctx CoreL ιC (minv ∷ [])) minv (intro2 0 TbC CoreL)
  ∷ mark (cells2Ctx SubR ιR (minv ∷ [])) minv (intro2 2 TbR SubR) ∷ [] ≡ true ∷ true ∷ false ∷ []
_ = refl

-- (SUB-cons) at k = 2: Sub(L; [], [inv]; inv) (n = 2, tail inv, k ≤ n,
-- outside the component form): ⟨β⟩ typed iff β inv, then marked inv
TbX : Ctx
TbX = ε ▸ tag ⋆ one ▸ tag ⋆ L ▸ tag ⋆ one ▸[ minv ∷ [] ] tag ⋆ one ▸[ minv ∷ [] ] tag ⋆ L

SubX ιX : Tm
SubX = subOf 2 TbX
ιX   = iotaOf 2 TbX

_ : tyOf Γ SubX ≡ just ⋆
_ = refl

_ : is-just (tyOf (cells2Ctx SubX ιX (minv ∷ [])) (intro2 2 TbX SubX))
  ∷ is-just (tyOf (cells2Ctx SubX ιX []) (intro2 2 TbX SubX))
  ∷ mark (cells2Ctx SubX ιX (minv ∷ [])) minv (intro2 2 TbX SubX)
  ∷ is-just (tyOf (cells2Ctx SubX ιX (minv ∷ [])) (introCAt sEpsC 2 TbX W (arr (arr ⋆ W SubX) (var 5) (var 6)) (var 7) (var 8) (var 9)))
  ∷ [] ≡ true ∷ false ∷ true ∷ true ∷ []
_ = refl

-- εC at k = 2 (Loc(L)) and its inv mark
_ : is-just (tyOf (cells2Ctx LocL ιL []) (introCAt sEpsC 1 TbL W (arr (arr ⋆ W LocL) (var 5) (var 6)) (var 7) (var 8) (var 9)))
  ∷ mark (cells2Ctx LocL ιL []) minv (introCAt sEpsC 1 TbL W (arr (arr ⋆ W LocL) (var 5) (var 6)) (var 7) (var 8) (var 9))
  ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- Components at 1-cells (k = 1, level 2). Sub(L; [], [inv]; ∅): the
-- premise at a generic 1-cell α : x₀ ⇒ x₁ of 𝒦(⊤, V) is that the lax
-- interchange cell of α and β (Binder.CylTop's component) is inv.
cellsCtxV : Tm → Tm → Tm → List Mark → Ctx
cellsCtxV V S ι ms =
  Γ ▸ arr ⋆ V S ▸ arr ⋆ V S
    ▸[ ms ] arr (arr ⋆ V L) (wh (var 5) (arr ⋆ V S) L ι) (wh (var 6) (arr ⋆ V S) L ι)

opaque
  unfolding SC.compTm SC.compA
  introV : Tm → Tm
  introV V = introCAt sIntroC 2 TbR V (arr ⋆ V SubR) (var 5) (var 6) (var 7)

  -- from G (grpd_1): any β (naturality cells at invertible α are
  -- invertible); from W (unmarked): only β inv (Lemma L), not β generic
  test-comp : is-just (tyOf (cellsCtxV G SubR ιR []) (introV G))
    ∷ is-just (tyOf (cellsCtxV G SubR ιR (minv ∷ [])) (introV G))
    ∷ is-just (tyOf (cellsCtxV W SubR ιR []) (introV W))
    ∷ is-just (tyOf (cellsCtxV W SubR ιR (minv ∷ [])) (introV W))
    ∷ [] ≡ true ∷ true ∷ false ∷ true ∷ []
  test-comp = refl

  -- εC is formable there too, and ηC is not (⟨θ ▹ ι⟩'s component
  -- premise is not discharged by the hook)
  test-epsC : is-just (tyOf (cellsCtxV G SubR ιR []) (introCAt sEpsC 2 TbR G (arr ⋆ G SubR) (var 5) (var 6) (var 7)))
    ≡ true
  test-epsC = refl

ΓθR : Ctx
ΓθR = Γ ▸ arr ⋆ G SubR ▸ arr ⋆ G SubR ▸ arr (arr ⋆ G SubR) (var 5) (var 6)

etaCTelR : Ctx
etaCTelR = TbR ▸ tag ⋆ G ▸ tag (arr ⋆ G SubR) (var 5) ▸ tag (arr ⋆ G SubR) (var 6)
               ▸ tag (arr (arr ⋆ G SubR) (var 5) (var 6)) (var 7)

_ : is-just (tyOf ΓθR (bnd sEtaC 2 etaCTelR ⟨⟩)) ≡ false
_ = refl
