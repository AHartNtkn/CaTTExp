------------------------------------------------------------------------
-- FULL under the kernel's mark judgment on binder syntax (ledger
-- S64(c⁗)(i); CaTTExp.Binder.FullBG): the examples of
-- CaTTExp.Binder.FullExamples re-checked with
--
--   * the coh side condition the kernel's variable-form one
--     (SupportG's sideG at the variable-form coherence case, through
--     DesSideWith's sideD), not plain CaTT's;
--   * the mark parameter MarksBG's `mark`: chapter 3's clauses on
--     binder syntax, with (FULL-mark) through the term hook and the
--     head marks of ε, ε⁻, η, η⁻ as former marks.
--
-- Every verdict of FullExamples is the same here except one, which
-- changes as it should: a ps-premise discharged by an inv-marked
-- 2-cell is now accepted ((INV⇒PS), which fullMark lacks). The new
-- section "Premises needing chapter 3's coherence clauses" has
-- premises that fullMark rejects and MarksBG accepts, and a FULL-mark
-- judgment fed into a coherence clause. Every statement is `refl`,
-- evaluated by the certified checker (CaTTExp.Binder.CheckWith).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Signature as Old
import CaTTExp.Syntax as OSyn
open import CaTTExp.Binder.Brep using (BF; pt)
open import CaTTExp.Binder.Full using (FB; bB; fB; kFull; kIota; kIntro; kEps; kEpsI; kEta; kEtaI; kMk)
import CaTTExp.Binder.Full as Fu
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)

module CaTTExp.Binder.FullBGExamples where

data NK : Set where
  ⊤c : NK

𝕊₀ : Old.Signature
𝕊₀ = record
  { K         = NK
  ; _==K_     = λ _ _ → true
  ; ==K-sound = λ { ⊤c ⊤c _ → refl }
  ; ty        = λ _ → OSyn.⋆
  ; Valid     = λ _ → ⊤
  ; valid?    = λ _ → just tt
  }

-- The variable-form coherence case (Gray.CohCaseVarSound's ccV) over
-- 𝕊₀ (coherences have pure contexts and types, so the constant plays
-- no part in it).
open import CaTTExp.Gray.Support 𝕊₀ using (TSet; endsOK; sameDownClosure)
open import CaTTExp.Gray.VarFull 𝕊₀ using (varFull)

ccV : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → TSet → TSet → Bool
ccV Θ A St Su = endsOK Θ A ∧ (sameDownClosure Θ St Su ∧ (varFull Θ St ∧ varFull Θ Su))

open import CaTTExp.Binder.FullBG 𝕊₀ (λ _ → true) coneShape ccV public
  using (𝕊; mark; sideD; module BC; module FC)

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 sideD mark
import CaTTExp.Binder.Cyl 𝕊 as Cyl
open import CaTTExp.Naturality.DimOne using (K₁)
module Cy = Cyl K₁

open BC using (allTm; legTm)
open FC using (tag; comp; fullOf; iotaOf; fullInst; introTelOf; base4; mkOf)

-- Binder.Full's own instance (plain CaTT's side condition, fullMark),
-- for comparison.
import CaTTExp.Binder.FullBG
module Old′ = Fu.Sig (CaTTExp.Binder.FullBG.base 𝕊₀ (λ _ → true) coneShape ccV) coneShape
open Old′ using (fullMark)
import CaTTExp.Binder.Typing Old′.𝕊 as OT
import CaTTExp.Binder.CheckWith
module OC = CaTTExp.Binder.CheckWith Old′.𝕊 OT.cattSide fullMark

ok : ∀ {a} {A : Set a} → Maybe A → Bool
ok = is-just

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = infer Γ t >>= λ r → just (fst r)

wfTy : Ctx → Tm → Bool
wfTy Γ t = ok (tyOf Γ t >>= λ A → ctx? (Γ ▸ A) >>= λ _ → just tt)

one : Tm
one = cst ⊤c

------------------------------------------------------------------------
-- The lax arrow object [D¹, Y] as the lax limit of id_Y (spec §6.1's
-- arrow example with F = id), over Γ = (Y : ⋆).

ΓY : Ctx
ΓY = ε ▸ ⋆

Y : Tm
Y = var 0

idT : Tm → Tm
idT x = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ x)

Arr : P.Ctx
Arr = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (P.var 0) (P.var 1)

TθI : Ctx
TθI = ε ▸ tag ⋆ Y ▸ tag ⋆ Y ▸ tag (arr ⋆ Y Y) (idT Y)

LY : Tm
LY = allTm Arr TθI

λ0 λ1 λ2 : Tm
λ0 = legTm Arr TθI 0 ⟨⟩
λ1 = legTm Arr TθI 1 ⟨⟩
λ2 = legTm Arr TθI 2 ⟨⟩

_ : tyOf ΓY LY ∷ tyOf ΓY λ0 ∷ tyOf ΓY λ1 ∷ []
    ≡ just ⋆ ∷ just (arr ⋆ LY Y) ∷ just (arr ⋆ LY Y) ∷ []
_ = refl

-- The cone cell λ2 : a 2-cell between maps LY → Y.
λ2Ty : Ty
λ2Ty = fromMaybe ⋆ (tyOf ΓY λ2)
  where
  fromMaybe : Ty → Maybe Ty → Ty
  fromMaybe d (just A) = A
  fromMaybe d nothing  = d

_ : dim λ2Ty ≡ 2
_ = refl

-- The arrow of Y named by a point x : ⊤ → [D¹, Y]: λ2 whiskered by x.
arrowAt : Tm → Tm
arrowAt x = Cy.lwT 0 1 x one λ2 λ2Ty

------------------------------------------------------------------------
-- Inv(Y) := Full([D¹, Y]; x. arrowAt x).

TbI : Ctx
TbI = ε ▸ tag ⋆ one ▸ tag ⋆ LY ▸ arr ⋆ one LY ▸[ minv ∷ [] ] tag cTy (arrowAt (bvar 0 2))
  where
  fromTy : Maybe Ty → Ty
  fromTy (just A) = A
  fromTy nothing  = ⋆
  -- the type of c(x), computed over (Y, x) and read with x := the
  -- telescope's variable
  cTy : Ty
  cTy = fromTy (tyOf (ΓY ▸ arr ⋆ one LY) (arrowAt (var 1))) [ ⟨⟩ ,ₛ var 0 ,ₛ bvar 0 2 ]ty

InvY ιI : Tm
InvY = fullOf TbI
ιI   = iotaOf TbI

_ : tyOf ΓY InvY ∷ tyOf ΓY ιI ∷ [] ≡ just ⋆ ∷ just (arr ⋆ InvY LY) ∷ []
_ = refl

------------------------------------------------------------------------
-- FULL-uni.

-- T, L, x, c^inv, W, h, w and the premise entries π (FC.introTelOf).
baseOf : Ctx → FC.Base4
baseOf Tb with base4 Tb
... | just b  = b
... | nothing = FC.b4 one LY ⋆ one []   -- not reached below

baseI : FC.Base4
baseI = baseOf TbI

introTel : Tm → Ty → Tm → Ctx
introTel W B h = introTelOf TbI baseI W B h

intro eps epsI : Tm → Ty → Tm → Tm
intro W B h = bnd (fB kIntro) 0 (introTel W B h) ⟨⟩
eps   W B h = bnd (fB kEps)   0 (introTel W B h) ⟨⟩
epsI  W B h = bnd (fB kEpsI)  0 (introTel W B h) ⟨⟩

-- ⟨ι⟩ : Inv(Y) → Inv(Y). Its premise c(w ; ι) inv holds by (FULL-mark).
_ : tyOf ΓY (intro InvY (arr ⋆ InvY LY) ιI) ≡ just (arr ⋆ InvY InvY)
_ = refl

-- ε : ι ∘ ⟨ι⟩ ⇒ ι, and ε⁻; both with well-formed types.
_ : tyOf ΓY (eps InvY (arr ⋆ InvY LY) ιI)
    ≡ just (arr (arr ⋆ InvY LY) (comp (intro InvY (arr ⋆ InvY LY) ιI) (arr ⋆ InvY InvY) LY ιI) ιI)
_ = refl

_ : wfTy ΓY (eps InvY (arr ⋆ InvY LY) ιI) ∷ wfTy ΓY (epsI InvY (arr ⋆ InvY LY) ιI) ∷ []
    ≡ true ∷ true ∷ []
_ = refl

-- Through a further map: W := ⊤ with a point p : ⊤ → Inv(Y) in Γ, and
-- h := p ; ι. The premise is c(w ; (p ; ι)), a point ending in ι.
Γp : Ctx
Γp = ΓY ▸ arr ⋆ one InvY

hp : Tm
hp = comp (var 1) (arr ⋆ one InvY) LY ιI

_ : tyOf Γp (intro one (arr ⋆ one LY) hp) ≡ just (arr ⋆ one InvY)
_ = refl

-- η : ⟨ι ∘ f⟩ ⇒ f for f := p : ⊤ → Inv(Y), and η⁻.
etaTel : Ctx
etaTel = TbI ▸ tag ⋆ one ▸ tag (arr ⋆ one InvY) (var 1)

_ : tyOf Γp (bnd (fB kEta) 0 etaTel ⟨⟩)
    ≡ just (arr (arr ⋆ one InvY) (intro one (arr ⋆ one LY) hp) (var 1))
_ = refl

_ : wfTy Γp (bnd (fB kEta) 0 etaTel ⟨⟩) ∷ wfTy Γp (bnd (fB kEtaI) 0 etaTel ⟨⟩) ∷ []
    ≡ true ∷ true ∷ []
_ = refl

-- ι is full on cells: a 2-cell α : hp ⇒ hp′ between two maps through ι
-- (two points p, p′ of Inv(Y) and a 2-cell β : p ; ι ⇒ p′ ; ι in Γ)
-- gives ⟨α⟩ : ⟨hp⟩ ⇒ ⟨hp′⟩. α need not be invertible: this is the
-- cell the marked limit [J, –] does not have.
Γc : Ctx
Γc = Γp ▸ arr ⋆ one InvY ▸ arr (arr ⋆ one LY) (comp (var 1) (arr ⋆ one InvY) LY ιI)
                                         (comp (var 2) (arr ⋆ one InvY) LY ιI)

hp′ : Tm
hp′ = comp (var 2) (arr ⋆ one InvY) LY ιI

αTy : Ty
αTy = arr (arr ⋆ one LY) hp hp′

_ : tyOf Γc (intro one αTy (var 3))
    ≡ just (arr (arr ⋆ one InvY) (intro one (arr ⋆ one LY) hp) (intro one (arr ⋆ one LY) hp′))
_ = refl

_ : wfTy Γc (intro one αTy (var 3)) ≡ true
_ = refl

------------------------------------------------------------------------
-- (FULL-mark) in the mark judgment.

-- c(p ; ι) is inv for a point p of Inv(Y) …
_ : mark Γp minv (arrowAt hp) ≡ true
_ = refl

-- … but not c(x) for a point x of [D¹, Y] in general.
Γx : Ctx
Γx = ΓY ▸ arr ⋆ one LY

_ : mark Γx minv (arrowAt (var 1)) ≡ false
_ = refl

------------------------------------------------------------------------
-- Negative.

-- The premise fails for h := id on [D¹, Y]: c(w ; id) is not known inv.
_ : ok (tyOf ΓY (intro LY (arr ⋆ LY LY) (idT LY))) ≡ false
_ = refl

-- … and for a cell between maps that do not factor through ι.
Γd : Ctx
Γd = Γx ▸ arr ⋆ one LY ▸ arr (arr ⋆ one LY) (var 1) (var 2)

_ : ok (tyOf Γd (intro one (arr (arr ⋆ one LY) (var 1) (var 2)) (var 3))) ≡ false
_ = refl

-- ε on a cell is its naturality cylinder (ledger S64(c⁗)(iii); more in
-- CaTTExp.Binder.FullCellsExamples).
_ : ok (tyOf Γc (eps one αTy (var 3))) ≡ true
_ = refl

-- The property cell may mention only the point x: the identity 2-cell
-- on the tag T (bvar 0 0) is rejected, the same cell on x (bvar 0 2)
-- is accepted.
id2 : Tm → Tm → Tm → Tm
id2 a b f = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)) (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 2)) (⟨⟩ ,ₛ a ,ₛ b ,ₛ f)

_ : ok (tyOf ΓY (fullOf (ε ▸ tag ⋆ one ▸ tag ⋆ LY ▸ arr ⋆ one LY
                          ▸ tag (arr (arr ⋆ one one) (bvar 0 0) (bvar 0 0)) (id2 one one (bvar 0 0)))))
  ∷ ok (tyOf ΓY (fullOf (ε ▸ tag ⋆ one ▸ tag ⋆ LY ▸ arr ⋆ one LY
                          ▸ tag (arr (arr ⋆ one LY) (bvar 0 2) (bvar 0 2)) (id2 one LY (bvar 0 2)))))
  ∷ [] ≡ false ∷ true ∷ []
_ = refl

-- The property term may be a map (here the point x itself), or an
-- object term (below): which marks it can have is the mark judgment's
-- business. (FULL-inv as first adopted asked dimension ≥ 2.)
_ : ok (tyOf ΓY (fullOf (ε ▸ tag ⋆ one ▸ tag ⋆ LY ▸ arr ⋆ one LY ▸[ minv ∷ [] ] tag (arr ⋆ one LY) (bvar 0 2)))) ≡ true
_ = refl

-- ε, ε⁻, η, η⁻ are inv (MarksBG's formerMarks, as Binder.Full's head-mark clause).
_ : mark ΓY minv (eps InvY (arr ⋆ InvY LY) ιI) ∷ mark Γp minv (bnd (fB kEta) 0 etaTel ⟨⟩)
    ∷ mark ΓY minv (intro InvY (arr ⋆ InvY LY) ιI) ∷ []
    ≡ true ∷ true ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- The mark-ascription former: mk^ms(∂A, t) : A iff t : A has the marks
-- ms. Over Γθ = (Y, a, b : ⊤ → Y, θ : a ⇒ b with θ inv).

θTy : Ty
θTy = arr (arr ⋆ one Y) (var 1) (var 2)

Γθ Γθ₀ : Ctx
Γθ  = ΓY ▸ arr ⋆ one Y ▸ arr ⋆ one Y ▸[ minv ∷ [] ] θTy
Γθ₀ = ΓY ▸ arr ⋆ one Y ▸ arr ⋆ one Y ▸ θTy           -- θ unmarked

_ : tyOf Γθ (mkOf (minv ∷ []) θTy (var 3)) ∷ tyOf Γθ₀ (mkOf (minv ∷ []) θTy (var 3))
    ∷ tyOf Γθ (mkOf (mps ∷ []) θTy (var 3)) ∷ []
    ≡ just θTy ∷ nothing ∷ just θTy ∷ []
_ = refl

-- The third differs from Binder.Full's instance: θ is a 2-cell, and
-- (INV⇒PS) gives θ ps; fullMark has no such clause.
_ : ok (OC.infer Γθ (mkOf (mps ∷ []) θTy (var 3))) ≡ false
_ = refl

------------------------------------------------------------------------
-- Premises that read Γ's marks (ledger S64(c‴)). Full([D¹, Y]; x. θ inv)
-- with θ a variable of Γ. FULL-uni at h := id: the premise θ inv holds
-- by (MARK) in Γθ, so ⟨id⟩ is typed. With θ unmarked it is not. (The
-- context-free check used before this change rejected both.)

Tθ : Ctx
Tθ = ε ▸ tag ⋆ one ▸ tag ⋆ LY ▸ arr ⋆ one LY ▸[ minv ∷ [] ] tag θTy (var 3)

introθ : Tm
introθ = bnd (fB kIntro) 0 (introTelOf Tθ (baseOf Tθ) LY (arr ⋆ LY LY) (idT LY)) ⟨⟩

_ : tyOf Γθ introθ ∷ tyOf Γθ₀ introθ ∷ []
    ≡ just (arr ⋆ LY (fullOf Tθ)) ∷ nothing ∷ []
_ = refl

-- The judged mark is the one in the telescope: with ms = [ps], the
-- premise θ ps is discharged by (INV⇒PS) from θ inv (θ is a 2-cell).
-- Binder.Full's instance (fullMark) has no such entailment and
-- rejects it.
Tθps : Ctx
Tθps = ε ▸ tag ⋆ one ▸ tag ⋆ LY ▸ arr ⋆ one LY ▸[ mps ∷ [] ] tag θTy (var 3)

_ : ok (tyOf Γθ (bnd (fB kIntro) 0 (introTelOf Tθps (baseOf Tθps) LY (arr ⋆ LY LY) (idT LY)) ⟨⟩))
    ∷ ok (OC.infer Γθ (bnd (fB kIntro) 0 (introTelOf Tθps (baseOf Tθps) LY (arr ⋆ LY LY) (idT LY)) ⟨⟩))
    ∷ [] ≡ true ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- An object mark: Full([D¹, Y]; x. C grpd_1) for an object C of Γ. The
-- property term is an object term (dimension 0), checked by mk₀.

ΓC ΓC₀ : Ctx
ΓC  = ΓY ▸[ mgrpd 1 ∷ [] ] ⋆
ΓC₀ = ΓY ▸ ⋆

TC : Ctx
TC = ε ▸ tag ⋆ one ▸ tag ⋆ LY ▸ arr ⋆ one LY ▸[ mgrpd 1 ∷ [] ] tag ⋆ (var 1)

introC : Tm
introC = bnd (fB kIntro) 0 (introTelOf TC (baseOf TC) LY (arr ⋆ LY LY) (idT LY)) ⟨⟩

_ : tyOf ΓC (fullOf TC) ∷ tyOf ΓC introC ∷ tyOf ΓC₀ introC ∷ []
    ≡ just ⋆ ∷ just (arr ⋆ LY (fullOf TC)) ∷ nothing ∷ []
_ = refl

------------------------------------------------------------------------
-- (FULL-mark) for another mark: Ps(Y) := Full([D¹, Y]; x. c ps), with c
-- the arrow named by x. c(p ; ι) is ps, not inv, for a point p, and
-- ⟨ι⟩ : Ps(Y) → Ps(Y) is typed by that clause.

TbP : Ctx
TbP with TbI
... | Tb ▸[ _ ] A = Tb ▸[ mps ∷ [] ] A
... | ε           = ε

PsY ιP : Tm
PsY = fullOf TbP
ιP  = iotaOf TbP

ΓpP : Ctx
ΓpP = ΓY ▸ arr ⋆ one PsY

hpP : Tm
hpP = comp (var 1) (arr ⋆ one PsY) LY ιP

_ : mark ΓpP mps (arrowAt hpP) ∷ mark ΓpP minv (arrowAt hpP) ∷ []
    ≡ true ∷ false ∷ []
_ = refl

_ : tyOf ΓY (bnd (fB kIntro) 0 (introTelOf TbP (baseOf TbP) PsY (arr ⋆ PsY LY) ιP) ⟨⟩)
    ≡ just (arr ⋆ PsY PsY)
_ = refl

------------------------------------------------------------------------
-- (FULL-mark) is asked at points only. With the property term the
-- point x itself, Full([D¹, Y]; x. x inv), the map id ; ι : Full → LY
-- ends in ι but is not a point, so it is not judged inv (in Cat_ω that
-- would say ∅ ≃ [D¹, Y] for discrete Y). A point p ; ι still is.

TX : Ctx
TX = ε ▸ tag ⋆ one ▸ tag ⋆ LY ▸ arr ⋆ one LY ▸[ minv ∷ [] ] tag (arr ⋆ one LY) (bvar 0 2)

FX ιX : Tm
FX = fullOf TX
ιX = iotaOf TX

idι : Tm
idι = comp (idT FX) (arr ⋆ FX FX) LY ιX

ΓX : Ctx
ΓX = ΓY ▸ arr ⋆ one FX

_ : tyOf ΓY idι ∷ [] ≡ just (arr ⋆ FX LY) ∷ []
_ = refl

_ : mark ΓY minv idι ∷ mark ΓX minv (comp (var 1) (arr ⋆ one FX) LY ιX)
    ∷ ok (tyOf ΓY (mkOf (minv ∷ []) (arr ⋆ FX LY) idι)) ∷ []
    ≡ false ∷ true ∷ false ∷ []
_ = refl

-- ⟨ι⟩ : Full → Full for this former: the premise (w ; ι) inv holds by
-- FULL-mark at the generic point w.
_ : tyOf ΓY (bnd (fB kIntro) 0 (introTelOf TX (baseOf TX) FX (arr ⋆ FX LY) ιX) ⟨⟩)
    ≡ just (arr ⋆ FX FX)
_ = refl

------------------------------------------------------------------------
-- Premises needing chapter 3's coherence clauses (ledger S64(c⁗)(i)).
-- Each is rejected by Binder.Full's instance (fullMark: (MARK),
-- FULL-mark, head marks) and accepted here.

-- (1) The coherence rule. Full([D¹, Y]; x. 1_x inv), the property term
-- the identity 2-cell on the point x. FULL-uni at h := id: the premise
-- 1_{w ; id} inv holds because an identity is a coherence (§3.3's coh
-- rule; it mentions no marked variable).
TI : Ctx
TI = ε ▸ tag ⋆ one ▸ tag ⋆ LY ▸ arr ⋆ one LY
       ▸[ minv ∷ [] ] tag (arr (arr ⋆ one LY) (bvar 0 2) (bvar 0 2)) (id2 one LY (bvar 0 2))

introI : Tm
introI = bnd (fB kIntro) 0 (introTelOf TI (baseOf TI) LY (arr ⋆ LY LY) (idT LY)) ⟨⟩

_ : tyOf ΓY introI ∷ [] ≡ just (arr ⋆ LY (fullOf TI)) ∷ []
_ = refl

_ : ok (OC.infer ΓY introI) ≡ false
_ = refl

-- (2) Whiskering an inv-marked variable of Γ. Over Γg = (Y, a, b : ⊤ → Y,
-- θ : a ⇒ b inv, Z, g : Y → Z): Full([D¹, Y]; x. (θ ▹ g) inv). The premise
-- (θ ▹ g) inv needs the coh rule's operation case with an inv factor
-- (θ), which fullMark lacks.
Γg : Ctx
Γg = Γθ ▸ ⋆ ▸ arr ⋆ Y (var 4)

θg : Tm
θg = Cy.rwT 0 1 (var 3) θTy (var 4) (var 5)

θgTy : Ty
θgTy = arr (arr ⋆ one (var 4)) (comp (var 1) (arr ⋆ one Y) (var 4) (var 5)) (comp (var 2) (arr ⋆ one Y) (var 4) (var 5))

_ : tyOf Γg θg ∷ [] ≡ just θgTy ∷ []
_ = refl

_ : mark Γg minv θg ∷ fullMark Γg minv θg ∷ [] ≡ true ∷ false ∷ []
_ = refl

Tg : Ctx
Tg = ε ▸ tag ⋆ one ▸ tag ⋆ LY ▸ arr ⋆ one LY ▸[ minv ∷ [] ] tag θgTy θg

introg : Tm
introg = bnd (fB kIntro) 0 (introTelOf Tg (baseOf Tg) LY (arr ⋆ LY LY) (idT LY)) ⟨⟩

_ : tyOf Γg introg ∷ [] ≡ just (arr ⋆ LY (fullOf Tg)) ∷ []
_ = refl

_ : ok (OC.infer Γg introg) ≡ false
_ = refl

-- … and with θ unmarked it is rejected here too.
Γg₀ : Ctx
Γg₀ = Γθ₀ ▸ ⋆ ▸ arr ⋆ Y (var 4)

_ : ok (tyOf Γg₀ introg) ≡ false
_ = refl

-- (3) FULL-mark fed into a coherence clause. For a point p of Inv(Y),
-- c(p ; ι) is inv by FULL-mark (the term hook), and its whisker by a map
-- g : Y → Z is inv by the coh rule reading that judgment through γ.
-- fullMark has the first and not the second.
Γpg : Ctx
Γpg = Γp ▸ ⋆ ▸ arr ⋆ Y (var 2)

arrTy : Ty
arrTy with tyOf Γp (arrowAt hp)
... | just A  = A
... | nothing = ⋆

_ : dim arrTy ≡ 2
_ = refl

whiskAt : Tm
whiskAt = Cy.rwT 0 1 (arrowAt hp) arrTy (var 2) (var 3)

_ : ok (tyOf Γpg whiskAt) ≡ true
_ = refl

_ : mark Γpg minv (arrowAt hp) ∷ mark Γpg minv whiskAt
    ∷ fullMark Γpg minv (arrowAt hp) ∷ fullMark Γpg minv whiskAt ∷ []
    ≡ true ∷ true ∷ true ∷ false ∷ []
_ = refl

-- (4) That judgment discharges a premise: Full(Inv(Y); x. (c(x ; ι) ▹ g) inv)
-- over Γ = (Y, Z, g). ⟨id⟩ : Inv(Y) → Full(…) is typed: the premise at the
-- generic point w is (c((w ; id) ; ι) ▹ g) inv, by FULL-mark and then the
-- coh rule. Binder.Full's instance rejects it.
ΓZ : Ctx
ΓZ = ΓY ▸ ⋆ ▸ arr ⋆ Y (var 1)

-- c(x ; ι) ▹ g with x the binder's point (bvar 0 2), its type over Γ.
xι : Tm
xι = comp (bvar 0 2) (arr ⋆ one InvY) LY ιI

arrTyX : Ty
arrTyX with tyOf (ΓZ ▸ arr ⋆ one InvY) (arrowAt (comp (var 3) (arr ⋆ one InvY) LY ιI))
... | just A  = A [ ⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2 ,ₛ bvar 0 2 ]ty
... | nothing = ⋆

cW : Tm
cW = Cy.rwT 0 1 (arrowAt xι) arrTyX (var 1) (var 2)

cWTy : Ty
cWTy with tyOf (ΓZ ▸ arr ⋆ one InvY) (Cy.rwT 0 1 (arrowAt (comp (var 3) (arr ⋆ one InvY) LY ιI))
                                         (fromJ (tyOf (ΓZ ▸ arr ⋆ one InvY) (arrowAt (comp (var 3) (arr ⋆ one InvY) LY ιI))))
                                         (var 1) (var 2))
  where
  fromJ : Maybe Ty → Ty
  fromJ (just A) = A
  fromJ nothing  = ⋆
... | just A  = A [ ⟨⟩ ,ₛ var 0 ,ₛ var 1 ,ₛ var 2 ,ₛ bvar 0 2 ]ty
... | nothing = ⋆

TW : Ctx
TW = ε ▸ tag ⋆ one ▸ tag ⋆ InvY ▸ arr ⋆ one InvY ▸[ minv ∷ [] ] tag cWTy cW

introW : Tm
introW = bnd (fB kIntro) 0 (introTelOf TW (baseOf TW) InvY (arr ⋆ InvY InvY) (idT InvY)) ⟨⟩

_ : ok (tyOf ΓZ (fullOf TW)) ∷ ok (tyOf ΓZ introW) ∷ ok (OC.infer ΓZ introW) ∷ []
    ≡ true ∷ true ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- Controls: the rejections under OC above come from the mark judgment.
-- With the mark list [] in place of [inv], OC accepts the same intros
-- (1) at the identity-cell property, (2) at the whisker θ ▹ g and
-- (4) at TW, so OC's side condition is not what rejects them.

private
  TI0 Tg0 TW0 : Ctx
  TI0 = ε ▸ tag ⋆ one ▸ tag ⋆ LY ▸ arr ⋆ one LY
         ▸[ [] ] tag (arr (arr ⋆ one LY) (bvar 0 2) (bvar 0 2)) (id2 one LY (bvar 0 2))
  Tg0 = ε ▸ tag ⋆ one ▸ tag ⋆ LY ▸ arr ⋆ one LY ▸[ [] ] tag θgTy θg
  TW0 = ε ▸ tag ⋆ one ▸ tag ⋆ InvY ▸ arr ⋆ one InvY ▸[ [] ] tag cWTy cW

_ : ok (OC.infer ΓY (bnd (fB kIntro) 0 (introTelOf TI0 (baseOf TI0) LY (arr ⋆ LY LY) (idT LY)) ⟨⟩))
  ∷ ok (OC.infer Γg (bnd (fB kIntro) 0 (introTelOf Tg0 (baseOf Tg0) LY (arr ⋆ LY LY) (idT LY)) ⟨⟩))
  ∷ ok (OC.infer ΓZ (bnd (fB kIntro) 0 (introTelOf TW0 (baseOf TW0) InvY (arr ⋆ InvY InvY) (idT InvY)) ⟨⟩))
  ∷ [] ≡ true ∷ true ∷ true ∷ []
_ = refl
