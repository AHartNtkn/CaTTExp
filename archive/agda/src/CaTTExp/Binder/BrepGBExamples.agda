------------------------------------------------------------------------
-- Chapter 8 as BREP terms, checked (ledger S40(e), Agda part).
--
-- Every statement is `refl`, run by the certified checker
-- (CaTTExp.Binder.CheckWith, plain CaTT's side condition) over the
-- signature of CaTTExp.Binder.BrepMM, and by Gray/Biclosed's checker
-- (CaTTExp.Gray.Biclosed.Typing.infer).
--
-- `agree n Γᴳ t`: the translated context is well formed; Gray/Biclosed
-- infers a type τ for t; the certified checker infers a type for the
-- image of t; it is syntactically the image of τ; and it is a well
-- formed type. Checked for:
--   * the corollas m_{U,V}, pt, e^ℓ, e^r, also at nested formulas;
--   * the row maps r(x) of pairR and evLR (one-slot composites);
--   * the level-0 goals c and ε of pairR [] U V [] Z, unitR [] [] Z,
--     evLR Φ A C (Φ of length 0 and 2) and evRR Φ A C, at the identity
--     instance and at an instance with composite formulas.
-- Directly in the kernel: Λ, β⁻, η, η⁻ of a residual; η for ⊗; a
-- residual with two entries; a residual over a nonempty bound part;
-- the list former and the slot action alone. Negatives: ⟪S⟫ as a
-- former, a slot action with no L and R, a leg out of range, a body of
-- the wrong type, an L mentioning the bound part, an η at a map of the
-- wrong type, ∀ with an apex, a multimap entry whose input list
-- contains a sort (outside the positivity fragment), and terms with no
-- image (an inner-slot row, a level-1 goal).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Brep using (brep; kAll; kLam; kBeta; kBetaI; kEta; kEtaI; pt)
open import CaTTExp.Binder.BrepMM
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
import CaTTExp.Gray.Biclosed.Syntax as G
import CaTTExp.Gray.Biclosed.Typing as GT

module CaTTExp.Binder.BrepGBExamples where

data NK : Set where
  ⊤c : NK

base : MBase
base = record
  { K         = NK
  ; _==K_     = λ _ _ → true
  ; ==K-sound = λ { ⊤c ⊤c _ → refl }
  ; ty        = λ _ → Syntax.⋆
  ; Valid     = λ _ → ⊤
  ; valid?    = λ _ → just tt
  ; top?      = λ _ → true
  }
  where import CaTTExp.Binder.Syntax NK MF as Syntax

𝕊 = mmSig base coneShape

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark
open MMConstruction NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape
  using (lstT; actT; allR; legR; tag; comp; allTm; legTm; lamOf)
open import CaTTExp.Binder.BrepGB NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape

ok : ∀ {a} {A : Set a} → Maybe A → Bool
ok = is-just

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = infer Γ t >>= λ r → just (fst r)

wfTy : Ctx → Tm → Bool
wfTy Γ t = ok (tyOf Γ t >>= λ A → ctx? (Γ ▸ A) >>= λ _ → just tt)

agree : Nat → G.Ctx → G.Tm → Bool
agree n Γᴳ t = ok (
  ctxT n Γᴳ >>= λ Γ → ctx? Γ >>= λ _ →
  GT.infer Γᴳ t >>= λ τ → ctyT n Γᴳ τ >>= λ A →
  trTm n Γᴳ t >>= λ t′ → tyOf Γ t′ >>= λ B →
  if A ==Ty B then (ctx? (Γ ▸ B) >>= λ _ → just tt) else nothing)

o : Nat → G.Fm
o = G.obj

------------------------------------------------------------------------
-- Corollas.

_ : agree 2 [] (G.mP (o 0) (o 1)) ∷ agree 0 [] G.pt ∷
    agree 2 [] (G.eL (o 0) (o 1)) ∷ agree 2 [] (G.eR (o 0) (o 1)) ∷
    agree 3 [] (G.mP (o 0 G.⊗ o 1) (o 2 G.\\ o 0)) ∷
    agree 2 [] (G.eL (o 0 G.⊗ o 1) (G.rep (G.disk 0))) ∷
    agree 2 [] (G.eR (o 0 G.// o 1) (o 1 G.⊗ G.rep (G.disk 0))) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- The types, spelled out: m_{U,V} : ⟪U,V⟫ → U ⊗ V, e^ℓ : ⟪A, A\C⟫ → C.
_ : tyOf (ε ▸ ⋆ ▸ ⋆) (genLam (lstT (var 0 ∷ var 1 ∷ [])))
    ≡ just (arr ⋆ (lstT (var 0 ∷ var 1 ∷ [])) (tensorT (var 0) (var 1)))
_ = refl

_ : tyOf (ε ▸ ⋆ ▸ ⋆) (legR shL (TθH (var 0) (var 1)) 0 ⟨⟩)
    ≡ just (arr ⋆ (lstT (var 0 ∷ lhomT (var 0) (var 1) ∷ [])) (var 1))
_ = refl

-- Not vacuous: e^ℓ's image does not have e^r's type.
_ : (ok (ctyT 2 [] (G.op (((o 1 G.// o 0) ∷ o 0 ∷ []) G.▸ o 1)) >>= λ A →
       tyOf (ε ▸ ⋆ ▸ ⋆) (legR shL (TθH (var 0) (var 1)) 0 ⟨⟩) >>= λ B →
       if A ==Ty B then just tt else nothing)) ≡ false
_ = refl

------------------------------------------------------------------------
-- Row maps: r(x) = x ∘ m_{U,V} (pairR) and e^ℓ ∘ (1_A, x) (evLR).

_ : agree 3 (G.op (((o 0 G.⊗ o 1) ∷ []) G.▸ o 2) ∷ [])
            (G.comp (G.var 0) (G.mP (o 0) (o 1) ∷ [])) ≡ true
_ = refl

_ : agree 4 (G.op ((o 1 ∷ o 2 ∷ []) G.▸ (o 0 G.\\ o 3)) ∷ [])
            (G.comp (G.eL (o 0) (o 3)) (G.idt (o 0) ∷ G.var 0 ∷ [])) ≡ true
_ = refl

_ : agree 4 (G.op ((o 1 ∷ o 2 ∷ []) G.▸ (o 3 G.// o 0)) ∷ [])
            (G.comp (G.eR (o 0) (o 3)) (G.var 0 ∷ G.idt (o 0) ∷ [])) ≡ true
_ = refl

-- Row maps at inner slots and of unitR: x ∘ (1_A, m_{U,V}), x ∘ pt and
-- x ∘ (pt, 1_A). (The maps translate; their cut goals do not, see
-- BrepGB's scope.)
_ : agree 4 (G.op ((o 0 ∷ (o 1 G.⊗ o 2) ∷ []) G.▸ o 3) ∷ [])
            (G.comp (G.var 0) (G.idt (o 0) ∷ G.mP (o 1) (o 2) ∷ [])) ∷
    agree 1 (G.op ((G.rep (G.disk 0) ∷ []) G.▸ o 0) ∷ []) (G.comp (G.var 0) (G.pt ∷ [])) ∷
    agree 2 (G.op ((G.rep (G.disk 0) ∷ o 0 ∷ []) G.▸ o 1) ∷ [])
            (G.comp (G.var 0) (G.pt ∷ G.idt (o 0) ∷ [])) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl

------------------------------------------------------------------------
-- Level-0 goals.

idφ : Nat → List G.Fm
idφ zero    = []
idφ (suc k) = idφ k ++ (o k ∷ [])

-- pairR [] U V [] Z: c = π_{(Z,b)}, ε = β_{(Z,b)}.
ρP : G.Row
ρP = G.pairR [] (o 0) (o 1) [] (o 2)

tP : G.Tmpl
tP = G.tmpl ρP 1 G.inv 0

ΓP : G.Ctx
ΓP = G.op ((o 0 ∷ o 1 ∷ []) G.▸ o 2) ∷ []

_ : agree 3 ΓP (G.here tP G.gc (idφ 3) (G.var 0 ∷ [])) ∷
    agree 3 ΓP (G.here tP G.gε (idφ 3) (G.var 0 ∷ [])) ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- The same at U := A ⊗ B, V := C, Z := A\B.
φP′ : List G.Fm
φP′ = (o 0 G.⊗ o 1) ∷ o 2 ∷ (o 0 G.\\ o 1) ∷ []

ΓP′ : G.Ctx
ΓP′ = G.op (((o 0 G.⊗ o 1) ∷ o 2 ∷ []) G.▸ (o 0 G.\\ o 1)) ∷ []

_ : agree 3 ΓP′ (G.here tP G.gc φP′ (G.var 0 ∷ [])) ∷
    agree 3 ΓP′ (G.here tP G.gε φP′ (G.var 0 ∷ [])) ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- The ε goal spelled out: β : Λm ; π_{(Z,b)} ⇒ b.
_ : tyOf (ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (lstT (var 0 ∷ var 1 ∷ [])) (var 2))
         (genBeta (lstT (var 0 ∷ var 1 ∷ [])) (var 2) (var 3))
    ≡ just (arr (arr ⋆ (lstT (var 0 ∷ var 1 ∷ [])) (var 2))
                (comp (genLam (lstT (var 0 ∷ var 1 ∷ [])))
                      (arr ⋆ (lstT (var 0 ∷ var 1 ∷ [])) (tensorT (var 0) (var 1))) (var 2)
                      (genLeg (lstT (var 0 ∷ var 1 ∷ [])) (var 2) (var 3)))
                (var 3))
_ = refl

-- unitR [] [] Z.
tU : G.Tmpl
tU = G.tmpl (G.unitR [] [] (o 0)) 1 G.inv 0

ΓU : G.Ctx
ΓU = G.op (([]) G.▸ o 0) ∷ []

_ : agree 1 ΓU (G.here tU G.gc (idφ 1) (G.var 0 ∷ [])) ∷
    agree 1 ΓU (G.here tU G.gε (idφ 1) (G.var 0 ∷ [])) ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- evLR Φ A C, Φ of length 2 and 0: c = Λb, ε = β : ⟪A, Λb⟫ ; e^ℓ ⇒ b.
tL : G.Tmpl
tL = G.tmpl (G.evLR (o 1 ∷ o 2 ∷ []) (o 0) (o 3)) 2 G.inv 0

ΓL : G.Ctx
ΓL = G.op ((o 0 ∷ o 1 ∷ o 2 ∷ []) G.▸ o 3) ∷ []

_ : agree 4 ΓL (G.here tL G.gc (idφ 4) (G.var 0 ∷ [])) ∷
    agree 4 ΓL (G.here tL G.gε (idφ 4) (G.var 0 ∷ [])) ∷ [] ≡ true ∷ true ∷ []
_ = refl

tL0 : G.Tmpl
tL0 = G.tmpl (G.evLR [] (o 0) (o 1)) 0 G.inv 0

ΓL0 : G.Ctx
ΓL0 = G.op ((o 0 ∷ []) G.▸ o 1) ∷ []

_ : agree 2 ΓL0 (G.here tL0 G.gc (idφ 2) (G.var 0 ∷ [])) ∷
    agree 2 ΓL0 (G.here tL0 G.gε (idφ 2) (G.var 0 ∷ [])) ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- evLR at composite formulas: Φ := (A ⊗ B), A := I, C := B/A.
φL′ : List G.Fm
φL′ = G.rep (G.disk 0) ∷ (o 0 G.⊗ o 1) ∷ (o 1 G.// o 0) ∷ []

tL1 : G.Tmpl
tL1 = G.tmpl (G.evLR (o 1 ∷ []) (o 0) (o 2)) 1 G.inv 0

ΓL′ : G.Ctx
ΓL′ = G.op ((G.rep (G.disk 0) ∷ (o 0 G.⊗ o 1) ∷ []) G.▸ (o 1 G.// o 0)) ∷ []

_ : agree 2 ΓL′ (G.here tL1 G.gc φL′ (G.var 0 ∷ [])) ∷
    agree 2 ΓL′ (G.here tL1 G.gε φL′ (G.var 0 ∷ [])) ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- evRR Φ A C.
tR : G.Tmpl
tR = G.tmpl (G.evRR (o 0 ∷ o 1 ∷ []) (o 2) (o 3)) 2 G.inv 0

ΓR : G.Ctx
ΓR = G.op ((o 0 ∷ o 1 ∷ o 2 ∷ []) G.▸ o 3) ∷ []

_ : agree 4 ΓR (G.here tR G.gc (idφ 4) (G.var 0 ∷ [])) ∷
    agree 4 ΓR (G.here tR G.gε (idφ 4) (G.var 0 ∷ [])) ∷ [] ≡ true ∷ true ∷ []
_ = refl

-- No image: pairR with L nonempty (an inner slot), and a level-1 goal.
_ : ok (trTm 4 (G.op ((o 0 ∷ o 1 ∷ o 2 ∷ []) G.▸ o 3) ∷ [])
          (G.here (G.tmpl (G.pairR (o 0 ∷ []) (o 1) (o 2) [] (o 3)) 2 G.inv 0) G.gc (idφ 4) (G.var 0 ∷ [])))
    ∷ ok (trTm 3 ΓP (G.here (G.tmpl ρP 1 G.inv 1) G.gc (idφ 3) (G.var 0 ∷ []))) ∷ []
    ≡ false ∷ false ∷ []
_ = refl

------------------------------------------------------------------------
-- Residuals directly in the kernel.

-- Γ = (A, C, P, Q : ⋆, f : ⟪P,Q⟫ → A\C, b : ⟪A,P,Q⟫ → C).
AC : Tm
AC = lhomT (var 0) (var 1)

ΓH : Ctx
ΓH = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (lstT (var 2 ∷ var 3 ∷ [])) AC
       ▸ arr ⋆ (lstT (var 0 ∷ var 2 ∷ var 3 ∷ [])) (var 1)

PQ : List Tm
PQ = var 2 ∷ var 3 ∷ []

etaTel : Tm → Ctx
etaTel f = apexTel (TθH (var 0) (var 1)) PQ ▸ tag (arr ⋆ (lstT PQ) AC) f

-- η at f: Λ(⟪A, f⟫ ; e^ℓ) ⇒ f, and η⁻; β⁻ at b; all well formed.
_ : wfTy ΓH (bnd (rsd rEta shL 2) 0 (etaTel (var 4)) ⟨⟩) ∷
    wfTy ΓH (bnd (rsd rEtaI shL 2) 0 (etaTel (var 4)) ⟨⟩) ∷
    wfTy ΓH (bnd (rsd rBetaI shL 2) 0 (resTel shL (var 0) (var 1) PQ (var 5)) ⟨⟩) ∷
    wfTy ΓH (resLam shL (var 0) (var 1) PQ (var 5)) ∷ []
    ≡ true ∷ true ∷ true ∷ true ∷ []
_ = refl

-- η's type spelled out.
_ : tyOf ΓH (bnd (rsd rEta shL 2) 0 (etaTel (var 4)) ⟨⟩)
    ≡ just (arr (arr ⋆ (lstT PQ) AC)
                (resLam shL (var 0) (var 1) PQ
                   (comp (actT (var 0 ∷ []) PQ AC [] (var 4))
                         (arr ⋆ (lstT (var 0 ∷ PQ)) (lstT (var 0 ∷ AC ∷ []))) (var 1)
                         (legR shL (TθH (var 0) (var 1)) 0 ⟨⟩)))
                (var 4))
_ = refl

-- η for ⊗ at f : ⟪U,V⟫ → U ⊗ V (Brep's η with a list apex).
ΓT : Ctx
ΓT = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (lstT (var 0 ∷ var 1 ∷ [])) (tensorT (var 0) (var 1))

_ : wfTy ΓT (bnd (old (brep kEta pt)) 0
              (TθW (lstT (var 0 ∷ var 1 ∷ [])) ▸ tag ⋆ (lstT (var 0 ∷ var 1 ∷ []))
                 ▸ tag (arr ⋆ (lstT (var 0 ∷ var 1 ∷ [])) (tensorT (var 0) (var 1))) (var 2)) ⟨⟩)
    ≡ true
_ = refl

-- Two entries, (A, Φ ▸ C) and (Φ, B ▸ D): Γ = (A, B, C, D, P : ⋆,
-- c₀ : ⟪A,P⟫ → C, c₁ : ⟪P,B⟫ → D).
sh2 : Shape
sh2 = (1 , 0) ∷ (0 , 1) ∷ []

Tθ2 : Ctx
Tθ2 = ε ▸ tag ⋆ (var 0) ▸ tag ⋆ (var 2) ▸ tag ⋆ (var 1) ▸ tag ⋆ (var 3)

Γ2 : Ctx
Γ2 = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (lstT (var 0 ∷ var 4 ∷ [])) (var 2)
       ▸ arr ⋆ (lstT (var 4 ∷ var 1 ∷ [])) (var 3)

lam2Tel : Ctx
lam2Tel = Tθ2 ▸ tag ⋆ (var 4) ▸ tag (arr ⋆ (lstT (var 0 ∷ var 4 ∷ [])) (var 2)) (var 5)
              ▸ tag (arr ⋆ (lstT (var 4 ∷ var 1 ∷ [])) (var 3)) (var 6)

_ : tyOf Γ2 (legR sh2 Tθ2 1 ⟨⟩) ≡ just (arr ⋆ (lstT (allR sh2 Tθ2 ∷ var 1 ∷ [])) (var 3))
_ = refl

_ : tyOf Γ2 (bnd (rsd rLam sh2 1) 0 lam2Tel ⟨⟩) ≡ just (arr ⋆ (var 4) (allR sh2 Tθ2))
_ = refl

_ : wfTy Γ2 (bnd (rsd rBeta sh2 1) 1 lam2Tel ⟨⟩) ∷ wfTy Γ2 (bnd (rsd rBeta sh2 1) 0 lam2Tel ⟨⟩) ∷
    ok (tyOf Γ2 (bnd (rsd rBeta sh2 1) 2 lam2Tel ⟨⟩)) ∷ []
    ≡ true ∷ true ∷ false ∷ []
_ = refl

-- A nonempty bound part: ∀(X, s : A → X).(e : ⟪B, Φ⟫ → X), over
-- Γ = (A, B, P : ⋆, h : ⟪B,P⟫ → A, Z : ⋆, g : A → Z).
ΔX : Ctx
ΔX = ε ▸ ⋆ ▸ arr ⋆ (var 0) X

TθX : Ctx
TθX = ΔX ▸ tag ⋆ (var 1) ▸ tag ⋆ X

ΓX : Ctx
ΓX = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (lstT (var 1 ∷ var 2 ∷ [])) (var 0) ▸ ⋆ ▸ arr ⋆ (var 0) (var 4)

σX : Sub
σX = ⟨⟩ ,ₛ var 4 ,ₛ var 5

-- the body h ; s : ⟪B,P⟫ → X, over Γ, Δ
lamXTel : Ctx
lamXTel = TθX ▸ tag ⋆ (var 2)
              ▸ tag (arr ⋆ (lstT (var 1 ∷ var 2 ∷ [])) X)
                    (comp (var 3) (arr ⋆ (lstT (var 1 ∷ var 2 ∷ [])) (var 0)) X (bvar 0 1))

_ : tyOf ΓX (legR shL TθX 0 σX) ≡ just (arr ⋆ (lstT (var 1 ∷ allR shL TθX ∷ [])) (var 4))
_ = refl

_ : wfTy ΓX (bnd (rsd rLam shL 1) 0 lamXTel ⟨⟩) ∷ wfTy ΓX (bnd (rsd rBeta shL 1) 0 lamXTel σX) ∷
    wfTy ΓX (bnd (rsd rBetaI shL 1) 0 lamXTel σX) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl

-- η over the nonempty bound part, at f : P → ∀(X, s).(e : ⟪B, Φ⟫ → X).
ΓXf : Ctx
ΓXf = ΓX ▸ arr ⋆ (var 2) (allR shL TθX)

_ : wfTy ΓXf (bnd (rsd rEta shL 1) 0 (TθX ▸ tag ⋆ (var 2) ▸ tag (arr ⋆ (var 2) (allR shL TθX)) (var 6)) ⟨⟩)
    ≡ true
_ = refl

-- The list former and the slot action alone: ⟪⟫, ⟪A,B,C⟫ : ⋆, and
-- ⟪A, f⟫ : A → ⟪A, S⟫ for f : ⟪⟫ → S (Φ empty).
ΓS : Ctx
ΓS = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (lstT []) (var 1)

_ : tyOf ΓS (lstT []) ∷ tyOf ΓS (lstT (var 0 ∷ var 1 ∷ var 0 ∷ [])) ∷
    tyOf ΓS (actT (var 0 ∷ []) [] (var 1) [] (var 2)) ∷ []
    ≡ just ⋆ ∷ just ⋆ ∷ just (arr ⋆ (var 0) (lstT (var 0 ∷ var 1 ∷ []))) ∷ []
_ = refl

------------------------------------------------------------------------
-- Negatives. Each term's telescope and arguments are well typed; only
-- the side condition named in the comment fails (the positive control
-- is the matching example above).

-- ΓH with k : ⟪P,Q⟫ → C and f′ : ⟪Q,P⟫ → A\C.
ΓH′ : Ctx
ΓH′ = ΓH ▸ arr ⋆ (lstT PQ) (var 1) ▸ arr ⋆ (lstT (var 3 ∷ var 2 ∷ [])) AC

_ : ok (tyOf ΓS (bnd (lst 1) 0 ε (⟨⟩ ,ₛ var 0)))                              -- ⟪S⟫ as a former
  ∷ ok (tyOf ΓS (bnd (act 0 0 0) 0 ε (⟨⟩ ,ₛ var 1 ,ₛ var 2)))                -- no L, no R
  ∷ ok (tyOf (ε ▸ ⋆ ▸ ⋆) (legR shL (TθH (var 0) (var 1)) 1 ⟨⟩))              -- leg out of range
  ∷ ok (tyOf ΓH′ (bnd (rsd rLam shL 2) 0                                      -- body k misses A
         (apexTel (TθH (var 0) (var 1)) PQ ▸ tag (arr ⋆ (lstT PQ) (var 1)) (var 6)) ⟨⟩))
  ∷ ok (tyOf ΓX (allR shL (ΔX ▸ tag ⋆ X ▸ tag ⋆ X)))                         -- L mentions X
  ∷ ok (tyOf ΓH′ (bnd (rsd rEta shL 2) 0                                      -- f′'s apex reversed
         (apexTel (TθH (var 0) (var 1)) PQ ▸ tag (arr ⋆ (lstT (var 3 ∷ var 2 ∷ [])) AC) (var 7)) ⟨⟩))
  ∷ ok (tyOf (ε ▸ ⋆ ▸ ⋆) (bnd (rsd rAll shL 1) 0 (TθH (var 0) (var 1)) ⟨⟩))  -- ∀ with n ≠ 0
  ∷ []
  ≡ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []
_ = refl

-- (X, m : ⟪X, U⟫ → X), a sort in a list source, was a negative here
-- until S77(m) (notes/archive/integrated-kernel.md K-I18). An operation out of the list
-- ⟪X, U⟫ is a binary operation X ⊗ U → X, and spec §9.3 admits ⊗ with
-- fixed objects in operation sources, so it now forms (lists of sources
-- are sources, `Brep.lstSrc`).
_ : ok (tyOf (ε ▸ ⋆) (allTm pt (ε ▸ ⋆ ▸ arr ⋆ (lstT (X ∷ var 0 ∷ [])) X ▸ tag ⋆ X))) ≡ true
_ = refl

-- The telescopes of the two negatives over ΓH′ are well formed (their
-- tags mention no bound variable, so opening them changes nothing), as
-- is (X : ⋆, m : ⟪X, U⟫ → X) ▸ tag ⋆ X opened over (U : ⋆).
_ : ok (ctx? (ΓH′ ⧺ (apexTel (TθH (var 0) (var 1)) PQ ▸ tag (arr ⋆ (lstT PQ) (var 1)) (var 6)))) ∷
    ok (ctx? (ΓH′ ⧺ (apexTel (TθH (var 0) (var 1)) PQ ▸ tag (arr ⋆ (lstT (var 3 ∷ var 2 ∷ [])) AC) (var 7)))) ∷
    ok (ctx? (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (lstT (var 1 ∷ var 0 ∷ [])) (var 1) ▸ tag ⋆ (var 1))) ∷ []
    ≡ true ∷ true ∷ true ∷ []
_ = refl
