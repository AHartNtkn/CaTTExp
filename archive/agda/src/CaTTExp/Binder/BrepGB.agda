------------------------------------------------------------------------
-- Chapter 8's connectives, corollas and level-0 cut goals as BREP terms
-- (ledger S40(e), Agda part; notes/archive/chapter8-brep-agda.md step 3).
--
-- A translation from the syntax of CaTTExp.Gray.Biclosed (formulas,
-- multimap terms, cell types, the `here` goals of the templates) into
-- the binder kernel with BREP's formers and the list/slot/residual
-- formers of CaTTExp.Binder.BrepMM. The translation reads a context
-- with n object variables and Gray/Biclosed context Γᴳ as the kernel
-- context
--
--   (obj 0 … obj n-1 : ⋆) ⧺ (the entries of Γᴳ, translated)
--
-- so obj i ↦ var i and Gray/Biclosed's var i ↦ var (n + i). Then:
--
--   formulas      U ⊗ V   ↦  ∀(X, m : ⟪U,V⟫ → X).X        (Brep at pt)
--                 ⟦D⁰⟧    ↦  I := ∀(X, x : ⟪⟫ → X).X      (Brep at pt)
--                 A \\ C  ↦  A\C := ∀().(e : ⟪A, Φ⟫ → C)  (rsd, [(1,0)])
--                 C // A  ↦  C/A := ∀().(e : ⟪Φ, A⟫ → C)  (rsd, [(0,1)])
--                 other ⟦Θ⟧, ⟦Θ⟧♭: no image
--   types         (S₁ … S_k ▸ T) ↦ ⟪S₁ … S_k⟫ → T;  hom m g A s t ↦
--                 s →_A t (the mode and the time slot are dropped)
--   corollas      m_{U,V} ↦ Λm : ⟪U,V⟫ → U ⊗ V   (Λ at the generic
--                 model's entry m),  pt ↦ Λx : ⟪⟫ → I,
--                 e^ℓ ↦ π : ⟪A, A\C⟫ → C,  e^r ↦ π : ⟪C/A, A⟫ → C
--   composites    f ∘ (1_L, g, 1_R) ↦ ⟪L, g, R⟫ ; f  (one-slot planar
--                 substitution; other composites have no image)
--   level-0 goals, at the outer slots (L = R = [] for pairR and
--   unitR; every Φ for evLR and evRR), for the ball b : B(ρ):
--     pairR [] U V [] Z:  c ↦ π_{(Z,b)} : U ⊗ V → Z,
--                         ε ↦ β_{(Z,b)} : Λm ; π_{(Z,b)} ⇒ b
--     unitR [] [] Z:      c ↦ π_{(Z,b)} : I → Z,   ε ↦ β_{(Z,b)}
--     evLR Φ A C:         c ↦ Λb : ⟪Φ⟫ → A\C,
--                         ε ↦ β : ⟪A, Λb⟫ ; e^ℓ ⇒ b
--     evRR Φ A C:         c ↦ Λb : ⟪Φ⟫ → C/A,
--                         ε ↦ β : ⟪Λb, A⟫ ; e^r ⇒ b
--
-- What is checked (CaTTExp.Binder.BrepGBExamples): for each example
-- term t, Gray/Biclosed's checker infers a type τ, the certified binder
-- checker infers a type for the image of t, and the two agree with the
-- image of τ syntactically (`agree`).
--
-- Scope (what has no image). Rows at an inner slot (pairR and unitR
-- with L or R nonempty, probeR, shapeR), goals at levels ≥ 1, glue,
-- composites with more than one non-identity slot, p_{Δ,Θ} (the probe
-- corolla and row are to be replaced by clause (a′), encoded at n = 0
-- only, in CaTTExp.Binder.BrepGBMark), ι_Θ and
-- representables other than ⟦D⁰⟧. The inner-slot rows come from the
-- outer ones by currying through \ and / (Lemma R), and their cut goals
-- need the slot-action coherence that CaTTExp.Binder.BrepMM does not
-- encode. Reading ⟦D⁰⟧ as I combines two steps of chapter 8,
-- ⟦D⁰⟧ ≃ ⊤ (Yoneda) and A1 (I → ⊤ is inv), and replaces the invertible
-- comparison by syntactic identity: the unitR goals are checked against
-- I's BREP universal property. It is a choice of this translation, not
-- derived. The invertibility of ε
-- (mode inv) is witnessed by β⁻, which is a term but whose inverse laws
-- are not encoded for these formers (CaTTExp.Binder.BrepCoh has them for
-- Brep's formers at pt, which covers pairR and unitR, but this module
-- does not combine the two signatures).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepMM
import CaTTExp.Gray.Biclosed.Syntax as G
import CaTTExp.Gray.Biclosed.Typing as GT

module CaTTExp.Binder.BrepGB (K : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx) where

open Syntax K MF
open MMConstruction K _==K_ ==K-sound top? shape

------------------------------------------------------------------------
-- The connectives.

X : Tm
X = bvar 0 0

-- Δ ⧺ θ-tag for ⊗ and I: (X : ⋆, m : W → X) ▸ tag ⋆ X.
TθW : Tm → Ctx
TθW W = ε ▸ ⋆ ▸ arr ⋆ W X ▸ tag ⋆ X

tensorT : Tm → Tm → Tm
tensorT u v = allTm pt (TθW (lstT (u ∷ v ∷ [])))

unitT : Tm
unitT = allTm pt (TθW (lstT []))

-- The entry tags of A\C and C/A: L-tag or R-tag A, then T-tag C.
TθH : Tm → Tm → Ctx
TθH a c = ε ▸ tag ⋆ a ▸ tag ⋆ c

shL shR : Shape
shL = (1 , 0) ∷ []
shR = (0 , 1) ∷ []

lhomT rhomT : Tm → Tm → Tm
lhomT a c = allR shL (TθH a c)     -- A\C
rhomT c a = allR shR (TθH a c)     -- C/A

------------------------------------------------------------------------
-- The corollas and goals.

-- Λ at the generic model's entry (m or x): W → ∀.
genLam : Tm → Tm
genLam W = lamOf (TθW W) W (arr ⋆ W X) (bvar 0 1)

-- π and β at the model (Z, b), b : W → Z.
genLeg genBeta : Tm → Tm → Tm → Tm
genLeg  W z b = legTm pt (TθW W) 0 (⟨⟩ ,ₛ z ,ₛ b)
genBeta W z b = bnd (old (brep kBeta pt)) 0 (TθW W ▸ tag ⋆ W ▸ tag (arr ⋆ W X) (bvar 0 1)) (⟨⟩ ,ₛ z ,ₛ b)

-- Telescope with the apex tags appended.
apexTel : Ctx → List Tm → Ctx
apexTel acc []       = acc
apexTel acc (x ∷ xs) = apexTel (acc ▸ tag ⋆ x) xs

-- Λ and β of a residual at body b : ⟪L, Φ, R⟫ → C (shape [(1,0)] or
-- [(0,1)]).
resTel : Shape → Tm → Tm → List Tm → Tm → Ctx
resTel sh a c Φ b = apexTel (TθH a c) Φ ▸ tag (arr ⋆ (src sh) c) b
  where
  src : Shape → Tm
  src ((1 , 0) ∷ []) = lstT (a ∷ Φ)
  src _              = lstT (Φ ++ (a ∷ []))

resLam resBeta : Shape → Tm → Tm → List Tm → Tm → Tm
resLam  sh a c Φ b = bnd (rsd rLam  sh (lengthL Φ)) 0 (resTel sh a c Φ b) ⟨⟩
resBeta sh a c Φ b = bnd (rsd rBeta sh (lengthL Φ)) 0 (resTel sh a c Φ b) ⟨⟩

------------------------------------------------------------------------
-- The comparison κ₀ of clause (a′) at n = 0 (spec §8.0 item 3; ledger
-- S40(e6)). With ⟦D⁰⟧ read as I and lim_{(D⁰)°}(const C) as Brep's ∀ at
-- pt with Δ empty and θ = C,
--
--   κ₀ := Λ(⟪C/I, pt⟫ ; e^r) : C/I → lim_{pt} C,
--
-- the level-0 time-slot reading of e^r at the point pt : ⟪⟫ → I (one
-- slot action), followed by lim's Λ. That κ₀ is inv is a mark clause
-- (CaTTExp.Binder.BrepGBMark).

limPt : Tm → Tm
limPt C = allTm pt (ε ▸ tag ⋆ C)

kappa0 : Tm → Tm
kappa0 C = lamOf (ε ▸ tag ⋆ C) W (arr ⋆ W C) body
  where
  W body : Tm
  W    = rhomT C unitT
  body = comp (actT (W ∷ []) [] unitT [] (genLam (lstT [])))
              (arr ⋆ W (lstT (W ∷ unitT ∷ []))) C (legR shR (TθH unitT C) 0 ⟨⟩)

------------------------------------------------------------------------
-- Formulas, types, terms.

-- Instantiate object variables.
substF : List G.Fm → G.Fm → G.Fm
substF φs (G.obj i)  = go φs i
  where
  go : List G.Fm → Nat → G.Fm
  go []       _       = G.obj i
  go (φ ∷ _)  zero    = φ
  go (_ ∷ φs) (suc j) = go φs j
substF φs (G.rep s)  = G.rep s
substF φs (G.shp s)  = G.shp s
substF φs (U G.⊗ V)  = substF φs U G.⊗ substF φs V
substF φs (A G.\\ C) = substF φs A G.\\ substF φs C
substF φs (C G.// A) = substF φs C G.// substF φs A

fmT : G.Fm → Maybe Tm
fmT (G.obj i)          = just (var i)
fmT (G.rep (G.disk 0)) = just unitT
fmT (G.rep _)          = nothing
fmT (G.shp _)          = nothing
fmT (U G.⊗ V)          = fmT U >>= λ u → fmT V >>= λ v → just (tensorT u v)
fmT (A G.\\ C)         = fmT A >>= λ a → fmT C >>= λ c → just (lhomT a c)
fmT (C G.// A)         = fmT C >>= λ c → fmT A >>= λ a → just (rhomT c a)

fmsT : List G.Fm → Maybe (List Tm)
fmsT []       = just []
fmsT (F ∷ Fs) = fmT F >>= λ t → fmsT Fs >>= λ ts → just (t ∷ ts)

mtyT : G.MTy → Maybe Ty
mtyT (ins G.▸ out) = fmsT ins >>= λ ts → fmT out >>= λ t → just (arr ⋆ (lstT ts) t)

opOf : G.CTy → Maybe G.MTy
opOf (G.op M) = just M
opOf _        = nothing

allIds : List G.Tm → Maybe (List G.Fm)
allIds []               = just []
allIds (G.idt A ∷ gs)   = allIds gs >>= λ R → just (A ∷ R)
allIds (_ ∷ _)          = nothing

module _ (n : Nat) (Γᴳ : G.Ctx) where

  -- f ∘ (1_L, g, 1_R) ↦ ⟪L, g, R⟫ ; f, from the images f′, g′ and the
  -- Gray/Biclosed types of f and g.
  slotComp : Tm → G.Tm → Tm → List G.Fm → List G.Fm → G.Tm → Maybe Tm
  slotComp g′ g f′ L R f =
    (GT.infer Γᴳ g >>= opOf) >>= λ Mg →
    (GT.infer Γᴳ f >>= opOf) >>= λ Mf →
    fmsT L >>= λ L′ → fmsT R >>= λ R′ →
    fmsT (G.ins Mg) >>= λ Φ′ → fmT (G.out Mg) >>= λ S′ → fmT (G.out Mf) >>= λ Z′ →
    just (comp (actT L′ Φ′ S′ R′ g′)
               (arr ⋆ (lstT (L′ ++ Φ′ ++ R′)) (lstT (L′ ++ S′ ∷ R′))) Z′ f′)

  -- Level-0 goals at the outer slots.
  goalT : G.Row → G.Goal → List G.Fm → Tm → Maybe Tm
  goalT (G.pairR [] U V [] Z) e φs b′ =
    fmT (substF φs U) >>= λ u → fmT (substF φs V) >>= λ v → fmT (substF φs Z) >>= λ z →
    just (pick e (genLeg (lstT (u ∷ v ∷ [])) z b′) (genBeta (lstT (u ∷ v ∷ [])) z b′))
    where
    pick : G.Goal → Tm → Tm → Tm
    pick G.gc s t = s
    pick G.gε s t = t
  goalT (G.unitR [] [] Z) e φs b′ =
    fmT (substF φs Z) >>= λ z →
    just (pick e (genLeg (lstT []) z b′) (genBeta (lstT []) z b′))
    where
    pick : G.Goal → Tm → Tm → Tm
    pick G.gc s t = s
    pick G.gε s t = t
  goalT (G.evLR Φ A C) e φs b′ =
    fmsT (mapL (substF φs) Φ) >>= λ Φ′ → fmT (substF φs A) >>= λ a → fmT (substF φs C) >>= λ c →
    just (pick e (resLam shL a c Φ′ b′) (resBeta shL a c Φ′ b′))
    where
    pick : G.Goal → Tm → Tm → Tm
    pick G.gc s t = s
    pick G.gε s t = t
  goalT (G.evRR Φ A C) e φs b′ =
    fmsT (mapL (substF φs) Φ) >>= λ Φ′ → fmT (substF φs A) >>= λ a → fmT (substF φs C) >>= λ c →
    just (pick e (resLam shR a c Φ′ b′) (resBeta shR a c Φ′ b′))
    where
    pick : G.Goal → Tm → Tm → Tm
    pick G.gc s t = s
    pick G.gε s t = t
  goalT _ _ _ _ = nothing

  mutual
    trTm : G.Tm → Maybe Tm
    trTm (G.var i)    = just (var (n + i))
    trTm (G.mP U V)   = fmT U >>= λ u → fmT V >>= λ v → just (genLam (lstT (u ∷ v ∷ [])))
    trTm G.pt         = just (genLam (lstT []))
    trTm (G.eL A C)   = fmT A >>= λ a → fmT C >>= λ c → just (legR shL (TθH a c) 0 ⟨⟩)
    trTm (G.eR A C)   = fmT A >>= λ a → fmT C >>= λ c → just (legR shR (TθH a c) 0 ⟨⟩)
    trTm (G.comp f gs) = trTm f >>= λ f′ → trSlots f f′ [] gs
    trTm (G.here (G.tmpl ρ g m zero) e φs (b ∷ [])) = trTm b >>= goalT ρ e φs
    trTm _            = nothing

    -- Walk the slots: identities before the non-identity slot g, and
    -- only identities after it.
    trSlots : G.Tm → Tm → List G.Fm → List G.Tm → Maybe Tm
    trSlots f f′ L []               = nothing
    trSlots f f′ L (G.idt A ∷ gs)   = trSlots f f′ (L ++ (A ∷ [])) gs
    trSlots f f′ L (g ∷ gs)         =
      trTm g >>= λ g′ → allIds gs >>= λ R → slotComp g′ g f′ L R f

  ctyT : G.CTy → Maybe Ty
  ctyT (G.op M)          = mtyT M
  ctyT (G.hom _ _ A s t) = ctyT A >>= λ A′ → trTm s >>= λ s′ → trTm t >>= λ t′ → just (arr A′ s′ t′)

  objCtx : Nat → Ctx
  objCtx zero    = ε
  objCtx (suc k) = objCtx k ▸ ⋆

  ctxT : Maybe Ctx
  ctxT = go (objCtx n) Γᴳ
    where
    go : Ctx → G.Ctx → Maybe Ctx
    go acc []       = just acc
    go acc (A ∷ As) = ctyT A >>= λ A′ → go (acc ▸ A′) As
