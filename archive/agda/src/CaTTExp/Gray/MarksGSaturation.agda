------------------------------------------------------------------------
-- The evidence layer for invertibility (notes/marking-alternatives.md
-- §3, §6 item 2; ledger S17, S21, S72) over the variable-form kernel
-- CaTTExp.Gray.MarksG.
--
-- This is CaTTExp.Gray.MarksSaturation (stated over the full-support
-- Gray.Marks, with graySide typing) ported to the two-tier kernel:
--
--  * the judgment read by evidence is the term-mark judgment of
--    Gray.MarksGTermJudge (MarksG plus term marks), with no fuel and no
--    ps* component;
--  * `wt` (the new terms introduced by evidence are well typed) is the
--    certified checker CaTTExp.CheckWith at the side condition
--    SupportG.sideG ∅ cc (the kernel's, at cc = ccV);
--  * `can` feeds the upgraded argument judgments to MarksG's `invC`
--    (cohG, or opCaseC with (INV-fac)/(INV-obj)/(PS-fac)/(OBJ-seg)),
--    which also reads the argument terms for (OBJ-seg); only the inv
--    component is upgraded. (OBJ-k) is kept.
--
-- Evidence forms, as in Gray.MarksSaturation:
--   jud           the judgment itself (ICaTT's evidence erased)
--   inv₁, inv₂    ICaTT's inv-intro for cells of dimension 1 and 2
--   invN          inv-intro in every dimension (S21 (a))
--   clock         (INV-clock), in the convention of the verified r3
--                 answer (S21 (e))
--   can es        ICaTT's can-intro over the L rules.
-- `jud-conservative`: the evidence `jud` coincides with the kernel's
-- judgment (via `judgeM-conservative`; `checkEv ms = checkEvT ms []`).
--
-- Scope, stated honestly (as in Gray.MarksSaturation):
--  * the term t itself is assumed well typed; terms introduced by the
--    evidence are type-checked (`wt`) and their types read off
--    syntactically (`typeOf`, which agrees with the derived type on
--    well-typed terms, Gray.MarksGSubst.typeOf-sound);
--  * soundness of inv-intro and of (INV-clock) for invertibility in
--    every model is on paper (marking-alternatives.md §6 item 2; the r3
--    answer), not encoded;
--  * the empty signature (the pure fragment), generic in cc.
-- The examples, evaluated at cc = ccV, are in Gray.MarksGSatExamples.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature
open import CaTTExp.Pure using (∅; ⟪_⟫)

module CaTTExp.Gray.MarksGSaturation
  (cc : Signature.Ctx ∅ → Signature.Ty ∅ → List (List Nat) → List (List Nat) → Bool)
  where

open Signature ∅
import CaTTExp.Gray.SupportG ∅ cc as SG
open import CaTTExp.Gray.MarksG ∅ cc
open import CaTTExp.Gray.MarksGTermJudge ∅ cc
open import CaTTExp.CheckWith ∅ SG.sideG using (checkCtx; inferTm)
open import CaTTExp.Gray.MarksGSubst ∅ cc SG.sideG using (typeOf)
open import CaTTExp.Gray.Examples using (comp; idc; vcomp; D₁)
open import CaTTExp.DerivedBoundary using (rwT; lwT)
open import CaTTExp.Derived using (Dsk; dskSub)
open import CaTTExp.GrayCtx.Natural using (dbl; aL)

v : Nat → Tm
v = var

-- identity 2-cell on f : x → y
id2 : Tm → Tm → Tm → Tm
id2 x y f = coh D₁ (arr (arr ⋆ (v 0) (v 1)) (v 2) (v 2)) ⟪ x ∷ y ∷ f ∷ [] ⟫

-- The general composite and identity (S21 (a)): c ;ₖ h of
-- CaTTExp.DerivedBoundary for two (n+1)-cells along their n-boundary,
-- and the identity coherence over the disk Dⁿ. At n = 0, 1 they are
-- literally `comp`/`idc` and `vcomp`/`id2` (comp-agree, … below).
compN : Nat → (s : Tm) → Ty → (z t : Tm) → Tm
compN n s S z t = rwT n 0 s S z t

idN : Tm → Ty → Tm
idN v A = coh (Dsk (dim A)) (arr (aL (dim A)) (var (dbl (dim A))) (var (dbl (dim A)))) (dskSub v A)

-- t is a well-typed term of Γ (certified checker of the kernel's typing)
wt : Ctx → Tm → Bool
wt Γ t = is-just (checkCtx Γ >>= λ w → inferTm Γ w t)

eqTy : Maybe Ty → Ty → Bool
eqTy (just A) B = A ==Ty B
eqTy nothing  B = false

------------------------------------------------------------------------
-- Evidence and its checker.

data Ev : Set where
  jud  : Ev
  inv₁ : (s s′ l r : Tm) → Ev → Ev → Ev
  inv₂ : (s s′ l r : Tm) → Ev → Ev → Ev
  invN : (s s′ l r : Tm) → Ev → Ev → Ev     -- inv-intro in every dimension
  -- (INV-clock), S21 (e): u, v, f, t, s, evidence for the four
  -- hypotheses, and the prefix words W: (w, successor index, comparison
  -- w ⇒ σ(w)·s, its evidence)
  clock : (u v f t s : Tm) → Ev → Ev → Ev → Ev → List (Tm × Nat × Tm × Ev) → Ev
  can  : List (Nat × Ev) → Ev

-- set the inv component at position i
upInv : Nat → List IP → List IP
upInv _       []       = []
upInv zero    (j ∷ js) = ip true (jps j) ∷ js
upInv (suc n) (j ∷ js) = j ∷ upInv n js

-- the word at index k of W
nthW : Nat → List (Tm × Nat × Tm × Ev) → Maybe Tm
nthW _       []                    = nothing
nthW zero    ((w , _ , _ , _) ∷ _) = just w
nthW (suc k) (_ ∷ ws)              = nthW k ws

mutual
  checkEvT : Marks → TMarks → Ctx → Tm → Ev → Bool
  checkEvT ms tm Γ t jud = jinv (judgeM ms tm Γ t)
  checkEvT ms tm Γ t (inv₁ s s′ l r eL eR) = intro₁ ms tm Γ t s s′ l r (typeOf Γ t) eL eR
  checkEvT ms tm Γ t (inv₂ s s′ l r eL eR) = intro₂ ms tm Γ t s s′ l r (typeOf Γ t) eL eR
  checkEvT ms tm Γ t (invN s s′ l r eL eR) = introN ms tm Γ t s s′ l r (typeOf Γ t) eL eR
  checkEvT ms tm Γ c (clock u v f t s e₁ e₂ e₃ e₄ W) =
    clockOK ms tm Γ c u v f t s (typeOf Γ s) (typeOf Γ f) e₁ e₂ e₃ e₄ W
  checkEvT ms tm Γ (coh Θ (arr A t u) γ) (can es) =
    invC ms Θ A t u (upgrade ms tm Γ (subTms γ) es (judgeSubM ms tm Γ γ)) (subTms γ)
    ∨ objRule ms (just (arr A t u [ γ ]ty))
  checkEvT ms tm Γ _ (can es) = false

  -- ICaTT's inv-intro for t : a → b.
  intro₁ : Marks → TMarks → Ctx → (t s s′ l r : Tm) → Maybe Ty → Ev → Ev → Bool
  intro₁ ms tm Γ t s s′ l r (just (arr ⋆ a b)) eL eR =
       wt Γ s ∧ wt Γ s′ ∧ wt Γ l ∧ wt Γ r
     ∧ eqTy (typeOf Γ s)  (arr ⋆ b a)
     ∧ eqTy (typeOf Γ s′) (arr ⋆ b a)
     ∧ eqTy (typeOf Γ l)  (arr (arr ⋆ b b) (comp b a s b t) (idc b))
     ∧ eqTy (typeOf Γ r)  (arr (arr ⋆ a a) (comp a b t a s′) (idc a))
     ∧ checkEvT ms tm Γ l eL ∧ checkEvT ms tm Γ r eR
  intro₁ ms tm Γ t s s′ l r _ eL eR = false

  -- ICaTT's inv-intro for a 2-cell t : f ⇒ g : X → Y.
  intro₂ : Marks → TMarks → Ctx → (t s s′ l r : Tm) → Maybe Ty → Ev → Ev → Bool
  intro₂ ms tm Γ t s s′ l r (just (arr (arr ⋆ X Y) f g)) eL eR =
       wt Γ s ∧ wt Γ s′ ∧ wt Γ l ∧ wt Γ r
     ∧ eqTy (typeOf Γ s)  (arr (arr ⋆ X Y) g f)
     ∧ eqTy (typeOf Γ s′) (arr (arr ⋆ X Y) g f)
     ∧ eqTy (typeOf Γ l)  (arr (arr (arr ⋆ X Y) g g) (vcomp X Y g f s g t) (id2 X Y g))
     ∧ eqTy (typeOf Γ r)  (arr (arr (arr ⋆ X Y) f f) (vcomp X Y f g t f s′) (id2 X Y f))
     ∧ checkEvT ms tm Γ l eL ∧ checkEvT ms tm Γ r eR
  intro₂ ms tm Γ t s s′ l r _ eL eR = false

  -- ICaTT's inv-intro for t : u → v of any dimension (u, v : A):
  -- l : s ; t → 1_v and r : t ; s′ → 1_u, composites along dim A.
  introN : Marks → TMarks → Ctx → (t s s′ l r : Tm) → Maybe Ty → Ev → Ev → Bool
  introN ms tm Γ t s s′ l r (just (arr A u w)) eL eR =
       wt Γ s ∧ wt Γ s′ ∧ wt Γ l ∧ wt Γ r
     ∧ eqTy (typeOf Γ s)  (arr A w u)
     ∧ eqTy (typeOf Γ s′) (arr A w u)
     ∧ eqTy (typeOf Γ l)  (arr (arr A w w) (compN (dim A) s (arr A w u) w t) (idN w A))
     ∧ eqTy (typeOf Γ r)  (arr (arr A u u) (compN (dim A) t (arr A u w) u s′) (idN u A))
     ∧ checkEvT ms tm Γ l eL ∧ checkEvT ms tm Γ r eR
  introN ms tm Γ t s s′ l r _ eL eR = false

  -- (INV-clock) in the setting of the verified r3 answer: s, t and the
  -- words are endomorphisms of an object a, acting by pre-composition
  -- (left whiskering, diagrammatic order: tq := t ◃₀ q, and the word
  -- w′s := w′ ;₀ s acts as s first, then w′); x : a → b, possibly b = a,
  -- and f : 1_x ⇛ 1_x a cell of hom degree two in the hom (a, b).
  -- Checked: the shapes, that the four cells u;v, (tu);(tv), (tv);(tu)
  -- and tf are well typed (so that the checks substitute, Gray.MarksGEvSubst)
  -- with evidence that they are invertible, a nonempty W whose
  -- successor indices are in range, for each entry a word w : a → a and a comparison w ⇒ σ(w)s with
  -- evidence, and that the cell is w₀f.
  clockOK : Marks → TMarks → Ctx → (c u v f t s : Tm) → Maybe Ty → Maybe Ty →
            Ev → Ev → Ev → Ev → List (Tm × Nat × Tm × Ev) → Bool
  clockOK ms tm Γ c u v f t s (just (arr ⋆ a a′)) (just (arr (arr (arr ⋆ a″ b) i i′) j j′))
          e₁ e₂ e₃ e₄ W@((w₀ , _ , _ , _) ∷ _) =
       (a ==Tm a′) ∧ (a ==Tm a″)
     ∧ wt Γ u ∧ wt Γ v ∧ wt Γ f ∧ wt Γ t ∧ wt Γ s
     ∧ eqTy (typeOf Γ t) A₀
     ∧ eqTy (typeOf Γ u) (arr A₀ s t) ∧ eqTy (typeOf Γ v) (arr A₀ t s)
     ∧ (j ==Tm j′) ∧ (j ==Tm idN i Ax) ∧ (i ==Tm i′)
     ∧ wt Γ uv ∧ wt Γ tutv ∧ wt Γ tvtu ∧ wt Γ tf
     ∧ checkEvT ms tm Γ uv e₁
     ∧ checkEvT ms tm Γ tutv e₂
     ∧ checkEvT ms tm Γ tvtu e₃
     ∧ checkEvT ms tm Γ tf e₄
     ∧ wordsOK ms tm Γ a s W W
     ∧ (c ==Tm act w₀)
    where
      A₀ Ax : Ty
      A₀ = arr ⋆ a a
      Ax = arr ⋆ a b
      pre : Tm → Tm
      pre w = comp a a t a w           -- t then w, i.e. the word t·w acting on w's cells
      tsW ttW : Tm
      tsW = pre s
      ttW = pre t
      tu tv : Tm
      tu = lwT 0 1 t a u (arr A₀ s t)
      tv = lwT 0 1 t a v (arr A₀ t s)
      TU TV : Ty
      TU = arr A₀ tsW ttW
      TV = arr A₀ ttW tsW
      F : Ty
      F = arr (arr Ax i i) j j
      act : Tm → Tm                    -- w f := w ◃₀ f
      act w = lwT 0 2 w a f F
      tf uv tutv tvtu : Tm
      tf   = act t
      uv   = compN 1 u (arr A₀ s t) s v
      tutv = compN 1 tu TU tsW tv
      tvtu = compN 1 tv TV ttW tu
  clockOK ms tm Γ c u v f t s _ _ e₁ e₂ e₃ e₄ W = false

  -- the entries of W: for each, a word w : a → a and a comparison
  -- w ⇒ w′ ; s with evidence, where w′ is the word at the entry's index
  wordsOK : Marks → TMarks → Ctx → (a s : Tm) → List (Tm × Nat × Tm × Ev) → List (Tm × Nat × Tm × Ev) → Bool
  wordsOK ms tm Γ a s W [] = true
  wordsOK ms tm Γ a s W ((w , k , cmp , e) ∷ ws) =
    entryOK ms tm Γ a s w cmp e (nthW k W) ∧ wordsOK ms tm Γ a s W ws

  entryOK : Marks → TMarks → Ctx → (a s w cmp : Tm) → Ev → Maybe Tm → Bool
  entryOK ms tm Γ a s w cmp e nothing   = false
  entryOK ms tm Γ a s w cmp e (just w′) =
       wt Γ w ∧ eqTy (typeOf Γ w) (arr ⋆ a a) ∧ wt Γ cmp
     ∧ eqTy (typeOf Γ cmp) (arr (arr ⋆ a a) w (comp a a w′ a s))   -- w ⇒ w′ ; s
     ∧ checkEvT ms tm Γ cmp e

  -- upgrade the argument judgments by checked evidence
  upgrade : Marks → TMarks → Ctx → List Tm → List (Nat × Ev) → List IP → List IP
  upgrade ms tm Γ ts []             js = js
  upgrade ms tm Γ ts ((i , e) ∷ es) js = upgrade ms tm Γ ts es (upAt (nthTm i ts) i e js)
    where
    upAt : Maybe Tm → Nat → Ev → List IP → List IP
    upAt (just a) i e js = if checkEvT ms tm Γ a e then upInv i js else js
    upAt nothing  i e js = js

-- The checker of the evidence layer, over variable marks only.
checkEv : Marks → Ctx → Tm → Ev → Bool
checkEv ms Γ = checkEvT ms [] Γ

-- The evidence layer is conservative over the judgment.
jud-conservative : ∀ ms Γ t → checkEv ms Γ t jud ≡ (ms , Γ) ⊢ t inv
jud-conservative ms Γ t = cong jinv (judgeM-conservative ms Γ t)

-- The general builders agree with the dimension-1 and -2 ones, so the
-- general inv-intro decides exactly what inv₁ and inv₂ decide there.
comp-agree : ∀ a b s t → comp b a s b t ≡ compN 0 s (arr ⋆ b a) b t
comp-agree a b s t = refl
idc-agree : ∀ b → idc b ≡ idN b ⋆
idc-agree b = refl
vcomp-agree : ∀ X Y f g s t → vcomp X Y g f s g t ≡ compN 1 s (arr (arr ⋆ X Y) g f) g t
vcomp-agree X Y f g s t = refl
id2-agree : ∀ X Y f → id2 X Y f ≡ idN f (arr ⋆ X Y)
id2-agree X Y f = refl

invN-agree₁ : ∀ ms Γ t a b s s′ l r eL eR → typeOf Γ t ≡ just (arr ⋆ a b) →
              checkEv ms Γ t (invN s s′ l r eL eR) ≡ checkEv ms Γ t (inv₁ s s′ l r eL eR)
invN-agree₁ ms Γ t a b s s′ l r eL eR e rewrite e = refl

invN-agree₂ : ∀ ms Γ t X Y f g s s′ l r eL eR → typeOf Γ t ≡ just (arr (arr ⋆ X Y) f g) →
              checkEv ms Γ t (invN s s′ l r eL eR) ≡ checkEv ms Γ t (inv₂ s s′ l r eL eR)
invN-agree₂ ms Γ t X Y f g s s′ l r eL eR e rewrite e = refl
