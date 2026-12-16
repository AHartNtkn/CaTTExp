------------------------------------------------------------------------
-- Full-support reference (ledger S71): stated over the full-support
-- side condition (graySide / graySideD) and its mark judgment, not
-- the spec's kernel (variable form, Gray.MarksBG). Kernel counterpart:
-- none yet: the evidence layer (S21) is stated over Gray.Marks and checks terms at graySide.
--
-- Saturation of the `inv` judgment (notes/marking-alternatives.md §3,
-- ledger S17).
--
-- 1. The defect, machine-checked by evaluation of the encoded rules of
--    CaTTExp.Gray.Marks. In the context Γ₁ of an equivalence given by
--    data (x : a → b, y : b → a, l : y;x ⇛ 1_b and r : x;y ⇛ 1_a, with
--    l and r marked inv), the premises of ICaTT's inv-intro hold for x,
--    but `x inv` is not derivable. One dimension up (Γ₂, x a 2-cell of
--    𝒦(T, B) with inverse data, β : F ⇒ G a lax transformation), the
--    lax naturality cell of β at x is invertible in every model but is
--    not derivably inv. With x marked inv it is (INV-fac).
--
-- 2. The proposed repair (notes/marking-alternatives.md §6, item 2): an
--    equation-free evidence layer on top of the judgments.
--      jud           the judgment itself (ICaTT's evidence erased)
--      inv₁, inv₂    ICaTT's inv-intro, for cells of dimension 1 and 2
--      can es        a coh whose arguments at the listed positions are
--                    invertible by the given evidence (ICaTT's can-intro,
--                    over the L rules: the upgraded arguments feed (OP-inv),
--                    (INV-fac) and (INV-obj) through `invC`; only the inv
--                    component is upgraded, so an argument made inv by
--                    evidence does not become ps or ps*. (OBJ-k) is kept.
--                    Since ledger S47 (PS-fac) reads ps, not ps*.)
--    `checkEv` decides it by structural recursion on the evidence. The
--    evidence `jud` coincides with the judgment by definition
--    (`jud-conservative`, via `judgeM-conservative`: the checker reads
--    term marks, `checkEv ms = checkEvT ms []`), and the layer fixes both
--    examples. inv-intro checks that the evidence terms s, s′, l, r are
--    well-typed in Γ with the certified checker (`wt`).
--
-- Scope, stated honestly:
--  * inv-intro in every dimension (`invN`, S21 (a), 2026-12-14): the
--    unit types use the composite c ;ₖ h of CaTTExp.DerivedBoundary
--    (`rwT k 0`) and the identity coherence over the disk. At dimensions
--    1 and 2 these are literally `comp`/`idc` and `vcomp`/`id2`
--    (`comp-agree` …), so `invN` decides exactly what `inv₁`/`inv₂`
--    decide there (`invN-agree₁`, `invN-agree₂`). Example 3 certifies a
--    3-cell equivalence given by data, which the judgment alone misses.
--    That the certified checker accepts these unit types in every
--    dimension is CaTTExp.Gray.DesSideL (side-comp, side-id); here it
--    is checked by evaluation on the examples (`wt`).
--  * (INV-clock) (`clock`, S21 (e), 2026-12-14) is encoded in the
--    convention of the verified r3 answer: s, t and the words are
--    endomorphisms of an object a acting by pre-composition (left
--    whiskering in diagrammatic order: tq := t ◃₀ q, w′s := w′ ;₀ s),
--    x : a → b (r3 states the criterion for this two-object action as
--    well as for b = a) and f : 1_x ⇛ 1_x. The checker checks the
--    shapes, that the four hypothesis cells are well typed, the
--    evidence for the four hypotheses, a nonempty prefix
--    list with in-range successor indices and checked comparisons
--    w ⇒ σ(w)s, and that the cell is w₀f. Soundness is the clock
--    criterion of the r3 answer, on paper, not encoded. Example 4 is the
--    §9 / r3 four-mark example, certified as in r3.
--  * The term t itself is assumed well-typed, as in `Gray.Marks`; the new
--    terms introduced by evidence are type-checked (`wt`), and their types
--    are then read off syntactically (`typeOf`), which agrees with the
--    derived type on well-typed terms (`typeOf-sound`).
--  * Soundness of the evidence layer (inv-intro is sound for invertibility
--    in every model; can follows from the soundness of the judgment rules)
--    is on paper, notes/marking-alternatives.md §6, item 2. It is not encoded.
--  * Destructors (DES) are still not in the core syntax (ledger E4); the
--    evidence layer therefore has no linv/rinv term formers either.
------------------------------------------------------------------------
module CaTTExp.Gray.MarksSaturation where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Pure
open import CaTTExp.Gray.Marks ∅
open import CaTTExp.Gray.MarksTermJudge
open import CaTTExp.Gray.Examples
  using (HComp; ichTy; comp; idc; vcomp; D₁)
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

-- t is a well-typed term of Γ (certified checker)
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

subList : Sub → List Tm
subList ⟨⟩       = []
subList (γ ,ₛ t) = subList γ ++ (t ∷ [])

nthTm : Nat → List Tm → Maybe Tm
nthTm _       []       = nothing
nthTm zero    (t ∷ _)  = just t
nthTm (suc n) (_ ∷ ts) = nthTm n ts

-- set the inv component at position i
upInv : Nat → List IP → List IP
upInv _       []       = []
upInv zero    (j ∷ js) = ip true (jps j) (jpss j) ∷ js
upInv (suc n) (j ∷ js) = j ∷ upInv n js

-- the word at index k of W
nthW : Nat → List (Tm × Nat × Tm × Ev) → Maybe Tm
nthW _       []                    = nothing
nthW zero    ((w , _ , _ , _) ∷ _) = just w
nthW (suc k) (_ ∷ ws)              = nthW k ws

mutual
  checkEvT : Marks → TMarks → Ctx → Tm → Ev → Bool
  checkEvT ms tm Γ t jud = jinv (judgeM (fuelOf Γ t) ms tm Γ t)
  checkEvT ms tm Γ t (inv₁ s s′ l r eL eR) = intro₁ ms tm Γ t s s′ l r (typeOf Γ t) eL eR
  checkEvT ms tm Γ t (inv₂ s s′ l r eL eR) = intro₂ ms tm Γ t s s′ l r (typeOf Γ t) eL eR
  checkEvT ms tm Γ t (invN s s′ l r eL eR) = introN ms tm Γ t s s′ l r (typeOf Γ t) eL eR
  checkEvT ms tm Γ c (clock u v f t s e₁ e₂ e₃ e₄ W) =
    clockOK ms tm Γ c u v f t s (typeOf Γ s) (typeOf Γ f) e₁ e₂ e₃ e₄ W
  checkEvT ms tm Γ (coh Θ (arr A t u) γ) (can es) =
    invC Θ A t u (upgrade ms tm Γ (subList γ) es (judgeSubM (fuelOf Γ (coh Θ (arr A t u) γ)) ms tm Γ γ))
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
  -- and tf are well typed (so that the checks substitute, MarksEvSubst)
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
jud-conservative ms Γ t = cong jinv (judgeM-conservative (fuelOf Γ t) ms Γ t)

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

------------------------------------------------------------------------
-- Example 1: an equivalence of objects given by data.
-- Γ₁: a0 b1 x2 : a → b, y3 : b → a, l4 : y;x ⇛ 1_b, r5 : x;y ⇛ 1_a.

a b x y l r : Tm
a = v 0
b = v 1
x = v 2
y = v 3
l = v 4
r = v 5

Γ₁ : Ctx
Γ₁ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ a b ▸ arr ⋆ b a
       ▸ arr (arr ⋆ b b) (comp b a y b x) (idc b)
       ▸ arr (arr ⋆ a a) (comp a b x a y) (idc a)

-- Γ₁ is a well-formed context of two-tier L (certified checker).
_ : is-just (checkCtx Γ₁) ≡ true
_ = refl

ms₁ : Marks
ms₁ = (4 , minv) ∷ (5 , minv) ∷ []

-- The premises of inv-intro hold: l and r are inv …
_ : (ms₁ , Γ₁) ⊢ l inv ≡ true
_ = refl
_ : (ms₁ , Γ₁) ⊢ r inv ≡ true
_ = refl
-- … and the shapes fit (this is `intro₁` with jud evidence for l, r):
_ : checkEv ms₁ Γ₁ x (inv₁ y y l r jud jud) ≡ true
_ = refl

-- The defect: x is not derivably inv, and neither is y.
_ : (ms₁ , Γ₁) ⊢ x inv ≡ false
_ = refl
_ : (ms₁ , Γ₁) ⊢ y inv ≡ false
_ = refl

-- Wrong evidence is rejected: l and r swapped, or y′ = x.
_ : checkEv ms₁ Γ₁ x (inv₁ y y r l jud jud) ≡ false
_ = refl
_ : checkEv ms₁ Γ₁ x (inv₁ x y l r jud jud) ≡ false
_ = refl
-- Evidence for l and r must itself check: without the marks it fails.
_ : checkEv [] Γ₁ x (inv₁ y y l r jud jud) ≡ false
_ = refl

------------------------------------------------------------------------
-- Example 2: lax naturality at a 2-cell that is invertible by data.
-- Γ₂: T0 B1 u2 w3 : T → B, x4 : u ⇒ w, y5 : w ⇒ u,
--     l6 : y;x ⇛ 1_w, r7 : x;y ⇛ 1_u, C8, F9 G10 : B → C, β11 : F ⇒ G.

T₀ B u w x₂ y₂ l₂ r₂ C F G β : Tm
T₀ = v 0
B  = v 1
u  = v 2
w  = v 3
x₂ = v 4
y₂ = v 5
l₂ = v 6
r₂ = v 7
C  = v 8
F  = v 9
G  = v 10
β  = v 11

TB : Ty
TB = arr ⋆ T₀ B

Γ₂ : Ctx
Γ₂ = ε ▸ ⋆ ▸ ⋆ ▸ TB ▸ TB ▸ arr TB u w ▸ arr TB w u
       ▸ arr (arr TB w w) (vcomp T₀ B w u y₂ w x₂) (id2 T₀ B w)
       ▸ arr (arr TB u u) (vcomp T₀ B u w x₂ u y₂) (id2 T₀ B u)
       ▸ ⋆ ▸ arr ⋆ B C ▸ arr ⋆ B C ▸ arr (arr ⋆ B C) F G

_ : is-just (checkCtx Γ₂) ≡ true
_ = refl

ms₂ : Marks
ms₂ = (6 , minv) ∷ (7 , minv) ∷ []

-- β's naturality cell at x: the Gray cell x ⊗ β (x first).
nat : Tm
nat = coh HComp ichTy ⟪ T₀ ∷ B ∷ u ∷ w ∷ x₂ ∷ C ∷ F ∷ G ∷ β ∷ [] ⟫

-- it is a well-typed term of Γ₂
_ : is-just (checkCtx Γ₂ >>= λ wf → inferTm Γ₂ wf nat) ≡ true
_ = refl

-- The defect propagates: the naturality cell is not derivably inv.
_ : (ms₂ , Γ₂) ⊢ nat inv ≡ false
_ = refl

-- Control: with x itself marked inv it is, by (INV-fac).
_ : (((4 , minv) ∷ ms₂) , Γ₂) ⊢ nat inv ≡ true
_ = refl

-- The repair: inv-intro evidence for x (position 4 of HComp), fed to
-- the L rules through `can`, makes the naturality cell invertible.
_ : checkEv ms₂ Γ₂ x₂ (inv₂ y₂ y₂ l₂ r₂ jud jud) ≡ true
_ = refl
_ : checkEv ms₂ Γ₂ nat (can ((4 , inv₂ y₂ y₂ l₂ r₂ jud jud) ∷ [])) ≡ true
_ = refl

-- Evidence for the wrong argument does not help: β (position 8) is not
-- invertible by this data, so the check fails.
_ : checkEv ms₂ Γ₂ nat (can ((8 , inv₂ y₂ y₂ l₂ r₂ jud jud) ∷ [])) ≡ false
_ = refl

------------------------------------------------------------------------
-- Example 3 (S21 (a)): a 3-cell that is an equivalence by data.
-- Γ₃: X0 Y1 f2 g3 : X → Y, p4 q5 : f ⇒ g, x6 : p ⇛ q, y7 : q ⇛ p,
--     l8 : y;x → 1_q, r9 : x;y → 1_p (4-cells).

module Ex3 where
  X₃ Y₃ f₃ g₃ p₃ q₃ x₃ y₃ l₃ r₃ : Tm
  X₃ = v 0
  Y₃ = v 1
  f₃ = v 2
  g₃ = v 3
  p₃ = v 4
  q₃ = v 5
  x₃ = v 6
  y₃ = v 7
  l₃ = v 8
  r₃ = v 9

  A₂ : Ty
  A₂ = arr (arr ⋆ X₃ Y₃) f₃ g₃

  Γ₃ : Ctx
  Γ₃ = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ X₃ Y₃ ▸ arr ⋆ X₃ Y₃ ▸ A₂ ▸ A₂
         ▸ arr A₂ p₃ q₃ ▸ arr A₂ q₃ p₃
         ▸ arr (arr A₂ q₃ q₃) (compN 2 y₃ (arr A₂ q₃ p₃) q₃ x₃) (idN q₃ A₂)
         ▸ arr (arr A₂ p₃ p₃) (compN 2 x₃ (arr A₂ p₃ q₃) p₃ y₃) (idN p₃ A₂)

  _ : is-just (checkCtx Γ₃) ≡ true
  _ = refl

  ms₃ : Marks
  ms₃ = (8 , minv) ∷ (9 , minv) ∷ []

  -- the defect one dimension higher: x is not derivably inv …
  _ : (ms₃ , Γ₃) ⊢ x₃ inv ≡ false
  _ = refl
  -- … and the general inv-intro certifies it
  _ : checkEv ms₃ Γ₃ x₃ (invN y₃ y₃ l₃ r₃ jud jud) ≡ true
  _ = refl
  -- wrong evidence (l and r swapped) is rejected
  _ : checkEv ms₃ Γ₃ x₃ (invN y₃ y₃ r₃ l₃ jud jud) ≡ false
  _ = refl
  -- the dimension-specific rules do not apply to a 3-cell
  _ : checkEv ms₃ Γ₃ x₃ (inv₂ y₃ y₃ l₃ r₃ jud jud) ≡ false
  _ = refl

------------------------------------------------------------------------
-- Example 4 (S21 (e)): (INV-clock) certifies the example of
-- notes/marking-alternatives.md §9 (the r2/r3 four-mark example), as
-- the r3 answer does: s = 1_a, t = p, one prefix word 1_a that is its
-- own successor, with the unitor 1_a ⇒ 1_a ; 1_a as comparison; the
-- root is 1_a ◃₀ f. The four hypotheses are made invertible by declared
-- inverse data (cells l, r marked inv, with the identity as inverse),
-- so that u, v and f stay unmarked.
-- Γb: a0 b1, p2 : a → a, u3 : 1_a ⇒ p, v4 : p ⇒ 1_a, x5 : a → b,
--     f6 : 1_x ⇛ 1_x.

module Ex4 where
  open import CaTTExp.Gray.Examples using (comp)
  aₐ bₐ pₐ uₐ vₐ xₐ fₐ : Tm
  aₐ = v 0
  bₐ = v 1
  pₐ = v 2
  uₐ = v 3
  vₐ = v 4
  xₐ = v 5
  fₐ = v 6

  A₀ Ax : Ty
  A₀ = arr ⋆ aₐ aₐ
  Ax = arr ⋆ aₐ bₐ

  sₐ : Tm
  sₐ = idc aₐ

  Fₐ : Ty
  Fₐ = arr (arr Ax xₐ xₐ) (idN xₐ Ax) (idN xₐ Ax)

  Γb : Ctx
  Γb = ε ▸ ⋆ ▸ ⋆ ▸ A₀ ▸ arr A₀ sₐ pₐ ▸ arr A₀ pₐ sₐ ▸ Ax ▸ Fₐ

  -- the four hypothesis cells, as clockOK builds them
  pre : Tm → Tm
  pre w = comp aₐ aₐ pₐ aₐ w
  tu tv tf uv tutv tvtu : Tm
  tu   = lwT 0 1 pₐ aₐ uₐ (arr A₀ sₐ pₐ)
  tv   = lwT 0 1 pₐ aₐ vₐ (arr A₀ pₐ sₐ)
  tf   = lwT 0 2 pₐ aₐ fₐ Fₐ
  uv   = compN 1 uₐ (arr A₀ sₐ pₐ) sₐ vₐ
  tutv = compN 1 tu (arr A₀ (pre sₐ) (pre pₐ)) (pre sₐ) tv
  tvtu = compN 1 tv (arr A₀ (pre pₐ) (pre sₐ)) (pre pₐ) tu

  tyOr : Maybe Ty → Ty
  tyOr (just A) = A
  tyOr nothing  = ⋆

  -- inverse data with the identity as inverse, for an endo-cell c : m → m
  lTy rTy : Tm → Ty → Ty
  lTy c (arr B m m′) = arr (arr B m m) (compN (dim B) (idN m B) (arr B m m) m c) (idN m B)
  lTy c ⋆            = ⋆
  rTy c (arr B m m′) = arr (arr B m m) (compN (dim B) c (arr B m m) m (idN m B)) (idN m B)
  rTy c ⋆            = ⋆

  C₁ C₂ C₃ C₄ : Ty
  C₁ = tyOr (typeOf Γb uv)
  C₂ = tyOr (typeOf Γb tutv)
  C₃ = tyOr (typeOf Γb tvtu)
  C₄ = tyOr (typeOf Γb tf)

  Γc : Ctx
  Γc = Γb ▸ lTy uv C₁ ▸ rTy uv C₁ ▸ lTy tutv C₂ ▸ rTy tutv C₂
          ▸ lTy tvtu C₃ ▸ rTy tvtu C₃ ▸ lTy tf C₄ ▸ rTy tf C₄

  _ : is-just (checkCtx Γc) ≡ true
  _ = refl

  msc : Marks
  msc = (7 , minv) ∷ (8 , minv) ∷ (9 , minv) ∷ (10 , minv)
      ∷ (11 , minv) ∷ (12 , minv) ∷ (13 , minv) ∷ (14 , minv) ∷ []

  idOf : Ty → Tm
  idOf (arr B m m′) = idN m B
  idOf ⋆            = v 0

  ev : Tm → Ty → Nat → Ev
  ev c C k = invN (idOf C) (idOf C) (v k) (v (suc k)) jud jud

  unitor : Tm                      -- 1_a ⇒ 1_a ; 1_a
  unitor = coh D₁′ (arr (arr ⋆ (v 0) (v 0)) (idc (v 0)) (comp (v 0) (v 0) (idc (v 0)) (v 0) (idc (v 0))))
               ⟪ aₐ ∷ [] ⟫
    where D₁′ = ε ▸ ⋆

  W : List (Tm × Nat × Tm × Ev)
  W = (sₐ , 0 , unitor , jud) ∷ []

  root : Tm                        -- w₀ f = 1_a ◃₀ f
  root = lwT 0 2 sₐ aₐ fₐ Fₐ

  E₁ E₂ E₃ E₄ : Ev
  E₁ = ev uv C₁ 7
  E₂ = ev tutv C₂ 9
  E₃ = ev tvtu C₃ 11
  E₄ = ev tf C₄ 13

  -- the hypotheses check one by one; u, v, f are not inv
  _ : checkEv msc Γc uv E₁ ≡ true
  _ = refl
  _ : checkEv msc Γc tf E₄ ≡ true
  _ = refl
  _ : (msc , Γc) ⊢ unitor inv ≡ true
  _ = refl
  _ : (msc , Γc) ⊢ fₐ inv ≡ false
  _ = refl

  -- (INV-clock) certifies the root; the judgment alone does not
  _ : checkEv msc Γc root (clock uₐ vₐ fₐ pₐ sₐ E₁ E₂ E₃ E₄ W) ≡ true
  _ = refl
  _ : (msc , Γc) ⊢ root inv ≡ false
  _ = refl
  -- controls: no evidence for tf; an out-of-range successor; an empty
  -- prefix list; the certificate aimed at f instead of 1_a ◃₀ f
  _ : checkEv msc Γc root (clock uₐ vₐ fₐ pₐ sₐ E₁ E₂ E₃ jud W) ≡ false
  _ = refl
  _ : checkEv msc Γc root (clock uₐ vₐ fₐ pₐ sₐ E₁ E₂ E₃ E₄ ((sₐ , 1 , unitor , jud) ∷ [])) ≡ false
  _ = refl
  _ : checkEv msc Γc root (clock uₐ vₐ fₐ pₐ sₐ E₁ E₂ E₃ E₄ []) ≡ false
  _ = refl
  _ : checkEv msc Γc fₐ (clock uₐ vₐ fₐ pₐ sₐ E₁ E₂ E₃ E₄ W) ≡ false
  _ = refl

------------------------------------------------------------------------
-- Example 5 (S21 (c), notes/marking-alternatives.md §12): the step of
-- the substitution counterexample that evidence cannot reach. Over Δ,
-- with x marked inv, a ps-marked z : x ⇛ x is ps* (its boundary is inv,
-- hence ps*). Over Γ, x is unmarked but has checked inverse data, and
-- the ps-marked z′ : x ⇛ x is not ps*: the judgment of z′'s boundary
-- reads only variable marks (`can` upgrades only the inv component of
-- the top coh's arguments). Before ledger S47, when (PS-fac) read ps*,
-- this made α ⊗ z′ not derivably inv over Γ (§12). Since S47 (PS-fac)
-- reads ps, which z′ has by its mark, so only the ps* component of the
-- judgment is lost under the substitution; the evaluations below are
-- about that component and remain correct.
-- Fragment of §12's contexts (α, f, f′ and the third object omitted):
-- Δ: a0 b1, g2 g′3 : a → b, x4 : g ⇒ g′, z5 : x ⇛ x.
-- Γ: a0 b1, g2 g′3, x4 : g ⇒ g′, y5 : g′ ⇒ g, l6 : y;x → 1_{g′},
--    r7 : x;y → 1_g, z8 : x ⇛ x.

module Ex5 where
  a₅ b₅ g₅ g′₅ x₅ y₅ : Tm
  a₅  = v 0
  b₅  = v 1
  g₅  = v 2
  g′₅ = v 3
  x₅  = v 4
  y₅  = v 5

  Ab : Ty
  Ab = arr ⋆ a₅ b₅

  X : Ty
  X = arr Ab g₅ g′₅

  Δ₅ : Ctx
  Δ₅ = ε ▸ ⋆ ▸ ⋆ ▸ Ab ▸ Ab ▸ X ▸ arr X x₅ x₅

  msΔ : Marks
  msΔ = (4 , minv) ∷ (5 , mps) ∷ []

  Γ₅ : Ctx
  Γ₅ = ε ▸ ⋆ ▸ ⋆ ▸ Ab ▸ Ab ▸ X ▸ arr Ab g′₅ g₅
         ▸ arr (arr Ab g′₅ g′₅) (compN 1 y₅ (arr Ab g′₅ g₅) g′₅ x₅) (idN g′₅ Ab)
         ▸ arr (arr Ab g₅ g₅) (compN 1 x₅ X g₅ y₅) (idN g₅ Ab)
         ▸ arr X x₅ x₅

  msΓ : Marks
  msΓ = (6 , minv) ∷ (7 , minv) ∷ (8 , mps) ∷ []

  _ : is-just (checkCtx Δ₅) ≡ true
  _ = refl
  _ : is-just (checkCtx Γ₅) ≡ true
  _ = refl

  -- over Δ: z is ps*
  _ : (msΔ , Δ₅) ⊢ v 5 ps* ≡ true
  _ = refl
  -- over Γ: x carries its mark by checked evidence …
  _ : checkEv msΓ Γ₅ x₅ (invN y₅ y₅ (v 6) (v 7) jud jud) ≡ true
  _ = refl
  -- … but x is not derivably inv, and z′ is ps but not ps*
  _ : (msΓ , Γ₅) ⊢ x₅ inv ≡ false
  _ = refl
  _ : (msΓ , Γ₅) ⊢ v 8 ps ≡ true
  _ = refl
  _ : (msΓ , Γ₅) ⊢ v 8 ps* ≡ false
  _ = refl
