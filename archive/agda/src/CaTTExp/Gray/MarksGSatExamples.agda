------------------------------------------------------------------------
-- Examples 1–5 of the evidence layer (Gray.MarksGSaturation), evaluated
-- over the variable-form kernel: cc = ccV (Gray.CohCaseVarSound), marks
-- of Gray.MarksG, typing by the certified checker at SupportG ∅ ccV's
-- sideG. These are the examples of Gray.MarksSaturation (stated there
-- over the full-support Gray.Marks with graySide typing), re-evaluated
-- on the kernel; every verdict below is computed by `refl`.
--
-- Example 5 of Gray.MarksSaturation was about the ps* component, which
-- the kernel's judgment does not have (Gray.MarksNoPsStar defines ps*
-- over ps). Here it is replaced by the inv form of the same phenomenon:
-- a substitution into an inv-marked variable, whose image has checked
-- inverse data but is not derivably inv, loses (INV-fac) for a
-- naturality cell unless the image is admitted as a term mark
-- (Ex5 below carries it by the theorems `admissible` and `closure-judge`).
------------------------------------------------------------------------
module CaTTExp.Gray.MarksGSatExamples where

open import CaTTExp.Prelude
open import CaTTExp.Signature
open import CaTTExp.Pure using (∅; ⟪_⟫)
open Signature ∅
open import CaTTExp.Gray.CohCaseVarSound using (ccV)
import CaTTExp.Gray.SupportG ∅ ccV as SG
open import CaTTExp.Gray.MarksG ∅ ccV
open import CaTTExp.Gray.MarksGTermJudge ∅ ccV
open import CaTTExp.Gray.MarksGSaturation ccV
open import CaTTExp.CheckWith ∅ SG.sideG using (checkCtx; inferTm; checkSub; infer)
open import CaTTExp.TypingWith ∅ SG.sideG
open import CaTTExp.Gray.MarksGEvSubst ccV
  using (Admitted; EvSub; admissible; admissible-ev; _∈_; here; there)
open import CaTTExp.Gray.MarksGTermClosure ccV using (AdmitS; mapC; EvSubS; closure-judge)
open import CaTTExp.Gray.MarksGSubst ∅ ccV SG.sideG using (typeOf)
open import CaTTExp.Gray.Examples using (HComp; ichTy; comp; idc; vcomp; D₁)
open import CaTTExp.DerivedBoundary using (lwT)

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

-- Γ₁ is a well-formed context of the kernel (certified checker).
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
------------------------------------------------------------------------
-- Boolean helpers for the instances.

private
  ∧-false : ∀ b → T (b ∧ false) → ⊥
  ∧-false true  ()
  ∧-false false ()

  ∨-case : ∀ {a b} {C : Set} → T (a ∨ b) → (T a → C) → (T b → C) → C
  ∨-case {true}  p f g = f tt
  ∨-case {false} p f g = g p

------------------------------------------------------------------------
-- Example 5 (inv form of the §12 substitution failure, and its repair).
-- Source: Γ₂ with x (4) marked inv, where the naturality cell of β at x
-- is inv by (INV-fac). Target: Γ₂ with only l, r marked (ms₂), where x
-- has checked inverse data (Example 2) but is not derivably inv. The
-- identity substitution respects the marks only if x's image is
-- admitted as a term mark; with it, the naturality cell is inv over the
-- target by `admissible`.

module Ex5 where
  msS : Marks
  msS = (4 , minv) ∷ []

  -- source: inv by (INV-fac) (evaluated)
  srcNat : T ((msS , Γ₂) ⊢ nat inv)
  srcNat = tt

  σid : Sub
  σid = ⟨⟩ ,ₛ v 0 ,ₛ v 1 ,ₛ v 2 ,ₛ v 3 ,ₛ v 4 ,ₛ v 5 ,ₛ v 6 ,ₛ v 7 ,ₛ v 8 ,ₛ v 9 ,ₛ v 10 ,ₛ v 11

  ev₅ : Ev
  ev₅ = inv₂ y₂ y₂ l₂ r₂ jud jud

  evs₅ : List (Tm × Ev)
  evs₅ = (x₂ , ev₅) ∷ []

  wΓ : Γ₂ ⊢ctx
  wΓ = from-just (checkCtx Γ₂)
  dσ : Γ₂ ⊢sub σid ∶ Γ₂
  dσ = from-just (checkSub Γ₂ wΓ σid Γ₂)
  dnat : Γ₂ ⊢tm nat ∶ fst (from-just (infer Γ₂ nat))
  dnat = snd (from-just (infer Γ₂ nat))

  es : EvSub msS ms₂ Γ₂ σid evs₅
  es = record
    { e-inv  = λ { 4 _ → ev₅ , here , tt
                 ; 0 () ; 1 () ; 2 () ; 3 ()
                 ; (suc (suc (suc (suc (suc _))))) () }
    ; e-ps   = λ x p → ⊥-elim (∨-case {(4 ==ℕ x) ∧ false} p (∧-false (4 ==ℕ x)) λ ())
    ; e-grpd = λ C h p → ⊥-elim (∨-case {(4 ==ℕ C) ∧ false} p (∧-false (4 ==ℕ C)) λ ()) }

  -- x has checked inv₂ data (Example 2) but is not derivably inv
  _ : (ms₂ , Γ₂) ⊢ x₂ inv ≡ false
  _ = refl

  -- target, by the theorem …
  tgtNat : T (jinv (judgeM ms₂ (Admitted ms₂ Γ₂ evs₅) Γ₂ (nat [ σid ]tm)))
  tgtNat = fst (admissible dnat dσ es) srcNat
  -- … agreeing with evaluation; without the term mark it fails
  _ : jinv (judgeM ms₂ (Admitted ms₂ Γ₂ evs₅) Γ₂ nat) ≡ true
  _ = refl
  _ : jinv (judgeM ms₂ [] Γ₂ nat) ≡ false
  _ = refl
  -- wrong evidence (l and r swapped) is not admitted
  _ : Admitted ms₂ Γ₂ ((x₂ , inv₂ y₂ y₂ r₂ l₂ jud jud) ∷ []) ≡ []
  _ = refl

  -- Closure: Γ₂ with the one-stage certificate for x, weakened into
  -- Γ₂ ▸ ⋆. The naturality cell is inv in the source (evaluated) and,
  -- by `closure-judge`, in the target with the substituted certificate.
  Δw : Ctx
  Δw = Γ₂ ▸ ⋆

  wΔ : Δw ⊢ctx
  wΔ = from-just (checkCtx Δw)
  dσw : Δw ⊢sub σid ∶ Γ₂
  dσw = from-just (checkSub Δw wΔ σid Γ₂)

  hs : EvSubS ms₂ ms₂ Δw σid []
  hs = record
    { s-inv  = λ { 6 _ → tt ; 7 _ → tt
                 ; 0 () ; 1 () ; 2 () ; 3 () ; 4 () ; 5 ()
                 ; (suc (suc (suc (suc (suc (suc (suc (suc _)))))))) () }
    ; s-ps   = λ x p → ⊥-elim (∨-case {(6 ==ℕ x) ∧ false} p (∧-false (6 ==ℕ x))
                 λ q → ∨-case {(7 ==ℕ x) ∧ false} q (∧-false (7 ==ℕ x)) λ ())
    ; s-grpd = λ C h p → ⊥-elim (∨-case {(6 ==ℕ C) ∧ false} p (∧-false (6 ==ℕ C))
                 λ q → ∨-case {(7 ==ℕ C) ∧ false} q (∧-false (7 ==ℕ C)) λ ()) }

  srcC : T (jinv (judgeM ms₂ (AdmitS ms₂ Γ₂ evs₅) Γ₂ nat))
  srcC = tt
  tgtC : T (jinv (judgeM ms₂ (AdmitS ms₂ Δw (mapC evs₅ σid ++ [])) Δw (nat [ σid ]tm)))
  tgtC = fst (closure-judge dσw hs evs₅ dnat) srcC

  -- A two-stage certificate: the stage (nat, jud) is admitted only
  -- because the stage below it certifies x.
  _ : AdmitS ms₂ Γ₂ ((nat , jud) ∷ []) ≡ []
  _ = refl
  _ : AdmitS ms₂ Γ₂ ((nat , jud) ∷ evs₅) ≡ (nat , minv) ∷ (x₂ , minv) ∷ []
  _ = refl

  cert₂ : List (Tm × Ev)
  cert₂ = (nat , jud) ∷ evs₅

  src₂ : T (jinv (judgeM ms₂ (AdmitS ms₂ Γ₂ cert₂) Γ₂ nat))
  src₂ = tt
  tgt₂ : T (jinv (judgeM ms₂ (AdmitS ms₂ Δw (mapC cert₂ σid ++ [])) Δw (nat [ σid ]tm)))
  tgt₂ = fst (closure-judge dσw hs cert₂ dnat) src₂
  -- the closure targets agree with evaluation
  _ : jinv (judgeM ms₂ (AdmitS ms₂ Δw (mapC evs₅ σid ++ [])) Δw nat) ≡ true
  _ = refl
  _ : AdmitS ms₂ Δw (mapC cert₂ σid ++ []) ≡ (nat , minv) ∷ (x₂ , minv) ∷ []
  _ = refl

------------------------------------------------------------------------
-- Instance: Example 1 substituted into a context where a and b are
-- identified. The inv₁ evidence for x is carried to its image by the
-- theorem; the target check is not evaluated.

module Inst1 where
  private
    a′ : Tm
    a′ = var 0
  Δ₁ : Ctx
  Δ₁ = ε ▸ ⋆ ▸ arr ⋆ a′ a′ ▸ arr ⋆ a′ a′
         ▸ arr (arr ⋆ a′ a′) (comp a′ a′ (var 2) a′ (var 1)) (idc a′)
         ▸ arr (arr ⋆ a′ a′) (comp a′ a′ (var 1) a′ (var 2)) (idc a′)
  ms₁′ : Marks
  ms₁′ = (3 , minv) ∷ (4 , minv) ∷ []
  σ₁ : Sub
  σ₁ = ⟨⟩ ,ₛ var 0 ,ₛ var 0 ,ₛ var 1 ,ₛ var 2 ,ₛ var 3 ,ₛ var 4
  evs₁ : List (Tm × Ev)
  evs₁ = (var 3 , jud) ∷ (var 4 , jud) ∷ []

  wΔ : Δ₁ ⊢ctx
  wΔ = from-just (checkCtx Δ₁)
  dσ : Δ₁ ⊢sub σ₁ ∶ Γ₁
  dσ = from-just (checkSub Δ₁ wΔ σ₁ Γ₁)
  dx : Γ₁ ⊢tm var 2 ∶ arr ⋆ (var 0) (var 1)
  dx = snd (from-just (infer Γ₁ (var 2)))

  es : EvSub ms₁ ms₁′ Δ₁ σ₁ evs₁
  es = record
    { e-inv  = λ { 4 _ → jud , here , tt
                 ; 5 _ → jud , there here , tt
                 ; 0 () ; 1 () ; 2 () ; 3 ()
                 ; (suc (suc (suc (suc (suc (suc _)))))) () }
    ; e-ps   = λ x p → ⊥-elim (∨-case {(4 ==ℕ x) ∧ false} p (∧-false (4 ==ℕ x))
                 λ q → ∨-case {(5 ==ℕ x) ∧ false} q (∧-false (5 ==ℕ x)) λ ())
    ; e-grpd = λ C h p → ⊥-elim (∨-case {(4 ==ℕ C) ∧ false} p (∧-false (4 ==ℕ C))
                 λ q → ∨-case {(5 ==ℕ C) ∧ false} q (∧-false (5 ==ℕ C)) λ ()) }

  src₁ : T (checkEv ms₁ Γ₁ (var 2) (inv₁ (var 3) (var 3) (var 4) (var 5) jud jud))
  src₁ = tt
  tgt₁ : T (checkEvT ms₁′ (Admitted ms₁′ Δ₁ evs₁) Δ₁ (var 1) (inv₁ (var 2) (var 2) (var 3) (var 4) jud jud))
  tgt₁ = admissible-ev (inv₁ (var 3) (var 3) (var 4) (var 5) jud jud) dx dσ es src₁
