------------------------------------------------------------------------
-- Substitution and renaming for the mark judgment with (LAM-inv)
-- (CaTTExp.Gray.MarksBGL; ledger S77(a), seam K-I4).
--
-- As CaTTExp.Gray.MarksBGSubst (and reusing its lemmas on syntax), with
-- one new case: a Λ-on-cells occurrence whose body cells are inv stays
-- inv after substitution. A body cell is judged over Γ ⧺ openTel Tel↾i,
-- so the substitution is lifted under the body's telescope:
-- σ⁺ = σ ++ fresh (len Δ) (len Tel↾i). The theorem is stated for any
-- class R of substitutions that gives typing (SubD), respect of marks
-- (RespL) and is closed under this lifting (`Class`). Two instances:
--
--   * renamings (Binder.Rename's ⊢ren, which carries marks), lifted by
--     its tel-ren;
--   * typed substitutions with RespL, lifted by Binder.Subst's tel-sub
--     for the typing and, for the marks, by weakening, which is the
--     renaming instance at wk-ren.
--
-- `markSub` and `markRen` are then the kernel's stability hypotheses for
-- MarksBGL's mark (as CaTTExp.Gray.MarksBGKernel for MarksBG's).
--
-- Hypotheses on the parameters (besides MarksBGSubst's FormerStable and
-- FormerInvStable): the term hook is stable at locally closed
-- substitutions and does not read the context (TermLC, TermCtx), and
-- lamBodies does not see a substitution of the telescope (LamStable).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Signature as Old
import CaTTExp.Binder.Syntax as NSyn
open import CaTTExp.Binder.Embed
open import CaTTExp.Binder.Signature using (Signature)
import CaTTExp.Binder.Forget
import CaTTExp.Binder.Laws
import CaTTExp.Binder.Rename
import CaTTExp.Binder.Subst
import CaTTExp.Binder.Scoping
import CaTTExp.Binder.SyntaxLemmas
import CaTTExp.Gray.MarksG
import CaTTExp.Gray.MarksGSubst
import CaTTExp.Gray.MarksBGSubst
import CaTTExp.Gray.MarksBGL
import CaTTExp.Gray.MarksBGLFuel
import CaTTExp.Gray.SupportG

module CaTTExp.Gray.MarksBGLSubst
  (𝕊₀ : Old.Signature)
  (cc : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → List (List Nat) → List (List Nat) → Bool)
  (bi : Binders (Old.Signature.K 𝕊₀))
  (cellArg : Binders.B bi → Maybe Nat)
  (formerMarks : Binders.B bi → Nat → NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → List NSyn.Mark)
  (formerInv : NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → Binders.B bi → Nat →
               NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → NSyn.Sub (Old.Signature.K 𝕊₀) (Binders.B bi) →
               List (CaTTExp.Gray.MarksG.IP 𝕊₀ cc) → Bool)
  (termMarks : NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → NSyn.Tm (Old.Signature.K 𝕊₀) (Binders.B bi) → List NSyn.Mark)
  (lamBodies : Binders.B bi → Nat → NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → Nat)
  (lamSkip : Binders.B bi → Nat → NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → Nat)
  where

private
  𝕊 : Signature
  𝕊 = extend 𝕊₀ bi

open Signature 𝕊
open CaTTExp.Gray.MarksG 𝕊₀ cc using (IP; ip; jinv; jps; grayInv; grayPs; tailN; nthIP)
open CaTTExp.Gray.MarksGSubst 𝕊₀ cc (λ _ _ _ _ → true) using (_⇒B_; IP≤; Pw; []; _∷_; grayInv-mono; grayPs-mono)
  renaming (FR to FRel)
open CaTTExp.Gray.SupportG 𝕊₀ cc using (cohG; opCaseC; cells; homs; topT; objs)
open import CaTTExp.Gray.MarksBGL 𝕊₀ cc bi cellArg formerMarks formerInv termMarks lamBodies lamSkip
open import CaTTExp.Gray.MarksBGLFuel 𝕊₀ cc bi cellArg formerMarks formerInv termMarks lamBodies lamSkip
open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) bi cellArg using (sideD; dCtx; dTy; dTm)
open CaTTExp.Binder.SyntaxLemmas K B
  using (assoc-ty; closed-ty; op-[]ty; LC; lc-++; lc-fresh; len-⧺; len-openTel; fresh-∘; ext-ty-++; len-tel[];
         ext-ty; <→≢; T∧; ∧T)
open CaTTExp.Binder.Laws 𝕊 using (Closed; BinderLaws)
module MS = CaTTExp.Gray.MarksBGSubst 𝕊₀ cc bi cellArg formerMarks formerInv termMarks
open MS using (SubD; FormerStable; FormerInvStable; typeOf-sound; dim-[]; endsTy-[]; mapT; subL-∘; ∈M-stable)
module Fg = CaTTExp.Binder.Forget 𝕊 sideD
module F = Fg.F
module FRn = Fg.FR
module FSb = Fg.FS
private
  module Sc = CaTTExp.Binder.Scoping 𝕊 sideD Fg.noMark

------------------------------------------------------------------------
-- Booleans.

private
  ∨-l : ∀ {a b} → T a → T (a ∨ b)
  ∨-l {true} _ = tt

  ∨-r : ∀ {a b} → T b → T (a ∨ b)
  ∨-r {true}  _ = tt
  ∨-r {false} p = p

  ∨-mono : ∀ {a b c d} → a ⇒B c → b ⇒B d → (a ∨ b) ⇒B (c ∨ d)
  ∨-mono {true}  {c = true}  f g p = tt
  ∨-mono {true}  {c = false} f g p = ⊥-elim (f tt)
  ∨-mono {false} {c = true}  f g p = tt
  ∨-mono {false} {c = false} f g p = g p

  ∧-mono : ∀ {a b c d} → a ⇒B c → b ⇒B d → (a ∧ b) ⇒B (c ∧ d)
  ∧-mono {true} {c = true}  f g p = g p
  ∧-mono {true} {c = false} f g p = ⊥-elim (f tt)
  ∧-mono {false} f g ()

  ∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-intro {true} _ q = q

  ∨-case : ∀ {a b} {C : Set} → T (a ∨ b) → (T a → C) → (T b → C) → C
  ∨-case {true}  p f g = f tt
  ∨-case {false} p f g = g p

  pw-++ : ∀ {xs ys xs' ys'} → Pw IP≤ xs ys → Pw IP≤ xs' ys' → Pw IP≤ (xs ++ xs') (ys ++ ys')
  pw-++ []       q = q
  pw-++ (r ∷ p) q = r ∷ pw-++ p q

  nth-mono : ∀ w {xs ys} → Pw IP≤ xs ys → IP≤ (nthIP w xs) (nthIP w ys)
  nth-mono w       []       = (λ p → p) , (λ p → p)
  nth-mono zero    (r ∷ _)  = r
  nth-mono (suc w) (_ ∷ p)  = nth-mono w p

  all-same : ∀ {A : Set} {p q : A → Bool} (xs : List A) →
             (∀ x → p x ⇒B q x) → all p xs ⇒B all q xs
  all-same []       f _ = tt
  all-same (x ∷ xs) f   = ∧-mono (f x) (all-same xs f)

  anyM-⊆ : ∀ (p : Mark → Bool) xs ys → (∀ m → T (m ∈M xs) → T (m ∈M ys)) →
           T (anyM p xs) → T (anyM p ys)
  anyM-⊆ p (x ∷ xs) ys inc q =
    ∨-case {p x} q (λ px → hit ys x (inc x (∨-l (==M-refl x))) px)
      (λ r → anyM-⊆ p xs ys (λ m mm → inc m (∨-r {m ==M x} mm)) r)
    where
    hit : ∀ ys m → T (m ∈M ys) → T (p m) → T (anyM p ys)
    hit (y ∷ ys) m mm pm with m ==M y in e
    ... | true  rewrite ==M-sound m y (subst T (sym e) tt) = ∨-l pm
    ... | false = ∨-r {p y} (hit ys m mm pm)

------------------------------------------------------------------------
-- Hypotheses on the parameters.

TermLC : Set
TermLC = ∀ Γ σ → LC σ → ∀ t m → T (m ∈M termMarks Γ t) → T (m ∈M termMarks Γ (t [ σ ]tm))

TermCtx : Set
TermCtx = ∀ Γ Δ t → termMarks Γ t ≡ termMarks Δ t

-- Both selectors do not see a substitution of the telescope.
LamStable : Set
LamStable = (∀ b y Θ σ → LC σ → lamBodies b y (Θ [ σ ]tel) ≡ lamBodies b y Θ)
          × (∀ b y Θ σ → LC σ → lamSkip b y (Θ [ σ ]tel) ≡ lamSkip b y Θ)

------------------------------------------------------------------------
-- Respect of marks, for this judgment.

record RespL (Γ Δ : Ctx) (σ : Sub) : Set where
  field
    r-inv   : ∀ x → T (minv ∈M marksAt Γ x) → T (jinv (judge Δ (lookupₛ σ x)))
    r-ps    : ∀ x → T (mps ∈M marksAt Γ x)  → T (jps  (judge Δ (lookupₛ σ x)))
    r-grpd  : ∀ h x → T (anyM (grpdLe h) (marksAt Γ x)) → T (isGrpd Δ h (lookupₛ σ x))
    r-trunc : ∀ k x → T (anyM (truncAt k) (marksAt Γ x)) → T (truncOK Δ k (lookupₛ σ x))
    r-lc    : LC σ
open RespL public

------------------------------------------------------------------------
-- (OBJ-k) and (INV⇒PS) for this judgment.

inv-objCN : ∀ n Γ t → objRule Γ (typeOf Γ t) ⇒B jinv (judgeCN n Γ t)
inv-objCN n Γ (var x)               p = ∨-r p
inv-objCN n Γ (bvar _ _)            ()
inv-objCN n Γ (cst k)               p = p
inv-objCN n Γ (coh Θ ⋆ γ)           ()
inv-objCN n Γ (coh Θ (arr A t u) γ) p = ∨-r p
inv-objCN n Γ (bnd b y Δ ts)        p =
  ∨-l {(minv ∈M formerMarks b y Δ) ∨ formerInv Γ b y Δ ts (judgeSubN n Γ ts) ∨ objRule Γ (typeOf Γ (bnd b y Δ ts))}
      (∨-r {minv ∈M formerMarks b y Δ} (∨-r {formerInv Γ b y Δ ts (judgeSubN n Γ ts)} p))

inv-obj : ∀ Γ t → objRule Γ (typeOf Γ t) ⇒B jinv (judge Γ t)
inv-obj Γ t p = ∨-r {minv ∈M termMarks Γ t} (inv-objCN (sizeTm t) Γ t p)

ps-invCN : ∀ n Γ t → (jinv (judgeCN n Γ t) ∧ hdAtLeast 1 (typeOf Γ t)) ⇒B jps (judgeCN n Γ t)
ps-invCN n Γ (var x)               p = ∨-r p
ps-invCN n Γ (bvar _ _)            ()
ps-invCN n Γ (cst k)               p = p
ps-invCN n Γ (coh Θ ⋆ γ)           ()
ps-invCN n Γ (coh Θ (arr A t u) γ) p =
  ∧-intro (∧-snd {fst (cohRules Γ Θ A t u (judgeSubN n Γ γ) (subL γ)) ∨ objRule Γ (just (arr A t u [ γ ]ty))} p)
          (∨-r {snd (cohRules Γ Θ A t u (judgeSubN n Γ γ) (subL γ))} (∧-fst p))
ps-invCN n Γ (bnd b y Δ ts)        p = ∨-r p

ps-inv : ∀ Γ t → (jinv (judge Γ t) ∧ hdAtLeast 1 (typeOf Γ t)) ⇒B jps (judge Γ t)
ps-inv Γ t p =
  ∨-case {minv ∈M termMarks Γ t} (∧-fst p)
    (λ h → ∨-l (∨-r {mps ∈M termMarks Γ t} (∧-intro h (∧-snd {jinv (judge Γ t)} p))))
    (λ c → ∨-r {jps (hookIP Γ t)} (ps-invCN (sizeTm t) Γ t (∧-intro c (∧-snd {jinv (judge Γ t)} p))))

-- (MARK) for this judgment.
var-inv : ∀ Γ x → T (minv ∈M marksAt Γ x) → T (jinv (judge Γ (var x)))
var-inv Γ x p = ∨-r {minv ∈M termMarks Γ (var x)} (∨-l p)

var-ps : ∀ Γ x → T (mps ∈M marksAt Γ x) → T (jps (judge Γ (var x)))
var-ps Γ x p = ∨-r {jps (hookIP Γ (var x))} (∨-l p)

var-grpd : ∀ Γ h x → T (anyM (grpdLe h) (marksAt Γ x)) → T (isGrpd Γ h (var x))
var-grpd Γ h x p = ∨-l p

var-trunc : ∀ Γ k x → T (anyM (truncAt k) (marksAt Γ x)) → T (truncOK Γ k (var x))
var-trunc Γ k x p = ∨-l p

------------------------------------------------------------------------
-- Object marks under substitution (MarksBGSubst's, with RespL).

module _ (fstab : FormerStable) (tlc : TermLC) (tctx : TermCtx) {Γ Δ σ} (r : RespL Γ Δ σ) where

  hook-[] : ∀ c m → T (m ∈M termMarks Γ c) → T (m ∈M termMarks Δ (c [ σ ]tm))
  hook-[] c m q = subst (λ ms → T (m ∈M ms)) (tctx Γ Δ (c [ σ ]tm)) (tlc Γ σ (r-lc r) c m q)

  isGrpd₀-[] : ∀ h c → isGrpd₀ Γ h c ⇒B isGrpd Δ h (c [ σ ]tm)
  isGrpd₀-[] h (var C)        p = r-grpd r h C p
  isGrpd₀-[] h (bnd b y Θ ts) p = ∨-l (fstab b y Θ σ (r-lc r) (grpdLe h) p)
  isGrpd₀-[] h (bvar _ _)     ()
  isGrpd₀-[] h (coh _ _ _)    ()
  isGrpd₀-[] h (cst _)        ()

  isGrpd-[] : ∀ h c → isGrpd Γ h c ⇒B isGrpd Δ h (c [ σ ]tm)
  isGrpd-[] h c p = ∨-case {isGrpd₀ Γ h c} p (isGrpd₀-[] h c)
    (λ q → ∨-r {isGrpd₀ Δ h (c [ σ ]tm)} (anyM-⊆ (grpdLe h) (termMarks Γ c) (termMarks Δ (c [ σ ]tm)) (hook-[] c) q))

  truncOK₀-[] : ∀ k c → truncOK₀ Γ k c ⇒B truncOK Δ k (c [ σ ]tm)
  truncOK₀-[] k (var C)        p = r-trunc r k C p
  truncOK₀-[] k (bnd b y Θ ts) p = ∨-l (fstab b y Θ σ (r-lc r) (truncAt k) p)
  truncOK₀-[] k (bvar _ _)     ()
  truncOK₀-[] k (coh _ _ _)    ()
  truncOK₀-[] k (cst _)        ()

  truncOK-[] : ∀ k c → truncOK Γ k c ⇒B truncOK Δ k (c [ σ ]tm)
  truncOK-[] k c p = ∨-case {truncOK₀ Γ k c} p (truncOK₀-[] k c)
    (λ q → ∨-r {truncOK₀ Δ k (c [ σ ]tm)} (anyM-⊆ (truncAt k) (termMarks Γ c) (termMarks Δ (c [ σ ]tm)) (hook-[] c) q))

  objRule-[] : ∀ A → objRule Γ (just A) ⇒B objRule Δ (just (A [ σ ]ty))
  objRule-[] A p with endsTy A in eq
  ... | just (s , c) rewrite endsTy-[] A σ eq | dim-[] A σ =
    ∧-intro (isGrpd-[] (dim A ∸ 1) c (∧-fst p)) (∧-snd {isGrpd Γ (dim A ∸ 1) c} p)

  private
    objAtT-[] : ∀ o ts h → objAtT Γ (nthT o ts) h ⇒B objAtT Δ (nthT o (mapT (_[ σ ]tm) ts)) h
    objAtT-[] o       []       h ()
    objAtT-[] zero    (t ∷ ts) h p = isGrpd-[] h t p
    objAtT-[] (suc o) (t ∷ ts) h p = objAtT-[] o ts h p

    facOf-pw : ∀ cs ts os g {xs ys} → Pw IP≤ xs ys →
               Pw FRel (facOf Γ cs xs ts os g) (facOf Δ cs ys (mapT (_[ σ ]tm) ts) os g)
    facOf-pw cs ts []       g       p = []
    facOf-pw cs ts (o ∷ os) []      p = []
    facOf-pw cs ts (o ∷ os) (w ∷ g) p =
      (refl , nth-mono w p , objAtT-[] o ts) ∷ facOf-pw cs ts os g p

  cohRules-mono : ∀ Θ A t u ts {cs cs'} → Pw IP≤ cs cs' →
    (fst (cohRules Γ Θ A t u cs ts) ⇒B fst (cohRules Δ Θ A t u cs' (mapT (_[ σ ]tm) ts)))
    × (snd (cohRules Γ Θ A t u cs ts) ⇒B snd (cohRules Δ Θ A t u cs' (mapT (_[ σ ]tm) ts)))
  cohRules-mono Θ A t u ts p with dCtx Θ | dTy A | dTm t | dTm u
  ... | just Θ₀ | just A₀ | just t₀ | just u₀ =
        ∨-mono {cohG Θ₀ A₀ t₀ u₀} {_} {cohG Θ₀ A₀ t₀ u₀} (λ q → q)
          (∧-mono {opCaseC Θ₀ A₀ t₀ u₀} {_} {opCaseC Θ₀ A₀ t₀ u₀} (λ q → q)
            (all-same (topT (homs Θ₀)) (λ g → grayInv-mono (facOf-pw (cells Θ₀) ts (tailN (objs Θ₀)) g p))))
      , ∧-mono {opCaseC Θ₀ A₀ t₀ u₀} {_} {opCaseC Θ₀ A₀ t₀ u₀} (λ q → q)
            (all-same (topT (homs Θ₀)) (λ g → grayPs-mono (facOf-pw (cells Θ₀) ts (tailN (objs Θ₀)) g p)))
  ... | nothing | _       | _       | _       = (λ ()) , (λ ())
  ... | just _  | nothing | _       | _       = (λ ()) , (λ ())
  ... | just _  | just _  | nothing | _       = (λ ()) , (λ ())
  ... | just _  | just _  | just _  | nothing = (λ ()) , (λ ())

private
  hd-[] : ∀ A σ → hdAtLeast 1 (just A) ⇒B hdAtLeast 1 (just (A [ σ ]ty))
  hd-[] A σ p rewrite dim-[] A σ = p

------------------------------------------------------------------------
-- Body cells under substitution.

mapB : Sub → List (Ctx × Tm) → List (Ctx × Tm)
mapB σ []               = []
mapB σ ((Tel , t) ∷ bs) = (Tel [ σ ]tel , t [ σ ]tm) ∷ mapB σ bs

private
  mapB-++ : ∀ σ xs ys → mapB σ (xs ++ ys) ≡ mapB σ xs ++ mapB σ ys
  mapB-++ σ []              ys = refl
  mapB-++ σ ((T₀ , t) ∷ xs) ys = cong ((T₀ [ σ ]tel , t [ σ ]tm) ∷_) (mapB-++ σ xs ys)

bodiesOf-[] : ∀ k Θ σ → bodiesOf k (Θ [ σ ]tel) ≡ mapB σ (bodiesOf k Θ)
bodiesOf-[] zero    Θ                       σ = refl
bodiesOf-[] (suc k) ε                       σ = refl
bodiesOf-[] (suc k) (Θ ▸[ ms ] ⋆)           σ = bodiesOf-[] k Θ σ
bodiesOf-[] (suc k) (Θ ▸[ ms ] arr A t u)   σ =
  trans (cong (_++ ((Θ [ σ ]tel , t [ σ ]tm) ∷ [])) (bodiesOf-[] k Θ σ))
        (sym (mapB-++ σ (bodiesOf k Θ) ((Θ , t) ∷ [])))

dropT-[] : ∀ s Θ σ → dropT s (Θ [ σ ]tel) ≡ (dropT s Θ) [ σ ]tel
dropT-[] zero    Θ              σ = refl
dropT-[] (suc s) ε              σ = refl
dropT-[] (suc s) (Θ ▸[ ms ] A)  σ = dropT-[] s Θ σ

-- The selected bodies under substitution.
selBodies-[] : LamStable → ∀ b y Θ σ → LC σ → selBodies b y (Θ [ σ ]tel) ≡ mapB σ (selBodies b y Θ)
selBodies-[] ls b y Θ σ l
  rewrite fst ls b y Θ σ l | snd ls b y Θ σ l | dropT-[] (lamSkip b y Θ) Θ σ =
  bodiesOf-[] (lamBodies b y Θ) (dropT (lamSkip b y Θ) Θ) σ

-- What the kernel's typing gives a body cell: its context, scoping,
-- the tag it came from, and its typing.
record BodyOK (Γ : Ctx) (Tel : Ctx) (t : Tm) : Set where
  field
    bw   : (Γ ⧺ openTel (len Γ) Tel) F.⊢ctx
    bsc  : T (scTel? (len Γ) Tel)
    bA   : Ty
    bu   : Tm
    btag : T (scTy? (len Γ) (arr bA t bu))
    bty  : Ty
    bd   : (Γ ⧺ openTel (len Γ) Tel) F.⊢tm bodyTm Γ Tel t ∶ bty

data AllB (Γ : Ctx) : List (Ctx × Tm) → Set where
  []b  : AllB Γ []
  _∷b_ : ∀ {Tel t bs} → BodyOK Γ Tel t → AllB Γ bs → AllB Γ ((Tel , t) ∷ bs)

private
  allB-++ : ∀ {Γ xs ys} → AllB Γ xs → AllB Γ ys → AllB Γ (xs ++ ys)
  allB-++ []b       q = q
  allB-++ (p ∷b ps) q = p ∷b allB-++ ps q

bodies-typed : ∀ {Γ} k Θ → (Γ ⧺ openTel (len Γ) Θ) F.⊢ctx → T (scTel? (len Γ) Θ) → AllB Γ (bodiesOf k Θ)
bodies-typed zero    Θ w p = []b
bodies-typed (suc k) ε w p = []b
bodies-typed {Γ} (suc k) (Θ ▸[ ms ] ⋆) (F.▸-wf w _) p = bodies-typed k Θ w (fst (T∧ {scTel? (len Γ) Θ} p))
bodies-typed {Γ} (suc k) (Θ ▸[ ms ] arr A t u) (F.▸-wf w (F.arr-wf d _)) p =
  allB-++ (bodies-typed k Θ w pΘ)
          (record { bw = w ; bsc = pΘ ; bA = A ; bu = u ; btag = pA ; bty = _ ; bd = d } ∷b []b)
  where
  pΘ = fst (T∧ {scTel? (len Γ) Θ} p)
  pA = snd (T∧ {scTel? (len Γ) Θ} p)

-- A prefix of a well-formed opened telescope is well formed.
dropT-typed : ∀ {Γ} s Θ → (Γ ⧺ openTel (len Γ) Θ) F.⊢ctx → T (scTel? (len Γ) Θ) →
              ((Γ ⧺ openTel (len Γ) (dropT s Θ)) F.⊢ctx) × T (scTel? (len Γ) (dropT s Θ))
dropT-typed zero    Θ w p = w , p
dropT-typed (suc s) ε w p = w , p
dropT-typed {Γ} (suc s) (Θ ▸[ ms ] A) (F.▸-wf w _) p = dropT-typed s Θ w (fst (T∧ {scTel? (len Γ) Θ} p))

-- Opening commutes with a substitution lifted under the telescope.
body-comm : ∀ {Γ Δ σ} Tel A t u → lenₛ σ ≡ len Γ → LC σ → T (scTy? (len Γ) (arr A t u)) →
            (bodyTm Γ Tel t) [ σ ++ₛ fresh (len Δ) (len Tel) ]tm ≡ bodyTm Δ (Tel [ σ ]tel) (t [ σ ]tm)
body-comm {Γ} {Δ} {σ} Tel A t u lenσ lσ pA = cong mid E
  where
  n  = len Γ
  n′ = len Δ
  k  = len Tel
  X₀ = arr A t u
  σ′ = σ ++ₛ fresh n′ k
  lσ′ : LC σ′
  lσ′ = lc-++ σ (fresh n′ k) lσ (lc-fresh n′ k)
  E : (opTy 0 (fresh n k) X₀) [ σ′ ]ty ≡ opTy 0 (fresh n′ (len (Tel [ σ ]tel))) (X₀ [ σ ]ty)
  E = trans (op-[]ty 0 (fresh n k) X₀ σ′ lσ′)
            (cong₂ (opTy 0)
              (trans (cong (λ m → fresh m k ∘ σ′) (sym lenσ))
                     (trans (fresh-∘ σ n′ k) (cong (fresh n′) (sym (len-tel[] Tel σ)))))
              (ext-ty-++ X₀ σ (fresh n′ k) (subst (λ m → T (scTy? m X₀)) (sym lenσ) pA)))
  mid : Ty → Tm
  mid (arr _ x _) = x
  mid ⋆           = var 0

------------------------------------------------------------------------
-- Classes of substitutions closed under lifting.

record Class (R : Ctx → Ctx → Sub → Set) : Set₁ where
  field
    toD   : ∀ {Γ Δ σ} → R Γ Δ σ → SubD Γ Δ σ
    toR   : ∀ {Γ Δ σ} → R Γ Δ σ → RespL Γ Δ σ
    leq   : ∀ {Γ Δ σ} → R Γ Δ σ → lenₛ σ ≡ len Γ
    liftR : ∀ {Γ Δ σ} Tel → (Γ ⧺ openTel (len Γ) Tel) F.⊢ctx → T (scTel? (len Γ) Tel) → R Γ Δ σ →
            R (Γ ⧺ openTel (len Γ) Tel) (Δ ⧺ openTel (len Δ) (Tel [ σ ]tel)) (σ ++ₛ fresh (len Δ) (len Tel))

------------------------------------------------------------------------
-- The theorem.

module Theorem (closed : Closed) (laws : BinderLaws) (fstab : FormerStable)
               (fistab : FormerInvStable) (tlc : TermLC) (tctx : TermCtx) (lstab : LamStable)
               {R : Ctx → Ctx → Sub → Set} (cl : Class R) where

  open BinderLaws laws
  open Class cl

  private
    tstabMS : MS.TermStable
    tstabMS {Γ} {Δ} {σ} sd _ t m q =
      subst (λ ms → T (m ∈M ms)) (tctx Γ Δ (t [ σ ]tm)) (tlc Γ σ (SubD.lc sd) t m q)
    module Th = MS.Theorem closed laws fstab fistab tstabMS

  typeOf-[] : ∀ {Γ Δ t A σ} → Γ F.⊢tm t ∶ A → SubD Γ Δ σ → typeOf Δ (t [ σ ]tm) ≡ just (A [ σ ]ty)
  typeOf-[] = Th.typeOf-[]

  private
    scTyAt : ∀ {m n} A → m ≡ n → T (scTy? m A) → T (scTy? n A)
    scTyAt A refl p = p

  mutual
    judgeN-[] : ∀ n {Γ Δ t A σ} → sizeTm t < n → Γ F.⊢tm t ∶ A → R Γ Δ σ →
                IP≤ (judgeN n Γ t) (judge Δ (t [ σ ]tm))
    judgeN-[] (suc n) {Γ} {Δ} {t} {A} {σ} (s≤ sz) td rr = inv-part , ps-part
      where
      sd = toD rr
      r  = toR rr
      hk : ∀ m → T (m ∈M termMarks Γ t) → T (m ∈M termMarks Δ (t [ σ ]tm))
      hk = hook-[] fstab tlc tctx r t
      core = judgeCN-[] n sz td rr
      hdT : hdAtLeast 1 (typeOf Γ t) ⇒B hdAtLeast 1 (typeOf Δ (t [ σ ]tm))
      hdT q = subst (λ X → T (hdAtLeast 1 X)) (sym (typeOf-[] td sd))
                (hd-[] A σ (subst (λ X → T (hdAtLeast 1 X)) (typeOf-sound td) q))
      inv-part : jinv (judgeN (suc n) Γ t) ⇒B jinv (judge Δ (t [ σ ]tm))
      inv-part p = ∨-case {minv ∈M termMarks Γ t} p
        (λ h → ∨-l (hk minv h)) (fst core)
      ps-part : jps (judgeN (suc n) Γ t) ⇒B jps (judge Δ (t [ σ ]tm))
      ps-part p = ∨-case {jps (hookIP Γ t)} p
        (λ h → ∨-case {mps ∈M termMarks Γ t} h
          (λ q → ∨-l (∨-l (hk mps q)))
          (λ q → ps-inv Δ (t [ σ ]tm)
                   (∧-intro (∨-l (hk minv (∧-fst q)))
                            (hdT (∧-snd {minv ∈M termMarks Γ t} q)))))
        (snd core)

    judgeCN-[] : ∀ n {Γ Δ t A σ} → sizeTm t ≤ n → Γ F.⊢tm t ∶ A → R Γ Δ σ →
                 IP≤ (judgeCN n Γ t) (judge Δ (t [ σ ]tm))
    judgeCN-[] n {Γ} {Δ} {var x} {A} {σ} sz (F.var-wf w eq) rr =
      inv-part , ps-part
      where
      sd = toD rr
      r  = toR rr
      s-wf : Δ F.⊢tm lookupₛ σ x ∶ A [ σ ]ty
      s-wf = SubD.look sd w eq
      ty-s : typeOf Δ (lookupₛ σ x) ≡ just (A [ σ ]ty)
      ty-s = typeOf-sound s-wf
      obj : objRule Γ (lookup Γ x) ⇒B jinv (judge Δ (lookupₛ σ x))
      obj p = inv-obj Δ (lookupₛ σ x)
                (subst (λ m → T (objRule Δ m)) (sym ty-s)
                  (objRule-[] fstab tlc tctx r A (subst (λ m → T (objRule Γ m)) eq p)))
      inv-part : jinv (judgeCN n Γ (var x)) ⇒B jinv (judge Δ (lookupₛ σ x))
      inv-part p = ∨-case {minv ∈M marksAt Γ x} p (r-inv r x) obj
      ps-part : jps (judgeCN n Γ (var x)) ⇒B jps (judge Δ (lookupₛ σ x))
      ps-part p = ∨-case {mps ∈M marksAt Γ x} p (r-ps r x) λ q →
        ps-inv Δ (lookupₛ σ x)
          (∧-intro (inv-part (∧-fst q))
            (subst (λ m → T (hdAtLeast 1 m)) (sym ty-s)
              (hd-[] A σ (subst (λ m → T (hdAtLeast 1 m)) eq
                (∧-snd {(minv ∈M marksAt Γ x) ∨ objRule Γ (lookup Γ x)} q)))))
    judgeCN-[] n {Γ} {Δ} {coh Θ (arr A t u) γ} {_} {σ} sz (F.coh-wf p w a ok γd) rr =
      (λ q → ∨-r {jinv (hookIP Δ (coh Θ B′ (γ ∘ σ)))} (inv-part q)) ,
      (λ q → ∨-r {jps (hookIP Δ (coh Θ B′ (γ ∘ σ)))} (ps-part q))
      where
      r = toR rr
      B′ : Ty
      B′ = arr A t u
      M = sizeTm (coh Θ B′ (γ ∘ σ))
      pw : Pw IP≤ (judgeSubN n Γ γ) (judgeSubN M Δ (γ ∘ σ))
      pw = judgeSubN-[] n M (<⇒≤ (<-≤ (sub-in-coh Θ B′ γ) sz)) (<⇒≤ (sub-in-coh Θ B′ (γ ∘ σ))) γd rr
      e : B′ [ γ ]ty [ σ ]ty ≡ B′ [ γ ∘ σ ]ty
      e = assoc-ty B′ γ σ (scTyAt B′ (sym (snd (Sc.sub-sc closed laws γd))) (Sc.ty-sc closed laws a))
      ets : mapT (_[ σ ]tm) (subL γ) ≡ subL (γ ∘ σ)
      ets = sym (subL-∘ γ σ)
      cm = cohRules-mono fstab tlc tctx r Θ A t u (subL γ) pw
      invS : fst (cohRules Γ Θ A t u (judgeSubN n Γ γ) (subL γ)) ⇒B fst (cohRules Δ Θ A t u (judgeSubN M Δ (γ ∘ σ)) (subL (γ ∘ σ)))
      invS q = subst (λ ts → T (fst (cohRules Δ Θ A t u (judgeSubN M Δ (γ ∘ σ)) ts))) ets (fst cm q)
      psS : snd (cohRules Γ Θ A t u (judgeSubN n Γ γ) (subL γ)) ⇒B snd (cohRules Δ Θ A t u (judgeSubN M Δ (γ ∘ σ)) (subL (γ ∘ σ)))
      psS q = subst (λ ts → T (snd (cohRules Δ Θ A t u (judgeSubN M Δ (γ ∘ σ)) ts))) ets (snd cm q)
      obj : objRule Γ (just (B′ [ γ ]ty)) ⇒B objRule Δ (just (B′ [ γ ∘ σ ]ty))
      obj q = subst (λ X → T (objRule Δ (just X))) e (objRule-[] fstab tlc tctx r (B′ [ γ ]ty) q)
      inv-part : jinv (judgeCN n Γ (coh Θ B′ γ)) ⇒B jinv (judgeCN M Δ (coh Θ B′ (γ ∘ σ)))
      inv-part = ∨-mono invS obj
      hdS : hdAtLeast 1 (just (B′ [ γ ]ty)) ⇒B hdAtLeast 1 (just (B′ [ γ ∘ σ ]ty))
      hdS q = subst (λ X → T (hdAtLeast 1 (just X))) e (hd-[] (B′ [ γ ]ty) σ q)
      ps-part : jps (judgeCN n Γ (coh Θ B′ γ)) ⇒B jps (judgeCN M Δ (coh Θ B′ (γ ∘ σ)))
      ps-part = ∧-mono hdS (∨-mono psS inv-part)
    judgeCN-[] n {Γ} {Δ} {cst c} {_} {σ} sz (F.cst-wf w v) rr =
      (λ q → ∨-r {jinv (hookIP Δ (cst c))} (inv-part q)) ,
      (λ q → ∨-r {jps (hookIP Δ (cst c))} (∧-mono inv-part (λ q → q) q))
      where
      A′ = ty c
      e : A′ [ σ ]ty ≡ A′
      e = closed-ty A′ σ (closed c)
      inv-part : objRule Γ (just A′) ⇒B objRule Δ (just A′)
      inv-part q = subst (λ X → T (objRule Δ (just X))) e (objRule-[] fstab tlc tctx (toR rr) A′ q)
    judgeCN-[] n {Γ} {Δ} {bnd b y Θ ts} {_} {σ} sz (F.bnd-wf sc lcΘ w ok as) rr =
      (λ q → ∨-r {jinv (hookIP Δ X′)} (inv-part q)) ,
      (λ q → ∨-r {jps (hookIP Δ X′)} (ps-part q))
      where
      sd = toD rr
      r  = toR rr
      X′ = bnd b y (Θ [ σ ]tel) (ts ∘ σ)
      M  = sizeTm X′
      ms = formerMarks b y Θ
      ms′ = formerMarks b y (Θ [ σ ]tel)
      lσ = SubD.lc sd
      A′  = opTy 0 ts (bres b y Θ)
      A″ = opTy 0 (ts ∘ σ) (bres b y (Θ [ σ ]tel))
      e : A′ [ σ ]ty ≡ A″
      e = trans (op-[]ty 0 ts (bres b y Θ) σ lσ) (cong (opTy 0 (ts ∘ σ)) (sym (res-stable b y Θ σ lσ ok)))
      pw : Pw IP≤ (judgeSubN n Γ ts) (judgeSubN M Δ (ts ∘ σ))
      pw = argsN-[] n M (<⇒≤ (<-≤ (sub-in-bnd b y Θ ts) sz)) (<⇒≤ (sub-in-bnd b y X′′ (ts ∘ σ))) as rr
        where X′′ = Θ [ σ ]tel
      fi : formerInv Γ b y Θ ts (judgeSubN n Γ ts) ⇒B formerInv Δ b y (Θ [ σ ]tel) (ts ∘ σ) (judgeSubN M Δ (ts ∘ σ))
      fi = fistab pw
      k  = lamBodies b y Θ
      bs = selBodies b y Θ
      eqB : selBodies b y (Θ [ σ ]tel) ≡ mapB σ bs
      eqB = selBodies-[] lstab b y Θ σ lσ
      eqL : lamInvN M Δ b y (Θ [ σ ]tel) ≡ ((0 <ℕ k) ∧ bodiesInvN M Δ (mapB σ bs))
      eqL = trans (cong (λ k′ → (0 <ℕ k′) ∧ bodiesInvN M Δ (selBodies b y (Θ [ σ ]tel))) (fst lstab b y Θ σ lσ))
                  (cong (λ X → (0 <ℕ k) ∧ bodiesInvN M Δ X) eqB)
      smS : Small n bs
      smS = small-≤ (<⇒≤ (<-≤ (tel-in-bnd b y Θ ts) sz)) (sel-small b y Θ)
      smT : Small M (mapB σ bs)
      smT = subst (Small M) eqB
              (small-≤ (<⇒≤ (tel-in-bnd b y (Θ [ σ ]tel) (ts ∘ σ))) (sel-small b y (Θ [ σ ]tel)))
      dt = dropT-typed (lamSkip b y Θ) Θ w sc
      lamP : lamInvN n Γ b y Θ ⇒B lamInvN M Δ b y (Θ [ σ ]tel)
      lamP q = subst T (sym eqL)
                 (∧-mono {0 <ℕ k} {_} {0 <ℕ k} (λ z → z)
                   (bodiesN-[] n M bs smS smT (bodies-typed k (dropT (lamSkip b y Θ) Θ) (fst dt) (snd dt)) rr) q)
      obj : objRule Γ (just A′) ⇒B objRule Δ (just A″)
      obj q = subst (λ X → T (objRule Δ (just X))) e (objRule-[] fstab tlc tctx r A′ q)
      old : ((minv ∈M ms) ∨ formerInv Γ b y Θ ts (judgeSubN n Γ ts) ∨ objRule Γ (just A′)) ⇒B
            ((minv ∈M ms′) ∨ formerInv Δ b y (Θ [ σ ]tel) (ts ∘ σ) (judgeSubN M Δ (ts ∘ σ)) ∨ objRule Δ (just A″))
      old = ∨-mono {minv ∈M ms} {_} {minv ∈M ms′} (∈M-stable fstab b y Θ σ lσ minv) (∨-mono fi obj)
      inv-part : jinv (judgeCN n Γ (bnd b y Θ ts)) ⇒B jinv (judgeCN M Δ X′)
      inv-part = ∨-mono old lamP
      hdS : hdAtLeast 1 (just A′) ⇒B hdAtLeast 1 (just A″)
      hdS q = subst (λ X → T (hdAtLeast 1 (just X))) e (hd-[] A′ σ q)
      ps-part : jps (judgeCN n Γ (bnd b y Θ ts)) ⇒B jps (judgeCN M Δ X′)
      ps-part = ∨-mono {mps ∈M ms} {_} {mps ∈M ms′} (∈M-stable fstab b y Θ σ lσ mps) (∧-mono inv-part hdS)

    judgeSubN-[] : ∀ n m {Γ Δ Θ γ σ} → sizeSub γ ≤ n → sizeSub (γ ∘ σ) ≤ m → Γ F.⊢sub γ ∶ Θ → R Γ Δ σ →
                   Pw IP≤ (judgeSubN n Γ γ) (judgeSubN m Δ (γ ∘ σ))
    judgeSubN-[] n m p q (F.⟨⟩-wf _) rr = []
    judgeSubN-[] n m {Γ} {Δ} {γ = γ ,ₛ t} {σ} p q (F.,-wf γd td _) rr =
      pw-++ (judgeSubN-[] n m (<⇒≤ (<-≤ (sub-in-sub′ γ t) p)) (<⇒≤ (<-≤ (sub-in-sub′ (γ ∘ σ) (t [ σ ]tm)) q)) γd rr)
            (conv m Δ (t [ σ ]tm) (<-≤ (sub-in-sub (γ ∘ σ) (t [ σ ]tm)) q)
                  (judgeN-[] n (<-≤ (sub-in-sub γ t) p) td rr) ∷ [])

    argsN-[] : ∀ n m {Γ Δ Θ ts σ} → sizeSub ts ≤ n → sizeSub (ts ∘ σ) ≤ m → Γ F.⊢args ts ∶ Θ → R Γ Δ σ →
               Pw IP≤ (judgeSubN n Γ ts) (judgeSubN m Δ (ts ∘ σ))
    argsN-[] n m p q (F.⟨⟩-a _) rr = []
    argsN-[] n m {Γ} {Δ} {ts = ts ,ₛ t} {σ} p q (F.,-a as td _) rr =
      pw-++ (argsN-[] n m (<⇒≤ (<-≤ (sub-in-sub′ ts t) p)) (<⇒≤ (<-≤ (sub-in-sub′ (ts ∘ σ) (t [ σ ]tm)) q)) as rr)
            (conv m Δ (t [ σ ]tm) (<-≤ (sub-in-sub (ts ∘ σ) (t [ σ ]tm)) q)
                  (judgeN-[] n (<-≤ (sub-in-sub ts t) p) td rr) ∷ [])

    bodiesN-[] : ∀ n M {Γ Δ σ} bs → Small n bs → Small M (mapB σ bs) → AllB Γ bs → R Γ Δ σ →
                 bodiesInvN n Γ bs ⇒B bodiesInvN M Δ (mapB σ bs)
    bodiesN-[] n M [] _ _ _ rr q = tt
    bodiesN-[] n M {Γ} {Δ} {σ} ((Tel , t) ∷ bs) (p ∷s ps) (pT ∷s pTs) (ok ∷b oks) rr =
      ∧-mono one (bodiesN-[] n M bs ps pTs oks rr)
      where
      open BodyOK ok
      rr⁺ = liftR Tel bw bsc rr
      eqc : (bodyTm Γ Tel t) [ σ ++ₛ fresh (len Δ) (len Tel) ]tm ≡ bodyTm Δ (Tel [ σ ]tel) (t [ σ ]tm)
      eqc = body-comm Tel bA t bu (leq rr) (r-lc (toR rr)) btag
      one : jinv (judgeN n (bodyCtx Γ Tel) (bodyTm Γ Tel t)) ⇒B
            jinv (judgeN M (bodyCtx Δ (Tel [ σ ]tel)) (bodyTm Δ (Tel [ σ ]tel) (t [ σ ]tm)))
      one q = subst (λ z → T (jinv z))
                (sym (fuel M (bodyCtx Δ (Tel [ σ ]tel)) (bodyTm Δ (Tel [ σ ]tel) (t [ σ ]tm))
                       (subst (_< M) (sym (size-body Δ (Tel [ σ ]tel) (t [ σ ]tm))) pT)))
                (subst (λ z → T (jinv (judge (bodyCtx Δ (Tel [ σ ]tel)) z))) eqc
                  (fst (judgeN-[] n (subst (_< n) (sym (size-body Γ Tel t)) p) bd rr⁺) q))

    -- `judge` at a component, as judgeN at any fuel above its size.
    conv : ∀ m Δ s → sizeTm s < m → ∀ {j} → IP≤ j (judge Δ s) → IP≤ j (judgeN m Δ s)
    conv m Δ s p {j} q rewrite fuel m Δ s p = q
