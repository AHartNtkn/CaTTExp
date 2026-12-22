------------------------------------------------------------------------
-- The kernel's stability hypotheses for the mark judgment with
-- (LAM-inv) (CaTTExp.Gray.MarksBGL; ledger S77(a), seam K-I4), as
-- CaTTExp.Gray.MarksBGKernel is for MarksBG.
--
-- MarksBGLSubst's theorem is generic in a class of substitutions closed
-- under lifting into a body's telescope. The two instances:
--
--   * renamings (Binder.Rename's ⊢ren at the forgetful typing; it
--     carries the marks of each variable), lifted by tel-ren;
--   * typed substitutions (forgetful typing) that respect marks
--     (RespL), lifted by Binder.Subst's tel-sub for the typing and, for
--     the marks, by weakening (the renaming instance at wk-ren) plus
--     the new top variable, which keeps its entry's marks.
--
-- `markRen` and `markSub` then give Binder.Rename's MarkRen and
-- Binder.Subst's MarkSub for MarksBGL's `mark`, from the kernel's
-- (marked) typing.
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
import CaTTExp.Gray.MarksBGSubst
import CaTTExp.Gray.MarksBGL
import CaTTExp.Gray.MarksBGLFuel
import CaTTExp.Gray.MarksBGLSubst
import CaTTExp.Gray.SupportG

module CaTTExp.Gray.MarksBGLKernel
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
open CaTTExp.Gray.MarksG 𝕊₀ cc using (IP; ip; jinv; jps)
open import CaTTExp.Gray.MarksBGL 𝕊₀ cc bi cellArg formerMarks formerInv termMarks lamBodies lamSkip
open import CaTTExp.Gray.MarksBGLFuel 𝕊₀ cc bi cellArg formerMarks formerInv termMarks lamBodies lamSkip
  using (_≤_; _<_; z≤; s≤; ≤-refl)
open import CaTTExp.Gray.MarksBGLSubst 𝕊₀ cc bi cellArg formerMarks formerInv termMarks lamBodies lamSkip
open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) bi cellArg using (sideD)
open CaTTExp.Binder.Laws 𝕊 using (Closed; BinderLaws)
open CaTTExp.Binder.SyntaxLemmas K B using (LC; lc-++; lc-fresh; len-⧺; len-openTel; len-tel[]; lenₛ-++; lenₛ-fresh)
open MS using (SubD; FormerStable; FormerInvStable; IP≤)
module R = Kernel
private
  module Sc = CaTTExp.Binder.Scoping 𝕊 sideD Fg.noMark
  module RR = CaTTExp.Binder.Rename 𝕊 sideD mark
  module RS = CaTTExp.Binder.Subst 𝕊 sideD mark

------------------------------------------------------------------------
-- Small facts.

private
  T∧ : ∀ {a b} → T (a ∧ b) → T a × T b
  T∧ {true} p = tt , p

  ∧T : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧T {true} _ q = q

  ∨-l : ∀ {a b} → T a → T (a ∨ b)
  ∨-l {true} _ = tt

  ∨-r : ∀ {a b} → T b → T (a ∨ b)
  ∨-r {true}  _ = tt
  ∨-r {false} p = p

  ∨-case : ∀ {a b} {C : Set} → T (a ∨ b) → (T a → C) → (T b → C) → C
  ∨-case {true}  p f g = f tt
  ∨-case {false} p f g = g p

  -- A variable with any mark satisfying p has an entry.
  lookup-of : ∀ (p : Mark → Bool) Γ x → T (anyM p (marksAt Γ x)) → Σ Ty λ A → lookup Γ x ≡ just A
  lookup-of p (Γ ▸[ ms ] B) x q with x ==ℕ len Γ
  ... | true  = B , refl
  ... | false = lookup-of p Γ x q

  any-∈ : ∀ m ms → T (m ∈M ms) → T (anyM (λ n → n ==M m) ms)
  any-∈ m (n ∷ ns) q with m ==M n in e
  ... | true  rewrite ==M-sound m n (subst T (sym e) tt) = ∨-l (==M-refl n)
  ... | false = ∨-r {n ==M m} (any-∈ m ns q)

  lookup-of∈ : ∀ m Γ x → T (m ∈M marksAt Γ x) → Σ Ty λ A → lookup Γ x ≡ just A
  lookup-of∈ m Γ x q = lookup-of (λ n → n ==M m) Γ x (any-∈ m (marksAt Γ x) q)

  judge-lt : ∀ t → sizeTm t < suc (sizeTm t)
  judge-lt t = s≤ (≤-refl (sizeTm t))

  ext-lc : ∀ σ t → LC σ → LC (σ ,ₛ var t)
  ext-lc σ t l = ∧T l tt

private
  all-∈ : ∀ (p : Mark → Bool) ms m → T (all p ms) → T (m ∈M ms) → T (p m)
  all-∈ p (n ∷ ns) m q r with m ==M n in e
  ... | true  rewrite ==M-sound m n (subst T (sym e) tt) = fst (T∧ {p n} q)
  ... | false = all-∈ p ns m (snd (T∧ {p n} q)) r

  marks-lookup : ∀ Γ x m → T (m ∈M marksAt Γ x) → Σ Ty λ A → lookup Γ x ≡ just A
  marks-lookup (Γ ▸[ ms ] B) x m p with x ==ℕ len Γ
  ... | true  = B , refl
  ... | false = marks-lookup Γ x m p

  -- An element of ms satisfying p.
  anyM-witness : ∀ (p : Mark → Bool) ms → T (anyM p ms) → Σ Mark λ m → T (m ∈M ms) × T (p m)
  anyM-witness p (n ∷ ms) q =
    ∨-case {p n} q (λ pn → n , ∨-l (==M-refl n) , pn)
      (λ r → let (m , mm , pm) = anyM-witness p ms r in m , ∨-r {m ==M n} mm , pm)

  anyM-mono : ∀ (p q : Mark → Bool) → (∀ m → T (p m) → T (q m)) → ∀ ms → T (anyM p ms) → T (anyM q ms)
  anyM-mono p q f (n ∷ ms) h = ∨-case {p n} h (λ pn → ∨-l (f n pn)) (λ r → ∨-r {q n} (anyM-mono p q f ms r))

  anyM-∈ : ∀ (p : Mark → Bool) ms m → T (m ∈M ms) → T (p m) → T (anyM p ms)
  anyM-∈ p (n ∷ ms) m mm pm with m ==M n in e
  ... | true  rewrite ==M-sound m n (subst T (sym e) tt) = ∨-l pm
  ... | false = ∨-r {p n} (anyM-∈ p ms m mm pm)

  -- Arithmetic on the builtin order.
  lt-trans : ∀ j k h → T (j <ℕ suc k) → T (k <ℕ suc h) → T (j <ℕ suc h)
  lt-trans zero    k       h       _ _ = tt
  lt-trans (suc j) (suc k) (suc h) p q = lt-trans j k h p q

  lt-pred : ∀ j k → T (j <ℕ suc k) → T ((j ∸ 1) <ℕ suc (k ∸ 1))
  lt-pred zero    k       _ = tt
  lt-pred (suc j) zero    ()
  lt-pred (suc j) (suc k) p = p

  -- grpdLe is monotone in h; on trunc atoms antitone in the atom.
  grpdLe-up : ∀ k h → T (k <ℕ suc h) → ∀ m → T (grpdLe k m) → T (grpdLe h m)
  grpdLe-up k h l (mgrpd j)  p = lt-trans j k h p l
  grpdLe-up k h l (mtrunc j) p =
    ∧T (pos-up k h l (∧-fst p)) (lt-trans (j ∸ 1) k h (∧-snd {0 <ℕ k} p) l)
    where
    pos-up : ∀ k h → T (k <ℕ suc h) → T (0 <ℕ k) → T (0 <ℕ h)
    pos-up (suc k) (suc h) _ _ = tt
  grpdLe-up k h l minv ()
  grpdLe-up k h l mps  ()
  grpdLe-up k h l (mmix _) ()

  -- trunc j′ with j′ ≤ j, and grpdLe h (mtrunc j), give grpdLe h (mtrunc j′).
  tr→g : ∀ j h → T (grpdLe h (mtrunc j)) → ∀ m → T (truncAt j m) → T (grpdLe h m)
  tr→g j h g (mtrunc j′) l = ∧T (∧-fst g) (lt-trans (j′ ∸ 1) (j ∸ 1) h (lt-pred j′ j l) (∧-snd {0 <ℕ h} g))
  tr→g j h g (mgrpd _) ()
  tr→g j h g minv ()
  tr→g j h g mps ()
  tr→g j h g (mmix _) ()

  -- An image carrying the asked atom carries grpd at h (through its
  -- variable entry, its former marks, or the term hook).
  g₀-g : ∀ Δ k h → T (k <ℕ suc h) → ∀ t → T (isGrpd₀ Δ k t) → T (isGrpd₀ Δ h t)
  g₀-g Δ k h l (var C)        p = anyM-mono (grpdLe k) (grpdLe h) (grpdLe-up k h l) (marksAt Δ C) p
  g₀-g Δ k h l (bnd b y Θ ts) p = anyM-mono (grpdLe k) (grpdLe h) (grpdLe-up k h l) (formerMarks b y Θ) p
  g₀-g Δ k h l (bvar _ _)  ()
  g₀-g Δ k h l (coh _ _ _) ()
  g₀-g Δ k h l (cst _)     ()

  t₀-g : ∀ Δ j h → T (grpdLe h (mtrunc j)) → ∀ t → T (truncOK₀ Δ j t) → T (isGrpd₀ Δ h t)
  t₀-g Δ j h l (var C)        p = anyM-mono (truncAt j) (grpdLe h) (tr→g j h l) (marksAt Δ C) p
  t₀-g Δ j h l (bnd b y Θ ts) p = anyM-mono (truncAt j) (grpdLe h) (tr→g j h l) (formerMarks b y Θ) p
  t₀-g Δ j h l (bvar _ _)  ()
  t₀-g Δ j h l (coh _ _ _) ()
  t₀-g Δ j h l (cst _)     ()

  grpd-from : ∀ Δ h t m → T (grpdLe h m) → T (mark Δ m t) → T (isGrpd Δ h t)
  grpd-from Δ h t (mgrpd k) l p =
    ∨-case {isGrpd₀ Δ k t} p (λ q → ∨-l (g₀-g Δ k h l t q))
      (λ q → ∨-r {isGrpd₀ Δ h t} (anyM-mono (grpdLe k) (grpdLe h) (grpdLe-up k h l) (termMarks Δ t) q))
  grpd-from Δ h t (mtrunc j) l p =
    ∨-case {truncOK₀ Δ j t} p (λ q → ∨-l (t₀-g Δ j h l t q))
      (λ q → ∨-r {isGrpd₀ Δ h t} (anyM-mono (truncAt j) (grpdLe h) (tr→g j h l) (termMarks Δ t) q))
  grpd-from Δ h t minv ()
  grpd-from Δ h t mps  ()
  grpd-from Δ h t (mmix _) ()

  truncAt-up : ∀ k h → T (k <ℕ suc h) → ∀ m → T (truncAt k m) → T (truncAt h m)
  truncAt-up k h l (mtrunc j) p = lt-trans j k h p l
  truncAt-up k h l (mgrpd _) ()
  truncAt-up k h l minv ()
  truncAt-up k h l mps ()
  truncAt-up k h l (mmix _) ()

  tt₀ : ∀ Δ j k → T (j <ℕ suc k) → ∀ t → T (truncOK₀ Δ j t) → T (truncOK₀ Δ k t)
  tt₀ Δ j k l (var C)        p = anyM-mono (truncAt j) (truncAt k) (truncAt-up j k l) (marksAt Δ C) p
  tt₀ Δ j k l (bnd b y Θ ts) p = anyM-mono (truncAt j) (truncAt k) (truncAt-up j k l) (formerMarks b y Θ) p
  tt₀ Δ j k l (bvar _ _)  ()
  tt₀ Δ j k l (coh _ _ _) ()
  tt₀ Δ j k l (cst _)     ()

  trunc-from : ∀ Δ k t m → T (truncAt k m) → T (mark Δ m t) → T (truncOK Δ k t)
  trunc-from Δ k t (mtrunc j) l p =
    ∨-case {truncOK₀ Δ j t} p (λ q → ∨-l (tt₀ Δ j k l t q))
      (λ q → ∨-r {truncOK₀ Δ k t} (anyM-mono (truncAt j) (truncAt k) (truncAt-up j k l) (termMarks Δ t) q))
  trunc-from Δ k t (mgrpd _) ()
  trunc-from Δ k t minv ()
  trunc-from Δ k t mps ()
  trunc-from Δ k t (mmix _) ()

  lt-self : ∀ k → T (k <ℕ suc k)
  lt-self zero    = tt
  lt-self (suc k) = lt-self k

------------------------------------------------------------------------
-- (MARK): a variable has the marks of its entry.

private
  self : ∀ Γ x m → T (m ∈M marksAt Γ x) → T (mark Γ m (var x))
  self Γ x minv       p = var-inv Γ x p
  self Γ x mps        p = var-ps Γ x p
  self Γ x (mgrpd k)  p = ∨-l (anyM-∈ (grpdLe k) (marksAt Γ x) (mgrpd k) p (lt-self k))
  self Γ x (mtrunc k) p = ∨-l (anyM-∈ (truncAt k) (marksAt Γ x) (mtrunc k) p (lt-self k))
  self Γ x (mmix g)   p = p

  all-self : ∀ Γ x ms → (∀ m → T (m ∈M ms) → T (m ∈M marksAt Γ x)) →
             T (all (λ m → mark Γ m (var x)) ms)
  all-self Γ x []       _ = tt
  all-self Γ x (m ∷ ms) h =
    ∧T (self Γ x m (h m (∨-l {m ==M m} (==M-refl m))))
       (all-self Γ x ms (λ n q → h n (∨-r {n ==M m} q)))

markVar : RS.MarkVar
markVar {Γ} {i} _ _ = all-self Γ i (marksAt Γ i) (λ m p → p)

------------------------------------------------------------------------
-- The context of a derivable term.

private
  mutual
    ctx-of : ∀ {Γ t A} → Γ F.⊢tm t ∶ A → Γ F.⊢ctx
    ctx-of (F.var-wf w _)         = w
    ctx-of (F.coh-wf _ _ _ _ s)   = sub-ctx s
    ctx-of (F.cst-wf w _)         = w
    ctx-of (F.bnd-wf _ _ _ _ as)  = args-ctx as

    sub-ctx : ∀ {Γ σ Δ} → Γ F.⊢sub σ ∶ Δ → Γ F.⊢ctx
    sub-ctx (F.⟨⟩-wf w)    = w
    sub-ctx (F.,-wf s _ _) = sub-ctx s

    args-ctx : ∀ {Γ ts Θ} → Γ F.⊢args ts ∶ Θ → Γ F.⊢ctx
    args-ctx (F.⟨⟩-a w)    = w
    args-ctx (F.,-a a _ _) = args-ctx a

  R-sub-len : ∀ {Δ σ Γ} → Δ R.⊢sub σ ∶ Γ → lenₛ σ ≡ len Γ
  R-sub-len (R.⟨⟩-wf _)    = refl
  R-sub-len (R.,-wf s _ _) = cong suc (R-sub-len s)

  sub-marks : ∀ {Δ σ Γ i A} → Δ R.⊢sub σ ∶ Γ → lookup Γ i ≡ just A →
              T (R.marksOK Δ (marksAt Γ i) (lookupₛ σ i))
  sub-marks {Γ = Γ ▸[ ms ] B} {i} (R.,-wf {σ} s _ o) eq with i ==ℕ len Γ in e
  ... | true  rewrite trans (RR.==-transport i (R-sub-len s)) e = o
  ... | false rewrite trans (RR.==-transport i (R-sub-len s)) e = sub-marks s eq

------------------------------------------------------------------------
-- The theorems.


private
  -- (the mark argument m of these is not determined by their types at
  -- noMark, so they are passed with every implicit argument bound)
  mrF : FRn.MarkRen
  mrF {Γ} {Γ′} {ρ} {t} {A} {m} = Fg.markRenF {Γ} {Γ′} {ρ} {t} {A} {m}
  msF : FSb.MarkSub
  msF {Γ} {Δ} {σ} {t} {A} {m} = Fg.markSubF {Γ} {Δ} {σ} {t} {A} {m}
  mvF : FSb.MarkVar
  mvF {Γ} {i} {A} = Fg.markVarF {Γ} {i} {A}

module _ (closed : Closed) (laws : BinderLaws) (fstab : FormerStable) (fistab : FormerInvStable)
         (tlc : TermLC) (tctx : TermCtx) (lstab : LamStable) where

  private
    tstabMS : MS.TermStable
    tstabMS {Γ} {Δ} {σ} sd _ t m q =
      subst (λ ms → T (m ∈M ms)) (tctx Γ Δ (t [ σ ]tm)) (tlc Γ σ (SubD.lc sd) t m q)
    module ThMS = MS.Theorem closed laws fstab fistab tstabMS

  ----------------------------------------------------------------------
  -- Renamings.

  RenC : Ctx → Ctx → Sub → Set
  RenC Γ Δ ρ = Δ FRn.⊢ren ρ ∶ Γ

  module _ {Γ Δ ρ} (r : Δ FRn.⊢ren ρ ∶ Γ) where
    private
      open FRn._⊢ren_∶_ r

      at : ∀ (p : Mark → Bool) x → T (anyM p (marksAt Γ x)) →
           Σ Nat λ j → (lookupₛ ρ x ≡ var j) × T (anyM p (marksAt Δ j))
      at p x q = let (A , eq) = lookup-of p Γ x q
                     (j , ej , _ , mj) = look x eq in
                 j , ej , subst (λ ms → T (anyM p ms)) (sym mj) q

      at∈ : ∀ m x → T (m ∈M marksAt Γ x) → Σ Nat λ j → (lookupₛ ρ x ≡ var j) × T (m ∈M marksAt Δ j)
      at∈ m x q = let (A , eq) = lookup-of∈ m Γ x q
                      (j , ej , _ , mj) = look x eq in
                  j , ej , subst (λ ms → T (m ∈M ms)) (sym mj) q

    renD : SubD Γ Δ ρ
    renD = record
      { look = λ {i} {A} _ eq → let (j , ej , lj , _) = look i eq in
                 subst (λ X → Δ F.⊢tm X ∶ A [ ρ ]ty) (sym ej) (F.var-wf ctx lj)
      ; lc   = lc }

    renR : RespL Γ Δ ρ
    renR = record
      { r-inv   = λ x q → let (j , ej , mj) = at∈ minv x q in
                    subst (λ X → T (jinv (judge Δ X))) (sym ej) (var-inv Δ j mj)
      ; r-ps    = λ x q → let (j , ej , mj) = at∈ mps x q in
                    subst (λ X → T (jps (judge Δ X))) (sym ej) (var-ps Δ j mj)
      ; r-grpd  = λ h x q → let (j , ej , mj) = at (grpdLe h) x q in
                    subst (λ X → T (isGrpd Δ h X)) (sym ej) (var-grpd Δ h j mj)
      ; r-trunc = λ k x q → let (j , ej , mj) = at (truncAt k) x q in
                    subst (λ X → T (truncOK Δ k X)) (sym ej) (var-trunc Δ k j mj)
      ; r-lc    = lc }

  renClass : Class RenC
  renClass = record
    { toD   = renD
    ; toR   = renR
    ; leq   = FRn._⊢ren_∶_.leq
    ; liftR = λ {Γ} {Δ} {ρ} Tel w sc r → FRn.tel-ren closed laws (λ {Γ} {Γ′} {ρ} {t} {A} {m} → mrF {Γ} {Γ′} {ρ} {t} {A} {m}) {Γ} {Δ} {ρ} Tel w r sc }

  private
    module ThR = Theorem closed laws fstab fistab tlc tctx lstab renClass

  judge-ren : ∀ {Γ Δ ρ t A} → Δ FRn.⊢ren ρ ∶ Γ → Γ F.⊢tm t ∶ A → IP≤ (judge Γ t) (judge Δ (t [ ρ ]tm))
  judge-ren {t = t} r d = ThR.judgeN-[] (suc (sizeTm t)) (judge-lt t) d r

  ----------------------------------------------------------------------
  -- Weakening of a respectful substitution.

  private
    wkR : ∀ {Γ Δ σ ms Y} → Γ F.⊢ctx → Δ F.⊢sub σ ∶ Γ → RespL Γ Δ σ → (Δ ▸[ ms ] Y) F.⊢ctx →
          RespL Γ (Δ ▸[ ms ] Y) σ
    wkR {Γ} {Δ} {σ} {ms} {Y} wΓ s r w = record
      { r-inv   = λ x q → let (A , eq) = lookup-of∈ minv Γ x q in
                    tr (λ u → jinv (judge Δ′ u)) x eq (fst (judge-ren wk (im x eq)) (r-inv r x q))
      ; r-ps    = λ x q → let (A , eq) = lookup-of∈ mps Γ x q in
                    tr (λ u → jps (judge Δ′ u)) x eq (snd (judge-ren wk (im x eq)) (r-ps r x q))
      ; r-grpd  = λ h x q → let (A , eq) = lookup-of (grpdLe h) Γ x q in
                    tr (isGrpd Δ′ h) x eq
                      (isGrpd-[] fstab tlc tctx (renR wk) h (lookupₛ σ x) (r-grpd r h x q))
      ; r-trunc = λ k x q → let (A , eq) = lookup-of (truncAt k) Γ x q in
                    tr (truncOK Δ′ k) x eq
                      (truncOK-[] fstab tlc tctx (renR wk) k (lookupₛ σ x) (r-trunc r k x q))
      ; r-lc    = r-lc r }
      where
      Δ′ = Δ ▸[ ms ] Y
      wk : Δ′ FRn.⊢ren fresh 0 (len Δ) ∶ Δ
      wk = FRn.wk-ren closed laws (λ {Γ} {Γ′} {ρ} {t} {A} {m} → mrF {Γ} {Γ′} {ρ} {t} {A} {m}) {Δ} {ms} {Y} w
      sd : SubD Γ Δ σ
      sd = ThMS.subD s
      im : ∀ x {A} → lookup Γ x ≡ just A → Δ F.⊢tm lookupₛ σ x ∶ A [ σ ]ty
      im x eq = SubD.look sd wΓ eq
      tr : (P : Tm → Bool) → ∀ x {A} → lookup Γ x ≡ just A →
           T (P ((lookupₛ σ x) [ fresh 0 (len Δ) ]tm)) → T (P (lookupₛ σ x))
      tr P x eq q = subst (λ u → T (P u)) (FRn.id-tm (len Δ) (lookupₛ σ x) (Sc.tm-sc closed laws (im x eq))) q

  ----------------------------------------------------------------------
  -- Respectful substitutions, lifted under a telescope.

  SubC : Ctx → Ctx → Sub → Set
  SubC Γ Δ σ = (Δ F.⊢sub σ ∶ Γ) × RespL Γ Δ σ

  private
    telS : ∀ {Γ Δ σ} Tel → (Γ ⧺ openTel (len Γ) Tel) F.⊢ctx → Δ F.⊢sub σ ∶ Γ → T (scTel? (len Γ) Tel) →
           ((Δ ⧺ openTel (len Δ) (Tel [ σ ]tel)) F.⊢ctx) ×
           ((Δ ⧺ openTel (len Δ) (Tel [ σ ]tel)) F.⊢sub (σ ++ₛ fresh (len Δ) (len Tel)) ∶ (Γ ⧺ openTel (len Γ) Tel))
    telS {Γ} {Δ} {σ} Tel w s sc = FSb.tel-sub closed laws (λ {Γ} {Γ′} {ρ} {t} {A} {m} → mrF {Γ} {Γ′} {ρ} {t} {A} {m}) (λ {Γ} {Δ} {σ} {t} {A} {m} → msF {Γ} {Δ} {σ} {t} {A} {m}) mvF {Γ} {Δ} {σ} Tel w s sc

    liftResp : ∀ {Γ Δ σ} Tel → (w : (Γ ⧺ openTel (len Γ) Tel) F.⊢ctx) → (sc : T (scTel? (len Γ) Tel)) →
               (s : Δ F.⊢sub σ ∶ Γ) → RespL Γ Δ σ →
               RespL (Γ ⧺ openTel (len Γ) Tel) (Δ ⧺ openTel (len Δ) (Tel [ σ ]tel)) (σ ++ₛ fresh (len Δ) (len Tel))
    liftResp ε w sc s r = r
    liftResp {Γ} {Δ} {σ} (Tel ▸[ ms ] A) w@(F.▸-wf wΞ a) sc s r = record
      { r-inv   = λ x q → case x (λ m → T (minv ∈M m)) (λ u → T (jinv (judge Δ″ u))) q
                    (λ q′ → var-inv Δ″ (n′ + k) (subst (λ m → T (minv ∈M m)) (sym (topM′)) q′))
                    (λ q′ → r-inv IH′ x q′)
      ; r-ps    = λ x q → case x (λ m → T (mps ∈M m)) (λ u → T (jps (judge Δ″ u))) q
                    (λ q′ → var-ps Δ″ (n′ + k) (subst (λ m → T (mps ∈M m)) (sym (topM′)) q′))
                    (λ q′ → r-ps IH′ x q′)
      ; r-grpd  = λ h x q → case x (λ m → T (anyM (grpdLe h) m)) (λ u → T (isGrpd Δ″ h u)) q
                    (λ q′ → var-grpd Δ″ h (n′ + k) (subst (λ m → T (anyM (grpdLe h) m)) (sym (topM′)) q′))
                    (λ q′ → r-grpd IH′ h x q′)
      ; r-trunc = λ j x q → case x (λ m → T (anyM (truncAt j) m)) (λ u → T (truncOK Δ″ j u)) q
                    (λ q′ → var-trunc Δ″ j (n′ + k) (subst (λ m → T (anyM (truncAt j) m)) (sym (topM′)) q′))
                    (λ q′ → r-trunc IH′ j x q′)
      ; r-lc    = ext-lc σ′ (n′ + k) lσ′ }
      where
      n  = len Γ
      n′ = len Δ
      k  = len Tel
      Ξ  = openTel n Tel
      Ξ′ = openTel n′ (Tel [ σ ]tel)
      X  = opTy 0 (fresh n k) A
      X′ = opTy 0 (fresh n′ (len (Tel [ σ ]tel))) (A [ σ ]ty)
      Γ″ = (Γ ⧺ Ξ) ▸[ ms ] X
      Δ″ = (Δ ⧺ Ξ′) ▸[ ms ] X′
      pΔ = fst (T∧ {scTel? n Tel} sc)
      σ′ = σ ++ₛ fresh n′ k
      lσ′ : LC σ′
      lσ′ = lc-++ σ (fresh n′ k) (r-lc r) (lc-fresh n′ k)
      IH : RespL (Γ ⧺ Ξ) (Δ ⧺ Ξ′) σ′
      IH = liftResp Tel wΞ pΔ s r
      s′ : (Δ ⧺ Ξ′) F.⊢sub σ′ ∶ (Γ ⧺ Ξ)
      s′ = snd (telS Tel wΞ s pΔ)
      w″ : Δ″ F.⊢ctx
      w″ = fst (telS (Tel ▸[ ms ] A) w s sc)
      IH′ : RespL (Γ ⧺ Ξ) Δ″ σ′
      IH′ = wkR wΞ s′ IH w″
      lenΞ : len (Γ ⧺ Ξ) ≡ n + k
      lenΞ = trans (len-⧺ Γ Ξ) (cong (n +_) (len-openTel n Tel))
      lenΞ′ : len (Δ ⧺ Ξ′) ≡ n′ + k
      lenΞ′ = trans (len-⧺ Δ Ξ′) (cong (n′ +_) (trans (len-openTel n′ (Tel [ σ ]tel)) (len-tel[] Tel σ)))
      lenσ′ : lenₛ σ′ ≡ len (Γ ⧺ Ξ)
      lenσ′ = trans (lenₛ-++ σ (fresh n′ k)) (trans (cong₂ _+_ (snd (Sc.sub-sc closed laws s)) (lenₛ-fresh n′ k)) (sym lenΞ))
      topM′ : marksAt Δ″ (n′ + k) ≡ ms
      topM′ = FRn.marksAt-top (Δ ⧺ Ξ′) ms X′ (n′ + k) (FRn.==-self (sym lenΞ′))
      -- The case split on the new top variable.
      case : ∀ x (P : List Mark → Set) (Q : Tm → Set) → P (marksAt Γ″ x) →
             (P ms → Q (var (n′ + k))) →
             (P (marksAt (Γ ⧺ Ξ) x) → Q (lookupₛ σ′ x)) →
             Q (lookupₛ (σ′ ,ₛ var (n′ + k)) x)
      case x P Q q top pop with x ==ℕ len (Γ ⧺ Ξ) in e
      ... | true  rewrite FRn.==-transport x lenσ′ | e = top q
      ... | false rewrite FRn.==-transport x lenσ′ | e = pop q

  subClass : Class SubC
  subClass = record
    { toD   = λ sr → ThMS.subD (fst sr)
    ; toR   = snd
    ; leq   = λ sr → snd (Sc.sub-sc closed laws (fst sr))
    ; liftR = λ Tel w sc sr → snd (telS Tel w (fst sr) sc) , liftResp Tel w sc (fst sr) (snd sr) }

  private
    module ThS = Theorem closed laws fstab fistab tlc tctx lstab subClass

  judge-sub : ∀ {Γ Δ σ t A} → Δ F.⊢sub σ ∶ Γ → RespL Γ Δ σ → Γ F.⊢tm t ∶ A →
              IP≤ (judge Γ t) (judge Δ (t [ σ ]tm))
  judge-sub {t = t} s r d = ThS.judgeN-[] (suc (sizeTm t)) (judge-lt t) d (s , r)

  ----------------------------------------------------------------------
  -- The kernel's hypotheses MarkRen and MarkSub for MarksBGL's mark.

  -- RespL from a mark-respecting (kernel-typed) substitution.
  module _ {Γ Δ σ} (sd : Δ R.⊢sub σ ∶ Γ) where
    private
      has : ∀ x m → T (m ∈M marksAt Γ x) → T (mark Δ m (lookupₛ σ x))
      has x m mm = let (A , eq) = marks-lookup Γ x m mm in
                   all-∈ (λ n → mark Δ n (lookupₛ σ x)) (marksAt Γ x) m (sub-marks sd eq) mm

    respK : RespL Γ Δ σ
    respK = record
      { r-inv   = λ x mm → has x minv mm
      ; r-ps    = λ x mm → has x mps mm
      ; r-grpd  = λ h x ma → let (m , mm , g) = anyM-witness (grpdLe h) (marksAt Γ x) ma in
                    grpd-from Δ h (lookupₛ σ x) m g (has x m mm)
      ; r-trunc = λ k x ma → let (m , mm , g) = anyM-witness (truncAt k) (marksAt Γ x) ma in
                    trunc-from Δ k (lookupₛ σ x) m g (has x m mm)
      ; r-lc    = SubD.lc (ThMS.subD (Fg.forget-sub mark sd))
      }

  markSub : RS.MarkSub
  markSub {Γ} {Δ} {σ} {t} {A} {minv} sd d p =
    fst (judge-sub (Fg.forget-sub mark sd) (respK sd) (Fg.forget-tm mark d)) p
  markSub {Γ} {Δ} {σ} {t} {A} {mps} sd d p =
    snd (judge-sub (Fg.forget-sub mark sd) (respK sd) (Fg.forget-tm mark d)) p
  markSub {Γ} {Δ} {σ} {t} {A} {mgrpd k}  sd d p = isGrpd-[] fstab tlc tctx (respK sd) k t p
  markSub {Γ} {Δ} {σ} {t} {A} {mtrunc k} sd d p = truncOK-[] fstab tlc tctx (respK sd) k t p
  markSub {Γ} {Δ} {σ} {var x} {A} {mmix g} sd d p =
    let (B , eq) = marks-lookup Γ x (mmix g) p in
    all-∈ (λ n → mark Δ n (lookupₛ σ x)) (marksAt Γ x) (mmix g) (sub-marks sd eq) p
  markSub {t = bvar _ _}    {m = mmix _} _ _ ()
  markSub {t = coh _ _ _}   {m = mmix _} _ _ ()
  markSub {t = cst _}       {m = mmix _} _ _ ()
  markSub {t = bnd _ _ _ _} {m = mmix _} _ _ ()

  -- A kernel renaming is a forgetful one (same look, marks kept).
  forget-ren : ∀ {Γ Γ′ ρ} → Γ′ RR.⊢ren ρ ∶ Γ → Γ′ FRn.⊢ren ρ ∶ Γ
  forget-ren r = FRn.mkRen (Fg.forget-ctx mark (RR._⊢ren_∶_.ctx r)) (RR._⊢ren_∶_.leq r)
                   (RR._⊢ren_∶_.lc r) (RR._⊢ren_∶_.sc r) (RR._⊢ren_∶_.look r)

  markRen : RR.MarkRen
  markRen {Γ} {Γ′} {ρ} {t} {A} {minv} r d p = fst (judge-ren (forget-ren r) (Fg.forget-tm mark d)) p
  markRen {Γ} {Γ′} {ρ} {t} {A} {mps}  r d p = snd (judge-ren (forget-ren r) (Fg.forget-tm mark d)) p
  markRen {Γ} {Γ′} {ρ} {t} {A} {mgrpd k}  r d p = isGrpd-[] fstab tlc tctx (renR (forget-ren r)) k t p
  markRen {Γ} {Γ′} {ρ} {t} {A} {mtrunc k} r d p = truncOK-[] fstab tlc tctx (renR (forget-ren r)) k t p
  markRen {Γ} {Γ′} {ρ} {var x} {A} {mmix g} r d p =
    let (B , eq)          = marks-lookup Γ x (mmix g) p
        (j , ej , _ , mj) = RR._⊢ren_∶_.look r x eq in
    subst (λ X → T (mark Γ′ (mmix g) X)) (sym ej) (subst (λ ms → T (mmix g ∈M ms)) (sym mj) p)
  markRen {t = bvar _ _}    {m = mmix _} _ _ ()
  markRen {t = coh _ _ _}   {m = mmix _} _ _ ()
  markRen {t = cst _}       {m = mmix _} _ _ ()
  markRen {t = bnd _ _ _ _} {m = mmix _} _ _ ()
