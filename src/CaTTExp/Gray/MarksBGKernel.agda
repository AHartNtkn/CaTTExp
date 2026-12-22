------------------------------------------------------------------------
-- The kernel's mark judgment on binder syntax (CaTTExp.Gray.MarksBG)
-- satisfies the binder kernel's hypotheses MarkVar, MarkRen and
-- MarkSub (CaTTExp.Binder.Rename, CaTTExp.Binder.Subst), so renaming
-- and substitution hold for `MarksBG.Kernel` (binder syntax at the
-- variable-form side condition with these marks).
--
-- The counterpart of CaTTExp.Gray.MarksBKernel for MarksBG. With no
-- fuel, the theorem of CaTTExp.Gray.MarksBGSubst is used as is (no
-- shift, no stability above the dimension, no DimOK or tm-ty
-- hypothesis). A grpd or trunc mark asked of an image is read through
-- the entailment trunc n ⇒ grpd_k (`grpd-from`, `trunc-from`).
--
-- Module parameters, beyond the interface: constants are closed and
-- the binder laws hold; formerMarks does not see a substitution of the
-- telescope (FormerStable); the former clause is monotone and stable
-- (FormerInvStable); the term hook termMarks is stable (TermStable).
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
import CaTTExp.Gray.MarksG
import CaTTExp.Gray.MarksBGSubst
import CaTTExp.Gray.SupportG

module CaTTExp.Gray.MarksBGKernel
  (𝕊₀ : Old.Signature)
  (cc : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → List (List Nat) → List (List Nat) → Bool)
  (bi : Binders (Old.Signature.K 𝕊₀))
  (cellArg : Binders.B bi → Maybe Nat)
  (formerMarks : Binders.B bi → Nat → NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → List NSyn.Mark)
  (formerInv : NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → Binders.B bi → Nat →
               NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → NSyn.Sub (Old.Signature.K 𝕊₀) (Binders.B bi) →
               List (CaTTExp.Gray.MarksG.IP 𝕊₀ cc) → Bool)
  (termMarks : NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → NSyn.Tm (Old.Signature.K 𝕊₀) (Binders.B bi) → List NSyn.Mark)
  where

private
  𝕊 : Signature
  𝕊 = extend 𝕊₀ bi

open Signature 𝕊
open CaTTExp.Gray.MarksG 𝕊₀ cc using (IP; ip; jinv; jps)
open import CaTTExp.Gray.MarksBG 𝕊₀ cc bi cellArg formerMarks formerInv termMarks
open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) bi cellArg using (sideD)
open CaTTExp.Binder.Laws 𝕊 using (Closed; BinderLaws)
module MS = CaTTExp.Gray.MarksBGSubst 𝕊₀ cc bi cellArg formerMarks formerInv termMarks
open MS using (Resp; SubD; FormerStable; FormerInvStable; TermStable; isGrpd-[]; truncOK-[])
module Fg = MS.Fg
module F = Fg.F
module R = Kernel
private
  module FR = CaTTExp.Binder.Rename 𝕊 sideD Fg.noMark
  module RR = CaTTExp.Binder.Rename 𝕊 sideD mark
  module RS = CaTTExp.Binder.Subst 𝕊 sideD mark

------------------------------------------------------------------------
-- Lists of marks.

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
  self Γ x minv       p = ∨-r {minv ∈M termMarks Γ (var x)} (∨-l p)
  self Γ x mps        p = ∨-r {jps (hookIP Γ (var x))} (∨-l p)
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

module _ (closed : Closed) (laws : BinderLaws) (fstab : FormerStable) (fistab : FormerInvStable) (tstab : TermStable) where

  private
    module Th = MS.Theorem closed laws fstab fistab tstab

  -- Resp from a mark-respecting substitution.
  module _ {Γ Δ σ} (sd : Δ R.⊢sub σ ∶ Γ) where
    private
      has : ∀ x m → T (m ∈M marksAt Γ x) → T (mark Δ m (lookupₛ σ x))
      has x m mm = let (A , eq) = marks-lookup Γ x m mm in
                   all-∈ (λ n → mark Δ n (lookupₛ σ x)) (marksAt Γ x) m (sub-marks sd eq) mm

    resp : Resp Γ Δ σ
    resp = record
      { r-inv   = λ x mm → has x minv mm
      ; r-ps    = λ x mm → has x mps mm
      ; r-grpd  = λ h x ma → let (m , mm , g) = anyM-witness (grpdLe h) (marksAt Γ x) ma in
                    grpd-from Δ h (lookupₛ σ x) m g (has x m mm)
      ; r-trunc = λ k x ma → let (m , mm , g) = anyM-witness (truncAt k) (marksAt Γ x) ma in
                    trunc-from Δ k (lookupₛ σ x) m g (has x m mm)
      ; r-lc    = SubD.lc (Th.subD (Fg.forget-sub mark sd))
      }

  markSub : RS.MarkSub
  markSub {Γ} {Δ} {σ} {t} {A} {minv} sd d p =
    fst (Th.judge-[] (Fg.forget-tm mark d) (Th.subD (Fg.forget-sub mark sd)) (resp sd)) p
  markSub {Γ} {Δ} {σ} {t} {A} {mps} sd d p =
    snd (Th.judge-[] (Fg.forget-tm mark d) (Th.subD (Fg.forget-sub mark sd)) (resp sd)) p
  markSub {Γ} {Δ} {σ} {t} {A} {mgrpd k}  sd d p = isGrpd-[] fstab tstab (Th.subD (Fg.forget-sub mark sd)) (resp sd) k t p
  markSub {Γ} {Δ} {σ} {t} {A} {mtrunc k} sd d p = truncOK-[] fstab tstab (Th.subD (Fg.forget-sub mark sd)) (resp sd) k t p
  markSub {Γ} {Δ} {σ} {var x} {A} {mmix g} sd d p =
    let (B , eq) = marks-lookup Γ x (mmix g) p in
    all-∈ (λ n → mark Δ n (lookupₛ σ x)) (marksAt Γ x) (mmix g) (sub-marks sd eq) p
  markSub {t = bvar _ _}    {m = mmix _} _ _ ()
  markSub {t = coh _ _ _}   {m = mmix _} _ _ ()
  markSub {t = cst _}       {m = mmix _} _ _ ()
  markSub {t = bnd _ _ _ _} {m = mmix _} _ _ ()

  ----------------------------------------------------------------------
  -- Renaming.

  module _ {Γ Γ′ ρ} (r : Γ′ RR.⊢ren ρ ∶ Γ) where
    private
      open RR._⊢ren_∶_ r
      w′ = Fg.forget-ctx mark ctx

      same : ∀ x m → T (m ∈M marksAt Γ x) →
             Σ Nat λ j → (lookupₛ ρ x ≡ var j) × T (m ∈M marksAt Γ′ j)
      same x m mm = let (A , eq) = marks-lookup Γ x m mm
                        (j , ej , _ , mj) = look x eq in
                    j , ej , subst (λ ms → T (m ∈M ms)) (sym mj) mm

      hasR : ∀ x m → T (m ∈M marksAt Γ x) → T (mark Γ′ m (lookupₛ ρ x))
      hasR x m mm = let (j , ej , mj) = same x m mm in
                    subst (λ X → T (mark Γ′ m X)) (sym ej) (self Γ′ j m mj)

    ren-D : SubD Γ Γ′ ρ
    ren-D = record
      { look = λ {i} {A} _ eq → let (j , ej , lj , _) = look i eq in
                 subst (λ X → Γ′ F.⊢tm X ∶ A [ ρ ]ty) (sym ej) (F.var-wf w′ lj)
      ; lc   = lc }

    respR : Resp Γ Γ′ ρ
    respR = record
      { r-inv   = λ x mm → hasR x minv mm
      ; r-ps    = λ x mm → hasR x mps mm
      ; r-grpd  = λ h x ma → let (m , mm , g) = anyM-witness (grpdLe h) (marksAt Γ x) ma in
                    grpd-from Γ′ h (lookupₛ ρ x) m g (hasR x m mm)
      ; r-trunc = λ k x ma → let (m , mm , g) = anyM-witness (truncAt k) (marksAt Γ x) ma in
                    trunc-from Γ′ k (lookupₛ ρ x) m g (hasR x m mm)
      ; r-lc    = RR._⊢ren_∶_.lc r
      }

  markRen : RR.MarkRen
  markRen {Γ} {Γ′} {ρ} {t} {A} {minv} r d p = fst (Th.judge-[] (Fg.forget-tm mark d) (ren-D r) (respR r)) p
  markRen {Γ} {Γ′} {ρ} {t} {A} {mps}  r d p = snd (Th.judge-[] (Fg.forget-tm mark d) (ren-D r) (respR r)) p
  markRen {Γ} {Γ′} {ρ} {t} {A} {mgrpd k}  r d p = isGrpd-[] fstab tstab (ren-D r) (respR r) k t p
  markRen {Γ} {Γ′} {ρ} {t} {A} {mtrunc k} r d p = truncOK-[] fstab tstab (ren-D r) (respR r) k t p
  markRen {Γ} {Γ′} {ρ} {var x} {A} {mmix g} r d p =
    let (B , eq)          = marks-lookup Γ x (mmix g) p
        (j , ej , _ , mj) = RR._⊢ren_∶_.look r x eq in
    subst (λ X → T (mark Γ′ (mmix g) X)) (sym ej) (subst (λ ms → T (mmix g ∈M ms)) (sym mj) p)
  markRen {t = bvar _ _}    {m = mmix _} _ _ ()
  markRen {t = coh _ _ _}   {m = mmix _} _ _ ()
  markRen {t = cst _}       {m = mmix _} _ _ ()
  markRen {t = bnd _ _ _ _} {m = mmix _} _ _ ()
