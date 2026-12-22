------------------------------------------------------------------------
-- (SUB-tail) in place of (SUB-grpd) (ledger S78(b); notes/grpd-datum.md
-- §2, §6; spec §6.9).
--
-- Since S78 the object mark grpd_k is DEFINED from SUB (the retract
-- datum over the k-core), so SUB's own rule may not conclude the atom
-- "Sub(L; π) grpd_{n+1}".  It is restated as the cell clause
--
--   (SUB-tail)  τ = inv,  θ a cell of 𝒦(W, Sub(L; π)) of level > n
--               ⟹  θ inv.
--
-- Encoding.  CaTTExp.Binder.SubOnly gives an occurrence of sub with an
-- inv tail the former mark grpd_{n+1} (subFormerMarks).  In MarksBG that
-- former mark is read in two places:
--   (a) by the cell clauses (OBJ-k) (objRule, on the 0-target of a cell)
--       and (OBJ-seg) (on the objects of a Gray generator) -- this is
--       exactly (SUB-tail), and its (OBJ-seg) analogue;
--   (b) by the kernel's object-mark judgment `mark Γ (mgrpd k)`, which is
--       what a substitution into a grpd-marked entry asks of its image --
--       this is the atom (SUB-grpd).
-- This module keeps (a) and removes (b): `markT` is SubOnly's mark with
-- the grpd atom withheld from sub occurrences.  The cell judgment
-- `judge` is SubOnly's, unchanged (cellT-same, by refl), so (SUB-tail)
-- is SubOnly's objRule at a Sub 0-target, not re-proved here (checked
-- on examples in SubTailExamples), while Sub
-- is no longer accepted where a grpd atom is required.  The datum
-- ⟨1⟩, ε_1 that replaces the atom is typable by SubOnly's SUB-uni
-- (note §2; not checked here).
--
-- PROVED: cellT-same (the cell marks are SubOnly's), markT-⊆ (every
-- markT judgment is a SubOnly judgment), Emb (every KernelT derivation
-- is a SubOnly derivation: CaTTExp.Binder.TypingMono, so this kernel is
-- a restriction of SubOnly's), no-atom (no sub occurrence carries a
-- grpd atom), and markVarT / markSubT / markRenT with the substitution
-- theorem tm[]T for KernelT (ledger S78(b′)), given closed constants.
-- Examples (SubTailExamples): SUB-tail on a 2-cell into Core(L) with
-- the atom absent; negative controls.
-- NOT PROVED here: soundness of (SUB-tail), which is on paper (note
-- §2); that the datum ⟨1⟩, ε_1 types in KernelT (it is SubOnly's
-- SUB-uni at 1, which uses no grpd atom).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Signature as Old
import CaTTExp.Binder.Syntax as NSyn
open import CaTTExp.Binder.Sub using (SKind; sSub; _==S_)
import CaTTExp.Binder.SubOnly
import CaTTExp.Binder.TypingWith
import CaTTExp.Binder.Signature

module CaTTExp.Binder.SubTail
  (𝕊₀ : Old.Signature)
  (==K-refl : ∀ k → T (Old.Signature._==K_ 𝕊₀ k k))
  (top? : Old.Signature.K 𝕊₀ → Bool)
  (cc : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → List (List Nat) → List (List Nat) → Bool)
  where

module SO = CaTTExp.Binder.SubOnly 𝕊₀ ==K-refl top? cc
open SO using (𝕊; sideD; judge; module SC) public

private
  K = Old.Signature.K 𝕊₀
  module N = NSyn K SKind
open N

-- a sub occurrence (the former whose atom (SUB-grpd) concluded)
isSubOcc : Tm → Bool
isSubOcc (bnd b _ _ _) = b ==S sSub
isSubOcc _             = false

-- the kernel's mark parameter with (SUB-tail) and without (SUB-grpd)
markT : Ctx → Mark → Tm → Bool
markT Γ (mgrpd k) t = SO.mark Γ (mgrpd k) t ∧ not (isSubOcc t)
markT Γ m         t = SO.mark Γ m t

module KernelT = CaTTExp.Binder.TypingWith 𝕊 sideD markT

-- the cell marks (inv, ps) are SubOnly's: (SUB-tail) is objRule at a
-- sub 0-target, unchanged
cellT-same : ∀ Γ t → (markT Γ minv t ≡ SO.mark Γ minv t) × (markT Γ mps t ≡ SO.mark Γ mps t)
cellT-same Γ t = refl , refl

private
  ∧-l : ∀ {a b} → T (a ∧ b) → T a
  ∧-l {true} p = tt

-- this kernel's marks are SubOnly's marks
markT-⊆ : ∀ Γ m t → T (markT Γ m t) → T (SO.mark Γ m t)
markT-⊆ Γ minv       t p = p
markT-⊆ Γ mps        t p = p
markT-⊆ Γ (mgrpd k)  t p = ∧-l {SO.mark Γ (mgrpd k) t} p
markT-⊆ Γ (mtrunc k) t p = p
markT-⊆ Γ (mmix g)   t p = p

private
  not-true : ∀ {a} → T a → T (not a) → ⊥
  not-true {true} _ ()

  ∧-r : ∀ {a b} → T (a ∧ b) → T b
  ∧-r {true} p = p

-- no sub occurrence carries the grpd atom
no-atom : ∀ Γ k t → T (isSubOcc t) → T (markT Γ (mgrpd k) t) → ⊥
no-atom Γ k t s p = not-true s (∧-r {SO.mark Γ (mgrpd k) t} p)

------------------------------------------------------------------------
-- MarkVar, MarkSub and MarkRen for KernelT (ledger S78(b′)).
--
-- KernelT's derivations are SubOnly's (TypingMono, by markT-⊆), so
-- SubOnly's MarkSub / MarkRen give every mark of t[σ] in SubOnly's
-- judgment. markT differs from SubOnly's mark only at grpd on a sub
-- occurrence, so what remains is: if t is not a sub occurrence and t
-- has a grpd mark, t[σ] is not a sub occurrence. For t = var i the
-- grpd mark comes from an entry mark grpd_j or trunc_j of Γ at i, and
-- σ's premise there is a markT judgment: grpd_j excludes a sub
-- occurrence by definition of markT, and no sub occurrence has a trunc
-- mark (subFormerMarks gives Sub at most grpd_{n+1}, and the term hook
-- gives a binder occurrence nothing). For other heads t[σ] has t's
-- head.

import CaTTExp.Binder.TypingMono
import CaTTExp.Binder.Subst
import CaTTExp.Binder.Rename
import CaTTExp.Binder.Laws
open import CaTTExp.Binder.Sub using (==S-sound)

module Emb = CaTTExp.Binder.TypingMono 𝕊 sideD markT SO.mark markT-⊆
module RST = CaTTExp.Binder.Subst 𝕊 sideD markT
module RRT = CaTTExp.Binder.Rename 𝕊 sideD markT
open CaTTExp.Binder.Laws 𝕊 using (Closed)
import CaTTExp.Gray.MarksBG
module MB = CaTTExp.Gray.MarksBG 𝕊₀ cc SO.bi SO.cellArg SO.SC.subFormerMarks SO.formerInv SO.termMarks
open MB using (anyM; truncAt; grpdLe)

private
  ∧-I : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-I {true} {true} _ _ = tt

  ∨-case : ∀ {a b} {C : Set} → T (a ∨ b) → (T a → C) → (T b → C) → C
  ∨-case {true}  p f g = f tt
  ∨-case {false} p f g = g p

  not-false : ∀ {a} → (T a → ⊥) → T (not a)
  not-false {true}  f = ⊥-elim (f tt)
  not-false {false} f = tt

  T∧ : ∀ {a b} → T (a ∧ b) → T a × T b
  T∧ {true} p = tt , p

  -- no sub occurrence has a trunc mark
  if-nt : ∀ j c y → T (anyM (truncAt j) (if c then mgrpd y ∷ [] else [])) → ⊥
  if-nt j true  y ()
  if-nt j false y ()

  sub-no-trunc : ∀ Δ j t → T (isSubOcc t) → T (SO.mark Δ (mtrunc j) t) → ⊥
  sub-no-trunc Δ j (bnd b y Tel ts) s p with ==S-sound b sSub s
  ... | refl = if-nt j (SO.SC.isInvTail (SO.SC.nthMs (suc (suc y)) (SO.SC.telMarks Tel))) (suc y) (∨f p)
    where
      ∨f : ∀ {a} → T (a ∨ false) → T a
      ∨f {true} _ = tt

  -- an entry list with a grpd-entailing mark, all met by markT at u:
  -- u is not a sub occurrence
  entry-ok : ∀ Δ k u ms → T (all (λ m → markT Δ m u) ms) → T (anyM (grpdLe k) ms) →
             T (not (isSubOcc u))
  entry-ok Δ k u (minv ∷ ms) o a = entry-ok Δ k u ms (snd (T∧ {markT Δ minv u} o)) a
  entry-ok Δ k u (mps ∷ ms) o a = entry-ok Δ k u ms (snd (T∧ {markT Δ mps u} o)) a
  entry-ok Δ k u (mmix g ∷ ms) o a = entry-ok Δ k u ms (snd (T∧ {markT Δ (mmix g) u} o)) a
  entry-ok Δ k u (mgrpd j ∷ ms) o a =
    ∧-r {SO.mark Δ (mgrpd j) u} (fst (T∧ {markT Δ (mgrpd j) u} o))
  entry-ok Δ k u (mtrunc j ∷ ms) o a =
    ∨-case {grpdLe k (mtrunc j)} a
      (λ _ → not-false (λ s → sub-no-trunc Δ j u s (fst (T∧ {markT Δ (mtrunc j) u} o))))
      (λ r → entry-ok Δ k u ms (snd (T∧ {markT Δ (mtrunc j) u} o)) r)

  sub-lenT : ∀ {Δ σ Γ} → Δ KernelT.⊢sub σ ∶ Γ → lenₛ σ ≡ len Γ
  sub-lenT (KernelT.⟨⟩-wf _)    = refl
  sub-lenT (KernelT.,-wf s _ _) = cong suc (sub-lenT s)

  var-ok : ∀ {Δ σ Γ} k i → Δ KernelT.⊢sub σ ∶ Γ → T (anyM (grpdLe k) (marksAt Γ i)) →
           T (not (isSubOcc (lookupₛ σ i)))
  var-ok {Γ = Γ ▸[ ms ] B} k i (KernelT.,-wf {σ} {t = t} s _ o) a with i ==ℕ len Γ in e
  ... | true  rewrite trans (RRT.==-transport i (sub-lenT s)) e = entry-ok _ k t ms o a
  ... | false rewrite trans (RRT.==-transport i (sub-lenT s)) e = var-ok k i s a

markVarT : RST.MarkVar
markVarT {Γ} {i} w eq = go (marksAt Γ i) (SO.markVar (Emb.ctx w) eq)
  where
    go : ∀ ms → T (all (λ m → SO.mark Γ m (var i)) ms) → T (all (λ m → markT Γ m (var i)) ms)
    go []             p = tt
    go (minv ∷ ms)    p = ∧-I (fst (T∧ {SO.mark Γ minv (var i)} p)) (go ms (snd (T∧ {SO.mark Γ minv (var i)} p)))
    go (mps ∷ ms)     p = ∧-I (fst (T∧ {SO.mark Γ mps (var i)} p)) (go ms (snd (T∧ {SO.mark Γ mps (var i)} p)))
    go (mgrpd k ∷ ms) p = ∧-I (∧-I {SO.mark Γ (mgrpd k) (var i)} (fst (T∧ {SO.mark Γ (mgrpd k) (var i)} p)) tt)
                              (go ms (snd (T∧ {SO.mark Γ (mgrpd k) (var i)} p)))
    go (mtrunc k ∷ ms) p = ∧-I (fst (T∧ {SO.mark Γ (mtrunc k) (var i)} p)) (go ms (snd (T∧ {SO.mark Γ (mtrunc k) (var i)} p)))
    go (mmix g ∷ ms)   p = ∧-I (fst (T∧ {SO.mark Γ (mmix g) (var i)} p)) (go ms (snd (T∧ {SO.mark Γ (mmix g) (var i)} p)))

module _ (closed : Closed) where
  markSubT : RST.MarkSub
  markSubT {m = minv}     sd d p = SO.markSub closed {m = minv} (Emb.sub sd) (Emb.tm d) p
  markSubT {m = mps}      sd d p = SO.markSub closed {m = mps} (Emb.sub sd) (Emb.tm d) p
  markSubT {m = mtrunc k} sd d p = SO.markSub closed {m = mtrunc k} (Emb.sub sd) (Emb.tm d) p
  markSubT {m = mmix g}   sd d p = SO.markSub closed {m = mmix g} (Emb.sub sd) (Emb.tm d) p
  markSubT {Γ} {Δ} {σ} {t} {m = mgrpd k} sd d p =
    ∧-I (SO.markSub closed {m = mgrpd k} (Emb.sub sd) (Emb.tm d) (∧-l {SO.mark Γ (mgrpd k) t} p))
        (head t (∧-l {SO.mark Γ (mgrpd k) t} p) (∧-r {SO.mark Γ (mgrpd k) t} p))
    where
      head : ∀ t → T (SO.mark Γ (mgrpd k) t) → T (not (isSubOcc t)) → T (not (isSubOcc (t [ σ ]tm)))
      head (var i)        g _ = var-ok k i sd (∨-case {anyM (grpdLe k) (marksAt Γ i)} g (λ x → x) (λ ()))
      head (bvar _ _)     _ n = tt
      head (coh _ _ _)    _ n = tt
      head (cst _)        _ n = tt
      head (bnd b y Tel ts) _ n = n

  markRenT : RRT.MarkRen
  markRenT {m = minv}     r d p = SO.markRen closed {m = minv} (Emb.ren r) (Emb.tm d) p
  markRenT {m = mps}      r d p = SO.markRen closed {m = mps} (Emb.ren r) (Emb.tm d) p
  markRenT {m = mtrunc k} r d p = SO.markRen closed {m = mtrunc k} (Emb.ren r) (Emb.tm d) p
  markRenT {m = mmix g}   r d p = SO.markRen closed {m = mmix g} (Emb.ren r) (Emb.tm d) p
  markRenT {Γ} {Γ′} {ρ} {t} {m = mgrpd k} r d p =
    ∧-I (SO.markRen closed {m = mgrpd k} (Emb.ren r) (Emb.tm d) (∧-l {SO.mark Γ (mgrpd k) t} p))
        (head t (∧-r {SO.mark Γ (mgrpd k) t} p) d)
    where
      head : ∀ t {A} → T (not (isSubOcc t)) → Γ KernelT.⊢tm t ∶ A → T (not (isSubOcc (t [ ρ ]tm)))
      head (var i) _ (KernelT.var-wf _ eq) with RRT._⊢ren_∶_.look r i eq
      ... | j , e , _ rewrite e = tt
      head (bvar _ _)       n _ = tt
      head (coh _ _ _)      n _ = tt
      head (cst _)          n _ = tt
      head (bnd b y Tel ts) n _ = n

  -- substitution for KernelT (CaTTExp.Binder.Subst): Γ ⊢ t ∶ A and
  -- Δ ⊢ σ ∶ Γ give Δ ⊢ t[σ] ∶ A[σ]
  tm[]T : ∀ {Γ Δ t A σ} → Γ KernelT.⊢tm t ∶ A → Δ KernelT.⊢sub σ ∶ Γ →
          Δ KernelT.⊢tm t [ σ ]tm ∶ A [ σ ]ty
  tm[]T = RST.tm[] closed SO.subLaws
            (λ {Γ} {Γ′} {ρ} {t} {A} {m} → markRenT {Γ} {Γ′} {ρ} {t} {A} {m})
            (λ {Γ} {Δ} {σ} {t} {A} {m} → markSubT {Γ} {Δ} {σ} {t} {A} {m}) markVarT
