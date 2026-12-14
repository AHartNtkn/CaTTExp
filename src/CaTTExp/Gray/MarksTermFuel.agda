------------------------------------------------------------------------
-- Fuel stability for the term-mark judgment (Gray.MarksTermJudge),
-- the analogue of Gray.MarksFuel.Stable for variable marks: for a
-- derivable Γ ⊢ t : A, judgeM n t ≡ judgeM (dim A) t for every
-- n ≥ dim A, and likewise for the judgments of a derivable substitution
-- above the dimension of its domain. Term marks are read without fuel,
-- so the proof is that of Gray.MarksFuel with one more disjunct. DimOK
-- is discharged for two-tier L by Gray.CohDim.
------------------------------------------------------------------------
module CaTTExp.Gray.MarksTermFuel where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Pure
open import CaTTExp.Gray.Marks ∅
open import CaTTExp.Gray.MarksTermJudge
open import CaTTExp.Gray.MarksSubst ∅ using (dim-[]; lookup-valid)
open import CaTTExp.Gray.MarksFuel ∅ using (DimOK; SigOK)
open import CaTTExp.Gray.Cover using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans)
import CaTTExp.Gray.CohDim ∅ as CD
import CaTTExp.Subst ∅ graySide as S

closed : S.Closed
closed = λ ()

sig : SigOK
sig {Γ} {()}

dimOK : DimOK
dimOK = CD.dimOK closed (λ {Γ} {k} → sig {Γ} {k})

private
  max-l : ∀ a b {n} → max a b ≤ n → a ≤ n
  max-l zero    b       _       = z≤n
  max-l (suc a) zero    l       = l
  max-l (suc a) (suc b) (s≤s l) = s≤s (max-l a b l)

  max-r : ∀ a b {n} → max a b ≤ n → b ≤ n
  max-r zero    b       l       = l
  max-r (suc a) zero    _       = z≤n
  max-r (suc a) (suc b) (s≤s l) = s≤s (max-r a b l)

module _ (ms : Marks) (tm : TMarks) where

  mutual
    stabM : ∀ {Γ t A} n → Γ ⊢tm t ∶ A → dim A ≤ n → judgeM n ms tm Γ t ≡ judgeM (suc n) ms tm Γ t
    stabM {Γ} {var x} n (var-wf w eq) le =
      cong (ip (jinv (judgeM n ms tm Γ (var x))) (jps (judgeM n ms tm Γ (var x))))
           (subst (λ m → starM n ms tm Γ m P ≡ starM (suc n) ms tm Γ m P) (sym eq)
                  (starM-stab n (lookup-valid w eq) le P))
      where P = jps (judgeM n ms tm Γ (var x))
    stabM {Γ} {cst ()} n (cst-wf w v) le
    stabM {Γ} {coh Δ (arr B t u) γ} n (coh-wf psΔ cw tyΔ ok sγ) le
      rewrite subM-stab n sγ (≤-trans (dimOK psΔ tyΔ ok) (subst (_≤ n) (dim-[] (arr B t u) γ) le)) =
      cong (ip (jinv (judgeM (suc n) ms tm Γ (coh Δ (arr B t u) γ))) (jps (judgeM (suc n) ms tm Γ (coh Δ (arr B t u) γ))))
           (starM-stab n (S.ty[] closed tyΔ sγ) le (jps (judgeM (suc n) ms tm Γ (coh Δ (arr B t u) γ))))

    subM-stab : ∀ {Γ γ Δ} n → Γ ⊢sub γ ∶ Δ → dimCtx Δ ≤ n → judgeSubM n ms tm Γ γ ≡ judgeSubM (suc n) ms tm Γ γ
    subM-stab n (⟨⟩-wf _) le = refl
    subM-stab n (,-wf {σ = γ} {A = C} sγ tw) le =
      cong₂ _++_ (subM-stab n sγ (max-r (dim C) _ le))
                 (cong (_∷ []) (stabM n tw (subst (_≤ n) (sym (dim-[] C γ)) (max-l (dim C) _ le))))

    starM-stab : ∀ {Γ A} n → Γ ⊢ty A → dim A ≤ n → ∀ p → starM n ms tm Γ (just A) p ≡ starM (suc n) ms tm Γ (just A) p
    starM-stab {A = A} n a le p = cong (λ b → (dim A ==ℕ 1) ∨ (p ∧ ((dim A ==ℕ 2) ∨ b))) (bdM-stab n a le)

    bdM-stab : ∀ {Γ A} n → Γ ⊢ty A → dim A ≤ n → bdStarM n ms tm Γ A ≡ bdStarM (suc n) ms tm Γ A
    bdM-stab zero    (⋆-wf _) le = refl
    bdM-stab (suc n) (⋆-wf _) le = refl
    bdM-stab (suc n) (arr-wf ds du) (s≤s le) =
      cong₂ (λ a b → jpss a ∧ jpss b) (stabM n ds le) (stabM n du le)

  private
    +-suc : ∀ a b → a + suc b ≡ suc (a + b)
    +-suc zero    b = refl
    +-suc (suc a) b = cong suc (+-suc a b)

    +-zero : ∀ a → a + zero ≡ a
    +-zero zero    = refl
    +-zero (suc a) = cong suc (+-zero a)

    m≤m+n : ∀ m n → m ≤ m + n
    m≤m+n zero    n = z≤n
    m≤m+n (suc m) n = s≤s (m≤m+n m n)

  -- Any fuel at least dim A gives the same judgments.
  fuel-stableM : ∀ {Γ t A} k → Γ ⊢tm t ∶ A → judgeM (dim A + k) ms tm Γ t ≡ judgeM (dim A) ms tm Γ t
  fuel-stableM {Γ} {t} {A} zero    d = cong (λ n → judgeM n ms tm Γ t) (+-zero (dim A))
  fuel-stableM {Γ} {t} {A} (suc k) d =
    trans (cong (λ n → judgeM n ms tm Γ t) (+-suc (dim A) k))
          (trans (sym (stabM (dim A + k) d (m≤m+n (dim A) k))) (fuel-stableM k d))

  -- The same for a substitution, above any bound on its domain's dimension.
  sub-fuel-stableM : ∀ {Γ γ Δ} n k → Γ ⊢sub γ ∶ Δ → dimCtx Δ ≤ n →
                     judgeSubM (n + k) ms tm Γ γ ≡ judgeSubM n ms tm Γ γ
  sub-fuel-stableM {Γ} {γ} n zero    sd le = cong (λ m → judgeSubM m ms tm Γ γ) (+-zero n)
  sub-fuel-stableM {Γ} {γ} n (suc k) sd le =
    trans (cong (λ m → judgeSubM m ms tm Γ γ) (+-suc n k))
          (trans (sym (subM-stab (n + k) sd (≤-trans le (m≤m+n n k)))) (sub-fuel-stableM n k sd le))
