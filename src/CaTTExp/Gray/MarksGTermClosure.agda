------------------------------------------------------------------------
-- Closure of the repaired evidence layer under substitution, over the
-- variable-form kernel (ledger S21 (c), S72; notes/marking-alternatives.md
-- §12). This is CaTTExp.Gray.MarksTermClosure (over the full-support
-- Gray.Marks) ported to MarksG; there is no fuel.
--
-- A context of the repaired layer carries, besides its variable marks,
-- a staged certificate: a list of (term, evidence) pairs, newest first.
-- `AdmitS` admits each term as an inv term mark when it is well typed
-- (kernel typing) and its evidence checks over the term marks admitted
-- by the stages below it. (Gray.MarksGEvSubst.Admitted is the
-- one-stage case without the typing check.)
--
-- Theorem `closure-resp`: let σ : Δ → Γ be a well-typed substitution,
-- Γ with marks ms and certificate cert, Δ with marks ms′ and a base
-- certificate evs, such that
--   * the image of every inv-marked variable is judged inv over Δ with
--     the term marks of evs,
--   * the image of every ps-marked variable is judged ps over Δ with
--     the term marks of evs (ps is declared, never certified),
--   * grpd-marked objects go to grpd-marked variables.
-- Then σ respects all marks (`RespM`) from Γ with the term marks of
-- cert to Δ with the term marks of the certificate
--   mapC cert ++ evs   (cert substituted termwise, on top of evs).
-- So every judgment and every evidence check of the source is carried
-- to the target (`closure-judge`, `closure-ev`), and the target is
-- again a context of the repaired layer, so the result iterates.
--
-- Scope: the empty signature, generic in cc (the kernel is cc = ccV).
-- Instances are in Gray.MarksGSatExamples.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature
open import CaTTExp.Pure using (∅; ⟪_⟫)

module CaTTExp.Gray.MarksGTermClosure
  (cc : Signature.Ctx ∅ → Signature.Ty ∅ → List (List Nat) → List (List Nat) → Bool)
  where

open Signature ∅
import CaTTExp.Gray.SupportG ∅ cc as SG
open SG using (cohG; opCaseC; topT; homs; cells; objs)
open import CaTTExp.Gray.MarksG ∅ cc
open import CaTTExp.Gray.MarksGTermJudge ∅ cc
open import CaTTExp.Gray.MarksGSaturation cc using (Ev; checkEvT; wt)
open import CaTTExp.Gray.MarksGSubst ∅ cc SG.sideG
  using (_⇒B_; IP≤; Pw; []; _∷_; FR; grayInv-mono; grayPs-mono)
open import CaTTExp.Gray.MarksGTermSubst ∅ cc SG.sideG
  using (RespM; r-inv; r-ps; r-tinv; r-tps; r-grpd; judgeM-[]; hasTM-inv; sub-notObj; tm-notObj)
open import CaTTExp.Gray.MarksGEvSubst cc
  using (evSub; checkEvT-[]; wt-sound; wt-[]; substL; closed)
open import CaTTExp.TypingWith ∅ SG.sideG
open import CaTTExp.Completeness ∅ SG.sideG (λ ()) (λ ()) using (==Tm-refl)

------------------------------------------------------------------------
-- Boolean helpers.

private
  ∨-m : ∀ {a b c d} → a ⇒B c → b ⇒B d → (a ∨ b) ⇒B (c ∨ d)
  ∨-m {true}  {c = true}  f g p = tt
  ∨-m {true}  {c = false} f g p = ⊥-elim (f tt)
  ∨-m {false} {c = true}  f g p = tt
  ∨-m {false} {c = false} f g p = g p

  ∧-m : ∀ {a b c d} → a ⇒B c → b ⇒B d → (a ∧ b) ⇒B (c ∧ d)
  ∧-m {true} {c = true}  f g p = g p
  ∧-m {true} {c = false} f g p = ⊥-elim (f tt)
  ∧-m {false} f g ()

  ∨-l : ∀ {a b} → T a → T (a ∨ b)
  ∨-l {true} _ = tt

  ∨-r : ∀ {a b} → T b → T (a ∨ b)
  ∨-r {true}  _ = tt
  ∨-r {false} p = p

  ∨-case : ∀ {a b} {C : Set} → T (a ∨ b) → (T a → C) → (T b → C) → C
  ∨-case {true}  p f g = f tt
  ∨-case {false} p f g = g p

  ∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-intro {true} _ q = q

  id⇒ : ∀ {a} → a ⇒B a
  id⇒ p = p

  pw-snoc : ∀ {xs ys x y} → Pw IP≤ xs ys → IP≤ x y → Pw IP≤ (xs ++ (x ∷ [])) (ys ++ (y ∷ []))
  pw-snoc []       q = q ∷ []
  pw-snoc (r ∷ rs) q = r ∷ pw-snoc rs q

------------------------------------------------------------------------
-- The judgment is monotone in the term marks.

_⊆TM_ : TMarks → TMarks → Set
tm ⊆TM tm′ = (∀ u → T (hasTM isInvM tm u) → T (hasTM isInvM tm′ u))
           × (∀ u → T (hasTM isPsM tm u) → T (hasTM isPsM tm′ u))

private
  nth-m : ∀ w {xs ys} → Pw IP≤ xs ys → IP≤ (nthIP w xs) (nthIP w ys)
  nth-m w       []       = (λ p → p) , (λ p → p)
  nth-m zero    (r ∷ _)  = r
  nth-m (suc w) (_ ∷ p)  = nth-m w p

  all-same : ∀ {A : Set} {p q : A → Bool} (xs : List A) →
             (∀ x → p x ⇒B q x) → all p xs ⇒B all q xs
  all-same []       f _ = tt
  all-same (x ∷ xs) f   = ∧-m (f x) (all-same xs f)

  -- the factors over the same marks and terms, with stronger judgments
  facOf-same : ∀ ms cs ts os gs {xs ys} → Pw IP≤ xs ys →
               Pw FR (facOf ms cs xs ts os gs) (facOf ms cs ys ts os gs)
  facOf-same ms cs ts []       gs       p = []
  facOf-same ms cs ts (o ∷ os) []       p = []
  facOf-same ms cs ts (o ∷ os) (w ∷ gs) p =
    (refl , nth-m w p , (λ h q → q)) ∷ facOf-same ms cs ts os gs p

  invC-same : ∀ ms Θ A t u ts {cs cs′} → Pw IP≤ cs cs′ → invC ms Θ A t u cs ts ⇒B invC ms Θ A t u cs′ ts
  invC-same ms Θ A t u ts p =
    ∨-m {cohG Θ A t u} {_} {cohG Θ A t u} id⇒
      (∧-m {opCaseC Θ A t u} {_} {opCaseC Θ A t u} id⇒
        (all-same (topT (homs Θ)) (λ gs → grayInv-mono (facOf-same ms (cells Θ) ts (tailN (objs Θ)) gs p))))

  psC-same : ∀ ms Θ A t u ts {cs cs′} → Pw IP≤ cs cs′ → psC ms Θ A t u cs ts ⇒B psC ms Θ A t u cs′ ts
  psC-same ms Θ A t u ts p =
    ∧-m {opCaseC Θ A t u} {_} {opCaseC Θ A t u} id⇒
      (all-same (topT (homs Θ)) (λ gs → grayPs-mono (facOf-same ms (cells Θ) ts (tailN (objs Θ)) gs p)))

module _ {tm tm′ : TMarks} (h : tm ⊆TM tm′) where
  mutual
    judgeM-mono : ∀ ms Γ t → IP≤ (judgeM ms tm Γ t) (judgeM ms tm′ Γ t)
    judgeM-mono ms Γ (var x) = i⇒ , p⇒
      where
      i⇒ = ∨-m (fst h (var x)) (id⇒ {hasMark isInvM ms x ∨ objRule ms (lookup Γ x)})
      p⇒ = ∨-m (snd h (var x)) (∨-m (id⇒ {hasMark isPsM ms x}) (∧-m i⇒ (id⇒ {hdAtLeast 1 (lookup Γ x)})))
    judgeM-mono ms Γ (cst ())
    judgeM-mono ms Γ (coh Θ ⋆ γ) = id⇒ , id⇒
    judgeM-mono ms Γ (coh Θ (arr A t u) γ) = i⇒ , p⇒
      where
      cm = judgeSubM-mono ms Γ γ
      ty′ = just (arr A t u [ γ ]ty)
      c = coh Θ (arr A t u) γ
      i⇒ = ∨-m (fst h c) (∨-m (invC-same ms Θ A t u (subTms γ) cm) (id⇒ {objRule ms ty′}))
      p⇒ = ∨-m (snd h c) (∧-m (id⇒ {hdAtLeast 1 ty′}) (∨-m (psC-same ms Θ A t u (subTms γ) cm) i⇒))

    judgeSubM-mono : ∀ ms Γ γ → Pw IP≤ (judgeSubM ms tm Γ γ) (judgeSubM ms tm′ Γ γ)
    judgeSubM-mono ms Γ ⟨⟩       = []
    judgeSubM-mono ms Γ (γ ,ₛ t) = pw-snoc (judgeSubM-mono ms Γ γ) (judgeM-mono ms Γ t)

RespM-mono : ∀ {ms tm ms′ tm₁ tm₂ Δ σ} → tm₁ ⊆TM tm₂ →
             RespM ms tm ms′ tm₁ Δ σ → RespM ms tm ms′ tm₂ Δ σ
RespM-mono {ms′ = ms′} {Δ = Δ} {σ} h r = record
  { r-inv  = λ x m → fst (judgeM-mono h ms′ Δ (lookupₛ σ x)) (r-inv r x m)
  ; r-ps   = λ x m → snd (judgeM-mono h ms′ Δ (lookupₛ σ x)) (r-ps r x m)
  ; r-tinv = λ u m → fst (judgeM-mono h ms′ Δ (u [ σ ]tm)) (r-tinv r u m)
  ; r-tps  = λ u m → snd (judgeM-mono h ms′ Δ (u [ σ ]tm)) (r-tps r u m)
  ; r-grpd = r-grpd r }

------------------------------------------------------------------------
-- Staged certificates.

AdmitS : Marks → Ctx → List (Tm × Ev) → TMarks
AdmitS ms Γ []             = []
AdmitS ms Γ ((u , e) ∷ cs) =
  if wt Γ u ∧ checkEvT ms (AdmitS ms Γ cs) Γ u e
  then (u , minv) ∷ AdmitS ms Γ cs
  else AdmitS ms Γ cs

mapC : List (Tm × Ev) → Sub → List (Tm × Ev)
mapC []             σ = []
mapC ((u , e) ∷ cs) σ = (u [ σ ]tm , evSub e σ) ∷ mapC cs σ

private
  if-elim : ∀ {A : Set} (P : A → Set) b (x y : A) → (T b → P x) → ((T b → ⊥) → P y) → P (if b then x else y)
  if-elim P true  x y f g = f tt
  if-elim P false x y f g = g (λ ())

  ⊆-refl : ∀ {tm} → tm ⊆TM tm
  ⊆-refl = (λ u p → p) , (λ u p → p)

  ⊆-cons : ∀ {tm} a → tm ⊆TM (a ∷ tm)
  ⊆-cons {tm} (v , m) = (λ u p → ∨-r {(v ==Tm u) ∧ isInvM m} p) , (λ u p → ∨-r {(v ==Tm u) ∧ isPsM m} p)

  -- the admitted term marks only grow along the stages
  ⊆-step : ∀ ms Γ c cs → AdmitS ms Γ cs ⊆TM AdmitS ms Γ (c ∷ cs)
  ⊆-step ms Γ (u , e) cs =
    if-elim (λ X → AdmitS ms Γ cs ⊆TM X) (wt Γ u ∧ checkEvT ms (AdmitS ms Γ cs) Γ u e) _ _
      (λ _ → ⊆-cons {AdmitS ms Γ cs} (u , minv)) (λ _ → ⊆-refl {AdmitS ms Γ cs})

  -- AdmitS marks only inv
  noPs : ∀ ms Γ cs u → T (hasTM isPsM (AdmitS ms Γ cs) u) → ⊥
  noPs ms Γ []             u ()
  noPs ms Γ ((v , e) ∷ cs) u p =
    if-elim (λ X → T (hasTM isPsM X u) → ⊥) (wt Γ v ∧ checkEvT ms (AdmitS ms Γ cs) Γ v e) _ _
      (λ _ q → ∨-case {(v ==Tm u) ∧ false} q (λ r → ∧-false (v ==Tm u) r) (noPs ms Γ cs u))
      (λ _ → noPs ms Γ cs u) p
    where
    ∧-false : ∀ b → T (b ∧ false) → ⊥
    ∧-false true  ()
    ∧-false false ()

  ∧-fst′ : ∀ {a b} → T (a ∧ b) → T a
  ∧-fst′ {true} _ = tt

  ∧-snd′ : ∀ {a b} → T (a ∧ b) → T b
  ∧-snd′ {true} q = q


------------------------------------------------------------------------
-- The hypotheses on σ, relative to the base certificate of Δ.

record EvSubS (ms ms′ : Marks) (Δ : Ctx) (σ : Sub) (evs : List (Tm × Ev)) : Set where
  field
    s-inv  : ∀ x → T (hasMark isInvM ms x) →
             T (jinv (judgeM ms′ (AdmitS ms′ Δ evs) Δ (lookupₛ σ x)))
    s-ps   : ∀ x → T (hasMark isPsM ms x) →
             T (jps (judgeM ms′ (AdmitS ms′ Δ evs) Δ (lookupₛ σ x)))
    s-grpd : ∀ C h → T (hasMark (grpdLe h) ms C) →
             Σ Nat (λ D → (lookupₛ σ C ≡ var D) × T (hasMark (grpdLe h) ms′ D))
open EvSubS

module _ {ms ms′ Γ Δ σ evs} (sd : Δ ⊢sub σ ∶ Γ) (hs : EvSubS ms ms′ Δ σ evs) where

  private
    TMs : List (Tm × Ev) → TMarks
    TMs c = AdmitS ms Γ c
    TMt : List (Tm × Ev) → TMarks
    TMt c = AdmitS ms′ Δ (mapC c σ ++ evs)

  closure-resp : ∀ cert → RespM ms (TMs cert) ms′ (TMt cert) Δ σ
  closure-resp [] = record
    { r-inv  = s-inv hs
    ; r-ps   = s-ps hs
    ; r-tinv = λ u ()
    ; r-tps  = λ u ()
    ; r-grpd = s-grpd hs }
  closure-resp ((u , e) ∷ cs) =
    if-elim (λ X → RespM ms X ms′ (TMt ((u , e) ∷ cs)) Δ σ) srcB _ _ yes no
    where
    r′ : RespM ms (TMs cs) ms′ (TMt cs) Δ σ
    r′ = closure-resp cs
    srcB tgtB : Bool
    srcB = wt Γ u ∧ checkEvT ms (TMs cs) Γ u e
    tgtB = wt Δ (u [ σ ]tm) ∧ checkEvT ms′ (TMt cs) Δ (u [ σ ]tm) (evSub e σ)
    step : TMt cs ⊆TM TMt ((u , e) ∷ cs)
    step = ⊆-step ms′ Δ (u [ σ ]tm , evSub e σ) (mapC cs σ ++ evs)
    no : (T srcB → ⊥) → RespM ms (TMs cs) ms′ (TMt ((u , e) ∷ cs)) Δ σ
    no _ = RespM-mono step r′
    yes : T srcB → RespM ms ((u , minv) ∷ TMs cs) ms′ (TMt ((u , e) ∷ cs)) Δ σ
    yes sb = record
      { r-inv  = r-inv rm
      ; r-ps   = r-ps rm
      ; r-tinv = tinv
      ; r-tps  = λ v p → ⊥-elim (∨-case {(u ==Tm v) ∧ false} p (∧-false (u ==Tm v)) (λ q → noPs ms Γ cs v q))
      ; r-grpd = r-grpd rm }
      where
      ∧-false : ∀ b → T (b ∧ false) → ⊥
      ∧-false true  ()
      ∧-false false ()
      rm : RespM ms (TMs cs) ms′ (TMt ((u , e) ∷ cs)) Δ σ
      rm = RespM-mono step r′
      du : Σ Ty (Γ ⊢tm u ∶_)
      du = wt-sound Γ u (∧-fst′ sb)
      tb : T tgtB
      tb = ∧-intro (wt-[] sd u (∧-fst′ sb))
                   (checkEvT-[] sd r′ e (snd du) (∧-snd′ {wt Γ u} sb))
      -- the image of u is admitted at this stage of the target
      img : T (hasTM isInvM (TMt ((u , e) ∷ cs)) (u [ σ ]tm))
      img = if-elim (λ X → T (hasTM isInvM X (u [ σ ]tm))) tgtB _ _
              (λ _ → ∨-l {((u [ σ ]tm) ==Tm (u [ σ ]tm)) ∧ true} (∧-intro (==Tm-refl (u [ σ ]tm)) tt))
              (λ nb → ⊥-elim (nb tb))
      tinv : ∀ v → T (hasTM isInvM ((u , minv) ∷ TMs cs) v) →
             T (jinv (judgeM ms′ (TMt ((u , e) ∷ cs)) Δ (v [ σ ]tm)))
      tinv v p = ∨-case {(u ==Tm v) ∧ true} p
        (λ q → subst (λ w → T (jinv (judgeM ms′ (TMt ((u , e) ∷ cs)) Δ (w [ σ ]tm))))
                 (==Tm-sound u v (∧-fst′ q))
                 (hasTM-inv ms′ (TMt ((u , e) ∷ cs)) Δ (u [ σ ]tm) img
                   (λ Θ γ eq → tm-notObj (substL (snd du) sd) eq)))
        (λ q → r-tinv rm v q)

  -- Every judgment and every evidence check of the source carries over.
  closure-judge : ∀ cert {t A} → Γ ⊢tm t ∶ A →
                  IP≤ (judgeM ms (TMs cert) Γ t) (judgeM ms′ (TMt cert) Δ (t [ σ ]tm))
  closure-judge cert d = judgeM-[] closed d sd (closure-resp cert)

  closure-ev : ∀ cert {t A} e → Γ ⊢tm t ∶ A → T (checkEvT ms (TMs cert) Γ t e) →
               T (checkEvT ms′ (TMt cert) Δ (t [ σ ]tm) (evSub e σ))
  closure-ev cert e d = checkEvT-[] sd (closure-resp cert) e d

-- The image of an inv-marked variable can be certified by the base
-- certificate: an admitted term is judged inv.
admitted-inv : ∀ {Δ σ Γ} → Δ ⊢sub σ ∶ Γ → ∀ ms′ evs x →
               T (hasTM isInvM (AdmitS ms′ Δ evs) (lookupₛ σ x)) →
               T (jinv (judgeM ms′ (AdmitS ms′ Δ evs) Δ (lookupₛ σ x)))
admitted-inv {Δ} {σ} sd ms′ evs x h = hasTM-inv ms′ (AdmitS ms′ Δ evs) Δ (lookupₛ σ x) h (sub-notObj sd x)

