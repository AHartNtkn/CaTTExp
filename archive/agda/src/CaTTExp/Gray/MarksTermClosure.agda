------------------------------------------------------------------------
-- Closure of the repaired evidence layer under substitution (ledger
-- S21 (c); notes/marking-alternatives.md §12).
--
-- A context of the repaired layer carries, besides its variable marks,
-- a staged certificate: a list of (term, evidence) pairs, newest first.
-- `AdmitS` admits each term as an inv term mark when it is well typed
-- and its evidence checks over the term marks admitted by the stages
-- below it. (Gray.MarksTerm.Admitted is the one-stage case without the
-- typing check.)
--
-- Theorem `closure-resp`: let σ : Δ → Γ be a well-typed substitution,
-- Γ with marks ms and certificate cert, Δ with marks ms′ and a base
-- certificate evs, such that
--   * the image of every inv-marked variable is judged inv over Δ with
--     the term marks of evs (for instance because evs admits it,
--     `admitted-inv`, or because Δ marks it),
--   * the image of every ps-marked variable is judged ps over Δ with
--     the term marks of evs (ps is declared, never certified),
--   * grpd-marked objects go to grpd-marked variables.
-- Then σ respects all marks (`RespM N`) from Γ with the term marks of
-- cert to Δ with the term marks of the certificate
--   mapC cert ++ evs   (cert substituted termwise, on top of evs).
-- So by Gray.MarksTermSubst.judgeM-[] and Gray.MarksEvSubst.checkEvT-[]
-- every judgment and every evidence check of the source is carried to
-- the target (`closure-judge`, `closure-ev`), and the target is again a
-- context of the repaired layer, so the result iterates.
--
-- Scope: pure two-tier L (the empty signature), like Gray.MarksTerm.
------------------------------------------------------------------------
module CaTTExp.Gray.MarksTermClosure where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Pure
open import CaTTExp.Gray.Marks ∅
open import CaTTExp.Gray.MarksTermJudge
open import CaTTExp.Gray.MarksSaturation using (Ev; checkEvT; wt)
open import CaTTExp.Gray.MarksSubst ∅
  using (_⇒B_; IP≤; Pw; []; _∷_; invC-mono; psC-mono)
open import CaTTExp.Gray.MarksTermSubst
  using (RespM; judgeM-[]; hasTM-inv; sub-notObj)
open import CaTTExp.Gray.MarksEvSubst
  using (evSub; checkEvT-[]; wt-sound; wt-[])
open import CaTTExp.Completeness ∅ graySide (λ ()) (λ ()) using (==Tm-refl)
open RespM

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

module _ {tm tm′ : TMarks} (h : tm ⊆TM tm′) where
  mutual
    judgeM-mono : ∀ n ms Γ t → IP≤ (judgeM n ms tm Γ t) (judgeM n ms tm′ Γ t)
    judgeM-mono n ms Γ (var x) = i⇒ , p⇒ , starM-mono n ms Γ (lookup Γ x) p⇒
      where
      i⇒ = ∨-m (fst h (var x)) (id⇒ {hasMark isInvM ms x ∨ objRule ms (lookup Γ x)})
      p⇒ = ∨-m (snd h (var x)) (∨-m (id⇒ {hasMark isPsM ms x}) (∧-m i⇒ (id⇒ {hdAtLeast 1 (lookup Γ x)})))
    judgeM-mono n ms Γ (cst ())
    judgeM-mono n ms Γ (coh Θ ⋆ γ) = id⇒ , id⇒ , id⇒
    judgeM-mono n ms Γ (coh Θ (arr A t u) γ) = i⇒ , p⇒ , starM-mono n ms Γ ty′ p⇒
      where
      cm = judgeSubM-mono n ms Γ γ
      ty′ = just (arr A t u [ γ ]ty)
      c = coh Θ (arr A t u) γ
      i⇒ = ∨-m (fst h c) (∨-m (invC-mono Θ A t u cm) (id⇒ {objRule ms ty′}))
      p⇒ = ∨-m (snd h c) (∨-m (psC-mono Θ A t u cm) (∧-m i⇒ (id⇒ {hdAtLeast 1 ty′})))

    judgeSubM-mono : ∀ n ms Γ γ → Pw IP≤ (judgeSubM n ms tm Γ γ) (judgeSubM n ms tm′ Γ γ)
    judgeSubM-mono n ms Γ ⟨⟩       = []
    judgeSubM-mono n ms Γ (γ ,ₛ t) = pw-snoc (judgeSubM-mono n ms Γ γ) (judgeM-mono n ms Γ t)

    starM-mono : ∀ n ms Γ m {p p′} → p ⇒B p′ → starM n ms tm Γ m p ⇒B starM n ms tm′ Γ m p′
    starM-mono n ms Γ nothing  pp ()
    starM-mono n ms Γ (just A) pp = ∨-m id⇒ (∧-m pp (∨-m id⇒ (bdStarM-mono n ms Γ A)))

    bdStarM-mono : ∀ n ms Γ A → bdStarM n ms tm Γ A ⇒B bdStarM n ms tm′ Γ A
    bdStarM-mono zero    ms Γ A ()
    bdStarM-mono (suc n) ms Γ ⋆ ()
    bdStarM-mono (suc n) ms Γ (arr A s u) =
      ∧-m (snd (snd (judgeM-mono n ms Γ s))) (snd (snd (judgeM-mono n ms Γ u)))

RespM-mono : ∀ {N ms tm ms′ tm₁ tm₂ Δ σ} → tm₁ ⊆TM tm₂ →
             RespM N ms tm ms′ tm₁ Δ σ → RespM N ms tm ms′ tm₂ Δ σ
RespM-mono {N} {ms′ = ms′} {Δ = Δ} {σ} h r = record
  { r-inv  = λ k x m → fst (judgeM-mono h (k + N) ms′ Δ (lookupₛ σ x)) (r-inv r k x m)
  ; r-ps   = λ k x m → fst (snd (judgeM-mono h (k + N) ms′ Δ (lookupₛ σ x))) (r-ps r k x m)
  ; r-tinv = λ k u m → fst (judgeM-mono h (k + N) ms′ Δ (u [ σ ]tm)) (r-tinv r k u m)
  ; r-tps  = λ k u m → fst (snd (judgeM-mono h (k + N) ms′ Δ (u [ σ ]tm))) (r-tps r k u m)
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

  -- a well-typed term is never an object-typed coh
  tm-notObj : ∀ {Δ t A Θ γ} → Δ ⊢tm t ∶ A → t ≡ coh Θ ⋆ γ → ⊥
  tm-notObj (var-wf _ _) ()
  tm-notObj (coh-wf _ _ _ _ _) ()
  tm-notObj (cst-wf _ _) ()

------------------------------------------------------------------------
-- The hypotheses on σ, relative to the base certificate of Δ.

record EvSubS (N : Nat) (ms ms′ : Marks) (Δ : Ctx) (σ : Sub) (evs : List (Tm × Ev)) : Set where
  field
    s-inv  : ∀ k x → T (hasMark isInvM ms x) →
             T (jinv (judgeM (k + N) ms′ (AdmitS ms′ Δ evs) Δ (lookupₛ σ x)))
    s-ps   : ∀ k x → T (hasMark isPsM ms x) →
             T (jps (judgeM (k + N) ms′ (AdmitS ms′ Δ evs) Δ (lookupₛ σ x)))
    s-grpd : ∀ C h → T (hasMark (grpdLe h) ms C) →
             Σ Nat (λ D → (lookupₛ σ C ≡ var D) × T (hasMark (grpdLe h) ms′ D))
open EvSubS

module _ {N ms ms′ Γ Δ σ evs} (sd : Δ ⊢sub σ ∶ Γ) (hs : EvSubS N ms ms′ Δ σ evs) where

  private
    TMs : List (Tm × Ev) → TMarks
    TMs c = AdmitS ms Γ c
    TMt : List (Tm × Ev) → TMarks
    TMt c = AdmitS ms′ Δ (mapC c σ ++ evs)

  closure-resp : ∀ cert → RespM N ms (TMs cert) ms′ (TMt cert) Δ σ
  closure-resp [] = record
    { r-inv  = s-inv hs
    ; r-ps   = s-ps hs
    ; r-tinv = λ k u ()
    ; r-tps  = λ k u ()
    ; r-grpd = s-grpd hs }
  closure-resp ((u , e) ∷ cs) =
    if-elim (λ X → RespM N ms X ms′ (TMt ((u , e) ∷ cs)) Δ σ) srcB _ _ yes no
    where
    r′ : RespM N ms (TMs cs) ms′ (TMt cs) Δ σ
    r′ = closure-resp cs
    srcB tgtB : Bool
    srcB = wt Γ u ∧ checkEvT ms (TMs cs) Γ u e
    tgtB = wt Δ (u [ σ ]tm) ∧ checkEvT ms′ (TMt cs) Δ (u [ σ ]tm) (evSub e σ)
    step : TMt cs ⊆TM TMt ((u , e) ∷ cs)
    step = ⊆-step ms′ Δ (u [ σ ]tm , evSub e σ) (mapC cs σ ++ evs)
    no : (T srcB → ⊥) → RespM N ms (TMs cs) ms′ (TMt ((u , e) ∷ cs)) Δ σ
    no _ = RespM-mono step r′
    yes : T srcB → RespM N ms ((u , minv) ∷ TMs cs) ms′ (TMt ((u , e) ∷ cs)) Δ σ
    yes sb = record
      { r-inv  = r-inv rm
      ; r-ps   = r-ps rm
      ; r-tinv = tinv
      ; r-tps  = λ k v p → ⊥-elim (∨-case {(u ==Tm v) ∧ false} p (∧-false (u ==Tm v)) (λ q → noPs ms Γ cs v q))
      ; r-grpd = r-grpd rm }
      where
      ∧-false : ∀ b → T (b ∧ false) → ⊥
      ∧-false true  ()
      ∧-false false ()
      rm : RespM N ms (TMs cs) ms′ (TMt ((u , e) ∷ cs)) Δ σ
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
      tinv : ∀ k v → T (hasTM isInvM ((u , minv) ∷ TMs cs) v) →
             T (jinv (judgeM (k + N) ms′ (TMt ((u , e) ∷ cs)) Δ (v [ σ ]tm)))
      tinv k v p = ∨-case {(u ==Tm v) ∧ true} p
        (λ q → subst (λ w → T (jinv (judgeM (k + N) ms′ (TMt ((u , e) ∷ cs)) Δ (w [ σ ]tm))))
                 (==Tm-sound u v (∧-fst′ q))
                 (hasTM-inv (k + N) ms′ (TMt ((u , e) ∷ cs)) Δ (u [ σ ]tm) img
                   (λ Θ γ eq → tm-notObj (substL (snd du) sd) eq)))
        (λ q → r-tinv rm k v q)

  -- Every judgment and every evidence check of the source carries over.
  closure-judge : ∀ cert {t A} k → Γ ⊢tm t ∶ A →
                  IP≤ (judgeM k ms (TMs cert) Γ t) (judgeM (k + N) ms′ (TMt cert) Δ (t [ σ ]tm))
  closure-judge cert k d = judgeM-[] k d sd (closure-resp cert)

  closure-ev : ∀ cert {t A} e → Γ ⊢tm t ∶ A → T (checkEvT ms (TMs cert) Γ t e) →
               T (checkEvT ms′ (TMt cert) Δ (t [ σ ]tm) (evSub e σ))
  closure-ev cert e d = checkEvT-[] sd (closure-resp cert) e d

-- The image of an inv-marked variable can be certified by the base
-- certificate: an admitted term is judged inv at every fuel.
admitted-inv : ∀ {Δ σ Γ} → Δ ⊢sub σ ∶ Γ → ∀ n ms′ evs x →
               T (hasTM isInvM (AdmitS ms′ Δ evs) (lookupₛ σ x)) →
               T (jinv (judgeM n ms′ (AdmitS ms′ Δ evs) Δ (lookupₛ σ x)))
admitted-inv {Δ} {σ} sd n ms′ evs x h = hasTM-inv n ms′ (AdmitS ms′ Δ evs) Δ (lookupₛ σ x) h (sub-notObj sd x)

------------------------------------------------------------------------
-- Instance: the repaired Example 5 context (x certified by its inverse
-- data in a one-stage certificate, so that z′ is ps*) weakened into
-- Γ₅ ▸ ⋆. z′'s ps* over the target is obtained from the theorem, and
-- the target is again a repaired-layer context (its certificate is the
-- substituted one).

module Inst5 where
  open import CaTTExp.Gray.MarksSaturation using (invN; jud; v; module Ex5)
  open Ex5

  cert₅ : List (Tm × Ev)
  cert₅ = (x₅ , invN y₅ y₅ (v 6) (v 7) jud jud) ∷ []

  Δw : Ctx
  Δw = Γ₅ ▸ ⋆

  σw : Sub
  σw = ⟨⟩ ,ₛ v 0 ,ₛ v 1 ,ₛ v 2 ,ₛ v 3 ,ₛ v 4 ,ₛ v 5 ,ₛ v 6 ,ₛ v 7 ,ₛ v 8

  wΔ : Δw ⊢ctx
  wΔ = from-just (checkCtx Δw)
  dσ : Δw ⊢sub σw ∶ Γ₅
  dσ = from-just (checkSub Δw wΔ σw Γ₅)
  dz : Γ₅ ⊢tm v 8 ∶ arr X x₅ x₅
  dz = snd (from-just (infer Γ₅ (v 8)))

  private
    ∧-f : ∀ b → T (b ∧ false) → ⊥
    ∧-f true  ()
    ∧-f false ()

  hs : EvSubS 0 msΓ msΓ Δw σw []
  hs = record
    { s-inv  = λ { k 6 _ → tt ; k 7 _ → tt
                 ; k 0 () ; k 1 () ; k 2 () ; k 3 () ; k 4 () ; k 5 () ; k 8 ()
                 ; k (suc (suc (suc (suc (suc (suc (suc (suc (suc _))))))))) () }
    ; s-ps   = λ { k 8 _ → tt
                 ; k 0 () ; k 1 () ; k 2 () ; k 3 () ; k 4 () ; k 5 () ; k 6 () ; k 7 ()
                 ; k (suc (suc (suc (suc (suc (suc (suc (suc (suc _))))))))) () }
    ; s-grpd = λ C h p → ⊥-elim (∨-case {(6 ==ℕ C) ∧ false} p (∧-f (6 ==ℕ C))
                 λ q → ∨-case {(7 ==ℕ C) ∧ false} q (∧-f (7 ==ℕ C))
                 λ q′ → ∨-case {(8 ==ℕ C) ∧ false} q′ (∧-f (8 ==ℕ C)) λ ()) }

  -- source: z′ is ps* in the repaired context (evaluated) …
  src₅ : T (jpss (judgeM 3 msΓ (AdmitS msΓ Γ₅ cert₅) Γ₅ (v 8)))
  src₅ = tt
  -- … without the certificate it is not (evaluated) …
  _ : jpss (judgeM 3 msΓ [] Γ₅ (v 8)) ≡ false
  _ = refl
  -- … and over the target, by the theorem
  tgt₅ : T (jpss (judgeM 3 msΓ (AdmitS msΓ Δw (mapC cert₅ σw ++ [])) Δw (v 8)))
  tgt₅ = snd (snd (closure-judge dσ hs cert₅ 3 dz)) src₅

  -- A two-stage certificate: the stage (x, !) is admitted only because
  -- the stage below it certifies x by its inverse data.
  cert₂ : List (Tm × Ev)
  cert₂ = (x₅ , jud) ∷ cert₅

  _ : AdmitS msΓ Γ₅ ((x₅ , jud) ∷ []) ≡ []
  _ = refl
  _ : AdmitS msΓ Γ₅ cert₂ ≡ (x₅ , minv) ∷ (x₅ , minv) ∷ []
  _ = refl

  src₂ : T (jpss (judgeM 3 msΓ (AdmitS msΓ Γ₅ cert₂) Γ₅ (v 8)))
  src₂ = tt
  tgt₂ : T (jpss (judgeM 3 msΓ (AdmitS msΓ Δw (mapC cert₂ σw ++ [])) Δw (v 8)))
  tgt₂ = snd (snd (closure-judge dσ hs cert₂ 3 dz)) src₂
