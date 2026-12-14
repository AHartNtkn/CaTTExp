------------------------------------------------------------------------
-- Substitution for the term-mark judgment of CaTTExp.Gray.MarksTerm
-- (ledger S21 (c); notes/marking-alternatives.md §12).
--
-- 1. `judgeM-[]`: the substitution lemma of Gray.MarksSubst, extended
--    to term marks. A substitution σ respects the marks (`RespM`) when
--    every variable marked inv (ps) and every term marked inv (ps) in
--    the source is sent to a term judged inv (ps) in the target, at
--    every fuel ≥ N, and grpd-marked objects go to grpd-marked objects
--    as in Gray.MarksSubst. Then each component (inv, ps, ps*) of the
--    judgment of t at fuel k implies the same component for t[σ] at
--    fuel k + N.
--
-- 2. `admissible`: substitution with evidence. If σ supplies, for every
--    inv-marked variable x of the source, evidence e_x with
--    checkEv ms' Δ σ(x) e_x = true, then admitting those terms as term
--    marks over Δ (`Admitted`) carries every judgment of the source,
--    which has variable marks only, to the target. The inv evidence
--    imposes no fuel requirement; the shift N is constrained only by
--    the ps hypothesis: ps-marked variables still need their images
--    judged ps, since ps is declared, never certified (S21 (b)).
--    Scope: the empty signature, as in Gray.MarksTerm; the bounded
--    variant Gray.MarksBSubst is not extended.
--
-- 3. Example 5 of Gray.MarksSaturation as an instance of `admissible`:
--    the ps* of z over Δ is carried to z′ over Γ by the theorem, using
--    the invN evidence for x. The target ps* is not evaluated; the
--    hypotheses read only z′'s declared ps mark and x's evidence.
--
-- Not covered here: commuting the evidence forms themselves (can,
-- inv-intro, clock) with substitution, i.e. carrying a source
-- derivation `checkEv ms Γ t e = true` with e ≠ jud to the target.
-- The checker of Gray.MarksSaturation consults variable marks only;
-- that step needs the checker re-parameterised by term marks.
--
-- Fuel. As in Gray.MarksSubst, the statement carries a fuel shift N;
-- that fuel = dimension is enough for derivable terms is argued, not
-- proved (Gray.MarksSubst header).
------------------------------------------------------------------------
module CaTTExp.Gray.MarksTermSubst where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Pure
open import CaTTExp.Gray.Marks ∅
open import CaTTExp.Gray.MarksTerm
open import CaTTExp.Gray.MarksSaturation using (Ev; checkEv; invN; jud; v; module Ex5)
open import CaTTExp.Gray.MarksSubst ∅
  using (_⇒B_; IP≤; Pw; []; _∷_; invC-mono; psC-mono; dim-[]; endsTy-[]; lookup-valid)
open import CaTTExp.Subst ∅ graySide
open import CaTTExp.Completeness ∅ graySide (λ ()) (λ ()) using (==Tm-refl)

closed : Closed
closed = λ ()

------------------------------------------------------------------------
-- Boolean helpers.

private
  ∨-mono : ∀ {a b c d} → a ⇒B c → b ⇒B d → (a ∨ b) ⇒B (c ∨ d)
  ∨-mono {true}  {c = true}  f g p = tt
  ∨-mono {true}  {c = false} f g p = ⊥-elim (f tt)
  ∨-mono {false} {c = true}  f g p = tt
  ∨-mono {false} {c = false} f g p = g p

  ∧-mono : ∀ {a b c d} → a ⇒B c → b ⇒B d → (a ∧ b) ⇒B (c ∧ d)
  ∧-mono {true} {c = true}  f g p = g p
  ∧-mono {true} {c = false} f g p = ⊥-elim (f tt)
  ∧-mono {false} f g ()

  ∨-l : ∀ {a b} → T a → T (a ∨ b)
  ∨-l {true} _ = tt

  ∨-r : ∀ {a b} → T b → T (a ∨ b)
  ∨-r {true}  _ = tt
  ∨-r {false} p = p

  ∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-intro {true} _ q = q

  ∨-case : ∀ {a b} {C : Set} → T (a ∨ b) → (T a → C) → (T b → C) → C
  ∨-case {true}  p f g = f tt
  ∨-case {false} p f g = g p

  pw-++ : ∀ {A R} {xs ys xs' ys' : List A} → Pw R xs ys → Pw R xs' ys' → Pw R (xs ++ xs') (ys ++ ys')
  pw-++ []      q = q
  pw-++ (r ∷ p) q = r ∷ pw-++ p q

  hd-[] : ∀ A σ → hdAtLeast 1 (just A) ⇒B hdAtLeast 1 (just (A [ σ ]ty))
  hd-[] A σ p rewrite dim-[] A σ = p

------------------------------------------------------------------------
-- Facts about judgeM.

judgeM-star : ∀ n ms tm Γ t → jpss (judgeM n ms tm Γ t) ≡ starM n ms tm Γ (typeOf Γ t) (jps (judgeM n ms tm Γ t))
judgeM-star n ms tm Γ (var x)               = refl
judgeM-star n ms tm Γ (cst ())
judgeM-star n ms tm Γ (coh Θ ⋆ γ)           = refl
judgeM-star n ms tm Γ (coh Θ (arr A t u) γ) = refl

inv-objM : ∀ n ms tm Γ t → objRule ms (typeOf Γ t) ⇒B jinv (judgeM n ms tm Γ t)
inv-objM n ms tm Γ (var x)               p = ∨-r {hasTM isInvM tm (var x)} (∨-r p)
inv-objM n ms tm Γ (cst ())
inv-objM n ms tm Γ (coh Θ ⋆ γ)           ()
inv-objM n ms tm Γ (coh Θ (arr A t u) γ) p = ∨-r {hasTM isInvM tm (coh Θ (arr A t u) γ)} (∨-r p)

ps-invM : ∀ n ms tm Γ t → (jinv (judgeM n ms tm Γ t) ∧ hdAtLeast 1 (typeOf Γ t)) ⇒B jps (judgeM n ms tm Γ t)
ps-invM n ms tm Γ (var x)               p = ∨-r {hasTM isPsM tm (var x)} (∨-r p)
ps-invM n ms tm Γ (cst ())
ps-invM n ms tm Γ (coh Θ ⋆ γ)           ()
ps-invM n ms tm Γ (coh Θ (arr A t u) γ) p = ∨-r {hasTM isPsM tm (coh Θ (arr A t u) γ)} (∨-r p)

------------------------------------------------------------------------
-- Marked substitutions, with term marks on both sides.

record RespM (N : Nat) (ms : Marks) (tm : TMarks) (ms' : Marks) (tm' : TMarks) (Δ : Ctx) (σ : Sub) : Set where
  field
    r-inv  : ∀ k x → T (hasMark isInvM ms x) → T (jinv (judgeM (k + N) ms' tm' Δ (lookupₛ σ x)))
    r-ps   : ∀ k x → T (hasMark isPsM ms x)  → T (jps  (judgeM (k + N) ms' tm' Δ (lookupₛ σ x)))
    r-tinv : ∀ k u → T (hasTM isInvM tm u)   → T (jinv (judgeM (k + N) ms' tm' Δ (u [ σ ]tm)))
    r-tps  : ∀ k u → T (hasTM isPsM tm u)    → T (jps  (judgeM (k + N) ms' tm' Δ (u [ σ ]tm)))
    r-grpd : ∀ C h → T (hasMark (grpdLe h) ms C) →
             Σ Nat (λ D → (lookupₛ σ C ≡ var D) × T (hasMark (grpdLe h) ms' D))
open RespM

module _ {N ms tm ms' tm' Δ σ} (r : RespM N ms tm ms' tm' Δ σ) where

  objAt-[] : ∀ n A → objAt ms n (endsTy A) ⇒B objAt ms' n (endsTy (A [ σ ]ty))
  objAt-[] n A p with endsTy A in eq
  ... | just (s , var C) rewrite endsTy-[] A σ eq with r-grpd r C (n ∸ 1) (∧-fst p)
  ...   | D , e , m rewrite e = ∧-intro m (∧-snd {hasMark (grpdLe (n ∸ 1)) ms C} p)

  objRule-[] : ∀ A → objRule ms (just A) ⇒B objRule ms' (just (A [ σ ]ty))
  objRule-[] A p rewrite dim-[] A σ = objAt-[] (dim A) A p

------------------------------------------------------------------------
-- 1. The substitution lemma.

mutual
  judgeM-[] : ∀ {N ms tm ms' tm' Γ Δ t A σ} k → Γ ⊢tm t ∶ A → Δ ⊢sub σ ∶ Γ → RespM N ms tm ms' tm' Δ σ →
              IP≤ (judgeM k ms tm Γ t) (judgeM (k + N) ms' tm' Δ (t [ σ ]tm))
  judgeM-[] {N} {ms} {tm} {ms'} {tm'} {Γ} {Δ} {var x} {A} {σ} k (var-wf w eq) sd r =
    inv-part , ps-part , pss-part
    where
    s-wf : Δ ⊢tm lookupₛ σ x ∶ A [ σ ]ty
    s-wf = lookup-sub closed w eq sd
    ty-s : typeOf Δ (lookupₛ σ x) ≡ just (A [ σ ]ty)
    ty-s = typeOf-sound s-wf
    J : IP
    J = judgeM (k + N) ms' tm' Δ (lookupₛ σ x)
    obj : objRule ms (lookup Γ x) ⇒B jinv J
    obj p = inv-objM (k + N) ms' tm' Δ (lookupₛ σ x)
              (subst (λ m → T (objRule ms' m)) (sym ty-s)
                (objRule-[] r A (subst (λ m → T (objRule ms m)) eq p)))
    inv-part : jinv (judgeM k ms tm Γ (var x)) ⇒B jinv J
    inv-part p = ∨-case {hasTM isInvM tm (var x)} p (r-tinv r k (var x)) λ q →
                 ∨-case {hasMark isInvM ms x} q (r-inv r k x) obj
    ps-part : jps (judgeM k ms tm Γ (var x)) ⇒B jps J
    ps-part p = ∨-case {hasTM isPsM tm (var x)} p (r-tps r k (var x)) λ q →
      ∨-case {hasMark isPsM ms x} q (r-ps r k x) λ q′ →
      ps-invM (k + N) ms' tm' Δ (lookupₛ σ x)
        (∧-intro (inv-part (∧-fst q′))
          (subst (λ m → T (hdAtLeast 1 m)) (sym ty-s)
            (hd-[] A σ (subst (λ m → T (hdAtLeast 1 m)) eq
              (∧-snd {hasTM isInvM tm (var x) ∨ (hasMark isInvM ms x ∨ objRule ms (lookup Γ x))} q′)))))
    pss-part : jpss (judgeM k ms tm Γ (var x)) ⇒B jpss J
    pss-part q =
      subst T (sym (judgeM-star (k + N) ms' tm' Δ (lookupₛ σ x)))
        (subst (λ m → T (starM (k + N) ms' tm' Δ m (jps J))) (sym ty-s)
          (starM-[] k (lookup-valid w eq) sd r ps-part
            (subst (λ m → T (starM k ms tm Γ m (jps (judgeM k ms tm Γ (var x))))) eq q)))
  judgeM-[] {N} {ms} {tm} {ms'} {tm'} {Γ} {Δ} {coh Θ (arr A t u) γ} {_} {σ} k (coh-wf p w a ok γd) sd r =
    inv-part , ps-part , pss-part
    where
    B : Ty
    B = arr A t u
    pw : Pw IP≤ (judgeSubM k ms tm Γ γ) (judgeSubM (k + N) ms' tm' Δ (γ ∘ σ))
    pw = judgeSubM-[] k γd sd r
    e : B [ γ ]ty [ σ ]ty ≡ B [ γ ∘ σ ]ty
    e = assoc-ty B γ σ (subst (λ n → ScTy n B) (sym (snd (sub-sc closed γd))) (ty-sc closed a))
    obj : objRule ms (just (B [ γ ]ty)) ⇒B objRule ms' (just (B [ γ ∘ σ ]ty))
    obj q = subst (λ X → T (objRule ms' (just X))) e (objRule-[] r (B [ γ ]ty) q)
    J : IP
    J = judgeM (k + N) ms' tm' Δ (coh Θ B (γ ∘ σ))
    inv-part : jinv (judgeM k ms tm Γ (coh Θ B γ)) ⇒B jinv J
    inv-part q = ∨-case {hasTM isInvM tm (coh Θ B γ)} q (r-tinv r k (coh Θ B γ))
                   λ q′ → ∨-r {hasTM isInvM tm' (coh Θ B (γ ∘ σ))} (∨-mono (invC-mono Θ A t u pw) obj q′)
    hdS : hdAtLeast 1 (just (B [ γ ]ty)) ⇒B hdAtLeast 1 (just (B [ γ ∘ σ ]ty))
    hdS q = subst (λ X → T (hdAtLeast 1 (just X))) e (hd-[] (B [ γ ]ty) σ q)
    ps-part : jps (judgeM k ms tm Γ (coh Θ B γ)) ⇒B jps J
    ps-part q = ∨-case {hasTM isPsM tm (coh Θ B γ)} q (r-tps r k (coh Θ B γ))
                  λ q′ → ∨-r {hasTM isPsM tm' (coh Θ B (γ ∘ σ))}
                           (∨-mono (psC-mono Θ A t u pw) (∧-mono inv-part hdS) q′)
    pss-part : jpss (judgeM k ms tm Γ (coh Θ B γ)) ⇒B jpss J
    pss-part q = subst (λ X → T (starM (k + N) ms' tm' Δ (just X) (jps J))) e
                   (starM-[] k (ty[] closed a γd) sd r ps-part q)
  judgeM-[] {t = cst ()} k _ sd r

  judgeSubM-[] : ∀ {N ms tm ms' tm' Γ Δ Θ γ σ} k → Γ ⊢sub γ ∶ Θ → Δ ⊢sub σ ∶ Γ → RespM N ms tm ms' tm' Δ σ →
                 Pw IP≤ (judgeSubM k ms tm Γ γ) (judgeSubM (k + N) ms' tm' Δ (γ ∘ σ))
  judgeSubM-[] k (⟨⟩-wf _)    sd r = []
  judgeSubM-[] k (,-wf γd td) sd r = pw-++ (judgeSubM-[] k γd sd r) (judgeM-[] k td sd r ∷ [])

  starM-[] : ∀ {N ms tm ms' tm' Γ Δ A σ p p'} k → Γ ⊢ty A → Δ ⊢sub σ ∶ Γ → RespM N ms tm ms' tm' Δ σ →
             p ⇒B p' → starM k ms tm Γ (just A) p ⇒B starM (k + N) ms' tm' Δ (just (A [ σ ]ty)) p'
  starM-[] {A = A} {σ} k a sd r pp rewrite dim-[] A σ =
    ∨-mono (λ q → q) (∧-mono pp (∨-mono (λ q → q) (bdStarM-[] k a sd r)))

  bdStarM-[] : ∀ {N ms tm ms' tm' Γ Δ A σ} k → Γ ⊢ty A → Δ ⊢sub σ ∶ Γ → RespM N ms tm ms' tm' Δ σ →
               bdStarM k ms tm Γ A ⇒B bdStarM (k + N) ms' tm' Δ (A [ σ ]ty)
  bdStarM-[] zero    a              sd r ()
  bdStarM-[] (suc k) (⋆-wf _)       sd r ()
  bdStarM-[] (suc k) (arr-wf ds du) sd r =
    ∧-mono (snd (snd (judgeM-[] k ds sd r))) (snd (snd (judgeM-[] k du sd r)))

------------------------------------------------------------------------
-- 2. Substitution with evidence.

-- A term mark is read at every fuel, except on an object-typed coh,
-- which the judgment never marks.
hasTM-inv : ∀ n ms tm Γ u → T (hasTM isInvM tm u) → (∀ Θ γ → u ≡ coh Θ ⋆ γ → ⊥) →
            T (jinv (judgeM n ms tm Γ u))
hasTM-inv n ms tm Γ (var x)               p _  = ∨-l {hasTM isInvM tm (var x)} p
hasTM-inv n ms tm Γ (cst ())
hasTM-inv n ms tm Γ (coh Θ ⋆ γ)           p no = ⊥-elim (no Θ γ refl)
hasTM-inv n ms tm Γ (coh Θ (arr A t u) γ) p _  = ∨-l {hasTM isInvM tm (coh Θ (arr A t u) γ)} p

-- A well-typed substitution never yields an object-typed coh (such a
-- term has no typing derivation).
private
  tm-notObj : ∀ {Δ t A Θ γ} → Δ ⊢tm t ∶ A → t ≡ coh Θ ⋆ γ → ⊥
  tm-notObj (var-wf _ _) ()
  tm-notObj (coh-wf _ _ _ _ _) ()
  tm-notObj (cst-wf _ _) ()

  if-case : ∀ {A : Set} (P : A → Set) b (x y : A) → P x → P y → P (if b then x else y)
  if-case P true  x y px py = px
  if-case P false x y px py = py

sub-notObj : ∀ {Δ σ Γ} → Δ ⊢sub σ ∶ Γ → ∀ i Θ γ → lookupₛ σ i ≡ coh Θ ⋆ γ → ⊥
sub-notObj (⟨⟩-wf _) i Θ γ ()
sub-notObj {σ = σ ,ₛ t} (,-wf sd td) i Θ γ =
  if-case (λ u → u ≡ coh Θ ⋆ γ → ⊥) (i ==ℕ lenₛ σ) t (lookupₛ σ i)
    (tm-notObj td) (sub-notObj sd i Θ γ)

-- An admitted term carries its term mark.
private
  if-true : ∀ {A : Set} {b} (x y : A) → T b → (if b then x else y) ≡ x
  if-true {b = true} x y _ = refl

admitted-has : ∀ ms Γ u e evs → T (checkEv ms Γ u e) →
               T (hasTM isInvM (Admitted ms Γ ((u , e) ∷ evs)) u)
admitted-has ms Γ u e evs c
  rewrite if-true ((u , minv) ∷ Admitted ms Γ evs) (Admitted ms Γ evs) c =
  ∨-l {(u ==Tm u) ∧ true} (∧-intro (==Tm-refl u) tt)

admitted-mono : ∀ ms Γ ev evs u → T (hasTM isInvM (Admitted ms Γ evs) u) →
                T (hasTM isInvM (Admitted ms Γ (ev ∷ evs)) u)
admitted-mono ms Γ (v , e) evs u h with checkEv ms Γ v e
... | true  = ∨-r {(v ==Tm u) ∧ true} h
... | false = h

-- Membership of a (term, evidence) pair.
data _∈_ {A : Set} (a : A) : List A → Set where
  here  : ∀ {xs} → a ∈ (a ∷ xs)
  there : ∀ {b xs} → a ∈ xs → a ∈ (b ∷ xs)

admitted-∈ : ∀ ms Γ u e evs → (u , e) ∈ evs → T (checkEv ms Γ u e) →
             T (hasTM isInvM (Admitted ms Γ evs) u)
admitted-∈ ms Γ u e (.(u , e) ∷ evs) here      c = admitted-has ms Γ u e evs c
admitted-∈ ms Γ u e (ev ∷ evs)       (there m) c = admitted-mono ms Γ ev evs u (admitted-∈ ms Γ u e evs m c)

-- σ supplies evidence for the inv-marked variables of the source, and
-- ps-marked / grpd-marked variables are respected as in Gray.MarksSubst.
record EvSub (N : Nat) (ms ms' : Marks) (Δ : Ctx) (σ : Sub) (evs : List (Tm × Ev)) : Set where
  field
    e-inv  : ∀ x → T (hasMark isInvM ms x) →
             Σ Ev (λ e → ((lookupₛ σ x , e) ∈ evs) × T (checkEv ms' Δ (lookupₛ σ x) e))
    e-ps   : ∀ k x → T (hasMark isPsM ms x) →
             T (jps (judgeM (k + N) ms' (Admitted ms' Δ evs) Δ (lookupₛ σ x)))
    e-grpd : ∀ C h → T (hasMark (grpdLe h) ms C) →
             Σ Nat (λ D → (lookupₛ σ C ≡ var D) × T (hasMark (grpdLe h) ms' D))
open EvSub

evResp : ∀ {N ms ms' Γ Δ σ evs} → Δ ⊢sub σ ∶ Γ → EvSub N ms ms' Δ σ evs →
         RespM N ms [] ms' (Admitted ms' Δ evs) Δ σ
evResp {N} {ms} {ms'} {Γ} {Δ} {σ} {evs} sd s = record
  { r-inv  = λ k x m → let (e , mem , c) = e-inv s x m in
               hasTM-inv (k + N) ms' (Admitted ms' Δ evs) Δ (lookupₛ σ x)
                 (admitted-∈ ms' Δ (lookupₛ σ x) e evs mem c)
                 (sub-notObj sd x)
  ; r-ps   = e-ps s
  ; r-tinv = λ k u ()
  ; r-tps  = λ k u ()
  ; r-grpd = e-grpd s }

-- Admissibility of substitution with evidence, for the judgment: every
-- component of a source judgment (variable marks only) holds for the
-- image over the target with the admitted term marks.
admissible : ∀ {N ms ms' Γ Δ t A σ evs} k → Γ ⊢tm t ∶ A → Δ ⊢sub σ ∶ Γ → EvSub N ms ms' Δ σ evs →
             IP≤ (judge k ms Γ t) (judgeM (k + N) ms' (Admitted ms' Δ evs) Δ (t [ σ ]tm))
admissible {N} {ms} {Γ = Γ} {t = t} k d sd s
  rewrite sym (judgeM-conservative k ms Γ t) = judgeM-[] k d sd (evResp sd s)

------------------------------------------------------------------------
-- 3. Example 5 as an instance.

module Inst5 where
  open Ex5

  -- σ : Γ₅ → Δ₅ sends a b g g′ x z to the same names (z ↦ z′ = var 8).
  σ₅ : Sub
  σ₅ = ⟨⟩ ,ₛ v 0 ,ₛ v 1 ,ₛ v 2 ,ₛ v 3 ,ₛ v 4 ,ₛ v 8

  evs₅ : List (Tm × Ev)
  evs₅ = (x₅ , invN y₅ y₅ (v 6) (v 7) jud jud) ∷ []

  dz : Δ₅ ⊢tm v 5 ∶ arr X x₅ x₅
  dz = snd (from-just (infer Δ₅ (v 5)))

  wΓ : Γ₅ ⊢ctx
  wΓ = from-just (checkCtx Γ₅)

  dσ : Γ₅ ⊢sub σ₅ ∶ Δ₅
  dσ = from-just (checkSub Γ₅ wΓ σ₅ Δ₅)

  es : EvSub 0 msΔ msΓ Γ₅ σ₅ evs₅
  es = record
    { e-inv  = λ { 4 _ → invN y₅ y₅ (v 6) (v 7) jud jud , here , tt
                 ; 5 () ; 0 () ; 1 () ; 2 () ; 3 ()
                 ; (suc (suc (suc (suc (suc (suc _)))))) () }
    ; e-ps   = λ { k 5 _ → tt
                 ; k 4 () ; k 0 () ; k 1 () ; k 2 () ; k 3 ()
                 ; k (suc (suc (suc (suc (suc (suc _)))))) () }
    ; e-grpd = λ C h p → ⊥-elim (∨-case {(4 ==ℕ C) ∧ false} p (∧-false (4 ==ℕ C))
                 λ q → ∨-case {(5 ==ℕ C) ∧ false} q (∧-false (5 ==ℕ C)) λ ()) }
    where
    ∧-false : ∀ b → T (b ∧ false) → ⊥
    ∧-false true  ()
    ∧-false false ()

  -- z is ps* over Δ (fuel 3), so by the theorem z′ is ps* over Γ with
  -- the admitted term mark; no target evaluation is used.
  z′-ps* : T (jpss (judgeM 3 msΓ (Admitted msΓ Γ₅ evs₅) Γ₅ (v 8)))
  z′-ps* = snd (snd (admissible {N = 0} 3 dz dσ es)) tt
