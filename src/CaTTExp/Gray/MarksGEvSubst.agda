------------------------------------------------------------------------
-- Substitution with evidence over the variable-form kernel (ledger
-- S21 (c), S72; notes/marking-alternatives.md §12).
--
-- This is CaTTExp.Gray.MarksTerm (`Admitted`), the second half of
-- CaTTExp.Gray.MarksTermSubst (`admissible`) and CaTTExp.Gray.MarksEvSubst
-- (`checkEvT-[]`), all stated there over the full-support Gray.Marks
-- with graySide typing, ported to MarksG with the kernel's typing
-- (CaTTExp.TypingWith at SupportG.sideG ∅ cc; the kernel is cc = ccV).
--
-- 1. `Admitted`: a term mark is admitted with checked evidence (inv
--    marks only: ps is declared, never certified).
-- 2. `admissible`: if σ supplies, for every inv-marked variable x of the
--    source, evidence e_x with checkEv ms' Δ σ(x) e_x = true, then
--    admitting those terms as term marks over Δ carries every judgment
--    (inv, ps) of the source, which has variable marks only, to the
--    target. ps-marked variables need their images judged ps.
-- 3. `checkEvT-[]`: every evidence form (jud, can, inv₁, inv₂, invN,
--    clock) commutes with substitution: for Γ ⊢ t : A, Δ ⊢ σ : Γ and σ
--    respecting the marks (`RespM`, Gray.MarksGTermSubst),
--      checkEvT ms tm Γ t e ⇒ checkEvT ms' tm' Δ (t[σ]) (evSub e σ).
--    `admissible-ev` is the instance with the admitted term marks.
--
-- Fuel: none. The old statements carried a fuel shift N and needed
-- fuel stability (Gray.MarksTermFuel); MarksG's judgment is structural,
-- so the `jud` case is the substitution lemma itself.
--
-- Instances at cc = ccV (Example 1: `Inst1`; Example 5: `Ex5`) are in
-- Gray.MarksGSatExamples.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature
open import CaTTExp.Pure using (∅; ⟪_⟫)

module CaTTExp.Gray.MarksGEvSubst
  (cc : Signature.Ctx ∅ → Signature.Ty ∅ → List (List Nat) → List (List Nat) → Bool)
  where

open Signature ∅
import CaTTExp.Gray.SupportG ∅ cc as SG
open import CaTTExp.Gray.MarksG ∅ cc
open import CaTTExp.Gray.MarksGTermJudge ∅ cc
open import CaTTExp.Gray.MarksGSaturation cc
  using (Ev; jud; inv₁; inv₂; invN; clock; can; checkEvT; intro₁; intro₂; introN;
         checkEv; clockOK; wordsOK; entryOK; nthW; upgrade; upInv; wt; eqTy; compN; idN; id2)
open import CaTTExp.Gray.MarksGTermSubst ∅ cc SG.sideG
open import CaTTExp.Gray.MarksGSubst ∅ cc SG.sideG
  using (_⇒B_; IP≤; Pw; []; _∷_; dim-[]; typeOf; typeOf-sound; mapS; subTms-∘)
open import CaTTExp.Gray.Examples using (comp; idc; vcomp)
open import CaTTExp.TypingWith ∅ SG.sideG
open import CaTTExp.CheckWith ∅ SG.sideG using (checkCtx; inferTm)
open import CaTTExp.Subst ∅ SG.sideG
open import CaTTExp.Completeness ∅ SG.sideG (λ ()) (λ ())
  using (==Tm-refl; ==Ty-refl; checkCtx-complete; inferTm-complete)
open import CaTTExp.Derived using (sphSub)
open import CaTTExp.DerivedBoundary using (rwT; lwT)

closed : Closed
closed = λ ()

substL : ∀ {Γ Δ t A σ} → Γ ⊢tm t ∶ A → Δ ⊢sub σ ∶ Γ → Δ ⊢tm t [ σ ]tm ∶ A [ σ ]ty
substL = tm[] closed

------------------------------------------------------------------------
-- 1. Admitted term marks.

Admitted : Marks → Ctx → List (Tm × Ev) → TMarks
Admitted ms Γ []             = []
Admitted ms Γ ((u , e) ∷ us) =
  if checkEv ms Γ u e then (u , minv) ∷ Admitted ms Γ us else Admitted ms Γ us

private
  if-true : ∀ {A : Set} {b} (x y : A) → T b → (if b then x else y) ≡ x
  if-true {b = true} x y _ = refl

  ∨-l′ : ∀ {a b} → T a → T (a ∨ b)
  ∨-l′ {true} _ = tt

  ∨-r′ : ∀ {a b} → T b → T (a ∨ b)
  ∨-r′ {true}  _ = tt
  ∨-r′ {false} p = p

  ∧-intro′ : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-intro′ {true} _ q = q

admitted-has : ∀ ms Γ u e evs → T (checkEv ms Γ u e) →
               T (hasTM isInvM (Admitted ms Γ ((u , e) ∷ evs)) u)
admitted-has ms Γ u e evs c
  rewrite if-true ((u , minv) ∷ Admitted ms Γ evs) (Admitted ms Γ evs) c =
  ∨-l′ {(u ==Tm u) ∧ true} (∧-intro′ (==Tm-refl u) tt)

admitted-mono : ∀ ms Γ ev evs u → T (hasTM isInvM (Admitted ms Γ evs) u) →
                T (hasTM isInvM (Admitted ms Γ (ev ∷ evs)) u)
admitted-mono ms Γ (w , e) evs u h with checkEv ms Γ w e
... | true  = ∨-r′ {(w ==Tm u) ∧ true} h
... | false = h

data _∈_ {A : Set} (a : A) : List A → Set where
  here  : ∀ {xs} → a ∈ (a ∷ xs)
  there : ∀ {b xs} → a ∈ xs → a ∈ (b ∷ xs)

admitted-∈ : ∀ ms Γ u e evs → (u , e) ∈ evs → T (checkEv ms Γ u e) →
             T (hasTM isInvM (Admitted ms Γ evs) u)
admitted-∈ ms Γ u e (.(u , e) ∷ evs) here      c = admitted-has ms Γ u e evs c
admitted-∈ ms Γ u e (ev ∷ evs)       (there m) c = admitted-mono ms Γ ev evs u (admitted-∈ ms Γ u e evs m c)

------------------------------------------------------------------------
-- 2. Substitution with evidence, for the judgment.

record EvSub (ms ms' : Marks) (Δ : Ctx) (σ : Sub) (evs : List (Tm × Ev)) : Set where
  field
    e-inv  : ∀ x → T (hasMark isInvM ms x) →
             Σ Ev (λ e → ((lookupₛ σ x , e) ∈ evs) × T (checkEv ms' Δ (lookupₛ σ x) e))
    e-ps   : ∀ x → T (hasMark isPsM ms x) →
             T (jps (judgeM ms' (Admitted ms' Δ evs) Δ (lookupₛ σ x)))
    e-grpd : GrpdResp ms ms' σ
open EvSub public

evResp : ∀ {ms ms' Γ Δ σ evs} → Δ ⊢sub σ ∶ Γ → EvSub ms ms' Δ σ evs →
         RespM ms [] ms' (Admitted ms' Δ evs) Δ σ
evResp {ms} {ms'} {Γ} {Δ} {σ} {evs} sd s = record
  { r-inv  = λ x m → let (e , mem , c) = e-inv s x m in
               hasTM-inv ms' (Admitted ms' Δ evs) Δ (lookupₛ σ x)
                 (admitted-∈ ms' Δ (lookupₛ σ x) e evs mem c)
                 (sub-notObj sd x)
  ; r-ps   = e-ps s
  ; r-tinv = λ u ()
  ; r-tps  = λ u ()
  ; r-grpd = e-grpd s }

admissible : ∀ {ms ms' Γ Δ t A σ evs} → Γ ⊢tm t ∶ A → Δ ⊢sub σ ∶ Γ → EvSub ms ms' Δ σ evs →
             IP≤ (judge ms Γ t) (judgeM ms' (Admitted ms' Δ evs) Δ (t [ σ ]tm))
admissible {ms} {Γ = Γ} {t = t} d sd s
  rewrite sym (judgeM-conservative ms Γ t) = judgeM-[] closed d sd (evResp sd s)

------------------------------------------------------------------------
-- 3. The evidence forms commute with substitution.
-- Substituting evidence.

mutual
  evSub : Ev → Sub → Ev
  evSub jud σ = jud
  evSub (inv₁ s s′ l r eL eR) σ = inv₁ (s [ σ ]tm) (s′ [ σ ]tm) (l [ σ ]tm) (r [ σ ]tm) (evSub eL σ) (evSub eR σ)
  evSub (inv₂ s s′ l r eL eR) σ = inv₂ (s [ σ ]tm) (s′ [ σ ]tm) (l [ σ ]tm) (r [ σ ]tm) (evSub eL σ) (evSub eR σ)
  evSub (invN s s′ l r eL eR) σ = invN (s [ σ ]tm) (s′ [ σ ]tm) (l [ σ ]tm) (r [ σ ]tm) (evSub eL σ) (evSub eR σ)
  evSub (clock u v f t s e₁ e₂ e₃ e₄ W) σ =
    clock (u [ σ ]tm) (v [ σ ]tm) (f [ σ ]tm) (t [ σ ]tm) (s [ σ ]tm)
          (evSub e₁ σ) (evSub e₂ σ) (evSub e₃ σ) (evSub e₄ σ) (wSub W σ)
  evSub (can es) σ = can (cSub es σ)

  wSub : List (Tm × Nat × Tm × Ev) → Sub → List (Tm × Nat × Tm × Ev)
  wSub []                    σ = []
  wSub ((w , k , c , e) ∷ W) σ = (w [ σ ]tm , k , c [ σ ]tm , evSub e σ) ∷ wSub W σ

  cSub : List (Nat × Ev) → Sub → List (Nat × Ev)
  cSub []             σ = []
  cSub ((i , e) ∷ es) σ = (i , evSub e σ) ∷ cSub es σ

------------------------------------------------------------------------
-- Boolean helpers.

private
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

------------------------------------------------------------------------
-- Typing, type comparison and term comparison under substitution.

wt-sound : ∀ Γ s → T (wt Γ s) → Σ Ty (Γ ⊢tm s ∶_)
wt-sound Γ s p with checkCtx Γ
... | just w with inferTm Γ w s
...   | just d = d

private
  bind-ok : ∀ {A B : Set} (m : Maybe A) (f : A → Maybe B) →
            T (is-just m) → (∀ x → T (is-just (f x))) → T (is-just (m >>= f))
  bind-ok (just x) f _ k = k x

wt-complete : ∀ {Δ s B} → Δ ⊢ctx → Δ ⊢tm s ∶ B → T (wt Δ s)
wt-complete {Δ} {s} w d =
  bind-ok (checkCtx Δ) (λ w′ → inferTm Δ w′ s) (checkCtx-complete w) (λ w′ → inferTm-complete d w′)

module _ {Γ Δ σ} (sd : Δ ⊢sub σ ∶ Γ) where

  wt-[] : ∀ s → T (wt Γ s) → T (wt Δ (s [ σ ]tm))
  wt-[] s p = wt-complete (sub-ctx closed sd) (substL (snd (wt-sound Γ s p)) sd)

  typeOf-[] : ∀ {t A} → Γ ⊢tm t ∶ A → typeOf Δ (t [ σ ]tm) ≡ just (A [ σ ]ty)
  typeOf-[] d = typeOf-sound (substL d sd)

  eqTy-[] : ∀ s X → T (wt Γ s) → T (eqTy (typeOf Γ s) X) → T (eqTy (typeOf Δ (s [ σ ]tm)) (X [ σ ]ty))
  eqTy-[] s X w p with wt-sound Γ s w
  ... | B , d rewrite typeOf-sound d | typeOf-[] d | ==Ty-sound B X p = ==Ty-refl (X [ σ ]ty)

==Tm-[] : ∀ a b σ → T (a ==Tm b) → T ((a [ σ ]tm) ==Tm (b [ σ ]tm))
==Tm-[] a b σ p rewrite ==Tm-sound a b p = ==Tm-refl (b [ σ ]tm)

------------------------------------------------------------------------
-- The builders commute with substitution.

sph-∘ : ∀ A σ → sphSub A ∘ σ ≡ sphSub (A [ σ ]ty)
sph-∘ ⋆           σ = refl
sph-∘ (arr A s t) σ rewrite sph-∘ A σ = refl

compN-[] : ∀ n s S z t σ → compN n s S z t [ σ ]tm ≡ compN n (s [ σ ]tm) (S [ σ ]ty) (z [ σ ]tm) (t [ σ ]tm)
compN-[] n s S z t σ rewrite sph-∘ S σ = refl

idN-[] : ∀ w A σ → idN w A [ σ ]tm ≡ idN (w [ σ ]tm) (A [ σ ]ty)
idN-[] w A σ rewrite dim-[] A σ | sph-∘ A σ = refl

------------------------------------------------------------------------
-- Argument lists.

private
  pw-++ : ∀ {A : Set} {R : A → A → Set} {xs ys xs' ys'} → Pw R xs ys → Pw R xs' ys' → Pw R (xs ++ xs') (ys ++ ys')
  pw-++ []      q = q
  pw-++ (r ∷ p) q = r ∷ pw-++ p q

-- the arguments of γ ∘ σ are those of γ, substituted, each typed over Γ
ArgR : Ctx → Sub → Tm → Tm → Set
ArgR Γ σ a a′ = (a′ ≡ a [ σ ]tm) × Σ Ty (Γ ⊢tm a ∶_)

args-∘ : ∀ {Γ γ Θ} σ → Γ ⊢sub γ ∶ Θ → Pw (ArgR Γ σ) (subTms γ) (subTms (γ ∘ σ))
args-∘ σ (⟨⟩-wf _)    = []
args-∘ σ (,-wf γd td) = pw-++ (args-∘ σ γd) ((refl , (_ , td)) ∷ [])

data NthR (R : Tm → Tm → Set) : Maybe Tm → Maybe Tm → Set where
  none : NthR R nothing nothing
  some : ∀ {a b} → R a b → NthR R (just a) (just b)

nth-pw : ∀ {R : Tm → Tm → Set} i {xs ys} → Pw R xs ys → NthR R (nthTm i xs) (nthTm i ys)
nth-pw i       []      = none
nth-pw zero    (r ∷ p) = some r
nth-pw (suc i) (r ∷ p)           = nth-pw i p

private
  up-mono : ∀ {j j′} → IP≤ j j′ → IP≤ (ip true (jps j)) (ip true (jps j′))
  up-mono (_ , b) = (λ _ → tt) , b

upInv-mono : ∀ i {js js′} → Pw IP≤ js js′ → Pw IP≤ (upInv i js) (upInv i js′)
upInv-mono i       []      = []
upInv-mono zero    (r ∷ p) = up-mono r ∷ p
upInv-mono (suc i) (r ∷ p) = r ∷ upInv-mono i p

upInv-up : ∀ i {js js′} → Pw IP≤ js js′ → Pw IP≤ js (upInv i js′)
upInv-up i       []                 = []
upInv-up zero    (r ∷ p) = ((λ _ → tt) , snd r) ∷ p
upInv-up (suc i) (r ∷ p)           = r ∷ upInv-up i p

private
  just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-inj refl = refl

mapM : (Tm → Tm) → Maybe Tm → Maybe Tm
mapM g nothing  = nothing
mapM g (just x) = just (g x)

nthW-sub : ∀ k W σ → nthW k (wSub W σ) ≡ mapM (_[ σ ]tm) (nthW k W)
nthW-sub k       []                    σ = refl
nthW-sub zero    ((w , _ , _ , _) ∷ W) σ = refl
nthW-sub (suc k) (_ ∷ W)               σ = nthW-sub k W σ

------------------------------------------------------------------------
-- The theorem.

module _ {ms tm ms' tm' Γ Δ σ} (sd : Δ ⊢sub σ ∶ Γ) (rs : RespM ms tm ms' tm' Δ σ) where

  private
    -- the common shape of inv-intro
    introCore : ∀ {s s′ l r eL eR eL′ eR′} S L R S′ L′ R′ →
      S [ σ ]ty ≡ S′ → L [ σ ]ty ≡ L′ → R [ σ ]ty ≡ R′ →
      (T (wt Γ l) → T (checkEvT ms tm Γ l eL) → T (checkEvT ms' tm' Δ (l [ σ ]tm) eL′)) →
      (T (wt Γ r) → T (checkEvT ms tm Γ r eR) → T (checkEvT ms' tm' Δ (r [ σ ]tm) eR′)) →
      T (wt Γ s ∧ wt Γ s′ ∧ wt Γ l ∧ wt Γ r
         ∧ eqTy (typeOf Γ s) S ∧ eqTy (typeOf Γ s′) S
         ∧ eqTy (typeOf Γ l) L ∧ eqTy (typeOf Γ r) R
         ∧ checkEvT ms tm Γ l eL ∧ checkEvT ms tm Γ r eR) →
      T (wt Δ (s [ σ ]tm) ∧ wt Δ (s′ [ σ ]tm) ∧ wt Δ (l [ σ ]tm) ∧ wt Δ (r [ σ ]tm)
         ∧ eqTy (typeOf Δ (s [ σ ]tm)) S′ ∧ eqTy (typeOf Δ (s′ [ σ ]tm)) S′
         ∧ eqTy (typeOf Δ (l [ σ ]tm)) L′ ∧ eqTy (typeOf Δ (r [ σ ]tm)) R′
         ∧ checkEvT ms' tm' Δ (l [ σ ]tm) eL′ ∧ checkEvT ms' tm' Δ (r [ σ ]tm) eR′)
    introCore {s} {s′} {l} {r} {eL} {eR} S L R S′ L′ R′ eS qL qR ihL ihR p =
      ∧-intro (wt-[] sd s ws) (∧-intro (wt-[] sd s′ ws′) (∧-intro (wt-[] sd l wl) (∧-intro (wt-[] sd r wr)
      (∧-intro (subst (λ X → T (eqTy (typeOf Δ (s [ σ ]tm)) X)) eS (eqTy-[] sd s S ws c5))
      (∧-intro (subst (λ X → T (eqTy (typeOf Δ (s′ [ σ ]tm)) X)) eS (eqTy-[] sd s′ S ws′ c6))
      (∧-intro (subst (λ X → T (eqTy (typeOf Δ (l [ σ ]tm)) X)) qL (eqTy-[] sd l L wl c7))
      (∧-intro (subst (λ X → T (eqTy (typeOf Δ (r [ σ ]tm)) X)) qR (eqTy-[] sd r R wr c8))
      (∧-intro (ihL wl c9) (ihR wr c10)))))))))
      where
      ws  = ∧-fst p
      p1  = ∧-snd {wt Γ s} p
      ws′ = ∧-fst p1
      p2  = ∧-snd {wt Γ s′} p1
      wl  = ∧-fst p2
      p3  = ∧-snd {wt Γ l} p2
      wr  = ∧-fst p3
      p4  = ∧-snd {wt Γ r} p3
      c5  = ∧-fst p4
      p5  = ∧-snd {eqTy (typeOf Γ s) S} p4
      c6  = ∧-fst p5
      p6  = ∧-snd {eqTy (typeOf Γ s′) S} p5
      c7  = ∧-fst p6
      p7  = ∧-snd {eqTy (typeOf Γ l) L} p6
      c8  = ∧-fst p7
      p8  = ∧-snd {eqTy (typeOf Γ r) R} p7
      c9  = ∧-fst p8
      c10 = ∧-snd {checkEvT ms tm Γ l eL} p8

  IH : Ev → Set
  IH e = ∀ x → T (wt Γ x) → T (checkEvT ms tm Γ x e) → T (checkEvT ms' tm' Δ (x [ σ ]tm) (evSub e σ))

  clock-[] : ∀ c u v f t s e₁ e₂ e₃ e₄ W mS mF → typeOf Γ s ≡ mS → typeOf Γ f ≡ mF →
    IH e₁ → IH e₂ → IH e₃ → IH e₄ →
    (∀ a → T (wordsOK ms tm Γ a s W W) → T (wordsOK ms' tm' Δ (a [ σ ]tm) (s [ σ ]tm) (wSub W σ) (wSub W σ))) →
    T (clockOK ms tm Γ c u v f t s mS mF e₁ e₂ e₃ e₄ W) →
    T (clockOK ms' tm' Δ (c [ σ ]tm) (u [ σ ]tm) (v [ σ ]tm) (f [ σ ]tm) (t [ σ ]tm) (s [ σ ]tm)
         (typeOf Δ (s [ σ ]tm)) (typeOf Δ (f [ σ ]tm))
         (evSub e₁ σ) (evSub e₂ σ) (evSub e₃ σ) (evSub e₄ σ) (wSub W σ))
  clock-[] c u v f t s e₁ e₂ e₃ e₄ ((w₀ , k₀ , c₀ , ε₀) ∷ W′)
           (just (arr ⋆ a a′)) (just (arr (arr (arr ⋆ a″ b) i i′) j j′)) es ef ih₁ ih₂ ih₃ ih₄ ihW p =
    subst (λ X → T (clockOK ms' tm' Δ (c [ σ ]tm) (u [ σ ]tm) (v [ σ ]tm) (f [ σ ]tm) (t [ σ ]tm) (s [ σ ]tm)
                      X (typeOf Δ (f [ σ ]tm))
                      (evSub e₁ σ) (evSub e₂ σ) (evSub e₃ σ) (evSub e₄ σ) (wSub ((w₀ , k₀ , c₀ , ε₀) ∷ W′) σ))) (sym eS)
      (subst (λ X → T (clockOK ms' tm' Δ (c [ σ ]tm) (u [ σ ]tm) (v [ σ ]tm) (f [ σ ]tm) (t [ σ ]tm) (s [ σ ]tm)
                      (just (arr ⋆ (a [ σ ]tm) (a′ [ σ ]tm))) X
                      (evSub e₁ σ) (evSub e₂ σ) (evSub e₃ σ) (evSub e₄ σ) (wSub ((w₀ , k₀ , c₀ , ε₀) ∷ W′) σ))) (sym eF)
        goal)
    where
    A₀ Ax : Ty
    A₀ = arr ⋆ a a
    Ax = arr ⋆ a b
    pre : Tm → Tm
    pre w = comp a a t a w
    tu tv : Tm
    tu = lwT 0 1 t a u (arr A₀ s t)
    tv = lwT 0 1 t a v (arr A₀ t s)
    TU TV F : Ty
    TU = arr A₀ (pre s) (pre t)
    TV = arr A₀ (pre t) (pre s)
    F = arr (arr Ax i i) j j
    act : Tm → Tm
    act w = lwT 0 2 w a f F
    tf uv tutv tvtu : Tm
    tf   = act t
    uv   = compN 1 u (arr A₀ s t) s v
    tutv = compN 1 tu TU (pre s) tv
    tvtu = compN 1 tv TV (pre t) tu
    b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 : Bool
    b1 = a ==Tm a′ ; b2 = a ==Tm a″
    b3 = wt Γ u ; b4 = wt Γ v ; b5 = wt Γ f ; b6 = wt Γ t ; b7 = wt Γ s
    b8 = eqTy (typeOf Γ t) A₀ ; b9 = eqTy (typeOf Γ u) (arr A₀ s t) ; b10 = eqTy (typeOf Γ v) (arr A₀ t s)
    b11 = j ==Tm j′ ; b12 = j ==Tm idN i Ax ; b13 = i ==Tm i′
    b14 = wt Γ uv ; b15 = wt Γ tutv ; b16 = wt Γ tvtu ; b17 = wt Γ tf
    b18 = checkEvT ms tm Γ uv e₁ ; b19 = checkEvT ms tm Γ tutv e₂
    b20 = checkEvT ms tm Γ tvtu e₃ ; b21 = checkEvT ms tm Γ tf e₄
    b22 = wordsOK ms tm Γ a s ((w₀ , k₀ , c₀ , ε₀) ∷ W′) ((w₀ , k₀ , c₀ , ε₀) ∷ W′)
    q1 = ∧-fst {b1} p ; p1 = ∧-snd {b1} p
    q2 = ∧-fst {b2} p1 ; p2 = ∧-snd {b2} p1
    q3 = ∧-fst {b3} p2 ; p3 = ∧-snd {b3} p2
    q4 = ∧-fst {b4} p3 ; p4 = ∧-snd {b4} p3
    q5 = ∧-fst {b5} p4 ; p5 = ∧-snd {b5} p4
    q6 = ∧-fst {b6} p5 ; p6 = ∧-snd {b6} p5
    q7 = ∧-fst {b7} p6 ; p7 = ∧-snd {b7} p6
    q8 = ∧-fst {b8} p7 ; p8 = ∧-snd {b8} p7
    q9 = ∧-fst {b9} p8 ; p9 = ∧-snd {b9} p8
    q10 = ∧-fst {b10} p9 ; p10 = ∧-snd {b10} p9
    q11 = ∧-fst {b11} p10 ; p11 = ∧-snd {b11} p10
    q12 = ∧-fst {b12} p11 ; p12 = ∧-snd {b12} p11
    q13 = ∧-fst {b13} p12 ; p13 = ∧-snd {b13} p12
    q14 = ∧-fst {b14} p13 ; p14 = ∧-snd {b14} p13
    q15 = ∧-fst {b15} p14 ; p15 = ∧-snd {b15} p14
    q16 = ∧-fst {b16} p15 ; p16 = ∧-snd {b16} p15
    q17 = ∧-fst {b17} p16 ; p17 = ∧-snd {b17} p16
    q18 = ∧-fst {b18} p17 ; p18 = ∧-snd {b18} p17
    q19 = ∧-fst {b19} p18 ; p19 = ∧-snd {b19} p18
    q20 = ∧-fst {b20} p19 ; p20 = ∧-snd {b20} p19
    q21 = ∧-fst {b21} p20 ; p21 = ∧-snd {b21} p20
    q22 = ∧-fst {b22} p21 ; q23 = ∧-snd {b22} p21
    ds : Σ Ty (Γ ⊢tm s ∶_)
    ds = wt-sound Γ s q7
    dfs : Σ Ty (Γ ⊢tm f ∶_)
    dfs = wt-sound Γ f q5
    eS : typeOf Δ (s [ σ ]tm) ≡ just (arr ⋆ (a [ σ ]tm) (a′ [ σ ]tm))
    eS = trans (typeOf-[] sd (snd ds))
               (cong (λ X → just (X [ σ ]ty)) (just-inj (trans (sym (typeOf-sound (snd ds))) es)))
    eF : typeOf Δ (f [ σ ]tm) ≡ just (arr (arr (arr ⋆ a″ b) i i′) j j′ [ σ ]ty)
    eF = trans (typeOf-[] sd (snd dfs))
               (cong (λ X → just (X [ σ ]ty)) (just-inj (trans (sym (typeOf-sound (snd dfs))) ef)))
    euv : uv [ σ ]tm ≡ compN 1 (u [ σ ]tm) (arr (A₀ [ σ ]ty) (s [ σ ]tm) (t [ σ ]tm)) (s [ σ ]tm) (v [ σ ]tm)
    euv = compN-[] 1 u (arr A₀ s t) s v σ
    etutv : tutv [ σ ]tm ≡ compN 1 (tu [ σ ]tm) (TU [ σ ]ty) (pre s [ σ ]tm) (tv [ σ ]tm)
    etutv = compN-[] 1 tu TU (pre s) tv σ
    etvtu : tvtu [ σ ]tm ≡ compN 1 (tv [ σ ]tm) (TV [ σ ]ty) (pre t [ σ ]tm) (tu [ σ ]tm)
    etvtu = compN-[] 1 tv TV (pre t) tu σ
    eid : idN i Ax [ σ ]tm ≡ idN (i [ σ ]tm) (Ax [ σ ]ty)
    eid = idN-[] i Ax σ
    wtT : ∀ {x y} → x ≡ y → T (wt Δ x) → T (wt Δ y)
    wtT e q = subst (λ z → T (wt Δ z)) e q
    ckT : ∀ {x y e} → x ≡ y → T (checkEvT ms' tm' Δ x e) → T (checkEvT ms' tm' Δ y e)
    ckT {e = e} eq q = subst (λ z → T (checkEvT ms' tm' Δ z e)) eq q
    -- the substituted data, as clockOK builds them over Δ
    aσ sσ tσ : Tm
    aσ = a [ σ ]tm ; sσ = s [ σ ]tm ; tσ = t [ σ ]tm
    A₀σ Axσ Fσ TUσ TVσ : Ty
    A₀σ = arr ⋆ aσ aσ
    Axσ = arr ⋆ aσ (b [ σ ]tm)
    Fσ = arr (arr Axσ (i [ σ ]tm) (i [ σ ]tm)) (j [ σ ]tm) (j [ σ ]tm)
    preσ : Tm → Tm
    preσ w = comp aσ aσ tσ aσ w
    TUσ = arr A₀σ (preσ sσ) (preσ tσ)
    TVσ = arr A₀σ (preσ tσ) (preσ sσ)
    tuσ tvσ tfσ uvσ tutvσ tvtuσ : Tm
    tuσ = lwT 0 1 tσ aσ (u [ σ ]tm) (arr A₀σ sσ tσ)
    tvσ = lwT 0 1 tσ aσ (v [ σ ]tm) (arr A₀σ tσ sσ)
    tfσ = lwT 0 2 tσ aσ (f [ σ ]tm) Fσ
    uvσ = compN 1 (u [ σ ]tm) (arr A₀σ sσ tσ) sσ (v [ σ ]tm)
    tutvσ = compN 1 tuσ TUσ (preσ sσ) tvσ
    tvtuσ = compN 1 tvσ TVσ (preσ tσ) tuσ
    B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 B16 B17 B18 B19 B20 B21 B22 B23 : Bool
    B1 = aσ ==Tm (a′ [ σ ]tm) ; B2 = aσ ==Tm (a″ [ σ ]tm)
    B3 = wt Δ (u [ σ ]tm) ; B4 = wt Δ (v [ σ ]tm) ; B5 = wt Δ (f [ σ ]tm) ; B6 = wt Δ tσ ; B7 = wt Δ sσ
    B8 = eqTy (typeOf Δ tσ) A₀σ ; B9 = eqTy (typeOf Δ (u [ σ ]tm)) (arr A₀σ sσ tσ)
    B10 = eqTy (typeOf Δ (v [ σ ]tm)) (arr A₀σ tσ sσ)
    B11 = (j [ σ ]tm) ==Tm (j′ [ σ ]tm) ; B12 = (j [ σ ]tm) ==Tm idN (i [ σ ]tm) Axσ
    B13 = (i [ σ ]tm) ==Tm (i′ [ σ ]tm)
    B14 = wt Δ uvσ ; B15 = wt Δ tutvσ ; B16 = wt Δ tvtuσ ; B17 = wt Δ tfσ
    B18 = checkEvT ms' tm' Δ uvσ (evSub e₁ σ) ; B19 = checkEvT ms' tm' Δ tutvσ (evSub e₂ σ)
    B20 = checkEvT ms' tm' Δ tvtuσ (evSub e₃ σ) ; B21 = checkEvT ms' tm' Δ tfσ (evSub e₄ σ)
    B22 = wordsOK ms' tm' Δ aσ sσ (wSub ((w₀ , k₀ , c₀ , ε₀) ∷ W′) σ) (wSub ((w₀ , k₀ , c₀ , ε₀) ∷ W′) σ)
    B23 = (c [ σ ]tm) ==Tm lwT 0 2 (w₀ [ σ ]tm) aσ (f [ σ ]tm) Fσ
    goal : T (B1 ∧ B2 ∧ B3 ∧ B4 ∧ B5 ∧ B6 ∧ B7 ∧ B8 ∧ B9 ∧ B10 ∧ B11 ∧ B12 ∧ B13 ∧ B14 ∧ B15 ∧ B16
              ∧ B17 ∧ B18 ∧ B19 ∧ B20 ∧ B21 ∧ B22 ∧ B23)
    goal = ∧-intro {B1} (==Tm-[] a a′ σ q1) (∧-intro {B2} (==Tm-[] a a″ σ q2)
         (∧-intro {B3} (wt-[] sd u q3) (∧-intro {B4} (wt-[] sd v q4) (∧-intro {B5} (wt-[] sd f q5)
         (∧-intro {B6} (wt-[] sd t q6) (∧-intro {B7} (wt-[] sd s q7)
         (∧-intro {B8} (eqTy-[] sd t A₀ q6 q8) (∧-intro {B9} (eqTy-[] sd u (arr A₀ s t) q3 q9)
         (∧-intro {B10} (eqTy-[] sd v (arr A₀ t s) q4 q10)
         (∧-intro {B11} (==Tm-[] j j′ σ q11)
         (∧-intro {B12} (subst (λ z → T ((j [ σ ]tm) ==Tm z)) eid (==Tm-[] j (idN i Ax) σ q12))
         (∧-intro {B13} (==Tm-[] i i′ σ q13)
         (∧-intro {B14} (wtT euv (wt-[] sd uv q14)) (∧-intro {B15} (wtT etutv (wt-[] sd tutv q15))
         (∧-intro {B16} (wtT etvtu (wt-[] sd tvtu q16)) (∧-intro {B17} (wt-[] sd tf q17)
         (∧-intro {B18} (ckT {e = evSub e₁ σ} euv (ih₁ uv q14 q18)) (∧-intro {B19} (ckT {e = evSub e₂ σ} etutv (ih₂ tutv q15 q19))
         (∧-intro {B20} (ckT {e = evSub e₃ σ} etvtu (ih₃ tvtu q16 q20)) (∧-intro {B21} (ih₄ tf q17 q21)
         (∧-intro {B22} (ihW a q22)
         (==Tm-[] c (act w₀) σ q23))))))))))))))))))))))
  clock-[] c u v f t s e₁ e₂ e₃ e₄ W (nothing) _ es ef _ _ _ _ _ ()
  clock-[] c u v f t s e₁ e₂ e₃ e₄ W (just ⋆) _ es ef _ _ _ _ _ ()
  clock-[] c u v f t s e₁ e₂ e₃ e₄ W (just (arr (arr _ _ _) _ _)) _ es ef _ _ _ _ _ ()
  clock-[] c u v f t s e₁ e₂ e₃ e₄ W (just (arr ⋆ _ _)) (nothing) es ef _ _ _ _ _ ()
  clock-[] c u v f t s e₁ e₂ e₃ e₄ W (just (arr ⋆ _ _)) (just ⋆) es ef _ _ _ _ _ ()
  clock-[] c u v f t s e₁ e₂ e₃ e₄ W (just (arr ⋆ _ _)) (just (arr ⋆ _ _)) es ef _ _ _ _ _ ()
  clock-[] c u v f t s e₁ e₂ e₃ e₄ W (just (arr ⋆ _ _)) (just (arr (arr ⋆ _ _) _ _)) es ef _ _ _ _ _ ()
  clock-[] c u v f t s e₁ e₂ e₃ e₄ W (just (arr ⋆ _ _)) (just (arr (arr (arr (arr _ _ _) _ _) _ _) _ _)) es ef _ _ _ _ _ ()
  clock-[] c u v f t s e₁ e₂ e₃ e₄ [] (just (arr ⋆ _ _)) (just (arr (arr (arr ⋆ _ _) _ _) _ _)) es ef _ _ _ _ _ ()


  mutual
    checkEvT-[] : ∀ {t A} e → Γ ⊢tm t ∶ A → T (checkEvT ms tm Γ t e) →
                  T (checkEvT ms' tm' Δ (t [ σ ]tm) (evSub e σ))
    checkEvT-[] {t} {A} jud d p = fst (judgeM-[] closed d sd rs) p
    checkEvT-[] {t} {A} (inv₁ s s′ l r eL eR) d p
      rewrite typeOf-sound d | typeOf-[] sd d = intro₁-[] A p
      where
      intro₁-[] : ∀ A → T (intro₁ ms tm Γ t s s′ l r (just A) eL eR) →
                  T (intro₁ ms' tm' Δ (t [ σ ]tm) (s [ σ ]tm) (s′ [ σ ]tm) (l [ σ ]tm) (r [ σ ]tm)
                       (just (A [ σ ]ty)) (evSub eL σ) (evSub eR σ))
      intro₁-[] (arr ⋆ a b) q =
        introCore {eL = eL} {eR} {evSub eL σ} {evSub eR σ} (arr ⋆ b a) _ _ _ _ _ refl refl refl
          (λ w c → checkEvT-[] eL (snd (wt-sound Γ l w)) c)
          (λ w c → checkEvT-[] eR (snd (wt-sound Γ r w)) c) q
      intro₁-[] ⋆ ()
      intro₁-[] (arr (arr _ _ _) _ _) ()
    checkEvT-[] {t} {A} (inv₂ s s′ l r eL eR) d p
      rewrite typeOf-sound d | typeOf-[] sd d = intro₂-[] A p
      where
      intro₂-[] : ∀ A → T (intro₂ ms tm Γ t s s′ l r (just A) eL eR) →
                  T (intro₂ ms' tm' Δ (t [ σ ]tm) (s [ σ ]tm) (s′ [ σ ]tm) (l [ σ ]tm) (r [ σ ]tm)
                       (just (A [ σ ]ty)) (evSub eL σ) (evSub eR σ))
      intro₂-[] (arr (arr ⋆ X Y) f g) q =
        introCore {eL = eL} {eR} {evSub eL σ} {evSub eR σ} (arr (arr ⋆ X Y) g f) _ _ _ _ _ refl refl refl
          (λ w c → checkEvT-[] eL (snd (wt-sound Γ l w)) c)
          (λ w c → checkEvT-[] eR (snd (wt-sound Γ r w)) c) q
      intro₂-[] ⋆ ()
      intro₂-[] (arr ⋆ _ _) ()
      intro₂-[] (arr (arr (arr _ _ _) _ _) _ _) ()
    checkEvT-[] {t} {A} (invN s s′ l r eL eR) d p
      rewrite typeOf-sound d | typeOf-[] sd d = introN-[] A p
      where
      introN-[] : ∀ A → T (introN ms tm Γ t s s′ l r (just A) eL eR) →
                  T (introN ms' tm' Δ (t [ σ ]tm) (s [ σ ]tm) (s′ [ σ ]tm) (l [ σ ]tm) (r [ σ ]tm)
                       (just (A [ σ ]ty)) (evSub eL σ) (evSub eR σ))
      introN-[] (arr A₁ u w) q =
        introCore {eL = eL} {eR} {evSub eL σ} {evSub eR σ} (arr A₁ w u)
          (arr (arr A₁ w w) (compN (dim A₁) s (arr A₁ w u) w t) (idN w A₁))
          (arr (arr A₁ u u) (compN (dim A₁) t (arr A₁ u w) u s′) (idN u A₁))
          _ _ _ refl eqL eqR
          (λ w c → checkEvT-[] eL (snd (wt-sound Γ l w)) c)
          (λ w c → checkEvT-[] eR (snd (wt-sound Γ r w)) c) q
        where
        eqL : arr (arr A₁ w w) (compN (dim A₁) s (arr A₁ w u) w t) (idN w A₁) [ σ ]ty
            ≡ arr (arr (A₁ [ σ ]ty) (w [ σ ]tm) (w [ σ ]tm))
                  (compN (dim (A₁ [ σ ]ty)) (s [ σ ]tm) (arr (A₁ [ σ ]ty) (w [ σ ]tm) (u [ σ ]tm)) (w [ σ ]tm) (t [ σ ]tm))
                  (idN (w [ σ ]tm) (A₁ [ σ ]ty))
        eqL rewrite compN-[] (dim A₁) s (arr A₁ w u) w t σ | idN-[] w A₁ σ | dim-[] A₁ σ = refl
        eqR : arr (arr A₁ u u) (compN (dim A₁) t (arr A₁ u w) u s′) (idN u A₁) [ σ ]ty
            ≡ arr (arr (A₁ [ σ ]ty) (u [ σ ]tm) (u [ σ ]tm))
                  (compN (dim (A₁ [ σ ]ty)) (t [ σ ]tm) (arr (A₁ [ σ ]ty) (u [ σ ]tm) (w [ σ ]tm)) (u [ σ ]tm) (s′ [ σ ]tm))
                  (idN (u [ σ ]tm) (A₁ [ σ ]ty))
        eqR rewrite compN-[] (dim A₁) t (arr A₁ u w) u s′ σ | idN-[] u A₁ σ | dim-[] A₁ σ = refl
      introN-[] ⋆ ()
    checkEvT-[] {c} (clock u v f t s e₁ e₂ e₃ e₄ W) d p =
      clock-[] c u v f t s e₁ e₂ e₃ e₄ W (typeOf Γ s) (typeOf Γ f) refl refl
        (λ x w q → checkEvT-[] e₁ (snd (wt-sound Γ x w)) q)
        (λ x w q → checkEvT-[] e₂ (snd (wt-sound Γ x w)) q)
        (λ x w q → checkEvT-[] e₃ (snd (wt-sound Γ x w)) q)
        (λ x w q → checkEvT-[] e₄ (snd (wt-sound Γ x w)) q)
        (λ a q → wordsOK-[] a s W W q) p
    checkEvT-[] {coh Θ (arr A₀ a b) γ} (can es) (coh-wf pΘ wΘ aw ok γd) p =
      ∨-case {invC ms Θ A₀ a b UP (subTms γ)} p
        (λ q → ∨-l (subst (λ ts → T (invC ms' Θ A₀ a b UP′ ts)) ets
                      (invC-mono (r-grpd rs) Θ A₀ a b (subTms γ) up q)))
        (λ q → ∨-r {invC ms' Θ A₀ a b UP′ (subTms (γ ∘ σ))} (obj q))
      where
      B : Ty
      B = arr A₀ a b
      UP UP′ : List IP
      UP  = upgrade ms tm Γ (subTms γ) es (judgeSubM ms tm Γ γ)
      UP′ = upgrade ms' tm' Δ (subTms (γ ∘ σ)) (cSub es σ) (judgeSubM ms' tm' Δ (γ ∘ σ))
      ets : mapS (_[ σ ]tm) (subTms γ) ≡ subTms (γ ∘ σ)
      ets = sym (subTms-∘ γ σ)
      up : Pw IP≤ UP UP′
      up = upgrade-[] es (args-∘ σ γd) (judgeSubM-[] closed γd sd rs)
      e : B [ γ ]ty [ σ ]ty ≡ B [ γ ∘ σ ]ty
      e = assoc-ty B γ σ (subst (λ n → ScTy n B) (sym (snd (sub-sc closed γd))) (ty-sc closed aw))
      obj : objRule ms (just (B [ γ ]ty)) ⇒B objRule ms' (just (B [ γ ∘ σ ]ty))
      obj q = subst (λ X → T (objRule ms' (just X))) e (objRule-[] (r-grpd rs) (B [ γ ]ty) q)
    checkEvT-[] {var x} (can es) d ()
    checkEvT-[] {coh Θ ⋆ γ} (can es) d ()
    checkEvT-[] {cst ()} (can es) d p

    upgrade-[] : ∀ es {G G′ js js′} → Pw (ArgR Γ σ) G G′ → Pw IP≤ js js′ →
                 Pw IP≤ (upgrade ms tm Γ G es js) (upgrade ms' tm' Δ G′ (cSub es σ) js′)
    upgrade-[] [] g p = p
    upgrade-[] ((i , e) ∷ es) {G} {G′} g p with nthTm i G | nthTm i G′ | nth-pw i g
    ... | nothing | nothing | none = upgrade-[] es g p
    ... | just a | just .(a [ σ ]tm) | some (refl , (_ , da))
      with checkEvT ms tm Γ a e in ce | checkEvT ms' tm' Δ (a [ σ ]tm) (evSub e σ) in ce′
    ...   | true  | true  = upgrade-[] es g (upInv-mono i p)
    ...   | true  | false = ⊥-elim (subst T ce′ (checkEvT-[] e da (subst T (sym ce) tt)))
    ...   | false | true  = upgrade-[] es g (upInv-up i p)
    ...   | false | false = upgrade-[] es g p

    wordsOK-[] : ∀ a s W ws → T (wordsOK ms tm Γ a s W ws) →
                 T (wordsOK ms' tm' Δ (a [ σ ]tm) (s [ σ ]tm) (wSub W σ) (wSub ws σ))
    wordsOK-[] a s W []                        p = tt
    wordsOK-[] a s W ((w , k , cmp , e) ∷ ws) p =
      ∧-intro (subst (λ m → T (entryOK ms' tm' Δ (a [ σ ]tm) (s [ σ ]tm) (w [ σ ]tm) (cmp [ σ ]tm) (evSub e σ) m))
                     (sym (nthW-sub k W σ))
                     (entryOK-[] a s w cmp e (nthW k W) (∧-fst p)))
              (wordsOK-[] a s W ws (∧-snd {entryOK ms tm Γ a s w cmp e (nthW k W)} p))

    entryOK-[] : ∀ a s w cmp e m → T (entryOK ms tm Γ a s w cmp e m) →
                 T (entryOK ms' tm' Δ (a [ σ ]tm) (s [ σ ]tm) (w [ σ ]tm) (cmp [ σ ]tm) (evSub e σ) (mapM (_[ σ ]tm) m))
    entryOK-[] a s w cmp e nothing   ()
    entryOK-[] a s w cmp e (just w′) p =
      ∧-intro (wt-[] sd w r1) (∧-intro (eqTy-[] sd w (arr ⋆ a a) r1 r2) (∧-intro (wt-[] sd cmp r3)
        (∧-intro (eqTy-[] sd cmp (arr (arr ⋆ a a) w (comp a a w′ a s)) r3 r4)
          (checkEvT-[] e (snd (wt-sound Γ cmp r3)) r5))))
      where
      r1 = ∧-fst p
      p1 = ∧-snd {wt Γ w} p
      r2 = ∧-fst p1
      p2 = ∧-snd {eqTy (typeOf Γ w) (arr ⋆ a a)} p1
      r3 = ∧-fst p2
      p3 = ∧-snd {wt Γ cmp} p2
      r4 = ∧-fst p3
      r5 = ∧-snd {eqTy (typeOf Γ cmp) (arr (arr ⋆ a a) w (comp a a w′ a s))} p3

------------------------------------------------------------------------
-- Substitution with evidence, for the whole evidence layer: evidence
-- over Γ (variable marks only) is carried to evidence over Δ that reads
-- the term marks admitted by the evidence σ supplies for the
-- inv-marked variables.

admissible-ev : ∀ {ms ms' Γ Δ t A σ evs} e → Γ ⊢tm t ∶ A → Δ ⊢sub σ ∶ Γ → EvSub ms ms' Δ σ evs →
                T (checkEv ms Γ t e) → T (checkEvT ms' (Admitted ms' Δ evs) Δ (t [ σ ]tm) (evSub e σ))
admissible-ev e d sd s = checkEvT-[] sd (evResp sd s) e d
