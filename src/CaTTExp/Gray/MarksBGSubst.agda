------------------------------------------------------------------------
-- Substitution preserves the kernel's mark judgments on binder syntax
-- (CaTTExp.Gray.MarksBG): the counterpart of CaTTExp.Gray.MarksBSubst
-- for MarksBG, and of CaTTExp.Gray.MarksGSubst on binder syntax.
--
--   Γ ⊢ t ∶ A,  σ a substitution or renaming into Δ (SubD),
--   σ respects the marks (Resp)   ⇒   judge Γ t ≤ judge Δ (t[σ])
--
-- As in MarksBSubst, derivations are those of the mark-free instance
-- (CaTTExp.Binder.Forget), formerMarks must not see a substitution of
-- the telescope (FormerStable), and the hypothesis on the former
-- clause is that it is monotone in the arguments' judgments and stable
-- under substitution (FormerInvStable). New against MarksBSubst:
-- (OBJ-seg) reads the head's objects through γ, whose images under σ
-- are the images of γ's terms (`subL-∘`); no fuel (no ps*). The term
-- hook (termMarks) must be stable: a mark the hook gives t it gives
-- t[σ] (TermStable).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Signature as Old
import CaTTExp.Binder.Syntax as NSyn
open import CaTTExp.Binder.Embed
open import CaTTExp.Binder.Signature using (Signature)
import CaTTExp.Binder.Forget
import CaTTExp.Binder.Laws
import CaTTExp.Binder.Scoping
import CaTTExp.Binder.SyntaxLemmas
import CaTTExp.Gray.MarksG
import CaTTExp.Gray.MarksGSubst
import CaTTExp.Gray.SupportG

module CaTTExp.Gray.MarksBGSubst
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
open CaTTExp.Gray.MarksG 𝕊₀ cc using (IP; ip; jinv; jps; Fac; fac; fd; fj; fo; grayInv; grayPs; tailN; nthIP; dimOf)
open CaTTExp.Gray.MarksGSubst 𝕊₀ cc (λ _ _ _ _ → true) public using (_⇒B_; IP≤; Pw; []; _∷_; FR)
open CaTTExp.Gray.MarksGSubst 𝕊₀ cc (λ _ _ _ _ → true) using (grayInv-mono; grayPs-mono)
open CaTTExp.Gray.SupportG 𝕊₀ cc using (cohG; opCaseC; cells; homs; topT; objs; Tuple; El)
open import CaTTExp.Gray.MarksBG 𝕊₀ cc bi cellArg formerMarks formerInv termMarks
open import CaTTExp.Gray.DesSideWith 𝕊₀ (CaTTExp.Gray.SupportG.sideG 𝕊₀ cc) bi cellArg using (sideD; dCtx; dTy; dTm)
open CaTTExp.Binder.SyntaxLemmas K B using (assoc-ty; closed-ty; op-[]ty; LC)
open CaTTExp.Binder.Laws 𝕊 using (Closed; BinderLaws)

module Fg = CaTTExp.Binder.Forget 𝕊 sideD
open Fg.F
private
  module Sc = CaTTExp.Binder.Scoping 𝕊 sideD Fg.noMark

------------------------------------------------------------------------
-- Booleans.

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

  ∨-r : ∀ {a b} → T b → T (a ∨ b)
  ∨-r {true}  _ = tt
  ∨-r {false} p = p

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

------------------------------------------------------------------------
-- Syntax under substitution.

dim-[] : ∀ A σ → dim (A [ σ ]ty) ≡ dim A
dim-[] ⋆           σ = refl
dim-[] (arr A _ _) σ = cong suc (dim-[] A σ)

endsTy-[] : ∀ A σ {s t} → endsTy A ≡ just (s , t) → endsTy (A [ σ ]ty) ≡ just (s [ σ ]tm , t [ σ ]tm)
endsTy-[] ⋆                       σ ()
endsTy-[] (arr ⋆ a b)             σ refl = refl
endsTy-[] (arr (arr A s' t') _ _) σ eq   = endsTy-[] (arr A s' t') σ eq

typeOf-sound : ∀ {Γ t A} → Γ ⊢tm t ∶ A → typeOf Γ t ≡ just A
typeOf-sound (var-wf _ eq) = eq
typeOf-sound (coh-wf _ _ _ _ _) = refl
typeOf-sound (cst-wf _ _) = refl
typeOf-sound (bnd-wf _ _ _ _ _) = refl

mapT : (Tm → Tm) → List Tm → List Tm
mapT f []       = []
mapT f (x ∷ xs) = f x ∷ mapT f xs

private
  mapT-++ : ∀ f xs ys → mapT f (xs ++ ys) ≡ mapT f xs ++ mapT f ys
  mapT-++ f []       ys = refl
  mapT-++ f (x ∷ xs) ys = cong (f x ∷_) (mapT-++ f xs ys)

subL-∘ : ∀ γ σ → subL (γ ∘ σ) ≡ mapT (_[ σ ]tm) (subL γ)
subL-∘ ⟨⟩       σ = refl
subL-∘ (γ ,ₛ t) σ =
  trans (cong (_++ (t [ σ ]tm ∷ [])) (subL-∘ γ σ)) (sym (mapT-++ (_[ σ ]tm) (subL γ) (t ∷ [])))

-- (OBJ-k) and (INV⇒PS) are built into `judge` for every term.
inv-objC : ∀ Γ t → objRule Γ (typeOf Γ t) ⇒B jinv (judgeC Γ t)
inv-objC Γ (var x)               p = ∨-r p
inv-objC Γ (bvar _ _)            ()
inv-objC Γ (cst k)               p = p
inv-objC Γ (coh Θ ⋆ γ)           ()
inv-objC Γ (coh Θ (arr A t u) γ) p = ∨-r p
inv-objC Γ (bnd b y Δ ts)        p = ∨-r {minv ∈M formerMarks b y Δ} (∨-r {formerInv Γ b y Δ ts (judgeSub Γ ts)} p)

inv-obj : ∀ Γ t → objRule Γ (typeOf Γ t) ⇒B jinv (judge Γ t)
inv-obj Γ t p = ∨-r {minv ∈M termMarks Γ t} (inv-objC Γ t p)

ps-invC : ∀ Γ t → (jinv (judgeC Γ t) ∧ hdAtLeast 1 (typeOf Γ t)) ⇒B jps (judgeC Γ t)
ps-invC Γ (var x)               p = ∨-r p
ps-invC Γ (bvar _ _)            ()
ps-invC Γ (cst k)               p = p
ps-invC Γ (coh Θ ⋆ γ)           ()
ps-invC Γ (coh Θ (arr A t u) γ) p =
  ∧-intro (∧-snd {fst (cohRules Γ Θ A t u (judgeSub Γ γ) (subL γ)) ∨ objRule Γ (just (arr A t u [ γ ]ty))} p)
          (∨-r {snd (cohRules Γ Θ A t u (judgeSub Γ γ) (subL γ))} (∧-fst p))
ps-invC Γ (bnd b y Δ ts)        p = ∨-r p

ps-inv : ∀ Γ t → (jinv (judge Γ t) ∧ hdAtLeast 1 (typeOf Γ t)) ⇒B jps (judge Γ t)
ps-inv Γ t p =
  ∨-case {minv ∈M termMarks Γ t} (∧-fst p)
    (λ h → ∨-l′ (∨-r {mps ∈M termMarks Γ t} (∧-intro h (∧-snd {jinv (judge Γ t)} p))))
    (λ c → ∨-r {jps (hookIP Γ t)} (ps-invC Γ t (∧-intro c (∧-snd {jinv (judge Γ t)} p))))
  where
  ∨-l′ : ∀ {a b} → T a → T (a ∨ b)
  ∨-l′ {true} _ = tt

------------------------------------------------------------------------
-- Marked substitutions.

-- Stability is asked at locally closed substitutions only (typed
-- substitutions and renamings are: `Resp.r-lc`), so a former clause
-- may read a telescope's bound variables, which such a σ cannot create.
--
-- Marks are only ever read positively (∈M, anyM), so stability is
-- monotone: every predicate some former mark satisfies before the
-- substitution, some former mark satisfies after it. A clause whose
-- marks depend on the telescope's Δ-free terms (T-init reading the
-- sources of operations) can gain marks when σ instantiates a variable.
FormerStableEq : Set
FormerStableEq = ∀ b y Δ σ → LC σ → formerMarks b y (Δ [ σ ]tel) ≡ formerMarks b y Δ

FormerStable : Set
FormerStable = ∀ b y Δ σ → LC σ → ∀ p →
               anyM p (formerMarks b y Δ) ⇒B anyM p (formerMarks b y (Δ [ σ ]tel))

eq⇒stable : FormerStableEq → FormerStable
eq⇒stable e b y Δ σ l p q rewrite e b y Δ σ l = q

∈M-anyM : ∀ m ms → (m ∈M ms) ≡ anyM (m ==M_) ms
∈M-anyM m []       = refl
∈M-anyM m (n ∷ ns) = cong ((m ==M n) ∨_) (∈M-anyM m ns)

∈M-stable : FormerStable → ∀ b y Δ σ → LC σ → ∀ m →
            (m ∈M formerMarks b y Δ) ⇒B (m ∈M formerMarks b y (Δ [ σ ]tel))
∈M-stable fs b y Δ σ l m q =
  subst T (sym (∈M-anyM m (formerMarks b y (Δ [ σ ]tel))))
        (fs b y Δ σ l (m ==M_) (subst T (∈M-anyM m (formerMarks b y Δ)) q))

FormerInvStable : Set
FormerInvStable = ∀ {Γ Δ σ b y Θ ts js js'} → Pw IP≤ js js' →
                  formerInv Γ b y Θ ts js ⇒B formerInv Δ b y (Θ [ σ ]tel) (ts ∘ σ) js'

------------------------------------------------------------------------
-- What the theorem uses of σ (as in MarksBSubst).

record SubD (Γ Δ : Ctx) (σ : Sub) : Set where
  field
    look : ∀ {i A} → Γ ⊢ctx → lookup Γ i ≡ just A → Δ ⊢tm lookupₛ σ i ∶ A [ σ ]ty
    lc   : LC σ
open SubD public

record Resp (Γ Δ : Ctx) (σ : Sub) : Set where
  field
    r-inv  : ∀ x → T (minv ∈M marksAt Γ x) → T (jinv (judge Δ (lookupₛ σ x)))
    r-ps   : ∀ x → T (mps ∈M marksAt Γ x)  → T (jps  (judge Δ (lookupₛ σ x)))
    r-grpd : ∀ h x → T (anyM (grpdLe h) (marksAt Γ x)) → T (isGrpd Δ h (lookupₛ σ x))
    r-trunc : ∀ k x → T (anyM (truncAt k) (marksAt Γ x)) → T (truncOK Δ k (lookupₛ σ x))
    r-lc    : LC σ
open Resp public

------------------------------------------------------------------------
-- (COH) is monotone in μ: F(Δ, μ_γ) with more inverses adjoined keeps
-- every inverse (and every pseudo cell). Here μ is the judgments of the
-- arguments (pointwise IP≤) and the object facts read through the
-- arguments (objAtT); the conclusion holds for any two contexts and
-- argument lists, so it serves substitution (below) and unfolding of
-- sealed heads (notes/opaque-definitions.md §4.3, S76(a)) alike. The
-- core is MarksGSubst's grayInv-mono and grayPs-mono.

module _ {Γ Δ : Ctx} where

  private
    facOf-μ : ∀ cs ts ts′ os g {xs ys} → Pw IP≤ xs ys →
              (∀ o h → objAtT Γ (nthT o ts) h ⇒B objAtT Δ (nthT o ts′) h) →
              Pw FR (facOf Γ cs xs ts os g) (facOf Δ cs ys ts′ os g)
    facOf-μ cs ts ts′ []       g       p q = []
    facOf-μ cs ts ts′ (o ∷ os) []      p q = []
    facOf-μ cs ts ts′ (o ∷ os) (w ∷ g) p q =
      (refl , nth-mono w p , q o) ∷ facOf-μ cs ts ts′ os g p q

  cohRules-μ : ∀ Θ A t u ts ts′ {cs cs′} → Pw IP≤ cs cs′ →
    (∀ o h → objAtT Γ (nthT o ts) h ⇒B objAtT Δ (nthT o ts′) h) →
    (fst (cohRules Γ Θ A t u cs ts) ⇒B fst (cohRules Δ Θ A t u cs′ ts′))
    × (snd (cohRules Γ Θ A t u cs ts) ⇒B snd (cohRules Δ Θ A t u cs′ ts′))
  cohRules-μ Θ A t u ts ts′ p q with dCtx Θ | dTy A | dTm t | dTm u
  ... | just Θ₀ | just A₀ | just t₀ | just u₀ =
        ∨-mono {cohG Θ₀ A₀ t₀ u₀} {_} {cohG Θ₀ A₀ t₀ u₀} (λ x → x)
          (∧-mono {opCaseC Θ₀ A₀ t₀ u₀} {_} {opCaseC Θ₀ A₀ t₀ u₀} (λ x → x)
            (all-same (topT (homs Θ₀)) (λ g → grayInv-mono (facOf-μ (cells Θ₀) ts ts′ (tailN (objs Θ₀)) g p q))))
      , ∧-mono {opCaseC Θ₀ A₀ t₀ u₀} {_} {opCaseC Θ₀ A₀ t₀ u₀} (λ x → x)
            (all-same (topT (homs Θ₀)) (λ g → grayPs-mono (facOf-μ (cells Θ₀) ts ts′ (tailN (objs Θ₀)) g p q)))
  ... | nothing | _       | _       | _       = (λ ()) , (λ ())
  ... | just _  | nothing | _       | _       = (λ ()) , (λ ())
  ... | just _  | just _  | nothing | _       = (λ ()) , (λ ())
  ... | just _  | just _  | just _  | nothing = (λ ()) , (λ ())

-- The term hook is stable: every mark it gives t, it gives t[σ]
-- (for σ locally closed and respecting the marks).
TermStable : Set
TermStable = ∀ {Γ Δ σ} → SubD Γ Δ σ → Resp Γ Δ σ →
             ∀ t m → T (m ∈M termMarks Γ t) → T (m ∈M termMarks Δ (t [ σ ]tm))

private
  ∨-l : ∀ {a b} → T a → T (a ∨ b)
  ∨-l {true} _ = tt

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

module _ (fstab : FormerStable) (tstab : TermStable) {Γ Δ σ} (sd : SubD Γ Δ σ) (r : Resp Γ Δ σ) where

  isGrpd₀-[] : ∀ h c → isGrpd₀ Γ h c ⇒B isGrpd Δ h (c [ σ ]tm)
  isGrpd₀-[] h (var C)        p = r-grpd r h C p
  isGrpd₀-[] h (bnd b y Θ ts) p = ∨-l (fstab b y Θ σ (r-lc r) (grpdLe h) p)
  isGrpd₀-[] h (bvar _ _)     ()
  isGrpd₀-[] h (coh _ _ _)    ()
  isGrpd₀-[] h (cst _)        ()

  hook-[] : ∀ c → (∀ m → T (m ∈M termMarks Γ c) → T (m ∈M termMarks Δ (c [ σ ]tm)))
  hook-[] c = tstab sd r c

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
             Pw FR (facOf Γ cs xs ts os g) (facOf Δ cs ys (mapT (_[ σ ]tm) ts) os g)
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
-- The theorem.

module Theorem (closed : Closed) (laws : BinderLaws) (fstab : FormerStable)
               (fistab : FormerInvStable) (tstab : TermStable) where

  open BinderLaws laws

  private
    lookup-sub : ∀ {Γ Δ σ i A} → Γ ⊢ctx → lookup Γ i ≡ just A →
                 Δ ⊢sub σ ∶ Γ → Δ ⊢tm lookupₛ σ i ∶ A [ σ ]ty
    lookup-sub = Fg.FS.lookup-sub closed laws (λ _ _ _ → tt) (λ _ _ _ → tt) Fg.markVarF

  subD : ∀ {Γ Δ σ} → Δ ⊢sub σ ∶ Γ → SubD Γ Δ σ
  subD sd = record { look = λ w eq → lookup-sub w eq sd ; lc = Sc.sub-lc sd }

  private
    scTyAt : ∀ {m n} A → m ≡ n → T (scTy? m A) → T (scTy? n A)
    scTyAt A refl p = p

  -- the type of an image
  typeOf-[] : ∀ {Γ Δ t A σ} → Γ ⊢tm t ∶ A → SubD Γ Δ σ → typeOf Δ (t [ σ ]tm) ≡ just (A [ σ ]ty)
  typeOf-[] (var-wf w eq) sd = typeOf-sound (look sd w eq)
  typeOf-[] {σ = σ} (coh-wf {A = A₀} {t = t₀} {u = u₀} {σ = γ} p w a ok γd) sd =
    cong just (sym (assoc-ty (arr A₀ t₀ u₀) γ σ (scTyAt (arr A₀ t₀ u₀) (sym (snd (Sc.sub-sc closed laws γd))) (Sc.ty-sc closed laws a))))
  typeOf-[] {σ = σ} (cst-wf {k = c} w v) sd = cong just (sym (closed-ty (ty c) σ (closed c)))
  typeOf-[] {σ = σ} (bnd-wf {b = b} {y = y} {Δ = Θ} {ts = ts} sc lcΘ w ok as) sd =
    cong just (sym (trans (op-[]ty 0 ts (bres b y Θ) σ (SubD.lc sd))
                          (cong (opTy 0 (ts ∘ σ)) (sym (res-stable b y Θ σ (SubD.lc sd) ok)))))

  mutual
    judge-[] : ∀ {Γ Δ t A σ} → Γ ⊢tm t ∶ A → SubD Γ Δ σ → Resp Γ Δ σ →
               IP≤ (judge Γ t) (judge Δ (t [ σ ]tm))
    judge-[] {Γ} {Δ} {t} {A} {σ} td sd r = inv-part , ps-part
      where
      hk : ∀ m → T (m ∈M termMarks Γ t) → T (m ∈M termMarks Δ (t [ σ ]tm))
      hk = tstab sd r t
      core = judgeC-[] td sd r
      hdT : hdAtLeast 1 (typeOf Γ t) ⇒B hdAtLeast 1 (typeOf Δ (t [ σ ]tm))
      hdT q = subst (λ X → T (hdAtLeast 1 X)) (sym (typeOf-[] td sd))
                (hd-[] A σ (subst (λ X → T (hdAtLeast 1 X)) (typeOf-sound td) q))
      inv-part : jinv (judge Γ t) ⇒B jinv (judge Δ (t [ σ ]tm))
      inv-part p = ∨-case {minv ∈M termMarks Γ t} p
        (λ h → ∨-l (hk minv h)) (fst core)
      ps-part : jps (judge Γ t) ⇒B jps (judge Δ (t [ σ ]tm))
      ps-part p = ∨-case {jps (hookIP Γ t)} p
        (λ h → ∨-case {mps ∈M termMarks Γ t} h
          (λ q → ∨-l (∨-l (hk mps q)))
          (λ q → ps-inv Δ (t [ σ ]tm)
                   (∧-intro (∨-l (hk minv (∧-fst q)))
                            (hdT (∧-snd {minv ∈M termMarks Γ t} q)))))
        (snd core)

    judgeC-[] : ∀ {Γ Δ t A σ} → Γ ⊢tm t ∶ A → SubD Γ Δ σ → Resp Γ Δ σ →
                IP≤ (judgeC Γ t) (judge Δ (t [ σ ]tm))
    judgeC-[] {Γ} {Δ} {var x} {A} {σ} (var-wf w eq) sd r =
      inv-part , ps-part
      where
      s-wf : Δ ⊢tm lookupₛ σ x ∶ A [ σ ]ty
      s-wf = look sd w eq
      ty-s : typeOf Δ (lookupₛ σ x) ≡ just (A [ σ ]ty)
      ty-s = typeOf-sound s-wf
      obj : objRule Γ (lookup Γ x) ⇒B jinv (judge Δ (lookupₛ σ x))
      obj p = inv-obj Δ (lookupₛ σ x)
                (subst (λ m → T (objRule Δ m)) (sym ty-s)
                  (objRule-[] fstab tstab sd r A (subst (λ m → T (objRule Γ m)) eq p)))
      inv-part : jinv (judgeC Γ (var x)) ⇒B jinv (judge Δ (lookupₛ σ x))
      inv-part p = ∨-case {minv ∈M marksAt Γ x} p (r-inv r x) obj
      ps-part : jps (judgeC Γ (var x)) ⇒B jps (judge Δ (lookupₛ σ x))
      ps-part p = ∨-case {mps ∈M marksAt Γ x} p (r-ps r x) λ q →
        ps-inv Δ (lookupₛ σ x)
          (∧-intro (inv-part (∧-fst q))
            (subst (λ m → T (hdAtLeast 1 m)) (sym ty-s)
              (hd-[] A σ (subst (λ m → T (hdAtLeast 1 m)) eq
                (∧-snd {(minv ∈M marksAt Γ x) ∨ objRule Γ (lookup Γ x)} q)))))
    judgeC-[] {Γ} {Δ} {coh Θ (arr A t u) γ} {_} {σ} (coh-wf p w a ok γd) sd r =
      (λ q → ∨-r {jinv (hookIP Δ (coh Θ B′ (γ ∘ σ)))} (inv-part q)) ,
      (λ q → ∨-r {jps (hookIP Δ (coh Θ B′ (γ ∘ σ)))} (ps-part q))
      where
      B′ : Ty
      B′ = arr A t u
      pw : Pw IP≤ (judgeSub Γ γ) (judgeSub Δ (γ ∘ σ))
      pw = judgeSub-[] γd sd r
      e : B′ [ γ ]ty [ σ ]ty ≡ B′ [ γ ∘ σ ]ty
      e = assoc-ty B′ γ σ (scTyAt B′ (sym (snd (Sc.sub-sc closed laws γd))) (Sc.ty-sc closed laws a))
      ets : mapT (_[ σ ]tm) (subL γ) ≡ subL (γ ∘ σ)
      ets = sym (subL-∘ γ σ)
      cm = cohRules-mono fstab tstab sd r Θ A t u (subL γ) pw
      invS : fst (cohRules Γ Θ A t u (judgeSub Γ γ) (subL γ)) ⇒B fst (cohRules Δ Θ A t u (judgeSub Δ (γ ∘ σ)) (subL (γ ∘ σ)))
      invS q = subst (λ ts → T (fst (cohRules Δ Θ A t u (judgeSub Δ (γ ∘ σ)) ts))) ets (fst cm q)
      psS : snd (cohRules Γ Θ A t u (judgeSub Γ γ) (subL γ)) ⇒B snd (cohRules Δ Θ A t u (judgeSub Δ (γ ∘ σ)) (subL (γ ∘ σ)))
      psS q = subst (λ ts → T (snd (cohRules Δ Θ A t u (judgeSub Δ (γ ∘ σ)) ts))) ets (snd cm q)
      obj : objRule Γ (just (B′ [ γ ]ty)) ⇒B objRule Δ (just (B′ [ γ ∘ σ ]ty))
      obj q = subst (λ X → T (objRule Δ (just X))) e (objRule-[] fstab tstab sd r (B′ [ γ ]ty) q)
      inv-part : jinv (judgeC Γ (coh Θ B′ γ)) ⇒B jinv (judgeC Δ (coh Θ B′ (γ ∘ σ)))
      inv-part = ∨-mono invS obj
      hdS : hdAtLeast 1 (just (B′ [ γ ]ty)) ⇒B hdAtLeast 1 (just (B′ [ γ ∘ σ ]ty))
      hdS q = subst (λ X → T (hdAtLeast 1 (just X))) e (hd-[] (B′ [ γ ]ty) σ q)
      ps-part : jps (judgeC Γ (coh Θ B′ γ)) ⇒B jps (judgeC Δ (coh Θ B′ (γ ∘ σ)))
      ps-part = ∧-mono hdS (∨-mono psS inv-part)
    judgeC-[] {Γ} {Δ} {cst c} {_} {σ} (cst-wf w v) sd r =
      (λ q → ∨-r {jinv (hookIP Δ (cst c))} (inv-part q)) ,
      (λ q → ∨-r {jps (hookIP Δ (cst c))} (∧-mono inv-part (λ q → q) q))
      where
      A′ = ty c
      e : A′ [ σ ]ty ≡ A′
      e = closed-ty A′ σ (closed c)
      inv-part : objRule Γ (just A′) ⇒B objRule Δ (just A′)
      inv-part q = subst (λ X → T (objRule Δ (just X))) e (objRule-[] fstab tstab sd r A′ q)
    judgeC-[] {Γ} {Δ} {bnd b y Θ ts} {_} {σ} (bnd-wf sc lcΘ w ok as) sd r =
      (λ q → ∨-r {jinv (hookIP Δ (bnd b y (Θ [ σ ]tel) (ts ∘ σ)))} (inv-part q)) ,
      (λ q → ∨-r {jps (hookIP Δ (bnd b y (Θ [ σ ]tel) (ts ∘ σ)))} (ps-part q))
      where
      ms = formerMarks b y Θ
      ms′ = formerMarks b y (Θ [ σ ]tel)
      lσ = SubD.lc sd
      A′  = opTy 0 ts (bres b y Θ)
      A″ = opTy 0 (ts ∘ σ) (bres b y (Θ [ σ ]tel))
      e : A′ [ σ ]ty ≡ A″
      e = trans (op-[]ty 0 ts (bres b y Θ) σ lσ) (cong (opTy 0 (ts ∘ σ)) (sym (res-stable b y Θ σ lσ ok)))
      fi : formerInv Γ b y Θ ts (judgeSub Γ ts) ⇒B formerInv Δ b y (Θ [ σ ]tel) (ts ∘ σ) (judgeSub Δ (ts ∘ σ))
      fi = fistab (argsSub-[] as sd r)
      inv-part : ((minv ∈M ms) ∨ formerInv Γ b y Θ ts (judgeSub Γ ts) ∨ objRule Γ (just A′)) ⇒B
                 ((minv ∈M ms′) ∨ formerInv Δ b y (Θ [ σ ]tel) (ts ∘ σ) (judgeSub Δ (ts ∘ σ)) ∨ objRule Δ (just A″))
      inv-part = ∨-mono {minv ∈M ms} {_} {minv ∈M ms′} (∈M-stable fstab b y Θ σ lσ minv) (∨-mono fi (λ q → subst (λ X → T (objRule Δ (just X))) e (objRule-[] fstab tstab sd r A′ q)))
      hdS : hdAtLeast 1 (just A′) ⇒B hdAtLeast 1 (just A″)
      hdS q = subst (λ X → T (hdAtLeast 1 (just X))) e (hd-[] A′ σ q)
      ps-part : ((mps ∈M ms) ∨ (((minv ∈M ms) ∨ formerInv Γ b y Θ ts (judgeSub Γ ts) ∨ objRule Γ (just A′)) ∧ hdAtLeast 1 (just A′))) ⇒B
                ((mps ∈M ms′) ∨ (((minv ∈M ms′) ∨ formerInv Δ b y (Θ [ σ ]tel) (ts ∘ σ) (judgeSub Δ (ts ∘ σ)) ∨ objRule Δ (just A″)) ∧ hdAtLeast 1 (just A″)))
      ps-part = ∨-mono {mps ∈M ms} {_} {mps ∈M ms′} (∈M-stable fstab b y Θ σ lσ mps) (∧-mono inv-part hdS)

    judgeSub-[] : ∀ {Γ Δ Θ γ σ} → Γ ⊢sub γ ∶ Θ → SubD Γ Δ σ → Resp Γ Δ σ →
                  Pw IP≤ (judgeSub Γ γ) (judgeSub Δ (γ ∘ σ))
    judgeSub-[] (⟨⟩-wf _)      sd r = []
    judgeSub-[] (,-wf γd td _) sd r = pw-++ (judgeSub-[] γd sd r) (judge-[] td sd r ∷ [])

    argsSub-[] : ∀ {Γ Δ Θ ts σ} → Γ ⊢args ts ∶ Θ → SubD Γ Δ σ → Resp Γ Δ σ →
                 Pw IP≤ (judgeSub Γ ts) (judgeSub Δ (ts ∘ σ))
    argsSub-[] (⟨⟩-a _)      sd r = []
    argsSub-[] (,-a as td _) sd r = pw-++ (argsSub-[] as sd r) (judge-[] td sd r ∷ [])
