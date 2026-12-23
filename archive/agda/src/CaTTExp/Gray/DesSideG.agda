------------------------------------------------------------------------
-- The kernel's side condition (variable form: SupportG's sideG at the
-- Var-shaped coherence clause ccV, Gray.CohCaseVarSound) accepts the
-- coherences in DES's result types, in every dimension: the side
-- hypotheses of the kernel's presupposition for the DES instance
-- (CaTTExp.Binder.DesPresup), on binder syntax (Gray.DesSideWith),
-- over pure syntax.
--
--   comp-BKG n : sideG (BK n 0) (aL n) (var 2n) (var (zK n 0))
--   id-DskG n  : sideG (Dsk n)  (aL n) (var 2n) (var 2n)
--   side-comp n, side-id n : the same through sideD on DES's heads.
--
-- The counterpart of Gray.DesSideL (full-support side condition).
--
-- Composite. For n = 0 by evaluation. For n ≥ 1 the full-support
-- proof already gives the operation case in generator form
-- (Gray.WhiskerSide.gop-BK0). The variable-form operation case differs
-- in two ways, both harmless here: it compares closures
-- (sameDownClosure), which agree with the generator comparisons in a
-- pasting context (Gray.Graded.PsSide); and its support function
-- dispatches on cc, which does not matter since both sides and every
-- term of aL n are variables (`supp-var`).
--
-- Identity. For n = 0 by evaluation (operation case at ⋆). For n ≥ 1
-- the coherence case ccV holds: endpoints as for full support; the two
-- closed supports are equal (t = u); and they are var-full, since the
-- top cell of the disk uses every variable (Binder.DesSideCatt.coh-Dsk)
-- and every non-object variable of t : A is used by ↓supp(t : A)
-- (CohCaseVarSound.var-used, Lemma 4.2).
------------------------------------------------------------------------
module CaTTExp.Gray.DesSideG where

open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Gray.Pure hiding (Tuple)
open import CaTTExp.GrayCtx.Natural using (dbl; aL)
import CaTTExp.Derived as D
open D using (BK; zK; Dsk)
import CaTTExp.Subst as SubstM
open import CaTTExp.Gray.Cover using (Any; here; there; T-All; All-T; ∧-in; ∨-inl; ∨-inr)
open import CaTTExp.Gray.SetFacts ∅ using (_∈ᴺ_; anyS⇐; upto⇒)
open import CaTTExp.Gray.DownAgree ∅ using (memT-complete)
open import CaTTExp.Gray.CohCaseVarSound using (ccV; var-used; module SV; module TV)
import CaTTExp.Gray.Graded ∅ as Gr
open import CaTTExp.Strict.L using (psInv)
open import CaTTExp.Strict.Hyp using (inv-gr)
open import CaTTExp.Gray.WhiskerSide using (gop-BK0)
open import CaTTExp.Gray.WhiskerSigma using (Σ-Dsk)
open import CaTTExp.Gray.SingleHom ∅ using (objsΣ)
open import CaTTExp.Suspension ∅ using (Σctx)
open import CaTTExp.Binder.DesSideCatt P.∅ using (coh-Dsk)

------------------------------------------------------------------------
-- Supports of variables at variable towers do not see cc.

data VarsTy : Ty → Set where
  v⋆   : VarsTy ⋆
  varr : ∀ {A a b} → VarsTy A → VarsTy (arr A (var a) (var b))

aL-vars : ∀ n → VarsTy (aL n)
aL-vars zero    = v⋆
aL-vars (suc n) = varr (aL-vars n)

suppTy-var : ∀ {A} → VarsTy A → SV.suppTy A ≡ suppTy A
suppTy-var v⋆                = refl
suppTy-var (varr {a = a} {b} v⋆)       = refl
suppTy-var (varr {a = a} {b} (varr {A} {c} {d} w)) =
  cong (λ X → X ++ (((a ∷ []) ∷ []) ++ ((b ∷ []) ∷ []))) (suppTy-var (varr {A} {c} {d} w))

supp-var : ∀ v {A} → VarsTy A → SV.supp (var v) A ≡ supp (var v) A
supp-var v w = cong (((v ∷ []) ∷ []) ++_) (suppTy-var w)

------------------------------------------------------------------------
-- Composite heads.

private
  T∧ : ∀ {a b} → T (a ∧ b) → T a × T b
  T∧ {true} p = tt , p

opC-BK : ∀ k → T (SV.opCaseC (BK (suc k) 0) (aL (suc k)) (var (dbl (suc k))) (var (zK (suc k) 0)))
opC-BK k =
  let (ok , r1) = T∧ {endsOK Θ A} o
      (dA , r2) = T∧ {dim A ==ℕ dimK hs} r1
      (st , su) = T∧ {sameDown Θ (supp t A) (bdryT false hs)} r2
  in ∧-in ok (∧-in dA (∧-in (cl (dbl (suc k)) {bdryT false hs} (PS.op-t st)) (cl (zK (suc k) 0) {bdryT true hs} (PS.op-u su))))
  where
  Θ = BK (suc k) 0
  A = aL (suc k)
  hs = homs Θ
  t = var (dbl (suc k))
  u = var (zK (suc k) 0)
  o : T (opCase Θ A t u)
  o = gop-BK0 k
  module PS = Gr.PsSide Θ (inv-gr (psInv (D.BK-ps (suc k) 0))) (aL k) (var (dbl k)) (var (suc (dbl k))) t u
  cl : ∀ v {R} → T (sameDownClosure Θ (supp (var v) A) R) → T (sameDownClosure Θ (SV.supp (var v) A) R)
  cl v {R} p = subst (λ S → T (sameDownClosure Θ S R)) (sym (supp-var v (aL-vars (suc k)))) p

comp-BKG : ∀ n → T (SV.sideG (BK n 0) (aL n) (var (dbl n)) (var (zK n 0)))
comp-BKG zero    = tt
comp-BKG (suc k) = ∨-inr {SV.cohG (BK (suc k) 0) (aL (suc k)) (var (dbl (suc k))) (var (zK (suc k) 0))} (opC-BK k)

------------------------------------------------------------------------
-- Identity heads.

open import CaTTExp.Gray.VarFull ∅ using (usesVar; isObj; varFull)

private
  ≈T-refl : ∀ X → T (≈T X X)
  ≈T-refl X = ∧-in sub sub
    where
    sub : T (⊆T X X)
    sub = T-All (λ x → memT x X) X (λ {x} m → memT-complete x X m)

  lookup-just : ∀ Γ i → T (i <ℕ len Γ) → Σ Ty (λ B → lookup Γ i ≡ just B)
  lookup-just ε i ()
  lookup-just (Γ ▸ A) i lt with i ==ℕ len Γ in e
  ... | true  = A , refl
  ... | false = lookup-just Γ i (lt-pred i (len Γ) lt e)
    where
    lt-pred : ∀ i n → T (i <ℕ suc n) → (i ==ℕ n) ≡ false → T (i <ℕ n)
    lt-pred zero    zero    _  ()
    lt-pred zero    (suc n) _  _ = tt
    lt-pred (suc i) zero    () _
    lt-pred (suc i) (suc n) lt e = lt-pred i n lt e

  any-++r : ∀ {A : Set} {P : A → Set} xs {ys} → Any P ys → Any P (xs ++ ys)
  any-++r []       m = m
  any-++r (x ∷ xs) m = there (any-++r xs m)

  any-++l : ∀ {A : Set} {P : A → Set} {xs} ys → Any P xs → Any P (xs ++ ys)
  any-++l ys (here p)  = here p
  any-++l ys (there m) = there (any-++l ys m)

  entries-in : ∀ Γ i {B} → lookup Γ i ≡ just B → Any ((i , B) ≡_) (entries Γ)
  entries-in ε i ()
  entries-in (Γ ▸ A) i eq with i ==ℕ len Γ in e
  entries-in (Γ ▸ A) i refl | true with ==ℕ-sound i (len Γ) (subst T (sym e) tt)
  ... | refl = any-++r (entries Γ) (here refl)
  entries-in (Γ ▸ A) i eq | false = any-++l _ (entries-in Γ i eq)

  filter-in : ∀ (p : Nat × Ty → Bool) xs {x} → Any (x ≡_) xs → T (p x) → Any (x ≡_) (filter p xs)
  filter-in p (y ∷ ys) (here refl) px with p y
  ... | true  = here refl
  filter-in p (y ∷ ys) (there m) px with p y
  ... | true  = there (filter-in p ys m px)
  ... | false = filter-in p ys m px

  map-fst : ∀ (xs : List (Nat × Ty)) {i B} → Any ((i , B) ≡_) xs → Any (λ j → T (i ==ℕ j)) (map fst xs)
  map-fst (x ∷ xs) {i} (here refl) = here (==ℕ-refl i)
  map-fst (x ∷ xs) (there m) = there (map-fst xs m)

  obj : ∀ Γ i → lookup Γ i ≡ just ⋆ → T (isObj Γ i)
  obj Γ i eq = anyS⇐ (λ j → i ==ℕ j) (objs Γ)
                 (map-fst _ (filter-in (λ e → isStar (snd e)) (entries Γ) (entries-in Γ i eq) tt))

  down-in : ∀ n i → T (i <ℕ n) → Any (i ≡_) (downFrom n)
  down-in zero    i ()
  down-in (suc n) i lt with i ==ℕ n in e
  ... | true  = here (==ℕ-sound i n (subst T (sym e) tt))
  ... | false = there (down-in n i (lt-pred′ i n lt e))
    where
    lt-pred′ : ∀ i n → T (i <ℕ suc n) → (i ==ℕ n) ≡ false → T (i <ℕ n)
    lt-pred′ zero    zero    _  ()
    lt-pred′ zero    (suc n) _  _ = tt
    lt-pred′ (suc i) zero    () _
    lt-pred′ (suc i) (suc n) lt e = lt-pred′ i n lt e

  elem-sound : ∀ i ys → T (elem i ys) → i ∈ᴺ ys
  elem-sound i (y ∷ ys) p with i ==ℕ y in e
  ... | true  = here (==ℕ-sound i y (subst T (sym e) tt))
  ... | false = there (elem-sound i ys p)

-- A cell that uses every variable of a pasting context has var-full
-- closed support.
var-full : ∀ Γ A′ {t A} → TV._⊢ps (Γ ▸ A′) → TV._⊢tm_∶_ (Γ ▸ A′) t A →
           T (⊆? (varsCtx (Γ ▸ A′)) (fvTmTy t A)) → T (varFull (Γ ▸ A′) (SV.supp t A))
var-full Γ A′ {t} {A} P d sub =
  T-All (λ i → isObj Θ i ∨ usesVar i (down Θ (SV.supp t A))) (upto (len Γ)) each
  where
  Θ = Γ ▸ A′
  each : ∀ {i} → Any (i ≡_) (upto (len Γ)) → T (isObj Θ i ∨ usesVar i (down Θ (SV.supp t A)))
  each {i} m with lookup-just Θ i (upto⇒ i (len Γ) m)
  ... | ⋆ , eq = ∨-inl {isObj Θ i} (obj Θ i eq)
  ... | arr B s s′ , eq =
    ∨-inr {isObj Θ i}
      (var-used P d (elem-sound i (fvTmTy t A) (All-T (λ x → elem x (fvTmTy t A)) (varsCtx Θ) sub
                                                  (down-in (len Θ) i (upto⇒ i (len Γ) m))))
                (λ e → nope (trans (sym eq) e)))
    where
    nope : just (arr B s s′) ≡ just ⋆ → ⊥
    nope ()

private
  closedV : SubstM.Closed ∅ SV.sideG
  closedV ()

open import CaTTExp.DerivedWithBase SV.sideG closedV using (ps-wf)

private
  endsTy-aL : ∀ m → endsTy (aL (suc m)) ≡ just (var 0 , var 1)
  endsTy-aL zero    = refl
  endsTy-aL (suc m) = endsTy-aL m

  ends-Dsk : ∀ k → T (endsOK (Dsk (suc k)) (aL (suc k)))
  ends-Dsk k = subst (λ Γ → T (endsOK Γ (aL (suc k)))) (Σ-Dsk k) ok
    where
    ok : T (endsOK (Σctx (Dsk k)) (aL (suc k)))
    ok rewrite endsTy-aL k | objsΣ (Dsk k) = tt

id-DskG : ∀ n → T (SV.sideG (Dsk n) (aL n) (var (dbl n)) (var (dbl n)))
id-DskG zero    = tt
id-DskG (suc k) =
  ∨-inl {SV.cohG (Dsk (suc k)) (aL (suc k)) t t}
    (∧-in (ends-Dsk k) (∧-in (≈T-refl (down (Dsk (suc k)) S)) (∧-in vf vf)))
  where
  t = var (dbl (suc k))
  S = SV.supp t (aL (suc k))
  PΘ : Dsk (suc k) ⊢ps
  PΘ = ps (snd (D.toStar (suc k) (dbl (suc k)) (D.dsk-ps (suc k))))
  ic = coh-Dsk (suc k)
  sub : T (⊆? (varsCtx (Dsk (suc k))) (fvTmTy t (aL (suc k))))
  sub = ∧-snd {⊆? (fvTmTy t (aL (suc k))) (varsCtx (Dsk (suc k)))}
          (∧-fst {≈? (fvTmTy t (aL (suc k))) (varsCtx (Dsk (suc k)))} ic)
  vf : T (varFull (Dsk (suc k)) S)
  vf = var-full (D.Sph (suc k)) (aL (suc k)) PΘ (snd (ps-wf (D.dsk-ps (suc k)))) sub
