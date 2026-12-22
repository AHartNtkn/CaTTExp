------------------------------------------------------------------------
-- The marked residual A\ᵐC and its heads, with gap marks (spec §8.1
-- "Gap marks" and the (GB-evm) row; notes/groupoid-core.md §1.11, Agda
-- step 2; ledger S40(j), S64(c⁗)(v)).
--
-- Multimaps (S₀, …, S_{k−1} ▸ Z) are maps ⟪S₀ … S_{k−1}⟫ → Z
-- (CaTTExp.Binder.BrepMM). Beside BrepMM's formers (old BREP, the list
-- former, the slot action `act`, residual BREP, (DES)) this signature
-- has one family of heads `mr`, all with empty telescope and their
-- data as arguments (A = bvar 0 0, C = bvar 0 1, Φ = bvar 0 2 … n+1):
--
--   mAll      (A C : ⋆) ⊢ A\ᵐC : ⋆
--   mEv       (A C : ⋆) ⊢ e^m : ⟪A, A\ᵐC⟫ → C        former mark gap 0 1 1
--   mLam n    (A C Φ : ⋆) (c : ⟪A, Φ⟫ → C  marked mix(A|Φ) = gap 0 1 n)
--               ⊢ Λ^m c : ⟪Φ⟫ → A\ᵐC
--   mBeta n   same arguments ⊢ β : ⟪A, Λ^m c⟫ ; e^m ⇒ c     (mBetaI: back)
--   mEta n    (A C Φ : ⋆) (f : ⟪Φ⟫ → A\ᵐC)
--               ⊢ η : Λ^m(⟪A, f⟫ ; e^m) ⇒ f              (mEtaI: back)
--
-- The body of Λ^m is an argument, not a telescope tag, so its gap mark
-- is a marked entry of the arity and the checker certifies it (the
-- substitution's marksOK). The mark judgment `mixMark` here is
-- CaTTExp.Binder.GapMark's (rule (MARK) and the closure clause under
-- one-slot cuts ⟪L, f, R⟫ ; g), restated for this former type, plus
-- the *former* clause: e^m carries gap 0 1 1. The Λ^m argument of η's
-- type, ⟪A, f⟫ ; e^m, gets gap 0 1 n from e^m's mark by the closure
-- clause (a cut of n inputs into the one-input block Q); this is
-- checked by refl in CaTTExp.Binder.MixResidualExamples.
--
-- PROVED: mixMark is stable under substitution and renaming without
-- typing, so it satisfies MarkSub, MarkRen and MarkVar.
--
-- NOT ENCODED HERE: the inverse laws of β^m and η^m (the pairs are
-- formers in both directions, with no cells between their composites),
-- higher cells (Λ^m on cell bodies), the heads at L, R ≠ [] (curried
-- into the target), j_m, (×-out), C1′, (MIX-intro), (MIX-refl), the
-- target, source and cells clauses of gap marks, and the evidence forms
-- of spec §8.1. The heads' result types are not checked to be well
-- formed by the kernel; the examples check them by `infer`. The former
-- mark of e^m is read syntactically on the node (any arguments), as
-- the closure clause is; marks are meaningful only on typed terms.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepMM
import CaTTExp.Binder.Des as Des

module CaTTExp.Binder.MixResidual where

------------------------------------------------------------------------
-- Formers.

data MK : Set where
  mAll mEv mLam mBeta mBetaI mEta mEtaI : MK

mcode : MK → Nat
mcode mAll   = 0
mcode mEv    = 1
mcode mLam   = 2
mcode mBeta  = 3
mcode mBetaI = 4
mcode mEta   = 5
mcode mEtaI  = 6

private
  mdecode : Nat → MK
  mdecode 0 = mAll
  mdecode 1 = mEv
  mdecode 2 = mLam
  mdecode 3 = mBeta
  mdecode 4 = mBetaI
  mdecode 5 = mEta
  mdecode _ = mEtaI

  mdecode-code : ∀ k → mdecode (mcode k) ≡ k
  mdecode-code mAll   = refl
  mdecode-code mEv    = refl
  mdecode-code mLam   = refl
  mdecode-code mBeta  = refl
  mdecode-code mBetaI = refl
  mdecode-code mEta   = refl
  mdecode-code mEtaI  = refl

  T∧ : ∀ {a b} → T (a ∧ b) → T a × T b
  T∧ {true} p = tt , p

data XF : Set where
  mm : MF → XF            -- BrepMM's formers
  mr : MK → Nat → XF      -- the \ᵐ heads, with n = |Φ|

_==XF_ : XF → XF → Bool
mm a   ==XF mm b   = a ==MF b
mr k n ==XF mr l m = (mcode k ==ℕ mcode l) ∧ (n ==ℕ m)
_      ==XF _      = false

==XF-sound : ∀ x y → T (x ==XF y) → x ≡ y
==XF-sound (mm a) (mm b) h = cong mm (==MF-sound a b h)
==XF-sound (mr k n) (mr l m) h =
  let (h₁ , h₂) = T∧ {mcode k ==ℕ mcode l} h in
  cong₂ mr (trans (sym (mdecode-code k))
                  (trans (cong mdecode (==ℕ-sound _ _ h₁)) (mdecode-code l)))
           (==ℕ-sound n m h₂)

limXF : XF → Maybe P.Ctx
limXF (mm x) = limMF x
limXF _      = nothing

lstXF : XF → Maybe Nat
lstXF (mm x) = lstMF x
lstXF _      = nothing

resXF : XF → Maybe Bool
resXF (mm x) = resMF x
resXF _      = nothing

------------------------------------------------------------------------
-- The construction.

module XConstruction (K : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx) where

  open Syntax K XF
  open MMConstructionG K XF _==K_ ==K-sound _==XF_ ==XF-sound
         (λ b → mm (old b)) (λ k → mm (lst k)) (λ a n b → mm (act a n b))
         (λ k s n → mm (rsd k s n)) top? shape limXF lstXF resXF public
  module D = Des.DesConstruction K XF (λ d → mm (dz d))

  subOf : List Tm → Sub
  subOf xs = go ⟨⟩ xs
    where
    go : Sub → List Tm → Sub
    go acc []       = acc
    go acc (y ∷ ys) = go (acc ,ₛ y) ys

  -- f then g, for f : A → B, g : B → C.
  cmp : Tm → Tm → Tm → Tm → Tm → Tm
  cmp A B C f g = comp f (arr ⋆ A B) C g

  ----------------------------------------------------------------------
  -- The heads as terms at given arguments.

  allT : Tm → Tm → Tm
  allT A C = bnd (mr mAll 0) 0 ε (subOf (A ∷ C ∷ []))

  evT : Tm → Tm → Tm
  evT A C = bnd (mr mEv 0) 0 ε (subOf (A ∷ C ∷ []))

  lamT : Tm → Tm → List Tm → Tm → Tm
  lamT A C Φ c = bnd (mr mLam (lengthL Φ)) 0 ε (subOf (A ∷ C ∷ Φ ++ c ∷ []))

  -- ⟪A, f⟫ ; e^m, for f : ⟪Φ⟫ → A\ᵐC.
  appT : Tm → Tm → List Tm → Tm → Tm
  appT A C Φ f = cmp (lstT (A ∷ Φ)) (lstT (A ∷ allT A C ∷ [])) C
                     (actT (A ∷ []) Φ (allT A C) [] f) (evT A C)

  ----------------------------------------------------------------------
  -- Arities and results (arguments are bvar 0 i).

  private
    Av Cv : Tm
    Av = bvar 0 0
    Cv = bvar 0 1

    Φv : Nat → List Tm
    Φv n = bvRange 2 n

    bodyTy : Nat → Ty
    bodyTy n = arr ⋆ (lstT (Av ∷ Φv n)) Cv

    funTy : Nat → Ty
    funTy n = arr ⋆ (lstT (Φv n)) (allT Av Cv)

  mrSide : MK → Nat → Nat → Ctx → Bool
  mrSide mAll n y Tel = (y ==ℕ 0) ∧ isε Tel ∧ (n ==ℕ 0)
  mrSide mEv  n y Tel = (y ==ℕ 0) ∧ isε Tel ∧ (n ==ℕ 0)
  mrSide _    n y Tel = (y ==ℕ 0) ∧ isε Tel

  mrArgs : MK → Nat → Ctx
  mrArgs mAll   n = objs 2
  mrArgs mEv    n = objs 2
  mrArgs mLam   n = objs (2 + n) ▸[ mmix (gap 0 1 n) ∷ [] ] bodyTy n
  mrArgs mBeta  n = mrArgs mLam n
  mrArgs mBetaI n = mrArgs mLam n
  mrArgs mEta   n = objs (2 + n) ▸ funTy n
  mrArgs mEtaI  n = mrArgs mEta n

  mrRes : MK → Nat → Ty
  mrRes mAll   n = ⋆
  mrRes mEv    n = arr ⋆ (lstT (Av ∷ allT Av Cv ∷ [])) Cv
  mrRes mLam   n = funTy n
  mrRes mBeta  n = arr (bodyTy n) (appT Av Cv (Φv n) (lamT Av Cv (Φv n) (bvar 0 (2 + n)))) (bvar 0 (2 + n))
  mrRes mBetaI n = arr (bodyTy n) (bvar 0 (2 + n)) (appT Av Cv (Φv n) (lamT Av Cv (Φv n) (bvar 0 (2 + n))))
  mrRes mEta   n = arr (funTy n) (lamT Av Cv (Φv n) (appT Av Cv (Φv n) (bvar 0 (2 + n)))) (bvar 0 (2 + n))
  mrRes mEtaI  n = arr (funTy n) (bvar 0 (2 + n)) (lamT Av Cv (Φv n) (appT Av Cv (Φv n) (bvar 0 (2 + n))))

  xSide : XF → Nat → Ctx → Bool
  xSide (mm (old b))      y Tel = side b y Tel
  xSide (mm (lst k))      y Tel = lstSide k y Tel
  xSide (mm (act a n b))  y Tel = actSide a n b y Tel
  xSide (mm (rsd k sh n)) y Tel = rside k sh n y Tel
  xSide (mm (dz d))       y Tel = D.side d y Tel
  xSide (mr k n)          y Tel = mrSide k n y Tel

  xArgs : XF → Nat → Ctx → Ctx
  xArgs (mm (old b))      y Tel = args b y Tel
  xArgs (mm (lst k))      y Tel = objs k
  xArgs (mm (act a n b))  y Tel = actArgs a n b
  xArgs (mm (rsd k sh n)) y Tel = rargs k sh n y Tel
  xArgs (mm (dz d))       y Tel = D.args d y Tel
  xArgs (mr k n)          y Tel = mrArgs k n

  xRes : XF → Nat → Ctx → Ty
  xRes (mm (old b))      y Tel = res b y Tel
  xRes (mm (lst k))      y Tel = ⋆
  xRes (mm (act a n b))  y Tel = actRes a n b
  xRes (mm (rsd k sh n)) y Tel = rres k sh n y Tel
  xRes (mm (dz d))       y Tel = D.res d y Tel
  xRes (mr k n)          y Tel = mrRes k n

------------------------------------------------------------------------
-- The signature.

record XBase : Set₁ where
  field
    K         : Set
    _==K_     : K → K → Bool
    ==K-sound : ∀ k l → T (k ==K l) → k ≡ l
    ty        : K → Syntax.Ty K XF
    Valid     : K → Set
    valid?    : (k : K) → Maybe (Valid k)
    top?      : K → Bool

xSig : XBase → (P.Ctx → Maybe P.Ctx) → Signature
xSig b shape = record
  { K         = K
  ; _==K_     = _==K_
  ; ==K-sound = ==K-sound
  ; B         = XF
  ; _==B_     = _==XF_
  ; ==B-sound = ==XF-sound
  ; ty        = ty
  ; Valid     = Valid
  ; valid?    = valid?
  ; bside     = XConstruction.xSide K _==K_ ==K-sound top? shape
  ; bargs     = XConstruction.xArgs K _==K_ ==K-sound top? shape
  ; bres      = XConstruction.xRes K _==K_ ==K-sound top? shape
  }
  where open XBase b

------------------------------------------------------------------------
-- Gap marks on this signature.

module Marks (base : XBase) (shape : P.Ctx → Maybe P.Ctx) where

  module XB = XBase base

  𝕊 : Signature
  𝕊 = xSig base shape

  open Signature 𝕊
  open XConstruction K _==K_ ==K-sound XB.top? shape using (cmp)

  cutGap : Nat → Nat → Gap → Maybe Gap
  cutGap j n (gap a p q) =
    if j <ℕ a then just (gap ((a + n) ∸ 1) p q)
    else if j <ℕ a + p then (if 0 <ℕ ((p + n) ∸ 1) then just (gap a ((p + n) ∸ 1) q) else nothing)
    else if j <ℕ (a + p) + q then (if 0 <ℕ ((q + n) ∸ 1) then just (gap a p ((q + n) ∸ 1)) else nothing)
    else just (gap a p q)

  preGaps : Nat → Gap → List Gap
  preGaps n (gap a p q) =
    gap ((a + 1) ∸ n) p q ∷ gap a ((p + 1) ∸ n) q ∷ gap a p ((q + 1) ∸ n) ∷ gap a p q ∷ []

  _==MG_ : Maybe Gap → Gap → Bool
  just g  ==MG h = g ==G h
  nothing ==MG h = false

  private
    ctxOf : Tm → Ctx
    ctxOf (coh Γ _ _) = Γ
    ctxOf _           = ε

    tyOfC : Tm → Ty
    tyOfC (coh _ A _) = A
    tyOfC _           = ⋆

  compΓ : Ctx
  compΓ = ctxOf (cmp (var 0) (var 0) (var 0) (var 0) (var 0))

  compA : Ty
  compA = tyOfC (cmp (var 0) (var 0) (var 0) (var 0) (var 0))

  data ActView : Tm → Set where
    isAct : ∀ j n k ρ → ActView (bnd (mm (act j n k)) 0 ε ρ)

  actView? : (t : Tm) → Maybe (ActView t)
  actView? (bnd (mm (act j n k)) zero ε ρ) = just (isAct j n k ρ)
  actView? _                               = nothing

  data CompView : Tm → Set where
    isComp : ∀ Γc Ac τ f z h → CompView (coh Γc Ac (τ ,ₛ f ,ₛ z ,ₛ h))

  compView? : (t : Tm) → Maybe (CompView t)
  compView? (coh Γc Ac (τ ,ₛ f ,ₛ z ,ₛ h)) = just (isComp Γc Ac τ f z h)
  compView? _                              = nothing

  -- The former clause: e^m carries mix(A|A\ᵐC).
  data EvView : Tm → Set where
    isEv : ∀ n ρ → EvView (bnd (mr mEv n) 0 ε ρ)

  evView? : (t : Tm) → Maybe (EvView t)
  evView? (bnd (mr mEv n) zero ε ρ) = just (isEv n ρ)
  evView? _                         = nothing

  headMix : Gap → Tm → Bool
  headMix g t with evView? t
  ... | just _  = g ==G gap 0 1 1
  ... | nothing = false

  mutual
    mixMark : Ctx → Mark → Tm → Bool
    mixMark Γ (mmix g) t = varMark Γ (mmix g) t ∨ (headMix g t ∨ cutMix Γ g t)
    mixMark Γ m        t = varMark Γ m t

    cutMix : Ctx → Gap → Tm → Bool
    cutMix Γ g t with compView? t
    ... | just (isComp Γc Ac τ f z h) = ((Γc ==Ctx compΓ) ∧ (Ac ==Ty compA)) ∧ cutAct Γ g f h
    ... | nothing                     = false

    cutAct : Ctx → Gap → Tm → Tm → Bool
    cutAct Γ g f h with actView? f
    ... | just (isAct j n k ρ) = preMix Γ j n g (preGaps n g) h
    ... | nothing              = false

    preMix : Ctx → Nat → Nat → Gap → List Gap → Tm → Bool
    preMix Γ j n g []        h = false
    preMix Γ j n g (g′ ∷ gs) h = ((cutGap j n g′ ==MG g) ∧ mixMark Γ (mmix g′) h) ∨ preMix Γ j n g gs h

  ----------------------------------------------------------------------
  -- Stability, for every side condition of the kernel.

  module Laws (side : Ctx → Ty → Tm → Tm → Bool) where

    open import CaTTExp.Binder.SyntaxLemmas K XF using (T∧; ∧T)
    open import CaTTExp.Binder.TypingWith 𝕊 side mixMark
    open import CaTTExp.Binder.Rename 𝕊 side mixMark
    open import CaTTExp.Binder.Subst 𝕊 side mixMark

    private
      ∨-elim : ∀ {C : Set} a {b} → T (a ∨ b) → (T a → C) → (T b → C) → C
      ∨-elim true  p l r = l tt
      ∨-elim false p l r = r p

      ∨l : ∀ a {b} → T a → T (a ∨ b)
      ∨l true _ = tt

      ∨r : ∀ a {b} → T b → T (a ∨ b)
      ∨r true  _ = tt
      ∨r false q = q

      all-∈ : ∀ (p : Mark → Bool) ms m → T (all p ms) → T (m ∈M ms) → T (p m)
      all-∈ p (n ∷ ns) m q r with m ==M n in e
      ... | true  rewrite ==M-sound m n (subst T (sym e) tt) = fst (T∧ {p n} q)
      ... | false = all-∈ p ns m (snd (T∧ {p n} q)) r

      marks-lookup : ∀ Γ x m → T (m ∈M marksAt Γ x) → Σ Ty λ A → lookup Γ x ≡ just A
      marks-lookup (Γ ▸[ ms ] B) x m p with x ==ℕ len Γ
      ... | true  = B , refl
      ... | false = marks-lookup Γ x m p

      sub-len : ∀ {Δ σ Γ} → Δ ⊢sub σ ∶ Γ → lenₛ σ ≡ len Γ
      sub-len (⟨⟩-wf _)    = refl
      sub-len (,-wf s _ _) = cong suc (sub-len s)

      sub-marks : ∀ {Δ σ Γ i A} → Δ ⊢sub σ ∶ Γ → lookup Γ i ≡ just A →
                  T (marksOK Δ (marksAt Γ i) (lookupₛ σ i))
      sub-marks {Γ = Γ ▸[ ms ] B} {i} (,-wf {σ} s _ o) eq with i ==ℕ len Γ in e
      ... | true  rewrite trans (==-transport i (sub-len s)) e = o
      ... | false rewrite trans (==-transport i (sub-len s)) e = sub-marks s eq

      self : ∀ Γ x m → T (m ∈M marksAt Γ x) → T (mixMark Γ m (var x))
      self Γ x (mmix g)   p = ∨l (mmix g ∈M marksAt Γ x) p
      self Γ x minv       p = p
      self Γ x mps        p = p
      self Γ x (mgrpd k)  p = p
      self Γ x (mtrunc k) p = p

    module _ {Γ Δ : Ctx} (σ : Sub)
             (H : ∀ m x → T (m ∈M marksAt Γ x) → T (mixMark Δ m (lookupₛ σ x))) where

      var-sub : ∀ m t → T (varMark Γ m t) → T (mixMark Δ m (t [ σ ]tm))
      var-sub m (var x)       p = H m x p
      var-sub m (bvar _ _)    ()
      var-sub m (coh _ _ _)   ()
      var-sub m (cst _)       ()
      var-sub m (bnd _ _ _ _) ()

      head-sub : ∀ g t → T (headMix g t) → T (headMix g (t [ σ ]tm))
      head-sub g t p with evView? t | p
      ... | just (isEv n ρ) | p′ = p′
      ... | nothing | ()

      mutual
        mix-sub : ∀ m t → T (mixMark Γ m t) → T (mixMark Δ m (t [ σ ]tm))
        mix-sub (mmix g) t p =
          ∨-elim (varMark Γ (mmix g) t) p (var-sub (mmix g) t)
            (λ q → ∨r (varMark Δ (mmix g) (t [ σ ]tm))
              (∨-elim (headMix g t) q
                (λ hd → ∨l (headMix g (t [ σ ]tm)) (head-sub g t hd))
                (λ c → ∨r (headMix g (t [ σ ]tm)) (cut-sub g t c))))
        mix-sub minv       t p = var-sub minv t p
        mix-sub mps        t p = var-sub mps t p
        mix-sub (mgrpd k)  t p = var-sub (mgrpd k) t p
        mix-sub (mtrunc k) t p = var-sub (mtrunc k) t p

        cut-sub : ∀ g t → T (cutMix Γ g t) → T (cutMix Δ g (t [ σ ]tm))
        cut-sub g t c with compView? t | c
        ... | just (isComp Γc Ac τ f z h) | c′ =
          let (e , a) = T∧ {(Γc ==Ctx compΓ) ∧ (Ac ==Ty compA)} c′ in
          ∧T {(Γc ==Ctx compΓ) ∧ (Ac ==Ty compA)} e (act-sub g f h a)
        ... | nothing | ()

        act-sub : ∀ g f h → T (cutAct Γ g f h) → T (cutAct Δ g (f [ σ ]tm) (h [ σ ]tm))
        act-sub g f h a with actView? f | a
        ... | just (isAct j n k ρ) | a′ = pre-sub j n g (preGaps n g) h a′
        ... | nothing | ()

        pre-sub : ∀ j n g gs h → T (preMix Γ j n g gs h) → T (preMix Δ j n g gs (h [ σ ]tm))
        pre-sub j n g []        h ()
        pre-sub j n g (g′ ∷ gs) h a =
          ∨-elim ((cutGap j n g′ ==MG g) ∧ mixMark Γ (mmix g′) h) a
            (λ x → let (e , m) = T∧ {cutGap j n g′ ==MG g} x in
                   ∨l ((cutGap j n g′ ==MG g) ∧ mixMark Δ (mmix g′) (h [ σ ]tm))
                      (∧T {cutGap j n g′ ==MG g} e (mix-sub (mmix g′) h m)))
            (λ r → ∨r ((cutGap j n g′ ==MG g) ∧ mixMark Δ (mmix g′) (h [ σ ]tm)) (pre-sub j n g gs h r))

    markSub : MarkSub
    markSub {Γ} {Δ} {σ} {t} {m = m} sd _ p = mix-sub σ H m t p
      where
      H : ∀ m x → T (m ∈M marksAt Γ x) → T (mixMark Δ m (lookupₛ σ x))
      H m x q = let (A , eq) = marks-lookup Γ x m q in
                all-∈ (λ n → mixMark Δ n (lookupₛ σ x)) (marksAt Γ x) m (sub-marks sd eq) q

    markRen : MarkRen
    markRen {Γ} {Γ′} {ρ} {t} {m = m} r _ p = mix-sub ρ H m t p
      where
      H : ∀ m x → T (m ∈M marksAt Γ x) → T (mixMark Γ′ m (lookupₛ ρ x))
      H m x q with marks-lookup Γ x m q
      ... | A , eq with _⊢ren_∶_.look r x eq
      ...   | j , ej , _ , mj rewrite ej =
        self Γ′ j m (subst (λ ms → T (m ∈M ms)) (sym mj) q)

    markVar : MarkVar
    markVar {Γ} {i} _ _ = go (marksAt Γ i) (λ m q → q)
      where
      go : ∀ ms → (∀ m → T (m ∈M ms) → T (m ∈M marksAt Γ i)) → T (marksOK Γ ms (var i))
      go []       _ = tt
      go (m ∷ ms) h = ∧T {mixMark Γ m (var i)} (self Γ i m (h m (∨l (m ==M m) (==M-refl m))))
                         (go ms (λ m′ q → h m′ (∨r (m′ ==M m) q)))
