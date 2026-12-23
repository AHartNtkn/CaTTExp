------------------------------------------------------------------------
-- The fuel of CaTTExp.Gray.MarksBGL is never exhausted (ledger S77(a)).
--
-- `judge Γ t = judgeN (1 + sizeTm t) Γ t`. Every recursive call of the
-- judgment is on a proper subterm of t, or on an opened body cell of a
-- Λ occurrence inside t, and opening a term at fresh variables keeps
-- its size (`size-op`). So any fuel above sizeTm t gives the same
-- judgment (`fuel`): the judgment is the one the clauses define, and
-- the fuel is only a device to make the recursion into opened bodies
-- structural.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Signature as Old
import CaTTExp.Binder.Syntax as NSyn
open import CaTTExp.Binder.Embed
import CaTTExp.Gray.MarksG
import CaTTExp.Gray.MarksBGL

module CaTTExp.Gray.MarksBGLFuel
  (𝕊₀ : Old.Signature)
  (cc : Old.Signature.Ctx 𝕊₀ → Old.Signature.Ty 𝕊₀ → List (List Nat) → List (List Nat) → Bool)
  (bi : Binders (Old.Signature.K 𝕊₀))
  (cellArg : Binders.B bi → Maybe Nat)
  (formerMarks : Binders.B bi → Nat → NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → List NSyn.Mark)
  (formerInv : NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → Binders.B bi → Nat →
               NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → NSyn.Sub (Old.Signature.K 𝕊₀) (Binders.B bi) →
               List (CaTTExp.Gray.MarksG.IP 𝕊₀ cc) → Bool)
  (termMarks : NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → NSyn.Tm (Old.Signature.K 𝕊₀) (Binders.B bi) → List NSyn.Mark)
  (lamBodies : Binders.B bi → Nat → NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → Nat)
  (lamSkip : Binders.B bi → Nat → NSyn.Ctx (Old.Signature.K 𝕊₀) (Binders.B bi) → Nat)
  where

private
  K = Old.Signature.K 𝕊₀
  B = Binders.B bi
open NSyn K B
open CaTTExp.Gray.MarksBGL 𝕊₀ cc bi cellArg formerMarks formerInv termMarks lamBodies lamSkip
open CaTTExp.Gray.MarksG 𝕊₀ cc using (IP; jinv)

------------------------------------------------------------------------
-- Order on Nat.

infix 4 _≤_ _<_
data _≤_ : Nat → Nat → Set where
  z≤ : ∀ {n} → zero ≤ n
  s≤ : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : Nat → Nat → Set
m < n = suc m ≤ n

≤-refl : ∀ n → n ≤ n
≤-refl zero    = z≤
≤-refl (suc n) = s≤ (≤-refl n)

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤     _      = z≤
≤-trans (s≤ p) (s≤ q) = s≤ (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤     = z≤
≤-step (s≤ p) = s≤ (≤-step p)

≤-+r : ∀ m n → m ≤ m + n
≤-+r zero    n = z≤
≤-+r (suc m) n = s≤ (≤-+r m n)

≤-+l : ∀ m n → n ≤ m + n
≤-+l zero    n = ≤-refl n
≤-+l (suc m) n = ≤-step (≤-+l m n)

<-≤ : ∀ {a b c} → a < b → b ≤ c → a < c
<-≤ p q = ≤-trans p q

<⇒≤ : ∀ {m n} → m < n → m ≤ n
<⇒≤ p = ≤-trans (≤-step (≤-refl _)) p

------------------------------------------------------------------------
-- Opening at variables keeps sizes.

data AllV : Sub → Set where
  []v  : AllV ⟨⟩
  _,v_ : ∀ {σ} → AllV σ → ∀ i → AllV (σ ,ₛ var i)

allV-fresh : ∀ n k → AllV (fresh n k)
allV-fresh n zero    = []v
allV-fresh n (suc k) = allV-fresh n k ,v (n + k)

allV-sh : ∀ c σ → AllV σ → AllV (shSub c σ)
allV-sh c ⟨⟩           []v      = []v
allV-sh c (σ ,ₛ var i) (v ,v .i) = allV-sh c σ v ,v i

size-pick : ∀ ts j e → AllV ts → sizeTm (pickOr ts j (bvar e j)) ≡ 1
size-pick ⟨⟩           j e []v       = refl
size-pick (σ ,ₛ var i) j e (v ,v .i) with j ==ℕ lenₛ σ
... | true  = refl
... | false = size-pick σ j e v

mutual
  size-opTy : ∀ d ts A → AllV ts → sizeTy (opTy d ts A) ≡ sizeTy A
  size-opTy d ts ⋆           v = refl
  size-opTy d ts (arr A t u) v
    rewrite size-opTy d ts A v | size-op d ts t v | size-op d ts u v = refl

  size-op : ∀ d ts t → AllV ts → sizeTm (opTm d ts t) ≡ sizeTm t
  size-op d ts (var _)       v = refl
  size-op d ts (bvar e j)    v with e ==ℕ d
  ... | true  = size-pick ts j e v
  ... | false = refl
  size-op d ts (coh Γ A σ)   v rewrite size-opSub d ts σ v = refl
  size-op d ts (cst _)       v = refl
  size-op d ts (bnd b y Δ σ) v
    rewrite size-opTel (suc d) (shSub 0 ts) Δ (allV-sh 0 ts v) | size-opSub d ts σ v = refl

  size-opTel : ∀ d ts Δ → AllV ts → sizeTel (opTel d ts Δ) ≡ sizeTel Δ
  size-opTel d ts ε             v = refl
  size-opTel d ts (Δ ▸[ _ ] A) v rewrite size-opTel d ts Δ v | size-opTy d ts A v = refl

  size-opSub : ∀ d ts σ → AllV ts → sizeSub (opSub d ts σ) ≡ sizeSub σ
  size-opSub d ts ⟨⟩       v = refl
  size-opSub d ts (σ ,ₛ t) v rewrite size-opSub d ts σ v | size-op d ts t v = refl

size-body : ∀ Γ Tel t → sizeTm (bodyTm Γ Tel t) ≡ sizeTm t
size-body Γ Tel t = size-op 0 (fresh (len Γ) (len Tel)) t (allV-fresh (len Γ) (len Tel))

------------------------------------------------------------------------
-- Body cells are smaller than their telescope.

data Small (n : Nat) : List (Ctx × Tm) → Set where
  []s  : Small n []
  _∷s_ : ∀ {Tel t bs} → sizeTm t < n → Small n bs → Small n ((Tel , t) ∷ bs)

small-++ : ∀ {n xs ys} → Small n xs → Small n ys → Small n (xs ++ ys)
small-++ []s       q = q
small-++ (p ∷s ps) q = p ∷s small-++ ps q

small-≤ : ∀ {n m bs} → n ≤ m → Small n bs → Small m bs
small-≤ q []s       = []s
small-≤ q (p ∷s ps) = <-≤ p q ∷s small-≤ q ps

tm-in-tag : ∀ A t u → sizeTm t < sizeTy (arr A t u)
tm-in-tag A t u = s≤ (≤-trans (≤-+l (sizeTy A) (sizeTm t)) (≤-+r (sizeTy A + sizeTm t) (sizeTm u)))

ty-in-tel : ∀ Δ ms A → sizeTy A < sizeTel (Δ ▸[ ms ] A)
ty-in-tel Δ ms A = s≤ (≤-+l (sizeTel Δ) (sizeTy A))

tel-in-tel : ∀ Δ ms A → sizeTel Δ < sizeTel (Δ ▸[ ms ] A)
tel-in-tel Δ ms A = s≤ (≤-+r (sizeTel Δ) (sizeTy A))

bodies-small : ∀ k Δ → Small (sizeTel Δ) (bodiesOf k Δ)
bodies-small zero    Δ             = []s
bodies-small (suc k) ε             = []s
bodies-small (suc k) (Δ ▸[ ms ] A) with untagT A in e
... | just t  = small-++ (small-≤ (<⇒≤ (tel-in-tel Δ ms A)) (bodies-small k Δ))
                         (lt A e ∷s []s)
  where
  lt : ∀ A → untagT A ≡ just t → sizeTm t < sizeTel (Δ ▸[ ms ] A)
  lt (arr A′ t′ u′) refl = ≤-trans (≤-step (tm-in-tag A′ t′ u′)) (ty-in-tel Δ ms (arr A′ t′ u′))
... | nothing = small-≤ (<⇒≤ (tel-in-tel Δ ms A)) (bodies-small k Δ)

dropT-size : ∀ s Δ → sizeTel (dropT s Δ) ≤ sizeTel Δ
dropT-size zero    Δ             = ≤-refl _
dropT-size (suc s) ε             = ≤-refl _
dropT-size (suc s) (Δ ▸[ ms ] A) = ≤-trans (dropT-size s Δ) (<⇒≤ (tel-in-tel Δ ms A))

sel-small : ∀ b y Δ → Small (sizeTel Δ) (selBodies b y Δ)
sel-small b y Δ = small-≤ (dropT-size (lamSkip b y Δ) Δ) (bodies-small (lamBodies b y Δ) (dropT (lamSkip b y Δ) Δ))

------------------------------------------------------------------------
-- Subterms.

sub-in-sub : ∀ γ t → sizeTm t < sizeSub (γ ,ₛ t)
sub-in-sub γ t = s≤ (≤-+l (sizeSub γ) (sizeTm t))

sub-in-sub′ : ∀ γ t → sizeSub γ < sizeSub (γ ,ₛ t)
sub-in-sub′ γ t = s≤ (≤-+r (sizeSub γ) (sizeTm t))

sub-in-coh : ∀ Θ A γ → sizeSub γ < sizeTm (coh Θ A γ)
sub-in-coh Θ A γ = s≤ (≤-+l (sizeTel Θ + sizeTy A) (sizeSub γ))

sub-in-bnd : ∀ b y Δ ts → sizeSub ts < sizeTm (bnd b y Δ ts)
sub-in-bnd b y Δ ts = s≤ (≤-+l (sizeTel Δ) (sizeSub ts))

tel-in-bnd : ∀ b y Δ ts → sizeTel Δ < sizeTm (bnd b y Δ ts)
tel-in-bnd b y Δ ts = s≤ (≤-+r (sizeTel Δ) (sizeSub ts))

------------------------------------------------------------------------
-- Fuel adequacy.

mutual
  adN : ∀ n m Γ t → sizeTm t < n → sizeTm t < m → judgeN n Γ t ≡ judgeN m Γ t
  adN (suc n) (suc m) Γ t (s≤ p) (s≤ q) = cong (hookIP Γ t ⊔IP_) (adCN n m Γ t p q)

  adCN : ∀ n m Γ t → sizeTm t ≤ n → sizeTm t ≤ m → judgeCN n Γ t ≡ judgeCN m Γ t
  adCN n m Γ (var x)    p q = refl
  adCN n m Γ (bvar _ _) p q = refl
  adCN n m Γ (cst k)    p q = refl
  adCN n m Γ (coh Θ ⋆ γ) p q = refl
  adCN n m Γ (coh Θ (arr A t u) γ) p q
    rewrite adSubN n m Γ γ (<⇒≤ (<-≤ (sub-in-coh Θ (arr A t u) γ) p))
                           (<⇒≤ (<-≤ (sub-in-coh Θ (arr A t u) γ) q)) = refl
  adCN n m Γ (bnd b y Δ ts) p q
    rewrite adSubN n m Γ ts (<⇒≤ (<-≤ (sub-in-bnd b y Δ ts) p)) (<⇒≤ (<-≤ (sub-in-bnd b y Δ ts) q))
          | adBodies n m Γ (selBodies b y Δ)
              (small-≤ (<⇒≤ (<-≤ (tel-in-bnd b y Δ ts) p)) (sel-small b y Δ))
              (small-≤ (<⇒≤ (<-≤ (tel-in-bnd b y Δ ts) q)) (sel-small b y Δ)) = refl

  -- components are smaller than sizeSub γ
  adSubN : ∀ n m Γ γ → sizeSub γ ≤ n → sizeSub γ ≤ m → judgeSubN n Γ γ ≡ judgeSubN m Γ γ
  adSubN n m Γ ⟨⟩       p q = refl
  adSubN n m Γ (γ ,ₛ t) p q =
    cong₂ _++_ (adSubN n m Γ γ (<⇒≤ (<-≤ (sub-in-sub′ γ t) p)) (<⇒≤ (<-≤ (sub-in-sub′ γ t) q)))
               (cong (_∷ []) (adN n m Γ t (<-≤ (sub-in-sub γ t) p) (<-≤ (sub-in-sub γ t) q)))

  adBodies : ∀ n m Γ bs → Small n bs → Small m bs → bodiesInvN n Γ bs ≡ bodiesInvN m Γ bs
  adBodies n m Γ []               []s       []s       = refl
  adBodies n m Γ ((Tel , t) ∷ bs) (p ∷s ps) (q ∷s qs) =
    cong₂ _∧_ (cong jinv (adN n m (bodyCtx Γ Tel) (bodyTm Γ Tel t)
                              (subst (_< n) (sym (size-body Γ Tel t)) p)
                              (subst (_< m) (sym (size-body Γ Tel t)) q)))
              (adBodies n m Γ bs ps qs)

-- Any fuel above the size gives `judge`.
fuel : ∀ n Γ t → sizeTm t < n → judgeN n Γ t ≡ judge Γ t
fuel n Γ t p = adN n (suc (sizeTm t)) Γ t p (≤-refl _)
