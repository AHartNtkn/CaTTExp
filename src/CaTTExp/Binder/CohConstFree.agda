------------------------------------------------------------------------
-- Ledger S70: constants never occur in a typable coherence type.
--
-- The head-free premise of the binder kernel's `cattSide`
-- (CaTTExp.Binder.Typing; spec §1.4) excludes binders and bound
-- variables, and admits a constant only if its type is closed. This
-- module proves that admitting such constants adds nothing. For every
-- signature and every mark judgment, `coh-const-free` says: if Δ is a
-- pasting context, t →_A u is a type over Δ and cattSide accepts it,
-- then Δ and t →_A u contain no constant. Hence the kernel whose side
-- condition also forbids constants derives exactly the same judgments
-- (`Same`, both directions).
--
-- The proof is the spec's argument. Over a context whose types are
-- constant-free and head-free, every head-free derivable term s : C is
-- either closed, and then C is closed and s mentions a constant
-- (`Good′ true`), or not closed, and then s and C are constant-free
-- (`Good′ false`). The coherence case uses that a pasting context is
-- connected (`conn`: the entries of a substitution into it are all
-- closed or all non-closed) and that its variable set and its
-- boundaries are non-empty, so a coherence type that passes the
-- variable check cannot have a closed side. No hypothesis on the
-- signature is needed: the closedness of constant types is checked by
-- `cattSide` itself.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
import CaTTExp.Pure as P
import CaTTExp.Binder.Mark as BM
import CaTTExp.Binder.TypingWith

module CaTTExp.Binder.CohConstFree (𝕊 : Signature) where

open Signature 𝕊
open import CaTTExp.Binder.SyntaxLemmas K B
open import CaTTExp.Binder.Typing 𝕊
  using (bfTy; bfTm; bfCtx; bfSub; headFree; isCoh; isOp; varSide; cattSide)
open import CaTTExp.Binder.Pasting 𝕊 using (embTy; embTm; embCtx; embSub; toPure-sound; _⊢ps)
open import CaTTExp.Binder.PureSide 𝕊 using (len-p; ∂⁻-p; ∂⁺-p; bfCtx-p)
open import CaTTExp.Pasting P.∅ using (pss; pse; psd; ps) renaming (_⊢ps_∶_ to _⊢ps₀_∶_)

------------------------------------------------------------------------
-- Small facts.

infixr 1 _⊎_
data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

and : ∀ {a b} → T a → T b → T (a ∧ b)
and {true} _ q = q

fst∧ : ∀ a {b} → T (a ∧ b) → T a
fst∧ true _ = tt

snd∧ : ∀ a {b} → T (a ∧ b) → T b
snd∧ true p = p

dec : (b : Bool) → T b ⊎ ¬ T b
dec true  = inl tt
dec false = inr (λ ())

suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-inj refl = refl

-- Non-empty lists, and that no non-empty list is contained in [].
NE : List Nat → Set
NE xs = Σ Nat λ z → Σ (List Nat) λ zs → xs ≡ z ∷ zs

NE-snoc : ∀ xs x → NE (xs ++ (x ∷ []))
NE-snoc []       x = x , [] , refl
NE-snoc (y ∷ ys) x = y , ys ++ (x ∷ []) , refl

NE-if : ∀ b {xs ys} → NE xs → NE ys → NE (if b then xs else ys)
NE-if true  p _ = p
NE-if false _ q = q

NE-down : ∀ m → (m ≡ 0 → ⊥) → NE (downFrom m)
NE-down zero    h = ⊥-elim (h refl)
NE-down (suc m) _ = m , downFrom m , refl

no-empty : ∀ X → NE X → ∀ ys → ys ≡ [] → T (≈? ys X) → ⊥
no-empty .(z ∷ zs) (z , zs , refl) .[] refl ()

sc0 : ∀ n A → T (scTy? 0 A) → T (scTy? n A)
sc0 zero    A p = p
sc0 (suc n) A p = scTy-suc A (sc0 n A p)

------------------------------------------------------------------------
-- Constant-free syntax.

mutual
  cfTy : Ty → Bool
  cfTy ⋆           = true
  cfTy (arr A t u) = cfTy A ∧ cfTm t ∧ cfTm u

  cfTm : Tm → Bool
  cfTm (var _)       = true
  cfTm (bvar _ _)    = true
  cfTm (coh Δ A σ)   = cfCtx Δ ∧ cfTy A ∧ cfSub σ
  cfTm (cst _)       = false
  cfTm (bnd _ _ Δ σ) = cfCtx Δ ∧ cfSub σ

  cfCtx : Ctx → Bool
  cfCtx ε            = true
  cfCtx (Δ ▸[ _ ] A) = cfCtx Δ ∧ cfTy A

  cfSub : Sub → Bool
  cfSub ⟨⟩       = true
  cfSub (σ ,ₛ t) = cfSub σ ∧ cfTm t

-- Pure syntax is constant-free.
mutual
  cfTy-p : ∀ A → T (cfTy (embTy A))
  cfTy-p P.⋆           = tt
  cfTy-p (P.arr A t u) = and {cfTy (embTy A)} (cfTy-p A) (and {cfTm (embTm t)} (cfTm-p t) (cfTm-p u))

  cfTm-p : ∀ t → T (cfTm (embTm t))
  cfTm-p (P.var _)     = tt
  cfTm-p (P.coh Γ A σ) = and {cfCtx (embCtx Γ)} (cfCtx-p Γ) (and {cfTy (embTy A)} (cfTy-p A) (cfSub-p σ))
  cfTm-p (P.cst ())

  cfCtx-p : ∀ Γ → T (cfCtx (embCtx Γ))
  cfCtx-p P.ε         = tt
  cfCtx-p (Γ P.▸ A)   = and {cfCtx (embCtx Γ)} (cfCtx-p Γ) (cfTy-p A)

  cfSub-p : ∀ σ → T (cfSub (embSub σ))
  cfSub-p P.⟨⟩       = tt
  cfSub-p (σ P.,ₛ t) = and {cfSub (embSub σ)} (cfSub-p σ) (cfTm-p t)

-- Substituting constant-free syntax into constant-free syntax.
cf-lookup : ∀ σ i → T (cfSub σ) → T (cfTm (lookupₛ σ i))
cf-lookup ⟨⟩       i _ = tt
cf-lookup (σ ,ₛ t) i p with i ==ℕ lenₛ σ
... | true  = snd∧ (cfSub σ) p
... | false = cf-lookup σ i (fst∧ (cfSub σ) p)

mutual
  cf-ty[] : ∀ A σ → T (cfTy A) → T (cfSub σ) → T (cfTy (A [ σ ]ty))
  cf-ty[] ⋆           σ _ _ = tt
  cf-ty[] (arr A t u) σ p q =
    and {cfTy (A [ σ ]ty)} (cf-ty[] A σ (fst∧ (cfTy A) p) q)
        (and {cfTm (t [ σ ]tm)} (cf-tm[] t σ (fst∧ (cfTm t) (snd∧ (cfTy A) p)) q)
             (cf-tm[] u σ (snd∧ (cfTm t) (snd∧ (cfTy A) p)) q))

  cf-tm[] : ∀ t σ → T (cfTm t) → T (cfSub σ) → T (cfTm (t [ σ ]tm))
  cf-tm[] (var i)       σ _ q = cf-lookup σ i q
  cf-tm[] (bvar _ _)    σ _ _ = tt
  cf-tm[] (coh Δ A τ)   σ p q =
    and {cfCtx Δ} (fst∧ (cfCtx Δ) p)
        (and {cfTy A} (fst∧ (cfTy A) (snd∧ (cfCtx Δ) p)) (cf-∘ τ σ (snd∧ (cfTy A) (snd∧ (cfCtx Δ) p)) q))
  cf-tm[] (cst _)       σ () _
  cf-tm[] (bnd b y Δ τ) σ p q =
    and {cfCtx (Δ [ σ ]tel)} (cf-tel[] Δ σ (fst∧ (cfCtx Δ) p) q) (cf-∘ τ σ (snd∧ (cfCtx Δ) p) q)

  cf-tel[] : ∀ Δ σ → T (cfCtx Δ) → T (cfSub σ) → T (cfCtx (Δ [ σ ]tel))
  cf-tel[] ε            σ _ _ = tt
  cf-tel[] (Δ ▸[ _ ] A) σ p q =
    and {cfCtx (Δ [ σ ]tel)} (cf-tel[] Δ σ (fst∧ (cfCtx Δ) p) q) (cf-ty[] A σ (snd∧ (cfCtx Δ) p) q)

  cf-∘ : ∀ τ σ → T (cfSub τ) → T (cfSub σ) → T (cfSub (τ ∘ σ))
  cf-∘ ⟨⟩       σ _ _ = tt
  cf-∘ (τ ,ₛ t) σ p q =
    and {cfSub (τ ∘ σ)} (cf-∘ τ σ (fst∧ (cfSub τ) p) q) (cf-tm[] t σ (snd∧ (cfSub τ) p) q)

-- Closed syntax has no free variables.
mutual
  fv0-ty : ∀ A → T (scTy? 0 A) → fvTy A ≡ []
  fv0-ty ⋆           _ = refl
  fv0-ty (arr A t u) p
    rewrite fv0-ty A (fst∧ (scTy? 0 A) p)
          | fv0-tm t (fst∧ (scTm? 0 t) (snd∧ (scTy? 0 A) p))
          | fv0-tm u (snd∧ (scTm? 0 t) (snd∧ (scTy? 0 A) p)) = refl

  fv0-tm : ∀ t → T (scTm? 0 t) → fvTm t ≡ []
  fv0-tm (var i)       ()
  fv0-tm (bvar _ _)    _ = refl
  fv0-tm (coh _ _ σ)   p = fv0-sub σ p
  fv0-tm (cst _)       _ = refl
  fv0-tm (bnd _ _ Δ σ) p
    rewrite fv0-tel Δ (fst∧ (scTel? 0 Δ) p) | fv0-sub σ (snd∧ (scTel? 0 Δ) p) = refl

  fv0-tel : ∀ Δ → T (scTel? 0 Δ) → fvTel Δ ≡ []
  fv0-tel ε            _ = refl
  fv0-tel (Δ ▸[ _ ] A) p
    rewrite fv0-tel Δ (fst∧ (scTel? 0 Δ) p) | fv0-ty A (snd∧ (scTel? 0 Δ) p) = refl

  fv0-sub : ∀ σ → T (scSub? 0 σ) → fvSub σ ≡ []
  fv0-sub ⟨⟩       _ = refl
  fv0-sub (σ ,ₛ t) p
    rewrite fv0-sub σ (fst∧ (scSub? 0 σ) p) | fv0-tm t (snd∧ (scSub? 0 σ) p) = refl

------------------------------------------------------------------------
-- Pasting contexts: non-empty, variables in scope, non-empty
-- boundaries.

ps-ne : ∀ {Γ x A} → Γ ⊢ps₀ x ∶ A → P.len Γ ≡ 0 → ⊥
ps-ne pss     ()
ps-ne (pse d) ()
ps-ne (psd d) e = ps-ne d e

-- The variables of a pasting type are below n.
VB : Nat → P.Ty → Set
VB n P.⋆                           = ⊤
VB n (P.arr A (P.var i) (P.var j)) = VB n A × (T (i <ℕ n) × T (j <ℕ n))
VB n (P.arr _ _ _)                 = ⊥

VB-suc : ∀ n A → VB n A → VB (suc n) A
VB-suc n P.⋆ _ = tt
VB-suc n (P.arr A (P.var i) (P.var j)) (a , p , q) = VB-suc n A a , <-suc i n p , <-suc j n q
VB-suc n (P.arr A (P.var _) (P.coh _ _ _)) ()
VB-suc n (P.arr A (P.var _) (P.cst ())) _
VB-suc n (P.arr A (P.coh _ _ _) _) ()
VB-suc n (P.arr A (P.cst ()) _) _

ps-bound : ∀ {Γ x A} → Γ ⊢ps₀ x ∶ A → T (x <ℕ P.len Γ) × VB (P.len Γ) A
ps-bound pss = tt , tt
ps-bound (pse {Γ} {x} {A} d) with ps-bound d
... | xb , ab =
  <-self (suc (P.len Γ)) ,
  VB-suc (suc (P.len Γ)) A (VB-suc (P.len Γ) A ab) ,
  <-suc x (suc (P.len Γ)) (<-suc x (P.len Γ) xb) ,
  <-suc (P.len Γ) (suc (P.len Γ)) (<-self (P.len Γ))
ps-bound (psd {Γ} {f} {A} {x} {y} d) with ps-bound d
... | _ , (ab , _ , yb) = yb , ab

ne-src : ∀ {Γ x A} → Γ ⊢ps₀ x ∶ A → ∀ i → NE (P.srcVars i Γ)
ne-src pss i = 0 , [] , refl
ne-src (pse {Γ} {x} {A} d) i =
  NE-if (i <ℕ suc (P.dim A)) (ne-src d i) (NE-snoc (P.srcVars i Γ ++ (P.len Γ ∷ [])) (suc (P.len Γ)))
ne-src (psd d) i = ne-src d i

ne-tgt : ∀ {Γ x A} → Γ ⊢ps₀ x ∶ A → ∀ i → NE (P.tgtVars i Γ)
ne-tgt pss i = 0 , [] , refl
ne-tgt (pse {Γ} {x} {A} d) i =
  NE-if (i <ℕ P.dim A) (ne-tgt d i)
    (NE-if (P.dim A ==ℕ i) (NE-snoc (P.dropLastᴸ (P.tgtVars i Γ)) (P.len Γ))
                           (NE-snoc (P.tgtVars i Γ ++ (P.len Γ ∷ [])) (suc (P.len Γ))))
ne-tgt (psd d) i = ne-tgt d i

------------------------------------------------------------------------
-- The invariant.

Good′ : Bool → Tm → Ty → Set
Good′ true  s C = T (scTy? 0 C) × ¬ T (cfTm s)
Good′ false s C = T (cfTm s) × T (cfTy C)

Good : Tm → Ty → Set
Good s C = Good′ (scTm? 0 s) s C

good-t : ∀ b {s C} → T b → Good′ true s C → Good′ b s C
good-t true _ g = g

good-f : ∀ b {s C} → ¬ T b → Good′ false s C → Good′ b s C
good-f true  n _ = ⊥-elim (n tt)
good-f false _ g = g

good-t⁻ : ∀ b {s C} → T b → Good′ b s C → Good′ true s C
good-t⁻ true _ g = g

good-f⁻ : ∀ b {s C} → ¬ T b → Good′ b s C → Good′ false s C
good-f⁻ true  n _ = ⊥-elim (n tt)
good-f⁻ false _ g = g

-- Entries of a substitution against a context, each with its invariant.
EG : Sub → Ctx → Set
EG ⟨⟩       _              = ⊤
EG (σ ,ₛ t) ε              = ⊥
EG (σ ,ₛ t) (Θ ▸[ _ ] A)   = EG σ Θ × Good t (A [ σ ]ty)

-- Every entry is non-closed.
NC : Sub → Set
NC ⟨⟩       = ⊤
NC (σ ,ₛ t) = NC σ × ¬ T (scTm? 0 t)

nc-lookup : ∀ σ i → NC σ → ¬ T (scTm? 0 (lookupₛ σ i))
nc-lookup ⟨⟩       i _ ()
nc-lookup (σ ,ₛ t) i (n , nt) with i ==ℕ lenₛ σ
... | true  = nt
... | false = nc-lookup σ i n

eg-lookup : ∀ σ Θ i → EG σ Θ → T (i <ℕ lenₛ σ) → T (scTm? 0 (lookupₛ σ i)) → ¬ T (cfTm (lookupₛ σ i))
eg-lookup ⟨⟩       Θ            i _        ()
eg-lookup (σ ,ₛ t) ε            i ()
eg-lookup (σ ,ₛ t) (Θ ▸[ _ ] A) i (eg , g) lt with i ==ℕ lenₛ σ in e
... | true  = λ c → snd (good-t⁻ (scTm? 0 t) c g)
... | false = eg-lookup σ Θ i eg (<suc-≢ i (lenₛ σ) lt e)

eg-nc-cf : ∀ σ Θ → EG σ Θ → NC σ → T (cfSub σ)
eg-nc-cf ⟨⟩       Θ            _        _        = tt
eg-nc-cf (σ ,ₛ t) ε            ()
eg-nc-cf (σ ,ₛ t) (Θ ▸[ _ ] A) (eg , g) (n , nt) =
  and {cfSub σ} (eg-nc-cf σ Θ eg n) (fst (good-f⁻ (scTm? 0 t) nt g))

------------------------------------------------------------------------
-- Connectivity: a substitution into a pasting context whose entries
-- satisfy the invariant is all closed or all non-closed.

lookup-top : ∀ σ y n → lenₛ σ ≡ n → lookupₛ (σ ,ₛ y) n ≡ y
lookup-top σ y n refl rewrite T→≡ (==ℕ-refl (lenₛ σ)) = refl

lookup-low : ∀ σ y x → T (x <ℕ lenₛ σ) → lookupₛ (σ ,ₛ y) x ≡ lookupₛ σ x
lookup-low σ y x lt rewrite <→≢ x (lenₛ σ) lt = refl

conn : ∀ {Γ x A} → Γ ⊢ps₀ x ∶ A → ∀ σ → lenₛ σ ≡ P.len Γ → EG σ (embCtx Γ) → T (scSub? 0 σ) ⊎ NC σ
conn pss ⟨⟩ () _
conn pss (⟨⟩ ,ₛ t) _ _ with dec (scTm? 0 t)
... | inl c  = inl c
... | inr nc = inr (tt , nc)
conn pss (σ ,ₛ _ ,ₛ _) () _
conn (psd d) σ l eg = conn d σ l eg
conn (pse d) ⟨⟩ () _
conn (pse d) (⟨⟩ ,ₛ _) () _
conn (pse {Γ} {x} {A} d) (σ ,ₛ y ,ₛ f) l ((eg , gy) , gf) = go (conn d σ lσ eg) (dec (scTm? 0 f))
  where
  lσ : lenₛ σ ≡ P.len Γ
  lσ = suc-inj (suc-inj l)
  xb : T (x <ℕ lenₛ σ)
  xb = subst (λ n → T (x <ℕ n)) (sym lσ) (fst (ps-bound d))
  A* : Ty
  A* = embTy A [ σ ,ₛ y ]ty
  -- f : lookupₛ σ x → y over A*.
  fty : (embTy (P.arr A (P.var x) (P.var (P.len Γ)))) [ σ ,ₛ y ]ty ≡ arr A* (lookupₛ σ x) y
  fty = cong₂ (arr A*) (lookup-low σ y x xb) (lookup-top σ y (P.len Γ) lσ)
  gf′ : Good f (arr A* (lookupₛ σ x) y)
  gf′ = subst (Good f) fty gf
  go : T (scSub? 0 σ) ⊎ NC σ → T (scTm? 0 f) ⊎ ¬ T (scTm? 0 f) → T (scSub? 0 (σ ,ₛ y ,ₛ f)) ⊎ NC (σ ,ₛ y ,ₛ f)
  go ih (inl cf) with good-t⁻ (scTm? 0 f) cf gf′
  ... | cty , _ with ih
  ...   | inl cσ = inl (and {scSub? 0 σ ∧ scTm? 0 y} (and {scSub? 0 σ} cσ cy) cf)
    where
    cy : T (scTm? 0 y)
    cy = snd∧ (scTm? 0 (lookupₛ σ x)) (snd∧ (scTy? 0 A*) cty)
  ...   | inr nσ = ⊥-elim (nc-lookup σ x nσ (fst∧ (scTm? 0 (lookupₛ σ x)) (snd∧ (scTy? 0 A*) cty)))
  go ih (inr nf) with good-f⁻ (scTm? 0 f) nf gf′
  ... | _ , fcf = res ih
    where
    lcf : T (cfTm (lookupₛ σ x))
    lcf = fst∧ (cfTm (lookupₛ σ x)) (snd∧ (cfTy A*) fcf)
    ycf : T (cfTm y)
    ycf = snd∧ (cfTm (lookupₛ σ x)) (snd∧ (cfTy A*) fcf)
    ny : ¬ T (scTm? 0 y)
    ny cy = snd (good-t⁻ (scTm? 0 y) cy gy) ycf
    res : T (scSub? 0 σ) ⊎ NC σ → T (scSub? 0 (σ ,ₛ y ,ₛ f)) ⊎ NC (σ ,ₛ y ,ₛ f)
    res (inl cσ) = ⊥-elim (eg-lookup σ (embCtx Γ) x eg xb (sc-lookup σ x xb cσ) lcf)
    res (inr nσ) = inr ((nσ , ny) , nf)

------------------------------------------------------------------------
-- The coherence's own type is constant-free once its sides satisfy the
-- invariant: a closed side would have no variables, but the variable
-- check compares each side with a non-empty set.

coh-cf : ∀ {Θ₀ x A t u} → Θ₀ ⊢ps₀ x ∶ P.⋆ →
         Good t A → Good u A → T (varSide (embCtx Θ₀) A t u) → T (cfTy (arr A t u))
coh-cf {Θ₀} {x} {A} {t} {u} d gt gu vs =
  and {cfTy A} (snd gt′) (and {cfTm t} (fst gt′) (fst gu′))
  where
  V = varsCtx (embCtx Θ₀)
  nev : NE V
  nev = NE-down (len (embCtx Θ₀)) (λ e → ps-ne d (trans (sym (len-p Θ₀)) e))
  ne⁻ : NE (∂⁻ (embCtx Θ₀))
  ne⁻ = subst NE (sym (∂⁻-p Θ₀)) (ne-src d _)
  ne⁺ : NE (∂⁺ (embCtx Θ₀))
  ne⁺ = subst NE (sym (∂⁺-p Θ₀)) (ne-tgt d _)
  or-elim : ∀ a {b} → T (a ∨ b) → T a ⊎ T b
  or-elim true  p = inl p
  or-elim false p = inr p
  e0 : ∀ s → T (scTm? 0 s) → Good s A → fvTmTy s A ≡ []
  e0 s c gs rewrite fv0-tm s c | fv0-ty A (fst (good-t⁻ (scTm? 0 s) c gs)) = refl
  tcl : T (scTm? 0 t) → ⊥
  tcl c with or-elim (isCoh (embCtx Θ₀) A t u) vs
  ... | inl h = no-empty V nev _ (e0 t c gt) (fst∧ (≈? (fvTmTy t A) V) h)
  ... | inr h = no-empty _ ne⁻ _ (e0 t c gt) (fst∧ (≈? (fvTmTy t A) (∂⁻ (embCtx Θ₀))) h)
  ucl : T (scTm? 0 u) → ⊥
  ucl c with or-elim (isCoh (embCtx Θ₀) A t u) vs
  ... | inl h = no-empty V nev _ (e0 u c gu) (snd∧ (≈? (fvTmTy t A) V) h)
  ... | inr h = no-empty _ ne⁺ _ (e0 u c gu) (snd∧ (≈? (fvTmTy t A) (∂⁻ (embCtx Θ₀))) h)
  gt′ : Good′ false t A
  gt′ = good-f⁻ (scTm? 0 t) tcl gt
  gu′ : Good′ false u A
  gu′ = good-f⁻ (scTm? 0 u) ucl gu

------------------------------------------------------------------------
-- The derivations, for any mark judgment.

module _ (mark : Ctx → BM.Mark → Tm → Bool) where

  open import CaTTExp.Binder.TypingWith 𝕊 cattSide mark
    using (_⊢ctx; _⊢ty_; _⊢tm_∶_; _⊢sub_∶_; ε-wf; ▸-wf; ⋆-wf; arr-wf; var-wf; coh-wf; cst-wf; bnd-wf; ⟨⟩-wf; ,-wf)

  CtxOK : Ctx → Set
  CtxOK Γ = T (cfCtx Γ) × T (bfCtx Γ)

  lookup-ok : ∀ Γ i {A} → CtxOK Γ → lookup Γ i ≡ just A → T (cfTy A) × T (bfTy A)
  lookup-ok ε            i ok ()
  lookup-ok (Γ ▸[ _ ] A) i (c , b) eq with i ==ℕ len Γ
  ... | true  rewrite sym (just-inj eq) = snd∧ (cfCtx Γ) c , snd∧ (bfCtx Γ) b
  ... | false = lookup-ok Γ i (fst∧ (cfCtx Γ) c , fst∧ (bfCtx Γ) b) eq

  okΘ : ∀ Θ₀ → CtxOK (embCtx Θ₀)
  okΘ Θ₀ = cfCtx-p Θ₀ , ≡→T (bfCtx-p Θ₀)

  -- The main induction, over a constant-free, head-free context.
  mutual
    ctx-sc : ∀ {Γ} → Γ ⊢ctx → CtxOK Γ → ∀ i {A} → lookup Γ i ≡ just A → T (i <ℕ len Γ) × T (scTy? (len Γ) A)
    ctx-sc ε-wf _ i ()
    ctx-sc (▸-wf {Γ} {_} {A} c a) (cc , bb) i {A′} eq with i ==ℕ len Γ in e
    ... | true rewrite sym (just-inj eq) =
      ==→<suc i (len Γ) e , scTy-suc A (ty-sc′ a (fst∧ (cfCtx Γ) cc , fst∧ (bfCtx Γ) bb) (snd∧ (bfCtx Γ) bb))
    ... | false with ctx-sc c (fst∧ (cfCtx Γ) cc , fst∧ (bfCtx Γ) bb) i eq
    ...   | il , sa = <-suc i (len Γ) il , scTy-suc A′ sa

    ty-sc′ : ∀ {Γ C} → Γ ⊢ty C → CtxOK Γ → T (bfTy C) → T (scTy? (len Γ) C)
    ty-sc′ (⋆-wf _) _ _ = tt
    ty-sc′ (arr-wf {A} {t} {u} a b) ok bf with tm-inv a ok (fst∧ (bfTm t) (snd∧ (bfTy A) bf))
                                         | tm-inv b ok (snd∧ (bfTm t) (snd∧ (bfTy A) bf))
    ... | st , sA , _ | su , _ , _ = and {scTy? _ A} sA (and {scTm? _ t} st su)

    tm-inv : ∀ {Γ s C} → Γ ⊢tm s ∶ C → CtxOK Γ → T (bfTm s) →
             T (scTm? (len Γ) s) × (T (scTy? (len Γ) C) × Good s C)
    tm-inv {Γ} (var-wf {i} {A} c eq) ok _ with ctx-sc c ok i eq
    ... | il , sa = il , sa , tt , fst (lookup-ok Γ i ok eq)
    tm-inv {Γ} (cst-wf {k} c v) ok cl = tt , sc0 (len Γ) (ty k) cl , cl , (λ ())
    tm-inv (bnd-wf _ _ _ _ _) ok ()
    tm-inv {Γ} (coh-wf {Δ} {A} {t} {u} {σ} (Θ₀ , e , ps d) dc dt sd sσ) ok bf
      with toPure-sound Δ e
    ... | refl with sub-inv sσ ok (snd∧ (bfTy (arr A t u)) (snd∧ (bfCtx Δ) bf))
    ...   | scσ , lσ , eg = scσ , sc-ty[] (arr A t u) σ scC scσ , good (conn d σ lσ′ eg)
      where
      bfC : T (bfTy (arr A t u))
      bfC = fst∧ (bfTy (arr A t u)) (snd∧ (bfCtx Δ) bf)
      lσ′ : lenₛ σ ≡ P.len Θ₀
      lσ′ = trans lσ (len-p Θ₀)
      scC : T (scTy? (lenₛ σ) (arr A t u))
      scC = subst (λ n → T (scTy? n (arr A t u))) (sym lσ) (ty-sc′ dt (okΘ Θ₀) bfC)
      cfC : T (cfTy (arr A t u))
      cfC = cohdata d dt bfC (snd∧ (headFree Δ A t u) sd)
      nonempty : ∀ τ → lenₛ τ ≡ P.len Θ₀ → Σ Sub λ τ′ → Σ Tm λ s → τ ≡ τ′ ,ₛ s
      nonempty ⟨⟩       l = ⊥-elim (ps-ne d (sym l))
      nonempty (τ ,ₛ s) _ = τ , s , refl
      closed-not-cf : ∀ τ Θ → EG τ Θ → lenₛ τ ≡ P.len Θ₀ → T (scSub? 0 τ) → ¬ T (cfSub τ)
      closed-not-cf τ Θ g l c with nonempty τ l
      closed-not-cf .(τ′ ,ₛ s) ε () l c | τ′ , s , refl
      closed-not-cf .(τ′ ,ₛ s) (Θ ▸[ _ ] _) (_ , gs) l c | τ′ , s , refl =
        λ cf → snd (good-t⁻ (scTm? 0 s) (snd∧ (scSub? 0 τ′) c) gs) (snd∧ (cfSub τ′) cf)
      nc-not-closed : ∀ τ → NC τ → lenₛ τ ≡ P.len Θ₀ → ¬ T (scSub? 0 τ)
      nc-not-closed τ n l c with nonempty τ l
      nc-not-closed .(τ′ ,ₛ s) (_ , ns) l c | τ′ , s , refl = ns (snd∧ (scSub? 0 τ′) c)
      good : T (scSub? 0 σ) ⊎ NC σ → Good (coh (embCtx Θ₀) (arr A t u) σ) (arr A t u [ σ ]ty)
      good (inl c) = good-t (scSub? 0 σ) c
        (sc-ty[] (arr A t u) σ scC c ,
         λ cf → closed-not-cf σ _ eg lσ′ c
                  (snd∧ (cfTy (arr A t u)) (snd∧ (cfCtx (embCtx Θ₀)) cf)))
      good (inr n) = good-f (scSub? 0 σ) (nc-not-closed σ n lσ′)
        (and {cfCtx (embCtx Θ₀)} (cfCtx-p Θ₀) (and {cfTy (arr A t u)} cfC cfσ) ,
         cf-ty[] (arr A t u) σ cfC cfσ)
        where
        cfσ : T (cfSub σ)
        cfσ = eg-nc-cf σ _ eg n

    cohdata : ∀ {Θ₀ x A t u} → Θ₀ ⊢ps₀ x ∶ P.⋆ → embCtx Θ₀ ⊢ty arr A t u → T (bfTy (arr A t u)) →
              T (varSide (embCtx Θ₀) A t u) → T (cfTy (arr A t u))
    cohdata {Θ₀} {_} {A} {t} d (arr-wf da db) bfC vs =
      coh-cf d (snd (snd (tm-inv da (okΘ Θ₀) (fst∧ (bfTm t) (snd∧ (bfTy A) bfC)))))
               (snd (snd (tm-inv db (okΘ Θ₀) (snd∧ (bfTm t) (snd∧ (bfTy A) bfC)))))
               vs

    sub-inv : ∀ {Γ σ Θ} → Γ ⊢sub σ ∶ Θ → CtxOK Γ → T (bfSub σ) →
              T (scSub? (len Γ) σ) × ((lenₛ σ ≡ len Θ) × EG σ Θ)
    sub-inv (⟨⟩-wf _) _ _ = tt , refl , tt
    sub-inv (,-wf {σ} {Θ} {t} s d _) ok bf with sub-inv s ok (fst∧ (bfSub σ) bf)
                                              | tm-inv d ok (snd∧ (bfSub σ) bf)
    ... | scσ , l , eg | sct , _ , g = and {scSub? _ σ} scσ sct , cong suc l , eg , g

  ----------------------------------------------------------------------
  -- The theorem: a typable coherence has a constant-free context and
  -- type.

  coh-const-free : ∀ {Δ A t u} → Δ ⊢ps → Δ ⊢ty arr A t u → T (cattSide Δ A t u) →
                   T (cfCtx Δ) × T (cfTy (arr A t u))
  coh-const-free {Δ} {A} {t} {u} (Θ₀ , e , ps d) dt sd with toPure-sound Δ e
  ... | refl = cfCtx-p Θ₀ ,
    cohdata d dt (snd∧ (bfCtx Δ) (fst∧ (headFree Δ A t u) sd)) (snd∧ (headFree Δ A t u) sd)

------------------------------------------------------------------------
-- Moving derivations between two side conditions (any mark judgment),
-- given a conversion at each coherence that may use the coherence's
-- own derivations in the source system.

module Transfer
  (s₁ s₂ : Ctx → Ty → Tm → Tm → Bool)
  (mark : Ctx → BM.Mark → Tm → Bool)
  where
  module S₁ = CaTTExp.Binder.TypingWith 𝕊 s₁ mark
  module S₂ = CaTTExp.Binder.TypingWith 𝕊 s₂ mark

  module _ (conv : ∀ {Δ A t u} → Δ ⊢ps → S₁._⊢ty_ Δ (arr A t u) → T (s₁ Δ A t u) → T (s₂ Δ A t u)) where
    mutual
      ctx→ : ∀ {Γ} → S₁._⊢ctx Γ → S₂._⊢ctx Γ
      ctx→ S₁.ε-wf       = S₂.ε-wf
      ctx→ (S₁.▸-wf c a) = S₂.▸-wf (ctx→ c) (ty→ a)

      ty→ : ∀ {Γ A} → S₁._⊢ty_ Γ A → S₂._⊢ty_ Γ A
      ty→ (S₁.⋆-wf c)     = S₂.⋆-wf (ctx→ c)
      ty→ (S₁.arr-wf a b) = S₂.arr-wf (tm→ a) (tm→ b)

      tm→ : ∀ {Γ t A} → S₁._⊢tm_∶_ Γ t A → S₂._⊢tm_∶_ Γ t A
      tm→ (S₁.var-wf c e)            = S₂.var-wf (ctx→ c) e
      tm→ (S₁.coh-wf p c a s σ)      = S₂.coh-wf p (ctx→ c) (ty→ a) (conv p a s) (sub→ σ)
      tm→ (S₁.cst-wf c v)            = S₂.cst-wf (ctx→ c) v
      tm→ (S₁.bnd-wf sc lc c bs as)  = S₂.bnd-wf sc lc (ctx→ c) bs (args→ as)

      sub→ : ∀ {Γ σ Δ} → S₁._⊢sub_∶_ Γ σ Δ → S₂._⊢sub_∶_ Γ σ Δ
      sub→ (S₁.⟨⟩-wf c)     = S₂.⟨⟩-wf (ctx→ c)
      sub→ (S₁.,-wf σ t m)  = S₂.,-wf (sub→ σ) (tm→ t) m

      args→ : ∀ {Γ ts Θ} → S₁._⊢args_∶_ Γ ts Θ → S₂._⊢args_∶_ Γ ts Θ
      args→ (S₁.⟨⟩-a c)     = S₂.⟨⟩-a (ctx→ c)
      args→ (S₁.,-a as t m) = S₂.,-a (args→ as) (tm→ t) m

------------------------------------------------------------------------
-- The kernel whose side condition also forbids constants in the
-- coherence's context and type.

cattSideCF : Ctx → Ty → Tm → Tm → Bool
cattSideCF Δ A t u = (cfCtx Δ ∧ cfTy (arr A t u)) ∧ cattSide Δ A t u

-- Both kernels derive the same judgments, for every mark judgment.
module Same (mark : Ctx → BM.Mark → Tm → Bool) where
  module With  = CaTTExp.Binder.TypingWith 𝕊 cattSide mark
  module NoCst = CaTTExp.Binder.TypingWith 𝕊 cattSideCF mark

  private
    module To   = Transfer cattSide cattSideCF mark
    module From = Transfer cattSideCF cattSide mark

    to : ∀ {Δ A t u} → Δ ⊢ps → With._⊢ty_ Δ (arr A t u) → T (cattSide Δ A t u) → T (cattSideCF Δ A t u)
    to {Δ} {A} {t} {u} p a s with coh-const-free mark p a s
    ... | c , d = and {cfCtx Δ ∧ cfTy (arr A t u)} (and {cfCtx Δ} c d) s

    from : ∀ {Δ A t u} → Δ ⊢ps → NoCst._⊢ty_ Δ (arr A t u) → T (cattSideCF Δ A t u) → T (cattSide Δ A t u)
    from {Δ} {A} {t} {u} _ _ s = snd∧ (cfCtx Δ ∧ cfTy (arr A t u)) s

  tm⇒ : ∀ {Γ t A} → With._⊢tm_∶_ Γ t A → NoCst._⊢tm_∶_ Γ t A
  tm⇒ = To.tm→ to

  tm⇐ : ∀ {Γ t A} → NoCst._⊢tm_∶_ Γ t A → With._⊢tm_∶_ Γ t A
  tm⇐ = From.tm→ from

  ty⇒ : ∀ {Γ A} → With._⊢ty_ Γ A → NoCst._⊢ty_ Γ A
  ty⇒ = To.ty→ to

  ty⇐ : ∀ {Γ A} → NoCst._⊢ty_ Γ A → With._⊢ty_ Γ A
  ty⇐ = From.ty→ from

  ctx⇒ : ∀ {Γ} → With._⊢ctx Γ → NoCst._⊢ctx Γ
  ctx⇒ = To.ctx→ to

  ctx⇐ : ∀ {Γ} → NoCst._⊢ctx Γ → With._⊢ctx Γ
  ctx⇐ = From.ctx→ from

  sub⇒ : ∀ {Γ σ Δ} → With._⊢sub_∶_ Γ σ Δ → NoCst._⊢sub_∶_ Γ σ Δ
  sub⇒ = To.sub→ to

  sub⇐ : ∀ {Γ σ Δ} → NoCst._⊢sub_∶_ Γ σ Δ → With._⊢sub_∶_ Γ σ Δ
  sub⇐ = From.sub→ from
