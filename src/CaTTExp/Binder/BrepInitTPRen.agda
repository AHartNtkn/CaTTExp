------------------------------------------------------------------------
-- S52(b4): renaming of derivations of binder-free syntax, into any
-- context (which may contain binder terms), for every signature with
-- closed constant types, every side condition and every mark judgment
-- stable under renaming at binder-free terms (MarkRenB; true of
-- varMark), with no BinderLaws.
--
-- CaTTExp.Binder.Rename needs BinderLaws for the signature because a
-- binder occurrence in the renamed derivation must be renamed under
-- its interface. Here the renamed syntax has no binder occurrence
-- (`nb`), so that case never arises; the target context Γ′ is
-- arbitrary. The source context must be binder-free too, since the
-- scoping of its entry types is read off its derivation.
--
-- The application (`reopen`): if Δ is scoped over Γ, Γ ⧺ openTel Δ is
-- well formed, Γ and Δ
-- are binder-free, and Γ ⧺ Ξ is well formed for any Ξ (binders
-- allowed), then Δ opened again after Γ ⧺ Ξ is well formed. This is
-- the opened-telescope premise of a binder over Δ typed inside an
-- extension of Γ, e.g. W = ∀Δ.X_j and the leg π_j in the body of η at
-- a sort source, whose context ends with entries that contain binder
-- terms. It replaces weakening for BrepCoh (S52(b1′)) at these uses.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Mark as BM
import CaTTExp.Binder.Laws as Laws

module CaTTExp.Binder.BrepInitTPRen
  (𝕊 : Signature)
  (side : Signature.Ctx 𝕊 → Signature.Ty 𝕊 → Signature.Tm 𝕊 → Signature.Tm 𝕊 → Bool)
  (mark : Signature.Ctx 𝕊 → BM.Mark → Signature.Tm 𝕊 → Bool)
  where

open Signature 𝕊
open import CaTTExp.Binder.SyntaxLemmas K B
open import CaTTExp.Binder.TypingWith 𝕊 side mark
open import CaTTExp.Binder.Scoping 𝕊 side mark using (lookup-<)
open import CaTTExp.Binder.Rename 𝕊 side mark
  using (_⊢ren_∶_; mkRen; lookupₛ-top; lookupₛ-pop; lookup-top; lookup-pop;
         marksAt-top; marksAt-pop; ==-transport; ==-self; id-ty; id-tel; lookup-id)
open _⊢ren_∶_
open Laws 𝕊 using (Closed)

private
  just-inj′ : ∀ {X : Set} {x y : X} → just x ≡ just y → x ≡ y
  just-inj′ refl = refl

------------------------------------------------------------------------
-- Binder-free syntax: no binder occurrence anywhere.

mutual
  nbTy : Ty → Bool
  nbTy ⋆           = true
  nbTy (arr A t u) = nbTy A ∧ nbTm t ∧ nbTm u

  nbTm : Tm → Bool
  nbTm (var _)       = true
  nbTm (bvar _ _)    = true
  nbTm (coh Θ A σ)   = nbCtx Θ ∧ nbTy A ∧ nbSub σ
  nbTm (cst _)       = true
  nbTm (bnd _ _ _ _) = false

  nbCtx : Ctx → Bool
  nbCtx ε             = true
  nbCtx (Γ ▸[ _ ] A) = nbCtx Γ ∧ nbTy A

  nbSub : Sub → Bool
  nbSub ⟨⟩       = true
  nbSub (σ ,ₛ t) = nbSub σ ∧ nbTm t

nb-pick : ∀ ts j d → T (nbSub ts) → T (nbTm d) → T (nbTm (pickOr ts j d))
nb-pick ⟨⟩       j d _ q = q
nb-pick (σ ,ₛ t) j d p q with j ==ℕ lenₛ σ
... | true  = snd (T∧ {nbSub σ} p)
... | false = nb-pick σ j d (fst (T∧ {nbSub σ} p)) q

mutual
  nb-opTy : ∀ d ts A → T (nbSub ts) → T (nbTy A) → T (nbTy (opTy d ts A))
  nb-opTy d ts ⋆ _ _ = tt
  nb-opTy d ts (arr A t u) p q =
    let (a , r) = T∧ {nbTy A} q ; (b , c) = T∧ {nbTm t} r in
    ∧T (nb-opTy d ts A p a) (∧T (nb-opTm d ts t p b) (nb-opTm d ts u p c))

  nb-opTm : ∀ d ts t → T (nbSub ts) → T (nbTm t) → T (nbTm (opTm d ts t))
  nb-opTm d ts (var i) _ _ = tt
  nb-opTm d ts (bvar e j) p _ with e ==ℕ d
  ... | true  = nb-pick ts j (bvar e j) p tt
  ... | false = tt
  nb-opTm d ts (coh Θ A σ) p q =
    let (a , r) = T∧ {nbCtx Θ} q ; (b , c) = T∧ {nbTy A} r in ∧T a (∧T b (nb-opSub d ts σ p c))
  nb-opTm d ts (cst k) _ _ = tt
  nb-opTm d ts (bnd _ _ _ _) _ ()

  nb-opSub : ∀ d ts σ → T (nbSub ts) → T (nbSub σ) → T (nbSub (opSub d ts σ))
  nb-opSub d ts ⟨⟩ _ _ = tt
  nb-opSub d ts (σ ,ₛ t) p q =
    let (a , b) = T∧ {nbSub σ} q in ∧T (nb-opSub d ts σ p a) (nb-opTm d ts t p b)

nb-fresh : ∀ n k → T (nbSub (fresh n k))
nb-fresh n zero    = tt
nb-fresh n (suc k) = ∧T (nb-fresh n k) tt

nbTel-open : ∀ Γ n Δ → T (nbCtx Γ) → T (nbCtx Δ) → T (nbCtx (Γ ⧺ openTel n Δ))
nbTel-open Γ n ε             p _ = p
nbTel-open Γ n (Δ ▸[ ms ] A) p q =
  let (a , b) = T∧ {nbCtx Δ} q in
  ∧T (nbTel-open Γ n Δ p a) (nb-opTy 0 (fresh n (len Δ)) A (nb-fresh n (len Δ)) b)

------------------------------------------------------------------------
-- Scoping of binder-free derivations (no BinderLaws: the only use of
-- the laws in CaTTExp.Binder.Scoping is at a binder occurrence).

module _ (closed : Closed) where

  mutual
    ctx-lookupB : ∀ {Γ i A} → Γ ⊢ctx → T (nbCtx Γ) → lookup Γ i ≡ just A →
                  T (i <ℕ len Γ) × T (scTy? (len Γ) A)
    ctx-lookupB {Γ ▸[ _ ] B} {i} {A} (▸-wf w b) nb eq with i ==ℕ len Γ in e
    ... | true  = ==→<suc i (len Γ) e
                , subst (λ X → T (scTy? (suc (len Γ)) X)) (just-inj′ eq)
                        (scTy-suc {len Γ} B (ty-scB b (fst (T∧ {nbCtx Γ} nb)) (snd (T∧ {nbCtx Γ} nb))))
    ... | false = let (p , a) = ctx-lookupB w (fst (T∧ {nbCtx Γ} nb)) eq in
                  <-suc i (len Γ) p , scTy-suc {len Γ} A a

    ty-scB : ∀ {Γ A} → Γ ⊢ty A → T (nbCtx Γ) → T (nbTy A) → T (scTy? (len Γ) A)
    ty-scB (⋆-wf _)     _ _ = tt
    ty-scB {A = arr A t u} (arr-wf d e) nΓ q =
      let (a , r) = T∧ {nbTy A} q ; (b , c) = T∧ {nbTm t} r in
      ∧T (tm-ty-scB d nΓ b) (∧T (tm-scB d nΓ b) (tm-scB e nΓ c))

    tm-scB : ∀ {Γ t A} → Γ ⊢tm t ∶ A → T (nbCtx Γ) → T (nbTm t) → T (scTm? (len Γ) t)
    tm-scB (var-wf w eq) nΓ _ = fst (ctx-lookupB w nΓ eq)
    tm-scB {t = coh Θ B σ} (coh-wf _ _ _ _ s) nΓ q =
      fst (sub-scB s nΓ (snd (T∧ {nbTy B} (snd (T∧ {nbCtx Θ} q)))))
    tm-scB (cst-wf _ _) _ _ = tt
    tm-scB (bnd-wf _ _ _ _ _) _ ()

    tm-ty-scB : ∀ {Γ t A} → Γ ⊢tm t ∶ A → T (nbCtx Γ) → T (nbTm t) → T (scTy? (len Γ) A)
    tm-ty-scB (var-wf w eq) nΓ _ = snd (ctx-lookupB w nΓ eq)
    tm-ty-scB (coh-wf {Δ = Θ} {A = A} {t} {u} {σ} _ w a _ s) nΓ q =
      let (nΘ , r) = T∧ {nbCtx Θ} q ; (nA , nσ) = T∧ {nbTy (arr A t u)} r
          (sσ , l) = sub-scB s nΓ nσ in
      sc-ty[] (arr A t u) σ (subst (λ n → T (scTy? n (arr A t u))) (sym l) (ty-scB a nΘ nA)) sσ
    tm-ty-scB {Γ} (cst-wf {k} _ _) _ _ = scTy-mono (len Γ) (ty k) (closed k)
    tm-ty-scB (bnd-wf _ _ _ _ _) _ ()

    sub-scB : ∀ {Γ σ Δ} → Γ ⊢sub σ ∶ Δ → T (nbCtx Γ) → T (nbSub σ) → T (scSub? (len Γ) σ) × (lenₛ σ ≡ len Δ)
    sub-scB (⟨⟩-wf _) _ _ = tt , refl
    sub-scB {σ = σ ,ₛ t} (,-wf s d _) nΓ q =
      let (a , b) = T∧ {nbSub σ} q ; (p , l) = sub-scB s nΓ a in ∧T p (tm-scB d nΓ b) , cong suc l

  sub-len : ∀ {Γ σ Δ} → Γ ⊢sub σ ∶ Δ → lenₛ σ ≡ len Δ
  sub-len (⟨⟩-wf _)    = refl
  sub-len (,-wf s _ _) = cong suc (sub-len s)

------------------------------------------------------------------------
-- Renaming of binder-free derivations into any context.

  -- The mark judgment is stable under renaming at binder-free terms.
  MarkRenB : Set
  MarkRenB = ∀ {Γ Γ′ ρ t A m} → Γ′ ⊢ren ρ ∶ Γ → Γ ⊢tm t ∶ A → T (nbTm t) →
             T (mark Γ m t) → T (mark Γ′ m (t [ ρ ]tm))

  module _ (mren : MarkRenB) where

    private
      scTyAt : ∀ {m n} A → m ≡ n → T (scTy? m A) → T (scTy? n A)
      scTyAt A refl p = p

    marksOK-renB : ∀ {Γ Γ′ ρ t A} ms → Γ′ ⊢ren ρ ∶ Γ → Γ ⊢tm t ∶ A → T (nbTm t) →
                   T (marksOK Γ ms t) → T (marksOK Γ′ ms (t [ ρ ]tm))
    marksOK-renB []       r d _ _ = tt
    marksOK-renB {Γ} {t = t} (m ∷ ms) r d n p =
      let (a , b) = T∧ {mark Γ m t} p in ∧T (mren r d n a) (marksOK-renB ms r d n b)

    mutual
      tm-renB : ∀ {Γ Γ′ t A ρ} → Γ ⊢tm t ∶ A → T (nbTm t) → Γ′ ⊢ren ρ ∶ Γ →
                Γ′ ⊢tm t [ ρ ]tm ∶ A [ ρ ]ty
      tm-renB (var-wf {i} w eq) _ r with look r i eq
      ... | j , e , l , _ rewrite e = var-wf (ctx r) l
      tm-renB {Γ′ = Γ′} {ρ = ρ} (coh-wf {Δ = Θ} {A} {t} {u} {τ} p w a ok sτ) q r =
        let (nΘ , q′) = T∧ {nbCtx Θ} q ; (nA , nτ) = T∧ {nbTy (arr A t u)} q′ in
        subst (Γ′ ⊢tm coh Θ (arr A t u) (τ ∘ ρ) ∶_)
          (sym (assoc-ty (arr A t u) τ ρ (scTyAt (arr A t u) (sym (sub-len sτ)) (ty-scB a nΘ nA))))
          (coh-wf p w a ok (sub-renB w nΘ sτ nτ r))
      tm-renB {Γ′ = Γ′} {ρ = ρ} (cst-wf {k} _ v) _ r =
        subst (Γ′ ⊢tm cst k ∶_) (sym (closed-ty (ty k) ρ (closed k))) (cst-wf (ctx r) v)
      tm-renB (bnd-wf _ _ _ _ _) () r

      ty-renB : ∀ {Γ Γ′ A ρ} → Γ ⊢ty A → T (nbTy A) → Γ′ ⊢ren ρ ∶ Γ → Γ′ ⊢ty A [ ρ ]ty
      ty-renB (⋆-wf _)     _ r = ⋆-wf (ctx r)
      ty-renB {A = arr A t u} (arr-wf d e) q r =
        let (a , q′) = T∧ {nbTy A} q ; (b , c) = T∧ {nbTm t} q′ in
        arr-wf (tm-renB d b r) (tm-renB e c r)

      sub-renB : ∀ {Θ Γ Γ′ τ ρ} → Θ ⊢ctx → T (nbCtx Θ) → Γ ⊢sub τ ∶ Θ → T (nbSub τ) →
                 Γ′ ⊢ren ρ ∶ Γ → Γ′ ⊢sub τ ∘ ρ ∶ Θ
      sub-renB _ _ (⟨⟩-wf _) _ r = ⟨⟩-wf (ctx r)
      sub-renB {Θ ▸[ ms ] A} {Γ′ = Γ′} {τ ,ₛ t} {ρ} (▸-wf w a) nΘ (,-wf sτ d o) q r =
        let (nΘ′ , nA) = T∧ {nbCtx Θ} nΘ ; (nτ , nt) = T∧ {nbSub τ} q in
        ,-wf (sub-renB w nΘ′ sτ nτ r)
          (subst (Γ′ ⊢tm t [ ρ ]tm ∶_)
            (assoc-ty A τ ρ (scTyAt A (sym (sub-len sτ)) (ty-scB a nΘ′ nA)))
            (tm-renB d nt r))
          (marksOK-renB ms r d nt o)

    ----------------------------------------------------------------------
    -- A renaming extends under an opened binder-free telescope (as
    -- Rename.tel-ren), from a binder-free source context.

    tel-renB : ∀ {Γ Γ′ ρ} Δ → T (nbCtx Γ) → T (nbCtx Δ) →
               (Γ ⧺ openTel (len Γ) Δ) ⊢ctx → Γ′ ⊢ren ρ ∶ Γ → T (scTel? (len Γ) Δ) →
               (Γ′ ⧺ openTel (len Γ′) (Δ [ ρ ]tel)) ⊢ren (ρ ++ₛ fresh (len Γ′) (len Δ)) ∶ (Γ ⧺ openTel (len Γ) Δ)
    tel-renB ε _ _ _ r _ = r
    tel-renB {Γ} {Γ′} {ρ} (Δ ▸[ ms ] A) nΓ nΔA (▸-wf wΞ a) r p =
      subst (λ Z → ((Γ′ ⧺ openTel n′ (Δ [ ρ ]tel)) ▸[ ms ] Z) ⊢ren ρ′ ,ₛ var (n′ + k) ∶ ((Γ ⧺ Ξ) ▸[ ms ] X))
            E r″
      where
      n  = len Γ
      n′ = len Γ′
      k  = len Δ
      Ξ  = openTel n Δ
      Ξ′ = openTel n′ (Δ [ ρ ]tel)
      X  = opTy 0 (fresh n k) A
      nΔ = fst (T∧ {nbCtx Δ} nΔA)
      nA = snd (T∧ {nbCtx Δ} nΔA)
      nX : T (nbTy X)
      nX = nb-opTy 0 (fresh n k) A (nb-fresh n k) nA
      nΓΞ : T (nbCtx (Γ ⧺ Ξ))
      nΓΞ = nbTel-open Γ n Δ nΓ nΔ
      pΔ = fst (T∧ {scTel? n Δ} p)
      pA = snd (T∧ {scTel? n Δ} p)
      ρ′ = ρ ++ₛ fresh n′ k
      r′ : (Γ′ ⧺ Ξ′) ⊢ren ρ′ ∶ (Γ ⧺ Ξ)
      r′ = tel-renB Δ nΓ nΔ wΞ r pΔ
      X′ = X [ ρ′ ]ty
      a′ : (Γ′ ⧺ Ξ′) ⊢ty X′
      a′ = ty-renB a nX r′

      lenρ : lenₛ ρ ≡ n
      lenρ = leq r
      lenΞ′ : len (Γ′ ⧺ Ξ′) ≡ n′ + k
      lenΞ′ = trans (len-⧺ Γ′ Ξ′) (cong (n′ +_) (trans (len-openTel n′ (Δ [ ρ ]tel)) (len-tel[] Δ ρ)))

      E : X′ ≡ opTy 0 (fresh n′ (len (Δ [ ρ ]tel))) (A [ ρ ]ty)
      E = trans (op-[]ty 0 (fresh n k) A ρ′ (lc r′))
                (cong₂ (opTy 0)
                  (trans (cong (λ m → fresh m k ∘ ρ′) (sym lenρ))
                         (trans (fresh-∘ ρ n′ k) (cong (fresh n′) (sym (len-tel[] Δ ρ)))))
                  (ext-ty-++ A ρ (fresh n′ k) (subst (λ m → T (scTy? m A)) (sym lenρ) pA)))

      w″ : ((Γ′ ⧺ Ξ′) ▸[ ms ] X′) ⊢ctx
      w″ = ▸-wf (ctx r′) a′

      scX : T (scTy? (lenₛ ρ′) X)
      scX = scTyAt X (sym (leq r′)) (ty-scB a nΓΞ nX)

      lk : ∀ i {T₀} → lookup ((Γ ⧺ Ξ) ▸[ ms ] X) i ≡ just T₀ →
           Σ Nat λ j → (lookupₛ (ρ′ ,ₛ var (n′ + k)) i ≡ var j)
                     × (lookup ((Γ′ ⧺ Ξ′) ▸[ ms ] X′) j ≡ just (T₀ [ ρ′ ,ₛ var (n′ + k) ]ty))
                     × (marksAt ((Γ′ ⧺ Ξ′) ▸[ ms ] X′) j ≡ marksAt ((Γ ⧺ Ξ) ▸[ ms ] X) i)
      lk i {T₀} eq with i ==ℕ len (Γ ⧺ Ξ) in e
      ... | true  =
        n′ + k
        , lookupₛ-top ρ′ _ i (trans (==-transport i (leq r′)) e)
        , trans (lookup-top (Γ′ ⧺ Ξ′) {ms} X′ (n′ + k) (==-self (sym lenΞ′)))
                (cong just (trans (sym (ext-ty X ρ′ (var (n′ + k)) scX))
                                  (cong (_[ ρ′ ,ₛ var (n′ + k) ]ty) (just-inj′ eq))))
        , marksAt-top (Γ′ ⧺ Ξ′) ms X′ (n′ + k) (==-self (sym lenΞ′))
      ... | false with look r′ i eq
      ...   | j , ej , lj , mj =
        j
        , trans (lookupₛ-pop ρ′ _ i (trans (==-transport i (leq r′)) e)) ej
        , trans (lookup-pop (Γ′ ⧺ Ξ′) {ms} X′ j
                   (<→≢ j (len (Γ′ ⧺ Ξ′)) (lookup-< (Γ′ ⧺ Ξ′) j lj)))
                (trans lj (cong just (sym (ext-ty T₀ ρ′ (var (n′ + k))
                   (scTyAt T₀ (sym (leq r′)) (snd (ctx-lookupB wΞ nΓΞ eq)))))))
        , trans (marksAt-pop (Γ′ ⧺ Ξ′) ms X′ j
                   (<→≢ j (len (Γ′ ⧺ Ξ′)) (lookup-< (Γ′ ⧺ Ξ′) j lj)))
                mj

      r″ : ((Γ′ ⧺ Ξ′) ▸[ ms ] X′) ⊢ren ρ′ ,ₛ var (n′ + k) ∶ ((Γ ⧺ Ξ) ▸[ ms ] X)
      r″ = mkRen w″ (cong suc (leq r′)) (∧T (lc r′) tt)
             (∧T (scSub-suc ρ′ (sc r′))
                 (subst (λ m → T ((n′ + k) <ℕ suc m)) (sym lenΞ′) (<-self (n′ + k))))
             lk

    ----------------------------------------------------------------------
    -- The prefix renaming and re-opening a telescope after an extension.

    prefix-wfB : ∀ Γ Ξ → (Γ ⧺ Ξ) ⊢ctx → Γ ⊢ctx
    prefix-wfB Γ ε             w          = w
    prefix-wfB Γ (Ξ ▸[ _ ] _) (▸-wf w _) = prefix-wfB Γ Ξ w

    lookup-preB : ∀ Γ Ξ c → T (c <ℕ len Γ) → lookup (Γ ⧺ Ξ) c ≡ lookup Γ c
    lookup-preB Γ ε             c p = refl
    lookup-preB Γ (Ξ ▸[ ms ] A) c p rewrite len-⧺ Γ Ξ | <→≢ c (len Γ + len Ξ) (<-+ c (len Γ) (len Ξ) p) =
      lookup-preB Γ Ξ c p

    marksAt-preB : ∀ Γ Ξ c → T (c <ℕ len Γ) → marksAt (Γ ⧺ Ξ) c ≡ marksAt Γ c
    marksAt-preB Γ ε             c p = refl
    marksAt-preB Γ (Ξ ▸[ ms ] A) c p rewrite len-⧺ Γ Ξ | <→≢ c (len Γ + len Ξ) (<-+ c (len Γ) (len Ξ) p) =
      marksAt-preB Γ Ξ c p

    sc-up : ∀ Γ Ξ σ → T (scSub? (len Γ) σ) → T (scSub? (len (Γ ⧺ Ξ)) σ)
    sc-up Γ ε             σ p = p
    sc-up Γ (Ξ ▸[ _ ] _) σ p = scSub-suc σ (sc-up Γ Ξ σ p)

    -- Γ ⧺ Ξ ⊢ren id ∶ Γ, for binder-free Γ and any Ξ.
    wkRen : ∀ Γ Ξ → (Γ ⧺ Ξ) ⊢ctx → T (nbCtx Γ) → (Γ ⧺ Ξ) ⊢ren fresh 0 (len Γ) ∶ Γ
    wkRen Γ Ξ w nΓ =
      mkRen w (lenₛ-fresh 0 (len Γ)) (lc-fresh 0 (len Γ)) (sc-up Γ Ξ (fresh 0 (len Γ)) (sc-fresh 0 (len Γ))) lk
      where
      wΓ = prefix-wfB Γ Ξ w
      lk : ∀ i {A} → lookup Γ i ≡ just A →
           Σ Nat λ j → (lookupₛ (fresh 0 (len Γ)) i ≡ var j) × (lookup (Γ ⧺ Ξ) j ≡ just (A [ fresh 0 (len Γ) ]ty))
                     × (marksAt (Γ ⧺ Ξ) j ≡ marksAt Γ i)
      lk i {A} eq =
        let (p , sA) = ctx-lookupB wΓ nΓ eq in
        i , lookup-id (len Γ) i p
          , trans (lookup-preB Γ Ξ i p) (trans eq (cong just (sym (id-ty (len Γ) A sA))))
          , marksAt-preB Γ Ξ i p

    -- Re-opening: Δ opened after Γ is well formed, so it is after any
    -- well-formed extension Γ ⧺ Ξ.
    reopen : ∀ Γ Ξ Δ → T (nbCtx Γ) → T (nbCtx Δ) → T (scTel? (len Γ) Δ) →
             (Γ ⧺ openTel (len Γ) Δ) ⊢ctx → (Γ ⧺ Ξ) ⊢ctx →
             ((Γ ⧺ Ξ) ⧺ openTel (len (Γ ⧺ Ξ)) Δ) ⊢ctx
    reopen Γ Ξ Δ nΓ nΔ sΔ wΔ wΞ =
      subst (λ D → ((Γ ⧺ Ξ) ⧺ openTel (len (Γ ⧺ Ξ)) D) ⊢ctx) (id-tel (len Γ) Δ sΔ)
            (ctx (tel-renB Δ nΓ nΔ wΔ (wkRen Γ Ξ wΞ nΓ) sΔ))

------------------------------------------------------------------------
-- The opened variables of Δ, in any extension of Γ ⧺ openTel Δ, are
-- arguments for Δ.

⧺-assoc : ∀ Γ Ξ₁ Ξ₂ → (Γ ⧺ Ξ₁) ⧺ Ξ₂ ≡ Γ ⧺ (Ξ₁ ⧺ Ξ₂)
⧺-assoc Γ Ξ₁ ε             = refl
⧺-assoc Γ Ξ₁ (Ξ₂ ▸[ ms ] A) = cong (_▸[ ms ] A) (⧺-assoc Γ Ξ₁ Ξ₂)

-- Every variable carries its own marks (true of varMark).
SelfMark : Set
SelfMark = ∀ Γ i → T (marksOK Γ (marksAt Γ i) (var i))

module _ (selfm : SelfMark) where

  private
    lookup-pre′ : ∀ Γ Ξ c → T (c <ℕ len Γ) → lookup (Γ ⧺ Ξ) c ≡ lookup Γ c
    lookup-pre′ Γ ε             c p = refl
    lookup-pre′ Γ (Ξ ▸[ ms ] A) c p rewrite len-⧺ Γ Ξ | <→≢ c (len Γ + len Ξ) (<-+ c (len Γ) (len Ξ) p) =
      lookup-pre′ Γ Ξ c p

    ctx-pre : ∀ Γ Ξ → (Γ ⧺ Ξ) ⊢ctx → Γ ⊢ctx
    ctx-pre Γ ε             w          = w
    ctx-pre Γ (Ξ ▸[ _ ] _) (▸-wf w _) = ctx-pre Γ Ξ w

  open-args : ∀ Γ Δ Ξ → ((Γ ⧺ openTel (len Γ) Δ) ⧺ Ξ) ⊢ctx →
              ((Γ ⧺ openTel (len Γ) Δ) ⧺ Ξ) ⊢args fresh (len Γ) (len Δ) ∶ Δ
  open-args Γ ε Ξ w = ⟨⟩-a w
  open-args Γ (Δ ▸[ ms ] A) Ξ w =
    ,-a (subst (_⊢args fresh n k ∶ Δ) (sym E) (open-args Γ Δ ((ε ▸[ ms ] X) ⧺ Ξ) (subst _⊢ctx E w)))
        (var-wf w lookX)
        (subst (λ M → T (marksOK Γ′ M (var (n + k)))) mk (selfm Γ′ (n + k)))
    where
    n = len Γ
    k = len Δ
    X = opTy 0 (fresh n k) A
    Γ₀ = Γ ⧺ openTel n Δ
    Γ′ = (Γ₀ ▸[ ms ] X) ⧺ Ξ
    E : Γ′ ≡ Γ₀ ⧺ ((ε ▸[ ms ] X) ⧺ Ξ)
    E = ⧺-assoc Γ₀ (ε ▸[ ms ] X) Ξ
    lenΓ₀ : len Γ₀ ≡ n + k
    lenΓ₀ = trans (len-⧺ Γ (openTel n Δ)) (cong (n +_) (len-openTel n Δ))
    top : ((n + k) ==ℕ len Γ₀) ≡ true
    top = ==-self (sym lenΓ₀)
    lt : T ((n + k) <ℕ len (Γ₀ ▸[ ms ] X))
    lt = ==→<suc (n + k) (len Γ₀) top
    lookX : lookup Γ′ (n + k) ≡ just X
    lookX = trans (lookup-pre′ (Γ₀ ▸[ ms ] X) Ξ (n + k) lt) (lookup-top Γ₀ {ms} X (n + k) top)
    mk : marksAt Γ′ (n + k) ≡ ms
    mk = trans (mkpre (Γ₀ ▸[ ms ] X) Ξ (n + k) lt) (marksAt-top Γ₀ ms X (n + k) top)
      where
      mkpre : ∀ Γ Ξ c → T (c <ℕ len Γ) → marksAt (Γ ⧺ Ξ) c ≡ marksAt Γ c
      mkpre Γ ε             c p = refl
      mkpre Γ (Ξ ▸[ ms ] A) c p rewrite len-⧺ Γ Ξ | <→≢ c (len Γ + len Ξ) (<-+ c (len Γ) (len Ξ) p) =
        mkpre Γ Ξ c p

------------------------------------------------------------------------
-- varMark satisfies both mark hypotheses.

∈M-self : ∀ m → T (m BM.==M m)
∈M-self BM.minv       = tt
∈M-self BM.mps        = tt
∈M-self (BM.mgrpd k)  = ==ℕ-refl k
∈M-self (BM.mtrunc k) = ==ℕ-refl k
∈M-self (BM.mmix g)   = BM.==G-refl g

private
  ∈-all : ∀ ns ms → (∀ m → T (m BM.∈M ns) → T (m BM.∈M ms)) → T (all (λ m → m BM.∈M ms) ns)
  ∈-all []       ms f = tt
  ∈-all (n ∷ ns) ms f = ∧T (f n (∨-l (∈M-self n))) (∈-all ns ms (λ m p → f m (∨-r {m BM.==M n} p)))
    where
    ∨-l : ∀ {a c} → T a → T (a ∨ c)
    ∨-l {true} _ = tt
    ∨-r : ∀ {a c} → T c → T (a ∨ c)
    ∨-r {true}  _ = tt
    ∨-r {false} p = p

varMark-self : ∀ Γ i → T (all (λ m → varMark Γ m (var i)) (marksAt Γ i))
varMark-self Γ i = ∈-all (marksAt Γ i) (marksAt Γ i) (λ m p → p)

varMark-ren : ∀ {Γ Γ′ ρ t A m} → Γ′ ⊢ren ρ ∶ Γ → Γ ⊢tm t ∶ A →
              T (varMark Γ m t) → T (varMark Γ′ m (t [ ρ ]tm))
varMark-ren {Γ} {Γ′} {m = m} r (var-wf {i} w eq) p with look r i eq
... | j , e , _ , mj rewrite e = subst (λ M → T (m BM.∈M M)) (sym mj) p
