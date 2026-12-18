------------------------------------------------------------------------
-- Unclosing commutes with substitution (ledger S79 (c),
-- notes/catt-aesthetic-audit.md §3.5).
--
-- For every binder signature 𝕊, with `uTm` the map from the closed
-- binder syntax of CaTTExp.Binder.Lift back to 𝕊's open syntax:
--
--   uTm-sub′ : LC σ → uTm (t [ σ ]tm) ≡ (uTm t) [ uSub σ ]tm
--
-- for every closed-binder term t and every locally closed
-- substitution σ (no bound variable of σ refers outside its own term;
-- every substitution built from typed terms is, since no typing rule
-- types a dangling `bvar`). Likewise for types, telescopes and
-- substitutions (`uTy-sub`, `uTel-sub`, `uSub-∘`, stated with the
-- hypothesis on the open side, LC (uSub σ); `uTm-sub` likewise). This is the lemma §3.5 needs: if a closed term is
-- substituted and then unclosed, the result is the unclosed term
-- substituted, so close-then-substitute and substitute-then-close have
-- the same open form whenever unclose inverts closing.
--
-- The statement is unconditional in t: it holds for any raw syntax,
-- typed or not, and for any former (b , p , m), whatever its index.
-- The only hypothesis is LC σ, which is needed: substitution passes
-- under a binder without shifting, while `unclose` moves the parameter
-- arguments under the former's binder with a shift (`openAt`), so a
-- dangling bound variable in σ would be shifted on one side only.
--
-- Also: `uTm` preserves local closure (`lc-uSub`), so the hypothesis
-- can be stated on the closed side (`uTm-sub′`).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature

module CaTTExp.Binder.LiftSubst (𝕊 : Signature) where

open import CaTTExp.Binder.Lift 𝕊
import CaTTExp.Binder.Syntax S.K BL as L


import CaTTExp.Binder.SyntaxLemmas S.K S.B as SL
import CaTTExp.Binder.SyntaxLemmas S.K BL as LL
open SL using (T∧; ∧T; T→≡; <-suc; <→≢)

------------------------------------------------------------------------
-- Prefixes and suffixes of substitutions and contexts commute with
-- substitution.

takeₛ-∘ : ∀ p τ σ → takeₛ p (τ S.∘ σ) ≡ takeₛ p τ S.∘ σ
takeₛ-∘ p S.⟨⟩       σ = refl
takeₛ-∘ p (τ S.,ₛ t) σ rewrite SL.lenₛ-∘ τ σ with S.lenₛ τ <ℕ p
... | true  = cong (S._,ₛ (t S.[ σ ]tm)) (takeₛ-∘ p τ σ)
... | false = takeₛ-∘ p τ σ

dropₛ-∘ : ∀ p τ σ → dropₛ p (τ S.∘ σ) ≡ dropₛ p τ S.∘ σ
dropₛ-∘ p S.⟨⟩       σ = refl
dropₛ-∘ p (τ S.,ₛ t) σ rewrite SL.lenₛ-∘ τ σ with S.lenₛ τ <ℕ p
... | true  = refl
... | false = cong (S._,ₛ (t S.[ σ ]tm)) (dropₛ-∘ p τ σ)

dropS-[] : ∀ p Δ σ → dropS p (Δ S.[ σ ]tel) ≡ dropS p Δ S.[ σ ]tel
dropS-[] p S.ε             σ = refl
dropS-[] p (Δ S.▸[ ms ] A) σ rewrite SL.len-tel[] Δ σ with S.len Δ <ℕ p
... | true  = refl
... | false = cong (S._▸[ ms ] (A S.[ σ ]ty)) (dropS-[] p Δ σ)

------------------------------------------------------------------------
-- Instantiating a prefix leaves syntax that does not mention the
-- binder at depth d alone.

mutual
  ipTy-lc : ∀ d ρ p q A → T (S.lcTy? d A) → ipTy d ρ p q A ≡ A
  ipTy-lc d ρ p q S.⋆ _ = refl
  ipTy-lc d ρ p q (S.arr A t u) h =
    let (a , r) = T∧ {S.lcTy? d A} h ; (b , c) = T∧ {S.lcTm? d t} r in
    cong₂ (λ X (Y : S.Tm × S.Tm) → S.arr X (fst Y) (snd Y))
      (ipTy-lc d ρ p q A a) (cong₂ _,_ (ipTm-lc d ρ p q t b) (ipTm-lc d ρ p q u c))

  ipTm-lc : ∀ d ρ p q t → T (S.lcTm? d t) → ipTm d ρ p q t ≡ t
  ipTm-lc d ρ p q (S.var i) _ = refl
  ipTm-lc d ρ p q (S.bvar e j) h rewrite <→≢ e d h = refl
  ipTm-lc d ρ p q (S.coh Γ A σ) h = cong (S.coh Γ A) (ipSub-lc d ρ p q σ h)
  ipTm-lc d ρ p q (S.cst k) _ = refl
  ipTm-lc d ρ p q (S.bnd b y Δ σ) h =
    let (a , c) = T∧ {S.lcTel? (suc d) Δ} h in
    cong₂ (S.bnd b y) (ipTel-lc (suc d) (S.shSub 0 ρ) p q Δ a) (ipSub-lc d ρ p q σ c)

  ipTel-lc : ∀ d ρ p q Δ → T (S.lcTel? d Δ) → ipTel d ρ p q Δ ≡ Δ
  ipTel-lc d ρ p q S.ε _ = refl
  ipTel-lc d ρ p q (Δ S.▸[ ms ] A) h =
    let (a , b) = T∧ {S.lcTel? d Δ} h in
    cong₂ (S._▸[ ms ]_) (ipTel-lc d ρ p q Δ a) (ipTy-lc d ρ p q A b)

  ipSub-lc : ∀ d ρ p q σ → T (S.lcSub? d σ) → ipSub d ρ p q σ ≡ σ
  ipSub-lc d ρ p q S.⟨⟩ _ = refl
  ipSub-lc d ρ p q (σ S.,ₛ t) h =
    let (a , b) = T∧ {S.lcSub? d σ} h in
    cong₂ S._,ₛ_ (ipSub-lc d ρ p q σ a) (ipTm-lc d ρ p q t b)

------------------------------------------------------------------------
-- Instantiating a prefix commutes with substitution by locally closed
-- terms: ip (ρ ∘ σ) (t [ σ ]) ≡ (ip ρ t) [ σ ].

private
  ip-bvar : ∀ d ρ p q e j σ →
    ipTm d (ρ S.∘ σ) p q (S.bvar e j) ≡ (ipTm d ρ p q (S.bvar e j)) S.[ σ ]tm
  ip-bvar d ρ p q e j σ with e ==ℕ d
  ... | false = refl
  ... | true with j <ℕ p
  ...   | true  = sym (SL.pickOr-∘ ρ σ j (S.bvar e j))
  ...   | false with j <ℕ q
  ...     | true  = refl
  ...     | false = refl

mutual
  ip-[]ty : ∀ d ρ p q A σ → SL.LC σ →
    ipTy d (ρ S.∘ σ) p q (A S.[ σ ]ty) ≡ (ipTy d ρ p q A) S.[ σ ]ty
  ip-[]ty d ρ p q S.⋆ σ _ = refl
  ip-[]ty d ρ p q (S.arr A t u) σ l =
    cong₂ (λ X (Y : S.Tm × S.Tm) → S.arr X (fst Y) (snd Y))
      (ip-[]ty d ρ p q A σ l) (cong₂ _,_ (ip-[]tm d ρ p q t σ l) (ip-[]tm d ρ p q u σ l))

  ip-[]tm : ∀ d ρ p q t σ → SL.LC σ →
    ipTm d (ρ S.∘ σ) p q (t S.[ σ ]tm) ≡ (ipTm d ρ p q t) S.[ σ ]tm
  ip-[]tm d ρ p q (S.var i) σ l =
    ipTm-lc d (ρ S.∘ σ) p q (S.lookupₛ σ i) (SL.lcTm-mono d (S.lookupₛ σ i) (SL.lc-lookup σ i l))
  ip-[]tm d ρ p q (S.bvar e j) σ l = ip-bvar d ρ p q e j σ
  ip-[]tm d ρ p q (S.coh Γ A τ) σ l = cong (S.coh Γ A) (ip-∘ d ρ p q τ σ l)
  ip-[]tm d ρ p q (S.cst k) σ l = refl
  ip-[]tm d ρ p q (S.bnd b y Δ τ) σ l =
    cong₂ (S.bnd b y)
      (trans (cong (λ r → ipTel (suc d) r p q (Δ S.[ σ ]tel)) (sym (SL.sh-∘ 0 ρ σ l)))
             (ip-[]tel (suc d) (S.shSub 0 ρ) p q Δ σ l))
      (ip-∘ d ρ p q τ σ l)

  ip-[]tel : ∀ d ρ p q Δ σ → SL.LC σ →
    ipTel d (ρ S.∘ σ) p q (Δ S.[ σ ]tel) ≡ (ipTel d ρ p q Δ) S.[ σ ]tel
  ip-[]tel d ρ p q S.ε σ _ = refl
  ip-[]tel d ρ p q (Δ S.▸[ ms ] A) σ l =
    cong₂ (S._▸[ ms ]_) (ip-[]tel d ρ p q Δ σ l) (ip-[]ty d ρ p q A σ l)

  ip-∘ : ∀ d ρ p q τ σ → SL.LC σ →
    ipSub d (ρ S.∘ σ) p q (τ S.∘ σ) ≡ (ipSub d ρ p q τ) S.∘ σ
  ip-∘ d ρ p q S.⟨⟩ σ _ = refl
  ip-∘ d ρ p q (τ S.,ₛ t) σ l = cong₂ S._,ₛ_ (ip-∘ d ρ p q τ σ l) (ip-[]tm d ρ p q t σ l)

------------------------------------------------------------------------
-- Unclosing commutes with substitution.

uLenₛ : ∀ σ → S.lenₛ (uSub σ) ≡ L.lenₛ σ
uLenₛ L.⟨⟩       = refl
uLenₛ (σ L.,ₛ _) = cong suc (uLenₛ σ)

uLookup : ∀ σ i → uTm (L.lookupₛ σ i) ≡ S.lookupₛ (uSub σ) i
uLookup L.⟨⟩       i = refl
uLookup (σ L.,ₛ t) i rewrite uLenₛ σ with i ==ℕ L.lenₛ σ
... | true  = refl
... | false = uLookup σ i

-- The opened former at substituted data.
openAt-[] : ∀ b y p m Δ τ σ → SL.LC σ →
  openAt b y p m (Δ S.[ σ ]tel) (τ S.∘ σ) ≡ (openAt b y p m Δ τ) S.[ σ ]tm
openAt-[] b y p m Δ τ σ l =
  cong₂ (S.bnd b y)
    (trans (cong₂ (λ r D → ipTel 0 r p (p + m) D)
             (trans (cong (S.shSub 0) (takeₛ-∘ p τ σ)) (sym (SL.sh-∘ 0 (takeₛ p τ) σ l)))
             (dropS-[] (p + m) Δ σ))
           (ip-[]tel 0 (S.shSub 0 (takeₛ p τ)) p (p + m) (dropS (p + m) Δ) σ l))
    (dropₛ-∘ p τ σ)

mutual
  uTy-sub : ∀ A σ → SL.LC (uSub σ) → uTy (A L.[ σ ]ty) ≡ (uTy A) S.[ uSub σ ]ty
  uTy-sub L.⋆ σ _ = refl
  uTy-sub (L.arr A t u) σ l =
    cong₂ (λ X (Y : S.Tm × S.Tm) → S.arr X (fst Y) (snd Y))
      (uTy-sub A σ l) (cong₂ _,_ (uTm-sub t σ l) (uTm-sub u σ l))

  uTm-sub : ∀ t σ → SL.LC (uSub σ) → uTm (t L.[ σ ]tm) ≡ (uTm t) S.[ uSub σ ]tm
  uTm-sub (L.var i) σ l = uLookup σ i
  uTm-sub (L.bvar d j) σ l = refl
  uTm-sub (L.coh Γ A τ) σ l = cong (S.coh (uTel Γ) (uTy A)) (uSub-∘ τ σ l)
  uTm-sub (L.cst k) σ l = refl
  uTm-sub (L.bnd (b , p , m) y Δ τ) σ l =
    trans (cong₂ (openAt b y p m) (uTel-sub Δ σ l) (uSub-∘ τ σ l))
          (openAt-[] b y p m (uTel Δ) (uSub τ) (uSub σ) l)

  uTel-sub : ∀ Δ σ → SL.LC (uSub σ) → uTel (Δ L.[ σ ]tel) ≡ (uTel Δ) S.[ uSub σ ]tel
  uTel-sub L.ε σ _ = refl
  uTel-sub (Δ L.▸[ ms ] A) σ l = cong₂ (S._▸[ ms ]_) (uTel-sub Δ σ l) (uTy-sub A σ l)

  uSub-∘ : ∀ τ σ → SL.LC (uSub σ) → uSub (τ L.∘ σ) ≡ (uSub τ) S.∘ (uSub σ)
  uSub-∘ L.⟨⟩ σ _ = refl
  uSub-∘ (τ L.,ₛ t) σ l = cong₂ S._,ₛ_ (uSub-∘ τ σ l) (uTm-sub t σ l)

------------------------------------------------------------------------
-- Unclosing preserves local closure, so the hypothesis may be put on
-- the closed side.

-- Shifting moves local closure up by one.
mutual
  lc-shTm : ∀ c k t → T (S.lcTm? c t) → T (S.lcTm? (suc c) (S.shTm k t))
  lc-shTm c k (S.var _) _ = tt
  lc-shTm c k (S.bvar e j) h with e <ℕ k
  ... | true  = <-suc e c h
  ... | false = h
  lc-shTm c k (S.coh _ _ σ) h = lc-shSub c k σ h
  lc-shTm c k (S.cst _) _ = tt
  lc-shTm c k (S.bnd _ _ Δ σ) h =
    let (a , b) = T∧ {S.lcTel? (suc c) Δ} h in ∧T (lc-shTel (suc c) (suc k) Δ a) (lc-shSub c k σ b)

  lc-shTy : ∀ c k A → T (S.lcTy? c A) → T (S.lcTy? (suc c) (S.shTy k A))
  lc-shTy c k S.⋆ _ = tt
  lc-shTy c k (S.arr A t u) h =
    let (a , r) = T∧ {S.lcTy? c A} h ; (b , d) = T∧ {S.lcTm? c t} r in
    ∧T (lc-shTy c k A a) (∧T (lc-shTm c k t b) (lc-shTm c k u d))

  lc-shTel : ∀ c k Δ → T (S.lcTel? c Δ) → T (S.lcTel? (suc c) (S.shTel k Δ))
  lc-shTel c k S.ε _ = tt
  lc-shTel c k (Δ S.▸[ _ ] A) h =
    let (a , b) = T∧ {S.lcTel? c Δ} h in ∧T (lc-shTel c k Δ a) (lc-shTy c k A b)

  lc-shSub : ∀ c k σ → T (S.lcSub? c σ) → T (S.lcSub? (suc c) (S.shSub k σ))
  lc-shSub c k S.⟨⟩ _ = tt
  lc-shSub c k (σ S.,ₛ t) h =
    let (a , b) = T∧ {S.lcSub? c σ} h in ∧T (lc-shSub c k σ a) (lc-shTm c k t b)

lc-pickOr : ∀ c ρ j t → T (S.lcSub? c ρ) → T (S.lcTm? c t) → T (S.lcTm? c (S.pickOr ρ j t))
lc-pickOr c S.⟨⟩       j t _ h = h
lc-pickOr c (ρ S.,ₛ s) j t r h with j ==ℕ S.lenₛ ρ
... | true  = snd (T∧ {S.lcSub? c ρ} r)
... | false = lc-pickOr c ρ j t (fst (T∧ {S.lcSub? c ρ} r)) h

-- Instantiating with locally closed terms preserves local closure.
mutual
  lc-ipTm : ∀ c d ρ p q t → T (S.lcSub? c ρ) → T (S.lcTm? c t) → T (S.lcTm? c (ipTm d ρ p q t))
  lc-ipTm c d ρ p q (S.var _) _ _ = tt
  lc-ipTm c d ρ p q (S.bvar e j) r h with e ==ℕ d
  ... | false = h
  ... | true with j <ℕ p
  ...   | true  = lc-pickOr c ρ j (S.bvar e j) r h
  ...   | false with j <ℕ q
  ...     | true  = h
  ...     | false = h
  lc-ipTm c d ρ p q (S.coh _ _ σ) r h = lc-ipSub c d ρ p q σ r h
  lc-ipTm c d ρ p q (S.cst _) _ _ = tt
  lc-ipTm c d ρ p q (S.bnd _ _ Δ σ) r h =
    let (a , b) = T∧ {S.lcTel? (suc c) Δ} h in
    ∧T (lc-ipTel (suc c) (suc d) (S.shSub 0 ρ) p q Δ (lc-shSub c 0 ρ r) a) (lc-ipSub c d ρ p q σ r b)

  lc-ipTy : ∀ c d ρ p q A → T (S.lcSub? c ρ) → T (S.lcTy? c A) → T (S.lcTy? c (ipTy d ρ p q A))
  lc-ipTy c d ρ p q S.⋆ _ _ = tt
  lc-ipTy c d ρ p q (S.arr A t u) r h =
    let (a , s) = T∧ {S.lcTy? c A} h ; (b , e) = T∧ {S.lcTm? c t} s in
    ∧T (lc-ipTy c d ρ p q A r a) (∧T (lc-ipTm c d ρ p q t r b) (lc-ipTm c d ρ p q u r e))

  lc-ipTel : ∀ c d ρ p q Δ → T (S.lcSub? c ρ) → T (S.lcTel? c Δ) → T (S.lcTel? c (ipTel d ρ p q Δ))
  lc-ipTel c d ρ p q S.ε _ _ = tt
  lc-ipTel c d ρ p q (Δ S.▸[ _ ] A) r h =
    let (a , b) = T∧ {S.lcTel? c Δ} h in ∧T (lc-ipTel c d ρ p q Δ r a) (lc-ipTy c d ρ p q A r b)

  lc-ipSub : ∀ c d ρ p q σ → T (S.lcSub? c ρ) → T (S.lcSub? c σ) → T (S.lcSub? c (ipSub d ρ p q σ))
  lc-ipSub c d ρ p q S.⟨⟩ _ _ = tt
  lc-ipSub c d ρ p q (σ S.,ₛ t) r h =
    let (a , b) = T∧ {S.lcSub? c σ} h in ∧T (lc-ipSub c d ρ p q σ r a) (lc-ipTm c d ρ p q t r b)

lc-takeₛ : ∀ c p σ → T (S.lcSub? c σ) → T (S.lcSub? c (takeₛ p σ))
lc-takeₛ c p S.⟨⟩ _ = tt
lc-takeₛ c p (σ S.,ₛ t) h with S.lenₛ σ <ℕ p
... | true  = let (a , b) = T∧ {S.lcSub? c σ} h in ∧T (lc-takeₛ c p σ a) b
... | false = lc-takeₛ c p σ (fst (T∧ {S.lcSub? c σ} h))

lc-dropₛ : ∀ c p σ → T (S.lcSub? c σ) → T (S.lcSub? c (dropₛ p σ))
lc-dropₛ c p S.⟨⟩ _ = tt
lc-dropₛ c p (σ S.,ₛ t) h with S.lenₛ σ <ℕ p
... | true  = tt
... | false = let (a , b) = T∧ {S.lcSub? c σ} h in ∧T (lc-dropₛ c p σ a) b

lc-dropS : ∀ c p Δ → T (S.lcTel? c Δ) → T (S.lcTel? c (dropS p Δ))
lc-dropS c p S.ε _ = tt
lc-dropS c p (Δ S.▸[ _ ] A) h with S.len Δ <ℕ p
... | true  = tt
... | false = let (a , b) = T∧ {S.lcTel? c Δ} h in ∧T (lc-dropS c p Δ a) b

mutual
  lc-uTy : ∀ c A → T (L.lcTy? c A) → T (S.lcTy? c (uTy A))
  lc-uTy c L.⋆ _ = tt
  lc-uTy c (L.arr A t u) h =
    let (a , r) = T∧ {L.lcTy? c A} h ; (b , d) = T∧ {L.lcTm? c t} r in
    ∧T (lc-uTy c A a) (∧T (lc-uTm c t b) (lc-uTm c u d))

  lc-uTm : ∀ c t → T (L.lcTm? c t) → T (S.lcTm? c (uTm t))
  lc-uTm c (L.var _) _ = tt
  lc-uTm c (L.bvar e j) h = h
  lc-uTm c (L.coh Γ A σ) h = lc-uSub c σ h
  lc-uTm c (L.cst _) _ = tt
  lc-uTm c (L.bnd (b , p , m) y Δ σ) h =
    let (a , e) = T∧ {L.lcTel? (suc c) Δ} h
        ls = lc-uSub c σ e
    in ∧T (lc-ipTel (suc c) 0 (S.shSub 0 (takeₛ p (uSub σ))) p (p + m) (dropS (p + m) (uTel Δ))
             (lc-shSub c 0 (takeₛ p (uSub σ)) (lc-takeₛ c p (uSub σ) ls))
             (lc-dropS (suc c) (p + m) (uTel Δ) (lc-uTel (suc c) Δ a)))
          (lc-dropₛ c p (uSub σ) ls)

  lc-uTel : ∀ c Δ → T (L.lcTel? c Δ) → T (S.lcTel? c (uTel Δ))
  lc-uTel c L.ε _ = tt
  lc-uTel c (Δ L.▸[ _ ] A) h =
    let (a , b) = T∧ {L.lcTel? c Δ} h in ∧T (lc-uTel c Δ a) (lc-uTy c A b)

  lc-uSub : ∀ c σ → T (L.lcSub? c σ) → T (S.lcSub? c (uSub σ))
  lc-uSub c L.⟨⟩ _ = tt
  lc-uSub c (σ L.,ₛ t) h =
    let (a , b) = T∧ {L.lcSub? c σ} h in ∧T (lc-uSub c σ a) (lc-uTm c t b)

-- The main statement with the hypothesis on the closed side.
uTm-sub′ : ∀ t σ → LL.LC σ → uTm (t L.[ σ ]tm) ≡ (uTm t) S.[ uSub σ ]tm
uTm-sub′ t σ l = uTm-sub t σ (lc-uSub 0 σ l)

uTy-sub′ : ∀ A σ → LL.LC σ → uTy (A L.[ σ ]ty) ≡ (uTy A) S.[ uSub σ ]ty
uTy-sub′ A σ l = uTy-sub A σ (lc-uSub 0 σ l)
