------------------------------------------------------------------------
-- S52(b4), step 2, uni (block 4b, first part): BREP's cone rule along
-- a model morphism, at the telescope θ_k = Δ ▸ tag ⋆ X_k (k a sort):
-- side condition, argument telescope Δ ⧺ Δ′ ⧺ Mor(Δ) and result type
--
--   π_σ ; h_k ⇒ π_τ   (comp π_σ (∀Δ.X_k → σ_k) τ_k h_k ⇒ π_τ)
--
-- and the binder rule given arguments σ ++ τ ++ hs for that telescope.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.BrepCoh
import CaTTExp.Binder.Mark as BM

module CaTTExp.Binder.BrepInitTPConeAt
  (b : CBase) (shape : P.Ctx → Maybe P.Ctx)
  (side : Signature.Ctx (cohSig b shape) → Signature.Ty (cohSig b shape) →
          Signature.Tm (cohSig b shape) → Signature.Tm (cohSig b shape) → Bool)
  (mark : Signature.Ctx (cohSig b shape) → BM.Mark → Signature.Tm (cohSig b shape) → Bool)
  where

open CBase b
open Signature (cohSig b shape) hiding (K; _==K_; ==K-sound; ty; Valid; valid?)
open import CaTTExp.Binder.SyntaxLemmas K CF
open import CaTTExp.Binder.TypingWith (cohSig b shape) side mark
open import CaTTExp.Binder.BrepInitTP b shape side mark
open CohConstruction K _==K_ ==K-sound top? shape
  using (boundOK; shapeOK; tag; ncells; comp; cellTy; okBelowK; shiftTel; morPre2)
open import CaTTExp.Binder.Init using (module ConstructionT)
open ConstructionT K CF (λ _ → old (brep kAll badΘ)) top? (λ _ → false)
  using (positive; sorts; bvPre; bvFrom)

θ : Ctx → Nat → Ctx
θ Δ k = Δ ▸ tag ⋆ (bvar 0 k)

coneOn : Ctx → Nat → Sub → Tm
coneOn Δ k ts = bnd (old (brep kCone pt)) 0 (θ Δ k) ts

coneArgs : Ctx → Ctx
coneArgs Δ = Δ ⧺ shiftTel (len Δ) Δ ⧺ morPre2 Δ (len Δ)

lenₛ-bvFrom′ : ∀ o m → lenₛ (bvFrom o m) ≡ m
lenₛ-bvFrom′ o zero    = refl
lenₛ-bvFrom′ o (suc m) = cong suc (lenₛ-bvFrom′ o m)

pickOr-bvFrom : ∀ o m k d → T (k <ℕ m) → pickOr (bvFrom o m) k d ≡ bvar 0 (o + k)
pickOr-bvFrom o zero    k d ()
pickOr-bvFrom o (suc m) k d p rewrite lenₛ-bvFrom′ o m with k ==ℕ m in e
... | true  rewrite ==ℕ-sound k m (subst T (sym e) tt) = refl
... | false = pickOr-bvFrom o m k d (<suc-≢ k m p e)

cone-side : ∀ Δ k → T (shapeOK pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
            T (okBelowK (sorts Δ) (len Δ) Δ) →
            T (bside (old (brep kCone pt)) 0 (θ Δ k))
cone-side Δ k sh pos km ks ob
  rewrite ==ℕ-refl′ k = ∧T sh (∧T (boundOK-pos Δ pos) (∧T (∧T km tt) (∧T (∧T tt (∧T (∨-l (isSort-k ks)) tt)) (∧T tt (∧T tt ob)))))
  where
  ∨-l : ∀ {a c} → T a → T (a ∨ c)
  ∨-l {true} _ = tt
  isSort-k : T (k <ℕ sorts Δ) → T (is-just (if k <ℕ sorts Δ then just k else nothing))
  isSort-k p with k <ℕ sorts Δ
  ... | true = tt

cone-args : ∀ Δ k → bargs (old (brep kCone pt)) 0 (θ Δ k) ≡ coneArgs Δ
cone-args Δ k rewrite ==ℕ-refl′ k = refl

cone-res : ∀ Δ k → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
           bres (old (brep kCone pt)) 0 (θ Δ k)
           ≡ arr (arr ⋆ (allXt Δ k) (bvar 0 (len Δ + k)))
                 (comp (legXt Δ k (bvPre (len Δ))) (arr ⋆ (allXt Δ k) (bvar 0 k)) (bvar 0 (len Δ + k)) (bvar 0 (len Δ + len Δ + k)))
                 (legXt Δ k (bvFrom (len Δ) (len Δ)))
cone-res Δ k km ks rewrite ==ℕ-refl′ k | T→≡ ks | pickOr-bvFrom (len Δ) (len Δ) k (bvar 0 k) km = refl

coneRes : Ctx → Nat → Ty
coneRes Δ k = arr (arr ⋆ (allXt Δ k) (bvar 0 (len Δ + k)))
                  (comp (legXt Δ k (bvPre (len Δ))) (arr ⋆ (allXt Δ k) (bvar 0 k)) (bvar 0 (len Δ + k)) (bvar 0 (len Δ + len Δ + k)))
                  (legXt Δ k (bvFrom (len Δ) (len Δ)))

-- The binder rule at the cone, given its arguments.
cone-wf : ∀ {Γ Δ k ts} →
          T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
          (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
          T (shapeOK pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
          lookup Δ k ≡ just ⋆ → T (okBelowK (sorts Δ) (len Δ) Δ) →
          Γ ⊢args ts ∶ coneArgs Δ →
          Γ ⊢tm coneOn Δ k ts ∶ opTy 0 ts (coneRes Δ k)
cone-wf {Γ} {Δ} {k} {ts} sc lc wf sh pos km ks lk ob as =
  subst (Γ ⊢tm coneOn Δ k ts ∶_) (cong (opTy 0 ts) (cone-res Δ k km ks)) (bnd-wf
    (∧T sc tt) (∧T lc tt) wfθ (cone-side Δ k sh pos km ks ob)
    (subst (Γ ⊢args ts ∶_) (sym (cone-args Δ k)) as))
  where
  v : Tm
  v = var (len Γ + k)
  open-v : opTm 0 (fresh (len Γ) (len Δ)) (bvar 0 k) ≡ v
  open-v = pickOr-fresh (len Γ) (len Δ) k (bvar 0 k) km
  v-wf : (Γ ⧺ openTel (len Γ) Δ) ⊢tm v ∶ ⋆
  v-wf = var-wf wf (lookup-open Γ Δ k km lk)
  wfθ : (Γ ⧺ openTel (len Γ) (Δ ▸ arr ⋆ (bvar 0 k) (bvar 0 k))) ⊢ctx
  wfθ rewrite open-v = ▸-wf wf (arr-wf v-wf v-wf)

------------------------------------------------------------------------
-- The result at arguments σ ++ τ ++ hs (σ, τ of length |Δ|):
-- π_σ ; h_k ⇒ π_τ.

++ₛ-assoc : ∀ σ τ ρ → (σ ++ₛ τ) ++ₛ ρ ≡ σ ++ₛ (τ ++ₛ ρ)
++ₛ-assoc σ τ ⟨⟩       = refl
++ₛ-assoc σ τ (ρ ,ₛ t) = cong (_,ₛ t) (++ₛ-assoc σ τ ρ)

pickOr-++l : ∀ σ ρ j d → T (j <ℕ lenₛ σ) → pickOr (σ ++ₛ ρ) j d ≡ pickOr σ j d
pickOr-++l σ ⟨⟩       j d p = refl
pickOr-++l σ (ρ ,ₛ t) j d p
  rewrite lenₛ-++ σ ρ | <→≢ j (lenₛ σ + lenₛ ρ) (<-+ j (lenₛ σ) (lenₛ ρ) p) = pickOr-++l σ ρ j d p

pickOr-++r : ∀ σ ρ j d → T (j <ℕ lenₛ ρ) → pickOr (σ ++ₛ ρ) (lenₛ σ + j) d ≡ pickOr ρ j d
pickOr-++r σ ⟨⟩       j d ()
pickOr-++r σ (ρ ,ₛ t) j d p rewrite lenₛ-++ σ ρ | ==-+ (lenₛ σ) j (lenₛ ρ) with j ==ℕ lenₛ ρ in e
... | true  = refl
... | false = pickOr-++r σ ρ j d (<suc-≢ j (lenₛ ρ) p e)

+0 : ∀ n → n + 0 ≡ n
+0 zero    = refl
+0 (suc n) = cong suc (+0 n)

opSub-pre : ∀ σ ρ → opSub 0 (σ ++ₛ ρ) (bvPre (lenₛ σ)) ≡ σ
opSub-pre ⟨⟩       ρ = refl
opSub-pre (σ ,ₛ t) ρ =
  cong₂ _,ₛ_ (trans (cong (λ x → opSub 0 x (bvPre (lenₛ σ))) (++ₛ-assoc σ (⟨⟩ ,ₛ t) ρ)) (opSub-pre σ ((⟨⟩ ,ₛ t) ++ₛ ρ)))
             (trans (cong (λ x → pickOr x (lenₛ σ) (bvar 0 (lenₛ σ))) (++ₛ-assoc σ (⟨⟩ ,ₛ t) ρ))
               (trans (cong (λ j → pickOr (σ ++ₛ ((⟨⟩ ,ₛ t) ++ₛ ρ)) j (bvar 0 (lenₛ σ))) (sym (+0 (lenₛ σ))))
                 (trans (pickOr-++r σ ((⟨⟩ ,ₛ t) ++ₛ ρ) 0 _ (subst (λ z → T (0 <ℕ z)) (sym (lenₛ-++ (⟨⟩ ,ₛ t) ρ)) tt))
                        (pickOr-++l (⟨⟩ ,ₛ t) ρ 0 _ tt))))

opSub-from : ∀ σ τ ρ → opSub 0 (σ ++ₛ τ ++ₛ ρ) (bvFrom (lenₛ σ) (lenₛ τ)) ≡ τ
opSub-from σ ⟨⟩       ρ = refl
opSub-from σ (τ ,ₛ t) ρ =
  cong₂ _,ₛ_ (trans (cong (λ x → opSub 0 x (bvFrom (lenₛ σ) (lenₛ τ))) (++ₛ-assoc (σ ++ₛ τ) (⟨⟩ ,ₛ t) ρ))
                    (opSub-from σ τ ((⟨⟩ ,ₛ t) ++ₛ ρ)))
             (trans (cong (λ x → pickOr x (lenₛ σ + lenₛ τ) (bvar 0 (lenₛ σ + lenₛ τ))) (++ₛ-assoc (σ ++ₛ τ) (⟨⟩ ,ₛ t) ρ))
               (trans (cong (λ j → pickOr ((σ ++ₛ τ) ++ₛ ((⟨⟩ ,ₛ t) ++ₛ ρ)) j (bvar 0 (lenₛ σ + lenₛ τ)))
                            (trans (sym (lenₛ-++ σ τ)) (sym (+0 (lenₛ (σ ++ₛ τ))))))
                 (trans (pickOr-++r (σ ++ₛ τ) ((⟨⟩ ,ₛ t) ++ₛ ρ) 0 _ (subst (λ z → T (0 <ℕ z)) (sym (lenₛ-++ (⟨⟩ ,ₛ t) ρ)) tt))
                        (pickOr-++l (⟨⟩ ,ₛ t) ρ 0 _ tt))))

module _ (Δ : Ctx) (k : Nat) (σ τ hs : Sub) (lσ : lenₛ σ ≡ len Δ) (lτ : lenₛ τ ≡ len Δ)
         (km : T (k <ℕ len Δ)) (lc : T (lcTel? 1 Δ)) where

  private
    ts : Sub
    ts = σ ++ₛ τ ++ₛ hs
    lcθ : T (lcTel? 1 (θ Δ k))
    lcθ = ∧T lc tt
    lτ′ : lenₛ τ ≡ lenₛ σ
    lτ′ = trans lτ (sym lσ)

  pk-σ : ∀ d → pickOr ts k d ≡ pickOr σ k d
  pk-σ d rewrite sym lσ =
    trans (pickOr-++l (σ ++ₛ τ) hs k d (subst (λ z → T (k <ℕ z)) (sym (lenₛ-++ σ τ)) (<-+ k (lenₛ σ) (lenₛ τ) km)))
          (pickOr-++l σ τ k d km)

  pk-τ : ∀ d → pickOr ts (len Δ + k) d ≡ pickOr τ k d
  pk-τ d rewrite sym lσ =
    trans (pickOr-++l (σ ++ₛ τ) hs (lenₛ σ + k) d
             (subst (λ z → T ((lenₛ σ + k) <ℕ z)) (sym (lenₛ-++ σ τ)) (<-plus (lenₛ σ) k (lenₛ τ) (subst (λ z → T (k <ℕ z)) (sym lτ′) km))))
          (pickOr-++r σ τ k d (subst (λ z → T (k <ℕ z)) (sym lτ′) km))
    where
    <-plus : ∀ a i m → T (i <ℕ m) → T ((a + i) <ℕ (a + m))
    <-plus zero    i m p = p
    <-plus (suc a) i m p = <-plus a i m p

  pk-h : ∀ d → T (k <ℕ lenₛ hs) → pickOr ts (len Δ + len Δ + k) d ≡ pickOr hs k d
  pk-h d kh = trans (cong (λ j → pickOr ts j d) (cong (_+ k) (sym eL))) (pickOr-++r (σ ++ₛ τ) hs k d kh)
    where
    eL : lenₛ (σ ++ₛ τ) ≡ len Δ + len Δ
    eL = trans (lenₛ-++ σ τ) (cong₂ _+_ lσ lτ)

  leg-σ : opTm 0 ts (legXt Δ k (bvPre (len Δ))) ≡ legXt Δ k σ
  leg-σ = cong₂ (bnd (old (brep kLeg pt)) 0) (opTel-lc 1 (shSub 0 ts) (θ Δ k) lcθ)
    (trans (cong (λ j → opSub 0 ts (bvPre j)) (sym lσ))
           (trans (cong (λ x → opSub 0 x (bvPre (lenₛ σ))) (++ₛ-assoc σ τ hs)) (opSub-pre σ (τ ++ₛ hs))))

  leg-τ : opTm 0 ts (legXt Δ k (bvFrom (len Δ) (len Δ))) ≡ legXt Δ k τ
  leg-τ = cong₂ (bnd (old (brep kLeg pt)) 0) (opTel-lc 1 (shSub 0 ts) (θ Δ k) lcθ)
    (trans (cong₂ (λ a c → opSub 0 ts (bvFrom a c)) (sym lσ) (sym lτ)) (opSub-from σ τ hs))

  -- π_σ ; h_k ⇒ π_τ.
  coneRes-op : T (k <ℕ lenₛ hs) →
               opTy 0 ts (coneRes Δ k)
               ≡ arr (arr ⋆ (allXt Δ k) (pickOr τ k (bvar 0 (len Δ + k))))
                     (comp (legXt Δ k σ) (arr ⋆ (allXt Δ k) (pickOr σ k (bvar 0 k)))
                           (pickOr τ k (bvar 0 (len Δ + k))) (pickOr hs k (bvar 0 (len Δ + len Δ + k))))
                     (legXt Δ k τ)
  coneRes-op kh =
    cong₃ (λ A c d → arr A c d)
      (cong₂ (arr ⋆) (opTm-lc 0 ts (allXt Δ k) (∧T lcθ tt)) (pk-τ _))
      (cong₄′ (opTm-lc 0 ts (allXt Δ k) (∧T lcθ tt)) leg-σ (pk-σ _) (pk-τ _) (pk-h _ kh))
      leg-τ
    where
    cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′} → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
    cong₃ f refl refl refl = refl
    cong₄′ : ∀ {L L′ g g′ s s′ t t′ h h′} → L ≡ L′ → g ≡ g′ → s ≡ s′ → t ≡ t′ → h ≡ h′ →
             comp g (arr ⋆ L s) t h ≡ comp g′ (arr ⋆ L′ s′) t′ h′
    cong₄′ refl refl refl refl refl = refl

------------------------------------------------------------------------
-- The inverse cone (kConeI): the same side condition and arguments,
-- the reversed cell π_τ ⇒ π_σ ; h_k.

coneIOn : Ctx → Nat → Sub → Tm
coneIOn Δ k ts = bnd (old (brep kConeI pt)) 0 (θ Δ k) ts

coneIRes : Ctx → Nat → Ty
coneIRes Δ k = arr (arr ⋆ (allXt Δ k) (bvar 0 (len Δ + k)))
                   (legXt Δ k (bvFrom (len Δ) (len Δ)))
                   (comp (legXt Δ k (bvPre (len Δ))) (arr ⋆ (allXt Δ k) (bvar 0 k)) (bvar 0 (len Δ + k)) (bvar 0 (len Δ + len Δ + k)))

coneI-side : ∀ Δ k → T (shapeOK pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
             T (okBelowK (sorts Δ) (len Δ) Δ) →
             T (bside (old (brep kConeI pt)) 0 (θ Δ k))
coneI-side Δ k sh pos km ks ob
  rewrite ==ℕ-refl′ k = ∧T sh (∧T (boundOK-pos Δ pos) (∧T (∧T km tt) (∧T (∧T tt (∧T (∨-l (isSort-k ks)) tt)) (∧T tt (∧T tt ob)))))
  where
  ∨-l : ∀ {a c} → T a → T (a ∨ c)
  ∨-l {true} _ = tt
  isSort-k : T (k <ℕ sorts Δ) → T (is-just (if k <ℕ sorts Δ then just k else nothing))
  isSort-k p with k <ℕ sorts Δ
  ... | true = tt

coneI-args : ∀ Δ k → bargs (old (brep kConeI pt)) 0 (θ Δ k) ≡ coneArgs Δ
coneI-args Δ k rewrite ==ℕ-refl′ k = refl

coneI-res : ∀ Δ k → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) → bres (old (brep kConeI pt)) 0 (θ Δ k) ≡ coneIRes Δ k
coneI-res Δ k km ks rewrite ==ℕ-refl′ k | T→≡ ks | pickOr-bvFrom (len Δ) (len Δ) k (bvar 0 k) km = refl

coneI-wf : ∀ {Γ Δ k ts} →
           T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
           (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
           T (shapeOK pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
           lookup Δ k ≡ just ⋆ → T (okBelowK (sorts Δ) (len Δ) Δ) →
           Γ ⊢args ts ∶ coneArgs Δ →
           Γ ⊢tm coneIOn Δ k ts ∶ opTy 0 ts (coneIRes Δ k)
coneI-wf {Γ} {Δ} {k} {ts} sc lc wf sh pos km ks lk ob as =
  subst (Γ ⊢tm coneIOn Δ k ts ∶_) (cong (opTy 0 ts) (coneI-res Δ k km ks)) (bnd-wf
    (∧T sc tt) (∧T lc tt) wfθ (coneI-side Δ k sh pos km ks ob)
    (subst (Γ ⊢args ts ∶_) (sym (coneI-args Δ k)) as))
  where
  v : Tm
  v = var (len Γ + k)
  open-v : opTm 0 (fresh (len Γ) (len Δ)) (bvar 0 k) ≡ v
  open-v = pickOr-fresh (len Γ) (len Δ) k (bvar 0 k) km
  v-wf : (Γ ⧺ openTel (len Γ) Δ) ⊢tm v ∶ ⋆
  v-wf = var-wf wf (lookup-open Γ Δ k km lk)
  wfθ : (Γ ⧺ openTel (len Γ) (Δ ▸ arr ⋆ (bvar 0 k) (bvar 0 k))) ⊢ctx
  wfθ rewrite open-v = ▸-wf wf (arr-wf v-wf v-wf)

-- At σ ++ τ ++ hs: the reverse of coneRes-op.
coneIRes-op : ∀ Δ k σ τ hs → lenₛ σ ≡ len Δ → lenₛ τ ≡ len Δ → T (k <ℕ len Δ) → T (lcTel? 1 Δ) → T (k <ℕ lenₛ hs) →
              opTy 0 (σ ++ₛ τ ++ₛ hs) (coneIRes Δ k)
              ≡ arr (arr ⋆ (allXt Δ k) (pickOr τ k (bvar 0 (len Δ + k))))
                    (legXt Δ k τ)
                    (comp (legXt Δ k σ) (arr ⋆ (allXt Δ k) (pickOr σ k (bvar 0 k)))
                          (pickOr τ k (bvar 0 (len Δ + k))) (pickOr hs k (bvar 0 (len Δ + len Δ + k))))
coneIRes-op Δ k σ τ hs lσ lτ km lc kh with coneRes-op Δ k σ τ hs lσ lτ km lc kh
... | q = swap q
  where
  swap : ∀ {A A′ s s′ t t′} → arr A s t ≡ arr A′ s′ t′ → arr A t s ≡ arr A′ t′ s′
  swap refl = refl

------------------------------------------------------------------------
-- coneOn at σ ++ τ ++ hs is BrepInit's coneAt k σ τ hs (any law
-- parameters), and its type is π_σ ; h_k ⇒ π_τ.

module AtBrepInitCone
  (triBF : Ctx → Sub → Tm) (lawEtaLF : Ctx → Tm) (triFF : Ctx → Sub → Tm) (lawBetaLF : Ctx → Sub → Tm) where

  import CaTTExp.Binder.BrepInit K _==K_ ==K-sound top? shape CF _==CF_ ==CF-sound old
    triBF lawEtaLF triFF lawBetaLF as BI

  coneAt≡ : ∀ Δ k σ τ hs → BI.coneAt Δ k σ τ hs ≡ coneOn Δ k (σ ++ₛ τ ++ₛ hs)
  coneAt≡ Δ k σ τ hs = refl
  coneIAt≡ : ∀ Δ k σ τ hs → BI.coneIAt Δ k σ τ hs ≡ bnd (old (brep kConeI pt)) 0 (θ Δ k) (σ ++ₛ τ ++ₛ hs)
  coneIAt≡ Δ k σ τ hs = refl

  coneAt-wf : ∀ {Γ Δ k σ τ hs} →
              T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
              (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
              T (shapeOK pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
              lookup Δ k ≡ just ⋆ → T (okBelowK (sorts Δ) (len Δ) Δ) →
              lenₛ σ ≡ len Δ → lenₛ τ ≡ len Δ → T (k <ℕ lenₛ hs) →
              Γ ⊢args (σ ++ₛ τ ++ₛ hs) ∶ coneArgs Δ →
              Γ ⊢tm BI.coneAt Δ k σ τ hs
                ∶ arr (arr ⋆ (allXt Δ k) (pickOr τ k (bvar 0 (len Δ + k))))
                      (comp (legXt Δ k σ) (arr ⋆ (allXt Δ k) (pickOr σ k (bvar 0 k)))
                            (pickOr τ k (bvar 0 (len Δ + k))) (pickOr hs k (bvar 0 (len Δ + len Δ + k))))
                      (legXt Δ k τ)
  coneAt-wf {Γ} {Δ} {k} {σ} {τ} {hs} sc lc wf sh pos km ks lk ob lσ lτ kh as =
    subst (Γ ⊢tm coneOn Δ k (σ ++ₛ τ ++ₛ hs) ∶_) (coneRes-op Δ k σ τ hs lσ lτ km lc kh)
      (cone-wf sc lc wf sh pos km ks lk ob as)

  coneIAt-wf : ∀ {Γ Δ k σ τ hs} →
               T (scTel? (len Γ) Δ) → T (lcTel? 1 Δ) →
               (Γ ⧺ openTel (len Γ) Δ) ⊢ctx →
               T (shapeOK pt) → T (positive Δ) → T (k <ℕ len Δ) → T (k <ℕ sorts Δ) →
               lookup Δ k ≡ just ⋆ → T (okBelowK (sorts Δ) (len Δ) Δ) →
               lenₛ σ ≡ len Δ → lenₛ τ ≡ len Δ → T (k <ℕ lenₛ hs) →
               Γ ⊢args (σ ++ₛ τ ++ₛ hs) ∶ coneArgs Δ →
               Γ ⊢tm BI.coneIAt Δ k σ τ hs
                 ∶ arr (arr ⋆ (allXt Δ k) (pickOr τ k (bvar 0 (len Δ + k))))
                       (legXt Δ k τ)
                       (comp (legXt Δ k σ) (arr ⋆ (allXt Δ k) (pickOr σ k (bvar 0 k)))
                             (pickOr τ k (bvar 0 (len Δ + k))) (pickOr hs k (bvar 0 (len Δ + len Δ + k))))
  coneIAt-wf {Γ} {Δ} {k} {σ} {τ} {hs} sc lc wf sh pos km ks lk ob lσ lτ kh as =
    subst (Γ ⊢tm coneIOn Δ k (σ ++ₛ τ ++ₛ hs) ∶_) (coneIRes-op Δ k σ τ hs lσ lτ km lc kh)
      (coneI-wf sc lc wf sh pos km ks lk ob as)
