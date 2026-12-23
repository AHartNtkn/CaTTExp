------------------------------------------------------------------------
-- Segment substitutions (ledger C1d, Theorem A piece A1, move (c′) of
-- notes/rc-generator.md stage 3c).
--
-- A chain appended after σ by `ColSub.appCh σ τ` (τ : chainC k) puts
-- its vertex j + 1 at index bd S j and its edge j + 1 at suc (bd S j),
-- S = lenₛ σ, and its vertex 0 is some earlier index u. The segment
-- substitution
--
--   segAt u S k : chainC k → (any context with such a chain)
--
-- reads that chain back: segAt u S k ∘ appCh σ τ ≡ τ when σ has τ's
-- start at u (`segAt-appCh`). It is typed wherever the context has a
-- chain at those indices (`segAt-wf`), in particular along any part of
-- a `chainFrom` (`segAt-from`, via vfF S u j ≡ vAt u S j). Also:
-- appending a chain does not change ρ ∘ σ for ρ scoped in σ
-- (`ext-appCh`), appCh is associative (`appCh-assoc`), and the path of
-- a concatenated chain is the concatenation (`pathCh-appCh`).
------------------------------------------------------------------------
module CaTTExp.RCProc.Seg where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.PureMetatheory using (closed)
import CaTTExp.Subst ∅ cattSide as S
open import CaTTExp.Derived using (lk-ext; lk-top)
open import CaTTExp.GraphFillerTotal using (path; pathCh)
open import CaTTExp.GraphFillerTotal.Chains using (chainC; vtx; dbl; _≤_; _<_; z≤n; s≤s)
open import CaTTExp.RCProc.ColSub using (appCh; vfF; efF)
open import CaTTExp.RCProc.Edges using (bd)
open import CaTTExp.RCProc.LiftF using (ChainIn)

private
  <-suc′ : ∀ i n → T (i <ℕ n) → T (i <ℕ suc n)
  <-suc′ zero    (suc n) _ = tt
  <-suc′ (suc i) (suc n) p = <-suc′ i n p

  self : ∀ n → T (n <ℕ suc n)
  self zero    = tt
  self (suc n) = self n

  <-trans′ : ∀ i j n → T (i <ℕ j) → T (j <ℕ n) → T (i <ℕ n)
  <-trans′ zero    (suc j) (suc n) _ _ = tt
  <-trans′ (suc i) (suc j) (suc n) p q = <-trans′ i j n p q

  lk-at : ∀ σ a n → lenₛ σ ≡ n → lookupₛ (σ ,ₛ a) n ≡ a
  lk-at σ a .(lenₛ σ) refl = lk-top σ a

  ++-assoc : ∀ {X : Set} (xs ys zs : List X) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

------------------------------------------------------------------------
-- Index arithmetic.

vAt : Nat → Nat → Nat → Nat
vAt u S zero    = u
vAt u S (suc j) = bd S j

bd-lt : ∀ S k → T (S <ℕ suc (bd S k))
bd-lt S zero    = self S
bd-lt S (suc k) = <-trans′ S (suc (suc S)) (suc (bd (suc (suc S)) k)) (<-suc′ S (suc S) (self S)) (bd-lt (suc (suc S)) k)

bd-mono : ∀ S k → T (bd S k <ℕ suc (bd S (suc k)))
bd-mono S k = bd-lt′ S k
  where
  bd-lt′ : ∀ S k → T (bd S k <ℕ suc (bd (suc (suc S)) k))
  bd-lt′ S zero    = <-suc′ S (suc (suc S)) (<-suc′ S (suc S) (self S))
  bd-lt′ S (suc k) = bd-lt′ (suc (suc S)) k

bd-+ : ∀ S o j → bd (bd S o) j ≡ bd S (o + j)
bd-+ S zero    j = refl
bd-+ S (suc o) j = bd-+ (suc (suc S)) o j

vfF-vAt : ∀ S u j → vfF S u j ≡ vAt u S j
vfF-vAt S u zero    = refl
vfF-vAt S u (suc j) = go S u j
  where
  go : ∀ S u j → vfF (suc (suc S)) S j ≡ bd S j
  go S u zero    = refl
  go S u (suc j) = go (suc (suc S)) S j

-- A vertex of a segment from vertex o.
vAt-+ : ∀ u S o j → vAt (vAt u S o) (bd S o) j ≡ vAt u S (o + j)
vAt-+ u S o       zero    = cong (vAt u S) (sym (+0 o))
  where
  +0 : ∀ n → n + zero ≡ n
  +0 zero    = refl
  +0 (suc n) = cong suc (+0 n)
vAt-+ u S zero    (suc j) = refl
vAt-+ u S (suc o) (suc j) = trans (bd-+ S (suc o) j) (cong (bd S) (+-suc o j))
  where
  +-suc : ∀ m n → suc (m + n) ≡ m + suc n
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

------------------------------------------------------------------------
-- Segments.

segAt : Nat → Nat → Nat → Sub
segAt u S zero    = ⟨⟩ ,ₛ var u
segAt u S (suc k) = segAt u S k ,ₛ var (bd S k) ,ₛ var (suc (bd S k))

lenₛ-segAt : ∀ u S k → lenₛ (segAt u S k) ≡ vtx (suc k)
lenₛ-segAt u S zero    = refl
lenₛ-segAt u S (suc k) = cong (λ n → suc (suc n)) (lenₛ-segAt u S k)

private
  lenₛ-chain : ∀ {Γ k τ} → Γ ⊢sub τ ∶ chainC k → lenₛ τ ≡ vtx (suc k)
  lenₛ-chain {k = k} sτ = trans (snd (S.sub-sc closed sτ)) (CaTTExp.GraphFillerTotal.Chains.len-chain k)

  vtx-lt : ∀ j k → j ≤ k → T (vtx j <ℕ vtx (suc k))
  vtx-lt zero    k       _       = tt
  vtx-lt (suc j) (suc k) (s≤s p) = go j k p
    where
    go : ∀ j k → j ≤ k → T (dbl j <ℕ suc (suc (dbl k)))
    go zero    k       _       = tt
    go (suc j) (suc k) (s≤s p) = go j k p

  ≤-step′ : ∀ {j k} → j ≤ k → j ≤ suc k
  ≤-step′ z≤n     = z≤n
  ≤-step′ (s≤s p) = s≤s (≤-step′ p)

  ≤-refl′ : ∀ {n} → n ≤ n
  ≤-refl′ {zero}  = z≤n
  ≤-refl′ {suc n} = s≤s ≤-refl′

  data _⊎′_ (A B : Set) : Set where
    inl′ : A → A ⊎′ B
    inr′ : B → A ⊎′ B

  ≤-case′ : ∀ {j k} → j ≤ suc k → (j ≤ k) ⊎′ (j ≡ suc k)
  ≤-case′ {zero}  _       = inl′ z≤n
  ≤-case′ {suc j} {zero} (s≤s z≤n) = inr′ refl
  ≤-case′ {suc j} {suc k} (s≤s p) with ≤-case′ p
  ... | inl′ q = inl′ (s≤s q)
  ... | inr′ e = inr′ (cong suc e)


-- The vertices of a segment.
segAt-vtx : ∀ u S k j → j ≤ k → lookupₛ (segAt u S k) (vtx j) ≡ var (vAt u S j)
segAt-vtx u S zero    zero    _ = refl
segAt-vtx u S (suc k) j p with ≤-case′ p
... | inl′ q = trans (lk-ext (segAt u S k ,ₛ var (bd S k)) _ (vtx j) lt₂)
                     (trans (lk-ext (segAt u S k) _ (vtx j) lt₁) (segAt-vtx u S k j q))
  where
  lt₁ : T (vtx j <ℕ lenₛ (segAt u S k))
  lt₁ = subst (λ n → T (vtx j <ℕ n)) (sym (lenₛ-segAt u S k)) (vtx-lt j k q)
  lt₂ = <-suc′ (vtx j) _ lt₁
... | inr′ refl = trans (lk-ext (segAt u S k ,ₛ var (bd S k)) _ (vtx (suc k)) lt)
                        (lk-at (segAt u S k) (var (bd S k)) (vtx (suc k)) (lenₛ-segAt u S k))
  where
  lt : T (vtx (suc k) <ℕ lenₛ (segAt u S k ,ₛ var (bd S k)))
  lt = subst (λ n → T (vtx (suc k) <ℕ suc n)) (sym (lenₛ-segAt u S k)) (self (vtx (suc k)))

-- Typing: the context has a chain at these indices.
segAt-wf : ∀ {Δ} u S k → Δ ⊢ctx →
           (∀ j → j ≤ k → lookup Δ (vAt u S j) ≡ just ⋆) →
           (∀ j → j < k → lookup Δ (suc (bd S j)) ≡ just (arr ⋆ (var (vAt u S j)) (var (vAt u S (suc j))))) →
           Δ ⊢sub segAt u S k ∶ chainC k
segAt-wf u S zero    w lv le = ,-wf (⟨⟩-wf w) (var-wf w (lv 0 z≤n))
segAt-wf {Δ} u S (suc k) w lv le =
  ,-wf (,-wf IH (var-wf w (lv (suc k) ≤-refl′)))
       (subst (Δ ⊢tm var (suc (bd S k)) ∶_) (sym eT) (var-wf w (le k ≤-refl′)))
  where
  IH = segAt-wf u S k w (λ j p → lv j (≤-step′ p)) (λ j p → le j (≤-step′ p))
  σ₁ = segAt u S k ,ₛ var (bd S k)
  eT : arr ⋆ (var (vtx k)) (var (vtx (suc k))) [ σ₁ ]ty ≡ arr ⋆ (var (vAt u S k)) (var (vAt u S (suc k)))
  eT = cong₂ (arr ⋆)
         (trans (lk-ext (segAt u S k) _ (vtx k) (subst (λ n → T (vtx k <ℕ n)) (sym (lenₛ-segAt u S k)) (vtx-lt k k ≤-refl′)))
                (segAt-vtx u S k k ≤-refl′))
         (lk-at (segAt u S k) (var (bd S k)) (vtx (suc k)) (lenₛ-segAt u S k))

-- Along part of a chainFrom-shaped embedding.
segAt-from : ∀ {Δ S u K} → ChainIn Δ (vfF S u) (efF S u) K → ∀ o k → o + k ≤ K →
             Δ ⊢sub segAt (vAt u S o) (bd S o) k ∶ chainC k
segAt-from {Δ} {S} {u} {K} C o k le =
  segAt-wf (vAt u S o) (bd S o) k (ChainIn.wΔ C) lv′ le′
  where
  +-≤ : ∀ {j k K} o → j ≤ k → o + k ≤ K → o + j ≤ K
  +-≤ {j} {k} {K} zero    p q = CaTTExp.GraphFillerTotal.Chains.≤-trans p q
  +-≤ {j} {k} {suc K} (suc o) p (s≤s q) = s≤s (+-≤ o p q)
  +-suc : ∀ m n → suc (m + n) ≡ m + suc n
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)
  lv′ : ∀ j → j ≤ k → lookup Δ (vAt (vAt u S o) (bd S o) j) ≡ just ⋆
  lv′ j p = subst (λ i → lookup Δ i ≡ just ⋆) (trans (vfF-vAt S u (o + j)) (sym (vAt-+ u S o j)))
              (ChainIn.lv C (o + j) (+-≤ o p le))
  le′ : ∀ j → j < k →
        lookup Δ (suc (bd (bd S o) j)) ≡ just (arr ⋆ (var (vAt (vAt u S o) (bd S o) j)) (var (vAt (vAt u S o) (bd S o) (suc j))))
  le′ j p = subst₃′ (ChainIn.le C (o + j) (subst (λ n → n ≤ K) (sym (+-suc o j)) (+-≤ o p le)))
    where
    subst₃′ : lookup Δ (efF S u (suc (o + j))) ≡ just (arr ⋆ (var (vfF S u (o + j))) (var (vfF S u (suc (o + j))))) →
              lookup Δ (suc (bd (bd S o) j)) ≡ just (arr ⋆ (var (vAt (vAt u S o) (bd S o) j)) (var (vAt (vAt u S o) (bd S o) (suc j))))
    subst₃′ h rewrite vfF-vAt S u (suc (o + j)) | vfF-vAt S u (o + j) | sym (vAt-+ u S o j)
                    | +-suc o j | sym (vAt-+ u S o (suc j)) | bd-+ S o j = h

------------------------------------------------------------------------
-- Reading an appended chain back.

sc-appCh : ∀ ρ σ τ → S.ScSub (lenₛ σ) ρ → S.ScSub (lenₛ (appCh σ τ)) ρ
sc-appCh ρ σ ⟨⟩            sc = sc
sc-appCh ρ σ (⟨⟩ ,ₛ _)     sc = sc
sc-appCh ρ σ (τ ,ₛ a ,ₛ b) sc = S.scSub-suc ρ (S.scSub-suc ρ (sc-appCh ρ σ τ sc))

ext-appCh : ∀ ρ σ τ → S.ScSub (lenₛ σ) ρ → ρ ∘ appCh σ τ ≡ ρ ∘ σ
ext-appCh ρ σ ⟨⟩            sc = refl
ext-appCh ρ σ (⟨⟩ ,ₛ _)     sc = refl
ext-appCh ρ σ (τ ,ₛ a ,ₛ b) sc =
  trans (S.ext-sub ρ (appCh σ τ ,ₛ a) b (S.scSub-suc ρ sc′))
        (trans (S.ext-sub ρ (appCh σ τ) a sc′) (ext-appCh ρ σ τ sc))
  where sc′ = sc-appCh ρ σ τ sc

appCh-assoc : ∀ σ τ τ′ → appCh σ (appCh τ τ′) ≡ appCh (appCh σ τ) τ′
appCh-assoc σ τ ⟨⟩             = refl
appCh-assoc σ τ (⟨⟩ ,ₛ _)      = refl
appCh-assoc σ τ (τ′ ,ₛ a ,ₛ b) = cong (λ X → X ,ₛ a ,ₛ b) (appCh-assoc σ τ τ′)

private
  ++-[]′ : ∀ (xs : List Nat) → xs ++ [] ≡ xs
  ++-[]′ []       = refl
  ++-[]′ (x ∷ xs) = cong (x ∷_) (++-[]′ xs)

pathCh-appCh : ∀ σ τ → pathCh (appCh σ τ) ≡ pathCh σ ++ pathCh τ
pathCh-appCh σ ⟨⟩            = sym (++-[]′ _)
pathCh-appCh σ (⟨⟩ ,ₛ _)     = sym (++-[]′ _)
pathCh-appCh σ (τ ,ₛ a ,ₛ e) =
  trans (cong (_++ path e) (pathCh-appCh σ τ)) (++-assoc (pathCh σ) (pathCh τ) (path e))

bd-suc : ∀ S k → bd S (suc k) ≡ suc (suc (bd S k))
bd-suc S zero    = refl
bd-suc S (suc k) = bd-suc (suc (suc S)) k

lenₛ-appCh : ∀ {Γ k σ τ} S → lenₛ σ ≡ S → Γ ⊢sub τ ∶ chainC k → lenₛ (appCh σ τ) ≡ bd S k
lenₛ-appCh {k = zero} S l (,-wf (⟨⟩-wf _) _) = l
lenₛ-appCh {k = suc k} {σ} {τ ,ₛ a ,ₛ b} S l (,-wf (,-wf sτ _) _) =
  trans (cong (λ n → suc (suc n)) (lenₛ-appCh S l sτ)) (sym (bd-suc S k))

sc-segAt : ∀ u S k → T (u <ℕ S) → S.ScSub (bd S k) (segAt u S k)
sc-segAt u S zero    p = tt , p
sc-segAt u S (suc k) p =
  subst (λ n → S.ScSub n (segAt u S (suc k))) (sym (bd-suc S k))
    (((S.scSub-suc (segAt u S k) (S.scSub-suc (segAt u S k) (sc-segAt u S k p)) ,
       <-suc′ (bd S k) (suc (bd S k)) (self (bd S k))) ,
      self (suc (bd S k))))

-- Reading an appended chain back.
segAt-appCh : ∀ {Γ k σ τ} u S → Γ ⊢sub τ ∶ chainC k → lenₛ σ ≡ S → T (u <ℕ S) →
              lookupₛ σ u ≡ lookupₛ τ 0 → segAt u S k ∘ appCh σ τ ≡ τ
segAt-appCh {k = zero} u S (,-wf (⟨⟩-wf _) _) l p e = cong (⟨⟩ ,ₛ_) e
segAt-appCh {Γ} {suc k} {σ} {τ ,ₛ a ,ₛ b} u S (,-wf (,-wf sτ _) _) l p e =
  cong₂ _,ₛ_ (cong₂ _,ₛ_ eS ea) eb
  where
  X₀ = appCh σ τ
  lX : lenₛ X₀ ≡ bd S k
  lX = lenₛ-appCh S l sτ
  sc : S.ScSub (lenₛ X₀) (segAt u S k)
  sc = subst (λ n → S.ScSub n (segAt u S k)) (sym lX) (sc-segAt u S k p)
  e₀ : lookupₛ σ u ≡ lookupₛ τ 0
  e₀ = trans e (CaTTExp.GraphFillerTotal.lookupₛ-there₂ τ a b 0 (CaTTExp.GraphFillerTotal.zero< sτ))
  eS : segAt u S k ∘ (X₀ ,ₛ a ,ₛ b) ≡ τ
  eS = trans (S.ext-sub (segAt u S k) (X₀ ,ₛ a) b (S.scSub-suc (segAt u S k) sc))
             (trans (S.ext-sub (segAt u S k) X₀ a sc) (segAt-appCh u S sτ l p e₀))
  ea : lookupₛ (X₀ ,ₛ a ,ₛ b) (bd S k) ≡ a
  ea = trans (lk-ext (X₀ ,ₛ a) b (bd S k) (subst (λ n → T (bd S k <ℕ suc n)) (sym lX) (self (bd S k))))
             (lk-at X₀ a (bd S k) lX)
  eb : lookupₛ (X₀ ,ₛ a ,ₛ b) (suc (bd S k)) ≡ b
  eb = lk-at (X₀ ,ₛ a) b (suc (bd S k)) (cong suc lX)
