------------------------------------------------------------------------
-- The comparison coherence for a nested whisker (ledger C1d, Theorem A
-- piece A1, move (c′) of notes/rc-generator.md stage 3c; the analogue
-- of RCProc.LemmaGCoh's Cmp).
--
-- Over Π = colCtx M N (RCProc.NestSub, with its ρN), with ιd the
-- identity,
--
--   X = H_{m₁,n₁}[ρN] : c⁻′ ⇒ c⁺′,    c∓′ = c∓_{m₁,n₁}[ρN],
--   Y = κ̃⁻ ∗₁ H_{M,N}[ιd] ∗₁ κ̃⁺ : c⁻′ ⇒ c⁺′,
--
-- κ̃∓ the chain fillers between c∓′ and c∓_{M,N}[ιd], whose paths
-- agree (`path⁻`, `path⁺`: the outer edges, then the inner edges, the
-- 2-disc slot, the inner and the outer suffix edges). X and Y are full
-- in Π (`fullX`, `fullY`), so the two coherences
-- Q⇒ θ = coh Π (X ⇒ Y) θ and Q⇐ θ = coh Π (Y ⇒ X) θ are typed for
-- every θ : Γ′ → Π (`Q⇒-wf`, `Q⇐-wf`).
------------------------------------------------------------------------
module CaTTExp.RCProc.NestCoh where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.PureMetatheory using (closed)
import CaTTExp.Subst ∅ cattSide as S
open import CaTTExp.Derived using (lk-ext; lk-top; idS; id-wf; lookup-renS; lenₛ-renS; tm-ty; sphSub)
open import CaTTExp.GraphFillerTotal
  using (path; pathCh; ∣_∣; ∣++∣; sub-len; fill₁; total; lookup-fv; zero<)
open import CaTTExp.GraphFillerTotal.Chains
  using (chainC; vtx; _≤_; _<_; z≤n; s≤s; ≤-refl; ≤-case; +-zero; _⊎_; inj₁; inj₂;
         _∈_; ∈-here; ∈-++l; ∈-++r; <→T; ∨-inl)
open import CaTTExp.RCProc.Column using (C₀; colCtx; colEnd; chainFrom; flagAt; leaves)
open import CaTTExp.PsRaiseCongr using (A^)
open import CaTTExp.RCProc.ColSub using (vfF; efF; appCh; module ColCtx; end-lt)
open import CaTTExp.RCProc.LiftF using (liftChF; liftF-lk; InSegF; insegF-split; liftChF-fs; module Typed)
open import CaTTExp.RCProc.Edges using (bd; edgesAt; edgesAt-keep; lt-bd)
open import CaTTExp.RCProc.EgPath using (path-c⁻; path-c⁺)
open import CaTTExp.RCProc.Eg using (vcomp)
open import CaTTExp.RCProc.Glue using (transA)
open import CaTTExp.RCProc.LemmaGCoh
  using (cover-from; prefix-cover; appCh-fvl; appCh-fvr; appCh-keep; appCh-edges; ch-edges;
         edgesAt-id; E; efs; efs-++; efsF-E; pathCh-liftChF; full-intro)
open import CaTTExp.RCProc.NestSub using (cmC; cpC; module Defs; module Typing)
import CaTTExp.RCProc.Whisker as W

private
  self : ∀ n → T (n <ℕ suc n)
  self zero    = tt
  self (suc n) = self n

  <-suc′ : ∀ i n → T (i <ℕ n) → T (i <ℕ suc n)
  <-suc′ zero    (suc n) _ = tt
  <-suc′ (suc i) (suc n) p = <-suc′ i n p

  l2 : ∀ N → T (N <ℕ suc (suc N))
  l2 N = <-suc′ N (suc N) (self N)
  l3 : ∀ N → T (N <ℕ suc (suc (suc N)))
  l3 N = <-suc′ N (suc (suc N)) (l2 N)

  up4 : ∀ i N → T (i <ℕ N) → T (i <ℕ suc (suc (suc (suc N))))
  up4 i N p = <-suc′ i _ (<-suc′ i _ (<-suc′ i _ (<-suc′ i _ p)))

  ∧-intro : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧-intro {true} _ q = q

  ++-assoc : ∀ (as bs cs : List Nat) → (as ++ bs) ++ cs ≡ as ++ (bs ++ cs)
  ++-assoc []       bs cs = refl
  ++-assoc (a ∷ as) bs cs = cong (a ∷_) (++-assoc as bs cs)

  -- A ++ ((B ++ (s ∷ C)) ++ D) ≡ (A ++ B) ++ (s ∷ (C ++ D))
  reassoc : ∀ (A B : List Nat) s (C D : List Nat) → A ++ ((B ++ (s ∷ C)) ++ D) ≡ (A ++ B) ++ (s ∷ (C ++ D))
  reassoc A B s C D =
    trans (cong (A ++_) (trans (++-assoc B (s ∷ C) D) refl)) (sym (++-assoc A B (s ∷ (C ++ D))))

  len-chainFrom : ∀ Γ x n → len (chainFrom Γ x n) ≡ bd (len Γ) n
  len-chainFrom Γ x zero    = refl
  len-chainFrom Γ x (suc n) = len-chainFrom (Γ ▸ ⋆ ▸ arr ⋆ (var x) (var (len Γ))) (len Γ) n

  open import CaTTExp.GraphFillerTotal.Chains using (dbl; +-suc)

  bd-dbl : ∀ L k → bd L k ≡ dbl k + L
  bd-dbl L zero    = refl
  bd-dbl L (suc k) = trans (bd-dbl (suc (suc L)) k)
                           (trans (+-suc (dbl k) (suc L)) (cong suc (+-suc (dbl k) L)))

  vtx-bd : ∀ k → vtx (suc k) ≡ bd 1 k
  vtx-bd k = sym (trans (bd-dbl 1 k) (trans (+-suc (dbl k) 0) (cong suc (+-zero (dbl k)))))

module NestCmp {Γ m₁ m₀ n₀ n₁ τ₁ τ₀ τs₀ τs₁}
               (sτ₁ : Γ ⊢sub τ₁ ∶ chainC m₁) (sτ₀ : Γ ⊢sub τ₀ ∶ chainC m₀)
               (sτs₀ : Γ ⊢sub τs₀ ∶ chainC n₀) (sτs₁ : Γ ⊢sub τs₁ ∶ chainC n₁) where
  open Defs τ₁ τ₀ τs₀ τs₁ m₀ n₀
  open Typing sτ₁ sτ₀ sτs₀ sτs₁

  ιd : Sub
  ιd = idS (len Π)

  A_Π : Ty
  A_Π = arr ⋆ (var 0) (var (colEnd M N))

  c⁻′ c⁺′ c⁻₀ c⁺₀ : Tm
  c⁻′ = cmC m₁ n₁ [ ρN ]tm
  c⁺′ = cpC m₁ n₁ [ ρN ]tm
  c⁻₀ = cmC M N [ ιd ]tm
  c⁺₀ = cpC M N [ ιd ]tm

  X H₀ κ̃⁻ κ̃⁺ Y : Tm
  X  = W.Col.H m₁ n₁ ρN
  H₀ = W.Col.H M N ιd
  κ̃⁻ = fill₁ Π c⁻′ c⁻₀ A_Π
  κ̃⁺ = fill₁ Π c⁺₀ c⁺′ A_Π
  Y  = vcomp A_Π c⁻′ c⁻₀ c⁺′ κ̃⁻ (vcomp A_Π c⁻₀ c⁺₀ c⁺′ H₀ κ̃⁺)

  Bnd : Ty
  Bnd = arr A_Π c⁻′ c⁺′

  Q⇒ Q⇐ : Sub → Tm
  Q⇒ θ = coh Π (arr Bnd X Y) θ
  Q⇐ θ = coh Π (arr Bnd Y X) θ

  private
    lΠ : len Π ≡ bd (len Ra) N
    lΠ = len-chainFrom Ra L N
    lC : L ≡ bd 1 M
    lC = len-chainFrom (ε ▸ ⋆) 0 M

    bound : ∀ i → T (i <ℕ suc (suc (suc (suc L)))) → T (i <ℕ len Π)
    bound i p = subst (λ k → T (i <ℕ k)) (sym lΠ) (lt-bd i (len Ra) N p)
    lkι : ∀ i → T (i <ℕ len Π) → lookupₛ ιd i ≡ var i
    lkι i p = lookup-renS (len Π) (λ j → j) i p

    A₀eq : A^ (flagAt M) (node []) (leaves (M + N)) ⋆ (var 0) (var (vtx (suc (M + N)))) [ ιd ]ty ≡ A_Π
    A₀eq = trans (cong (_[ ιd ]ty) (W.Col.A^-eq M N))
                 (cong₂ (arr ⋆) (lkι 0 (bound 0 tt))
                                (lkι (colEnd M N) (end-lt Ra L N (<-suc′ L _ (l3 L)))))

  dX : Π ⊢tm X ∶ Bnd
  dX = subst (λ Z → Π ⊢tm X ∶ arr Z c⁻′ c⁺′)
             (trans (cong (_[ ρN ]ty) (W.Col.A^-eq m₁ n₁)) (cong₂ (arr ⋆) ρN-0 ρN-end))
             (W.Col.H-wf m₁ n₁ ρN-wf)

  dH₀ : Π ⊢tm H₀ ∶ arr A_Π c⁻₀ c⁺₀
  dH₀ = subst (λ Z → Π ⊢tm H₀ ∶ arr Z c⁻₀ c⁺₀) A₀eq (W.Col.H-wf M N (id-wf col-wf))

  ----------------------------------------------------------------------
  -- The boundary paths.

  private
    lP₁ : lenₛ P₁ ≡ bd 1 m₁
    lP₁ = trans (fst (liftF-lk vp ep m₁ τ₁ 0 sτ₁)) (trans (sub-len sτ₁) (vtx-bd m₁))
    lP₀ : lenₛ P₀ ≡ bd 1 m₀
    lP₀ = trans (fst (liftF-lk vp ep m₀ τ₀ (k₁ + 0) sτ₀)) (trans (sub-len sτ₀) (vtx-bd m₀))

    -- ρN and ι below their 2-disc blocks.
    keepρ : ∀ i → T (i <ℕ bd 1 m₁) → lookupₛ ρN i ≡ lookupₛ P₁ i
    keepρ i p = keepB P₁ (var W₁) (cmC m₀ n₀ [ ι ]tm) (cpC m₀ n₀ [ ι ]tm) Hι T₁ sT₁ i
                  (subst (λ k → T (i <ℕ k)) (sym lP₁) p)
    keepι : ∀ i → T (i <ℕ bd 1 m₀) → lookupₛ ι i ≡ lookupₛ P₀ i
    keepι i p = keepB P₀ (var L) (var (suc L)) (var (suc (suc L))) (var (suc (suc (suc L)))) T₀ sT₀ i
                  (subst (λ k → T (i <ℕ k)) (sym lP₀) p)

    -- The 2-disc block, read at the slots of s and t.
    blk⁻ : ∀ (Q : Sub) a b c d Tc {k} → Π ⊢sub Tc ∶ chainC k → lookupₛ (appCh (Q ,ₛ a ,ₛ b ,ₛ c ,ₛ d) Tc) (suc (lenₛ Q)) ≡ b
    blk⁻ Q a b c d Tc {k} sT =
      trans (appCh-keep (Q ,ₛ a ,ₛ b ,ₛ c ,ₛ d) k Tc sT (suc (lenₛ Q)) (l3 (lenₛ Q)))
            (trans (lk-ext (Q ,ₛ a ,ₛ b ,ₛ c) d (suc (lenₛ Q)) (l2 (lenₛ Q)))
            (trans (lk-ext (Q ,ₛ a ,ₛ b) c (suc (lenₛ Q)) (self (lenₛ Q))) (lk-top (Q ,ₛ a) b)))
    blk⁺ : ∀ (Q : Sub) a b c d Tc {k} → Π ⊢sub Tc ∶ chainC k → lookupₛ (appCh (Q ,ₛ a ,ₛ b ,ₛ c ,ₛ d) Tc) (suc (suc (lenₛ Q))) ≡ c
    blk⁺ Q a b c d Tc {k} sT =
      trans (appCh-keep (Q ,ₛ a ,ₛ b ,ₛ c ,ₛ d) k Tc sT (suc (suc (lenₛ Q))) (l2 (lenₛ Q)))
            (trans (lk-ext (Q ,ₛ a ,ₛ b ,ₛ c) d (suc (suc (lenₛ Q))) (self (lenₛ Q))) (lk-top (Q ,ₛ a ,ₛ b) c))

    preρ : edgesAt ρN 1 m₁ ≡ efs ep 0 k₁
    preρ = trans (edgesAt-keep P₁ ρN 1 m₁ keepρ) (trans (ch-edges m₁ P₁ sP₁) (pathCh-liftChF vp ep τ₁ 0))
    sufρ : edgesAt ρN (suc (suc (suc (suc (bd 1 m₁))))) n₁ ≡ efs es (j₀ + 0) j₁
    sufρ = trans (cong (λ k → edgesAt ρN (suc (suc (suc (suc k)))) n₁) (sym lP₁))
                 (trans (appCh-edges Bρ n₁ T₁ sT₁) (pathCh-liftChF vs es τs₁ (j₀ + 0)))
    preι : edgesAt ι 1 m₀ ≡ efs ep (k₁ + 0) k₀
    preι = trans (edgesAt-keep P₀ ι 1 m₀ keepι) (trans (ch-edges m₀ P₀ sP₀) (pathCh-liftChF vp ep τ₀ (k₁ + 0)))
    sufι : edgesAt ι (suc (suc (suc (suc (bd 1 m₀))))) n₀ ≡ efs es 0 j₀
    sufι = trans (cong (λ k → edgesAt ι (suc (suc (suc (suc k)))) n₀) (sym lP₀))
                 (trans (appCh-edges Bι n₀ T₀ sT₀) (pathCh-liftChF vs es τs₀ 0))

    midρ⁻ : lookupₛ ρN (suc (bd 1 m₁)) ≡ cmC m₀ n₀ [ ι ]tm
    midρ⁻ = subst (λ k → lookupₛ ρN (suc k) ≡ cmC m₀ n₀ [ ι ]tm) lP₁
              (blk⁻ P₁ (var W₁) (cmC m₀ n₀ [ ι ]tm) (cpC m₀ n₀ [ ι ]tm) Hι T₁ sT₁)
    midρ⁺ : lookupₛ ρN (suc (suc (bd 1 m₁))) ≡ cpC m₀ n₀ [ ι ]tm
    midρ⁺ = subst (λ k → lookupₛ ρN (suc (suc k)) ≡ cpC m₀ n₀ [ ι ]tm) lP₁
              (blk⁺ P₁ (var W₁) (cmC m₀ n₀ [ ι ]tm) (cpC m₀ n₀ [ ι ]tm) Hι T₁ sT₁)
    midι⁻ : lookupₛ ι (suc (bd 1 m₀)) ≡ var (suc L)
    midι⁻ = subst (λ k → lookupₛ ι (suc k) ≡ var (suc L)) lP₀
              (blk⁻ P₀ (var L) (var (suc L)) (var (suc (suc L))) (var (suc (suc (suc L)))) T₀ sT₀)
    midι⁺ : lookupₛ ι (suc (suc (bd 1 m₀))) ≡ var (suc (suc L))
    midι⁺ = subst (λ k → lookupₛ ι (suc (suc k)) ≡ var (suc (suc L))) lP₀
              (blk⁺ P₀ (var L) (var (suc L)) (var (suc (suc L))) (var (suc (suc (suc L)))) T₀ sT₀)

    -- The identity on Π.
    id-pre : edgesAt ιd 1 M ≡ E 1 M
    id-pre = edgesAt-id ιd 1 M λ i p →
      lkι i (bound i (up4 i L (subst (λ k → T (i <ℕ k)) (sym lC) p)))
    id-suf : edgesAt ιd (suc (suc (suc (suc (bd 1 M))))) N ≡ E (suc (suc (suc (suc L)))) N
    id-suf = trans (cong (λ k → edgesAt ιd (suc (suc (suc (suc k)))) N) (sym lC))
                   (edgesAt-id ιd (len Ra) N λ i p → lkι i (subst (λ k → T (i <ℕ k)) (sym lΠ) p))
    id-mid⁻ : lookupₛ ιd (suc (bd 1 M)) ≡ var (suc L)
    id-mid⁻ = subst (λ k → lookupₛ ιd (suc k) ≡ var (suc L)) lC (lkι (suc L) (bound (suc L) (l3 L)))
    id-mid⁺ : lookupₛ ιd (suc (suc (bd 1 M))) ≡ var (suc (suc L))
    id-mid⁺ = subst (λ k → lookupₛ ιd (suc (suc k)) ≡ var (suc (suc L))) lC (lkι (suc (suc L)) (bound (suc (suc L)) (l2 L)))

    -- The flat edge lists, split at the inner chains.
    Epre : E 1 M ≡ efs ep 0 k₁ ++ efs ep (k₁ + 0) k₀
    Epre = trans (sym (efsF-E 1 0 M)) (trans (cong (efs ep 0) (∣++∣ (pathCh τ₁) (pathCh τ₀))) (efs-++ ep 0 k₁ k₀))
    Esuf : E (suc (suc (suc (suc L)))) N ≡ efs es 0 j₀ ++ efs es (j₀ + 0) j₁
    Esuf = trans (sym (efsF-E (suc (suc (suc (suc L)))) L N))
                 (trans (cong (efs es 0) (∣++∣ (pathCh τs₀) (pathCh τs₁))) (efs-++ es 0 j₀ j₁))

  path⁻ : path c⁻′ ≡ path c⁻₀
  path⁻ =
    trans (path-c⁻ m₁ n₁ ⋆ (var 0) (var (vtx (suc (m₁ + n₁)))) ρN)
    (trans (cong₂ _++_ preρ (cong₂ _++_ (trans (cong path midρ⁻)
             (trans (path-c⁻ m₀ n₀ ⋆ (var 0) (var (vtx (suc (m₀ + n₀)))) ι)
                    (cong₂ _++_ preι (cong₂ _++_ (cong path midι⁻) sufι)))) sufρ))
    (trans (reassoc (efs ep 0 k₁) (efs ep (k₁ + 0) k₀) (suc L) (efs es 0 j₀) (efs es (j₀ + 0) j₁))
    (sym (trans (path-c⁻ M N ⋆ (var 0) (var (vtx (suc (M + N)))) ιd)
                (cong₂ _++_ (trans id-pre Epre) (cong₂ _++_ (cong path id-mid⁻) (trans id-suf Esuf)))))))

  path⁺ : path c⁺₀ ≡ path c⁺′
  path⁺ = sym
    (trans (path-c⁺ m₁ n₁ ⋆ (var 0) (var (vtx (suc (m₁ + n₁)))) ρN)
    (trans (cong₂ _++_ preρ (cong₂ _++_ (trans (cong path midρ⁺)
             (trans (path-c⁺ m₀ n₀ ⋆ (var 0) (var (vtx (suc (m₀ + n₀)))) ι)
                    (cong₂ _++_ preι (cong₂ _++_ (cong path midι⁺) sufι)))) sufρ))
    (trans (reassoc (efs ep 0 k₁) (efs ep (k₁ + 0) k₀) (suc (suc L)) (efs es 0 j₀) (efs es (j₀ + 0) j₁))
    (sym (trans (path-c⁺ M N ⋆ (var 0) (var (vtx (suc (M + N)))) ιd)
                (cong₂ _++_ (trans id-pre Epre) (cong₂ _++_ (cong path id-mid⁺) (trans id-suf Esuf))))))))

  private
    sidesX : Σ (Π ⊢tm c⁻′ ∶ A_Π) λ _ → Π ⊢tm c⁺′ ∶ A_Π
    sidesX with tm-ty dX
    ... | arr-wf d⁻ d⁺ = d⁻ , d⁺

    sides₀ : Σ (Π ⊢tm c⁻₀ ∶ A_Π) λ _ → Π ⊢tm c⁺₀ ∶ A_Π
    sides₀ with tm-ty dH₀
    ... | arr-wf d⁻ d⁺ = d⁻ , d⁺

  dκ⁻ : Π ⊢tm κ̃⁻ ∶ arr A_Π c⁻′ c⁻₀
  dκ⁻ = total (fst sidesX) (fst sides₀) path⁻

  dκ⁺ : Π ⊢tm κ̃⁺ ∶ arr A_Π c⁺₀ c⁺′
  dκ⁺ = total (snd sides₀) (snd sidesX) path⁺

  dY : Π ⊢tm Y ∶ Bnd
  dY = snd (transA (κ̃⁻ , dκ⁻) (transA (H₀ , dH₀) (κ̃⁺ , dκ⁺)))

  ----------------------------------------------------------------------
  -- Fullness.

  private
    cm cp : Tm
    cm = cmC m₀ n₀ [ ι ]tm
    cp = cpC m₀ n₀ [ ι ]tm

    -- Into fvSub ρN.
    Fρ₀ Fρ₁ Fρ₂ Fρ₃ : List Nat
    Fρ₀ = fvSub P₁
    Fρ₁ = Fρ₀ ++ (W₁ ∷ [])
    Fρ₂ = Fρ₁ ++ fvTm cm
    Fρ₃ = Fρ₂ ++ fvTm cp

    toρ : ∀ {i} → i ∈ fvSub Bρ → i ∈ fvSub ρN
    toρ = appCh-fvl Bρ T₁

    ι→ρ : ∀ {i} → i ∈ fvSub ι → i ∈ fvSub ρN
    ι→ρ h = toρ (∈-++r Fρ₃ (fvSub ι) h)

    P₁→ρ : ∀ {i} → i ∈ fvSub P₁ → i ∈ fvSub ρN
    P₁→ρ h = toρ (∈-++l Fρ₃ (fvSub ι) (∈-++l Fρ₂ (fvTm cp) (∈-++l Fρ₁ (fvTm cm) (∈-++l Fρ₀ (W₁ ∷ []) h))))

    W₁∈ρ : W₁ ∈ fvSub ρN
    W₁∈ρ = toρ (∈-++l Fρ₃ (fvSub ι) (∈-++l Fρ₂ (fvTm cp) (∈-++l Fρ₁ (fvTm cm) (∈-++r Fρ₀ (W₁ ∷ []) (∈-here W₁ [])))))

    -- Into fvSub ι.
    Fι₀ Fι₁ Fι₂ Fι₃ : List Nat
    Fι₀ = fvSub P₀
    Fι₁ = Fι₀ ++ (L ∷ [])
    Fι₂ = Fι₁ ++ (suc L ∷ [])
    Fι₃ = Fι₂ ++ (suc (suc L) ∷ [])

    toι : ∀ {i} → i ∈ fvSub Bι → i ∈ fvSub ι
    toι = appCh-fvl Bι T₀

    v₀ : L ∈ fvSub ι
    v₀ = toι (∈-++l Fι₃ _ (∈-++l Fι₂ _ (∈-++l Fι₁ _ (∈-++r Fι₀ (L ∷ []) (∈-here L [])))))
    v₁ : suc L ∈ fvSub ι
    v₁ = toι (∈-++l Fι₃ _ (∈-++l Fι₂ _ (∈-++r Fι₁ (suc L ∷ []) (∈-here (suc L) []))))
    v₂ : suc (suc L) ∈ fvSub ι
    v₂ = toι (∈-++l Fι₃ _ (∈-++r Fι₂ (suc (suc L) ∷ []) (∈-here (suc (suc L)) [])))
    v₃ : suc (suc (suc L)) ∈ fvSub ι
    v₃ = toι (∈-++r Fι₃ (suc (suc (suc L)) ∷ []) (∈-here (suc (suc (suc L))) []))

    P₀→ι : ∀ {i} → i ∈ fvSub P₀ → i ∈ fvSub ι
    P₀→ι h = toι (∈-++l Fι₃ _ (∈-++l Fι₂ _ (∈-++l Fι₁ _ (∈-++l Fι₀ (L ∷ []) h))))

    T₀→ι : ∀ {i} → i ∈ fvSub T₀ → i ∈ fvSub ι
    T₀→ι {i} h with appCh-fvr Bι n₀ T₀ sT₀ (fst (snd (liftF-lk vs es n₀ τs₀ 0 sτs₀))) h
    ... | inj₁ u    = u
    ... | inj₂ refl = v₀

    T₁→ρ : ∀ {i} → i ∈ fvSub T₁ → i ∈ fvSub ρN
    T₁→ρ {i} h with appCh-fvr Bρ n₁ T₁ sT₁ (fst (snd (liftF-lk vs es n₁ τs₁ (j₀ + 0) sτs₁))) h
    ... | inj₁ u    = u
    ... | inj₂ refl = W₁∈ρ

    -- The prefix chain of Π: the outer part in P₁, the inner in P₀.
    inPre : ∀ i → i < L → i ∈ fvSub ρN
    inPre i h with insegF-split vp ep k₁ k₀ 0 i
                     (subst (λ n → InSegF vp ep 0 n i) (∣++∣ (pathCh τ₁) (pathCh τ₀)) (prefix-cover M i h))
    ... | inj₁ s₁ = P₁→ρ (liftChF-fs vp ep m₁ τ₁ 0 sτ₁ i s₁)
    ... | inj₂ s₀ = ι→ρ (P₀→ι (liftChF-fs vp ep m₀ τ₀ (k₁ + 0) sτ₀ i s₀))

  ρN-full : ∀ i → i < len Π → i ∈ fvSub ρN
  ρN-full i h with cover-from Ra L N i h
  ... | inj₂ s with insegF-split vs es j₀ j₁ 0 i (subst (λ n → InSegF vs es 0 n i) (∣++∣ (pathCh τs₀) (pathCh τs₁)) s)
  ...   | inj₁ s₀ = ι→ρ (T₀→ι (liftChF-fs vs es n₀ τs₀ 0 sτs₀ i s₀))
  ...   | inj₂ s₁ = T₁→ρ (liftChF-fs vs es n₁ τs₁ (j₀ + 0) sτs₁ i s₁)
  ρN-full i h | inj₁ (s≤s p) with ≤-case p
  ... | inj₂ refl = ι→ρ v₃
  ... | inj₁ (s≤s p₁) with ≤-case p₁
  ...   | inj₂ refl = ι→ρ v₂
  ...   | inj₁ (s≤s p₂) with ≤-case p₂
  ...     | inj₂ refl = ι→ρ v₁
  ...     | inj₁ (s≤s p₃) with ≤-case p₃
  ...       | inj₂ refl = ι→ρ v₀
  ...       | inj₁ q    = inPre i q

  fullX : T (≈? (fvTmTy X Bnd) (varsCtx Π))
  fullX = full-intro dX λ i h → ∈-++l {i} (fvSub ρN) (fvTy Bnd) (ρN-full i h)

  fullY : T (≈? (fvTmTy Y Bnd) (varsCtx Π))
  fullY = full-intro dY λ i h → ∈-++l {i} (fvTm Y) (fvTy Bnd) (inY i (inι i h))
    where
    inι : ∀ i → i < len Π → i ∈ fvSub ιd
    inι i h = lookup-fv ιd i (subst (i <_) (sym (lenₛ-renS (len Π) (λ j → j))) h) (lkι i (<→T h))
    C₁ = arr A_Π c⁻′ c⁻₀
    C₂ = arr A_Π c⁻₀ c⁺₀
    Y₂ = vcomp A_Π c⁻₀ c⁺₀ c⁺′ H₀ κ̃⁺
    inY : ∀ i → i ∈ fvSub ιd → i ∈ fvTm Y
    inY i q =
      ∈-++r {i} ((fvSub (sphSub C₁) ++ fvTm κ̃⁻) ++ fvTm c⁺′) (fvTm Y₂)
        (∈-++l {i} ((fvSub (sphSub C₂) ++ fvTm H₀) ++ fvTm c⁺′) (fvTm κ̃⁺)
          (∈-++l {i} (fvSub (sphSub C₂) ++ fvTm H₀) (fvTm c⁺′) (∈-++r {i} (fvSub (sphSub C₂)) (fvTm H₀) q)))

  Q⇒-wf : ∀ {Γ′ θ} → Γ′ ⊢sub θ ∶ Π → Γ′ ⊢tm Q⇒ θ ∶ arr Bnd X Y [ θ ]ty
  Q⇒-wf sθ = coh-wf col-ps col-wf (arr-wf dX dY) (∨-inl (isOp Π Bnd X Y) (∧-intro fullX fullY)) sθ

  Q⇐-wf : ∀ {Γ′ θ} → Γ′ ⊢sub θ ∶ Π → Γ′ ⊢tm Q⇐ θ ∶ arr Bnd Y X [ θ ]ty
  Q⇐-wf sθ = coh-wf col-ps col-wf (arr-wf dY dX) (∨-inl (isOp Π Bnd Y X) (∧-intro fullY fullX)) sθ
