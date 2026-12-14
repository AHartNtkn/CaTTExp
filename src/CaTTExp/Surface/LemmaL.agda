------------------------------------------------------------------------
-- Lemma L (S19, notes/surface-conservativity.md §5.5, Lemma 5.3, and
-- Prop. 5.2 step 1(ii)). Plain CaTT over ∅, any context Γ.
--
-- InCl Γ Y is the downward closure of Y in Γ (add the free variables of
-- the types of its variables, repeatedly). Top Γ t k is the set of
-- variables of t of dimension k. For every derivable t : A:
--
--   (L) every free variable of t is in InCl Γ (Top Γ t (dim A) ∪ FV(A))
--       (the ⊆ half of the paper's (L); ⊇ is F1,
--       InsertionClosure.support-cl);
--   (T) if A = arr B s s′, every free variable of s′ is in
--       InCl Γ (Top Γ t (dim A) ∪ FV(s) ∪ FV(B)).
--
--   lemL : Γ ⊢tm t ∶ A → LT Γ t A          ((L) and (T))
--
-- The proof is Lemma 5.3's: by induction on the derivation, the
-- coherence case by fullness, the operation case by PsCover (variables
-- below dimension d − 1 lie in ∂⁻Δ; the other (d − 1)-variables are
-- targets of d-variables, whose sources come earlier) and, for the
-- non-genuine operation case, PsCover.wit (a variable of ∂⁺Δ not in
-- ∂⁻Δ) together with (L) for the target w′: that variable would lie in
-- FV(B₀) ⊆ ∂⁻Δ.
--
-- Consequence (varEq-⊆): for parallel typed u, u′ : C, if every top
-- variable of u′ is one of u, then Var(u′ : C) ⊆ Var(u : C) (so equal
-- top variables give equal variable sets, by symmetry).
--
--   genVar-gap-top : with InsertionSide.genVar-gap, gen_Var's single
--     candidate closes a gap u ⇝ u′ between parallel typed terms with
--     the same top variables, once supCtx Γ (support Γ C u) ⊢ps.
--
-- Prop. 5.2 step 1(i) and (iii) and the conditional instantiation of
-- Complete for gen_Var are in Surface/InsertionTop (complete-genVar,
-- kc-genVar); step 4 (supports are pasting) is Surface/SupportPsMain.
------------------------------------------------------------------------
module CaTTExp.Surface.LemmaL where

open import CaTTExp.Prelude
open import CaTTExp.Pure using (∅)
open import CaTTExp.Signature
open Signature ∅
open import CaTTExp.Typing ∅
import CaTTExp.Derived as D
open D using (_⊎_; inj₁; inj₂)
import CaTTExp.Subst ∅ cattSide as Sb
open import CaTTExp.Strict.PsFacts ∅
  using (dimv; dimM; ps-facts; ord; tgt-dims; tgt-below; elem-Below; ps-dim0;
         _⊎′_; inl′; inr′)
open import CaTTExp.Strict.Dim ∅ D.closed
  using (fv-[]ty; fv-[]tm; dim-[]; ≈?-elem; ctx-dims; side-dim; lookup-just;
         fvSub-split; fvSub-at; elem-downFrom)
open import CaTTExp.Strict.Lambda ∅ using (_≤_; z≤n; s≤s)
open import CaTTExp.Strict.PsCover ∅ using (Cover; cover; Wit; wit; dimv-≤)
open import CaTTExp.Surface.InsertionRename using (elem-++l; elem-++r)
open import CaTTExp.Surface.InsertionClosure
  using (_⊆_; module Clo; ctx-cl; elem-++; fv-tm[])

------------------------------------------------------------------------
-- Small facts.

private
  ≡→T : ∀ {b} → b ≡ true → T b
  ≡→T refl = tt

  T→≡ : ∀ {b} → T b → b ≡ true
  T→≡ {true} _ = refl

  T-∧-l : ∀ {a b} → T (a ∧ b) → T a
  T-∧-l {true} _ = tt

  T-∧-r : ∀ {a b} → T (a ∧ b) → T b
  T-∧-r {true} p = p

  ==-refl′ : ∀ n → (n ==ℕ n) ≡ true
  ==-refl′ zero    = refl
  ==-refl′ (suc n) = ==-refl′ n

  one : ∀ i x → elem i (x ∷ []) ≡ true → i ≡ x
  one i x m with i ==ℕ x in e
  ... | true  = ==ℕ-sound i x (≡→T e)
  one i x () | false

  self : ∀ x → elem x (x ∷ []) ≡ true
  self x rewrite ==-refl′ x = refl

  t≢f : true ≡ false → ⊥
  t≢f ()

  <-irr : ∀ n → T (n <ℕ n) → ⊥
  <-irr zero    ()
  <-irr (suc n) p = <-irr n p

  ≤→T : ∀ {a b} → a ≤ b → T (a <ℕ suc b)
  ≤→T z≤n     = tt
  ≤→T (s≤s p) = ≤→T p

  -- a ≤ k splits into a < k or a = k
  le-split : ∀ a k → T (a <ℕ suc k) → T (a <ℕ k) ⊎ (a ≡ k)
  le-split zero    zero    _ = inj₂ refl
  le-split zero    (suc k) _ = inj₁ tt
  le-split (suc a) zero    ()
  le-split (suc a) (suc k) p with le-split a k p
  ... | inj₁ q = inj₁ q
  ... | inj₂ q = inj₂ (cong suc q)

  <-trans′ : ∀ a b c → T (a <ℕ b) → T (b <ℕ suc c) → T (a <ℕ c)
  <-trans′ zero    (suc b) (suc c) _ _ = tt
  <-trans′ (suc a) (suc b) (suc c) p q = <-trans′ a b c p q

  ≤< : ∀ a b c → T (a <ℕ suc b) → T (b <ℕ c) → T (a <ℕ c)
  ≤< zero    b       (suc c) _ _ = tt
  ≤< (suc a) (suc b) (suc c) p q = ≤< a b c p q

  ≢-lt : ∀ a k → T (k <ℕ suc a) → (a ==ℕ k) ≡ false → T (k <ℕ a)
  ≢-lt zero    zero    _ ()
  ≢-lt (suc a) zero    _ _ = tt
  ≢-lt (suc a) (suc k) p e = ≢-lt a k p e

  lt-ne : ∀ a b → T (a <ℕ b) → a ≡ b → ⊥
  lt-ne a .a p refl = <-irr a p

  subst₂′ : ∀ {A B : Set} (P : A → B → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → P a b → P a′ b′
  subst₂′ P refl refl p = p

  just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-inj refl = refl

  ≤-self : ∀ n → n ≤ n
  ≤-self zero    = z≤n
  ≤-self (suc n) = s≤s (≤-self n)

------------------------------------------------------------------------
-- Downward closure.

data InCl (Γ : Ctx) (Y : Nat → Set) : Nat → Set where
  base : ∀ {i} → Y i → InCl Γ Y i
  step : ∀ {n B i} → InCl Γ Y n → lookup Γ n ≡ just B → elem i (fvTy B) ≡ true → InCl Γ Y i

bind : ∀ {Γ} {Y Z : Nat → Set} → (∀ {i} → Y i → InCl Γ Z i) → ∀ {i} → InCl Γ Y i → InCl Γ Z i
bind f (base y)       = f y
bind f (step c eq m)  = step (bind f c) eq m

mono : ∀ {Γ} {Y Z : Nat → Set} → (∀ {i} → Y i → Z i) → ∀ {i} → InCl Γ Y i → InCl Γ Z i
mono f = bind (λ y → base (f y))

-- the closure of a downward-closed set is itself
closedCl : ∀ {Γ X} → Clo.Cl Γ X → ∀ {i} → InCl Γ (λ j → elem j X ≡ true) i → elem i X ≡ true
closedCl c (base y)      = y
closedCl {X = X} c (step k eq m) = c (closedCl {X = X} c k) eq m

Top : Ctx → Tm → Nat → Nat → Set
Top Γ t k j = (elem j (fvTm t) ≡ true) × (dimv Γ j ≡ k)

LS : Ctx → Tm → Ty → Set
LS Γ t A = ∀ {i} → elem i (fvTm t) ≡ true →
           InCl Γ (λ j → Top Γ t (dim A) j ⊎ (elem j (fvTy A) ≡ true)) i

TX : Ctx → Tm → Ty → Tm → Nat → Set
TX Γ t B s j = Top Γ t (suc (dim B)) j ⊎ ((elem j (fvTm s) ≡ true) ⊎ (elem j (fvTy B) ≡ true))

TS : Ctx → Tm → Ty → Set
TS Γ t ⋆            = ⊤
TS Γ t (arr B s s′) = ∀ {i} → elem i (fvTm s′) ≡ true → InCl Γ (TX Γ t B s) i

LT : Ctx → Tm → Ty → Set
LT Γ t A = LS Γ t A × TS Γ t A

------------------------------------------------------------------------
-- Free variables of a substitution instance, from below.

mutual
  sup-tm : ∀ e σ x → elem x (fvTm e) ≡ true → fvTm (lookupₛ σ x) ⊆ fvTm (e [ σ ]tm)
  sup-tm (var y)     σ x m mi rewrite one x y m = mi
  sup-tm (coh _ _ τ) σ x m mi = sup-sub τ σ x m mi
  sup-tm (cst ())    σ x m mi

  sup-sub : ∀ τ σ x → elem x (fvSub τ) ≡ true → fvTm (lookupₛ σ x) ⊆ fvSub (τ ∘ σ)
  sup-sub ⟨⟩       σ x () mi
  sup-sub (τ ,ₛ t) σ x m {i} mi with elem-++ x (fvSub τ) (fvTm t) m
  ... | inj₁ a = elem-++l i (fvSub (τ ∘ σ)) (fvTm (t [ σ ]tm)) (sup-sub τ σ x a mi)
  ... | inj₂ b = elem-++r i (fvSub (τ ∘ σ)) (fvTm (t [ σ ]tm)) (sup-tm t σ x b mi)

sup-ty : ∀ A σ x → elem x (fvTy A) ≡ true → fvTm (lookupₛ σ x) ⊆ fvTy (A [ σ ]ty)
sup-ty ⋆           σ x () mi
sup-ty (arr A t u) σ x m {i} mi with elem-++ x (fvTy A) (fvTm t ++ fvTm u) m
... | inj₁ a = elem-++l i (fvTy (A [ σ ]ty)) _ (sup-ty A σ x a mi)
... | inj₂ b with elem-++ x (fvTm t) (fvTm u) b
...   | inj₁ c = elem-++r i (fvTy (A [ σ ]ty)) _
                   (elem-++l i (fvTm (t [ σ ]tm)) (fvTm (u [ σ ]tm)) (sup-tm t σ x c mi))
...   | inj₂ c = elem-++r i (fvTy (A [ σ ]ty)) _
                   (elem-++r i (fvTm (t [ σ ]tm)) (fvTm (u [ σ ]tm)) (sup-tm u σ x c mi))

------------------------------------------------------------------------
-- Lemma L.

mutual
  lemL : ∀ {Γ t A} → Γ ⊢tm t ∶ A → LT Γ t A
  lemL {Γ} (var-wf {i = x} {A} w eq) = ls , ts A eq
    where
    ls : LS Γ (var x) A
    ls {i} m rewrite one i x m = base (inj₁ (self x , cong dimM eq))

    ts : ∀ A′ → lookup Γ x ≡ just A′ → TS Γ (var x) A′
    ts ⋆            _   = tt
    ts (arr B s s′) eq′ {i} m =
      step (base (inj₁ (self x , cong dimM eq′))) eq′
           (elem-++r i (fvTy B) (fvTm s ++ fvTm s′) (elem-++r i (fvTm s) (fvTm s′) m))
  lemL (cst-wf {()} _ _)
  lemL {Γ} (coh-wf {Δ = Δ} {A = B0} {t = w} {u = w′} {σ = σ} pΔ@(ps dps) wΔ (arr-wf dw dw′) side sσ) =
    cohCase (isCoh Δ B0 w w′) refl
    where
    t  = coh Δ (arr B0 w w′) σ
    Bσ = B0 [ σ ]ty
    wσ = w [ σ ]tm
    w′σ = w′ [ σ ]tm
    A  = arr Bσ wσ w′σ

    lσ : lenₛ σ ≡ len Δ
    lσ = snd (Sb.sub-sc D.closed sσ)

    E : ∀ x B → lookup Δ x ≡ just B → LT Γ (lookupₛ σ x) (B [ σ ]ty)
    E = lemLsub wΔ sσ

    inA : ∀ {j} → (elem j (fvTm wσ) ≡ true) ⊎ (elem j (fvTy Bσ) ≡ true) → elem j (fvTy A) ≡ true
    inA {j} (inj₁ m) = elem-++r j (fvTy Bσ) _ (elem-++l j (fvTm wσ) (fvTm w′σ) m)
    inA {j} (inj₂ m) = elem-++l j (fvTy Bσ) _ m

    -- variables of the source side carry their σ-images into s and B
    Sw : ∀ x → elem x (fvTmTy w B0) ≡ true → ∀ {i} → elem i (fvTm (lookupₛ σ x)) ≡ true →
         (elem i (fvTm wσ) ≡ true) ⊎ (elem i (fvTy Bσ) ≡ true)
    Sw x m mi with elem-++ x (fvTm w) (fvTy B0) m
    ... | inj₁ a = inj₁ (sup-tm w σ x a mi)
    ... | inj₂ b = inj₂ (sup-ty B0 σ x b mi)

    scw′ : Sb.ScTm (lenₛ σ) w′
    scw′ = subst (λ n → Sb.ScTm n w′) (sym lσ) (Sb.tm-sc D.closed dw′)

    -- every variable of Δ is on the source side
    allIn : (∀ x → T (x <ℕ len Δ) → elem x (fvTmTy w B0) ≡ true) → LT Γ t A
    allIn full = ls , ts
      where
      cov : ∀ {i} → elem i (fvSub σ) ≡ true → (elem i (fvTm wσ) ≡ true) ⊎ (elem i (fvTy Bσ) ≡ true)
      cov {i} e =
        let (x , lx , m) = fvSub-split σ i e in
        Sw x (full x (subst (λ n → T (x <ℕ n)) lσ lx)) m
      ls : LS Γ t A
      ls e = base (inj₂ (inA (cov e)))
      ts : TS Γ t A
      ts e with cov (fv-tm[] w′ σ scw′ e)
      ... | inj₁ m = base (inj₂ (inj₁ m))
      ... | inj₂ m = base (inj₂ (inj₂ m))

    cohCase : ∀ b → isCoh Δ B0 w w′ ≡ b → LT Γ t A
    cohCase true ec = allIn λ x lx →
      trans (≈?-elem (fvTmTy w B0) (varsCtx Δ) (T-∧-l {≈? (fvTmTy w B0) (varsCtx Δ)} {≈? (fvTmTy w′ B0) (varsCtx Δ)} (≡→T ec)) x) (elem-downFrom (len Δ) x lx)
    cohCase false ec = opCase (subst (λ b → T (b ∨ isOp Δ B0 w w′)) ec side)
      where
      opCase : T (false ∨ isOp Δ B0 w w′) → LT Γ t A
      opCase op = dimCase (dimCtx Δ) refl
        where
        opS : ∀ x → elem x (fvTmTy w B0) ≡ elem x (∂⁻ Δ)
        opS = ≈?-elem (fvTmTy w B0) (∂⁻ Δ) (T-∧-l {≈? (fvTmTy w B0) (∂⁻ Δ)} {≈? (fvTmTy w′ B0) (∂⁺ Δ)} op)
        opT : ∀ x → elem x (fvTmTy w′ B0) ≡ elem x (∂⁺ Δ)
        opT = ≈?-elem (fvTmTy w′ B0) (∂⁺ Δ) (T-∧-r {≈? (fvTmTy w B0) (∂⁻ Δ)} {≈? (fvTmTy w′ B0) (∂⁺ Δ)} op)

        dimCase : ∀ n → dimCtx Δ ≡ n → LT Γ t A
        dimCase zero ed = allIn λ x lx → trans (opS x) (pt Δ (ps-dim0 dps ed) x lx)
          where
          pt : ∀ Θ → Θ ≡ ε ▸ ⋆ → ∀ x → T (x <ℕ len Θ) → elem x (∂⁻ Θ) ≡ true
          pt .(ε ▸ ⋆) refl zero    _ = refl
          pt .(ε ▸ ⋆) refl (suc x) ()
        dimCase (suc k) ed = genCase (dim B0 ==ℕ k) refl
          where
          srcEq : ∂⁻ Δ ≡ srcVars k Δ
          srcEq = cong (λ n → srcVars (n ∸ 1) Δ) ed
          tgtEq : ∂⁺ Δ ≡ tgtVars k Δ
          tgtEq = cong (λ n → tgtVars (n ∸ 1) Δ) ed

          inSrc : ∀ x → elem x (srcVars k Δ) ≡ true → elem x (fvTmTy w B0) ≡ true
          inSrc x m = trans (opS x) (trans (cong (elem x) srcEq) m)

          notSrc : ∀ x → elem x (fvTmTy w B0) ≡ true → elem x (srcVars k Δ) ≡ true
          notSrc x m = trans (cong (elem x) (sym srcEq)) (trans (sym (opS x)) m)

          toTgt : ∀ x → elem x (fvTmTy w′ B0) ≡ true → elem x (tgtVars k Δ) ≡ true
          toTgt x m = trans (cong (elem x) (sym tgtEq)) (trans (sym (opT x)) m)

          fromTgt : ∀ x → elem x (tgtVars k Δ) ≡ true → elem x (fvTmTy w′ B0) ≡ true
          fromTgt x m = trans (opT x) (trans (cong (elem x) tgtEq) m)

          genCase : ∀ b → (dim B0 ==ℕ k) ≡ b → LT Γ t A
          -- non-genuine: impossible, since ∂⁻Δ and ∂⁺Δ would both be FV(B0)
          genCase false eg = ⊥-elim (t≢f (trans (sym (notSrc W.w inB0)) W.notS))
            where
            module W = Wit (wit dps k (subst (λ n → T (k <ℕ n)) (sym ed) (≤→T (s≤s (≤-self k)))))
            kB : T (k <ℕ dim B0)
            kB = ≢-lt (dim B0) k (≤→T (subst (λ n → n ≤ suc (dim B0)) ed (side-dim {u = w′} pΔ wΔ dw side))) eg
            clB : Clo.Cl Δ (fvTy B0)
            clB = Clo.cl-ty Δ (ctx-cl wΔ) (D.tm-ty dw)
            noTop : ∀ {j} → Top Δ w′ (dim B0) j → ⊥
            noTop {j} (mj , dj) =
              lt-ne (dimv Δ j) (dim B0)
                (≤< (dimv Δ j) k (dim B0)
                  (tgt-dims dps k j (toTgt j (elem-++l j (fvTm w′) (fvTy B0) mj))) kB) dj
            inB0 : elem W.w (fvTmTy w B0) ≡ true
            inB0 with elem-++ W.w (fvTm w′) (fvTy B0) (fromTgt W.w W.inT)
            ... | inj₂ b = elem-++r W.w (fvTm w) (fvTy B0) b
            ... | inj₁ a =
              elem-++r W.w (fvTm w) (fvTy B0)
                (closedCl {X = fvTy B0} clB (bind (λ { (inj₁ tp) → ⊥-elim (noTop tp) ; (inj₂ m) → base m })
                                    (fst (lemL dw′) a)))
          -- genuine: the stack induction
          genCase true eg = ls , ts
            where
            dB : dim B0 ≡ k
            dB = ==ℕ-sound (dim B0) k (≡→T eg)
            dA : suc (dim Bσ) ≡ suc k
            dA = cong suc (trans (dim-[] B0 σ) dB)

            Cv = cover dps k
            X : Nat → Set
            X = TX Γ t Bσ wσ

            S : ∀ x → elem x (srcVars k Δ) ≡ true → ∀ {i} → elem i (fvTm (lookupₛ σ x)) ≡ true → X i
            S x m mi = inj₂ (Sw x (inSrc x m) mi)

            topσ : ∀ x {i} → T (x <ℕ len Δ) → elem i (fvTm (lookupₛ σ x)) ≡ true →
                   dimv Γ i ≡ suc k → X i
            topσ x {i} lx mi di =
              inj₁ (fvSub-at σ x i (subst (λ n → T (x <ℕ n)) (sym lσ) lx) mi , trans di (sym dA))

            scB : ∀ {x B} → lookup Δ x ≡ just B → Sb.ScTy (lenₛ σ) B
            scB eq = subst (λ n → Sb.ScTy n _) (sym lσ) (snd (Sb.ctx-lookup D.closed wΔ eq))

            mutual
              claim : ∀ n f → T (f <ℕ n) → T (f <ℕ len Δ) → dimv Δ f ≡ k →
                      ∀ {i} → elem i (fvTm (lookupₛ σ f)) ≡ true → InCl Γ X i
              claim (suc n) f fn lf df m with Cover.mid Cv f lf df
              ... | inl′ s = base (S f s m)
              ... | inr′ (α , B′ , f′ , eqα) = bind g (snd (E α (arr B′ (var f′) (var f)) eqα) m)
                where
                o = ord (ps-facts dps) α B′ f′ f eqα
                lf′ = fst o
                lff = fst (snd o)
                f′<f = snd (snd o)
                dB′ : dim B′ ≡ k
                dB′ = trans (sym (cong dimM lff)) df
                lα : T (α <ℕ len Δ)
                lα = fst (Sb.ctx-lookup D.closed wΔ eqα)
                g : ∀ {j} → TX Γ (lookupₛ σ α) (B′ [ σ ]ty) (lookupₛ σ f′) j → InCl Γ X j
                g (inj₁ (mj , dj)) =
                  base (topσ α lα mj (trans dj (cong suc (trans (dim-[] B′ σ) dB′))))
                g (inj₂ (inj₁ mj)) =
                  claim n f′ (<-trans′ f′ f n f′<f fn) (fst (Sb.ctx-lookup D.closed wΔ lf′))
                        (trans (cong dimM lf′) dB′) mj
                g {j} (inj₂ (inj₂ mj)) =
                  let (u , mu , lu , mju) = fv-[]ty B′ σ j (scB lff) mj
                      du = ≤→T (ctx-dims wΔ lff u mu)
                  in base (S u (Cover.low Cv u (subst (λ n → T (u <ℕ n)) lσ lu)
                                  (subst (λ n → T (dimv Δ u <ℕ n)) dB′ du)) mju)

              -- a variable of dimension ≤ k
              lowOrClaim : ∀ u → T (u <ℕ len Δ) → T (dimv Δ u <ℕ suc k) →
                           ∀ {j} → elem j (fvTm (lookupₛ σ u)) ≡ true → InCl Γ X j
              lowOrClaim u lu du m with le-split (dimv Δ u) k du
              ... | inj₁ lt = base (S u (Cover.low Cv u lu lt) m)
              ... | inj₂ eq = claim (suc u) u (n<s u) lu eq m
                where
                n<s : ∀ n → T (n <ℕ suc n)
                n<s zero    = tt
                n<s (suc n) = n<s n

            embed : ∀ {j} → X j → Top Γ t (dim A) j ⊎ (elem j (fvTy A) ≡ true)
            embed (inj₁ tp)         = inj₁ tp
            embed (inj₂ m)          = inj₂ (inA m′)
              where
              m′ = m

            ls : LS Γ t A
            ls {i} e = mono embed (coverAll x lx′ m)
              where
              sp = fvSub-split σ i e
              x  = fst sp
              lx′ = subst (λ n → T (x <ℕ n)) lσ (fst (snd sp))
              m  = snd (snd sp)
              coverAll : ∀ x → T (x <ℕ len Δ) → ∀ {j} → elem j (fvTm (lookupₛ σ x)) ≡ true → InCl Γ X j
              coverAll x lx {j} mj with le-split (dimv Δ x) (suc k)
                                         (subst (λ n → T (dimv Δ x <ℕ suc n)) ed (dimv-≤ Δ x lx))
              ... | inj₁ le = lowOrClaim x lx le mj
              ... | inj₂ top =
                let (Bx , eqx) = lookup-just Δ x lx in
                bind (h Bx eqx) (fst (E x Bx eqx) mj)
                where
                h : ∀ Bx → lookup Δ x ≡ just Bx →
                    ∀ {j} → Top Γ (lookupₛ σ x) (dim (Bx [ σ ]ty)) j ⊎ (elem j (fvTy (Bx [ σ ]ty)) ≡ true) →
                    InCl Γ X j
                h Bx eqx (inj₁ (mj′ , dj)) =
                  base (topσ x lx mj′ (trans dj (trans (dim-[] Bx σ) (trans (sym (cong dimM eqx)) top))))
                h Bx eqx {j} (inj₂ mj′) =
                  let (u , mu , lu , mju) = fv-[]ty Bx σ j (scB eqx) mj′
                      du = ≤→T (ctx-dims wΔ eqx u mu)
                  in lowOrClaim u (subst (λ n → T (u <ℕ n)) lσ lu)
                       (subst (λ n → T (suc (dimv Δ u) <ℕ suc n)) (trans (sym (cong dimM eqx)) top) du)
                       mju

            ts : TS Γ t A
            ts {i} e =
              let (x , mx , lx , mi) = fv-[]tm w′ σ i scw′ e
                  lx′ = subst (λ n → T (x <ℕ n)) lσ lx
                  mt = toTgt x (elem-++l x (fvTm w′) (fvTy B0) mx)
              in lowOrClaim x lx′ (tgt-dims dps k x mt) mi

  lemLsub : ∀ {Γ σ Δ} → Δ ⊢ctx → Γ ⊢sub σ ∶ Δ → ∀ x B → lookup Δ x ≡ just B →
            LT Γ (lookupₛ σ x) (B [ σ ]ty)
  lemLsub _ (⟨⟩-wf _) x B ()
  lemLsub {Γ} (▸-wf wΔ a) (,-wf {σ = σ} {Δ = Δ} {t = t} {A = A} sσ dt) x B eq
    with x ==ℕ len Δ in e
  ... | true =
    subst₂′ (LT Γ) (sym look) (trans (sym (Sb.ext-ty A σ t scA)) (cong (_[ σ ,ₛ t ]ty) (just-inj eq)))
      (lemL dt)
    where
    lσ = snd (Sb.sub-sc D.closed sσ)
    scA : Sb.ScTy (lenₛ σ) A
    scA = subst (λ n → Sb.ScTy n A) (sym lσ) (Sb.ty-sc D.closed a)
    look : lookupₛ (σ ,ₛ t) x ≡ t
    look rewrite lσ | e = refl
  ... | false =
    subst₂′ (LT Γ) (sym look) (sym (Sb.ext-ty B σ t scB)) (lemLsub wΔ sσ x B eq)
    where
    lσ = snd (Sb.sub-sc D.closed sσ)
    scB : Sb.ScTy (lenₛ σ) B
    scB = subst (λ n → Sb.ScTy n B) (sym lσ) (snd (Sb.ctx-lookup D.closed wΔ eq))
    look : lookupₛ (σ ,ₛ t) x ≡ lookupₛ σ x
    look rewrite lσ | e = refl

------------------------------------------------------------------------
-- Consequence: the top variables determine Var(− : C).

open import CaTTExp.Surface.InsertionClosure using (support-cl)

varEq-⊆ : ∀ {Γ C u u′} → Γ ⊢ctx → Γ ⊢tm u ∶ C → Γ ⊢tm u′ ∶ C →
          (∀ {j} → Top Γ u′ (dim C) j → Top Γ u (dim C) j) →
          fvTmTy u′ C ⊆ fvTmTy u C
varEq-⊆ {Γ} {C} {u} {u′} wΓ du du′ h {i} m with elem-++ i (fvTm u′) (fvTy C) m
... | inj₂ b = elem-++r i (fvTm u) (fvTy C) b
... | inj₁ a =
  closedCl {X = fvTmTy u C} (support-cl wΓ du)
    (mono (λ { {j} (inj₁ tp) → elem-++l j (fvTm u) (fvTy C) (fst (h tp))
             ; {j} (inj₂ mc) → elem-++r j (fvTm u) (fvTy C) mc })
          (fst (lemL du′) a))

------------------------------------------------------------------------
-- With InsertionSide: the support generator closes every gap between
-- parallel terms with the same top variables, once the support context
-- is pasting.

open import CaTTExp.Surface.Insertion ∅ cattSide using (insert)
open import CaTTExp.Surface.InsertionUnit using (filterCoh)
open import CaTTExp.Surface.InsertionComplete using (Succeeds)
open import CaTTExp.Surface.InsertionSupport using (support; supCtx; genVar)
open import CaTTExp.Surface.InsertionSide using (genVar-gap)

genVar-gap-top : ∀ {Γ C u u′} (wΓ : Γ ⊢ctx) → Γ ⊢tm u ∶ C → Γ ⊢tm u′ ∶ C →
  (∀ {j} → Top Γ u′ (dim C) j → Top Γ u (dim C) j) →
  (∀ {j} → Top Γ u (dim C) j → Top Γ u′ (dim C) j) →
  supCtx Γ (support Γ C u) ⊢ps →
  Succeeds (insert Γ wΓ C u u′ (filterCoh (genVar Γ C u u′ ∷ [])))
genVar-gap-top wΓ du du′ h₁ h₂ pΔ =
  genVar-gap wΓ du du′ (varEq-⊆ wΓ du du′ h₁) (varEq-⊆ wΓ du′ du h₂) pΔ
