------------------------------------------------------------------------
-- Sealed definitions are conservative (notes/opaque-definitions.md §4).
--
-- Take a system with heads I (CaTTExp.Opaque.Typing), and seal one
-- more definition: a head n := length I with interface (Δₙ, Bₙ) and a
-- body b such that  Δₙ ⊢ b ∶ Bₙ  in the system with heads I. The
-- extended system has heads I' = I ++ [(Δₙ, Bₙ)], and its rule for
-- head n never reads b.
--
-- Theorem (`tm'` and siblings). Unfolding head n into b maps every
-- derivation of the extended system to a derivation of the base system:
--
--      Γ ⊢' t ∶ A   implies   |Γ| ⊢ |t| ∶ |A|.
--
-- This is where the content is: judgments that do mention head n are
-- sent to base judgments, so a model of the base system interprets
-- head n as the interpretation of b (soundness).
--
-- Corollary (`conservative`, `conservative-ctx`, `conservative-ty`). A
-- context, type or term judgment that does not mention head n is
-- derivable with the sealed head only if it is derivable without it.
-- In this rule system that part is also immediate from the subformula
-- property (every premise is a subterm of the conclusion, an interface
-- or a coh context), so it does not need the body; it is stated as the
-- instance of the theorem.
--
-- Hypotheses, each a module parameter (nothing is postulated):
--  * the base system's substitution hypotheses (CaTTExp.Opaque.Subst:
--    interfaces scoped, marks stable under substitution);
--  * the interfaces of I, and Δₙ, Bₙ, do not mention head n (they were
--    written before it existed; for b this follows from `body`);
--  * the mark judgment is stable under unfolding (MarkUnf), for terms
--    whose occurrences of head n have arguments that unfold to a base
--    substitution into Δₙ (the theorem proves every occurrence in a
--    well-typed term has them, `occ`). So the kernel's clause
--    (opq-mark) — head n has the marks b had over Δₙ — is discharged by
--    substituting into b's marks. The form also permits clauses that
--    recurse into the arguments of coherences; this is proved for a
--    conjunctive clause (ExampleRec). The kernel's (COH) also needs
--    F(Δ, μ) to be monotone in μ, which is argued on paper only.
--    CaTTExp.Opaque.Example discharges MarkUnf for (MARK) + (opq-mark),
--    and CaTTExp.Opaque.ExampleRec for a judgment that also recurses
--    into coherence arguments. Clauses that read the type of t (OBJ-k,
--    INV⇒PS) and the port to the kernel's MarksBG are open (ledger
--    S76(a)).
--
-- Iterating the theorem unfolds a whole telescope of sealed
-- definitions, last first.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Opaque.Syntax as S
import CaTTExp.Opaque.Typing as Typ
import CaTTExp.Opaque.Subst as Sb

module CaTTExp.Opaque.Conservative
  (Mark : Set)
  (ps   : S.Ctx Mark → Bool)
  (side : S.Ctx Mark → S.Ty Mark → S.Tm Mark → S.Tm Mark → Bool)
  (mark : S.Ctx Mark → Mark → S.Tm Mark → Bool)
  (I    : List (S.Ctx Mark × S.Ty Mark))
  (Δₙ   : S.Ctx Mark)
  (Bₙ   : S.Ty Mark)
  (b    : S.Tm Mark)
  where

open S Mark

n : Nat
n = length I

I' : List (Ctx × Ty)
I' = I ++ ((Δₙ , Bₙ) ∷ [])

module B = Typ Mark ps side mark I
module E = Typ Mark ps side mark I'
module BS = Sb Mark ps side mark I
open Unfold n b public

------------------------------------------------------------------------
-- Small helpers (not in CaTTExp.Prelude).

data _⊎'_ (A B : Set) : Set where
  inl : A → A ⊎' B
  inr : B → A ⊎' B

true≢false : true ≡ false → ⊥
true≢false ()

==ℕ-refl' : ∀ k → (k ==ℕ k) ≡ true
==ℕ-refl' zero    = refl
==ℕ-refl' (suc k) = ==ℕ-refl' k

subst₂' : ∀ {A B : Set} (P : A → B → Set) {x x' y y'} → x ≡ x' → y ≡ y' → P x y → P x' y'
subst₂' P refl refl p = p

------------------------------------------------------------------------
-- The interfaces of the extended system.

data Split (j : Nat) (y : Ctx × Ty) : Set where
  last  : (j ==ℕ n) ≡ true  → y ≡ (Δₙ , Bₙ) → Split j y
  early : (j ==ℕ n) ≡ false → lookupI I j ≡ just y → Split j y

private
  split-gen : ∀ (J : List (Ctx × Ty)) x j y → lookupI (J ++ (x ∷ [])) j ≡ just y →
              ((j ==ℕ length J) ≡ true × y ≡ x) ⊎' ((j ==ℕ length J) ≡ false × lookupI J j ≡ just y)
  split-gen []      x zero    y refl = inl (refl , refl)
  split-gen []      x (suc j) y ()
  split-gen (z ∷ J) x zero    y eq   = inr (refl , eq)
  split-gen (z ∷ J) x (suc j) y eq   = split-gen J x j y eq

split : ∀ j y → lookupI I' j ≡ just y → Split j y
split j y eq with split-gen I (Δₙ , Bₙ) j y eq
... | inl (e , p) = last e p
... | inr (e , p) = early e p

,-inj : ∀ {Δ Δ' : Ctx} {A A' : Ty} → (Δ , A) ≡ (Δ' , A') → (Δ ≡ Δ') × (A ≡ A')
,-inj refl = refl , refl

------------------------------------------------------------------------
-- Unfolding on raw syntax.

∧-intro : ∀ {a c} → T a → T c → T (a ∧ c)
∧-intro {true} _ q = q

mutual
  unf-nf-ty : ∀ A → T (nfTy n A) → unfTy A ≡ A
  unf-nf-ty ⋆           _ = refl
  unf-nf-ty (arr A t u) h =
    let h' = ∧-snd {nfTy n A} h in
    cong₂ (λ X (Y : Tm × Tm) → arr X (fst Y) (snd Y))
      (unf-nf-ty A (∧-fst h))
      (cong₂ _,_ (unf-nf-tm t (∧-fst h')) (unf-nf-tm u (∧-snd {nfTm n t} h')))

  unf-nf-tm : ∀ t → T (nfTm n t) → unfTm t ≡ t
  unf-nf-tm (var i)     _ = refl
  unf-nf-tm (coh Δ A τ) h =
    let h' = ∧-snd {nfCtx n Δ} h in
    cong₂ (λ X (Y : Ty × Sub) → coh X (fst Y) (snd Y))
      (unf-nf-ctx Δ (∧-fst h))
      (cong₂ _,_ (unf-nf-ty A (∧-fst h')) (unf-nf-sub τ (∧-snd {nfTy n A} h')))
  unf-nf-tm (hd j τ)    h with j ==ℕ n
  ... | false = cong (hd j) (unf-nf-sub τ h)
  ... | true  = ⊥-elim h

  unf-nf-ctx : ∀ Γ → T (nfCtx n Γ) → unfCtx Γ ≡ Γ
  unf-nf-ctx ε             _ = refl
  unf-nf-ctx (Γ ▸[ m ] A)  h =
    cong₂ (λ X Y → X ▸[ m ] Y) (unf-nf-ctx Γ (∧-fst h)) (unf-nf-ty A (∧-snd {nfCtx n Γ} h))

  unf-nf-sub : ∀ σ → T (nfSub n σ) → unfSub σ ≡ σ
  unf-nf-sub ⟨⟩       _ = refl
  unf-nf-sub (σ ,ₛ t) h = cong₂ _,ₛ_ (unf-nf-sub σ (∧-fst h)) (unf-nf-tm t (∧-snd {nfSub n σ} h))

lenₛ-unf : ∀ σ → lenₛ (unfSub σ) ≡ lenₛ σ
lenₛ-unf ⟨⟩       = refl
lenₛ-unf (σ ,ₛ _) = cong suc (lenₛ-unf σ)

len-unf : ∀ Γ → len (unfCtx Γ) ≡ len Γ
len-unf ε            = refl
len-unf (Γ ▸[ _ ] _) = cong suc (len-unf Γ)

unf-lookupₛ : ∀ σ i → unfTm (lookupₛ σ i) ≡ lookupₛ (unfSub σ) i
unf-lookupₛ ⟨⟩       i = refl
unf-lookupₛ (σ ,ₛ t) i rewrite lenₛ-unf σ with i ==ℕ lenₛ σ
... | true  = refl
... | false = unf-lookupₛ σ i

lookup-unf : ∀ Γ i A → lookup Γ i ≡ just A → lookup (unfCtx Γ) i ≡ just (unfTy A)
lookup-unf (Γ ▸[ m ] B) i A eq rewrite len-unf Γ with i ==ℕ len Γ
... | true  = cong (λ X → just (unfTy X)) (BS.just-inj eq)
... | false = lookup-unf Γ i A eq

-- Unfolding commutes with substituting into syntax free of head n.
mutual
  unf-[]-ty : ∀ A σ → T (nfTy n A) → unfTy (A [ σ ]ty) ≡ A [ unfSub σ ]ty
  unf-[]-ty ⋆           σ _ = refl
  unf-[]-ty (arr A t u) σ h =
    let h' = ∧-snd {nfTy n A} h in
    cong₂ (λ X (Y : Tm × Tm) → arr X (fst Y) (snd Y))
      (unf-[]-ty A σ (∧-fst h))
      (cong₂ _,_ (unf-[]-tm t σ (∧-fst h')) (unf-[]-tm u σ (∧-snd {nfTm n t} h')))

  unf-[]-tm : ∀ t σ → T (nfTm n t) → unfTm (t [ σ ]tm) ≡ t [ unfSub σ ]tm
  unf-[]-tm (var i)     σ _ = unf-lookupₛ σ i
  unf-[]-tm (coh Δ A τ) σ h =
    let h' = ∧-snd {nfCtx n Δ} h in
    cong₂ (λ X (Y : Ty × Sub) → coh X (fst Y) (snd Y))
      (unf-nf-ctx Δ (∧-fst h))
      (cong₂ _,_ (unf-nf-ty A (∧-fst h')) (unf-∘ τ σ (∧-snd {nfTy n A} h')))
  unf-[]-tm (hd j τ)    σ h with j ==ℕ n
  ... | false = cong (hd j) (unf-∘ τ σ h)
  ... | true  = ⊥-elim h

  unf-∘ : ∀ τ σ → T (nfSub n τ) → unfSub (τ ∘ σ) ≡ τ ∘ unfSub σ
  unf-∘ ⟨⟩       σ _ = refl
  unf-∘ (τ ,ₛ t) σ h = cong₂ _,ₛ_ (unf-∘ τ σ (∧-fst h)) (unf-[]-tm t σ (∧-snd {nfSub n τ} h))

-- Head-free syntax is free of every head.
mutual
  hf-nf-ty : ∀ A → T (hfTy A) → T (nfTy n A)
  hf-nf-ty ⋆           _ = tt
  hf-nf-ty (arr A t u) h =
    let h' = ∧-snd {hfTy A} h in
    ∧-intro (hf-nf-ty A (∧-fst h))
      (∧-intro (hf-nf-tm t (∧-fst h')) (hf-nf-tm u (∧-snd {hfTm t} h')))

  hf-nf-tm : ∀ t → T (hfTm t) → T (nfTm n t)
  hf-nf-tm (var _)     _ = tt
  hf-nf-tm (coh Δ A τ) h =
    let h' = ∧-snd {hfCtx Δ} h in
    ∧-intro (hf-nf-ctx Δ (∧-fst h))
      (∧-intro (hf-nf-ty A (∧-fst h')) (hf-nf-sub τ (∧-snd {hfTy A} h')))
  hf-nf-tm (hd _ _)    ()

  hf-nf-ctx : ∀ Γ → T (hfCtx Γ) → T (nfCtx n Γ)
  hf-nf-ctx ε            _ = tt
  hf-nf-ctx (Γ ▸[ _ ] A) h = ∧-intro (hf-nf-ctx Γ (∧-fst h)) (hf-nf-ty A (∧-snd {hfCtx Γ} h))

  hf-nf-sub : ∀ σ → T (hfSub σ) → T (nfSub n σ)
  hf-nf-sub ⟨⟩       _ = tt
  hf-nf-sub (σ ,ₛ t) h = ∧-intro (hf-nf-sub σ (∧-fst h)) (hf-nf-tm t (∧-snd {hfSub σ} h))

------------------------------------------------------------------------
-- The hypotheses and the theorem.

-- The interfaces written before head n do not mention it.
NFI : Set
NFI = ∀ j Δ B → lookupI I j ≡ just (Δ , B) → T (nfCtx n Δ) × T (nfTy n B)

-- Occurrences of head n in a term, each with a property P of its
-- argument substitution. Inside a coh only the arguments are searched;
-- the coh's own context and type are required free of head n.
mutual
  OccTm : (Sub → Set) → Tm → Set
  OccTm P (var _)     = ⊤
  OccTm P (coh Δ A τ) = T (nfCtx n Δ ∧ nfTy n A) × OccSub P τ
  OccTm P (hd j τ)    = (if j ==ℕ n then P τ else ⊤) × OccSub P τ

  OccSub : (Sub → Set) → Sub → Set
  OccSub P ⟨⟩       = ⊤
  OccSub P (σ ,ₛ t) = OccSub P σ × OccTm P t

-- In Γ, an occurrence is good when its unfolded arguments are a
-- substitution into Δₙ in the base system.
Good : Ctx → Sub → Set
Good Γ τ = unfCtx Γ B.⊢sub unfSub τ ∶ Δₙ

-- The mark judgment is stable under unfolding, for terms whose
-- occurrences of head n are good. The theorem proves every occurrence
-- in a well-typed term good (`occ`), so a mark judgment whose clauses
-- recurse into the arguments of coherences and heads can discharge this
-- by structural induction on t: at an occurrence of head n, (opq-mark)
-- is discharged by substituting the good arguments into b's marks.
-- (Clauses that read the type of t are not covered by this form; see
-- notes/opaque-definitions.md §4.4.)
--
-- The hypothesis carries the typing: the derivation of t in the
-- extended system and that of its unfolding in the base system (which
-- the theorem builds first), besides the goodness of t's occurrences.
-- So a clause that reads the type of t (OBJ-k, INV-obj, INV⇒PS) can
-- use that the unfolded term has the unfolded type. `MarkUnfOcc`, the
-- occurrence form without typing, implies it (`occ⇒MarkUnf`).
MarkUnfOcc : Set
MarkUnfOcc = ∀ {Γ t m} → OccTm (Good Γ) t → T (mark Γ m t) → T (mark (unfCtx Γ) m (unfTm t))

MarkUnf : Set
MarkUnf = ∀ {Γ t A m} → Γ E.⊢tm t ∶ A → unfCtx Γ B.⊢tm unfTm t ∶ unfTy A →
          OccTm (Good Γ) t → T (mark Γ m t) → T (mark (unfCtx Γ) m (unfTm t))

occ⇒MarkUnf : MarkUnfOcc → MarkUnf
occ⇒MarkUnf mu _ _ o h = mu o h

module _
  (wfi     : BS.WFI)
  (markSub : BS.MarkSub)
  (nfi     : NFI)
  (nfΔ     : T (nfCtx n Δₙ))
  (nfB     : T (nfTy n Bₙ))
  (body    : Δₙ B.⊢tm b ∶ Bₙ)
  (markUnf : MarkUnf)
  where

  mutual
    ctx' : ∀ {Γ} → Γ E.⊢ctx → unfCtx Γ B.⊢ctx
    ctx' E.ε-wf       = B.ε-wf
    ctx' (E.▸-wf w a) = B.▸-wf (ctx' w) (ty' a)

    ty' : ∀ {Γ A} → Γ E.⊢ty A → unfCtx Γ B.⊢ty unfTy A
    ty' (E.⋆-wf w)     = B.⋆-wf (ctx' w)
    ty' (E.arr-wf d e) = B.arr-wf (tm' d) (tm' e)

    tm' : ∀ {Γ t A} → Γ E.⊢tm t ∶ A → unfCtx Γ B.⊢tm unfTm t ∶ unfTy A
    tm' {Γ} (E.var-wf {i} {A} w eq) = B.var-wf (ctx' w) (lookup-unf Γ i A eq)
    tm' {Γ} (E.coh-wf {Δ} {A} {t} {u} {σ} p hΔ hA w a ok s) =
      let nΔ = hf-nf-ctx Δ hΔ
          nA = hf-nf-ty (arr A t u) hA
          w' = subst B._⊢ctx (unf-nf-ctx Δ nΔ) (ctx' w)
          a' = subst₂' B._⊢ty_ (unf-nf-ctx Δ nΔ) (unf-nf-ty (arr A t u) nA) (ty' a)
          d  = B.coh-wf p hΔ hA w' a' ok (sub' nΔ s)
      in subst₂' (λ X Y → unfCtx Γ B.⊢tm X ∶ Y)
           (sym (cong₂ (λ X (Y : Ty × Sub) → coh X (fst Y) (snd Y))
                  (unf-nf-ctx Δ nΔ) (cong₂ _,_ (unf-nf-ty (arr A t u) nA) refl)))
           (sym (unf-[]-ty (arr A t u) σ nA))
           d
    tm' {Γ} (E.hd-wf {j} {Δ} {Bj} {σ} eq s) with split j (Δ , Bj) eq
    ... | last e p rewrite e =
      let (pΔ , pB) = ,-inj p
          s' = sub' (subst (λ X → T (nfCtx n X)) (sym pΔ) nfΔ) s
          s'' = subst (λ X → unfCtx Γ B.⊢sub unfSub σ ∶ X) pΔ s'
          d  = BS.tm[] wfi markSub body s''
      in subst (unfCtx Γ B.⊢tm b [ unfSub σ ]tm ∶_)
           (sym (trans (cong (λ X → unfTy (X [ σ ]ty)) pB) (unf-[]-ty Bₙ σ nfB)))
           d
    ... | early e eq' rewrite e =
      let (nΔ , nB) = nfi j Δ Bj eq'
      in subst (unfCtx Γ B.⊢tm hd j (unfSub σ) ∶_)
           (sym (unf-[]-ty Bj σ nB))
           (B.hd-wf eq' (sub' nΔ s))

    -- Substitutions into a context free of head n (the context of a coh
    -- or of an earlier head, or Δₙ) unfold to substitutions into it.
    sub' : ∀ {Γ σ Δ} → T (nfCtx n Δ) → Γ E.⊢sub σ ∶ Δ → unfCtx Γ B.⊢sub unfSub σ ∶ Δ
    sub' _ (E.⟨⟩-wf w) = B.⟨⟩-wf (ctx' w)
    sub' {Γ} {σ ,ₛ t} {Δ ▸[ ms ] A} h (E.,-wf s d mk) =
      B.,-wf (sub' (∧-fst h) s)
        (subst (unfCtx Γ B.⊢tm unfTm t ∶_) (unf-[]-ty A σ (∧-snd {nfCtx n Δ} h)) (tm' d))
        (BS.all-map (λ m hm → markUnf d (tm' d) (occ d) hm) ms mk)

    -- Every occurrence of head n in a well-typed term is good.
    occ : ∀ {Γ t A} → Γ E.⊢tm t ∶ A → OccTm (Good Γ) t
    occ (E.var-wf _ _) = tt
    occ (E.coh-wf {Δ} {A} {t} {u} p hΔ hA _ _ _ s) =
      ∧-intro (hf-nf-ctx Δ hΔ) (hf-nf-ty (arr A t u) hA) , occS (hf-nf-ctx Δ hΔ) s
    occ {Γ} (E.hd-wf {j} {Δ} {Bj} {σ} eq s) with split j (Δ , Bj) eq
    ... | last e p rewrite e =
      let (pΔ , _) = ,-inj p
          nΔ = subst (λ X → T (nfCtx n X)) (sym pΔ) nfΔ in
      subst (λ X → unfCtx Γ B.⊢sub unfSub σ ∶ X) pΔ (sub' nΔ s) , occS nΔ s
    ... | early e eq' rewrite e = tt , occS (fst (nfi j Δ Bj eq')) s

    occS : ∀ {Γ σ Δ} → T (nfCtx n Δ) → Γ E.⊢sub σ ∶ Δ → OccSub (Good Γ) σ
    occS _ (E.⟨⟩-wf _) = tt
    occS {Δ = Δ ▸[ _ ] _} h (E.,-wf s d _) = occS (∧-fst h) s , occ d

  -- Conservativity: a judgment free of head n holds without it.
  conservative : ∀ {Γ t A} → T (nfCtx n Γ) → T (nfTm n t) → T (nfTy n A) →
                 Γ E.⊢tm t ∶ A → Γ B.⊢tm t ∶ A
  conservative {Γ} {t} {A} hΓ ht hA d =
    subst₂' (λ X Y → X B.⊢tm Y ∶ A) (unf-nf-ctx Γ hΓ) (unf-nf-tm t ht)
      (subst (unfCtx Γ B.⊢tm unfTm t ∶_) (unf-nf-ty A hA) (tm' d))

  conservative-ctx : ∀ {Γ} → T (nfCtx n Γ) → Γ E.⊢ctx → Γ B.⊢ctx
  conservative-ctx {Γ} hΓ w = subst B._⊢ctx (unf-nf-ctx Γ hΓ) (ctx' w)

  conservative-ty : ∀ {Γ A} → T (nfCtx n Γ) → T (nfTy n A) → Γ E.⊢ty A → Γ B.⊢ty A
  conservative-ty {Γ} {A} hΓ hA a = subst₂' B._⊢ty_ (unf-nf-ctx Γ hΓ) (unf-nf-ty A hA) (ty' a)
