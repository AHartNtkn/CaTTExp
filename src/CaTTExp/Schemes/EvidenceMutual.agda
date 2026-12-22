{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- Terms and evidence defined together, with substitutions that carry
-- DERIVED evidence (ledger S35; notes/mark-schemes.md §9.5, Theorem 9.5
-- items 2, 3, 5).
--
-- `Schemes/Evidence.agda` and `EvidenceProj.agda` work over an abstract
-- kernel whose substitutions send marked variables to basic evidence
-- only, and whose terms cannot contain projections of evidence. On
-- paper, the projection terms of a proof-relevant scheme depend on the
-- evidence (spec §3.9, (S-proj)), so substituting derived evidence
-- (t, e) for a marked variable x sends x's clause cells to πₖ(t; e):
-- terms contain evidence. This module defines, over a scheme signature
-- (Tower's `Sig`) and a signature of term operations:
--
--   Tm Γ   ::= var x | op o (args) | π e k | sb t σt σe
--   Evd Γ P t ::= mk x                 (S-mark)  a marked variable
--              |  projE e k            (S-proj)  any evidence e
--              |  allE e i             (S-∀)     along instance data i
--              |  sub σt σe e          (S-sub)   σ carries derived evidence
--   (σt, σe): for each variable of Δ, a term over Γ WITH evidence
--
-- as mutually inductive types. Substitution is explicit (t ⟨ σ ⟩ is a
-- term former, sb); its meaning is the substitution lemma, which here
-- holds by definition: ⟦ sb t σt σe ⟧ ρ = ⟦ t ⟧ (⟦ σt , σe ⟧s ρ)
-- (`sub-lemma`, `sub-lemmaE`, refl).
-- The type of ⟦_⟧E is the soundness statement for this fragment.
--
-- Instance (`Ex`): a copy of EvidenceProj's ForallToy signature over Bool endofunctions. In a
-- context with one Ps-variable x, the derived evidence allE (mk x) not
-- for not ∘ x is substituted for a Bi-variable y in the term π (mk y)
-- (the inverse of y), giving a term whose value at a concrete
-- environment is computed by refl. This is a substitution whose marked
-- image needs derived evidence, which `Evidence.agda` excludes.
--
-- Stated limitations (not hidden):
--  * no (S-intro) and no closure or entailment certificates here (they
--    are in `Evidence.agda` over the abstract kernel). With derived
--    substitutions available, an entailment certificate P ⊑ Q is a
--    closure template rooted at a P-variable; adding templates to this
--    calculus is the next step;
--  * explicit substitution: no meta-level substitution function pushing
--    sb through terms is defined, and no syntactic equality of terms
--    up to substitution is proved; the lemma is semantic (by definition);
--  * only marked ∃-clauses are projected (as in `EvidenceProj.agda`);
--  * ∀-instances are a single operation with t in every argument
--    position, with kernel-supplied semantic fields (fiSem, fi-cell),
--    trusted like recipes; in the example the instance data carries a
--    semantic invertibility proof, and the toy is not §3.9's Ps;
--  * no conversion: evidence is indexed by syntactic terms, so evidence
--    at sb t σt σe does not transfer to a term pushed through σ (e.g.
--    at sb (var y) σt σe versus σt y); the two only have equal values.
--    On paper e[σ] proves the real t[σ]. The unmarked kernel's
--    substitution lemma is likewise definitional here (a free algebra
--    with explicit sb), where CertSyntax's `sub-sound` is a real field;
--  * terms are untyped (no clause types or dimensions; σt is checked
--    against names only), and every variable is marked (Ctx = List Name);
--  * the kernel is a free algebra on Op/⟦op⟧, neither CertSyntax's
--    Kernel nor L;
--  * cpos is the fixed-clause-list restriction of `EvidenceProj.agda`.
--  `sub-lemma`, `sub-lemmaE`, `sub-var`, `sub-proj` are definitional
--  computation laws, not results. The module's content is that ⟦_⟧E
--  type-checks: the evidence a substitution carries makes the induced
--  environment well typed, for derived evidence.
--  Relative to `EvidenceProj.agda`: π-terms are now subterms
--  (op o (λ _ → π e k)), allE applies to π-terms, and substitution
--  reaches π-terms formally (explicit sb).
------------------------------------------------------------------------
module CaTTExp.Schemes.EvidenceMutual where

open import CaTTExp.Prelude
open import CaTTExp.Schemes.Tower using (Sig; module Generic; module Toy)

module _ (S : Sig) where
  open Sig S
  open Generic S

  record Syn : Set₁ where
    field
      -- operations of the term language
      Op    : Set
      Ar    : Op → Set
      ⟦op⟧  : (o : Op) → (Ar o → Cell) → Cell
      -- marked ∃-clause positions (fixed per name)
      CPos      : Name → Set
      cName     : ∀ P → CPos P → Name
      cpos      : ∀ P x cs → CPos P → Marked P x cs
      cpos-name : ∀ P x cs k → mName P x cs (cpos P x cs k) ≡ cName P k
      -- ∀-instance data: an operation applied to the cell
      FI        : Name → Set
      fiName    : ∀ {P} → FI P → Name
      fiOp      : ∀ {P} → FI P → Op
      fiSem     : ∀ {P} (i : FI P) (x : Cell) → Forall P x
      fi-name   : ∀ {P} (i : FI P) x → fName P x (fiSem i x) ≡ fiName i
      fi-cell   : ∀ {P} (i : FI P) x →
                  fCell P x (fiSem i x) ≡ ⟦op⟧ (fiOp i) (λ _ → x)

  module Calculus (Y : Syn) where
    open Syn Y

    Ctx : Set
    Ctx = List Name

    data Var : Ctx → Name → Set where
      vz : ∀ {Γ P} → Var (P ∷ Γ) P
      vs : ∀ {Γ P Q} → Var Γ P → Var (Q ∷ Γ) P

    -- an environment: a cell with a tower for every (marked) variable
    Env : Ctx → Set
    Env Γ = ∀ {P} → Var Γ P → Σ Cell (Tow P)

    data Tm  (Γ : Ctx) : Set
    data Evd (Γ : Ctx) : Name → Tm Γ → Set

    data Tm Γ where
      var   : ∀ {P} → Var Γ P → Tm Γ
      op    : (o : Op) → (Ar o → Tm Γ) → Tm Γ
      π     : ∀ {P t} → Evd Γ P t → CPos P → Tm Γ
      -- explicit substitution: terms for Δ's variables, with evidence
      sb    : ∀ {Δ} → Tm Δ → (σt : ∀ {P} → Var Δ P → Tm Γ) →
              (σe : ∀ {P} (x : Var Δ P) → Evd Γ P (σt x)) → Tm Γ

    data Evd Γ where
      mk    : ∀ {P} (x : Var Γ P) → Evd Γ P (var x)
      projE : ∀ {P t} (e : Evd Γ P t) (k : CPos P) → Evd Γ (cName P k) (π e k)
      allE  : ∀ {P t} → Evd Γ P t → (i : FI P) →
              Evd Γ (fiName i) (op (fiOp i) (λ _ → t))
      sub   : ∀ {Δ P t} (σt : ∀ {Q} → Var Δ Q → Tm Γ)
              (σe : ∀ {Q} (x : Var Δ Q) → Evd Γ Q (σt x)) →
              Evd Δ P t → Evd Γ P (sb t σt σe)

    trT : ∀ {P Q x y} → P ≡ Q → x ≡ y → Tow P x → Tow Q y
    trT refl refl w = w

    ⟦_⟧  : ∀ {Γ} → Tm Γ → Env Γ → Cell
    ⟦_⟧E : ∀ {Γ P t} → Evd Γ P t → (ρ : Env Γ) → Tow P (⟦ t ⟧ ρ)

    ⟦ var x ⟧ ρ = fst (ρ x)
    ⟦ op o as ⟧ ρ = ⟦op⟧ o (λ a → ⟦ as a ⟧ ρ)
    ⟦ π {P} {t} e k ⟧ ρ = mCell P (⟦ t ⟧ ρ) (proj (⟦ e ⟧E ρ)) (cpos P _ _ k)
    ⟦ sb t σt σe ⟧ ρ = ⟦ t ⟧ (λ x → ⟦ σt x ⟧ ρ , ⟦ σe x ⟧E ρ)

    ⟦ mk x ⟧E ρ = snd (ρ x)
    ⟦ projE {P} {t} e k ⟧E ρ =
      trT (cpos-name P (⟦ t ⟧ ρ) (proj (⟦ e ⟧E ρ)) k) refl
          (projEv (⟦ e ⟧E ρ) (cpos P _ _ k))
    ⟦ allE {P} {t} e i ⟧E ρ =
      trT {y = ⟦op⟧ (fiOp i) (λ _ → ⟦ t ⟧ ρ)}
          (fi-name i (⟦ t ⟧ ρ)) (fi-cell i (⟦ t ⟧ ρ)) (all∀ (⟦ e ⟧E ρ) (fiSem i (⟦ t ⟧ ρ)))
    ⟦ sub σt σe e ⟧E ρ = ⟦ e ⟧E (λ x → ⟦ σt x ⟧ ρ , ⟦ σe x ⟧E ρ)

    -- the environment a substitution induces
    ⟦_,_⟧s : ∀ {Γ Δ} (σt : ∀ {P} → Var Δ P → Tm Γ)
             (σe : ∀ {P} (x : Var Δ P) → Evd Γ P (σt x)) → Env Γ → Env Δ
    ⟦ σt , σe ⟧s ρ x = ⟦ σt x ⟧ ρ , ⟦ σe x ⟧E ρ

    -- the substitution lemma, for terms and for evidence (definitional
    -- with explicit substitution)
    sub-lemma : ∀ {Γ Δ} (t : Tm Δ) (σt : ∀ {Q} → Var Δ Q → Tm Γ) (σe : ∀ {Q} (x : Var Δ Q) → Evd Γ Q (σt x)) (ρ : Env Γ) →
                ⟦ sb t σt σe ⟧ ρ ≡ ⟦ t ⟧ (⟦ σt , σe ⟧s ρ)
    sub-lemma t σt σe ρ = refl

    sub-lemmaE : ∀ {Γ Δ P t} (e : Evd Δ P t) (σt : ∀ {Q} → Var Δ Q → Tm Γ) (σe : ∀ {Q} (x : Var Δ Q) → Evd Γ Q (σt x)) (ρ : Env Γ) →
                 ⟦ sub σt σe e ⟧E ρ ≡ ⟦ e ⟧E (⟦ σt , σe ⟧s ρ)
    sub-lemmaE e σt σe ρ = refl

    -- a variable substituted by derived evidence denotes that evidence's
    -- cell and tower
    sub-var : ∀ {Γ Δ P} (x : Var Δ P) (σt : ∀ {Q} → Var Δ Q → Tm Γ) (σe : ∀ {Q} (x : Var Δ Q) → Evd Γ Q (σt x)) (ρ : Env Γ) →
              _,_ {B = Tow P} (⟦ sb (var x) σt σe ⟧ ρ) (⟦ sub σt σe (mk x) ⟧E ρ) ≡
              (⟦ σt x ⟧ ρ , ⟦ σe x ⟧E ρ)
    sub-var x σt σe ρ = refl

    -- the projection of a substituted variable is the projection of the
    -- evidence substituted for it: x's clause cells go to π e k
    sub-proj : ∀ {Γ Δ P} (x : Var Δ P) (σt : ∀ {Q} → Var Δ Q → Tm Γ) (σe : ∀ {Q} (x : Var Δ Q) → Evd Γ Q (σt x)) (k : CPos P) (ρ : Env Γ) →
               ⟦ sb (π (mk x) k) σt σe ⟧ ρ ≡ ⟦ π (σe x) k ⟧ ρ
    sub-proj x σt σe k ρ = refl

----------------------------------------------------------------------
-- Instance: two names over Bool endofunctions. bi: an inverse that is
-- again bi; ps: for every strictly invertible g, g ∘ f is bi.

module Ex where
  open Toy using (Fn; comp; idF; notF)

  data Nm : Set where bi ps : Nm

  BiCl : Fn → Set
  BiCl f = Σ Fn (λ s → (comp f s ≡ idF) × (comp s f ≡ idF))

  Cl : Nm → Fn → Set
  Cl bi f = BiCl f
  Cl ps f = ⊤

  Mk : (P : Nm) (x : Fn) → Cl P x → Set
  Mk bi _ _ = ⊤
  Mk ps _ _ = ⊥

  mC : ∀ P x cs → Mk P x cs → Fn
  mC bi _ cs _ = fst cs
  mC ps _ _ ()

  FA : Nm → Fn → Set
  FA bi _ = ⊥
  FA ps _ = Σ Fn BiCl

  fC : ∀ P x → FA P x → Fn
  fC bi _ ()
  fC ps f (g , _) = comp g f

  sig : Sig
  sig = record
    { Name = Nm ; Cell = Fn ; Clauses = Cl
    ; Marked = Mk ; mName = λ _ _ _ _ → bi ; mCell = mC
    ; Forall = FA ; fName = λ _ _ _ → bi ; fCell = fC }

  open Generic sig

  -- operations: a constant, binary composition, left composition with
  -- a fixed function
  data Op : Set where
    cst  : Fn → Op
    cmp  : Op
    lmul : Fn → Op

  Ar : Op → Set
  Ar (cst _)  = ⊥
  Ar cmp      = Bool
  Ar (lmul _) = ⊤

  ⟦op⟧ : (o : Op) → (Ar o → Fn) → Fn
  ⟦op⟧ (cst g) _  = g
  ⟦op⟧ cmp as     = comp (as false) (as true)
  ⟦op⟧ (lmul g) as = comp g (as tt)

  CP : Nm → Set
  CP bi = ⊤
  CP ps = ⊥

  cp : ∀ P x cs → CP P → Mk P x cs
  cp bi _ _ k = tt
  cp ps _ _ ()

  data FIx : Nm → Set where
    inst : Σ Fn BiCl → FIx ps

  fiS : ∀ {P} (i : FIx P) (x : Fn) → FA P x
  fiS (inst g) x = g

  fiO : ∀ {P} → FIx P → Op
  fiO (inst (g , _)) = lmul g

  fiC : ∀ {P} (i : FIx P) x → fC P x (fiS i x) ≡ ⟦op⟧ (fiO i) (λ _ → x)
  fiC (inst (g , _)) x = refl

  syn : Syn sig
  syn = record
    { Op = Op ; Ar = Ar ; ⟦op⟧ = ⟦op⟧
    ; CPos = CP ; cName = λ _ _ → bi ; cpos = cp ; cpos-name = λ _ _ _ _ → refl
    ; FI = FIx ; fiName = λ _ → bi ; fiOp = fiO ; fiSem = fiS
    ; fi-name = λ _ _ → refl ; fi-cell = fiC }

  open Calculus sig syn

  notB : Σ Fn BiCl
  notB = notF , notF , refl , refl

  -- context Γ = [x : ps]; context Δ = [y : bi]
  Γ Δ : Ctx
  Γ = ps ∷ []
  Δ = bi ∷ []

  -- derived evidence over Γ: not ∘ x carries bi, by (S-∀)
  evNx : Evd Γ bi (op (lmul notF) (λ _ → var vz))
  evNx = allE (mk vz) (inst notB)

  -- the substitution y ↦ (not ∘ x, evNx), whose marked image needs
  -- derived evidence
  σt : ∀ {P} → Var Δ P → Tm Γ
  σt vz = op (lmul notF) (λ _ → var vz)

  σe : ∀ {P} (y : Var Δ P) → Evd Γ P (σt y)
  σe vz = evNx

  -- over Δ: the inverse of y, with its evidence
  invY : Tm Δ
  invY = π (mk vz) tt

  evInvY : Evd Δ bi invY
  evInvY = projE (mk vz) tt

  -- moved along σ: the inverse of not ∘ x, as a term over Γ, with evidence
  invNx : Tm Γ
  invNx = sb invY σt σe

  evInvNx : Evd Γ bi invNx
  evInvNx = sub σt σe evInvY

  -- a concrete environment: x := id with a ps tower built corecursively
  towBi : ∀ f → BiCl f → Tow bi f
  proj (towBi f c) = c
  projEv (towBi f (s , p , q)) _ = towBi s (f , q , p)
  all∀ (towBi f c) ()

  towPsId : Tow ps idF
  proj towPsId = tt
  projEv towPsId ()
  all∀ towPsId (g , c) = towBi g c

  ρ : Env Γ
  ρ vz = idF , towPsId

  -- computed: the inverse of not ∘ id is not, and so is the inverse of
  -- that inverse (the projection of the derived evidence's projection)
  invNx-val : ⟦ invNx ⟧ ρ ≡ notF
  invNx-val = refl

  invInv-val : ⟦ π evInvNx tt ⟧ ρ ≡ notF
  invInv-val = refl
