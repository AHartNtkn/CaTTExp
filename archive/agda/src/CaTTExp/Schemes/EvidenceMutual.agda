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
-- term former, sb); for sb the substitution lemma holds by definition
-- (and a meta-level substitution with a proved lemma and conversion is
-- added below): ⟦ sb t σt σe ⟧ ρ = ⟦ t ⟧ (⟦ σt , σe ⟧s ρ)
-- (`sub-lemma`, `sub-lemmaE`, refl).
-- The type of ⟦_⟧E is the soundness statement for this fragment.
--
-- Instance (`Ex`): a copy of EvidenceProj's ForallToy signature over Bool endofunctions. In a
-- context with one Ps-variable x, the derived evidence allE (mk x) not
-- for not ∘ x is substituted for a Bi-variable y in the term π (mk y)
-- (the inverse of y), giving a term whose value at a concrete
-- environment is computed by refl. This is a substitution whose marked
-- image needs derived evidence, which `Evidence.agda` excludes. `push`
-- turns that formal evidence into projE evNx tt itself (refl).
--
-- Stated limitations (not hidden):
--  * no (S-intro) and no closure or entailment certificates here (they
--    are in `Evidence.agda` over the abstract kernel). With derived
--    substitutions available, an entailment certificate P ⊑ Q is a
--    closure template rooted at a P-variable; adding templates to this
--    calculus is the next step;
--  * substitution: besides the explicit sb, a meta-level substitution
--    _[_] / _[_]E pushes through terms AND evidence (Sb carries
--    derived evidence), with a real substitution lemma (`subL`,
--    `subLE`, by induction, using `ext`/`extE`: interpretation respects
--    pointwise-equal environments) and conversion `push`: evidence at
--    sb t σt σe gives evidence at t [ σ ], with the same cell and tower
--    (`push-sound`). Composition of substitutions and t [ id ] ≡ t are
--    not proved. _[_] does not remove sb: an sb already inside t, or
--    inside the substituted terms, survives in t [ σ ], and `push`
--    converts only evidence whose index has sb at the head (no
--    normalisation to sb-free terms);
--  * only marked ∃-clauses are projected (as in `EvidenceProj.agda`);
--  * ∀-instances are a single operation with t in every argument
--    position, with kernel-supplied semantic fields (fiSem, fi-cell),
--    trusted like recipes; in the example the instance data carries a
--    semantic invertibility proof, and the toy is not §3.9's Ps;
--  * the operation semantics must respect pointwise equality (`op-ext`,
--    a Syn field, proved in the instance), since --safe has no funext;
--  * terms are untyped (no clause types or dimensions; σt is checked
--    against names only), and every variable is marked (Ctx = List Name);
--  * the kernel is a free algebra on Op/⟦op⟧, neither CertSyntax's
--    Kernel nor L;
--  * cpos is the fixed-clause-list restriction of `EvidenceProj.agda`.
--  `sub-lemma`, `sub-lemmaE`, `sub-var`, `sub-proj` are definitional
--  computation laws, not results. The module's content is that ⟦_⟧E
--  type-checks (the evidence a substitution carries makes the induced
--  environment well typed, for derived evidence), plus the proved
--  lemmas `ext`, `extE`, `subL`, `subLE` and the conversion `push`.
--  Relative to `EvidenceProj.agda`: π-terms are now subterms
--  (op o (λ _ → π e k)), allE applies to π-terms, and substitution
--  reaches π-terms, explicitly (sb) and at the meta level (_[_]E).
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
      -- operations respect pointwise equality of arguments (no funext)
      op-ext : ∀ o {f g : Ar o → Cell} → (∀ a → f a ≡ g a) → ⟦op⟧ o f ≡ ⟦op⟧ o g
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


    --------------------------------------------------------------------
    -- Meta-level substitution, pushed through terms AND evidence, and
    -- conversion: evidence at the formal sb t σt σe gives evidence at
    -- the pushed-through term t [ σ ], with the same value and tower.

    record Sb (Γ Δ : Ctx) : Set where
      constructor ⟪_,_⟫
      field
        st : ∀ {P} → Var Δ P → Tm Γ
        se : ∀ {P} (x : Var Δ P) → Evd Γ P (st x)
    open Sb

    _[_]  : ∀ {Γ Δ} → Tm Δ → Sb Γ Δ → Tm Γ
    _[_]E : ∀ {Γ Δ P t} → Evd Δ P t → (σ : Sb Γ Δ) → Evd Γ P (t [ σ ])

    var x [ σ ]      = st σ x
    op o as [ σ ]    = op o (λ a → as a [ σ ])
    π e k [ σ ]      = π (e [ σ ]E) k
    sb t τt τe [ σ ] = sb t (λ x → τt x [ σ ]) (λ x → τe x [ σ ]E)

    mk x [ σ ]E         = se σ x
    projE e k [ σ ]E    = projE (e [ σ ]E) k
    allE e i [ σ ]E     = allE (e [ σ ]E) i
    sub τt τe e [ σ ]E  = sub (λ x → τt x [ σ ]) (λ x → τe x [ σ ]E) e

    envS : ∀ {Γ Δ} → Sb Γ Δ → Env Γ → Env Δ
    envS σ ρ x = ⟦ st σ x ⟧ ρ , ⟦ se σ x ⟧E ρ

    -- the semantic steps of projE and allE, on (cell, tower) pairs
    projStep : ∀ {P} (k : CPos P) → Σ Cell (Tow P) → Σ Cell (Tow (cName P k))
    projStep {P} k (c , w) =
      mCell P c (proj w) (cpos P _ _ k) ,
      trT (cpos-name P c (proj w) k) refl (projEv w (cpos P _ _ k))

    allStep : ∀ {P} (i : FI P) → Σ Cell (Tow P) → Σ Cell (Tow (fiName i))
    allStep i (c , w) =
      ⟦op⟧ (fiOp i) (λ _ → c) ,
      trT {y = ⟦op⟧ (fiOp i) (λ _ → c)} (fi-name i c) (fi-cell i c) (all∀ w (fiSem i c))

    -- interpretation respects pointwise-equal environments
    EqEnv : ∀ {Γ} → Env Γ → Env Γ → Set
    EqEnv {Γ} ρ ρ′ = ∀ {P} (x : Var Γ P) → ρ x ≡ ρ′ x

    ext  : ∀ {Γ} (t : Tm Γ) {ρ ρ′ : Env Γ} → EqEnv ρ ρ′ → ⟦ t ⟧ ρ ≡ ⟦ t ⟧ ρ′
    extE : ∀ {Γ P t} (e : Evd Γ P t) {ρ ρ′ : Env Γ} → EqEnv ρ ρ′ →
           _,_ {B = Tow P} (⟦ t ⟧ ρ) (⟦ e ⟧E ρ) ≡ (⟦ t ⟧ ρ′ , ⟦ e ⟧E ρ′)

    ext (var x) q      = cong fst (q x)
    ext (op o as) q    = op-ext o (λ a → ext (as a) q)
    ext (π {P} e k) q  = cong (λ p → fst (projStep {P} k p)) (extE e q)
    ext (sb t τt τe) q = ext t (λ x → extE (τe x) q)

    extE (mk x) q          = q x
    extE (projE e k) q     = cong (projStep k) (extE e q)
    extE (allE e i) q      = cong (allStep i) (extE e q)
    extE (sub τt τe e) q   = extE e (λ x → extE (τe x) q)

    -- the substitution lemma for the pushed-through substitution (a
    -- real induction, unlike the definitional `sub-lemma`)
    subL  : ∀ {Γ Δ} (t : Tm Δ) (σ : Sb Γ Δ) (ρ : Env Γ) →
            ⟦ t [ σ ] ⟧ ρ ≡ ⟦ t ⟧ (envS σ ρ)
    subLE : ∀ {Γ Δ P t} (e : Evd Δ P t) (σ : Sb Γ Δ) (ρ : Env Γ) →
            _,_ {B = Tow P} (⟦ t [ σ ] ⟧ ρ) (⟦ e [ σ ]E ⟧E ρ) ≡
            (⟦ t ⟧ (envS σ ρ) , ⟦ e ⟧E (envS σ ρ))

    subL (var x) σ ρ      = refl
    subL (op o as) σ ρ    = op-ext o (λ a → subL (as a) σ ρ)
    subL (π {P} e k) σ ρ  = cong (λ p → fst (projStep {P} k p)) (subLE e σ ρ)
    subL (sb t τt τe) σ ρ = ext t (λ x → subLE (τe x) σ ρ)

    subLE (mk x) σ ρ        = refl
    subLE (projE e k) σ ρ   = cong (projStep k) (subLE e σ ρ)
    subLE (allE e i) σ ρ    = cong (allStep i) (subLE e σ ρ)
    subLE (sub τt τe e) σ ρ = extE e (λ x → subLE (τe x) σ ρ)

    -- conversion: evidence at a formal substitution is evidence at the
    -- pushed-through term, with the same cell and tower
    push : ∀ {Γ Δ P} {t : Tm Δ} {σt : ∀ {Q} → Var Δ Q → Tm Γ}
           {σe : ∀ {Q} (x : Var Δ Q) → Evd Γ Q (σt x)} →
           Evd Γ P (sb t σt σe) → Evd Γ P (t [ ⟪ σt , σe ⟫ ])
    push (sub σt σe e) = e [ ⟪ σt , σe ⟫ ]E

    push-sound : ∀ {Γ Δ P} {t : Tm Δ} {σt : ∀ {Q} → Var Δ Q → Tm Γ}
                 {σe : ∀ {Q} (x : Var Δ Q) → Evd Γ Q (σt x)}
                 (e : Evd Γ P (sb t σt σe)) (ρ : Env Γ) →
                 _,_ {B = Tow P} (⟦ t [ ⟪ σt , σe ⟫ ] ⟧ ρ) (⟦ push e ⟧E ρ) ≡
                 (⟦ sb t σt σe ⟧ ρ , ⟦ e ⟧E ρ)
    push-sound (sub σt σe e) ρ = subLE e ⟪ σt , σe ⟫ ρ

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

  op-ext : ∀ o {f g : Ar o → Fn} → (∀ a → f a ≡ g a) → ⟦op⟧ o f ≡ ⟦op⟧ o g
  op-ext (cst _) h  = refl
  op-ext cmp h      = cong₂ comp (h false) (h true)
  op-ext (lmul g) h = cong (comp g) (h tt)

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
    { Op = Op ; Ar = Ar ; ⟦op⟧ = ⟦op⟧ ; op-ext = op-ext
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

  -- conversion on the example: the formal evInvNx pushes through to
  -- the projection of the substituted evidence itself
  pushed : Evd Γ bi (π evNx tt)
  pushed = push evInvNx

  pushed-is : pushed ≡ projE evNx tt
  pushed-is = refl

  pushed-val : ⟦ π evNx tt ⟧ ρ ≡ notF
  pushed-val = refl
