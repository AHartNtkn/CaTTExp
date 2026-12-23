{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- (S-intro) and closure certificates inside the mutual term/evidence
-- calculus, with substitution through them (ledger S35; notes/
-- mark-schemes.md §9.5, Theorem 9.5 items 4–5 and §9.2's certificates).
--
-- `EvidenceMutual.agda` has terms and evidence defined together, with
-- substitutions carrying derived evidence, but no intro: a semantic
-- recipe cannot be pushed through the meta-level substitution under
-- --safe (its lemma would need funext on the intro tower's components).
-- Here intro comes only through certificate families bound inside the
-- evidence syntax:
--
--   fixE F ok j σt σe : Evd Γ Q (sb (root of template j) σt σe)
--
-- F is a family of templates over a template signature Φ (contexts and
-- names); each template has a root term, a recipe (its clause data, at
-- every environment), and for each marked clause a member: either plain
-- evidence over the template's context, or an instance `inst j′ σ` of a
-- template of the same family (this is how certificates corecurse).
-- Each template also gives, for each marked clause, its clause-cell
-- TERM `ccl k` with the recipe's interpretation `cok` (mCell of the
-- recipe = ⟦ccl k⟧). `ok : OKY F` is the family's well-formedness and is
-- SYNTACTIC: each member's term (`memTm`: u for `plain {u} e`,
-- sb (root j′) σ for `inst j′ σ`) is equal, as a term, to the clause
-- cell `ccl k` (review of kernel-soundness §39.6, A2). The semantic
-- membership the unfolding needs is derived (`okSem`) from OKY together
-- with each template's semantic `cok`.
-- (S-proj) at certificate evidence is the recipe's cell (spec §3.9, A3):
-- `πv (fixE F ok j σ) k = sb (ccl k) σ`, with evidence `πvE` the
-- member's evidence substituted; `π e k` heads remain at the other
-- forms; `πv-sound`: the value agrees with the head's in the model.
-- Meta-level substitution maps fixE to
-- fixE with the substitution composed, and its index matches
-- definitionally, so no recipe is ever transported.
--
-- Environments are first-order (a list of cell/tower pairs), so
-- pointwise-equal environments are equal (`tab-ext`), and the
-- substitution lemma (`subL`, `subLE`) covers fixE without funext.
--
-- A one-template family with only `plain` members is (S-intro) at a
-- term t over Γ, for Q without ∀-instances, at the index
-- sb t (λ x → var x) mk (there is no named identity substitution):
-- `introE`. An entailment certificate P ⊑ Q, for Q without
-- ∀-instances, is a template over Δ = [P] whose root is `var vz`; its
-- evidence lands at sb (var vz) σt σe, not at σt vz (`Ex.entail`,
-- ps ⊑ bi).
--
-- Instance (`Ex`): the composition certificate for Bi (x ∘ y with
-- inverse s_y ∘ s_x, its marked clause an instance of the same template
-- along x ↦ s_y, y ↦ s_x), its interpretation at a concrete environment,
-- the inverse and the inverse of the inverse computed by refl, and the
-- same evidence moved by meta-level substitution.
--
-- Stated limitations (not hidden):
--  * the recipe (`cls`), its interpretation `cok` and the no-∀ proof
--    (`nf`) are semantic (functions of the environment), as recipes are
--    in `Evidence.agda`. Membership (`ok`) is syntactic equality of Agda
--    terms of `Tm`, but it is not decided here (no Boolean test; terms
--    contain functions σt, as); `CertSyntax.agda` has decidable hint
--    checking for its kernel. `Tmpl` and `fixE` contain Agda functions
--    and proofs, so `Evd` is not a checkable syntax;
--  * with no sb-normalisation, "the clause cell is an instance" means
--    the clause-cell term is literally `sb (root j′) σ` (in Ex:
--    ccl = sb root sw, not the normal form s_y ∘ s_x);
--  * `πv`/`πvE` are functions beside the constructors `π`/`projE`, not
--    a replacement of them: `π (fixE …) k` is still a well-formed term,
--    whose value equals `πv`'s (`πv-sound`); no reduction relation is
--    defined, and πvE's tower is not compared with projE's;
--  * `ccl` is template data, tied to the recipe `cls` only by the
--    semantic `cok`: OKY fixes which member goes with which clause-cell
--    term (so the projection term is the member's, and in D), while the
--    agreement of recipe and member stays a per-template semantic
--    assumption; `introE` sets ccl := us and cok := its okp;
--  * `πv` passes under `sub` (sb (πv e k) σ), so it iterates on its own
--    output; at `projE e k′` and `allE e i` it leaves the head π even
--    when e is a certificate (reducing those would need non-structural
--    recursion), so heads remain at marked variables, projections and
--    ∀-instances, not only at marked variables;
--  * projections at (S-conj) evidence are not in this calculus;
--  * every template needs `nf`, so closure and entailment certificates
--    for names with ∀-clauses are not expressible (Tower's `Cert` /
--    `Entail` allow ∀-components; ∀-clauses in templates remain open,
--    as in CertSyntax);
--  * members are plain evidence or a direct instance; an instance
--    buried inside other evidence is not a corecursive call;
--  * intro and entailment land at sb t σ, not at t or σt vz (no
--    identity law t [ id ] ≡ t);
--  * in the Ex model every bijection is self-inverse and all computed
--    values are comp notF notF (= idF), so the closed-value refl checks
--    (`val`, `inv-val`, …) confirm that
--    projections reduce through the corecursive instance but cannot tell
--    the inverse from the cell or catch a swapped x ↦ s_y, y ↦ s_x;
--  * as in `EvidenceMutual.agda`: untyped terms, all variables marked,
--    only marked ∃-clauses projected (now with coverage `cpos-onto`),
--    a free operation algebra as kernel, no composition laws for
--    substitutions, no sb-normalisation;
--  * cpos-onto is a new Syn field: the fixed marked positions cover all
--    semantic marked positions (needed to build intro towers).
------------------------------------------------------------------------
module CaTTExp.Schemes.EvidenceCert where

open import CaTTExp.Prelude
open import CaTTExp.Schemes.Tower using (Sig; module Generic; module Toy; _⊎_; inl; inr)

module _ (S : Sig) where
  open Sig S
  open Generic S

  record Syn : Set₁ where
    field
      Op     : Set
      Ar     : Op → Set
      ⟦op⟧   : (o : Op) → (Ar o → Cell) → Cell
      op-ext : ∀ o {f g : Ar o → Cell} → (∀ a → f a ≡ g a) → ⟦op⟧ o f ≡ ⟦op⟧ o g
      CPos      : Name → Set
      cName     : ∀ P → CPos P → Name
      cpos      : ∀ P x cs → CPos P → Marked P x cs
      cpos-name : ∀ P x cs k → mName P x cs (cpos P x cs k) ≡ cName P k
      cpos-onto : ∀ P x cs (i : Marked P x cs) → Σ (CPos P) (λ k → cpos P x cs k ≡ i)
      FI        : Name → Set
      fiName    : ∀ {P} → FI P → Name
      fiOp      : ∀ {P} → FI P → Op
      fiSem     : ∀ {P} (i : FI P) (x : Cell) → Forall P x
      fi-name   : ∀ {P} (i : FI P) x → fName P x (fiSem i x) ≡ fiName i
      fi-cell   : ∀ {P} (i : FI P) x →
                  fCell P x (fiSem i x) ≡ ⟦op⟧ (fiOp i) (λ _ → x)

  module Calculus (Y : Syn) where
    open Syn Y

    trT : ∀ {P Q x y} → P ≡ Q → x ≡ y → Tow P x → Tow Q y
    trT refl refl w = w

    Ctx : Set
    Ctx = List Name

    data Var : Ctx → Name → Set where
      vz : ∀ {Γ P} → Var (P ∷ Γ) P
      vs : ∀ {Γ P Q} → Var Γ P → Var (Q ∷ Γ) P

    -- first-order environments
    data Env : Ctx → Set where
      []  : Env []
      _∷_ : ∀ {P Γ} → Σ Cell (Tow P) → Env Γ → Env (P ∷ Γ)

    lookup : ∀ {Γ P} → Env Γ → Var Γ P → Σ Cell (Tow P)
    lookup (a ∷ ρ) vz     = a
    lookup (a ∷ ρ) (vs x) = lookup ρ x

    tab : ∀ {Δ} → (∀ {P} → Var Δ P → Σ Cell (Tow P)) → Env Δ
    tab {[]}    f = []
    tab {P ∷ Δ} f = f vz ∷ tab (λ x → f (vs x))

    lookup-tab : ∀ {Δ P} (f : ∀ {Q} → Var Δ Q → Σ Cell (Tow Q)) (x : Var Δ P) →
                 lookup (tab f) x ≡ f x
    lookup-tab f vz     = refl
    lookup-tab f (vs x) = lookup-tab (λ y → f (vs y)) x

    tab-ext : ∀ {Δ} (f g : ∀ {Q} → Var Δ Q → Σ Cell (Tow Q)) →
              (∀ {Q} (x : Var Δ Q) → f x ≡ g x) → tab f ≡ tab g
    tab-ext {[]} f g h    = refl
    tab-ext {P ∷ Δ} f g h =
      cong₂ _∷_ (h vz) (tab-ext (λ x → f (vs x)) (λ x → g (vs x)) (λ x → h (vs x)))

    -- template signatures and their elements
    TS : Set
    TS = List (Σ Ctx (λ _ → Name))

    data Elem : TS → Ctx → Name → Set where
      ez : ∀ {Φ Δ Q} → Elem ((Δ , Q) ∷ Φ) Δ Q
      es : ∀ {Φ Δ Q e} → Elem Φ Δ Q → Elem (e ∷ Φ) Δ Q

    -- semantic families (defined before the syntax)
    data MSem (Φ : TS) (Δ : Ctx) (R : Name) : Set where
      plainS : (val : Env Δ → Cell) → ((E : Env Δ) → Tow R (val E)) → MSem Φ Δ R
      instS  : ∀ {Δ′} → Elem Φ Δ′ R → (Env Δ → Env Δ′) → MSem Φ Δ R

    record SemT (Φ : TS) (Δ : Ctx) (Q : Name) : Set where
      field
        rootS : Env Δ → Cell
        clsS  : (E : Env Δ) → Clauses Q (rootS E)
        nfS   : (E : Env Δ) → NoForall Q (rootS E)
        memS  : (k : CPos Q) → MSem Φ Δ (cName Q k)
    open SemT

    data SemFam (Φ : TS) : TS → Set where
      []  : SemFam Φ []
      _∷_ : ∀ {Δ Q Ψ} → SemT Φ Δ Q → SemFam Φ Ψ → SemFam Φ ((Δ , Q) ∷ Ψ)

    lkS : ∀ {Φ Ψ Δ Q} → SemFam Φ Ψ → Elem Ψ Δ Q → SemT Φ Δ Q
    lkS (t ∷ F) ez     = t
    lkS (t ∷ F) (es j) = lkS F j

    memVal : ∀ {Φ Δ R} → SemFam Φ Φ → MSem Φ Δ R → Env Δ → Cell
    memVal SF (plainS v _) E = v E
    memVal SF (instS j f) E  = rootS (lkS SF j) (f E)

    OKS : ∀ {Φ} → SemFam Φ Φ → Set
    OKS {Φ} SF = ∀ {Δ Q} (j : Elem Φ Δ Q) (k : CPos Q) (E : Env Δ) →
                 mCell Q (rootS (lkS SF j) E) (clsS (lkS SF j) E) (cpos Q _ _ k) ≡
                 memVal SF (memS (lkS SF j) k) E

    -- the unfolding of a well-formed semantic family
    module Unfolding {Φ : TS} (SF : SemFam Φ Φ) (ok : OKS SF) where
      Rel : Name → Cell → Set
      Rel Q x = Σ (Σ Ctx (λ Δ → Elem Φ Δ Q × Env Δ))
                  (λ d → rootS (lkS SF (fst (snd d))) (snd (snd d)) ≡ x)

      trB : ∀ {P Q x y} → P ≡ Q → x ≡ y → Both Rel P x → Both Rel Q y
      trB refl refl b = b

      memBoth : ∀ {Δ R} (m : MSem Φ Δ R) (E : Env Δ) → Both Rel R (memVal SF m E)
      memBoth (plainS v w) E = inr (w E)
      memBoth (instS j f) E  = inl ((_ , j , f E) , refl)

      step : Cert Rel
      step {P} {x} ((Δ , j , E) , refl) =
        shape (clsS Tj E) comp (λ a → ⊥-elim (nfS Tj E a))
        where
          Tj = lkS SF j
          comp : (i : Marked P (rootS Tj E) (clsS Tj E)) →
                 Both Rel (mName P _ (clsS Tj E) i) (mCell P _ (clsS Tj E) i)
          comp i with cpos-onto P _ (clsS Tj E) i
          ... | k , refl =
            trB (sym (cpos-name P _ (clsS Tj E) k)) (sym (ok j k E))
                (memBoth (memS Tj k) E)

      tower : ∀ {Δ Q} (j : Elem Φ Δ Q) (E : Env Δ) → Tow Q (rootS (lkS SF j) E)
      tower j E = Unfold.unfold step ((_ , j , E) , refl)

    --------------------------------------------------------------------
    -- the syntax, with the interpretation (induction-recursion)

    data Tm   (Γ : Ctx) : Set
    data Evd  (Γ : Ctx) : Name → Tm Γ → Set
    data Tmpl (Φ : TS) : Ctx → Name → Set
    data Mem  (Φ : TS) (Δ : Ctx) : Name → Set
    data Fam  (Φ : TS) : TS → Set

    ⟦_⟧  : ∀ {Γ} → Tm Γ → Env Γ → Cell
    ⟦_⟧E : ∀ {Γ P t} → Evd Γ P t → (ρ : Env Γ) → Tow P (⟦ t ⟧ ρ)
    ⟦_⟧T : ∀ {Φ Δ Q} → Tmpl Φ Δ Q → SemT Φ Δ Q
    ⟦_⟧M : ∀ {Φ Δ R} → Mem Φ Δ R → MSem Φ Δ R
    ⟦_⟧F : ∀ {Φ Ψ} → Fam Φ Ψ → SemFam Φ Ψ
    rootOf : ∀ {Φ Δ Q} → Tmpl Φ Δ Q → Tm Δ
    lk : ∀ {Φ Ψ Δ Q} → Fam Φ Ψ → Elem Ψ Δ Q → Tmpl Φ Δ Q
    lk-root : ∀ {Φ Ψ Δ Q} (F : Fam Φ Ψ) (j : Elem Ψ Δ Q) (E : Env Δ) →
              rootS (lkS ⟦ F ⟧F j) E ≡ ⟦ rootOf (lk F j) ⟧ E
    cclOf  : ∀ {Φ Δ Q} → Tmpl Φ Δ Q → (k : CPos Q) → Tm Δ
    memOf  : ∀ {Φ Δ Q} → Tmpl Φ Δ Q → (k : CPos Q) → Mem Φ Δ (cName Q k)
    memTm  : ∀ {Φ Δ R} → Fam Φ Φ → Mem Φ Δ R → Tm Δ
    -- syntactic membership: each member's term IS the recipe's clause cell
    OKY    : ∀ {Φ} → Fam Φ Φ → Set
    cokAt  : ∀ {Φ Ψ Δ Q} (G : Fam Φ Ψ) (j : Elem Ψ Δ Q) (k : CPos Q) (E : Env Δ) →
             mCell Q (rootS (lkS ⟦ G ⟧F j) E) (clsS (lkS ⟦ G ⟧F j) E) (cpos Q _ _ k) ≡
             ⟦ cclOf (lk G j) k ⟧ E
    lk-root′ : ∀ {Φ Ψ Δ Q} (F : Fam Φ Ψ) (j : Elem Ψ Δ Q) (E : Env Δ) →
               ⟦ rootOf (lk F j) ⟧ E ≡ rootS (lkS ⟦ F ⟧F j) E
    memOK  : ∀ {Φ Δ R} (F : Fam Φ Φ) (m : Mem Φ Δ R) (u : Tm Δ) → memTm F m ≡ u →
             (E : Env Δ) → ⟦ u ⟧ E ≡ memVal ⟦ F ⟧F ⟦ m ⟧M E
    okSem  : ∀ {Φ} (F : Fam Φ Φ) → OKY F → OKS ⟦ F ⟧F
    okAt   : ∀ {Φ Ψ} (F : Fam Φ Φ) (G : Fam Φ Ψ) →
             (∀ {Δ Q} (j : Elem Ψ Δ Q) (k : CPos Q) →
                memTm F (memOf (lk G j) k) ≡ cclOf (lk G j) k) →
             ∀ {Δ Q} (j : Elem Ψ Δ Q) (k : CPos Q) (E : Env Δ) →
             mCell Q (rootS (lkS ⟦ G ⟧F j) E) (clsS (lkS ⟦ G ⟧F j) E) (cpos Q _ _ k) ≡
             memVal ⟦ F ⟧F (memS (lkS ⟦ G ⟧F j) k) E

    data Tm Γ where
      var : ∀ {P} → Var Γ P → Tm Γ
      op  : (o : Op) → (Ar o → Tm Γ) → Tm Γ
      π   : ∀ {P t} → Evd Γ P t → CPos P → Tm Γ
      sb  : ∀ {Δ} → Tm Δ → (σt : ∀ {P} → Var Δ P → Tm Γ) →
            (σe : ∀ {P} (x : Var Δ P) → Evd Γ P (σt x)) → Tm Γ

    data Evd Γ where
      mk    : ∀ {P} (x : Var Γ P) → Evd Γ P (var x)
      projE : ∀ {P t} (e : Evd Γ P t) (k : CPos P) → Evd Γ (cName P k) (π e k)
      allE  : ∀ {P t} → Evd Γ P t → (i : FI P) →
              Evd Γ (fiName i) (op (fiOp i) (λ _ → t))
      sub   : ∀ {Δ P t} (σt : ∀ {Q} → Var Δ Q → Tm Γ)
              (σe : ∀ {Q} (x : Var Δ Q) → Evd Γ Q (σt x)) →
              Evd Δ P t → Evd Γ P (sb t σt σe)
      fixE  : ∀ {Φ Δ Q} (F : Fam Φ Φ) (ok : OKY F) (j : Elem Φ Δ Q)
              (σt : ∀ {P} → Var Δ P → Tm Γ)
              (σe : ∀ {P} (x : Var Δ P) → Evd Γ P (σt x)) →
              Evd Γ Q (sb (rootOf (lk F j)) σt σe)

    data Tmpl Φ where
      tmpl : ∀ {Δ Q} (root : Tm Δ)
             (cls : (E : Env Δ) → Clauses Q (⟦ root ⟧ E))
             (nf  : (E : Env Δ) → NoForall Q (⟦ root ⟧ E))
             (ccl : (k : CPos Q) → Tm Δ)
             (cok : ∀ k E → mCell Q (⟦ root ⟧ E) (cls E) (cpos Q _ _ k) ≡ ⟦ ccl k ⟧ E)
             (mem : (k : CPos Q) → Mem Φ Δ (cName Q k)) → Tmpl Φ Δ Q

    data Mem Φ Δ where
      plain : ∀ {R u} → Evd Δ R u → Mem Φ Δ R
      inst  : ∀ {Δ′ R} (j : Elem Φ Δ′ R) (σt : ∀ {P} → Var Δ′ P → Tm Δ)
              (σe : ∀ {P} (x : Var Δ′ P) → Evd Δ P (σt x)) → Mem Φ Δ R

    data Fam Φ where
      []  : Fam Φ []
      _∷_ : ∀ {Δ Q Ψ} → Tmpl Φ Δ Q → Fam Φ Ψ → Fam Φ ((Δ , Q) ∷ Ψ)

    ⟦ var x ⟧ ρ      = fst (lookup ρ x)
    ⟦ op o as ⟧ ρ    = ⟦op⟧ o (λ a → ⟦ as a ⟧ ρ)
    ⟦ π {P} {t} e k ⟧ ρ = mCell P (⟦ t ⟧ ρ) (proj (⟦ e ⟧E ρ)) (cpos P _ _ k)
    ⟦ sb t σt σe ⟧ ρ = ⟦ t ⟧ (tab (λ x → ⟦ σt x ⟧ ρ , ⟦ σe x ⟧E ρ))

    ⟦ mk x ⟧E ρ = snd (lookup ρ x)
    ⟦ projE {P} {t} e k ⟧E ρ =
      trT (cpos-name P (⟦ t ⟧ ρ) (proj (⟦ e ⟧E ρ)) k) refl
          (projEv (⟦ e ⟧E ρ) (cpos P _ _ k))
    ⟦ allE {P} {t} e i ⟧E ρ =
      trT {y = ⟦op⟧ (fiOp i) (λ _ → ⟦ t ⟧ ρ)}
          (fi-name i (⟦ t ⟧ ρ)) (fi-cell i (⟦ t ⟧ ρ)) (all∀ (⟦ e ⟧E ρ) (fiSem i (⟦ t ⟧ ρ)))
    ⟦ sub σt σe e ⟧E ρ = ⟦ e ⟧E (tab (λ x → ⟦ σt x ⟧ ρ , ⟦ σe x ⟧E ρ))
    ⟦ fixE F ok j σt σe ⟧E ρ =
      trT refl (lk-root F j E) (Unfolding.tower ⟦ F ⟧F (okSem F ok) j E)
      where E = tab (λ x → ⟦ σt x ⟧ ρ , ⟦ σe x ⟧E ρ)

    ⟦ tmpl root cls nf _ _ mem ⟧T =
      record { rootS = λ E → ⟦ root ⟧ E ; clsS = cls ; nfS = nf
             ; memS = λ k → ⟦ mem k ⟧M }

    ⟦ plain {u = u} e ⟧M = plainS (λ E → ⟦ u ⟧ E) (λ E → ⟦ e ⟧E E)
    ⟦ inst j σt σe ⟧M    = instS j (λ E → tab (λ x → ⟦ σt x ⟧ E , ⟦ σe x ⟧E E))

    ⟦ [] ⟧F    = []
    ⟦ t ∷ F ⟧F = ⟦ t ⟧T ∷ ⟦ F ⟧F

    rootOf (tmpl root _ _ _ _ _) = root
    cclOf (tmpl _ _ _ ccl _ _) = ccl
    memOf (tmpl _ _ _ _ _ mem) = mem

    memTm F (plain {u = u} e) = u
    memTm F (inst j σt σe)    = sb (rootOf (lk F j)) σt σe

    OKY {Φ} F = ∀ {Δ Q} (j : Elem Φ Δ Q) (k : CPos Q) →
                memTm F (memOf (lk F j) k) ≡ cclOf (lk F j) k

    lk (t ∷ F) ez     = t
    lk (t ∷ F) (es j) = lk F j

    lk-root (tmpl root _ _ _ _ _ ∷ F) ez E = refl
    lk-root (t ∷ F) (es j) E                = lk-root F j E

    cokAt (tmpl _ _ _ _ cok _ ∷ G) ez k E = cok k E
    cokAt (t ∷ G) (es j) k E              = cokAt G j k E

    lk-root′ (tmpl root _ _ _ _ _ ∷ F) ez E = refl
    lk-root′ (t ∷ F) (es j) E                = lk-root′ F j E

    memOK F (plain e) u refl E      = refl
    memOK F (inst j σt σe) u refl E =
      lk-root′ F j (tab (λ x → ⟦ σt x ⟧ E , ⟦ σe x ⟧E E))

    -- the semantic membership used by the unfolding, from the syntactic
    -- one and the recipe's interpretation (cok), template by template
    okAt F (tmpl _ _ _ ccl cok mem ∷ G) okG ez k E =
      trans (cok k E) (memOK F (mem k) (ccl k) (okG ez k) E)
    okAt F (t ∷ G) okG (es j) k E = okAt F G (λ j′ k′ → okG (es j′) k′) j k E

    okSem F ok = okAt F F ok

    --------------------------------------------------------------------
    -- meta-level substitution through terms and evidence (fixE included)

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

    mk x [ σ ]E              = se σ x
    projE e k [ σ ]E         = projE (e [ σ ]E) k
    allE e i [ σ ]E          = allE (e [ σ ]E) i
    sub τt τe e [ σ ]E       = sub (λ x → τt x [ σ ]) (λ x → τe x [ σ ]E) e
    fixE F ok j τt τe [ σ ]E = fixE F ok j (λ x → τt x [ σ ]) (λ x → τe x [ σ ]E)

    envS : ∀ {Γ Δ} → Sb Γ Δ → Env Γ → Env Δ
    envS σ ρ = tab (λ x → ⟦ st σ x ⟧ ρ , ⟦ se σ x ⟧E ρ)

    projStep : ∀ {P} (k : CPos P) → Σ Cell (Tow P) → Σ Cell (Tow (cName P k))
    projStep {P} k (c , w) =
      mCell P c (proj w) (cpos P _ _ k) ,
      trT (cpos-name P c (proj w) k) refl (projEv w (cpos P _ _ k))

    allStep : ∀ {P} (i : FI P) → Σ Cell (Tow P) → Σ Cell (Tow (fiName i))
    allStep i (c , w) =
      ⟦op⟧ (fiOp i) (λ _ → c) ,
      trT {y = ⟦op⟧ (fiOp i) (λ _ → c)} (fi-name i c) (fi-cell i c) (all∀ w (fiSem i c))

    subL  : ∀ {Γ Δ} (t : Tm Δ) (σ : Sb Γ Δ) (ρ : Env Γ) →
            ⟦ t [ σ ] ⟧ ρ ≡ ⟦ t ⟧ (envS σ ρ)
    subLE : ∀ {Γ Δ P t} (e : Evd Δ P t) (σ : Sb Γ Δ) (ρ : Env Γ) →
            _,_ {B = Tow P} (⟦ t [ σ ] ⟧ ρ) (⟦ e [ σ ]E ⟧E ρ) ≡
            (⟦ t ⟧ (envS σ ρ) , ⟦ e ⟧E (envS σ ρ))

    subL (var x) σ ρ =
      cong fst (sym (lookup-tab (λ y → ⟦ st σ y ⟧ ρ , ⟦ se σ y ⟧E ρ) x))
    subL (op o as) σ ρ    = op-ext o (λ a → subL (as a) σ ρ)
    subL (π {P} e k) σ ρ  = cong (λ p → fst (projStep {P} k p)) (subLE e σ ρ)
    subL (sb t τt τe) σ ρ =
      cong ⟦ t ⟧ (tab-ext _ _ (λ x → subLE (τe x) σ ρ))

    subLE (mk x) σ ρ =
      sym (lookup-tab (λ y → ⟦ st σ y ⟧ ρ , ⟦ se σ y ⟧E ρ) x)
    subLE (projE e k) σ ρ   = cong (projStep k) (subLE e σ ρ)
    subLE (allE e i) σ ρ    = cong (allStep i) (subLE e σ ρ)
    subLE {P = P} (sub {t = t} τt τe e) σ ρ =
      cong (λ E → _,_ {B = Tow P} (⟦ t ⟧ E) (⟦ e ⟧E E))
           (tab-ext _ _ (λ x → subLE (τe x) σ ρ))
    subLE {P = Q} (fixE {Δ = Δ} F ok j τt τe) σ ρ =
      cong G (tab-ext _ _ (λ x → subLE (τe x) σ ρ))
      where
        G : Env Δ → Σ Cell (Tow Q)
        G E = ⟦ rootOf (lk F j) ⟧ E , trT refl (lk-root F j E) (Unfolding.tower ⟦ F ⟧F (okSem F ok) j E)

    --------------------------------------------------------------------
    -- (S-intro) as a one-template family with plain members (for Q
    -- without ∀-instances), at the index sb t (λ x → var x) mk

    introE : ∀ {Γ Q} (t : Tm Γ) (cls : (E : Env Γ) → Clauses Q (⟦ t ⟧ E))
             (nf : (E : Env Γ) → NoForall Q (⟦ t ⟧ E))
             (us : (k : CPos Q) → Tm Γ) (evs : (k : CPos Q) → Evd Γ (cName Q k) (us k))
             (okp : ∀ k E → mCell Q (⟦ t ⟧ E) (cls E) (cpos Q _ _ k) ≡ ⟦ us k ⟧ E) →
             Evd Γ Q (sb t (λ x → var x) mk)
    introE {Γ} {Q} t cls nf us evs okp =
      fixE Fm (λ { ez k → refl ; (es ()) _ }) ez (λ x → var x) mk
      where
        Fm : Fam ((Γ , Q) ∷ []) ((Γ , Q) ∷ [])
        Fm = tmpl t cls nf us okp (λ k → plain (evs k)) ∷ []

    --------------------------------------------------------------------
    -- (S-proj) on certificate evidence is the recipe's clause cell
    -- (spec §3.9; review of kernel-soundness §39.6, A3). `πv e k` is
    -- the projection as a definition on evidence forms: at fixE it is
    -- the template's clause-cell term at the substitution, and a head
    -- `π e k` remains only at the other (non-certificate) forms. Its
    -- evidence `πvE` is the member's evidence at the substitution: the
    -- plain evidence, or the corecursive instance fixE F ok j′ τ.

    memEv : ∀ {Φ Δ R} (F : Fam Φ Φ) → OKY F → (m : Mem Φ Δ R) → Evd Δ R (memTm F m)
    memEv F ok (plain e)      = e
    memEv F ok (inst j σt σe) = fixE F ok j σt σe

    πv : ∀ {Γ P t} → Evd Γ P t → CPos P → Tm Γ
    πv (fixE F ok j σt σe) k = sb (cclOf (lk F j) k) σt σe
    πv (sub σt σe e) k       = sb (πv e k) σt σe
    πv e k                   = π e k

    πvE : ∀ {Γ P t} (e : Evd Γ P t) (k : CPos P) → Evd Γ (cName P k) (πv e k)
    πvE (fixE F ok j σt σe) k =
      subst (λ u → Evd _ _ (sb u σt σe)) (ok j k)
            (sub σt σe (memEv F ok (memOf (lk F j) k)))
    πvE (mk x) k            = projE (mk x) k
    πvE (projE e k′) k      = projE (projE e k′) k
    πvE (allE e i) k        = projE (allE e i) k
    πvE (sub σt σe e) k     = sub σt σe (πvE e k)

    -- the definition agrees with the head's value in the model
    trT-mCell : ∀ {Q x y} (p : x ≡ y) (w : Tow Q x) (k : CPos Q) →
                mCell Q y (proj (trT refl p w)) (cpos Q y _ k) ≡ mCell Q x (proj w) (cpos Q x _ k)
    trT-mCell refl w k = refl

    πv-sound : ∀ {Γ P t} (e : Evd Γ P t) (k : CPos P) (ρ : Env Γ) →
               ⟦ πv e k ⟧ ρ ≡ ⟦ π e k ⟧ ρ
    πv-sound (fixE F ok j σt σe) k ρ =
      trans (sym (cokAt F j k E))
            (sym (trT-mCell (lk-root F j E) (Unfolding.tower ⟦ F ⟧F (okSem F ok) j E) k))
      where E = tab (λ x → ⟦ σt x ⟧ ρ , ⟦ σe x ⟧E ρ)
    πv-sound (mk x) k ρ        = refl
    πv-sound (projE e k′) k ρ  = refl
    πv-sound (allE e i) k ρ    = refl
    πv-sound (sub σt σe e) k ρ = πv-sound e k (tab (λ x → ⟦ σt x ⟧ ρ , ⟦ σe x ⟧E ρ))

------------------------------------------------------------------------
-- Instance: the composition certificate for Bi, corecursive.

module Ex where
  open Toy using (Fn; comp; idF; notF; assoc; lunit)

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

  data Op : Set where
    cst  : Fn → Op
    cmp  : Op
    lmul : Fn → Op

  Ar : Op → Set
  Ar (cst _)  = ⊥
  Ar cmp      = Bool
  Ar (lmul _) = ⊤

  ⟦op⟧ : (o : Op) → (Ar o → Fn) → Fn
  ⟦op⟧ (cst g) _   = g
  ⟦op⟧ cmp as      = comp (as false) (as true)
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

  cp-onto : ∀ P x cs (i : Mk P x cs) → Σ (CP P) (λ k → cp P x cs k ≡ i)
  cp-onto bi _ _ tt = tt , refl
  cp-onto ps _ _ ()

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
    ; cpos-onto = cp-onto
    ; FI = FIx ; fiName = λ _ → bi ; fiOp = fiO ; fiSem = fiS
    ; fi-name = λ _ _ → refl ; fi-cell = fiC }

  open Calculus sig syn

  -- inverse laws of a composite, from those of its factors
  invLaws : ∀ f g sf sg →
            (comp f sf ≡ idF) × (comp sf f ≡ idF) →
            (comp g sg ≡ idF) × (comp sg g ≡ idF) →
            (comp (comp f g) (comp sg sf) ≡ idF) × (comp (comp sg sf) (comp f g) ≡ idF)
  invLaws f g sf sg (pf , qf) (pg , qg) = l , r
    where
      l : comp (comp f g) (comp sg sf) ≡ idF
      l = trans (sym (assoc f g (comp sg sf)))
          (trans (cong (comp f) (assoc g sg sf))
          (trans (cong (λ z → comp f (comp z sf)) pg)
          (trans (cong (comp f) (lunit sf)) pf)))
      r : comp (comp sg sf) (comp f g) ≡ idF
      r = trans (sym (assoc sg sf (comp f g)))
          (trans (cong (comp sg) (assoc sf f g))
          (trans (cong (λ z → comp sg (comp z g)) qf)
          (trans (cong (comp sg) (lunit g)) qg)))

  -- the template: context Δ = [x : bi, y : bi] (x = vz, y = vs vz)
  Δ : Ctx
  Δ = bi ∷ bi ∷ []

  Φ : TS
  Φ = (Δ , bi) ∷ []

  root : Tm Δ
  root = op cmp (λ { false → var vz ; true → var (vs vz) })

  cls : (E : Env Δ) → Cl bi (⟦ root ⟧ E)
  cls ((x , wx) ∷ (y , wy) ∷ []) =
    comp (fst (proj wy)) (fst (proj wx)) ,
    invLaws x y (fst (proj wx)) (fst (proj wy)) (snd (proj wx)) (snd (proj wy))

  nf : (E : Env Δ) → NoForall bi (⟦ root ⟧ E)
  nf E ()

  -- the marked clause (the inverse s_y ∘ s_x) is the same template at
  -- x ↦ s_y, y ↦ s_x: the corecursive call
  swt : ∀ {P} → Var Δ P → Tm Δ
  swt vz      = π (mk (vs vz)) tt
  swt (vs vz) = π (mk vz) tt

  swe : ∀ {P} (x : Var Δ P) → Evd Δ P (swt x)
  swe vz      = projE (mk (vs vz)) tt
  swe (vs vz) = projE (mk vz) tt

  mem : (k : CP bi) → Mem Φ Δ bi
  mem tt = inst ez swt swe

  -- the recipe's clause-cell term: syntactically the instance root[sw]
  ccl : (k : CP bi) → Tm Δ
  ccl tt = sb root swt swe

  cok : ∀ k E → mC bi (⟦ root ⟧ E) (cls E) (cp bi (⟦ root ⟧ E) (cls E) k) ≡ ⟦ ccl k ⟧ E
  cok tt ((x , wx) ∷ (y , wy) ∷ []) = refl

  Fc : Fam Φ Φ
  Fc = tmpl root cls nf ccl cok mem ∷ []

  -- membership is syntactic equality of terms
  ok : OKY Fc
  ok ez tt = refl

  -- certified evidence over Δ itself, and its components
  evComp : Evd Δ bi (sb root (λ x → var x) mk)
  evComp = fixE Fc ok ez (λ x → var x) mk

  -- used over Γ = [x : ps], at x ↦ not ∘ x, y ↦ not ∘ x (by (S-∀))
  notB : Σ Fn BiCl
  notB = notF , notF , refl , refl

  Γ : Ctx
  Γ = ps ∷ []

  evNx : Evd Γ bi (op (lmul notF) (λ _ → var vz))
  evNx = allE (mk vz) (inst notB)

  σt : ∀ {P} → Var Δ P → Tm Γ
  σt vz      = op (lmul notF) (λ _ → var vz)
  σt (vs vz) = op (lmul notF) (λ _ → var vz)

  σe : ∀ {P} (x : Var Δ P) → Evd Γ P (σt x)
  σe vz      = evNx
  σe (vs vz) = evNx

  evNN : Evd Γ bi (sb root σt σe)
  evNN = fixE Fc ok ez σt σe

  -- the same evidence obtained by meta-level substitution of evComp
  σ : Sb Γ Δ
  σ = ⟪ σt , σe ⟫

  moved : evComp [ σ ]E ≡ fixE Fc ok ez (λ x → var x [ σ ]) (λ x → mk x [ σ ]E)
  moved = refl

  -- a concrete environment: x := id
  towBi : ∀ f → BiCl f → Tow bi f
  proj (towBi f c) = c
  projEv (towBi f (s , p , q)) _ = towBi s (f , q , p)
  all∀ (towBi f c) ()

  towPsId : Tow ps idF
  proj towPsId = tt
  projEv towPsId ()
  all∀ towPsId (g , c) = towBi g c

  ρ : Env Γ
  ρ = (idF , towPsId) ∷ []

  -- computed by refl: the certified cell, its inverse (from the
  -- certificate's clause), and the inverse of the inverse (from the
  -- corecursive instance)
  val : ⟦ sb root σt σe ⟧ ρ ≡ comp notF notF
  val = refl

  inv-val : ⟦ π evNN tt ⟧ ρ ≡ comp notF notF
  inv-val = refl

  invInv-val : ⟦ π (projE evNN tt) tt ⟧ ρ ≡ comp notF notF
  invInv-val = refl

  inv³-val : ⟦ π (projE (projE evNN tt) tt) tt ⟧ ρ ≡ comp notF notF
  inv³-val = refl

  -- the substitution lemma at fixE, on the example
  subst-sound : ⟦ π (evComp [ σ ]E) tt ⟧ ρ ≡ ⟦ π evComp tt ⟧ (envS σ ρ)
  subst-sound = cong (λ p → fst (projStep {bi} tt p)) (subLE evComp σ ρ)

  -- an entailment certificate ps ⊑ bi: a template over [ps] whose root
  -- is its variable (bi has no ∀-instances, so nf holds)
  idB : Σ Fn BiCl
  idB = idF , idF , refl , refl

  P1 : Ctx
  P1 = ps ∷ []

  Φe : TS
  Φe = (P1 , bi) ∷ []

  clsE : (E : Env P1) → Cl bi (⟦ var {P1} vz ⟧ E)
  clsE ((x , w) ∷ []) = subst BiCl (lunit x) (proj (all∀ w idB))

  cclE : (k : CP bi) → Tm P1
  cclE tt = π (allE (mk vz) (inst idB)) tt

  cokE : ∀ k E → mC bi (⟦ var {P1} vz ⟧ E) (clsE E) (cp bi (⟦ var {P1} vz ⟧ E) (clsE E) k) ≡ ⟦ cclE k ⟧ E
  cokE tt (((false , false) , w) ∷ []) = refl
  cokE tt (((false , true)  , w) ∷ []) = refl
  cokE tt (((true  , false) , w) ∷ []) = refl
  cokE tt (((true  , true)  , w) ∷ []) = refl

  memE : (k : CP bi) → Mem Φe P1 bi
  memE tt = plain (projE (allE (mk vz) (inst idB)) tt)

  Fe : Fam Φe Φe
  Fe = tmpl (var vz) clsE (λ _ ()) cclE cokE memE ∷ []

  okE : OKY Fe
  okE ez tt = refl

  entail : Evd P1 bi (sb (var vz) (λ x → var x) mk)
  entail = fixE Fe okE ez (λ x → var x) mk

  entail-val : ⟦ π entail tt ⟧ ((idF , towPsId) ∷ []) ≡ idF
  entail-val = refl

  -- (S-proj) at a certificate is the recipe's cell (A3): the inverse of
  -- the certified x ∘ y is, as a term, the instance root[sw] at σ, and
  -- its evidence is the corecursive instance itself, substituted
  πv-cert : πv evNN tt ≡ sb (sb root swt swe) σt σe
  πv-cert = refl

  πvE-cert : πvE evNN tt ≡ sub σt σe (fixE Fc ok ez swt swe)
  πvE-cert = refl

  πv-val : ⟦ πv evNN tt ⟧ ρ ≡ ⟦ π evNN tt ⟧ ρ
  πv-val = πv-sound evNN tt ρ

  -- at neutral evidence (a marked variable) the head remains
  πv-neutral : πv (mk {Γ = Δ} vz) tt ≡ π (mk vz) tt
  πv-neutral = refl

  -- πv iterates through sub: the inverse of the inverse is again the
  -- recipe's cell, one level down
  πv-iter : πv (πvE evNN tt) tt ≡ sb (sb (sb root swt swe) swt swe) σt σe
  πv-iter = refl
