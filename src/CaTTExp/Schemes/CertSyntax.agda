{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- Closure certificates as syntax (notes/mark-schemes.md §9.2; ledger
-- S35 (f)), and their interpretation as a coalgebra of the tower
-- functor of `Schemes/Tower.agda`.
--
-- A kernel (`Kernel`) supplies, abstractly, the syntax and its
-- semantics that a certificate is written in:
--   * contexts, terms, environments (interpretations of a context,
--     which carry the towers of its marked variables) and ⟦_⟧;
--   * basic evidence `Ev Γ P t`, the (S-mark)/(S-proj) fragment (a
--     marked variable, a projection of a basic evidence term), with
--     its tower ⟦e⟧e ρ read off the environment;
--   * substitutions with their action on terms and on environments and
--     the substitution lemma ⟦t[σ]⟧ρ = ⟦t⟧(⟦σ⟧ₛ ρ); whether these
--     include suspension is up to the kernel;
--   * recipes `Recipe P Γ t` (terms filling P's ∃-clauses at t), with
--     their interpretation as clause data, and syntactic marked
--     positions (name and clause-cell term) covering the semantic ones.
--
-- A certificate (`Certificate`) is a family of templates (name, generic
-- context, root term, recipe) and, for each marked position of each
-- template's recipe, a membership witness (`Mem`): either basic
-- evidence (a generic P-cell or a generic P-cell's own clause cell, at
-- any depth), or a substitution instance root j [σ] of a template j
-- (syntactic equality of terms and names). Templates have no
-- ∀-instances (`noFA`), as for (S-intro).
--
-- Proved here, for every kernel and certificate:
--   (I)  the instances {⟦root j⟧ρ : j, ρ} form a postfixed family:
--        `step : Cert R` (R from Tower's `Generic`), so `certified`
--        gives a tower on every instance (`instance-tower`), whose
--        clause data is the recipe's, definitionally (`certified-proj`);
--        a marked component whose witness is `inst j σ` is `unfold` on
--        the instance (j, ⟦σ⟧ₛ ρ), up to the transports along
--        `rIx-name`/`rIx-cell` (no general lemma; in the toy the
--        transports are refl and it holds by refl, `comp-inv-tower`);
--   (II) membership is decidable given hints: from Boolean equality
--        tests on names and terms (with soundness), each `inst` hint
--        (a template and a substitution) is checked by `checkHint`
--        (a basic hint carries its evidence, whose well-typedness is the
--        kernel's `Ev` type, not a Boolean test); a passing check yields the membership witness
--        (`hint-sound`), and a fully checked family (`Hinted`) yields a
--        certificate (`hints-sound`).
-- Instance (`BiToy` below): the scheme Bi(t) := ∃ s : t⁻ [Bi]. t∘s = 1,
-- s∘t = 1 (the inverse is itself marked Bi) over the endofunctions of
-- Bool, with a syntax of renamings, projections and composition.
-- Closure of Bi under composition is a one-template certificate whose
-- marked clause s := s_g ∘ s_f is again an instance of the template
-- (along the substitution x ↦ s_g, y ↦ s_f), so the certificate is
-- genuinely corecursive, unlike Tower's `compCert`; the membership is
-- checked by `checkHint` (`cert-ok`), and the tower's marked component
-- is definitionally the certificate's tower on (s_g, s_f)
-- (`comp-inv-tower`).
--
-- Not checked here:
--  * that a concrete CaTT-style kernel (Gray/L syntax) is an instance
--    of `Kernel`: the semantic fields (⟦_⟧, the substitution lemma, the
--    interpretation of recipes as clause data) are the unmarked
--    kernel's soundness, assumed as in §9.5; the toy instance proves
--    ⟦_⟧ and the substitution lemma for its small syntax, but its
--    recipes store their unit laws as semantic proofs;
--  * that `Ev` is only the (S-mark)/(S-proj) fragment: it is a trusted
--    field (a kernel taking Ev Γ P t := ∀ ρ → Tow P (⟦t⟧ρ) would make
--    certificates pointless); in the toy it is exactly that fragment;
--  * recipe checking (§9.2's "recipes are type-checked"): recipes are
--    the kernel's `Recipe` type, interpreted by `⟦_⟧r`; only membership
--    checking is formalized;
--  * finiteness of the template family (§9.2 asks for a finite 𝒮):
--    `Ix` is any set; decidability of a whole certificate needs it
--    finite and enumerable, which is not formalized;
--  * membership of unmarked clause cells (§9.2 says "each clause
--    cell"; only the marked ones need a tower, as in §9.5), and generic
--    unmarked cells and coherences in templates, which are left to the
--    kernel (the toy has neither: all its variables are marked);
--  * finding σ (matching a clause-cell term against template roots):
--    hints supply σ, only the check is formalized;
--  * substitution images that need certificate evidence (nested
--    certificates in σ): a substitution's marked images carry basic
--    evidence only, and nesting is handled by enlarging the template
--    family;
--  * ∀-clauses in templates, coherence-case members (S-coh′) and
--    suspension as a member case (it is covered only if the kernel's
--    substitutions include it; the toy's do not);
--  * the RInv instance of §9.2 in a non-strict model.
------------------------------------------------------------------------
module CaTTExp.Schemes.CertSyntax where

open import CaTTExp.Prelude
open import CaTTExp.Schemes.Tower using (Sig; module Generic; _⊎_; inl; inr)

module _ (S : Sig) where
  open Sig S
  open Generic S

  record Kernel : Set₁ where
    field
      Ctx  : Set
      Tm   : Ctx → Set
      Env  : Ctx → Set
      ⟦_⟧  : ∀ {Γ} → Tm Γ → Env Γ → Cell
      -- basic evidence: (S-mark) and (S-proj) only
      Ev   : (Γ : Ctx) → Name → Tm Γ → Set
      ⟦_⟧e : ∀ {Γ P t} → Ev Γ P t → (ρ : Env Γ) → Tow P (⟦ t ⟧ ρ)
      -- substitutions (Sub Γ Δ: from Δ-terms to Γ-terms)
      Sub      : Ctx → Ctx → Set
      _[_]     : ∀ {Γ Δ} → Tm Δ → Sub Γ Δ → Tm Γ
      ⟦_⟧ₛ     : ∀ {Γ Δ} → Sub Γ Δ → Env Γ → Env Δ
      sub-sound : ∀ {Γ Δ} (t : Tm Δ) (σ : Sub Γ Δ) (ρ : Env Γ) →
                  ⟦ t [ σ ] ⟧ ρ ≡ ⟦ t ⟧ (⟦ σ ⟧ₛ ρ)
      -- recipes and their marked positions
      Recipe : Name → (Γ : Ctx) → Tm Γ → Set
      ⟦_⟧r   : ∀ {P Γ t} → Recipe P Γ t → (ρ : Env Γ) → Clauses P (⟦ t ⟧ ρ)
      MPos   : ∀ {P Γ t} → Recipe P Γ t → Set
      rName  : ∀ {P Γ t} (c : Recipe P Γ t) → MPos c → Name
      rTm    : ∀ {P Γ t} (c : Recipe P Γ t) → MPos c → Tm Γ
      rIx    : ∀ {P Γ t} (c : Recipe P Γ t) (ρ : Env Γ) →
               Marked P (⟦ t ⟧ ρ) (⟦ c ⟧r ρ) → MPos c
      rIx-name : ∀ {P Γ t} (c : Recipe P Γ t) ρ i →
                 mName P (⟦ t ⟧ ρ) (⟦ c ⟧r ρ) i ≡ rName c (rIx c ρ i)
      rIx-cell : ∀ {P Γ t} (c : Recipe P Γ t) ρ i →
                 mCell P (⟦ t ⟧ ρ) (⟦ c ⟧r ρ) i ≡ ⟦ rTm c (rIx c ρ i) ⟧ ρ

  module Certificates (K : Kernel) where
    open Kernel K

    record Template : Set where
      field
        name   : Name
        ctx    : Ctx
        root   : Tm ctx
        recipe : Recipe name ctx root
    open Template public

    -- membership of a clause-cell term n, t over Γ in the family
    data Mem {I : Set} (tpl : I → Template) (Γ : Ctx) (n : Name) (t : Tm Γ) : Set where
      basic : Ev Γ n t → Mem tpl Γ n t
      inst  : (j : I) (σ : Sub Γ (ctx (tpl j))) →
              name (tpl j) ≡ n → root (tpl j) [ σ ] ≡ t → Mem tpl Γ n t

    record Certificate : Set₁ where
      field
        Ix   : Set
        tpl  : Ix → Template
        mem  : ∀ j (k : MPos (recipe (tpl j))) →
               Mem tpl (ctx (tpl j)) (rName (recipe (tpl j)) k) (rTm (recipe (tpl j)) k)
        noFA : ∀ j (ρ : Env (ctx (tpl j))) → NoForall (name (tpl j)) (⟦ root (tpl j) ⟧ ρ)

    module Interpret (C : Certificate) where
      open Certificate C

      -- the instances of the family
      R : Name → Cell → Set
      R P x = Σ Ix (λ j → Σ (Env (ctx (tpl j)))
                (λ ρ → (name (tpl j) ≡ P) × (⟦ root (tpl j) ⟧ ρ ≡ x)))

      trB : ∀ {P Q x y} → P ≡ Q → x ≡ y → Both R P x → Both R Q y
      trB refl refl b = b

      memB : ∀ {Γ n t} → Mem tpl Γ n t → (ρ : Env Γ) → Both R n (⟦ t ⟧ ρ)
      memB (basic e) ρ = inr (⟦ e ⟧e ρ)
      memB {t = t} (inst j σ eN eT) ρ =
        inl (j , ⟦ σ ⟧ₛ ρ , eN ,
             trans (sym (sub-sound (root (tpl j)) σ ρ)) (cong (λ u → ⟦ u ⟧ ρ) eT))

      -- (I): the family is postfixed
      step : Cert R
      step (j , ρ , refl , refl) =
        shape (⟦ recipe (tpl j) ⟧r ρ)
              (λ i → trB (sym (rIx-name c ρ i)) (sym (rIx-cell c ρ i))
                         (memB (mem j (rIx c ρ i)) ρ))
              (λ f → ⊥-elim (noFA j ρ f))
        where c = recipe (tpl j)

      certified : ∀ {P x} → R P x → Tow P x
      certified = Unfold.unfold step

      -- every instance of a template carries a tower
      instance-tower : ∀ j (ρ : Env (ctx (tpl j))) →
                       Tow (name (tpl j)) (⟦ root (tpl j) ⟧ ρ)
      instance-tower j ρ = certified (j , ρ , refl , refl)

      certified-proj : ∀ j ρ → proj (instance-tower j ρ) ≡ ⟦ recipe (tpl j) ⟧r ρ
      certified-proj j ρ = refl

    -- (II): checking membership from hints is decidable
    data Hint {I : Set} (tpl : I → Template) (Γ : Ctx) (n : Name) (t : Tm Γ) : Set where
      hBasic : Ev Γ n t → Hint tpl Γ n t
      hInst  : (j : I) → Sub Γ (ctx (tpl j)) → Hint tpl Γ n t

    module Check (eqName : Name → Name → Bool)
                 (eqName-sound : ∀ a b → T (eqName a b) → a ≡ b)
                 (eqTm : ∀ {Γ} → Tm Γ → Tm Γ → Bool)
                 (eqTm-sound : ∀ {Γ} (a b : Tm Γ) → T (eqTm a b) → a ≡ b) where

      checkHint : ∀ {I tpl Γ n t} → Hint {I} tpl Γ n t → Bool
      checkHint (hBasic e) = true
      checkHint {tpl = tpl} {n = n} {t} (hInst j σ) =
        eqName (name (tpl j)) n ∧ eqTm (root (tpl j) [ σ ]) t

      hint-sound : ∀ {I tpl Γ n t} (h : Hint {I} tpl Γ n t) → T (checkHint h) →
                   Mem tpl Γ n t
      hint-sound (hBasic e) _ = basic e
      hint-sound {tpl = tpl} {n = n} {t} (hInst j σ) ok =
        inst j σ (eqName-sound _ _ (∧-fst ok))
                 (eqTm-sound _ _ (∧-snd {eqName (name (tpl j)) n} ok))

      -- a family of templates with one hint per marked position, all
      -- checked, gives a certificate
      record Hinted : Set₁ where
        field
          Ix    : Set
          tpl   : Ix → Template
          hint  : ∀ j (k : MPos (recipe (tpl j))) →
                  Hint tpl (ctx (tpl j)) (rName (recipe (tpl j)) k) (rTm (recipe (tpl j)) k)
          ok    : ∀ j k → T (checkHint (hint j k))
          noFA  : ∀ j (ρ : Env (ctx (tpl j))) → NoForall (name (tpl j)) (⟦ root (tpl j) ⟧ ρ)

      hints-sound : Hinted → Certificate
      hints-sound H = record
        { Ix = Ix ; tpl = tpl ; mem = λ j k → hint-sound (hint j k) (ok j k) ; noFA = noFA }
        where open Hinted H

------------------------------------------------------------------------
-- A toy instance with a corecursive certificate.

module BiToy where
  open import CaTTExp.Schemes.Tower using (module Toy)
  open Toy using (Fn; comp; idF; notF; assoc; lunit)

  data Nm : Set where bi : Nm

  BiCl : Fn → Set
  BiCl f = Σ Fn (λ s → (comp f s ≡ idF) × (comp s f ≡ idF))

  sig : Sig
  sig = record
    { Name = Nm ; Cell = Fn ; Clauses = λ _ → BiCl
    ; Marked = λ _ _ _ → ⊤ ; mName = λ _ _ _ _ → bi ; mCell = λ _ _ cs _ → fst cs
    ; Forall = λ _ _ → ⊥ ; fName = λ _ _ () ; fCell = λ _ _ () }

  open Generic sig

  data Fin : Nat → Set where
    fz : ∀ {n} → Fin (suc n)
    fs : ∀ {n} → Fin n → Fin (suc n)

  -- basic evidence terms: a marked variable, or the inverse of one
  data BE (n : Nat) : Set where
    v : Fin n → BE n
    s : BE n → BE n

  -- terms: the cell carried by basic evidence, composition, identity
  data Tm (n : Nat) : Set where
    ev   : BE n → Tm n
    _∘ₜ_ : Tm n → Tm n → Tm n
    idₜ  : Tm n

  -- environments: values of the (all marked) variables, with towers
  Env : Nat → Set
  Env n = Σ (Fin n → Fn) (λ val → (i : Fin n) → Tow bi (val i))

  ⟦_⟧be : ∀ {n} → BE n → Env n → Σ Fn (λ f → Tow bi f)
  ⟦ v i ⟧be (val , tw) = val i , tw i
  ⟦ s e ⟧be ρ = fst (proj (snd (⟦ e ⟧be ρ))) , projEv (snd (⟦ e ⟧be ρ)) tt

  ⟦_⟧t : ∀ {n} → Tm n → Env n → Fn
  ⟦ ev e ⟧t ρ   = fst (⟦ e ⟧be ρ)
  ⟦ a ∘ₜ b ⟧t ρ = comp (⟦ a ⟧t ρ) (⟦ b ⟧t ρ)
  ⟦ idₜ ⟧t ρ    = idF

  Ev : (n : Nat) → Nm → Tm n → Set
  Ev n bi t = Σ (BE n) (λ e → ev e ≡ t)

  ⟦_⟧ev : ∀ {n P t} → Ev n P t → (ρ : Env n) → Tow P (⟦ t ⟧t ρ)
  ⟦_⟧ev {P = bi} (e , refl) ρ = snd (⟦ e ⟧be ρ)

  -- substitutions: every variable goes to basic evidence
  Sub : Nat → Nat → Set
  Sub m n = Fin n → BE m

  _[_]be : ∀ {m n} → BE n → Sub m n → BE m
  v i [ σ ]be = σ i
  s e [ σ ]be = s (e [ σ ]be)

  _[_]t : ∀ {m n} → Tm n → Sub m n → Tm m
  ev e [ σ ]t     = ev (e [ σ ]be)
  (a ∘ₜ b) [ σ ]t = (a [ σ ]t) ∘ₜ (b [ σ ]t)
  idₜ [ σ ]t      = idₜ

  ⟦_⟧s : ∀ {m n} → Sub m n → Env m → Env n
  ⟦ σ ⟧s ρ = (λ i → fst (⟦ σ i ⟧be ρ)) , (λ i → snd (⟦ σ i ⟧be ρ))

  be-sound : ∀ {m n} (e : BE n) (σ : Sub m n) ρ →
             ⟦ e [ σ ]be ⟧be ρ ≡ ⟦ e ⟧be (⟦ σ ⟧s ρ)
  be-sound (v i) σ ρ = refl
  be-sound (s e) σ ρ =
    cong (λ p → fst (proj (snd p)) , projEv (snd p) tt) (be-sound e σ ρ)

  t-sound : ∀ {m n} (t : Tm n) (σ : Sub m n) ρ → ⟦ t [ σ ]t ⟧t ρ ≡ ⟦ t ⟧t (⟦ σ ⟧s ρ)
  t-sound (ev e) σ ρ   = cong fst (be-sound e σ ρ)
  t-sound (a ∘ₜ b) σ ρ = cong₂ comp (t-sound a σ ρ) (t-sound b σ ρ)
  t-sound idₜ σ ρ      = refl

  -- a recipe: an inverse term, with the two unit laws at every
  -- environment (in this strict model the unit cells are equations)
  Recipe : Nm → (n : Nat) → Tm n → Set
  Recipe bi n t = Σ (Tm n) (λ sT → ∀ ρ → (comp (⟦ t ⟧t ρ) (⟦ sT ⟧t ρ) ≡ idF) ×
                                         (comp (⟦ sT ⟧t ρ) (⟦ t ⟧t ρ) ≡ idF))

  ⟦_⟧rc : ∀ {P n t} → Recipe P n t → (ρ : Env n) → BiCl (⟦ t ⟧t ρ)
  ⟦_⟧rc {bi} (sT , laws) ρ = ⟦ sT ⟧t ρ , laws ρ

  rTm′ : ∀ {P n t} → Recipe P n t → ⊤ → Tm n
  rTm′ {bi} (sT , _) _ = sT

  rIx-cell′ : ∀ {P n t} (c : Recipe P n t) ρ (i : ⊤) →
              fst (⟦ c ⟧rc ρ) ≡ ⟦ rTm′ c tt ⟧t ρ
  rIx-cell′ {bi} (sT , _) ρ i = refl

  kernel : Kernel sig
  kernel = record
    { Ctx = Nat ; Tm = Tm ; Env = Env ; ⟦_⟧ = ⟦_⟧t
    ; Ev = Ev ; ⟦_⟧e = ⟦_⟧ev
    ; Sub = Sub ; _[_] = _[_]t ; ⟦_⟧ₛ = ⟦_⟧s ; sub-sound = t-sound
    ; Recipe = Recipe ; ⟦_⟧r = ⟦_⟧rc
    ; MPos = λ _ → ⊤ ; rName = λ _ _ → bi ; rTm = rTm′
    ; rIx = λ _ _ _ → tt ; rIx-name = λ _ _ _ → refl ; rIx-cell = rIx-cell′ }

  open Certificates sig kernel

  -- decidable equality of terms (Boolean, with soundness)
  eqFin : ∀ {n} → Fin n → Fin n → Bool
  eqFin fz fz = true
  eqFin (fs i) (fs j) = eqFin i j
  eqFin _ _ = false

  eqFin-sound : ∀ {n} (i j : Fin n) → T (eqFin i j) → i ≡ j
  eqFin-sound fz fz _ = refl
  eqFin-sound (fs i) (fs j) p = cong fs (eqFin-sound i j p)
  eqFin-sound fz (fs j) ()
  eqFin-sound (fs i) fz ()

  eqBE : ∀ {n} → BE n → BE n → Bool
  eqBE (v i) (v j) = eqFin i j
  eqBE (s a) (s b) = eqBE a b
  eqBE _ _ = false

  eqBE-sound : ∀ {n} (a b : BE n) → T (eqBE a b) → a ≡ b
  eqBE-sound (v i) (v j) p = cong v (eqFin-sound i j p)
  eqBE-sound (s a) (s b) p = cong s (eqBE-sound a b p)
  eqBE-sound (v i) (s b) ()
  eqBE-sound (s a) (v j) ()

  eqT : ∀ {n} → Tm n → Tm n → Bool
  eqT (ev a) (ev b) = eqBE a b
  eqT (a ∘ₜ b) (c ∘ₜ d) = eqT a c ∧ eqT b d
  eqT idₜ idₜ = true
  eqT _ _ = false

  eqT-sound : ∀ {n} (a b : Tm n) → T (eqT a b) → a ≡ b
  eqT-sound (ev a) (ev b) p = cong ev (eqBE-sound a b p)
  eqT-sound (a ∘ₜ b) (c ∘ₜ d) p =
    cong₂ _∘ₜ_ (eqT-sound a c (∧-fst p)) (eqT-sound b d (∧-snd {eqT a c} p))
  eqT-sound idₜ idₜ _ = refl
  eqT-sound (ev a) (c ∘ₜ d) ()
  eqT-sound (ev a) idₜ ()
  eqT-sound (a ∘ₜ b) (ev c) ()
  eqT-sound (a ∘ₜ b) idₜ ()
  eqT-sound idₜ (ev c) ()
  eqT-sound idₜ (c ∘ₜ d) ()

  eqNm : Nm → Nm → Bool
  eqNm bi bi = true

  eqNm-sound : ∀ a b → T (eqNm a b) → a ≡ b
  eqNm-sound bi bi _ = refl

  open Check eqNm eqNm-sound eqT eqT-sound

  -- the composition template: generic context x, y (both marked Bi),
  -- root x ∘ y, recipe s := s_y ∘ s_x
  x y : Tm 2
  x = ev (v fz)
  y = ev (v (fs fz))

  sx sy : Tm 2
  sx = ev (s (v fz))
  sy = ev (s (v (fs fz)))

  BiCl′ : Fn → Fn → Set
  BiCl′ f sf = (comp f sf ≡ idF) × (comp sf f ≡ idF)

  invLaws : ∀ f g sf sg → BiCl′ f sf → BiCl′ g sg →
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

  compRecipe : Recipe bi 2 (x ∘ₜ y)
  compRecipe = (sy ∘ₜ sx) , λ ρ →
    let tx = snd (⟦ v fz ⟧be ρ) ; ty = snd (⟦ v (fs fz) ⟧be ρ) in
    invLaws (⟦ x ⟧t ρ) (⟦ y ⟧t ρ) (⟦ sx ⟧t ρ) (⟦ sy ⟧t ρ)
            (snd (proj tx)) (snd (proj ty))

  compT : Template
  compT = record { name = bi ; ctx = 2 ; root = x ∘ₜ y ; recipe = compRecipe }

  -- the marked clause s_y ∘ s_x is the template's root along
  -- x ↦ s_y, y ↦ s_x
  swapInv : Sub 2 2
  swapInv fz      = s (v (fs fz))
  swapInv (fs fz) = s (v fz)

  hinted : Hinted
  hinted = record
    { Ix = ⊤ ; tpl = λ _ → compT
    ; hint = λ _ _ → hInst tt swapInv
    ; ok = λ _ _ → tt                    -- `checkHint` evaluates to true
    ; noFA = λ _ _ () }

  cert-ok : T (checkHint {tpl = λ (_ : ⊤) → compT} {n = bi} {t = sy ∘ₜ sx} (hInst tt swapInv))
  cert-ok = tt

  open Interpret (hints-sound hinted)

  env2 : ∀ f g → Tow bi f → Tow bi g → Env 2
  env2 f g tf tg = (λ { fz → f ; (fs fz) → g }) , (λ { fz → tf ; (fs fz) → tg })

  tow-comp : ∀ f g → Tow bi f → Tow bi g → Tow bi (comp f g)
  tow-comp f g tf tg = instance-tower tt (env2 f g tf tg)

  -- the tower's inverse is s_g ∘ s_f ...
  comp-inv : ∀ f g tf tg →
             fst (proj (tow-comp f g tf tg)) ≡ comp (fst (proj tg)) (fst (proj tf))
  comp-inv f g tf tg = refl

  -- ... and its marked component is again the certificate's tower, on
  -- (s_g, s_f): the certificate corecurses
  comp-inv-tower : ∀ f g tf tg →
    projEv (tow-comp f g tf tg) tt ≡
    instance-tower tt (⟦ swapInv ⟧s (env2 f g tf tg))
  comp-inv-tower f g tf tg = refl

  -- Bi towers on the two bijections (one-point corecursive certificates
  -- in Tower's style), and a composite
  private
    RN : Nm → Fn → Set
    RN bi f = (f ≡ idF) ⊎ (f ≡ notF)

    stepN : Cert RN
    stepN {bi} (inl refl) = shape (idF , refl , refl) (λ _ → inl (inl refl)) (λ ())
    stepN {bi} (inr refl) = shape (notF , refl , refl) (λ _ → inl (inr refl)) (λ ())

  towId  : Tow bi idF
  towNot : Tow bi notF
  towId  = Unfold.unfold stepN (inl refl)
  towNot = Unfold.unfold stepN (inr refl)

  notnot : fst (proj (tow-comp notF notF towNot towNot)) ≡ comp notF notF
  notnot = refl
