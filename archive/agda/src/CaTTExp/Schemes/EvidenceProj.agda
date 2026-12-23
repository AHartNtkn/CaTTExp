{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- (S-proj) on derived evidence and (S-∀), for the evidence calculus of
-- `Schemes/Evidence.agda` (ledger S35; notes/mark-schemes.md §9.5,
-- Theorem 9.5 items 2 and 3).
--
-- On paper, (S-proj) gives a projection term πₖ(t; e) for each ∃-clause
-- of P and any evidence e (here: for each MARKED ∃-clause, see below), and (S-∀) instantiates a ∀-clause of P at t
-- along syntactic instance data. `Evidence.agda` has (S-proj) only on
-- basic evidence, because the abstract kernel's terms cannot name a
-- clause cell of a derived tower. Here the terms are extended by the
-- projections themselves:
--
--   ETm Γ  ::= tm t  (a kernel term)  |  π e k  (projection of evidence)
--
-- mutually with evidence `Evd Γ P u` for u : ETm Γ. ⟦_⟧x and ⟦_⟧E are
-- defined by mutual recursion (⟦_⟧x on ETm), and the type of ⟦_⟧E is the soundness
-- statement for the extended fragment:
--   base, introE, cert, sub   as in `Evidence.agda` (on kernel terms);
--   projE e k                 (S-proj): evidence for π e k, for ANY e;
--   allE e i                  (S-∀): evidence for the instance term.
--
-- Scheme-side syntax that the kernel must supply (record `SchemeSyn`):
--   * a fixed family CPos P of marked positions of each name, present at
--     every cell and clause datum, with their names (`cpos`,
--     `cpos-name`): schemes are declared with a fixed clause list. This
--     is a restriction on the signature (a Sig whose marked positions
--     vary with the cell must leave them out of CPos), and coverage of
--     all marked positions is not required;
--   * ∀-instance data FI Γ P t for kernel terms t, with the instance
--     term, its name, its semantic instance and the cell agreement.
--
-- Instances: over CertSyntax's Bi toy, the inverse of x ∘ y as a term
-- π evComp tt, with its value computed by refl, its evidence, and a
-- second projection (the inverse of the inverse) computed by refl;
-- over a new two-name toy `ForallToy` (a ∀-scheme "g ∘ f is Bi for every
-- strictly invertible g"), (S-∀) from a marked variable, followed by
-- (S-proj) on that derived evidence, with a concrete environment whose
-- towers are built corecursively, and the computed value.
--
-- Stated limitations (not hidden):
--  * only MARKED ∃-clause cells can be projected: Tower's `Sig` gives no
--    cells for unmarked clauses (`Clauses` is opaque), so for Inv the
--    unmarked s, s′ (DES's t⁻ˡ, t⁻ʳ) are not terms here, λ_t, ρ_t are;
--  * ETm has two levels: π e k is never a subterm of a kernel term (no
--    x ∘ π e k), and only `projE` concludes evidence at a π-term;
--    introE, cert, sub and allE conclude at kernel terms tm t;
--  * `sub` and `introE`/`cert` act on evidence indexed by kernel terms
--    (tm t); substitution into projection terms π e k is not defined,
--    because the kernel's substitution does not know ETm;
--  * (S-∀) instances are kernel-supplied for kernel terms t only, so a
--    ∀-clause of a projected cell π e k cannot be instantiated;
--  * recipes for introE mark only kernel terms, so a recipe cannot use
--    a projection term as a clause cell;
--  * FI's semantic fields are kernel-supplied and trusted, as recipes
--    are in `Evidence.agda`;
--  * every other limitation of `Evidence.agda` remains (entailment
--    certificates and (S-coh′) as evidence sources, substitutions whose
--    marked images need derived evidence, `cert`'s syntactic equality,
--    trusted recipes and NoFA, the abstract kernel not instantiated);
--  * ForallToy is not §3.9's Ps: its ∀-clause ranges over closed
--    constants with a semantic invertibility proof (so its FI data is
--    semantic, not syntactic); semantically "ps" there means f is
--    invertible. It exercises the rule shapes only.
--  `π-sound`, `π-introE` are definitional computation laws, not results.
------------------------------------------------------------------------
module CaTTExp.Schemes.EvidenceProj where

open import CaTTExp.Prelude
open import CaTTExp.Schemes.Tower using (Sig; module Generic; module Toy)
open import CaTTExp.Schemes.CertSyntax

module _ (S : Sig) (K : Kernel S) where
  open Sig S
  open Generic S
  open Kernel K
  open Certificates S K

  -- scheme syntax: positions of marked ∃-clauses, and ∀-instance data
  record SchemeSyn : Set₁ where
    field
      CPos      : Name → Set
      cName     : ∀ P → CPos P → Name
      cpos      : ∀ P x cs → CPos P → Marked P x cs
      cpos-name : ∀ P x cs k → mName P x cs (cpos P x cs k) ≡ cName P k
      FI        : (Γ : Ctx) (P : Name) → Tm Γ → Set
      fiName    : ∀ {Γ P t} → FI Γ P t → Name
      fiTm      : ∀ {Γ P t} → FI Γ P t → Tm Γ
      fiSem     : ∀ {Γ P t} (i : FI Γ P t) (ρ : Env Γ) → Forall P (⟦ t ⟧ ρ)
      fi-name   : ∀ {Γ P t} (i : FI Γ P t) ρ → fName P (⟦ t ⟧ ρ) (fiSem i ρ) ≡ fiName i
      fi-cell   : ∀ {Γ P t} (i : FI Γ P t) ρ → fCell P (⟦ t ⟧ ρ) (fiSem i ρ) ≡ ⟦ fiTm i ⟧ ρ

  -- the same no-∀ flag as in `Evidence.agda`
  record NoFA : Set₁ where
    field
      RNoFA       : ∀ {P Γ t} → Recipe P Γ t → Set
      rNoFA-sound : ∀ {P Γ t} {c : Recipe P Γ t} → RNoFA c →
                    (ρ : Env Γ) → NoForall P (⟦ t ⟧ ρ)

  module Calculus (SS : SchemeSyn) (NF : NoFA) (Certs : Set) (certOf : Certs → Certificate) where
    open SchemeSyn SS
    open NoFA NF

    data ETm (Γ : Ctx) : Set
    data Evd (Γ : Ctx) : Name → ETm Γ → Set

    data ETm Γ where
      tm : Tm Γ → ETm Γ
      π  : ∀ {P u} → Evd Γ P u → CPos P → ETm Γ

    data Evd Γ where
      base   : ∀ {P t} → Ev Γ P t → Evd Γ P (tm t)
      introE : ∀ {P t} (c : Recipe P Γ t) → RNoFA c →
               ((k : MPos c) → Evd Γ (rName c k) (tm (rTm c k))) → Evd Γ P (tm t)
      cert   : ∀ {P t} (a : Certs) (j : Certificate.Ix (certOf a))
               (σ : Sub Γ (ctx (Certificate.tpl (certOf a) j))) →
               name (Certificate.tpl (certOf a) j) ≡ P →
               root (Certificate.tpl (certOf a) j) [ σ ] ≡ t → Evd Γ P (tm t)
      sub    : ∀ {Δ P t} (σ : Sub Γ Δ) → Evd Δ P (tm t) → Evd Γ P (tm (t [ σ ]))
      projE  : ∀ {P u} (e : Evd Γ P u) (k : CPos P) → Evd Γ (cName P k) (π e k)
      allE   : ∀ {P t} → Evd Γ P (tm t) → (i : FI Γ P t) → Evd Γ (fiName i) (tm (fiTm i))

    trT : ∀ {P Q x y} → P ≡ Q → x ≡ y → Tow P x → Tow Q y
    trT refl refl w = w

    ⟦_⟧x : ∀ {Γ} → ETm Γ → Env Γ → Cell
    ⟦_⟧E : ∀ {Γ P u} → Evd Γ P u → (ρ : Env Γ) → Tow P (⟦ u ⟧x ρ)

    ⟦ tm t ⟧x ρ = ⟦ t ⟧ ρ
    ⟦ π {P} {u} e k ⟧x ρ = mCell P (⟦ u ⟧x ρ) (proj (⟦ e ⟧E ρ)) (cpos P _ _ k)

    ⟦ base e ⟧E ρ = ⟦ e ⟧e ρ
    ⟦ introE c nf es ⟧E ρ =
      intro (rNoFA-sound nf ρ) (⟦ c ⟧r ρ)
            (λ i → trT (sym (rIx-name c ρ i)) (sym (rIx-cell c ρ i))
                       (⟦ es (rIx c ρ i) ⟧E ρ))
    ⟦ cert a j σ eN eT ⟧E ρ =
      trT eN (trans (sym (sub-sound (root (tpl j)) σ ρ)) (cong (λ w → ⟦ w ⟧ ρ) eT))
          (instance-tower j (⟦ σ ⟧ₛ ρ))
      where open Certificate (certOf a)
            open Interpret (certOf a)
    ⟦ sub {t = t} σ e ⟧E ρ = trT refl (sym (sub-sound t σ ρ)) (⟦ e ⟧E (⟦ σ ⟧ₛ ρ))
    ⟦ projE {P} {u} e k ⟧E ρ =
      trT (cpos-name P (⟦ u ⟧x ρ) (proj (⟦ e ⟧E ρ)) k) refl
          (projEv (⟦ e ⟧E ρ) (cpos P _ _ k))
    ⟦ allE {P} {t} e i ⟧E ρ =
      trT (fi-name i ρ) (fi-cell i ρ) (all∀ (⟦ e ⟧E ρ) (fiSem i ρ))

    -- computation laws: a projection term denotes the clause cell of the
    -- interpreted tower, and on intro evidence the recipe's clause cell
    π-sound : ∀ {Γ P u} (e : Evd Γ P u) k ρ →
              ⟦ π e k ⟧x ρ ≡ mCell P (⟦ u ⟧x ρ) (proj (⟦ e ⟧E ρ)) (cpos P _ _ k)
    π-sound e k ρ = refl

    π-introE : ∀ {Γ P t} (c : Recipe P Γ t) nf es k ρ →
               ⟦ π (introE {Γ} {P} {t} c nf es) k ⟧x ρ ≡
               mCell P (⟦ t ⟧ ρ) (⟦ c ⟧r ρ) (cpos P _ _ k)
    π-introE c nf es k ρ = refl

------------------------------------------------------------------------
-- Instance 1: (S-proj) on derived evidence over CertSyntax's Bi toy.

module ExBi where
  open BiToy
  open Toy using (comp)
  open Generic sig
  open Certificates sig kernel
  open Check eqNm eqNm-sound eqT eqT-sound

  ss : SchemeSyn sig kernel
  ss = record
    { CPos = λ _ → ⊤ ; cName = λ _ _ → bi
    ; cpos = λ _ _ _ _ → tt ; cpos-name = λ _ _ _ _ → refl
    ; FI = λ _ _ _ → ⊥ ; fiName = λ () ; fiTm = λ () ; fiSem = λ ()
    ; fi-name = λ () ; fi-cell = λ () }

  nf : NoFA sig kernel
  nf = record { RNoFA = λ _ → ⊤ ; rNoFA-sound = λ _ _ () }

  open Calculus sig kernel ss nf ⊤ (λ _ → hints-sound hinted)

  -- x ∘ y carries Bi (intro, clause discharged by the certificate)
  evComp : Evd 2 bi (tm (x ∘ₜ y))
  evComp = introE compRecipe tt (λ _ → cert tt tt swapInv refl refl)

  -- (S-proj) on this derived evidence: the inverse as a term ...
  invT : ETm 2
  invT = π evComp tt

  -- ... with its Bi evidence, and a second projection
  evInv : Evd 2 bi invT
  evInv = projE evComp tt

  invInvT : ETm 2
  invInvT = π evInv tt

  -- values, computed: the inverse of x ∘ y is s_y ∘ s_x, and the
  -- inverse of that (the certificate's recipe along swapInv) is
  -- s(s_x) ∘ s(s_y)
  inv-val : ∀ ρ → ⟦ invT ⟧x ρ ≡ comp (⟦ sy ⟧t ρ) (⟦ sx ⟧t ρ)
  inv-val ρ = refl

  invInv-val : ∀ ρ → ⟦ invInvT ⟧x ρ ≡
               comp (⟦ ev (s (s (v fz))) ⟧t ρ) (⟦ ev (s (s (v (fs fz)))) ⟧t ρ)
  invInv-val ρ = refl

------------------------------------------------------------------------
-- Instance 2: (S-∀) and then (S-proj) over a two-name toy with a
-- ∀-clause: f carries Ps iff g ∘ f carries Bi for every strictly
-- invertible g (a ∀-clause over closed instances), and Ps has no
-- ∃-clauses.

module ForallToy where
  open Toy using (Fn; comp; idF)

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

  data Fin : Nat → Set where
    fz : ∀ {n} → Fin (suc n)
    fs : ∀ {n} → Fin n → Fin (suc n)

  -- terms: variables (all marked Ps), closed constants, composition
  data Tm (n : Nat) : Set where
    var  : Fin n → Tm n
    cst  : Fn → Tm n
    _∘ₜ_ : Tm n → Tm n → Tm n

  Env : Nat → Set
  Env n = Σ (Fin n → Fn) (λ val → (i : Fin n) → Tow ps (val i))

  ⟦_⟧t : ∀ {n} → Tm n → Env n → Fn
  ⟦ var i ⟧t (val , _) = val i
  ⟦ cst g ⟧t ρ = g
  ⟦ a ∘ₜ b ⟧t ρ = comp (⟦ a ⟧t ρ) (⟦ b ⟧t ρ)

  -- basic evidence: a variable carries Ps
  Ev : (n : Nat) → Nm → Tm n → Set
  Ev n bi t = ⊥
  Ev n ps t = Σ (Fin n) (λ i → var i ≡ t)

  ⟦_⟧ev : ∀ {n P t} → Ev n P t → (ρ : Env n) → Tow P (⟦ t ⟧t ρ)
  ⟦_⟧ev {P = bi} () ρ
  ⟦_⟧ev {P = ps} (i , refl) (val , tw) = tw i

  -- substitutions: renamings
  Sub : Nat → Nat → Set
  Sub m n = Fin n → Fin m

  _[_]t : ∀ {m n} → Tm n → Sub m n → Tm m
  var i [ σ ]t    = var (σ i)
  cst g [ σ ]t    = cst g
  (a ∘ₜ b) [ σ ]t = (a [ σ ]t) ∘ₜ (b [ σ ]t)

  ⟦_⟧s : ∀ {m n} → Sub m n → Env m → Env n
  ⟦ σ ⟧s (val , tw) = (λ i → val (σ i)) , (λ i → tw (σ i))

  t-sound : ∀ {m n} (t : Tm n) (σ : Sub m n) ρ → ⟦ t [ σ ]t ⟧t ρ ≡ ⟦ t ⟧t (⟦ σ ⟧s ρ)
  t-sound (var i) σ ρ  = refl
  t-sound (cst g) σ ρ  = refl
  t-sound (a ∘ₜ b) σ ρ = cong₂ comp (t-sound a σ ρ) (t-sound b σ ρ)

  -- no recipes (this toy exercises only (S-∀) and (S-proj))
  kernel : Kernel sig
  kernel = record
    { Ctx = Nat ; Tm = Tm ; Env = Env ; ⟦_⟧ = ⟦_⟧t
    ; Ev = Ev ; ⟦_⟧e = ⟦_⟧ev
    ; Sub = Sub ; _[_] = _[_]t ; ⟦_⟧ₛ = ⟦_⟧s ; sub-sound = t-sound
    ; Recipe = λ _ _ _ → ⊥ ; ⟦_⟧r = λ ()
    ; MPos = λ () ; rName = λ () ; rTm = λ ()
    ; rIx = λ () ; rIx-name = λ () ; rIx-cell = λ () }

  open Certificates sig kernel

  -- ∀-instance data for Ps at t: a closed strictly invertible g; the
  -- instance term is cst g ∘ t
  data FIps (n : Nat) : Nm → Tm n → Set where
    inst : ∀ {t} → Σ Fn BiCl → FIps n ps t

  fiTm′ : ∀ {n P t} → FIps n P t → Tm n
  fiTm′ {t = t} (inst (g , _)) = cst g ∘ₜ t

  fiSem′ : ∀ {n P t} (i : FIps n P t) (ρ : Env n) → FA P (⟦ t ⟧t ρ)
  fiSem′ (inst i) ρ = i

  fi-cell′ : ∀ {n P t} (i : FIps n P t) ρ → fC P (⟦ t ⟧t ρ) (fiSem′ i ρ) ≡ ⟦ fiTm′ i ⟧t ρ
  fi-cell′ (inst (g , _)) ρ = refl

  ss : SchemeSyn sig kernel
  ss = record
    { CPos = λ P → Mk P idF (dummy P) ; cName = λ _ _ → bi
    ; cpos = λ P x cs k → posOf P x cs k ; cpos-name = λ _ _ _ _ → refl
    ; FI = FIps ; fiName = λ _ → bi ; fiTm = fiTm′ ; fiSem = fiSem′
    ; fi-name = λ _ _ → refl ; fi-cell = fi-cell′ }
    where
      dummy : ∀ P → Cl P idF
      dummy bi = idF , refl , refl
      dummy ps = tt
      posOf : ∀ P x cs → Mk P idF (dummy P) → Mk P x cs
      posOf bi x cs k = tt
      posOf ps x cs ()

  nf : NoFA sig kernel
  nf = record { RNoFA = λ () ; rNoFA-sound = λ {_} {_} {_} {c} _ _ → ⊥-elim c }

  open Calculus sig kernel ss nf ⊥ (λ ())

  notB : Σ Fn BiCl
  notB = Toy.notF , Toy.notF , refl , refl

  x : Tm 1
  x = var fz

  -- (S-∀): x carries Ps, so not ∘ x carries Bi ...
  evAll : Evd 1 bi (tm (cst Toy.notF ∘ₜ x))
  evAll = allE (base (fz , refl)) (inst notB)

  -- ... and (S-proj) on that derived evidence: its inverse as a term
  invAll : ETm 1
  invAll = π evAll tt

  evInvAll : Evd 1 bi invAll
  evInvAll = projE evAll tt

  -- the value is the inverse carried by the variable's Ps-tower at the
  -- instance not
  invAll-val : ∀ val tw →
    ⟦ invAll ⟧x (val , tw) ≡ fst (proj (all∀ (tw fz) notB))
  invAll-val val tw = refl

  -- the example is not vacuous: Bi towers from strict inverses
  -- (corecursively, the inverse of the inverse), a ps tower on idF, and
  -- a concrete environment at which the projected inverse computes
  towBi : ∀ f → BiCl f → Tow bi f
  proj (towBi f c) = c
  projEv (towBi f (s , p , q)) _ = towBi s (f , q , p)
  all∀ (towBi f c) ()

  towPsId : Tow ps idF
  proj towPsId = tt
  projEv towPsId ()
  all∀ towPsId (g , c) = towBi g c

  ρ1 : Env 1
  ρ1 = (λ _ → idF) , (λ _ → towPsId)

  -- the inverse of not ∘ id is not
  invAll-ρ1 : ⟦ invAll ⟧x ρ1 ≡ Toy.notF
  invAll-ρ1 = refl
