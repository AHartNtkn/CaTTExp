{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- Semantic operations behind the soundness of the generic mark-scheme
-- rules (notes/mark-schemes.md §9.5, Theorem 9.5, whose induction is on
-- paper; ledger S35 (d), (f), S39).
--
-- A scheme signature over a model fixes, for each scheme name P and
-- cell x of the model, the set of tuples of clause cells with the
-- instantiated clause types (`Clauses P x`), which of those clause
-- cells are marked and with which scheme (`Marked`, `mName`, `mCell`),
-- and the instances of the ∀-clauses (`Forall`, `fName`, `fCell`).
-- These are the data of the polynomial functor F of §9.5. P-towers are
-- its final coalgebra, here a coinductive record `Tow`.
--
-- Checked here, for every signature:
--   (S-proj)  `proj`, `projEv`: clause cells and their towers;
--   (S-∀)     `all∀`: the tower at every ∀-instance;
--   (S-intro) `intro`, for a name with no ∀-instances at x, with the
--             computation laws `proj-intro`, `projEv-intro` (out ∘ intro
--             = id, one half of Lambek; the other half is not proved);
--   certificates: a coalgebra `Cert R` of the functor on R ⊔ Tow gives
--             `unfold : R P x → Tow P x`, commuting with the structure
--             maps definitionally (`unfold-proj`, `unfold-projEv`,
--             `unfold-all∀`); an entailment certificate is the case
--             R := {(Q, y) : y has a P-tower for a claimed P ⊑ Q} (`Entail`).
-- Holding by definition: (S-mark), a marked variable's tower is the
-- hypothesis itself; and (S-sub) `subst-ev`, evidence as a
-- function of the marked variables' towers precomposed with a
-- substitution, at a fixed cell; the cell-level equation
-- ⟦t[σ]⟧γ = ⟦t⟧(⟦σ⟧γ) is the unmarked kernel's substitution lemma.
-- Instance (a strict toy model, `Toy` below): the Inv scheme over the
-- monoid of endofunctions of Bool with identity higher cells. Any tower
-- gives a two-sided inverse (`inv-sound`), so the two constant functions
-- have none (`noTowCt`, `noTowCf`); the two bijections have towers
-- (`towId`, `towNot`). Closure of Inv under composition is a closure
-- certificate (`compCert`, `tow-comp`): s := s_g ∘ s_f as in recipe (c)
-- of §9.2 (stated there for RInv), but in this strict model the unit
-- cells collapse to the identity higher cell, so the certificate is
-- non-recursive (it never returns `inl`); the only corecursive
-- certificate in the toy is `stepU` for the identity cell. The toy
-- also compresses all identity higher cells into one cell `unit`.
--
-- Not checked here:
--  * that the kernel's syntax denotes such a signature (the
--    interpretation of clause types and ∀-parameter contexts in a model
--    is the unmarked kernel's soundness, assumed in §9.5);
--  * a syntax of evidence terms and derivations, and the interpretation
--    ⟦e⟧ by recursion: the induction of Theorem 9.5 itself is not
--    formalized, only the semantic operation for each of its cases;
--  * §9.2 certificates as syntax (paste templates, recipes, suspension,
--    membership) and their interpretation as a coalgebra R → F(R ⊔ Tow);
--    `Cert` is the semantic coalgebra only; (S-coh′) as a certificate
--    source is not instantiated;
--  * uniqueness of the coalgebra map (existence is what soundness uses).
------------------------------------------------------------------------
module CaTTExp.Schemes.Tower where

open import CaTTExp.Prelude

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

record Sig : Set₁ where
  field
    Name    : Set
    Cell    : Set
    Clauses : Name → Cell → Set
    Marked  : (P : Name) (x : Cell) → Clauses P x → Set
    mName   : ∀ P x cs → Marked P x cs → Name
    mCell   : ∀ P x cs → Marked P x cs → Cell
    Forall  : Name → Cell → Set
    fName   : ∀ P x → Forall P x → Name
    fCell   : ∀ P x → Forall P x → Cell

module Generic (S : Sig) where
  open Sig S

  -- The polynomial functor F of §9.5, on Name × Cell-indexed families.
  record F (X : Name → Cell → Set) (P : Name) (x : Cell) : Set where
    constructor shape
    field
      fcl : Clauses P x
      fmk : (i : Marked P x fcl) → X (mName P x fcl i) (mCell P x fcl i)
      ffa : (j : Forall P x) → X (fName P x j) (fCell P x j)

  -- P-towers: the final coalgebra.
  record Tow (P : Name) (x : Cell) : Set where
    coinductive
    field
      proj   : Clauses P x
      projEv : (i : Marked P x proj) → Tow (mName P x proj i) (mCell P x proj i)
      all∀   : (j : Forall P x) → Tow (fName P x j) (fCell P x j)
  open Tow public

  -- (S-intro): only where the name has no ∀-instances.
  NoForall : Name → Cell → Set
  NoForall P x = Forall P x → ⊥

  intro : ∀ {P x} → NoForall P x → (cs : Clauses P x) →
          ((i : Marked P x cs) → Tow (mName P x cs i) (mCell P x cs i)) → Tow P x
  proj   (intro n cs es) = cs
  projEv (intro n cs es) = es
  all∀   (intro n cs es) j = ⊥-elim (n j)

  proj-intro : ∀ {P x} (n : NoForall P x) cs es → proj (intro {P} {x} n cs es) ≡ cs
  proj-intro n cs es = refl

  projEv-intro : ∀ {P x} (n : NoForall P x) cs es i →
                 projEv (intro {P} {x} n cs es) i ≡ es i
  projEv-intro n cs es i = refl

  -- Certificates: a coalgebra of F on R ⊔ Tow, and its unfolding.
  Both : (Name → Cell → Set) → Name → Cell → Set
  Both R P x = R P x ⊎ Tow P x

  Cert : (Name → Cell → Set) → Set
  Cert R = ∀ {P x} → R P x → F (Both R) P x

  module Unfold {R : Name → Cell → Set} (step : Cert R) where
    mutual
      unfold : ∀ {P x} → R P x → Tow P x
      proj   (unfold r) = F.fcl (step r)
      projEv (unfold r) i = go (F.fmk (step r) i)
      all∀   (unfold r) j = go (F.ffa (step r) j)

      go : ∀ {P x} → Both R P x → Tow P x
      go (inl r) = unfold r
      go (inr t) = t

    unfold-proj : ∀ {P x} (r : R P x) → proj (unfold r) ≡ F.fcl (step r)
    unfold-proj r = refl

    unfold-projEv : ∀ {P x} (r : R P x) i → projEv (unfold r) i ≡ go (F.fmk (step r) i)
    unfold-projEv r i = refl

    unfold-all∀ : ∀ {P x} (r : R P x) j → all∀ (unfold r) j ≡ go (F.ffa (step r) j)
    unfold-all∀ r j = refl

  -- Entailment certificates: a family E of claimed entailments P ⊑ Q,
  -- with recipes building Q's clause shape from a generic P-tower; the
  -- marked and ∀ components may again be claimed entailments or towers.
  module Entail (E : Name → Name → Set)
                (rec : ∀ {P Q x} → E P Q → Tow P x →
                       F (Both (λ Q′ y → Σ Name (λ P′ → E P′ Q′ × Tow P′ y))) Q x) where
    R : Name → Cell → Set
    R Q y = Σ Name (λ P′ → E P′ Q × Tow P′ y)

    step : Cert R
    step (P′ , e , t) = rec e t

    entail : ∀ {P Q x} → E P Q → Tow P x → Tow Q x
    entail {P} e t = Unfold.unfold step (P , e , t)

  -- (S-sub): evidence over a context with marked variables V is a
  -- function of their towers; a substitution supplies those towers
  -- from the towers of the target context's variables.
  module Subst (V W : Set) (nmV : V → Name) (clV : V → Cell)
               (nmW : W → Name) (clW : W → Cell) where
    EnvV EnvW : Set
    EnvV = (v : V) → Tow (nmV v) (clV v)
    EnvW = (w : W) → Tow (nmW w) (clW w)

    subst-ev : ∀ {P x} → (EnvV → Tow P x) → (EnvW → EnvV) → EnvW → Tow P x
    subst-ev e σ ρ = e (σ ρ)

------------------------------------------------------------------------
-- A strict toy model: the Inv scheme over the endofunctions of Bool.
-- Cells are the 1-cells (functions, as their value tables) and one
-- identity higher cell `unit` (in this strict model all higher cells
-- are identities, so a unit cell l : s ; t → 1 exists iff the
-- composite is the identity). Inv(t) := ∃ s, s′. ∃ l : t∘s = 1 [Inv].
-- ∃ r : s′∘t = 1 [Inv]  (notes/mark-schemes.md §2).

module Toy where
  Fn : Set
  Fn = Bool × Bool                  -- (value at false, value at true)

  app : Fn → Bool → Bool
  app (p , q) false = p
  app (p , q) true  = q

  comp : Fn → Fn → Fn               -- comp f g = f ∘ g
  comp f g = app f (app g false) , app f (app g true)

  idF notF ctF : Fn
  idF  = false , true
  notF = true , false
  ctF  = true , true

  assoc : ∀ a b c → comp a (comp b c) ≡ comp (comp a b) c
  assoc a b (false , false) = refl
  assoc a b (false , true)  = refl
  assoc a b (true  , false) = refl
  assoc a b (true  , true)  = refl

  lunit : ∀ x → comp idF x ≡ x
  lunit (false , false) = refl
  lunit (false , true)  = refl
  lunit (true  , false) = refl
  lunit (true  , true)  = refl

  runit : ∀ x → comp x idF ≡ x
  runit x = refl

  data Nm : Set where inv : Nm
  data TCell : Set where
    base : Fn → TCell
    unit : TCell

  InvCl : Fn → Set
  InvCl f = Σ Fn (λ s → Σ Fn (λ s′ → (comp f s ≡ idF) × (comp s′ f ≡ idF)))

  Cl : Nm → TCell → Set
  Cl inv (base f) = InvCl f
  Cl inv unit     = ⊤

  data Two : Set where lU rU : Two

  sig : Sig
  sig = record
    { Name = Nm ; Cell = TCell ; Clauses = Cl
    ; Marked = λ _ _ _ → Two ; mName = λ _ _ _ _ → inv ; mCell = λ _ _ _ _ → unit
    ; Forall = λ _ _ → ⊥ ; fName = λ _ _ () ; fCell = λ _ _ () }

  open Generic sig

  -- The identity higher cell carries Inv, by a one-point certificate.
  private
    RU : Nm → TCell → Set
    RU inv c = c ≡ unit

    stepU : Cert RU
    stepU {inv} refl = shape tt (λ _ → inl refl) (λ ())

  towUnit : Tow inv unit
  towUnit = Unfold.unfold stepU refl

  -- (S-intro) from a two-sided inverse.
  towOf : ∀ f (c : InvCl f) → Tow inv (base f)
  towOf f c = intro (λ ()) c (λ _ → towUnit)

  towId  : Tow inv (base idF)
  towId  = towOf idF (idF , idF , refl , refl)
  towNot : Tow inv (base notF)
  towNot = towOf notF (notF , notF , refl , refl)

  -- (S-proj) is sound: a tower gives a two-sided inverse.
  inv-sound : ∀ f → Tow inv (base f) → InvCl f
  inv-sound f t = proj t

  -- So a constant function carries no Inv tower.
  noTowCt : Tow inv (base ctF) → ⊥
  noTowCt t with inv-sound ctF t
  ... | s , s′ , p , q with s′
  ...   | (false , false) = absurd q
    where absurd : (false , false) ≡ idF → ⊥
          absurd ()
  ...   | (false , true)  = absurd q
    where absurd : (true , true) ≡ idF → ⊥
          absurd ()
  ...   | (true , false)  = absurd q
    where absurd : (false , false) ≡ idF → ⊥
          absurd ()
  ...   | (true , true)   = absurd q
    where absurd : (true , true) ≡ idF → ⊥
          absurd ()

  cfF : Fn
  cfF = false , false

  noTowCf : Tow inv (base cfF) → ⊥
  noTowCf t with inv-sound cfF t
  ... | s , s′ , p , q with s′
  ...   | (false , false) = absurd q
    where absurd : (false , false) ≡ idF → ⊥
          absurd ()
  ...   | (false , true)  = absurd q
    where absurd : (false , false) ≡ idF → ⊥
          absurd ()
  ...   | (true , false)  = absurd q
    where absurd : (true , true) ≡ idF → ⊥
          absurd ()
  ...   | (true , true)   = absurd q
    where absurd : (true , true) ≡ idF → ⊥
          absurd ()

  -- Closure under composition as a closure certificate (§9.2, recipe (c)):
  -- the instances are composites of two Inv cells; s := s_g ∘ s_f,
  -- s′ := s′_g ∘ s′_f, and the unit cells are the identity higher cell.
  compInv : ∀ f g → InvCl f → InvCl g → InvCl (comp f g)
  compInv f g (sf , sf′ , pf , qf) (sg , sg′ , pg , qg) =
    comp sg sf , comp sg′ sf′ , l , r
    where
      l : comp (comp f g) (comp sg sf) ≡ idF
      l = trans (sym (assoc f g (comp sg sf)))
          (trans (cong (comp f) (assoc g sg sf))
          (trans (cong (λ z → comp f (comp z sf)) pg)
          (trans (cong (comp f) (lunit sf)) pf)))
      r : comp (comp sg′ sf′) (comp f g) ≡ idF
      r = trans (sym (assoc sg′ sf′ (comp f g)))
          (trans (cong (comp sg′) (assoc sf′ f g))
          (trans (cong (λ z → comp sg′ (comp z g)) qf)
          (trans (cong (comp sg′) (lunit g)) qg)))

  RC : Nm → TCell → Set
  RC inv (base h) = Σ Fn (λ f → Σ Fn (λ g → (comp f g ≡ h) × (Tow inv (base f) × Tow inv (base g))))
  RC inv unit     = ⊥

  compCert : Cert RC
  compCert {inv} {base h} (f , g , refl , tf , tg) =
    shape (compInv f g (proj tf) (proj tg)) (λ _ → inr towUnit) (λ ())
  compCert {inv} {unit} ()

  tow-comp : ∀ f g → Tow inv (base f) → Tow inv (base g) → Tow inv (base (comp f g))
  tow-comp f g tf tg = Unfold.unfold compCert (f , g , refl , tf , tg)

  -- The certificate's tower has the recipe's clause cells.
  tow-comp-proj : ∀ f g tf tg →
                  proj (tow-comp f g tf tg) ≡ compInv f g (proj tf) (proj tg)
  tow-comp-proj f g tf tg = refl

  -- Example: not ∘ not carries Inv, by the certificate, with inverse
  -- not ∘ not.
  notnot : fst (proj (tow-comp notF notF towNot towNot)) ≡ comp notF notF
  notnot = refl
