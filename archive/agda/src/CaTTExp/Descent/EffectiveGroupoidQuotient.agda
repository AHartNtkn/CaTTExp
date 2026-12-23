------------------------------------------------------------------------
-- Ledger S64(a-agda): Lemma EX-G (effective groupoid quotients of
-- set-actions, notes/universe-classifiers.md §1.3 step 3), 1-truncated.
--
-- Setting.  G is a group whose carrier is an Agda Set, acting on the
-- right on a Set P.  A *quotient candidate* is a groupoid Q (objects,
-- hom-sets, composition, identities, inverses, laws up to ≡) with a
-- cocone over the action: q : P → Ob Q and generator arrows
-- l p g : q p → q (p·g), with l p 1 = id and l p g ; l (p·g) h =
-- l p (gh).  This is the 1-truncated reading of a cocone under the
-- diagram Γ_G[P] of the note (BG's presentation context with the action
-- as diagram).
--
-- The hypothesis `SetDescent` is stated for families of sets over Q
-- (functors Q → Set).  Q plays the role of ‖colim_{Γ_G}[P]‖₁, not of
-- the colimit S itself, so the hypothesis packages several kernel rules:
--   * desc-obj = DESC₀ at μ = all on S, plus Lemma G0 (every family over
--     a groupoid is cocartesian), plus DESC-tr (n = 0) to move the glued
--     set-family from S down to ‖S‖₁: descent data on P (a family X
--     over P with a unital, associative transport along the action)
--     glue to a family over Q whose restriction along (q, l) is
--     isomorphic to the data;
--   * desc-map = DESC₁ (k = 0) on S plus DESC-tr's action on maps: a map
--     between the restrictions of two families over Q that commutes with
--     transport along every generator l p g extends to a natural
--     transformation over Q with the given components on the objects
--     q p.  DESC₂ (uniqueness of the extension) is not used, and no
--     essential-surjectivity hypothesis on q is made.
--
-- How much the hypothesis does.  SetDescent is morally equivalent to
-- "the cocone functor P//G → Q is an equivalence of groupoids": it
-- carries over along equivalences (not checked), and the action groupoid satisfies it
-- (`action-groupoid-descent`, the strict case q = id).  `ex-g` proves
-- the fully-faithful half from it.  So, as in EncodeDecode.agda's Part
-- A, the hypothesis does most of the work: what is checked is that the
-- note's encode–decode reduction is correct (encode by transport in the
-- glued family, decode by generators, the two inverse), with exactly
-- the rule content listed above, not that EX-G is hard.  The converse
-- direction (an equivalence gives SetDescent) is not proved here except
-- in the strict case.
--
-- Checked:
--   * `ex-g`: under SetDescent, Hom_Q(q p, q p′) ≅ {g ∈ G | p·g ≡ p′},
--     with decode the generator arrow, d (g, a) = l p g transported
--     along a (stated as a conjunct).  Encode = transport of the unit
--     along the glued family (desc-obj); enc ∘ dec = id by the
--     compatibility of the glued family with the action; dec ∘ enc = id
--     by extending decode to a natural transformation into the
--     representable Hom_Q(q p, –) (desc-map) and naturality along an
--     arbitrary α at the unit.  DJ is not used (DJOneTruncated is not
--     imported): this is where the note invokes "DJ over a groupoid
--     base", and here desc-map (DESC₁) plus naturality does that job.
--   * `free⇒thin`: for a free action, parallel arrows between objects
--     q p, q p′ are equal (a global, untruncated analogue of the
--     monomorphism claim in §1.3 step 4).
--   * `transitive⇒connected` (split, untruncated transitivity): a cocone fact, not a consequence of
--     EX-G (it needs no SetDescent): a transitive action connects any
--     two objects q p, q p′.
--   * `action-groupoid-descent`: the hypothesis is satisfiable: the
--     action groupoid P//G with q = id satisfies SetDescent.
--   * `chaotic-no-descent`: the hypothesis is not automatic: the
--     chaotic (indiscrete) groupoid on ⊤, with its unique cocone for the
--     trivial action of ℤ/2, fails it.
--
-- Not checked here:
--   * DESC₀, DESC₁, Lemma G0 and DESC-tr themselves: they are absorbed
--     into the hypothesis, which is stated at Q rather than at
--     colim_{Γ_G}[P];
--   * EX-G is stated without a base I (I = ⊤); the note's P → I with a
--     fibrewise action is not modelled;
--   * only set-valued families (functors Q → Set) are covered, not
--     arbitrary cocartesian fibrations;
--   * the note glues one family over P × colim_{Γ_G}[P], parametrised by
--     p; here p is fixed (harmless, P being a set);
--   * that a quotient candidate exists in general, i.e. the colimit
--     ‖colim_{Γ_G}[P]‖₁ built by BREP;
--   * Theorem A itself (classification by BAut(F)), steps 4–7; step 4's
--     statements over a base I (fibrewise action, mere transitivity,
--     surjectivity of P → Q) are not checked, only the global analogues
--     above;
--   * higher h-levels (S64(a′)): everything here is 1-truncated, and
--     every Agda Set is a set under K.
------------------------------------------------------------------------
module CaTTExp.Descent.EffectiveGroupoidQuotient where

open import CaTTExp.Prelude

------------------------------------------------------------------------
-- Equality toolkit (K is available: the library is not --without-K).

UIP : ∀ {a} {A : Set a} {x y : A} (r s : x ≡ y) → r ≡ s
UIP refl refl = refl

subst-irr : ∀ {a p} {A : Set a} (X : A → Set p) {x y : A}
            (r s : x ≡ y) (u : X x) → subst X r u ≡ subst X s u
subst-irr X r s u = cong (λ z → subst X z u) (UIP r s)

-- Elements of a fibre {g | f g ≡ y}: equal as soon as the g's are.
Σ≡ : ∀ {A B : Set} {f : A → B} {y : B} {g g′ : A}
     {a : f g ≡ y} {b : f g′ ≡ y} → g ≡ g′ →
     _≡_ {A = Σ A (λ h → f h ≡ y)} (g , a) (g′ , b)
Σ≡ {a = a} {b = b} refl = cong (λ z → (_ , z)) (UIP a b)

------------------------------------------------------------------------
-- Groups and right actions.

record Group : Set₁ where
  field
    G     : Set
    _·_   : G → G → G
    one   : G
    inv   : G → G
    assoc : ∀ a b c → (a · b) · c ≡ a · (b · c)
    lunit : ∀ a → one · a ≡ a
    runit : ∀ a → a · one ≡ a
    linv  : ∀ a → inv a · a ≡ one
    rinv  : ∀ a → a · inv a ≡ one

record Action (𝔾 : Group) (P : Set) : Set where
  open Group 𝔾
  field
    act   : P → G → P
    act-1 : ∀ p → act p one ≡ p
    act-· : ∀ p g h → act (act p g) h ≡ act p (g · h)

------------------------------------------------------------------------
-- Groupoids and families of sets over them.

record Groupoid : Set₁ where
  infixr 9 _⨾_
  field
    Ob    : Set
    Hom   : Ob → Ob → Set
    id    : ∀ {a} → Hom a a
    _⨾_   : ∀ {a b c} → Hom a b → Hom b c → Hom a c
    inv   : ∀ {a b} → Hom a b → Hom b a
    ⨾-id  : ∀ {a b} (f : Hom a b) → f ⨾ id ≡ f
    id-⨾  : ∀ {a b} (f : Hom a b) → id ⨾ f ≡ f
    ⨾-⨾   : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d) →
            (f ⨾ g) ⨾ h ≡ f ⨾ (g ⨾ h)
    inv-l : ∀ {a b} (f : Hom a b) → inv f ⨾ f ≡ id
    inv-r : ∀ {a b} (f : Hom a b) → f ⨾ inv f ≡ id

module _ (Q : Groupoid) where
  open Groupoid Q

  record Fam : Set₁ where
    field
      F₀   : Ob → Set
      F₁   : ∀ {a b} → Hom a b → F₀ a → F₀ b
      F-id : ∀ {a} (x : F₀ a) → F₁ id x ≡ x
      F-⨾  : ∀ {a b c} (f : Hom a b) (g : Hom b c) (x : F₀ a) →
             F₁ (f ⨾ g) x ≡ F₁ g (F₁ f x)

  record NatT (F H : Fam) : Set where
    open Fam
    field
      η   : ∀ a → F₀ F a → F₀ H a
      nat : ∀ {a b} (f : Hom a b) (x : F₀ F a) →
            η b (F₁ F f x) ≡ F₁ H f (η a x)

  -- The representable family Hom_Q(a, –).
  Rep : Ob → Fam
  Rep a = record
    { F₀ = Hom a ; F₁ = λ f h → h ⨾ f
    ; F-id = ⨾-id ; F-⨾ = λ f g h → sym (⨾-⨾ h f g) }

------------------------------------------------------------------------
-- Quotient candidates and the descent hypothesis.

module Quotient (𝔾 : Group) {P : Set} (𝔸 : Action 𝔾 P) where
  open Group 𝔾 renaming (inv to ginv)
  open Action 𝔸

  -- A cocone over the action in a groupoid.
  record Cocone (Q : Groupoid) : Set where
    open Groupoid Q
    field
      q   : P → Ob
      l   : ∀ p g → Hom (q p) (q (act p g))
      l-1 : ∀ p → subst (λ y → Hom (q p) (q y)) (act-1 p) (l p one) ≡ id
      l-· : ∀ p g h → l p g ⨾ l (act p g) h ≡
            subst (λ y → Hom (q p) (q y)) (sym (act-· p g h)) (l p (g · h))

  -- Descent data on P for the action: a family of sets with transport.
  record DescData : Set₁ where
    field
      X   : P → Set
      t   : ∀ p g → X p → X (act p g)
      t-1 : ∀ p (x : X p) → subst X (act-1 p) (t p one x) ≡ x
      t-· : ∀ p g h (x : X p) →
            t (act p g) h (t p g x) ≡ subst X (sym (act-· p g h)) (t p (g · h) x)

  module _ {Q : Groupoid} (c : Cocone Q) where
    open Groupoid Q
    open Cocone c
    open Fam

    -- DESC₀ (+ G0, DESC-tr) and DESC₁ (k = 0), 1-truncated.
    record SetDescent : Set₁ where
      field
        desc-obj : (D : DescData) → let open DescData D in
          Σ (Fam Q) λ F →
          Σ (∀ p → X p → F₀ F (q p)) λ φ →
          Σ (∀ p → F₀ F (q p) → X p) λ φ⁻ →
            (∀ p x → φ⁻ p (φ p x) ≡ x) ×
            (∀ p y → φ p (φ⁻ p y) ≡ y) ×
            (∀ p g x → F₁ F (l p g) (φ p x) ≡ φ (act p g) (t p g x))
        desc-map : (F H : Fam Q) (ψ : ∀ p → F₀ F (q p) → F₀ H (q p)) →
          (∀ p g x → ψ (act p g) (F₁ F (l p g) x) ≡ F₁ H (l p g) (ψ p x)) →
          Σ (NatT Q F H) λ D → ∀ p x → NatT.η D (q p) x ≡ ψ p x

    --------------------------------------------------------------------
    -- Lemma EX-G.

    -- The action graph out of p.
    Orb : P → P → Set
    Orb p p′ = Σ G λ g → act p g ≡ p′

    module EX-G (sd : SetDescent) (p : P) where
      open SetDescent sd

      HomTo : P → Set
      HomTo y = Hom (q p) (q y)

      tOrb : ∀ p′ h → Orb p p′ → Orb p (act p′ h)
      tOrb p′ h (g , a) =
        (g · h) , trans (sym (act-· p g h)) (cong (λ z → act z h) a)

      subst-Orb : ∀ {y y′} (r : y ≡ y′) (g : G) (a : act p g ≡ y) →
                  subst (Orb p) r (g , a) ≡ (g , trans a r)
      subst-Orb refl g a = cong (λ z → (g , z)) (UIP _ _)

      tOrb-1 : ∀ p′ (x : Orb p p′) → subst (Orb p) (act-1 p′) (tOrb p′ one x) ≡ x
      tOrb-1 p′ (g , a) =
        trans (subst-Orb (act-1 p′) (g · one) _) (Σ≡ (runit g))

      tOrb-· : ∀ p′ g′ h (x : Orb p p′) →
               tOrb (act p′ g′) h (tOrb p′ g′ x) ≡
               subst (Orb p) (sym (act-· p′ g′ h)) (tOrb p′ (g′ · h) x)
      tOrb-· p′ g′ h (g , a) =
        trans (Σ≡ (assoc g g′ h))
              (sym (subst-Orb (sym (act-· p′ g′ h)) (g · (g′ · h)) _))

      -- Descent data p′ ↦ {g | p·g = p′}, transport by right multiplication.
      Dp : DescData
      Dp = record { X = Orb p ; t = tOrb ; t-1 = tOrb-1 ; t-· = tOrb-· }

      -- Step 1 (DESC₀): glue Dp to a family over Q.
      glued = desc-obj Dp
      F  = fst glued
      φ  = fst (snd glued)
      φ⁻ = fst (snd (snd glued))
      φ⁻φ = fst (snd (snd (snd glued)))
      φφ⁻ = fst (snd (snd (snd (snd glued))))
      φ-l = snd (snd (snd (snd (snd glued))))

      unit : Orb p p
      unit = one , act-1 p

      -- Encode: transport the unit along the glued family.
      enc : ∀ {p′} → HomTo p′ → Orb p p′
      enc {p′} α = φ⁻ p′ (F₁ F α (φ p unit))

      -- Decode: the generator arrow.
      dec : ∀ {p′} → Orb p p′ → HomTo p′
      dec (g , a) = subst HomTo a (l p g)

      enc-dec : ∀ {p′} (x : Orb p p′) → enc (dec x) ≡ x
      enc-dec (g , refl) =
        trans (cong (φ⁻ (act p g)) (φ-l p g unit))
        (trans (φ⁻φ (act p g) (tOrb p g unit))
               (Σ≡ (lunit g)))

      -- Decode extended over Q (DESC₁, k = 0), into Hom_Q(q p, –).
      ψ : ∀ p′ → F₀ F (q p′) → F₀ (Rep Q (q p)) (q p′)
      ψ p′ y = dec (φ⁻ p′ y)

      dec-t : ∀ {p′} h (x : Orb p p′) → dec (tOrb p′ h x) ≡ dec x ⨾ l p′ h
      dec-t {p′} h (g , refl) =
        trans (subst-irr HomTo _ (sym (act-· p g h)) (l p (g · h)))
              (sym (l-· p g h))

      ψ-compat : ∀ p′ h y →
        ψ (act p′ h) (F₁ F (l p′ h) y) ≡ F₁ (Rep Q (q p)) (l p′ h) (ψ p′ y)
      ψ-compat p′ h y =
        trans (cong (λ z → dec (φ⁻ (act p′ h) (F₁ F (l p′ h) z))) (sym (φφ⁻ p′ y)))
        (trans (cong (λ z → dec (φ⁻ (act p′ h) z)) (φ-l p′ h (φ⁻ p′ y)))
        (trans (cong dec (φ⁻φ (act p′ h) (tOrb p′ h (φ⁻ p′ y))))
               (dec-t h (φ⁻ p′ y))))

      Dext = desc-map F (Rep Q (q p)) ψ ψ-compat
      Dn = fst Dext
      Dn-restr = snd Dext

      dec-unit : dec unit ≡ id
      dec-unit = l-1 p

      dec-enc : ∀ {p′} (α : HomTo p′) → dec (enc α) ≡ α
      dec-enc {p′} α =
        trans (sym (Dn-restr p′ (F₁ F α (φ p unit))))
        (trans (NatT.nat Dn α (φ p unit))
        (trans (cong (λ z → z ⨾ α) (Dn-restr p (φ p unit)))
        (trans (cong (λ z → dec z ⨾ α) (φ⁻φ p unit))
        (trans (cong (λ z → z ⨾ α) dec-unit)
               (id-⨾ α)))))

    -- Lemma EX-G: Hom_Q(q p, q p′) ≅ {g | p·g = p′}.
    ex-g : SetDescent → ∀ p p′ →
           Σ (Hom (q p) (q p′) → Orb p p′) λ e →
           Σ (Orb p p′ → Hom (q p) (q p′)) λ d →
           (∀ x → e (d x) ≡ x) × (∀ α → d (e α) ≡ α) ×
           (∀ g (a : act p g ≡ p′) →
              d (g , a) ≡ subst (λ y → Hom (q p) (q y)) a (l p g))
    ex-g sd p p′ = enc , dec , enc-dec , dec-enc , (λ g a → refl)
      where open EX-G sd p

    -- Consequences used in §1.3 step 4.
    free⇒thin : SetDescent →
      (∀ p g h → act p g ≡ act p h → g ≡ h) →
      ∀ p p′ (α β : Hom (q p) (q p′)) → α ≡ β
    free⇒thin sd free p p′ α β =
      trans (sym (dec-enc α))
      (trans (cong dec (Σ≡′ (enc α) (enc β)))
             (dec-enc β))
      where
      open EX-G sd p
      Σ≡′ : (x y : Orb p p′) → x ≡ y
      Σ≡′ (g , a) (h , b) = Σ≡ (free p g h (trans a (sym b)))

    transitive⇒connected :
      (∀ p p′ → Orb p p′) → ∀ p p′ → Hom (q p) (q p′)
    transitive⇒connected tr p p′ =
      subst (λ y → Hom (q p) (q y)) (snd (tr p p′)) (l p (fst (tr p p′)))

  ----------------------------------------------------------------------
  -- Satisfiability: the action groupoid P//G satisfies SetDescent.

  subst-fib : ∀ {p y y′} (r : y ≡ y′) (g : G) (a : act p g ≡ y) →
              subst (λ z → Σ G λ h → act p h ≡ z) r (g , a) ≡ (g , trans a r)
  subst-fib refl g a = cong (λ z → (g , z)) (UIP _ _)

  private
    AHom : P → P → Set
    AHom p p′ = Σ G λ g → act p g ≡ p′

    acomp : ∀ {a b c} → AHom a b → AHom b c → AHom a c
    acomp {a} (g , r) (h , s) =
      (g · h) , trans (sym (act-· a g h)) (trans (cong (λ z → act z h) r) s)

    ainv : ∀ {a b} → AHom a b → AHom b a
    ainv {a} (g , r) =
      ginv g , trans (cong (λ z → act z (ginv g)) (sym r))
                     (trans (act-· a g (ginv g))
                     (trans (cong (act a) (rinv g)) (act-1 a)))

  ActGrpd : Groupoid
  ActGrpd = record
    { Ob = P ; Hom = AHom ; id = λ {a} → one , act-1 a ; _⨾_ = acomp
    ; inv = ainv
    ; ⨾-id = λ { (g , _) → Σ≡ (runit g) }
    ; id-⨾ = λ { (g , _) → Σ≡ (lunit g) }
    ; ⨾-⨾ = λ { (g , _) (h , _) (k , _) → Σ≡ (assoc g h k) }
    ; inv-l = λ { (g , _) → Σ≡ (linv g) }
    ; inv-r = λ { (g , _) → Σ≡ (rinv g) } }

  ActCocone : Cocone ActGrpd
  ActCocone = record
    { q = λ p → p ; l = λ p g → g , refl
    ; l-1 = λ p → trans (subst-fib (act-1 p) one refl) (Σ≡ refl)
    ; l-· = λ p g h → trans (Σ≡ refl)
                            (sym (subst-fib (sym (act-· p g h)) (g · h) refl)) }

  module _ where
    open Groupoid ActGrpd
    open Fam

    private
      glueF : DescData → Fam ActGrpd
      glueF D = record { F₀ = X ; F₁ = F1 ; F-id = λ {a} x → t-1 a x ; F-⨾ = F⨾ }
        where
        open DescData D
        F1 : ∀ {a b} → AHom a b → X a → X b
        F1 {a} (g , r) x = subst X r (t a g x)
        F⨾ : ∀ {a b c} (f : AHom a b) (g : AHom b c) (x : X a) →
             F1 (acomp f g) x ≡ F1 g (F1 f x)
        F⨾ {a} (g , refl) (h , refl) x =
          trans (subst-irr X _ (sym (act-· a g h)) (t a (g · h) x))
                (sym (t-· a g h x))

      nat-ext : (F H : Fam ActGrpd) (ψ : ∀ p → F₀ F p → F₀ H p) →
        (∀ p g x → ψ (act p g) (F₁ F (g , refl) x) ≡ F₁ H (g , refl) (ψ p x)) →
        ∀ {a b} (f : AHom a b) (x : F₀ F a) → ψ b (F₁ F f x) ≡ F₁ H f (ψ a x)
      nat-ext F H ψ c {a} (g , refl) x = c a g x

    action-groupoid-descent : SetDescent ActCocone
    action-groupoid-descent = record
      { desc-obj = λ D → glueF D , (λ p x → x) , (λ p x → x)
                       , (λ p x → refl) , (λ p y → refl) , (λ p g x → refl)
      ; desc-map = λ F H ψ c →
          record { η = ψ ; nat = nat-ext F H ψ c } , (λ p x → refl) }

------------------------------------------------------------------------
-- The hypothesis is not automatic: the chaotic groupoid on ⊤, for the
-- trivial action of ℤ/2, carries a cocone but fails SetDescent (EX-G
-- would make its single hom-set ⊤ isomorphic to the two-element orbit
-- set).

xor : Bool → Bool → Bool
xor false b = b
xor true false = true
xor true true = false

Z2 : Group
Z2 = record
  { G = Bool ; _·_ = xor ; one = false ; inv = λ b → b
  ; assoc = λ { false b c → refl ; true false c → refl
              ; true true false → refl ; true true true → refl }
  ; lunit = λ b → refl
  ; runit = λ { false → refl ; true → refl }
  ; linv = λ { false → refl ; true → refl }
  ; rinv = λ { false → refl ; true → refl } }

trivial : Action Z2 ⊤
trivial = record { act = λ _ _ → tt ; act-1 = λ _ → refl ; act-· = λ _ _ _ → refl }

Chaotic : Groupoid
Chaotic = record
  { Ob = ⊤ ; Hom = λ _ _ → ⊤ ; id = tt ; _⨾_ = λ _ _ → tt ; inv = λ _ → tt
  ; ⨾-id = λ _ → refl ; id-⨾ = λ _ → refl ; ⨾-⨾ = λ _ _ _ → refl
  ; inv-l = λ _ → refl ; inv-r = λ _ → refl }

open Quotient Z2 trivial using (Cocone; SetDescent; ex-g)

chaotic-cocone : Cocone Chaotic
chaotic-cocone = record
  { q = λ _ → tt ; l = λ _ _ → tt ; l-1 = λ _ → refl ; l-· = λ _ _ _ → refl }

true≢false : true ≡ false → ⊥
true≢false ()

chaotic-no-descent : ¬ SetDescent chaotic-cocone
chaotic-no-descent sd = true≢false (cong fst both)
  where
  e  = fst (ex-g chaotic-cocone sd tt tt)
  d  = fst (snd (ex-g chaotic-cocone sd tt tt))
  ed = fst (snd (snd (ex-g chaotic-cocone sd tt tt)))
  both : _≡_ {A = Σ Bool λ g → tt ≡ tt} (true , refl) (false , refl)
  both = trans (sym (ed (true , refl))) (ed (false , refl))
