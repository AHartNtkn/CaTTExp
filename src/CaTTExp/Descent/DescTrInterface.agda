------------------------------------------------------------------------
-- Ledger S64(a′), Agda under standard 9: the category-theoretic skeleton
-- of the retract argument and of the base-change lemma in
-- notes/reviews/universe-classifiers-transfer-2026-12-22.md, §3 and §4
-- (carried into notes/universe-classifiers-higher.md §6).
--
-- DESC-tr is taken as an interface *with maps*: base change along a
-- truncation unit is a functor between categories of n-families that is
-- an equivalence (fully faithful and essentially surjective).  The
-- categories are abstract (`Cat`, hom-sets with laws up to ≡; UIP via K
-- for slice equalities, the library not being --without-K).  No model
-- of n-families is built.
--
-- Checked:
--   * `retract-lift` (review §3 step 4): along a fully faithful functor,
--     a retraction r ∘ s = id between images lifts to a retraction with
--     the given images.
--   * `retract-of-terminal`, `retract-of-terminal-iso`: a retract of a
--     terminal object is terminal, and is isomorphic to it.
--   * `contractible-by-descent` (review §3, conclusion): with T = R S and
--     ⊤|_A = R U for U the n-family b₀ : ⊤ → B, maps T ⇄ ⊤|_A composing to
--     the identity on T make the total spaces of S and U isomorphic, given
--     that the total space of U is terminal; `contractible-by-descent-over`
--     gives S ≅ U over B if taking total spaces reflects isomorphisms.
--     U itself is not terminal among n-families over B (the terminal one is
--     id_B), so the hypothesis is on the total space, as in the review.
--   * `cancel-equiv-right` (two out of three, review §4 step 1): if G ∘ F is
--     an equivalence and F is an equivalence, then G is an equivalence.
--     `cancel-left` (not used by the review) gives the other form: if G is
--     fully faithful and G ∘ F is an equivalence, then F is an equivalence.
--   * `∘-equiv`: equivalences compose.
--   * `slice-equiv` (review §4 step 3): an equivalence R : C → D induces
--     an equivalence C/g → D/(R g) of slices.
--   * `base-change` (review §4, assembled): given DESC-tr along W × X̄ (R₁)
--     and along W × X for the composite R ∘ R₁, and equivalences
--     Σ₁ : Fam(W) → Fam(W × X̄)/γ and Σ₂ : Fam(W × X)/(R γ) → Fam(W′), the
--     composite Σ₂ ∘ (R/γ) ∘ Σ₁ is an equivalence.
--
-- Not checked here (taken as hypotheses or not encoded):
--   * the geometric inputs: DESC-tr itself; truncation preserving
--     products (that W × X and W × X̄ have a common truncation); the graph
--     W → W × X̄ being an n-family; composites and maps of n-families
--     being n-families (which give Fam(W) ≃ Fam(W × X̄)/γ).  These are
--     supplied as functors and equivalences;
--   * that restrictions compose: DESC-tr along W × X is assumed directly
--     for the composite R ∘ R₁ (strictly), not derived from an equivalence
--     R₂ with a natural iso R ∘ R₁ ≅ R₂;
--   * that Σ₁ and Σ₂ are the identifications of review §4 step 3 (maps to
--     the graph) and that R γ is the restricted graph W′ → W × X (step 2):
--     they are arbitrary equivalences here;
--   * that the composite in `base-change` *is* restriction along
--     W′ → W.  That identification is the commuting of a square of base
--     changes, not encoded;
--   * that taking total spaces is a functor, reflects isomorphisms, and
--     sends b₀ to a terminal object (hypotheses of
--     `contractible-by-descent`; reflecting isomorphisms only for
--     `contractible-by-descent-over`, in a weak form that yields some
--     isomorphism, not necessarily the given map);
--   * the homotopy h of review §3 step 1 (T → S constant), which
--     produces the maps T ⇄ ⊤|_A; they are inputs to
--     `contractible-by-descent`;
--   * higher cells: the categories are 1-categories with ≡ on hom-sets,
--     so "equivalence" here is the 1-categorical notion and "uniqueness at
--     every level" is only its first level.
------------------------------------------------------------------------
module CaTTExp.Descent.DescTrInterface where

open import CaTTExp.Prelude

UIP : ∀ {a} {A : Set a} {x y : A} (r s : x ≡ y) → r ≡ s
UIP refl refl = refl

------------------------------------------------------------------------
-- Categories, functors, isomorphisms, equivalences.

record Cat : Set₁ where
  infixr 9 _∘_
  field
    Ob   : Set
    Hom  : Ob → Ob → Set
    id   : ∀ {a} → Hom a a
    _∘_  : ∀ {a b c} → Hom b c → Hom a b → Hom a c
    idl  : ∀ {a b} (f : Hom a b) → id ∘ f ≡ f
    idr  : ∀ {a b} (f : Hom a b) → f ∘ id ≡ f
    assoc : ∀ {a b c d} (h : Hom c d) (g : Hom b c) (f : Hom a b) →
            (h ∘ g) ∘ f ≡ h ∘ (g ∘ f)

module _ (C : Cat) where
  open Cat C
  record Iso (a b : Ob) : Set where
    field
      to   : Hom a b
      from : Hom b a
      from-to : from ∘ to ≡ id
      to-from : to ∘ from ≡ id

  Terminal : Ob → Set
  Terminal u = ∀ x → Σ (Hom x u) λ t → ∀ (t′ : Hom x u) → t′ ≡ t

record Functor (C D : Cat) : Set where
  private module C = Cat C ; module D = Cat D
  field
    F₀   : C.Ob → D.Ob
    F₁   : ∀ {a b} → C.Hom a b → D.Hom (F₀ a) (F₀ b)
    F-id : ∀ {a} → F₁ (C.id {a}) ≡ D.id
    F-∘  : ∀ {a b c} (g : C.Hom b c) (f : C.Hom a b) →
           F₁ (g C.∘ f) ≡ F₁ g D.∘ F₁ f

module _ {C D : Cat} (F : Functor C D) where
  private module C = Cat C ; module D = Cat D
  open Functor F

  record FullyFaithful : Set where
    field
      pre    : ∀ {a b} → D.Hom (F₀ a) (F₀ b) → C.Hom a b
      F₁-pre : ∀ {a b} (g : D.Hom (F₀ a) (F₀ b)) → F₁ (pre g) ≡ g
      pre-F₁ : ∀ {a b} (f : C.Hom a b) → pre (F₁ f) ≡ f

    faithful : ∀ {a b} {f f′ : C.Hom a b} → F₁ f ≡ F₁ f′ → f ≡ f′
    faithful {f = f} {f′} e = trans (sym (pre-F₁ f)) (trans (cong pre e) (pre-F₁ f′))

  EssSurj : Set
  EssSurj = ∀ d → Σ C.Ob λ c → Iso D (F₀ c) d

  record Equivalence : Set where
    field
      ff : FullyFaithful
      es : EssSurj

------------------------------------------------------------------------
-- Review §3: the retract argument.

module _ {C D : Cat} {R : Functor C D} (ffR : FullyFaithful R) where
  private module C = Cat C ; module D = Cat D
  open Functor R
  open FullyFaithful ffR

  retract-lift : ∀ {S U} (s : D.Hom (F₀ S) (F₀ U)) (r : D.Hom (F₀ U) (F₀ S)) →
    r D.∘ s ≡ D.id →
    Σ (C.Hom S U) λ s′ → Σ (C.Hom U S) λ r′ →
      (F₁ s′ ≡ s) × (F₁ r′ ≡ r) × (r′ C.∘ s′ ≡ C.id)
  retract-lift s r rs = pre s , pre r , F₁-pre s , F₁-pre r ,
    faithful (trans (F-∘ (pre r) (pre s))
             (trans (cong₂ D._∘_ (F₁-pre r) (F₁-pre s))
             (trans rs (sym F-id))))

module _ (C : Cat) where
  open Cat C

  retract-of-terminal : ∀ {S U} (s : Hom S U) (r : Hom U S) →
    r ∘ s ≡ id → Terminal C U → Terminal C S
  retract-of-terminal {S} {U} s r rs tU x = (r ∘ fst (tU x)) , uniq
    where
    uniq : ∀ t′ → t′ ≡ r ∘ fst (tU x)
    uniq t′ = trans (sym (idl t′))
              (trans (cong (_∘ t′) (sym rs))
              (trans (assoc r s t′)
                     (cong (r ∘_) (snd (tU x) (s ∘ t′)))))

  retract-of-terminal-iso : ∀ {S U} (s : Hom S U) (r : Hom U S) →
    r ∘ s ≡ id → Terminal C U → Iso C S U
  retract-of-terminal-iso {S} {U} s r rs tU = record
    { to = s ; from = r ; from-to = rs
    ; to-from = trans (snd (tU U) (s ∘ r)) (sym (snd (tU U) id)) }

-- Review §3, assembled.  R is restriction of n-families along η : A → B
-- (fully faithful by DESC-tr with maps).  S is the frame family over B
-- (R S = T), and U is the n-family b₀ : ⊤ → B (R U = ⊤|_A).  U is *not*
-- terminal among n-families over B.  What the review uses is that its
-- total space ⊤ is terminal among groupoids.  So Tot, the total-space
-- functor into a category E of objects, is a parameter, and
-- Terminal E (Tot U) is a hypothesis.  Given maps T ⇄ ⊤|_A over A whose
-- composite on T is the identity, the total spaces of S and U are
-- isomorphic.  If Tot reflects isomorphisms, S ≅ U over B.
-- (Both maps are lifted by fullness; the review lifts only T → ⊤|_A,
-- the other being defined over B already.)
-- Weak form: yields some isomorphism, not necessarily one with `to = f`.
record ReflectsIso {C E : Cat} (Tot : Functor C E) : Set where
  field
    reflect : ∀ {a b} (f : Cat.Hom C a b) →
              (g : Cat.Hom E (Functor.F₀ Tot b) (Functor.F₀ Tot a)) →
              Cat._∘_ E g (Functor.F₁ Tot f) ≡ Cat.id E →
              Cat._∘_ E (Functor.F₁ Tot f) g ≡ Cat.id E →
              Iso C a b

module _ {C D E : Cat} {R : Functor C D} (ffR : FullyFaithful R)
         (Tot : Functor C E) {S U : Cat.Ob C}
         (tU : Terminal E (Functor.F₀ Tot U))
         (s : Cat.Hom D (Functor.F₀ R S) (Functor.F₀ R U))
         (r : Cat.Hom D (Functor.F₀ R U) (Functor.F₀ R S))
         (rs : Cat._∘_ D r s ≡ Cat.id D) where
  private module C = Cat C ; module E = Cat E
  open Functor Tot renaming (F₀ to T₀ ; F₁ to T₁ ; F-id to T-id ; F-∘ to T-∘)

  private
    lifted = retract-lift ffR s r rs
    s′ = fst lifted
    r′ = fst (snd lifted)
    r′s′ = snd (snd (snd (snd lifted)))
    Tr′s′ : T₁ r′ E.∘ T₁ s′ ≡ E.id
    Tr′s′ = trans (sym (T-∘ r′ s′)) (trans (cong T₁ r′s′) T-id)

  -- The total spaces of S and U are isomorphic.
  contractible-by-descent : Iso E (T₀ S) (T₀ U)
  contractible-by-descent = retract-of-terminal-iso E (T₁ s′) (T₁ r′) Tr′s′ tU

  -- With conservativity of Tot, S ≅ U over B.
  contractible-by-descent-over : ReflectsIso Tot → Iso C S U
  contractible-by-descent-over ref =
    ReflectsIso.reflect ref s′ (T₁ r′) Tr′s′ (Iso.to-from contractible-by-descent)

------------------------------------------------------------------------
-- Composition of functors and of equivalences.

_∘F_ : ∀ {C D E : Cat} → Functor D E → Functor C D → Functor C E
_∘F_ {C} {D} {E} G F = record
  { F₀ = λ a → G.F₀ (F.F₀ a) ; F₁ = λ f → G.F₁ (F.F₁ f)
  ; F-id = trans (cong G.F₁ F.F-id) G.F-id
  ; F-∘ = λ g f → trans (cong G.F₁ (F.F-∘ g f)) (G.F-∘ (F.F₁ g) (F.F₁ f)) }
  where module G = Functor G ; module F = Functor F

-- Image of an iso under a functor.
F-iso : ∀ {C D : Cat} (F : Functor C D) {a b} → Iso C a b →
        Iso D (Functor.F₀ F a) (Functor.F₀ F b)
F-iso {C} {D} F i = record
  { to = F₁ (to i) ; from = F₁ (from i)
  ; from-to = trans (sym (F-∘ (from i) (to i))) (trans (cong F₁ (from-to i)) F-id)
  ; to-from = trans (sym (F-∘ (to i) (from i))) (trans (cong F₁ (to-from i)) F-id) }
  where open Functor F ; open Iso

iso-∘ : ∀ (C : Cat) {a b c} → Iso C b c → Iso C a b → Iso C a c
iso-∘ C j i = record
  { to = to j ∘ to i ; from = from i ∘ from j
  ; from-to = trans (assoc _ _ _) (trans (cong (from i ∘_) (trans (sym (assoc _ _ _))
              (trans (cong (_∘ to i) (from-to j)) (idl _)))) (from-to i))
  ; to-from = trans (assoc _ _ _) (trans (cong (to j ∘_) (trans (sym (assoc _ _ _))
              (trans (cong (_∘ from j) (to-from i)) (idl _)))) (to-from j)) }
  where open Cat C ; open Iso

∘-equiv : ∀ {C D E : Cat} {G : Functor D E} {F : Functor C D} →
          Equivalence G → Equivalence F → Equivalence (G ∘F F)
∘-equiv {C} {D} {E} {G} {F} eG eF = record { ff = ff′ ; es = es′ }
  where
  module G = Functor G ; module F = Functor F
  module gG = FullyFaithful (Equivalence.ff eG)
  module fF = FullyFaithful (Equivalence.ff eF)
  ff′ : FullyFaithful (G ∘F F)
  ff′ = record
    { pre = λ g → fF.pre (gG.pre g)
    ; F₁-pre = λ g → trans (cong G.F₁ (fF.F₁-pre (gG.pre g))) (gG.F₁-pre g)
    ; pre-F₁ = λ f → trans (cong fF.pre (gG.pre-F₁ (F.F₁ f))) (fF.pre-F₁ f) }
  es′ : EssSurj (G ∘F F)
  es′ e with Equivalence.es eG e
  ... | d , j with Equivalence.es eF d
  ... | c , i = c , iso-∘ E j (F-iso G i)

------------------------------------------------------------------------
-- Two out of three.

-- If G is fully faithful and G ∘ F is an equivalence, F is one.
cancel-left : ∀ {C D E : Cat} {G : Functor D E} {F : Functor C D} →
  FullyFaithful G → Equivalence (G ∘F F) → Equivalence F
cancel-left {C} {D} {E} {G} {F} ffG eGF = record { ff = ff′ ; es = es′ }
  where
  module G = Functor G ; module F = Functor F
  module gG = FullyFaithful ffG
  module gH = FullyFaithful (Equivalence.ff eGF)
  ff′ : FullyFaithful F
  ff′ = record
    { pre = λ f → gH.pre (G.F₁ f)
    ; F₁-pre = λ f → gG.faithful (gH.F₁-pre (G.F₁ f))
    ; pre-F₁ = λ f → gH.pre-F₁ f }
  es′ : EssSurj F
  es′ d with Equivalence.es eGF (G.F₀ d)
  ... | c , j = c , record
    { to = gG.pre (Iso.to j) ; from = gG.pre (Iso.from j)
    ; from-to = gG.faithful (trans (G.F-∘ _ _)
                (trans (cong₂ (Cat._∘_ E) (gG.F₁-pre _) (gG.F₁-pre _))
                (trans (Iso.from-to j) (sym G.F-id))))
    ; to-from = gG.faithful (trans (G.F-∘ _ _)
                (trans (cong₂ (Cat._∘_ E) (gG.F₁-pre _) (gG.F₁-pre _))
                (trans (Iso.to-from j) (sym G.F-id)))) }

-- If F and G ∘ F are equivalences, G is one.
cancel-equiv-right : ∀ {C D E : Cat} {G : Functor D E} {F : Functor C D} →
  Equivalence F → Equivalence (G ∘F F) → Equivalence G
cancel-equiv-right {C} {D} {E} {G} {F} eF eGF = record { ff = ff′ ; es = es′ }
  where
  module D = Cat D ; module E = Cat E
  module G = Functor G ; module F = Functor F
  module fF = FullyFaithful (Equivalence.ff eF)
  module gH = FullyFaithful (Equivalence.ff eGF)
  es′ : EssSurj G
  es′ e with Equivalence.es eGF e
  ... | c , j = F.F₀ c , j
  -- choose, for each object of D, a preimage up to iso
  pt : D.Ob → Cat.Ob C
  pt d = fst (Equivalence.es eF d)
  ι : ∀ d → Iso D (F.F₀ (pt d)) d
  ι d = snd (Equivalence.es eF d)
  open Iso
  -- conjugate into the image of F
  conj : ∀ {a b} → E.Hom (G.F₀ a) (G.F₀ b) →
         E.Hom (G.F₀ (F.F₀ (pt a))) (G.F₀ (F.F₀ (pt b)))
  conj {a} {b} g = G.F₁ (from (ι b)) E.∘ (g E.∘ G.F₁ (to (ι a)))
  preG : ∀ {a b} → E.Hom (G.F₀ a) (G.F₀ b) → D.Hom a b
  preG {a} {b} g = to (ι b) D.∘ (F.F₁ (gH.pre (conj g)) D.∘ from (ι a))
  -- G(to ι) ∘ G(from ι) = id and the other way
  Gtf : ∀ d → G.F₁ (to (ι d)) E.∘ G.F₁ (from (ι d)) ≡ E.id
  Gtf d = trans (sym (G.F-∘ _ _)) (trans (cong G.F₁ (to-from (ι d))) G.F-id)
  Gft : ∀ d → G.F₁ (from (ι d)) E.∘ G.F₁ (to (ι d)) ≡ E.id
  Gft d = trans (sym (G.F-∘ _ _)) (trans (cong G.F₁ (from-to (ι d))) G.F-id)
  -- x ↦ u ∘ (x ∘ v) with u ∘ u⁻¹ = id, v ∘ v⁻¹ = id is undone by conjugating back
  unconj : ∀ {a b} (g : E.Hom (G.F₀ a) (G.F₀ b)) →
    G.F₁ (to (ι b)) E.∘ (conj g E.∘ G.F₁ (from (ι a))) ≡ g
  unconj {a} {b} g =
    trans (cong (G.F₁ (to (ι b)) E.∘_)
            (trans (E.assoc _ _ _) (cong (G.F₁ (from (ι b)) E.∘_)
              (trans (E.assoc _ _ _)
                (trans (cong (g E.∘_) (Gtf a)) (E.idr g))))))
    (trans (sym (E.assoc _ _ _)) (trans (cong (E._∘ g) (Gtf b)) (E.idl g)))
  F₁-preG : ∀ {a b} (g : E.Hom (G.F₀ a) (G.F₀ b)) → G.F₁ (preG g) ≡ g
  F₁-preG {a} {b} g =
    trans (G.F-∘ _ _)
    (trans (cong (G.F₁ (to (ι b)) E.∘_) (G.F-∘ _ _))
    (trans (cong (λ z → G.F₁ (to (ι b)) E.∘ (z E.∘ G.F₁ (from (ι a))))
                 (gH.F₁-pre (conj g)))
           (unconj g)))
  -- every arrow between images of F is the image of one
  preG-F₁ : ∀ {a b} (f : D.Hom a b) → preG (G.F₁ f) ≡ f
  preG-F₁ {a} {b} f =
    trans (cong (λ z → to (ι b) D.∘ (z D.∘ from (ι a))) step)
    (trans (cong (to (ι b) D.∘_) (trans (D.assoc _ _ _)
             (trans (cong (from (ι b) D.∘_) (trans (D.assoc _ _ _)
               (trans (cong (f D.∘_) (to-from (ι a))) (D.idr f))))
             refl)))
    (trans (sym (D.assoc _ _ _)) (trans (cong (D._∘ f) (to-from (ι b))) (D.idl f))))
    where
    x : D.Hom (F.F₀ (pt a)) (F.F₀ (pt b))
    x = from (ι b) D.∘ (f D.∘ to (ι a))
    conj≡ : conj (G.F₁ f) ≡ G.F₁ (F.F₁ (fF.pre x))
    conj≡ = trans (cong (G.F₁ (from (ι b)) E.∘_) (sym (G.F-∘ _ _)))
            (trans (sym (G.F-∘ _ _)) (cong G.F₁ (sym (fF.F₁-pre x))))
    step : F.F₁ (gH.pre (conj (G.F₁ f))) ≡ x
    step = trans (cong (λ z → F.F₁ (gH.pre z)) conj≡)
           (trans (cong F.F₁ (gH.pre-F₁ (fF.pre x))) (fF.F₁-pre x))
  ff′ : FullyFaithful G
  ff′ = record { pre = preG ; F₁-pre = F₁-preG ; pre-F₁ = preG-F₁ }

------------------------------------------------------------------------
-- Slices.

module _ (C : Cat) where
  open Cat C

  SOb : Ob → Set
  SOb g = Σ Ob λ c → Hom c g

  SHom : ∀ {g} → SOb g → SOb g → Set
  SHom (c , k) (c′ , k′) = Σ (Hom c c′) λ h → k′ ∘ h ≡ k

  SΣ≡ : ∀ {g c c′} {k : Hom c g} {k′ : Hom c′ g} {h h′ : Hom c c′}
          {e : k′ ∘ h ≡ k} {e′ : k′ ∘ h′ ≡ k} →
        h ≡ h′ → _≡_ {A = Σ (Hom c c′) λ h → k′ ∘ h ≡ k} (h , e) (h′ , e′)
  SΣ≡ {e = e} {e′} refl = cong (λ z → (_ , z)) (UIP e e′)

  Sid : ∀ {g} {a : SOb g} → SHom a a
  Sid {a = c , k} = id , idr k

  Scomp : ∀ {g} {a b d : SOb g} → SHom b d → SHom a b → SHom a d
  Scomp {a = _ , k} {_ , k′} {_ , k″} (h′ , e′) (h , e) =
    h′ ∘ h , trans (sym (assoc _ _ _)) (trans (cong (_∘ h) e′) e)

  Slice : Ob → Cat
  Slice g = record
    { Ob = SOb g ; Hom = SHom {g} ; id = Sid {g} ; _∘_ = Scomp {g}
    ; idl = λ { {_ , _} {_ , k′} (h , e) → SΣ≡ {k′ = k′} (idl h) }
    ; idr = λ { {_ , _} {_ , k′} (h , e) → SΣ≡ {k′ = k′} (idr h) }
    ; assoc = λ { {_ , _} {_ , _} {_ , _} {_ , k‴} (h , _) (g′ , _) (f , _) →
                  SΣ≡ {k′ = k‴} (assoc h g′ f) } }

slice-functor : ∀ {C D : Cat} (R : Functor C D) (g : Cat.Ob C) →
                Functor (Slice C g) (Slice D (Functor.F₀ R g))
slice-functor {C} {D} R g = record { F₀ = G₀ ; F₁ = G₁ ; F-id = G-id ; F-∘ = G-∘ }
  where
  open Functor R
  module C = Cat C ; module D = Cat D
  module SC = Cat (Slice C g) ; module SD = Cat (Slice D (F₀ g))
  Σ≡D : ∀ {g c c′} {k : D.Hom c g} {k′ : D.Hom c′ g} {h h′ : D.Hom c c′}
          {e : k′ D.∘ h ≡ k} {e′ : k′ D.∘ h′ ≡ k} →
        h ≡ h′ → _≡_ {A = Σ (D.Hom c c′) λ h → k′ D.∘ h ≡ k} (h , e) (h′ , e′)
  Σ≡D {e = e} {e′} refl = cong (λ z → (_ , z)) (UIP e e′)
  G₀ : SC.Ob → SD.Ob
  G₀ (c , k) = F₀ c , F₁ k
  G₁ : ∀ {a b} → SC.Hom a b → SD.Hom (G₀ a) (G₀ b)
  G₁ {_ , k} {_ , k′} (h , e) = F₁ h , trans (sym (F-∘ k′ h)) (cong F₁ e)
  G-id : ∀ {a} → G₁ (SC.id {a}) ≡ SD.id
  G-id {c , k} = Σ≡D {k = F₁ k} {k′ = F₁ k} (F-id {c})
  G-∘ : ∀ {a b c} (g′ : SC.Hom b c) (f : SC.Hom a b) →
        G₁ (g′ SC.∘ f) ≡ G₁ g′ SD.∘ G₁ f
  G-∘ {_ , k} {_ , k′} {_ , k″} (h′ , _) (h , _) =
    Σ≡D {k = F₁ k} {k′ = F₁ k″} (F-∘ h′ h)

slice-equiv : ∀ {C D : Cat} {R : Functor C D} → Equivalence R →
              ∀ g → Equivalence (slice-functor R g)
slice-equiv {C} {D} {R} eR g = record { ff = ff′ ; es = es′ }
  where
  module C = Cat C ; module D = Cat D
  open Functor R
  module fR = FullyFaithful (Equivalence.ff eR)
  ΣC : ∀ {g c c′} {k : C.Hom c g} {k′ : C.Hom c′ g} {h h′ : C.Hom c c′}
         {e : k′ C.∘ h ≡ k} {e′ : k′ C.∘ h′ ≡ k} →
       h ≡ h′ → _≡_ {A = Σ (C.Hom c c′) λ h → k′ C.∘ h ≡ k} (h , e) (h′ , e′)
  ΣC {e = e} {e′} refl = cong (λ z → (_ , z)) (UIP e e′)
  ΣD : ∀ {g c c′} {k : D.Hom c g} {k′ : D.Hom c′ g} {h h′ : D.Hom c c′}
         {e : k′ D.∘ h ≡ k} {e′ : k′ D.∘ h′ ≡ k} →
       h ≡ h′ → _≡_ {A = Σ (D.Hom c c′) λ h → k′ D.∘ h ≡ k} (h , e) (h′ , e′)
  ΣD {e = e} {e′} refl = cong (λ z → (_ , z)) (UIP e e′)
  ff′ : FullyFaithful (slice-functor R g)
  ff′ = record
    { pre = λ { {c , k} {c′ , k′} (h , e) →
        fR.pre h , fR.faithful (trans (F-∘ k′ (fR.pre h))
                                (trans (cong (F₁ k′ D.∘_) (fR.F₁-pre h)) e)) }
    ; F₁-pre = λ { (h , e) → ΣD (fR.F₁-pre h) }
    ; pre-F₁ = λ { (h , e) → ΣC (fR.pre-F₁ h) } }
  es′ : EssSurj (slice-functor R g)
  es′ (d , k) with Equivalence.es eR d
  ... | c , i = (c , kc) , record
    { to = Iso.to i , sym kto
    ; from = Iso.from i , kfrom
    ; from-to = ΣD (Iso.from-to i)
    ; to-from = ΣD (Iso.to-from i) }
    where
    kc : C.Hom c g
    kc = fR.pre (k D.∘ Iso.to i)
    kto : F₁ kc ≡ k D.∘ Iso.to i
    kto = fR.F₁-pre (k D.∘ Iso.to i)
    kfrom : F₁ kc D.∘ Iso.from i ≡ k
    kfrom = trans (cong (D._∘ Iso.from i) kto)
            (trans (D.assoc _ _ _)
            (trans (cong (k D.∘_) (Iso.to-from i)) (D.idr k)))

------------------------------------------------------------------------
-- Review §4, assembled.

base-change :
  ∀ {Tr FWX̄ FWX FW FW′ : Cat}
    (R₁ : Functor Tr FWX̄) (R : Functor FWX̄ FWX) →
    -- DESC-tr along W × X̄, and along W × X *for the composite* R ∘ R₁
    -- (restrictions compose strictly: assumed, see the header)
    Equivalence R₁ → Equivalence (R ∘F R₁) →
    -- the graph γ, and the identifications of n-families over W and W′
    -- with n-families over the graph
    (γ : Cat.Ob FWX̄)
    (Σ₁ : Functor FW (Slice FWX̄ γ)) → Equivalence Σ₁ →
    (Σ₂ : Functor (Slice FWX (Functor.F₀ R γ)) FW′) → Equivalence Σ₂ →
    Equivalence (Σ₂ ∘F (slice-functor R γ ∘F Σ₁))
base-change R₁ R eR₁ eRR₁ γ Σ₁ eΣ₁ Σ₂ eΣ₂ =
  ∘-equiv {G = Σ₂} {F = slice-functor R γ ∘F Σ₁} eΣ₂
    (∘-equiv {G = slice-functor R γ} {F = Σ₁}
      (slice-equiv {R = R} (cancel-equiv-right {G = R} {F = R₁} eR₁ eRR₁) γ) eΣ₁)
