------------------------------------------------------------------------
-- Setoid strict k-categories as setoid strict ω-categories
-- (open-issues E15; plan `notes/archive/gray-enrichment-agda.md`, step H1).
--
-- `CatT≈ k` is the single-set definition of `ωCat≈`
-- (CaTTExp.Strict.GrayTensor.OmegaS) with every axiom required only
-- when all the indices it mentions are below k: the data (src, tgt,
-- comp) is total, but nothing is asked of it at an index n ≥ k.
-- `toω` reads such a structure as an `ωCat≈` by making every index
-- n ≥ k trivial: sₙ x = tₙ x = x, and x #ₙ y = x (defined when x ≈ y).
-- Every ωCat≈ axiom is proved, at every index, from the k-indexed ones;
-- `trivial-above` records that toω's faces above k are identities.
-- A `CatT≈ k` is thus a single-set strict k-category (Street) up to ≈,
-- plus unused data at indices ≥ k (which need not even respect ≈).
-- Conversely, every `ωCat≈` is a `CatT≈ k` for every k (drop the
-- hypotheses); toω of such a restriction keeps all cells, so cells of
-- dimension > k become k-cells: it is not the k-truncation.
--
-- Intended use (not yet carried out here): reading the hom 2-categories
-- of a lax Gray 3-category (CaTTExp.Uniform.Gray3) as hom ω-categories
-- of a Gray-enriched category in the sense of
-- CaTTExp.Strict.GrayTensor.Enriched (k = 2). Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.TruncCat where

open import CaTTExp.Prelude
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂)
open import CaTTExp.Strict.Omega using (_≤_; _<_; z≤n; s≤s; ≤-trans)
open import CaTTExp.Strict.GrayTensor.OmegaS using (ωCat≈)

-- decision of n < k
lt? : ∀ n k → (n < k) ⊎ (k ≤ n)
lt? n       zero    = inj₂ z≤n
lt? zero    (suc k) = inj₁ (s≤s z≤n)
lt? (suc n) (suc k) with lt? n k
... | inj₁ p = inj₁ (s≤s p)
... | inj₂ q = inj₂ (s≤s q)

private
  <-≤-trans : ∀ {a b c} → a < b → b ≤ c → a < c
  <-≤-trans p q = ≤-trans p q

  ≤-<-trans : ∀ {a b c} → a ≤ b → b < c → a < c
  ≤-<-trans p q = ≤-trans (s≤s p) q

  <→≤ : ∀ {a b} → a < b → a ≤ b
  <→≤ {zero}  _       = z≤n
  <→≤ {suc a} (s≤s p) = s≤s (<→≤ p)

  ¬<≤ : ∀ {a b} → a < b → b ≤ a → ⊥
  ¬<≤ (s≤s p) (s≤s q) = ¬<≤ p q

record CatT≈ (k : Nat) : Set₁ where
  infix 4 _≈_
  field
    C       : Set
    _≈_     : C → C → Set
    ≈-refl  : ∀ {x} → x ≈ x
    ≈-sym   : ∀ {x y} → x ≈ y → y ≈ x
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z

    src  : Nat → C → C
    tgt  : Nat → C → C
    comp : ∀ n (x y : C) → tgt n x ≈ src n y → C

    src-cong  : ∀ n {x y} → n < k → x ≈ y → src n x ≈ src n y
    tgt-cong  : ∀ n {x y} → n < k → x ≈ y → tgt n x ≈ tgt n y
    comp-cong : ∀ n {x x′ y y′} → n < k → (p : tgt n x ≈ src n y) (p′ : tgt n x′ ≈ src n y′) →
                x ≈ x′ → y ≈ y′ → comp n x y p ≈ comp n x′ y′ p′

    src-src-< : ∀ {m n} x → m < n → n < k → src m (src n x) ≈ src m x
    src-tgt-< : ∀ {m n} x → m < n → n < k → src m (tgt n x) ≈ src m x
    tgt-src-< : ∀ {m n} x → m < n → n < k → tgt m (src n x) ≈ tgt m x
    tgt-tgt-< : ∀ {m n} x → m < n → n < k → tgt m (tgt n x) ≈ tgt m x
    src-src-≥ : ∀ {m n} x → n ≤ m → m < k → src m (src n x) ≈ src n x
    tgt-src-≥ : ∀ {m n} x → n ≤ m → m < k → tgt m (src n x) ≈ src n x
    src-tgt-≥ : ∀ {m n} x → n ≤ m → m < k → src m (tgt n x) ≈ tgt n x
    tgt-tgt-≥ : ∀ {m n} x → n ≤ m → m < k → tgt m (tgt n x) ≈ tgt n x

    src-comp : ∀ n x y p → n < k → src n (comp n x y p) ≈ src n x
    tgt-comp : ∀ n x y p → n < k → tgt n (comp n x y p) ≈ tgt n y
    src-comp-< : ∀ {m n} x y p → m < n → n < k → src m (comp n x y p) ≈ src m x
    tgt-comp-< : ∀ {m n} x y p → m < n → n < k → tgt m (comp n x y p) ≈ tgt m y
    src-comp-> : ∀ {m n} x y p → n < m → m < k → ∀ q → src m (comp n x y p) ≈ comp n (src m x) (src m y) q
    tgt-comp-> : ∀ {m n} x y p → n < m → m < k → ∀ q → tgt m (comp n x y p) ≈ comp n (tgt m x) (tgt m y) q

    unit-l : ∀ n x p → n < k → comp n (src n x) x p ≈ x
    unit-r : ∀ n x p → n < k → comp n x (tgt n x) p ≈ x

    assoc : ∀ n x y z p q p′ q′ → n < k → comp n (comp n x y p) z q ≈ comp n x (comp n y z p′) q′

    interchange : ∀ {m n} x y z w → m < n → n < k → ∀ p q r r₁ r₂ r₃ →
                  comp m (comp n x y p) (comp n z w q) r ≈ comp n (comp m x z r₁) (comp m y w r₂) r₃

module ToOmega {k : Nat} (𝒞 : CatT≈ k) where
  open CatT≈ 𝒞

  srcD : ∀ n → (n < k) ⊎ (k ≤ n) → C → C
  srcD n (inj₁ _) x = src n x
  srcD n (inj₂ _) x = x

  tgtD : ∀ n → (n < k) ⊎ (k ≤ n) → C → C
  tgtD n (inj₁ _) x = tgt n x
  tgtD n (inj₂ _) x = x

  src′ tgt′ : Nat → C → C
  src′ n = srcD n (lt? n k)
  tgt′ n = tgtD n (lt? n k)

  compD : ∀ n (d : (n < k) ⊎ (k ≤ n)) (x y : C) → tgtD n d x ≈ srcD n d y → C
  compD n (inj₁ _) x y p = comp n x y p
  compD n (inj₂ _) x y p = x

  comp′ : ∀ n (x y : C) → tgt′ n x ≈ src′ n y → C
  comp′ n = compD n (lt? n k)

  -- faces and composites at an index ≥ k are trivial
  trivial-above : ∀ n x → k ≤ n → (src′ n x ≈ x) × (tgt′ n x ≈ x)
  trivial-above n x kn with lt? n k
  ... | inj₁ nk = ⊥-elim (¬<≤ nk kn)
  ... | inj₂ _  = ≈-refl , ≈-refl

  -- and below k they are the given ones
  given-below : ∀ n x → n < k → (src′ n x ≈ src n x) × (tgt′ n x ≈ tgt n x)
  given-below n x nk with lt? n k
  ... | inj₁ _  = ≈-refl , ≈-refl
  ... | inj₂ kn = ⊥-elim (¬<≤ nk kn)

  toω : ωCat≈
  toω = record
    { C = C ; _≈_ = _≈_ ; ≈-refl = ≈-refl ; ≈-sym = ≈-sym ; ≈-trans = ≈-trans
    ; src = src′ ; tgt = tgt′ ; comp = comp′
    ; src-cong = scong ; tgt-cong = tcong ; comp-cong = ccong
    ; src-src-< = ss< ; src-tgt-< = st< ; tgt-src-< = ts< ; tgt-tgt-< = tt<
    ; src-src-≥ = ss≥ ; tgt-src-≥ = ts≥ ; src-tgt-≥ = st≥ ; tgt-tgt-≥ = tt≥
    ; src-comp = scomp ; tgt-comp = tcomp ; src-comp-< = scomp< ; tgt-comp-< = tcomp<
    ; src-comp-> = scomp> ; tgt-comp-> = tcomp>
    ; unit-l = ul ; unit-r = ur ; assoc = as ; interchange = ic
    }
    where
    scong : ∀ n {x y} → x ≈ y → src′ n x ≈ src′ n y
    scong n e with lt? n k
    ... | inj₁ nk = src-cong n nk e
    ... | inj₂ _  = e

    tcong : ∀ n {x y} → x ≈ y → tgt′ n x ≈ tgt′ n y
    tcong n e with lt? n k
    ... | inj₁ nk = tgt-cong n nk e
    ... | inj₂ _  = e

    ccong : ∀ n {x x′ y y′} (p : tgt′ n x ≈ src′ n y) (p′ : tgt′ n x′ ≈ src′ n y′) →
            x ≈ x′ → y ≈ y′ → comp′ n x y p ≈ comp′ n x′ y′ p′
    ccong n p p′ ex ey with lt? n k
    ... | inj₁ nk = comp-cong n nk p p′ ex ey
    ... | inj₂ _  = ex

    -- (i): when the outer index m is below k and the inner n is not,
    -- the inner face is x itself; when m is not below k, the outer face
    -- is trivial.
    ss< : ∀ {m n} x → m < n → src′ m (src′ n x) ≈ src′ m x
    ss< {m} {n} x mn with lt? n k | lt? m k
    ... | inj₁ nk | inj₁ _  = src-src-< x mn nk
    ... | inj₁ nk | inj₂ km = ⊥-elim (¬<≤ (<-≤-trans mn (<→≤ nk)) km)
    ... | inj₂ _  | _       = ≈-refl

    st< : ∀ {m n} x → m < n → src′ m (tgt′ n x) ≈ src′ m x
    st< {m} {n} x mn with lt? n k | lt? m k
    ... | inj₁ nk | inj₁ _  = src-tgt-< x mn nk
    ... | inj₁ nk | inj₂ km = ⊥-elim (¬<≤ (<-≤-trans mn (<→≤ nk)) km)
    ... | inj₂ _  | _       = ≈-refl

    ts< : ∀ {m n} x → m < n → tgt′ m (src′ n x) ≈ tgt′ m x
    ts< {m} {n} x mn with lt? n k | lt? m k
    ... | inj₁ nk | inj₁ _  = tgt-src-< x mn nk
    ... | inj₁ nk | inj₂ km = ⊥-elim (¬<≤ (<-≤-trans mn (<→≤ nk)) km)
    ... | inj₂ _  | _       = ≈-refl

    tt< : ∀ {m n} x → m < n → tgt′ m (tgt′ n x) ≈ tgt′ m x
    tt< {m} {n} x mn with lt? n k | lt? m k
    ... | inj₁ nk | inj₁ _  = tgt-tgt-< x mn nk
    ... | inj₁ nk | inj₂ km = ⊥-elim (¬<≤ (<-≤-trans mn (<→≤ nk)) km)
    ... | inj₂ _  | _       = ≈-refl

    ss≥ : ∀ {m n} x → n ≤ m → src′ m (src′ n x) ≈ src′ n x
    ss≥ {m} {n} x nm with lt? m k | lt? n k
    ... | inj₁ mk | inj₁ _  = src-src-≥ x nm mk
    ... | inj₁ mk | inj₂ kn = ⊥-elim (¬<≤ (≤-<-trans nm mk) kn)
    ... | inj₂ _  | _       = ≈-refl

    ts≥ : ∀ {m n} x → n ≤ m → tgt′ m (src′ n x) ≈ src′ n x
    ts≥ {m} {n} x nm with lt? m k | lt? n k
    ... | inj₁ mk | inj₁ _  = tgt-src-≥ x nm mk
    ... | inj₁ mk | inj₂ kn = ⊥-elim (¬<≤ (≤-<-trans nm mk) kn)
    ... | inj₂ _  | _       = ≈-refl

    st≥ : ∀ {m n} x → n ≤ m → src′ m (tgt′ n x) ≈ tgt′ n x
    st≥ {m} {n} x nm with lt? m k | lt? n k
    ... | inj₁ mk | inj₁ _  = src-tgt-≥ x nm mk
    ... | inj₁ mk | inj₂ kn = ⊥-elim (¬<≤ (≤-<-trans nm mk) kn)
    ... | inj₂ _  | _       = ≈-refl

    tt≥ : ∀ {m n} x → n ≤ m → tgt′ m (tgt′ n x) ≈ tgt′ n x
    tt≥ {m} {n} x nm with lt? m k | lt? n k
    ... | inj₁ mk | inj₁ _  = tgt-tgt-≥ x nm mk
    ... | inj₁ mk | inj₂ kn = ⊥-elim (¬<≤ (≤-<-trans nm mk) kn)
    ... | inj₂ _  | _       = ≈-refl

    scomp : ∀ n x y p → src′ n (comp′ n x y p) ≈ src′ n x
    scomp n x y p with lt? n k
    ... | inj₁ nk = src-comp n x y p nk
    ... | inj₂ _  = ≈-refl

    tcomp : ∀ n x y p → tgt′ n (comp′ n x y p) ≈ tgt′ n y
    tcomp n x y p with lt? n k
    ... | inj₁ nk = tgt-comp n x y p nk
    ... | inj₂ _  = p

    scomp< : ∀ {m n} x y p → m < n → src′ m (comp′ n x y p) ≈ src′ m x
    scomp< {m} {n} x y p mn with lt? n k | lt? m k
    ... | inj₁ nk | inj₁ _  = src-comp-< x y p mn nk
    ... | inj₁ nk | inj₂ km = ⊥-elim (¬<≤ (<-≤-trans mn (<→≤ nk)) km)
    ... | inj₂ _  | inj₁ _  = ≈-refl
    ... | inj₂ _  | inj₂ _  = ≈-refl

    tcomp< : ∀ {m n} x y p → m < n → tgt′ m (comp′ n x y p) ≈ tgt′ m y
    tcomp< {m} {n} x y p mn with lt? n k | lt? m k
    ... | inj₁ nk | inj₁ _  = tgt-comp-< x y p mn nk
    ... | inj₁ nk | inj₂ km = ⊥-elim (¬<≤ (<-≤-trans mn (<→≤ nk)) km)
    ... | inj₂ _  | inj₁ mk = tgt-cong m mk p
    ... | inj₂ _  | inj₂ _  = p

    scomp> : ∀ {m n} x y p → n < m → ∀ q → src′ m (comp′ n x y p) ≈ comp′ n (src′ m x) (src′ m y) q
    scomp> {m} {n} x y p nm q with lt? m k | lt? n k
    ... | inj₁ mk | inj₁ _  = src-comp-> x y p nm mk q
    ... | inj₁ mk | inj₂ kn = ⊥-elim (¬<≤ (<-≤-trans nm (<→≤ mk)) kn)
    ... | inj₂ _  | inj₁ nk = comp-cong n nk p q ≈-refl ≈-refl
    ... | inj₂ _  | inj₂ _  = ≈-refl

    tcomp> : ∀ {m n} x y p → n < m → ∀ q → tgt′ m (comp′ n x y p) ≈ comp′ n (tgt′ m x) (tgt′ m y) q
    tcomp> {m} {n} x y p nm q with lt? m k | lt? n k
    ... | inj₁ mk | inj₁ _  = tgt-comp-> x y p nm mk q
    ... | inj₁ mk | inj₂ kn = ⊥-elim (¬<≤ (<-≤-trans nm (<→≤ mk)) kn)
    ... | inj₂ _  | inj₁ nk = comp-cong n nk p q ≈-refl ≈-refl
    ... | inj₂ _  | inj₂ _  = ≈-refl

    ul : ∀ n x p → comp′ n (src′ n x) x p ≈ x
    ul n x p with lt? n k
    ... | inj₁ nk = unit-l n x p nk
    ... | inj₂ _  = ≈-refl

    ur : ∀ n x p → comp′ n x (tgt′ n x) p ≈ x
    ur n x p with lt? n k
    ... | inj₁ nk = unit-r n x p nk
    ... | inj₂ _  = ≈-refl

    as : ∀ n x y z p q p′ q′ → comp′ n (comp′ n x y p) z q ≈ comp′ n x (comp′ n y z p′) q′
    as n x y z p q p′ q′ with lt? n k
    ... | inj₁ nk = assoc n x y z p q p′ q′ nk
    ... | inj₂ _  = ≈-refl

    ic : ∀ {m n} x y z w → m < n → ∀ p q r r₁ r₂ r₃ →
         comp′ m (comp′ n x y p) (comp′ n z w q) r ≈ comp′ n (comp′ m x z r₁) (comp′ m y w r₂) r₃
    ic {m} {n} x y z w mn p q r r₁ r₂ r₃ with lt? n k | lt? m k
    ... | inj₁ nk | inj₁ _  = interchange x y z w mn nk p q r r₁ r₂ r₃
    ... | inj₁ nk | inj₂ km = ⊥-elim (¬<≤ (<-≤-trans mn (<→≤ nk)) km)
    ... | inj₂ _  | inj₁ mk = comp-cong m mk r r₁ ≈-refl ≈-refl
    ... | inj₂ _  | inj₂ _  = ≈-refl
