------------------------------------------------------------------------
-- Exactness of P in degrees 0 and 1 (ledger S3a; notes/archive/uniform-checker.md
-- §1.8, Route step 2, base case).
--
-- FreeP gives the free algebra of P (through degree four) on a list of
-- generators as two judgments, Typed and ≐. This module computes its
-- cells of dimension 0 and 1 on any well-formed generator list (with
-- unique names and Gray-globular faces for sep0 and distinctness):
--
--   * every typed 0-cell is ≐ to a 0-generator          (`cell0`);
--   * every typed 1-cell is ≐ to the composite of a valid path of
--     1-generators, or to the identity of a 0-generator   (`cell1`);
--   * two valid paths give ≐ cells only if they are the same path
--     (`Exact1Gray.path-inj`, through the Gray model of FreeGray).
--
-- So the 1-cells of P on a pasting diagram are exactly its paths, and
-- equality of 1-cells is decided by comparing paths (`Exact1Gray.dec1`).
--
-- The proof is by induction on Typed with the invariant NF: a 0-cell
-- is ≐ to a 0-generator, a 1-cell is ≐ to a path, and a cell of
-- dimension n ≥ 2 has both of its (n−1)-faces satisfying NF. The
-- generator and face cases are direct. In the operation case, each
-- operation of P must preserve NF: given NF of the arguments, NF of
-- the result (`allNF`). This is proved for all 25 operations of P
-- through degree four: the twenty sesquicategory operations, χ, and
-- r, t, ι, h (`NF-r`, `NF-t`, `NF-iota`, `NF-h`). For the comparisons
-- of degree four, the boundaries are composites of 3-cells, so their
-- typing needs a few equalities of 2-cells, derived from the
-- operations' boundaries, globularity and congruence. The theorem
-- (`typed-NF`, `cell0`, `cell1`, opened from `Main cmpNF4`) has no
-- hypothesis beyond the generator list being well formed and sep0;
-- Exact1Gray discharges sep0 and proves distinctness (`path-inj`) and
-- decidability (`dec1`) from FreeGray's model.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂; Dec; yes; no)
open import CaTTExp.Join.Finite using (_∈L_; here; there)
open import Agda.Builtin.String using (String; primStringEquality)
open import CaTTExp.Uniform.ListKit using (isYes; isYes-sound)
open import CaTTExp.Uniform.SigP
open import CaTTExp.Uniform.FreeP
open import CaTTExp.Uniform.FreeP0 using (_≟Str_)
open import CaTTExp.Uniform.Arith using (_≟N_)

module CaTTExp.Uniform.Exact1 where

infixr 0 _$_
_$_ : ∀ {A B : Set} → (A → B) → A → B
f $ x = f x

open Gen

------------------------------------------------------------------------
-- Picking entries of a concrete list.

nthM : ∀ {A : Set} (xs : List A) → Nat → Maybe (Σ A λ x → x ∈L xs)
nthM []       _       = nothing
nthM (x ∷ xs) zero    = just (x , here)
nthM (x ∷ xs) (suc i) with nthM xs i
... | nothing      = nothing
... | just (y , m) = just (y , there m)

opsP-at : Nat → Maybe (Σ OpSpec λ o → o ∈L opsP)
opsP-at = nthM opsP

eqsP : List Schema
eqsP = equationsUpTo 4

eqsP-at : Nat → Maybe (Σ Schema λ e → e ∈L eqsP)
eqsP-at = nthM eqsP

-- The operations of P, in the order of opsP.
--   0 id0   1 comp1
--   2 id1   3 comp2   4 left1_2   5 right1_2
--   6 id2   7 comp3   8 left1_3   9 right1_3  10 left2_3  11 right2_3
--  12 id3  13 comp4  14 left1_4  15 right1_4  16 left2_4  17 right2_4
--  18 left3_4  19 right3_4
--  20 chi  21 r  22 t  23 iota  24 h
pk : (i : Nat) → {T (is-just (opsP-at i))} → Σ OpSpec λ o → o ∈L opsP
pk i {p} = from-just (opsP-at i) {p}

pe : (i : Nat) → {T (is-just (eqsP-at i))} → Σ Schema λ e → e ∈L eqsP
pe i {p} = from-just (eqsP-at i) {p}

------------------------------------------------------------------------
-- Substitutions for one, two and three schema variables.

σ1 : Tm → Sub
σ1 X _ = X

σ2 : Tm → Tm → Sub
σ2 X Y s = if primStringEquality s "x0" then X else Y

σ3 : Tm → Tm → Tm → Sub
σ3 X Y Z s = if primStringEquality s "x0" then X else if primStringEquality s "x1" then Y else Z

------------------------------------------------------------------------
-- Well-formed generator lists: every face of a generator of dimension
-- n + 1 names a generator of dimension n.

module _ (gens : List Gen) where
  Named : String → Nat → Set
  Named x n = Σ Gen λ g → (g ∈L gens) × (gname g ≡ x) × (gdim g ≡ n)

  WF : Set
  WF = ∀ {g n} → g ∈L gens → gdim g ≡ suc n → Named (gsrc g) n × Named (gtgt g) n

  private
    named? : String → Nat → List Gen → Bool
    named? x n []       = false
    named? x n (g ∷ gs) = (isYes (gname g ≟Str x) ∧ (gdim g ==ℕ n)) ∨ named? x n gs

    eqN-sound : ∀ a b → T (a ==ℕ b) → a ≡ b
    eqN-sound zero    zero    _ = refl
    eqN-sound (suc a) (suc b) e = cong suc (eqN-sound a b e)

    ∨-split : ∀ a b → T (a ∨ b) → T a ⊎ T b
    ∨-split true  b t = inj₁ tt
    ∨-split false b t = inj₂ t

    named-sound : ∀ x n gs → T (named? x n gs) → Σ Gen λ g → (g ∈L gs) × (gname g ≡ x) × (gdim g ≡ n)
    named-sound x n (g ∷ gs) t with ∨-split (isYes (gname g ≟Str x) ∧ (gdim g ==ℕ n)) _ t
    ... | inj₁ a = g , here , isYes-sound (gname g ≟Str x) (∧-fst a) ,
                   eqN-sound (gdim g) n (∧-snd {isYes (gname g ≟Str x)} a)
    ... | inj₂ b with named-sound x n gs b
    ...   | h , m , e , d = h , there m , e , d

    okD : Gen → Nat → Bool
    okD g zero    = true
    okD g (suc n) = named? (gsrc g) n gens ∧ named? (gtgt g) n gens

    ∈-all : ∀ {A : Set} (p : A → Bool) {x} xs → T (all p xs) → x ∈L xs → T (p x)
    ∈-all p (x ∷ xs) t here      = ∧-fst t
    ∈-all p (x ∷ xs) t (there m) = ∈-all p xs (∧-snd {p x} t) m

  wf? : Bool
  wf? = all (λ g → okD g (gdim g)) gens

  wf-sound : T wf? → WF
  wf-sound t {g} {n} m e =
    let o = subst (λ d → T (okD g d)) e (∈-all (λ g → okD g (gdim g)) gens t m) in
    named-sound (gsrc g) n gens (∧-fst o) , named-sound (gtgt g) n gens (∧-snd {named? (gsrc g) n gens} o)

------------------------------------------------------------------------
-- Paths and their composites.

-- The composite of a nonempty list of 1-generators, nested to the right.
rNE : String → List String → Tm
rNE f []       = v 1 f
rNE f (g ∷ gs) = comp 1 (v 1 f) (rNE g gs)

-- A path from a: the identity of a, or the composite of its generators.
reify : String → List String → Tm
reify a []       = idT 0 (v 0 a)
reify a (f ∷ fs) = rNE f fs

rNE-dim : ∀ f fs → dim (rNE f fs) ≡ 1
rNE-dim f []       = refl
rNE-dim f (g ∷ gs) = refl

reify-dim : ∀ a fs → dim (reify a fs) ≡ 1
reify-dim a []       = refl
reify-dim a (f ∷ fs) = rNE-dim f fs

------------------------------------------------------------------------
-- The development, over a generator list.

module OnGens (gens : List Gen) (wf : WF gens)
              -- 0-generators with ≐ names are equal. Discharged from the
              -- Gray model below (`Discharge.sep0`).
              (sep0 : ∀ {a b} → Free._≐_ opsP eqsP gens (v 0 a) (v 0 b) → a ≡ b) where
  open Free opsP eqsP gens

  ----------------------------------------------------------------------
  -- Objects, arrows and valid paths.

  Obj : String → Set
  Obj a = Named gens a 0

  data VPath : String → List String → String → Set where
    vnil  : ∀ {a} → Obj a → VPath a [] a
    vcons : ∀ {fs c} (g : Gen) → g ∈L gens → gdim g ≡ 1 →
            VPath (gtgt g) fs c → VPath (gsrc g) (gname g ∷ fs) c

  vp-start : ∀ {a fs b} → VPath a fs b → Obj a
  vp-start (vnil o)       = o
  vp-start (vcons g m d _) = fst (wf m d)

  vp-end : ∀ {a fs b} → VPath a fs b → Obj b
  vp-end (vnil o)        = o
  vp-end (vcons g m d p) = vp-end p

  _++P_ : ∀ {a fs b gs c} → VPath a fs b → VPath b gs c → VPath a (fs ++ gs) c
  vnil o        ++P q = q
  vcons g m d p ++P q = vcons g m d (p ++P q)

  ----------------------------------------------------------------------
  -- The invariant.

  NF : Nat → Tm → Set
  NF zero          x = Σ String λ a → Obj a × (x ≐ v 0 a)
  NF (suc zero)    x = Σ String λ a → Σ (List String) λ fs → Σ String λ b →
                         VPath a fs b × (x ≐ reify a fs)
  NF (suc (suc n)) x = NF (suc n) (sF (suc (suc n)) x) × NF (suc n) (tF (suc (suc n)) x)

  NF-resp : ∀ d {x y} → x ≐ y → NF d y → NF d x
  NF-resp zero          e (a , o , e′)          = a , o , ≐-trans e e′
  NF-resp (suc zero)    e (a , fs , b , p , e′) = a , fs , b , p , ≐-trans e e′
  NF-resp (suc (suc n)) e (ns , nt)             = NF-resp (suc n) (≐-s e) ns , NF-resp (suc n) (≐-t e) nt

  ----------------------------------------------------------------------
  -- Generators.

  genTyped : ∀ {g n} → g ∈L gens → gdim g ≡ n → Typed (v n (gname g))
  genTyped {g} m e = subst (λ k → Typed (v k (gname g))) e (t-gen m)

  obj-typed : ∀ {a} → Obj a → Typed (v 0 a)
  obj-typed (g , m , refl , d) = genTyped m d

  gsrcV : ∀ {g n} → g ∈L gens → gdim g ≡ suc n → sF (suc n) (v (suc n) (gname g)) ≐ v n (gsrc g)
  gsrcV {g} {n} m e = subst (λ k → sF (suc n) (v k (gname g)) ≐ v n (gsrc g)) e (≐-gsrc m e)

  gtgtV : ∀ {g n} → g ∈L gens → gdim g ≡ suc n → tF (suc n) (v (suc n) (gname g)) ≐ v n (gtgt g)
  gtgtV {g} {n} m e = subst (λ k → tF (suc n) (v k (gname g)) ≐ v n (gtgt g)) e (≐-gtgt m e)

  ----------------------------------------------------------------------
  -- Arguments of one, two and three variables.

  args1 : ∀ {X p} → Typed X → dim X ≡ p → ArgsOK (σ1 X) (v p "x0" ∷ [])
  args1 tx dx here = tx , dx

  args2 : ∀ {X Y p q} → Typed X → dim X ≡ p → Typed Y → dim Y ≡ q →
          ArgsOK (σ2 X Y) (v p "x0" ∷ v q "x1" ∷ [])
  args2 tx dx ty dy here         = tx , dx
  args2 tx dx ty dy (there here) = ty , dy

  args3 : ∀ {X Y Z p q r} → Typed X → dim X ≡ p → Typed Y → dim Y ≡ q → Typed Z → dim Z ≡ r →
          ArgsOK (σ3 X Y Z) (v p "x0" ∷ v q "x1" ∷ v r "x2" ∷ [])
  args3 tx dx ty dy tz dz here                 = tx , dx
  args3 tx dx ty dy tz dz (there here)         = ty , dy
  args3 tx dx ty dy tz dz (there (there here)) = tz , dz

  ----------------------------------------------------------------------
  -- id0 and comp1.

  module _ {X : Tm} (tx : Typed X) (dx : dim X ≡ 0) where
    typed-id0 : Typed (idT 0 X)
    typed-id0 = t-op {σ = σ1 X} (snd (pk 0)) refl (args1 tx dx) (λ ())

    src-id0 : sF 1 (idT 0 X) ≐ X
    src-id0 = ≐-src {σ = σ1 X} (snd (pk 0)) refl (args1 tx dx) (λ ())

    tgt-id0 : tF 1 (idT 0 X) ≐ X
    tgt-id0 = ≐-tgt {σ = σ1 X} (snd (pk 0)) refl (args1 tx dx) (λ ())

  cong-id0 : ∀ {X X′} → Typed X → dim X ≡ 0 → Typed X′ → dim X′ ≡ 0 → X ≐ X′ → idT 0 X ≐ idT 0 X′
  cong-id0 {X} {X′} tx dx tx′ dx′ e =
    ≐-op {σ = σ1 X} {τ = σ1 X′} (snd (pk 0)) refl (args1 tx dx) (λ ()) (args1 tx′ dx′) (λ ()) (λ { here → e })

  module _ {X Y : Tm} (tx : Typed X) (dx : dim X ≡ 1) (ty : Typed Y) (dy : dim Y ≡ 1)
           (g : tF 1 X ≐ sF 1 Y) where
    typed-comp1 : Typed (comp 1 X Y)
    typed-comp1 = t-op {σ = σ2 X Y} (snd (pk 1)) refl (args2 tx dx ty dy) (λ { here → g })

    src-comp1 : sF 1 (comp 1 X Y) ≐ sF 1 X
    src-comp1 = ≐-src {σ = σ2 X Y} (snd (pk 1)) refl (args2 tx dx ty dy) (λ { here → g })

    tgt-comp1 : tF 1 (comp 1 X Y) ≐ tF 1 Y
    tgt-comp1 = ≐-tgt {σ = σ2 X Y} (snd (pk 1)) refl (args2 tx dx ty dy) (λ { here → g })

  cong-comp1 : ∀ {X Y X′ Y′} →
    Typed X → dim X ≡ 1 → Typed Y → dim Y ≡ 1 → tF 1 X ≐ sF 1 Y →
    Typed X′ → dim X′ ≡ 1 → Typed Y′ → dim Y′ ≡ 1 → tF 1 X′ ≐ sF 1 Y′ →
    X ≐ X′ → Y ≐ Y′ → comp 1 X Y ≐ comp 1 X′ Y′
  cong-comp1 {X} {Y} {X′} {Y′} tx dx ty dy g tx′ dx′ ty′ dy′ g′ eX eY =
    ≐-op {σ = σ2 X Y} {τ = σ2 X′ Y′} (snd (pk 1)) refl (args2 tx dx ty dy) (λ { here → g })
      (args2 tx′ dx′ ty′ dy′) (λ { here → g′ }) (λ { here → eX ; (there here) → eY })

  ----------------------------------------------------------------------
  -- Composites of valid paths are typed, with the expected ends.

  record PathFacts (a : String) (fs : List String) (b : String) : Set where
    field
      typ  : Typed (reify a fs)
      srcE : sF 1 (reify a fs) ≐ v 0 a
      tgtE : tF 1 (reify a fs) ≐ v 0 b
  open PathFacts

  pdim : ∀ {a fs b} → VPath a fs b → dim (reify a fs) ≡ 1
  pdim {a} {fs} _ = reify-dim a fs

  private
    consFacts : ∀ {fs c} (g : Gen) (m : g ∈L gens) (d : gdim g ≡ 1) (p : VPath (gtgt g) fs c) →
                PathFacts (gtgt g) fs c → PathFacts (gsrc g) (gname g ∷ fs) c
    consFacts g m d (vnil o) r =
      record { typ = genTyped m d ; srcE = gsrcV m d ; tgtE = gtgtV m d }
    consFacts g m d (vcons g′ m′ d′ q) r =
      record { typ  = typed-comp1 (genTyped m d) refl (typ r) (pdim (vcons g′ m′ d′ q)) gd
             ; srcE = ≐-trans (src-comp1 (genTyped m d) refl (typ r) (pdim (vcons g′ m′ d′ q)) gd) (gsrcV m d)
             ; tgtE = ≐-trans (tgt-comp1 (genTyped m d) refl (typ r) (pdim (vcons g′ m′ d′ q)) gd) (tgtE r) }
      where
      gd = ≐-trans (gtgtV m d) (≐-sym (srcE r))

  facts : ∀ {a fs b} → VPath a fs b → PathFacts a fs b
  facts (vnil o) = record { typ = typed-id0 (obj-typed o) refl
                          ; srcE = src-id0 (obj-typed o) refl
                          ; tgtE = tgt-id0 (obj-typed o) refl }
  facts (vcons g m d p) = consFacts g m d p (facts p)

  ----------------------------------------------------------------------
  -- Composition of paths is concatenation.

  private
    lunit : ∀ {X} → Typed X → dim X ≡ 1 → comp 1 (idT 0 (sF 1 X)) X ≐ X
    lunit {X} tx dx = ≐-eq {σ = σ1 X} (snd (pe 1)) (args1 tx dx) (λ ())

    runit : ∀ {X} → Typed X → dim X ≡ 1 → comp 1 X (idT 0 (tF 1 X)) ≐ X
    runit {X} tx dx = ≐-eq {σ = σ1 X} (snd (pe 2)) (args1 tx dx) (λ ())

    assoc : ∀ {X Y Z} → Typed X → dim X ≡ 1 → Typed Y → dim Y ≡ 1 → Typed Z → dim Z ≡ 1 →
            tF 1 X ≐ sF 1 Y → tF 1 Y ≐ sF 1 Z → comp 1 (comp 1 X Y) Z ≐ comp 1 X (comp 1 Y Z)
    assoc {X} {Y} {Z} tx dx ty dy tz dz g h =
      ≐-eq {σ = σ3 X Y Z} (snd (pe 0)) (args3 tx dx ty dy tz dz) (λ { here → g ; (there here) → h })

  concat : ∀ {a fs b gs c} (p : VPath a fs b) (q : VPath b gs c) →
           comp 1 (reify a fs) (reify b gs) ≐ reify a (fs ++ gs)
  concat {a} {.[]} {.a} {gs} (vnil o) q =
    ≐-trans (cong-comp1 i0 refl (typ fq) (reify-dim _ gs) g0
                        i1 refl (typ fq) (reify-dim _ gs) (tgt-id0 s1 refl)
                        (cong-id0 (obj-typed o) refl s1 refl (≐-sym (srcE fq))) (≐-refl (typ fq)))
            (lunit (typ fq) (reify-dim _ gs))
    where
    fq = facts q
    i0 = typed-id0 (obj-typed o) refl
    s1 = t-s (typ fq) (reify-dim _ gs)
    i1 = typed-id0 s1 refl
    g0 = ≐-trans (tgt-id0 (obj-typed o) refl) (≐-sym (srcE fq))
  concat (vcons g m d (vnil o)) (vnil o′) =
    ≐-trans (cong-comp1 tg refl i0 refl g0 tg refl i1 refl (≐-sym (src-id0 t1 refl))
                        (≐-refl tg) (cong-id0 (obj-typed o′) refl t1 refl (≐-sym (gtgtV m d))))
            (runit tg refl)
    where
    tg = genTyped m d
    i0 = typed-id0 (obj-typed o′) refl
    t1 = t-t tg refl
    i1 = typed-id0 t1 refl
    g0 = ≐-trans (gtgtV m d) (≐-sym (src-id0 (obj-typed o′) refl))
  concat (vcons g m d (vnil o)) q@(vcons g′ m′ d′ q′) =
    ≐-refl (typed-comp1 (genTyped m d) refl (typ (facts q)) (pdim q)
                        (≐-trans (gtgtV m d) (≐-sym (srcE (facts q)))))
  concat {gs = gs} (vcons g m d p@(vcons g′ m′ d′ p′)) q =
    ≐-trans (assoc tg refl (typ fp) (pdim p) (typ fq) (reify-dim _ gs) gd gm)
            (cong-comp1 tg refl tpq refl g1
                        tg refl (typ fpq) (pdim (p ++P q)) gd′
                        (≐-refl tg) (concat p q))
    where
    tg = genTyped m d
    fp = facts p
    fq = facts q
    fpq = facts (p ++P q)
    gd = ≐-trans (gtgtV m d) (≐-sym (srcE fp))
    gm = ≐-trans (tgtE fp) (≐-sym (srcE fq))
    tpq = typed-comp1 (typ fp) (pdim p) (typ fq) (reify-dim _ gs) gm
    gd′ = ≐-trans (gtgtV m d) (≐-sym (srcE fpq))
    g1 = ≐-trans gd (≐-sym (src-comp1 (typ fp) (pdim p) (typ fq) (reify-dim _ gs) gm))

  ----------------------------------------------------------------------
  -- NF in dimensions 0 and 1.

  NF1-comp : ∀ {X Y} → Typed X → dim X ≡ 1 → Typed Y → dim Y ≡ 1 → tF 1 X ≐ sF 1 Y →
             NF 1 X → NF 1 Y → NF 1 (comp 1 X Y)
  NF1-comp {X} {Y} tx dx ty dy g (a , fs , b , p , eX) (c , gs , e , q , eY) with sep0 b≐c
    where
    b≐c : v 0 b ≐ v 0 c
    b≐c = ≐-trans (≐-sym (tgtE (facts p)))
            (≐-trans (≐-t (≐-sym eX)) (≐-trans g (≐-trans (≐-s eY) (srcE (facts q)))))
  ... | refl =
    a , fs ++ gs , e , p ++P q ,
    ≐-trans (cong-comp1 tx dx ty dy g (typ (facts p)) (pdim p) (typ (facts q)) (pdim q)
                        (≐-trans (tgtE (facts p)) (≐-sym (srcE (facts q)))) eX eY)
            (concat p q)

  NF1-src : ∀ {X} → NF 1 X → NF 0 (sF 1 X)
  NF1-src (a , fs , b , p , e) = a , vp-start p , ≐-trans (≐-s e) (srcE (facts p))

  NF1-tgt : ∀ {X} → NF 1 X → NF 0 (tF 1 X)
  NF1-tgt (a , fs , b , p , e) = b , vp-end p , ≐-trans (≐-t e) (tgtE (facts p))

  NF0-id : ∀ {X} → Typed X → dim X ≡ 0 → NF 0 X → NF 1 (idT 0 X)
  NF0-id tx dx (a , o , e) = a , [] , a , vnil o , cong-id0 tx dx (obj-typed o) refl e

  NF-named : ∀ d {x} → Named gens x d → NF d (v d x)
  NF-named zero          (g , m , refl , e) = gname g , (g , m , refl , e) , ≐-refl (genTyped m e)
  NF-named (suc zero)    (g , m , refl , e) =
    gsrc g , gname g ∷ [] , gtgt g , vcons g m e (vnil (snd (wf m e))) , ≐-refl (genTyped m e)
  NF-named (suc (suc n)) (g , m , refl , e) =
    NF-resp (suc n) (gsrcV m e) (NF-named (suc n) (fst (wf m e))) ,
    NF-resp (suc n) (gtgtV m e) (NF-named (suc n) (snd (wf m e)))

  ----------------------------------------------------------------------
  -- An operation of dimension ≥ 2 preserves NF once its two boundaries
  -- do.

  viaBnd : ∀ {o σ} d → o ∈L opsP → isSelector o ≡ false →
           ArgsOK σ (OpSpec.args o) → GuardsOK σ (OpSpec.guardsO o) →
           dim (OpSpec.applied o) ≡ suc (suc d) →
           NF (suc d) (sub σ (OpSpec.srcO o)) → NF (suc d) (sub σ (OpSpec.tgtO o)) →
           NF (suc (suc d)) (sub σ (OpSpec.applied o))
  viaBnd {o} {σ} d m ns ha hg e nS nT =
    NF-resp (suc d) (subst (λ k → sF k (sub σ (OpSpec.applied o)) ≐ sub σ (OpSpec.srcO o)) e
                      (≐-src {o = o} {σ = σ} m ns ha hg)) nS ,
    NF-resp (suc d) (subst (λ k → tF k (sub σ (OpSpec.applied o)) ≐ sub σ (OpSpec.tgtO o)) e
                      (≐-tgt {o = o} {σ = σ} m ns ha hg)) nT

  ----------------------------------------------------------------------
  -- Globularity (schemas "globular source/target n", n = 2, 3, 4).

  private
    glob-names : (Schema.name (fst (pe 6)) ≡ "globular source 2") × (Schema.name (fst (pe 7)) ≡ "globular target 2") ×
                 (Schema.name (fst (pe 20)) ≡ "globular source 3") × (Schema.name (fst (pe 21)) ≡ "globular target 3")
    glob-names = refl , refl , refl , refl

  module _ {F : Tm} (tf : Typed F) where
    globS2 : dim F ≡ 2 → sF 1 (sF 2 F) ≐ sF 1 (tF 2 F)
    globS2 df = ≐-eq {σ = σ1 F} (snd (pe 6)) (args1 tf df) (λ ())
    globT2 : dim F ≡ 2 → tF 1 (sF 2 F) ≐ tF 1 (tF 2 F)
    globT2 df = ≐-eq {σ = σ1 F} (snd (pe 7)) (args1 tf df) (λ ())
    globS3 : dim F ≡ 3 → sF 2 (sF 3 F) ≐ sF 2 (tF 3 F)
    globS3 df = ≐-eq {σ = σ1 F} (snd (pe 20)) (args1 tf df) (λ ())
    globT3 : dim F ≡ 3 → tF 2 (sF 3 F) ≐ tF 2 (tF 3 F)
    globT3 df = ≐-eq {σ = σ1 F} (snd (pe 21)) (args1 tf df) (λ ())
    globS4 : dim F ≡ 4 → sF 3 (sF 4 F) ≐ sF 3 (tF 4 F)
    globS4 df = ≐-eq {σ = σ1 F} (snd (pe 47)) (args1 tf df) (λ ())
    globT4 : dim F ≡ 4 → tF 3 (sF 4 F) ≐ tF 3 (tF 4 F)
    globT4 df = ≐-eq {σ = σ1 F} (snd (pe 48)) (args1 tf df) (λ ())

  private
    glob4-names : (Schema.name (fst (pe 47)) ≡ "globular source 4") × (Schema.name (fst (pe 48)) ≡ "globular target 4")
    glob4-names = refl , refl

  ----------------------------------------------------------------------
  -- The sesquicategory operations of degrees 2–4 preserve NF.

  -- Identities (opsP 2, 6, 12).
  NF-id1 : ∀ {X} → Typed X → dim X ≡ 1 → NF 1 X → NF 2 (idT 1 X)
  NF-id1 {X} tx dx nx = viaBnd {o = fst (pk 2)} {σ = σ1 X} 0 (snd (pk 2)) refl (args1 tx dx) (λ ()) refl nx nx

  NF-id2 : ∀ {X} → Typed X → dim X ≡ 2 → NF 2 X → NF 3 (idT 2 X)
  NF-id2 {X} tx dx nx = viaBnd {o = fst (pk 6)} {σ = σ1 X} 1 (snd (pk 6)) refl (args1 tx dx) (λ ()) refl nx nx

  NF-id3 : ∀ {X} → Typed X → dim X ≡ 3 → NF 3 X → NF 4 (idT 3 X)
  NF-id3 {X} tx dx nx = viaBnd {o = fst (pk 12)} {σ = σ1 X} 2 (snd (pk 12)) refl (args1 tx dx) (λ ()) refl nx nx

  -- Compositions (opsP 3, 7, 13).
  NF-comp2 : ∀ {X Y} → Typed X → dim X ≡ 2 → Typed Y → dim Y ≡ 2 → tF 2 X ≐ sF 2 Y →
             NF 2 X → NF 2 Y → NF 2 (comp 2 X Y)
  NF-comp2 {X} {Y} tx dx ty dy g nx ny =
    viaBnd {o = fst (pk 3)} {σ = σ2 X Y} 0 (snd (pk 3)) refl (args2 tx dx ty dy) (λ { here → g }) refl (fst nx) (snd ny)

  NF-comp3 : ∀ {X Y} → Typed X → dim X ≡ 3 → Typed Y → dim Y ≡ 3 → tF 3 X ≐ sF 3 Y →
             NF 3 X → NF 3 Y → NF 3 (comp 3 X Y)
  NF-comp3 {X} {Y} tx dx ty dy g nx ny =
    viaBnd {o = fst (pk 7)} {σ = σ2 X Y} 1 (snd (pk 7)) refl (args2 tx dx ty dy) (λ { here → g }) refl (fst nx) (snd ny)

  NF-comp4 : ∀ {X Y} → Typed X → dim X ≡ 4 → Typed Y → dim Y ≡ 4 → tF 4 X ≐ sF 4 Y →
             NF 4 X → NF 4 Y → NF 4 (comp 4 X Y)
  NF-comp4 {X} {Y} tx dx ty dy g nx ny =
    viaBnd {o = fst (pk 13)} {σ = σ2 X Y} 2 (snd (pk 13)) refl (args2 tx dx ty dy) (λ { here → g }) refl (fst nx) (snd ny)

  -- Whiskerings. Each boundary is a whiskering or composite one
  -- dimension down; the target side's guard follows from globularity.
  module _ {U F : Tm} (tu : Typed U) (tf : Typed F) where
    NF-lft12 : dim U ≡ 1 → dim F ≡ 2 → tF 1 U ≐ sF 1 (sF 2 F) → NF 1 U → NF 2 F → NF 2 (lft 1 2 U F)
    NF-lft12 du df g nu nf =
      viaBnd {o = fst (pk 4)} {σ = σ2 U F} 0 (snd (pk 4)) refl (args2 tu du tf df) (λ { here → g }) refl
        (NF1-comp tu du (t-s tf df) refl g nu (fst nf))
        (NF1-comp tu du (t-t tf df) refl (≐-trans g (globS2 tf df)) nu (snd nf))

    NF-rgt12 : dim F ≡ 2 → dim U ≡ 1 → tF 1 (tF 2 F) ≐ sF 1 U → NF 2 F → NF 1 U → NF 2 (rgt 1 2 F U)
    NF-rgt12 df du g nf nu =
      viaBnd {o = fst (pk 5)} {σ = σ2 F U} 0 (snd (pk 5)) refl (args2 tf df tu du) (λ { here → g }) refl
        (NF1-comp (t-s tf df) refl tu du (≐-trans (globT2 tf df) g) (fst nf) nu)
        (NF1-comp (t-t tf df) refl tu du g (snd nf) nu)

    NF-lft23 : dim U ≡ 2 → dim F ≡ 3 → tF 2 U ≐ sF 2 (sF 3 F) → NF 2 U → NF 3 F → NF 3 (lft 2 3 U F)
    NF-lft23 du df g nu nf =
      viaBnd {o = fst (pk 10)} {σ = σ2 U F} 1 (snd (pk 10)) refl (args2 tu du tf df) (λ { here → g }) refl
        (NF-comp2 tu du (t-s tf df) refl g nu (fst nf))
        (NF-comp2 tu du (t-t tf df) refl (≐-trans g (globS3 tf df)) nu (snd nf))

    NF-rgt23 : dim F ≡ 3 → dim U ≡ 2 → tF 2 (tF 3 F) ≐ sF 2 U → NF 3 F → NF 2 U → NF 3 (rgt 2 3 F U)
    NF-rgt23 df du g nf nu =
      viaBnd {o = fst (pk 11)} {σ = σ2 F U} 1 (snd (pk 11)) refl (args2 tf df tu du) (λ { here → g }) refl
        (NF-comp2 (t-s tf df) refl tu du (≐-trans (globT3 tf df) g) (fst nf) nu)
        (NF-comp2 (t-t tf df) refl tu du g (snd nf) nu)

    NF-lft34 : dim U ≡ 3 → dim F ≡ 4 → tF 3 U ≐ sF 3 (sF 4 F) → NF 3 U → NF 4 F → NF 4 (lft 3 4 U F)
    NF-lft34 du df g nu nf =
      viaBnd {o = fst (pk 18)} {σ = σ2 U F} 2 (snd (pk 18)) refl (args2 tu du tf df) (λ { here → g }) refl
        (NF-comp3 tu du (t-s tf df) refl g nu (fst nf))
        (NF-comp3 tu du (t-t tf df) refl (≐-trans g (globS4 tf df)) nu (snd nf))

    NF-rgt34 : dim F ≡ 4 → dim U ≡ 3 → tF 3 (tF 4 F) ≐ sF 3 U → NF 4 F → NF 3 U → NF 4 (rgt 3 4 F U)
    NF-rgt34 df du g nf nu =
      viaBnd {o = fst (pk 19)} {σ = σ2 F U} 2 (snd (pk 19)) refl (args2 tf df tu du) (λ { here → g }) refl
        (NF-comp3 (t-s tf df) refl tu du (≐-trans (globT4 tf df) g) (fst nf) nu)
        (NF-comp3 (t-t tf df) refl tu du g (snd nf) nu)

  module _ {U F : Tm} (tu : Typed U) (tf : Typed F) where
    NF-lft13 : dim U ≡ 1 → dim F ≡ 3 → tF 1 U ≐ sF 1 (sF 2 (sF 3 F)) → NF 1 U → NF 3 F → NF 3 (lft 1 3 U F)
    NF-lft13 du df g nu nf =
      viaBnd {o = fst (pk 8)} {σ = σ2 U F} 1 (snd (pk 8)) refl (args2 tu du tf df) (λ { here → g }) refl
        (NF-lft12 tu (t-s tf df) du refl g nu (fst nf))
        (NF-lft12 tu (t-t tf df) du refl (≐-trans g (≐-s (globS3 tf df))) nu (snd nf))

    NF-rgt13 : dim F ≡ 3 → dim U ≡ 1 → tF 1 (tF 2 (tF 3 F)) ≐ sF 1 U → NF 3 F → NF 1 U → NF 3 (rgt 1 3 F U)
    NF-rgt13 df du g nf nu =
      viaBnd {o = fst (pk 9)} {σ = σ2 F U} 1 (snd (pk 9)) refl (args2 tf df tu du) (λ { here → g }) refl
        (NF-rgt12 tu (t-s tf df) refl du (≐-trans (≐-t (globT3 tf df)) g) (fst nf) nu)
        (NF-rgt12 tu (t-t tf df) refl du g (snd nf) nu)

    NF-lft24 : dim U ≡ 2 → dim F ≡ 4 → tF 2 U ≐ sF 2 (sF 3 (sF 4 F)) → NF 2 U → NF 4 F → NF 4 (lft 2 4 U F)
    NF-lft24 du df g nu nf =
      viaBnd {o = fst (pk 16)} {σ = σ2 U F} 2 (snd (pk 16)) refl (args2 tu du tf df) (λ { here → g }) refl
        (NF-lft23 tu (t-s tf df) du refl g nu (fst nf))
        (NF-lft23 tu (t-t tf df) du refl (≐-trans g (≐-s (globS4 tf df))) nu (snd nf))

    NF-rgt24 : dim F ≡ 4 → dim U ≡ 2 → tF 2 (tF 3 (tF 4 F)) ≐ sF 2 U → NF 4 F → NF 2 U → NF 4 (rgt 2 4 F U)
    NF-rgt24 df du g nf nu =
      viaBnd {o = fst (pk 17)} {σ = σ2 F U} 2 (snd (pk 17)) refl (args2 tf df tu du) (λ { here → g }) refl
        (NF-rgt23 tu (t-s tf df) refl du (≐-trans (≐-t (globT4 tf df)) g) (fst nf) nu)
        (NF-rgt23 tu (t-t tf df) refl du g (snd nf) nu)

  module _ {U F : Tm} (tu : Typed U) (tf : Typed F) where
    NF-lft14 : dim U ≡ 1 → dim F ≡ 4 → tF 1 U ≐ sF 1 (sF 2 (sF 3 (sF 4 F))) → NF 1 U → NF 4 F → NF 4 (lft 1 4 U F)
    NF-lft14 du df g nu nf =
      viaBnd {o = fst (pk 14)} {σ = σ2 U F} 2 (snd (pk 14)) refl (args2 tu du tf df) (λ { here → g }) refl
        (NF-lft13 tu (t-s tf df) du refl g nu (fst nf))
        (NF-lft13 tu (t-t tf df) du refl (≐-trans g (≐-s (≐-s (globS4 tf df)))) nu (snd nf))

    NF-rgt14 : dim F ≡ 4 → dim U ≡ 1 → tF 1 (tF 2 (tF 3 (tF 4 F))) ≐ sF 1 U → NF 4 F → NF 1 U → NF 4 (rgt 1 4 F U)
    NF-rgt14 df du g nf nu =
      viaBnd {o = fst (pk 15)} {σ = σ2 F U} 2 (snd (pk 15)) refl (args2 tf df tu du) (λ { here → g }) refl
        (NF-rgt13 tu (t-s tf df) refl du (≐-trans (≐-t (≐-t (globT4 tf df))) g) (fst nf) nu)
        (NF-rgt13 tu (t-t tf df) refl du g (snd nf) nu)

  ----------------------------------------------------------------------
  -- χ preserves NF. Its boundaries are 2-cell composites of
  -- whiskerings, whose middle guards hold by the boundaries of the
  -- whiskerings (the same 1-cell on both sides).

  module _ {U F : Tm} (tu : Typed U) (tf : Typed F) where
    tgt-lft12 : dim U ≡ 1 → dim F ≡ 2 → tF 1 U ≐ sF 1 (sF 2 F) → tF 2 (lft 1 2 U F) ≐ comp 1 U (tF 2 F)
    tgt-lft12 du df g = ≐-tgt {σ = σ2 U F} (snd (pk 4)) refl (args2 tu du tf df) (λ { here → g })

    src-lft12 : dim U ≡ 1 → dim F ≡ 2 → tF 1 U ≐ sF 1 (sF 2 F) → sF 2 (lft 1 2 U F) ≐ comp 1 U (sF 2 F)
    src-lft12 du df g = ≐-src {σ = σ2 U F} (snd (pk 4)) refl (args2 tu du tf df) (λ { here → g })

    typed-lft12 : dim U ≡ 1 → dim F ≡ 2 → tF 1 U ≐ sF 1 (sF 2 F) → Typed (lft 1 2 U F)
    typed-lft12 du df g = t-op {σ = σ2 U F} (snd (pk 4)) refl (args2 tu du tf df) (λ { here → g })

    tgt-rgt12 : dim F ≡ 2 → dim U ≡ 1 → tF 1 (tF 2 F) ≐ sF 1 U → tF 2 (rgt 1 2 F U) ≐ comp 1 (tF 2 F) U
    tgt-rgt12 df du g = ≐-tgt {σ = σ2 F U} (snd (pk 5)) refl (args2 tf df tu du) (λ { here → g })

    src-rgt12 : dim F ≡ 2 → dim U ≡ 1 → tF 1 (tF 2 F) ≐ sF 1 U → sF 2 (rgt 1 2 F U) ≐ comp 1 (sF 2 F) U
    src-rgt12 df du g = ≐-src {σ = σ2 F U} (snd (pk 5)) refl (args2 tf df tu du) (λ { here → g })

    typed-rgt12 : dim F ≡ 2 → dim U ≡ 1 → tF 1 (tF 2 F) ≐ sF 1 U → Typed (rgt 1 2 F U)
    typed-rgt12 df du g = t-op {σ = σ2 F U} (snd (pk 5)) refl (args2 tf df tu du) (λ { here → g })

  NF-chi : ∀ {X Y} → Typed X → dim X ≡ 2 → Typed Y → dim Y ≡ 2 → tF 1 (tF 2 X) ≐ sF 1 (sF 2 Y) →
           NF 2 X → NF 2 Y → NF 3 (cmp chiO X Y)
  NF-chi {X} {Y} tx dx ty dy g nx ny =
    viaBnd {o = fst (pk 20)} {σ = σ2 X Y} 1 (snd (pk 20)) refl (args2 tx dx ty dy) (λ { here → g }) refl
      (NF-comp2 (typed-lft12 sX ty refl dy g1) refl (typed-rgt12 tY tx dx refl g2) refl
                (≐-trans (tgt-lft12 sX ty refl dy g1) (≐-sym (src-rgt12 tY tx dx refl g2)))
                (NF-lft12 sX ty refl dy g1 (fst nx) ny) (NF-rgt12 tY tx dx refl g2 nx (snd ny)))
      (NF-comp2 (typed-rgt12 sY tx dx refl g) refl (typed-lft12 tX ty refl dy g) refl
                (≐-trans (tgt-rgt12 sY tx dx refl g) (≐-sym (src-lft12 tX ty refl dy g)))
                (NF-rgt12 sY tx dx refl g nx (fst ny)) (NF-lft12 tX ty refl dy g (snd nx) ny))
    where
    sX = t-s tx dx ; tX = t-t tx dx ; sY = t-s ty dy ; tY = t-t ty dy
    g1 : tF 1 (sF 2 X) ≐ sF 1 (sF 2 Y)
    g1 = ≐-trans (globT2 tx dx) g
    g2 : tF 1 (tF 2 X) ≐ sF 1 (tF 2 Y)
    g2 = ≐-trans g (globS2 ty dy)

  ----------------------------------------------------------------------
  -- Every operation preserves NF.

  NFargs : Sub → List Tm → Set
  NFargs σ as = ∀ {a} → a ∈L as → NF (dim a) (σ (varName a))

  OpNF : OpSpec → Set
  OpNF o = ∀ {σ} → ArgsOK σ (OpSpec.args o) → GuardsOK σ (OpSpec.guardsO o) → NFargs σ (OpSpec.args o) →
           NF (dim (OpSpec.applied o)) (sub σ (OpSpec.applied o))

  -- The four comparison operations of degree four, proved below
  -- (`cmpNF4`); kept as a record so that `allNF` can be stated first.
  record CmpNF4 : Set where
    field
      r-nf    : OpNF (fst (pk 21))
      t-nf    : OpNF (fst (pk 22))
      iota-nf : OpNF (fst (pk 23))
      h-nf    : OpNF (fst (pk 24))

  private
    a0 : ∀ {A : Set} {x : A} {xs} → x ∈L (x ∷ xs)
    a0 = here
    a1 : ∀ {A : Set} {x y : A} {xs} → y ∈L (x ∷ y ∷ xs)
    a1 = there here

  -- Every operation of P preserves NF. The clauses follow opsP's order
  -- (see `pk`); each reads its arguments off ArgsOK, GuardsOK, NFargs.
  allNF : CmpNF4 → ∀ {o} → o ∈L opsP → OpNF o
  allNF c here ha hg nf = NF0-id (fst (ha a0)) (snd (ha a0)) (nf a0)
  allNF c (there here) ha hg nf = NF1-comp (fst (ha a0)) (snd (ha a0)) (fst (ha a1)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there here)) ha hg nf = NF-id1 (fst (ha a0)) (snd (ha a0)) (nf a0)
  allNF c (there (there (there here))) ha hg nf = NF-comp2 (fst (ha a0)) (snd (ha a0)) (fst (ha a1)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there here)))) ha hg nf = NF-lft12 (fst (ha a0)) (fst (ha a1)) (snd (ha a0)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there (there here))))) ha hg nf = NF-rgt12 (fst (ha a1)) (fst (ha a0)) (snd (ha a0)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there (there (there here)))))) ha hg nf = NF-id2 (fst (ha a0)) (snd (ha a0)) (nf a0)
  allNF c (there (there (there (there (there (there (there here))))))) ha hg nf = NF-comp3 (fst (ha a0)) (snd (ha a0)) (fst (ha a1)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there (there (there (there (there here)))))))) ha hg nf = NF-lft13 (fst (ha a0)) (fst (ha a1)) (snd (ha a0)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there (there (there (there (there (there here))))))))) ha hg nf = NF-rgt13 (fst (ha a1)) (fst (ha a0)) (snd (ha a0)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there (there (there (there (there (there (there here)))))))))) ha hg nf = NF-lft23 (fst (ha a0)) (fst (ha a1)) (snd (ha a0)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there (there (there (there (there (there (there (there here))))))))))) ha hg nf = NF-rgt23 (fst (ha a1)) (fst (ha a0)) (snd (ha a0)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there (there (there (there (there (there (there (there (there here)))))))))))) ha hg nf = NF-id3 (fst (ha a0)) (snd (ha a0)) (nf a0)
  allNF c (there (there (there (there (there (there (there (there (there (there (there (there (there here))))))))))))) ha hg nf = NF-comp4 (fst (ha a0)) (snd (ha a0)) (fst (ha a1)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there (there (there (there (there (there (there (there (there (there (there here)))))))))))))) ha hg nf = NF-lft14 (fst (ha a0)) (fst (ha a1)) (snd (ha a0)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there here))))))))))))))) ha hg nf = NF-rgt14 (fst (ha a1)) (fst (ha a0)) (snd (ha a0)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there here)))))))))))))))) ha hg nf = NF-lft24 (fst (ha a0)) (fst (ha a1)) (snd (ha a0)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there here))))))))))))))))) ha hg nf = NF-rgt24 (fst (ha a1)) (fst (ha a0)) (snd (ha a0)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there here)))))))))))))))))) ha hg nf = NF-lft34 (fst (ha a0)) (fst (ha a1)) (snd (ha a0)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there here))))))))))))))))))) ha hg nf = NF-rgt34 (fst (ha a1)) (fst (ha a0)) (snd (ha a0)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there here)))))))))))))))))))) ha hg nf = NF-chi (fst (ha a0)) (snd (ha a0)) (fst (ha a1)) (snd (ha a1)) (hg here) (nf a0) (nf a1)
  allNF c (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there here))))))))))))))))))))) ha hg nf = CmpNF4.r-nf c ha hg nf
  allNF c (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there here)))))))))))))))))))))) ha hg nf = CmpNF4.t-nf c ha hg nf
  allNF c (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there here))))))))))))))))))))))) ha hg nf = CmpNF4.iota-nf c ha hg nf
  allNF c (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there here)))))))))))))))))))))))) ha hg nf = CmpNF4.h-nf c ha hg nf
  allNF c (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (there ())))))))))))))))))))))))))

  ----------------------------------------------------------------------
  -- The theorem: every typed term satisfies NF, for any proof that the
  -- four degree-four comparisons preserve NF (instantiated by cmpNF4).

  private
    isVar : Tm → Bool
    isVar (v _ _) = true
    isVar _       = false

    dim-sub : ∀ σ t → isVar t ≡ false → dim (sub σ t) ≡ dim t
    dim-sub σ (sF n x)      _ = refl
    dim-sub σ (tF n x)      _ = refl
    dim-sub σ (idT n x)     _ = refl
    dim-sub σ (comp n x y)  _ = refl
    dim-sub σ (lft k n x y) _ = refl
    dim-sub σ (rgt k n x y) _ = refl
    dim-sub σ (cmp o x y)   _ = refl
    dim-sub σ (opT t x y)   _ = refl

    ∈-all′ : ∀ {A : Set} (p : A → Bool) {x} xs → T (all p xs) → x ∈L xs → T (p x)
    ∈-all′ p (x ∷ xs) t here      = ∧-fst t
    ∈-all′ p (x ∷ xs) t (there m) = ∈-all′ p xs (∧-snd {p x} t) m

    F≡ : ∀ {b} → T (not b) → b ≡ false
    F≡ {false} _ = refl

    -- No operation of P is a bare variable (by computation).
    noVar : ∀ {o} → o ∈L opsP → isVar (OpSpec.applied o) ≡ false
    noVar {o} m = F≡ (∈-all′ (λ o → not (isVar (OpSpec.applied o))) opsP tt m)

  module Main (c4 : CmpNF4) where
    typed-NF : ∀ {x} → Typed x → NF (dim x) x
    typed-NF (t-gen {g} m) = NF-named (gdim g) (g , m , refl , refl)
    typed-NF (t-s {zero} {x} d e)  = NF1-src (subst (λ k → NF k x) e (typed-NF d))
    typed-NF (t-s {suc n} {x} d e) = fst (subst (λ k → NF k x) e (typed-NF d))
    typed-NF (t-t {zero} {x} d e)  = NF1-tgt (subst (λ k → NF k x) e (typed-NF d))
    typed-NF (t-t {suc n} {x} d e) = snd (subst (λ k → NF k x) e (typed-NF d))
    typed-NF (t-op {o} {σ} m ns ha hg) =
      subst (λ k → NF k (sub σ (OpSpec.applied o))) (sym (dim-sub σ (OpSpec.applied o) (noVar m))) $
      allNF c4 m ha hg (λ {a} k → subst (λ j → NF j (σ (varName a))) (snd (ha k)) (typed-NF (fst (ha k))))

    -- Every typed 0-cell is a 0-generator.
    cell0 : ∀ {x} → Typed x → dim x ≡ 0 → Σ String λ a → Obj a × (x ≐ v 0 a)
    cell0 {x} d e = subst (λ k → NF k x) e (typed-NF d)

    -- Every typed 1-cell is the composite of a valid path.
    cell1 : ∀ {x} → Typed x → dim x ≡ 1 →
            Σ String λ a → Σ (List String) λ fs → Σ String λ b → VPath a fs b × (x ≐ reify a fs)
    cell1 {x} d e = subst (λ k → NF k x) e (typed-NF d)


  ----------------------------------------------------------------------
  -- Boundaries, typing and congruence of the whiskerings and composites
  -- that occur in the boundaries of r, t, ι, h.

  module _ {U F : Tm} (tu : Typed U) (tf : Typed F) where
    private
      a2 : ∀ {p q} → dim U ≡ p → dim F ≡ q → ArgsOK (σ2 U F) (v p "x0" ∷ v q "x1" ∷ [])
      a2 du df = args2 tu du tf df
      a2′ : ∀ {p q} → dim F ≡ p → dim U ≡ q → ArgsOK (σ2 F U) (v p "x0" ∷ v q "x1" ∷ [])
      a2′ df du = args2 tf df tu du

    -- left2_3 (opsP 10): U : 2-cell, F : 3-cell.
    typed-lft23 : dim U ≡ 2 → dim F ≡ 3 → tF 2 U ≐ sF 2 (sF 3 F) → Typed (lft 2 3 U F)
    typed-lft23 du df g = t-op {σ = σ2 U F} (snd (pk 10)) refl (a2 du df) (λ { here → g })
    src-lft23 : dim U ≡ 2 → dim F ≡ 3 → tF 2 U ≐ sF 2 (sF 3 F) → sF 3 (lft 2 3 U F) ≐ comp 2 U (sF 3 F)
    src-lft23 du df g = ≐-src {σ = σ2 U F} (snd (pk 10)) refl (a2 du df) (λ { here → g })
    tgt-lft23 : dim U ≡ 2 → dim F ≡ 3 → tF 2 U ≐ sF 2 (sF 3 F) → tF 3 (lft 2 3 U F) ≐ comp 2 U (tF 3 F)
    tgt-lft23 du df g = ≐-tgt {σ = σ2 U F} (snd (pk 10)) refl (a2 du df) (λ { here → g })

    -- right2_3 (opsP 11): F : 3-cell, U : 2-cell.
    typed-rgt23 : dim F ≡ 3 → dim U ≡ 2 → tF 2 (tF 3 F) ≐ sF 2 U → Typed (rgt 2 3 F U)
    typed-rgt23 df du g = t-op {σ = σ2 F U} (snd (pk 11)) refl (a2′ df du) (λ { here → g })
    src-rgt23 : dim F ≡ 3 → dim U ≡ 2 → tF 2 (tF 3 F) ≐ sF 2 U → sF 3 (rgt 2 3 F U) ≐ comp 2 (sF 3 F) U
    src-rgt23 df du g = ≐-src {σ = σ2 F U} (snd (pk 11)) refl (a2′ df du) (λ { here → g })
    tgt-rgt23 : dim F ≡ 3 → dim U ≡ 2 → tF 2 (tF 3 F) ≐ sF 2 U → tF 3 (rgt 2 3 F U) ≐ comp 2 (tF 3 F) U
    tgt-rgt23 df du g = ≐-tgt {σ = σ2 F U} (snd (pk 11)) refl (a2′ df du) (λ { here → g })

    -- left1_3 (opsP 8): U : 1-cell, F : 3-cell.
    typed-lft13 : dim U ≡ 1 → dim F ≡ 3 → tF 1 U ≐ sF 1 (sF 2 (sF 3 F)) → Typed (lft 1 3 U F)
    typed-lft13 du df g = t-op {σ = σ2 U F} (snd (pk 8)) refl (a2 du df) (λ { here → g })
    src-lft13 : dim U ≡ 1 → dim F ≡ 3 → tF 1 U ≐ sF 1 (sF 2 (sF 3 F)) → sF 3 (lft 1 3 U F) ≐ lft 1 2 U (sF 3 F)
    src-lft13 du df g = ≐-src {σ = σ2 U F} (snd (pk 8)) refl (a2 du df) (λ { here → g })
    tgt-lft13 : dim U ≡ 1 → dim F ≡ 3 → tF 1 U ≐ sF 1 (sF 2 (sF 3 F)) → tF 3 (lft 1 3 U F) ≐ lft 1 2 U (tF 3 F)
    tgt-lft13 du df g = ≐-tgt {σ = σ2 U F} (snd (pk 8)) refl (a2 du df) (λ { here → g })

    -- right1_3 (opsP 9): F : 3-cell, U : 1-cell.
    typed-rgt13 : dim F ≡ 3 → dim U ≡ 1 → tF 1 (tF 2 (tF 3 F)) ≐ sF 1 U → Typed (rgt 1 3 F U)
    typed-rgt13 df du g = t-op {σ = σ2 F U} (snd (pk 9)) refl (a2′ df du) (λ { here → g })
    src-rgt13 : dim F ≡ 3 → dim U ≡ 1 → tF 1 (tF 2 (tF 3 F)) ≐ sF 1 U → sF 3 (rgt 1 3 F U) ≐ rgt 1 2 (sF 3 F) U
    src-rgt13 df du g = ≐-src {σ = σ2 F U} (snd (pk 9)) refl (a2′ df du) (λ { here → g })
    tgt-rgt13 : dim F ≡ 3 → dim U ≡ 1 → tF 1 (tF 2 (tF 3 F)) ≐ sF 1 U → tF 3 (rgt 1 3 F U) ≐ rgt 1 2 (tF 3 F) U
    tgt-rgt13 df du g = ≐-tgt {σ = σ2 F U} (snd (pk 9)) refl (a2′ df du) (λ { here → g })

  module _ {X Y : Tm} (tx : Typed X) (ty : Typed Y) where
    -- comp3 (opsP 7) and χ (opsP 20).
    typed-comp3 : dim X ≡ 3 → dim Y ≡ 3 → tF 3 X ≐ sF 3 Y → Typed (comp 3 X Y)
    typed-comp3 dx dy g = t-op {σ = σ2 X Y} (snd (pk 7)) refl (args2 tx dx ty dy) (λ { here → g })
    src-comp3 : dim X ≡ 3 → dim Y ≡ 3 → tF 3 X ≐ sF 3 Y → sF 3 (comp 3 X Y) ≐ sF 3 X
    src-comp3 dx dy g = ≐-src {σ = σ2 X Y} (snd (pk 7)) refl (args2 tx dx ty dy) (λ { here → g })
    tgt-comp3 : dim X ≡ 3 → dim Y ≡ 3 → tF 3 X ≐ sF 3 Y → tF 3 (comp 3 X Y) ≐ tF 3 Y
    tgt-comp3 dx dy g = ≐-tgt {σ = σ2 X Y} (snd (pk 7)) refl (args2 tx dx ty dy) (λ { here → g })

    typed-chi : dim X ≡ 2 → dim Y ≡ 2 → tF 1 (tF 2 X) ≐ sF 1 (sF 2 Y) → Typed (cmp chiO X Y)
    typed-chi dx dy g = t-op {σ = σ2 X Y} (snd (pk 20)) refl (args2 tx dx ty dy) (λ { here → g })
    src-chi : dim X ≡ 2 → dim Y ≡ 2 → (g : tF 1 (tF 2 X) ≐ sF 1 (sF 2 Y)) →
              sF 3 (cmp chiO X Y) ≐ comp 2 (lft 1 2 (sF 2 X) Y) (rgt 1 2 X (tF 2 Y))
    src-chi dx dy g = ≐-src {σ = σ2 X Y} (snd (pk 20)) refl (args2 tx dx ty dy) (λ { here → g })
    tgt-chi : dim X ≡ 2 → dim Y ≡ 2 → (g : tF 1 (tF 2 X) ≐ sF 1 (sF 2 Y)) →
              tF 3 (cmp chiO X Y) ≐ comp 2 (rgt 1 2 X (sF 2 Y)) (lft 1 2 (tF 2 X) Y)
    tgt-chi dx dy g = ≐-tgt {σ = σ2 X Y} (snd (pk 20)) refl (args2 tx dx ty dy) (λ { here → g })

  -- Congruence of comp2, left1_2 and right1_2 in both arguments.
  cong-comp2 : ∀ {X Y X′ Y′} →
    Typed X → dim X ≡ 2 → Typed Y → dim Y ≡ 2 → tF 2 X ≐ sF 2 Y →
    Typed X′ → dim X′ ≡ 2 → Typed Y′ → dim Y′ ≡ 2 → tF 2 X′ ≐ sF 2 Y′ →
    X ≐ X′ → Y ≐ Y′ → comp 2 X Y ≐ comp 2 X′ Y′
  cong-comp2 {X} {Y} {X′} {Y′} tx dx ty dy g tx′ dx′ ty′ dy′ g′ eX eY =
    ≐-op {σ = σ2 X Y} {τ = σ2 X′ Y′} (snd (pk 3)) refl (args2 tx dx ty dy) (λ { here → g })
      (args2 tx′ dx′ ty′ dy′) (λ { here → g′ }) (λ { here → eX ; (there here) → eY })

  cong-lft12 : ∀ {U F U′ F′} →
    Typed U → dim U ≡ 1 → Typed F → dim F ≡ 2 → tF 1 U ≐ sF 1 (sF 2 F) →
    Typed U′ → dim U′ ≡ 1 → Typed F′ → dim F′ ≡ 2 → tF 1 U′ ≐ sF 1 (sF 2 F′) →
    U ≐ U′ → F ≐ F′ → lft 1 2 U F ≐ lft 1 2 U′ F′
  cong-lft12 {U} {F} {U′} {F′} tu du tf df g tu′ du′ tf′ df′ g′ eU eF =
    ≐-op {σ = σ2 U F} {τ = σ2 U′ F′} (snd (pk 4)) refl (args2 tu du tf df) (λ { here → g })
      (args2 tu′ du′ tf′ df′) (λ { here → g′ }) (λ { here → eU ; (there here) → eF })

  cong-rgt12 : ∀ {F U F′ U′} →
    Typed F → dim F ≡ 2 → Typed U → dim U ≡ 1 → tF 1 (tF 2 F) ≐ sF 1 U →
    Typed F′ → dim F′ ≡ 2 → Typed U′ → dim U′ ≡ 1 → tF 1 (tF 2 F′) ≐ sF 1 U′ →
    F ≐ F′ → U ≐ U′ → rgt 1 2 F U ≐ rgt 1 2 F′ U′
  cong-rgt12 {F} {U} {F′} {U′} tf df tu du g tf′ df′ tu′ du′ g′ eF eU =
    ≐-op {σ = σ2 F U} {τ = σ2 F′ U′} (snd (pk 5)) refl (args2 tf df tu du) (λ { here → g })
      (args2 tf′ df′ tu′ du′) (λ { here → g′ }) (λ { here → eF ; (there here) → eU })

  ----------------------------------------------------------------------
  -- ι preserves NF.

  NF-iota : ∀ {X Y} → Typed X → dim X ≡ 3 → Typed Y → dim Y ≡ 3 → tF 2 (tF 3 X) ≐ sF 2 (sF 3 Y) →
            NF 3 X → NF 3 Y → NF 4 (cmp iotaO X Y)
  NF-iota {X} {Y} tx dx ty dy g nx ny =
    viaBnd {o = fst (pk 23)} {σ = σ2 X Y} 2 (snd (pk 23)) refl (args2 tx dx ty dy) (λ { here → g }) refl
      (NF-comp3 (typed-lft23 sX ty refl dy g1) refl (typed-rgt23 tY tx dx refl g2) refl
                (≐-trans (tgt-lft23 sX ty refl dy g1) (≐-sym (src-rgt23 tY tx dx refl g2)))
                (NF-lft23 sX ty refl dy g1 (fst nx) ny) (NF-rgt23 tY tx dx refl g2 nx (snd ny)))
      (NF-comp3 (typed-rgt23 sY tx dx refl g) refl (typed-lft23 tX ty refl dy g) refl
                (≐-trans (tgt-rgt23 sY tx dx refl g) (≐-sym (src-lft23 tX ty refl dy g)))
                (NF-rgt23 sY tx dx refl g nx (fst ny)) (NF-lft23 tX ty refl dy g (snd nx) ny))
    where
    sX = t-s tx dx ; tX = t-t tx dx ; sY = t-s ty dy ; tY = t-t ty dy
    g1 : tF 2 (sF 3 X) ≐ sF 2 (sF 3 Y)
    g1 = ≐-trans (globT3 tx dx) g
    g2 : tF 2 (tF 3 X) ≐ sF 2 (tF 3 Y)
    g2 = ≐-trans g (globS3 ty dy)

  ----------------------------------------------------------------------
  -- r preserves NF (x0 a 3-cell, x1 a 2-cell).

  NF-r : ∀ {X Y} → Typed X → dim X ≡ 3 → Typed Y → dim Y ≡ 2 → tF 1 (tF 2 (tF 3 X)) ≐ sF 1 (sF 2 Y) →
         NF 3 X → NF 2 Y → NF 4 (cmp rO X Y)
  NF-r {X} {Y} tx dx ty dy g nx ny =
    viaBnd {o = fst (pk 21)} {σ = σ2 X Y} 2 (snd (pk 21)) refl (args2 tx dx ty dy) (λ { here → g }) refl
      (NF-comp3 tKK refl tBB refl gKB
        (NF-chi sX3 refl ty dy gK (fst nx) ny)
        (NF-rgt23 tC tA′ refl refl gB (NF-rgt13 sY2 tx dx refl g nx (fst ny)) (NF-lft12 tt2X ty refl dy g (snd (snd nx)) ny)))
      (NF-comp3 tE refl tKK′ refl gEK
        (NF-lft23 tL tR refl refl gE (NF-lft12 ss2X ty refl dy gL (fst (fst nx)) ny) (NF-rgt13 tY2 tx dx refl gR nx (snd ny)))
        (NF-chi tX3 refl ty dy g (snd nx) ny))
    where
    sX3 = t-s tx dx ; tX3 = t-t tx dx ; sY2 = t-s ty dy ; tY2 = t-t ty dy
    tt2X = t-t tX3 refl ; ss2X = t-s sX3 refl
    gK : tF 1 (tF 2 (sF 3 X)) ≐ sF 1 (sF 2 Y)
    gK = ≐-trans (≐-t (globT3 tx dx)) g
    -- source: χ(s₃X, Y) ∗₃ ((X ▷ s₂Y) ▷₂ (t₂t₃X ◁ Y))
    tKK = typed-chi sX3 ty refl dy gK
    tA′ = typed-rgt13 sY2 tx dx refl g
    tC = typed-lft12 tt2X ty refl dy g
    gB : tF 2 (tF 3 (rgt 1 3 X (sF 2 Y))) ≐ sF 2 (lft 1 2 (tF 2 (tF 3 X)) Y)
    gB = ≐-trans (≐-t (tgt-rgt13 sY2 tx dx refl g))
           (≐-trans (tgt-rgt12 sY2 tX3 refl refl g) (≐-sym (src-lft12 tt2X ty refl dy g)))
    tBB = typed-rgt23 tC tA′ refl refl gB
    tR12 = typed-rgt12 sY2 sX3 refl refl gK
    tL12 = typed-lft12 (t-t sX3 refl) ty refl dy gK
    gKB : tF 3 (cmp chiO (sF 3 X) Y) ≐ sF 3 (rgt 2 3 (rgt 1 3 X (sF 2 Y)) (lft 1 2 (tF 2 (tF 3 X)) Y))
    gKB = ≐-trans (tgt-chi sX3 ty refl dy gK)
            (≐-trans (cong-comp2 tR12 refl tL12 refl
                        (≐-trans (tgt-rgt12 sY2 sX3 refl refl gK) (≐-sym (src-lft12 (t-t sX3 refl) ty refl dy gK)))
                        (t-s tA′ refl) refl tC refl
                        (≐-trans (≐-t (src-rgt13 sY2 tx dx refl g))
                          (≐-trans (tgt-rgt12 sY2 sX3 refl refl gK)
                            (≐-trans (cong-comp1 (t-t sX3 refl) refl sY2 refl gK tt2X refl sY2 refl g
                                                 (globT3 tx dx) (≐-refl sY2))
                                     (≐-sym (src-lft12 tt2X ty refl dy g)))))
                        (≐-sym (src-rgt13 sY2 tx dx refl g))
                        (cong-lft12 (t-t sX3 refl) refl ty dy gK tt2X refl ty dy g (globT3 tx dx) (≐-refl ty)))
              (≐-sym (src-rgt23 tC tA′ refl refl gB)))
    -- target: ((s₂s₃X ◁ Y) ◁₂ (X ▷ t₂Y)) ∗₃ χ(t₃X, Y)
    gL : tF 1 (sF 2 (sF 3 X)) ≐ sF 1 (sF 2 Y)
    gL = ≐-trans (globT2 sX3 refl) gK
    tL = typed-lft12 ss2X ty refl dy gL
    gR : tF 1 (tF 2 (tF 3 X)) ≐ sF 1 (tF 2 Y)
    gR = ≐-trans g (globS2 ty dy)
    tR = typed-rgt13 tY2 tx dx refl gR
    gR′ : tF 1 (tF 2 (sF 3 X)) ≐ sF 1 (tF 2 Y)
    gR′ = ≐-trans gK (globS2 ty dy)
    gE : tF 2 (lft 1 2 (sF 2 (sF 3 X)) Y) ≐ sF 2 (sF 3 (rgt 1 3 X (tF 2 Y)))
    gE = ≐-trans (tgt-lft12 ss2X ty refl dy gL)
           (≐-sym (≐-trans (≐-s (src-rgt13 tY2 tx dx refl gR)) (src-rgt12 tY2 sX3 refl refl gR′)))
    tE = typed-lft23 tL tR refl refl gE
    tKK′ = typed-chi tX3 ty refl dy g
    gL2 : tF 1 (sF 2 (tF 3 X)) ≐ sF 1 (sF 2 Y)
    gL2 = ≐-trans (globT2 tX3 refl) g
    tL′ = typed-lft12 (t-s tX3 refl) ty refl dy gL2
    tR′ = typed-rgt12 tY2 tX3 refl refl gR
    gEK : tF 3 (lft 2 3 (lft 1 2 (sF 2 (sF 3 X)) Y) (rgt 1 3 X (tF 2 Y))) ≐ sF 3 (cmp chiO (tF 3 X) Y)
    gEK = ≐-trans (tgt-lft23 tL tR refl refl gE)
            (≐-trans (cong-comp2 tL refl (t-t tR refl) refl
                        (≐-trans (tgt-lft12 ss2X ty refl dy gL)
                          (≐-trans (cong-comp1 ss2X refl tY2 refl (≐-trans gL (globS2 ty dy))
                                               (t-s tX3 refl) refl tY2 refl (≐-trans (globT2 tX3 refl) gR)
                                               (globS3 tx dx) (≐-refl tY2))
                            (≐-sym (≐-trans (≐-s (tgt-rgt13 tY2 tx dx refl gR)) (src-rgt12 tY2 tX3 refl refl gR)))))
                        tL′ refl tR′ refl
                        (≐-trans (tgt-lft12 (t-s tX3 refl) ty refl dy gL2) (≐-sym (src-rgt12 tY2 tX3 refl refl gR)))
                        (cong-lft12 ss2X refl ty dy gL (t-s tX3 refl) refl ty dy gL2 (globS3 tx dx) (≐-refl ty))
                        (tgt-rgt13 tY2 tx dx refl gR))
              (≐-sym (src-chi tX3 ty refl dy g)))

  ----------------------------------------------------------------------
  -- t preserves NF (x0 a 2-cell, x1 a 3-cell).

  NF-t : ∀ {X Y} → Typed X → dim X ≡ 2 → Typed Y → dim Y ≡ 3 → tF 1 (tF 2 X) ≐ sF 1 (sF 2 (sF 3 Y)) →
         NF 2 X → NF 3 Y → NF 4 (cmp tO X Y)
  NF-t {X} {Y} tx dx ty dy g nx ny =
    viaBnd {o = fst (pk 22)} {σ = σ2 X Y} 2 (snd (pk 22)) refl (args2 tx dx ty dy) (λ { here → g }) refl
      (NF-comp3 tBB refl tKK refl gBK
        (NF-rgt23 tC tA refl refl gB (NF-lft13 sX2 ty refl dy gA (fst nx) ny) (NF-rgt12 tt2Y tx dx refl gC nx (snd (snd ny))))
        (NF-chi tx dx tY3 refl gK nx (snd ny)))
      (NF-comp3 tK′ refl tE refl gKE
        (NF-chi tx dx sY3 refl g nx (fst ny))
        (NF-lft23 tR tL refl refl gE (NF-rgt12 ss2Y tx dx refl g nx (fst (fst ny))) (NF-lft13 tX2 ty refl dy g (snd nx) ny)))
    where
    sX2 = t-s tx dx ; tX2 = t-t tx dx ; sY3 = t-s ty dy ; tY3 = t-t ty dy
    tt2Y = t-t tY3 refl ; ss2Y = t-s sY3 refl
    -- source: ((s₂X ◁ Y) ▷₂ (X ▷ t₂t₃Y)) ∗₃ χ(X, t₃Y)
    gA : tF 1 (sF 2 X) ≐ sF 1 (sF 2 (sF 3 Y))
    gA = ≐-trans (globT2 tx dx) g
    gA2 : tF 1 (sF 2 X) ≐ sF 1 (sF 2 (tF 3 Y))
    gA2 = ≐-trans gA (≐-s (globS3 ty dy))
    gK : tF 1 (tF 2 X) ≐ sF 1 (sF 2 (tF 3 Y))
    gK = ≐-trans g (≐-s (globS3 ty dy))
    gC : tF 1 (tF 2 X) ≐ sF 1 (tF 2 (tF 3 Y))
    gC = ≐-trans gK (globS2 tY3 refl)
    tA = typed-lft13 sX2 ty refl dy gA
    tC = typed-rgt12 tt2Y tx dx refl gC
    gB : tF 2 (tF 3 (lft 1 3 (sF 2 X) Y)) ≐ sF 2 (rgt 1 2 X (tF 2 (tF 3 Y)))
    gB = ≐-trans (≐-t (tgt-lft13 sX2 ty refl dy gA))
           (≐-trans (tgt-lft12 sX2 tY3 refl refl gA2) (≐-sym (src-rgt12 tt2Y tx dx refl gC)))
    tBB = typed-rgt23 tC tA refl refl gB
    tKK = typed-chi tx tY3 dx refl gK
    gBK : tF 3 (rgt 2 3 (lft 1 3 (sF 2 X) Y) (rgt 1 2 X (tF 2 (tF 3 Y)))) ≐ sF 3 (cmp chiO X (tF 3 Y))
    gBK = ≐-trans (tgt-rgt23 tC tA refl refl gB)
            (≐-trans (cong-comp2 (t-t tA refl) refl tC refl gB
                        (typed-lft12 sX2 tY3 refl refl gA2) refl tC refl
                        (≐-trans (tgt-lft12 sX2 tY3 refl refl gA2) (≐-sym (src-rgt12 tt2Y tx dx refl gC)))
                        (tgt-lft13 sX2 ty refl dy gA) (≐-refl tC))
              (≐-sym (src-chi tx tY3 dx refl gK)))
    -- target: χ(X, s₃Y) ∗₃ ((X ▷ s₂s₃Y) ◁₂ (t₂X ◁ Y))
    tK′ = typed-chi tx sY3 dx refl g
    tR = typed-rgt12 ss2Y tx dx refl g
    tL = typed-lft13 tX2 ty refl dy g
    gE : tF 2 (rgt 1 2 X (sF 2 (sF 3 Y))) ≐ sF 2 (sF 3 (lft 1 3 (tF 2 X) Y))
    gE = ≐-trans (tgt-rgt12 ss2Y tx dx refl g)
           (≐-sym (≐-trans (≐-s (src-lft13 tX2 ty refl dy g)) (src-lft12 tX2 sY3 refl refl g)))
    tE = typed-lft23 tR tL refl refl gE
    tL′ = typed-lft12 tX2 sY3 refl refl g
    gKE : tF 3 (cmp chiO X (sF 3 Y)) ≐ sF 3 (lft 2 3 (rgt 1 2 X (sF 2 (sF 3 Y))) (lft 1 3 (tF 2 X) Y))
    gKE = ≐-trans (tgt-chi tx sY3 dx refl g)
            (≐-sym (≐-trans (src-lft23 tR tL refl refl gE)
                     (cong-comp2 tR refl (t-s tL refl) refl
                        gE
                        tR refl tL′ refl
                        (≐-trans (tgt-rgt12 ss2Y tx dx refl g) (≐-sym (src-lft12 tX2 sY3 refl refl g)))
                        (≐-refl tR) (src-lft13 tX2 ty refl dy g))))

  ----------------------------------------------------------------------
  -- h preserves NF (x0, x1 3-cells).

  NF-h : ∀ {X Y} → Typed X → dim X ≡ 3 → Typed Y → dim Y ≡ 3 → tF 1 (tF 2 (tF 3 X)) ≐ sF 1 (sF 2 (sF 3 Y)) →
         NF 3 X → NF 3 Y → NF 4 (cmp hO X Y)
  NF-h {X} {Y} tx dx ty dy g nx ny =
    viaBnd {o = fst (pk 24)} {σ = σ2 X Y} 2 (snd (pk 24)) refl (args2 tx dx ty dy) (λ { here → g }) refl
      (NF-comp3 tPQ refl tS refl gOut
        (NF-comp3 tP refl tQ refl gPQ
          (NF-rgt23 tC tA refl refl gB (NF-lft13 ss2X ty refl dy gA (fst (fst nx)) ny)
                                       (NF-rgt12 tt2Y sX3 refl refl gC (fst nx) (snd (snd ny))))
          (NF-chi sX3 refl tY3 refl gQ (fst nx) (snd ny)))
        (NF-rgt23 tC2 tA2 refl refl gS (NF-rgt13 ss2Y tx dx refl g nx (fst (fst ny)))
                                       (NF-lft12 tt2X tY3 refl refl gS1 (snd (snd nx)) (snd ny))))
      (NF-comp3 tPQ′ refl tS′ refl gOut′
        (NF-comp3 tP′ refl tQ′ refl gPQ′
          (NF-lft23 tL1 tR1 refl refl gP′ (NF-lft12 ss2X sY3 refl refl gL1 (fst (fst nx)) (fst ny))
                                          (NF-rgt13 tt2Y tx dx refl gR1 nx (snd (snd ny))))
          (NF-rgt23 tC3 tA3 refl refl gQ′ (NF-lft13 ss2X ty refl dy gL1 (fst (fst nx)) ny)
                                          (NF-rgt12 tt2Y tX3 refl refl gR1 (snd nx) (snd (snd ny)))))
        (NF-chi tX3 refl tY3 refl gS1 (snd nx) (snd ny)))
    where
    sX3 = t-s tx dx ; tX3 = t-t tx dx ; sY3 = t-s ty dy ; tY3 = t-t ty dy
    ss2X = t-s sX3 refl ; tt2X = t-t tX3 refl ; ss2Y = t-s sY3 refl ; tt2Y = t-t tY3 refl
    st2X = t-s tX3 refl ; ts2Y = t-t sY3 refl
    gS1 : tF 1 (tF 2 (tF 3 X)) ≐ sF 1 (sF 2 (tF 3 Y))
    gS1 = ≐-trans g (≐-s (globS3 ty dy))
    -- source, first factor: t's source at (s₃X, Y).
    gt : tF 1 (tF 2 (sF 3 X)) ≐ sF 1 (sF 2 (sF 3 Y))
    gt = ≐-trans (≐-t (globT3 tx dx)) g
    gA : tF 1 (sF 2 (sF 3 X)) ≐ sF 1 (sF 2 (sF 3 Y))
    gA = ≐-trans (globT2 sX3 refl) gt
    gA2 : tF 1 (sF 2 (sF 3 X)) ≐ sF 1 (sF 2 (tF 3 Y))
    gA2 = ≐-trans gA (≐-s (globS3 ty dy))
    gQ : tF 1 (tF 2 (sF 3 X)) ≐ sF 1 (sF 2 (tF 3 Y))
    gQ = ≐-trans gt (≐-s (globS3 ty dy))
    gC : tF 1 (tF 2 (sF 3 X)) ≐ sF 1 (tF 2 (tF 3 Y))
    gC = ≐-trans gQ (globS2 tY3 refl)
    tA = typed-lft13 ss2X ty refl dy gA
    tC = typed-rgt12 tt2Y sX3 refl refl gC
    gB : tF 2 (tF 3 (lft 1 3 (sF 2 (sF 3 X)) Y)) ≐ sF 2 (rgt 1 2 (sF 3 X) (tF 2 (tF 3 Y)))
    gB = ≐-trans (≐-t (tgt-lft13 ss2X ty refl dy gA))
           (≐-trans (tgt-lft12 ss2X tY3 refl refl gA2) (≐-sym (src-rgt12 tt2Y sX3 refl refl gC)))
    tP = typed-rgt23 tC tA refl refl gB
    tQ = typed-chi sX3 tY3 refl refl gQ
    gPQ : tF 3 (rgt 2 3 (lft 1 3 (sF 2 (sF 3 X)) Y) (rgt 1 2 (sF 3 X) (tF 2 (tF 3 Y)))) ≐ sF 3 (cmp chiO (sF 3 X) (tF 3 Y))
    gPQ = ≐-trans (tgt-rgt23 tC tA refl refl gB)
            (≐-trans (cong-comp2 (t-t tA refl) refl tC refl gB
                        (typed-lft12 ss2X tY3 refl refl gA2) refl tC refl
                        (≐-trans (tgt-lft12 ss2X tY3 refl refl gA2) (≐-sym (src-rgt12 tt2Y sX3 refl refl gC)))
                        (tgt-lft13 ss2X ty refl dy gA) (≐-refl tC))
              (≐-sym (src-chi sX3 tY3 refl refl gQ)))
    tPQ = typed-comp3 tP tQ refl refl gPQ
    -- source, second factor: (X ▷ s₂s₃Y) ▷₂ (t₂t₃X ◁ t₃Y).
    tA2 = typed-rgt13 ss2Y tx dx refl g
    tC2 = typed-lft12 tt2X tY3 refl refl gS1
    gS : tF 2 (tF 3 (rgt 1 3 X (sF 2 (sF 3 Y)))) ≐ sF 2 (lft 1 2 (tF 2 (tF 3 X)) (tF 3 Y))
    gS = ≐-trans (≐-t (tgt-rgt13 ss2Y tx dx refl g))
           (≐-trans (tgt-rgt12 ss2Y tX3 refl refl g)
             (≐-trans (cong-comp1 tt2X refl ss2Y refl g tt2X refl (t-s tY3 refl) refl gS1
                                  (≐-refl tt2X) (globS3 ty dy))
               (≐-sym (src-lft12 tt2X tY3 refl refl gS1))))
    tS = typed-rgt23 tC2 tA2 refl refl gS
    tR′ = typed-rgt12 (t-s tY3 refl) sX3 refl refl gQ
    tL′ = typed-lft12 (t-t sX3 refl) tY3 refl refl gQ
    gOut : tF 3 (comp 3 (rgt 2 3 (lft 1 3 (sF 2 (sF 3 X)) Y) (rgt 1 2 (sF 3 X) (tF 2 (tF 3 Y))))
                        (cmp chiO (sF 3 X) (tF 3 Y)))
           ≐ sF 3 (rgt 2 3 (rgt 1 3 X (sF 2 (sF 3 Y))) (lft 1 2 (tF 2 (tF 3 X)) (tF 3 Y)))
    gOut = ≐-trans (tgt-comp3 tP tQ refl refl gPQ)
             (≐-trans (tgt-chi sX3 tY3 refl refl gQ)
               (≐-trans (cong-comp2 tR′ refl tL′ refl
                           (≐-trans (tgt-rgt12 (t-s tY3 refl) sX3 refl refl gQ)
                                    (≐-sym (src-lft12 (t-t sX3 refl) tY3 refl refl gQ)))
                           (t-s tA2 refl) refl tC2 refl
                           (≐-trans (≐-t (src-rgt13 ss2Y tx dx refl g))
                             (≐-trans (tgt-rgt12 ss2Y sX3 refl refl gt)
                               (≐-trans (cong-comp1 (t-t sX3 refl) refl ss2Y refl gt tt2X refl (t-s tY3 refl) refl gS1
                                                    (globT3 tx dx) (globS3 ty dy))
                                        (≐-sym (src-lft12 tt2X tY3 refl refl gS1)))))
                           (≐-trans (cong-rgt12 sX3 refl (t-s tY3 refl) refl gQ sX3 refl ss2Y refl gt
                                                (≐-refl sX3) (≐-sym (globS3 ty dy)))
                                    (≐-sym (src-rgt13 ss2Y tx dx refl g)))
                           (cong-lft12 (t-t sX3 refl) refl tY3 refl gQ tt2X refl tY3 refl gS1
                                       (globT3 tx dx) (≐-refl tY3)))
                 (≐-sym (src-rgt23 tC2 tA2 refl refl gS))))
    -- target, first factor: (s₂s₃X ◁ s₃Y) ◁₂ (X ▷ t₂t₃Y).
    gL1 : tF 1 (sF 2 (sF 3 X)) ≐ sF 1 (sF 2 (sF 3 Y))
    gL1 = gA
    gR1 : tF 1 (tF 2 (tF 3 X)) ≐ sF 1 (tF 2 (tF 3 Y))
    gR1 = ≐-trans gS1 (globS2 tY3 refl)
    gR1s : tF 1 (tF 2 (sF 3 X)) ≐ sF 1 (tF 2 (tF 3 Y))
    gR1s = ≐-trans (≐-t (globT3 tx dx)) gR1
    tL1 = typed-lft12 ss2X sY3 refl refl gL1
    tR1 = typed-rgt13 tt2Y tx dx refl gR1
    gm1 : tF 1 (sF 2 (sF 3 X)) ≐ sF 1 (tF 2 (sF 3 Y))
    gm1 = ≐-trans gL1 (globS2 sY3 refl)
    gm2 : tF 1 (sF 2 (tF 3 X)) ≐ sF 1 (tF 2 (tF 3 Y))
    gm2 = ≐-trans (globT2 tX3 refl) gR1
    e12 : comp 1 (sF 2 (sF 3 X)) (tF 2 (sF 3 Y)) ≐ comp 1 (sF 2 (tF 3 X)) (tF 2 (tF 3 Y))
    e12 = cong-comp1 ss2X refl ts2Y refl gm1 st2X refl tt2Y refl gm2 (globS3 tx dx) (globT3 ty dy)
    gm1′ : tF 1 (sF 2 (sF 3 X)) ≐ sF 1 (tF 2 (tF 3 Y))
    gm1′ = ≐-trans gL1 (≐-trans (≐-s (globS3 ty dy)) (globS2 tY3 refl))
    gP′ : tF 2 (lft 1 2 (sF 2 (sF 3 X)) (sF 3 Y)) ≐ sF 2 (sF 3 (rgt 1 3 X (tF 2 (tF 3 Y))))
    gP′ = ≐-trans (tgt-lft12 ss2X sY3 refl refl gL1)
            (≐-trans (cong-comp1 ss2X refl ts2Y refl gm1 ss2X refl tt2Y refl gm1′ (≐-refl ss2X) (globT3 ty dy))
              (≐-sym (≐-trans (≐-s (src-rgt13 tt2Y tx dx refl gR1)) (src-rgt12 tt2Y sX3 refl refl gR1s))))
    tP′ = typed-lft23 tL1 tR1 refl refl gP′
    -- target, second factor: (s₂s₃X ◁ Y) ▷₂ (t₃X ▷ t₂t₃Y).
    tA3 = typed-lft13 ss2X ty refl dy gL1
    tC3 = typed-rgt12 tt2Y tX3 refl refl gR1
    gQ′ : tF 2 (tF 3 (lft 1 3 (sF 2 (sF 3 X)) Y)) ≐ sF 2 (rgt 1 2 (tF 3 X) (tF 2 (tF 3 Y)))
    gQ′ = ≐-trans (≐-t (tgt-lft13 ss2X ty refl dy gL1))
            (≐-trans (tgt-lft12 ss2X tY3 refl refl gA2)
              (≐-trans (cong-comp1 ss2X refl tt2Y refl gm1′ st2X refl tt2Y refl gm2 (globS3 tx dx) (≐-refl tt2Y))
                (≐-sym (src-rgt12 tt2Y tX3 refl refl gR1))))
    tQ′ = typed-rgt23 tC3 tA3 refl refl gQ′
    gPQ′ : tF 3 (lft 2 3 (lft 1 2 (sF 2 (sF 3 X)) (sF 3 Y)) (rgt 1 3 X (tF 2 (tF 3 Y))))
           ≐ sF 3 (rgt 2 3 (lft 1 3 (sF 2 (sF 3 X)) Y) (rgt 1 2 (tF 3 X) (tF 2 (tF 3 Y))))
    gPQ′ = ≐-trans (tgt-lft23 tL1 tR1 refl refl gP′)
             (≐-trans (cong-comp2 tL1 refl (t-t tR1 refl) refl
                         (≐-trans (tgt-lft12 ss2X sY3 refl refl gL1)
                           (≐-trans e12 (≐-sym (≐-trans (≐-s (tgt-rgt13 tt2Y tx dx refl gR1))
                                                        (src-rgt12 tt2Y tX3 refl refl gR1)))))
                         (t-s tA3 refl) refl tC3 refl
                         (≐-trans (≐-t (src-lft13 ss2X ty refl dy gL1))
                           (≐-trans (tgt-lft12 ss2X sY3 refl refl gL1)
                             (≐-trans e12 (≐-sym (src-rgt12 tt2Y tX3 refl refl gR1)))))
                         (≐-sym (src-lft13 ss2X ty refl dy gL1))
                         (tgt-rgt13 tt2Y tx dx refl gR1))
               (≐-sym (src-rgt23 tC3 tA3 refl refl gQ′)))
    tPQ′ = typed-comp3 tP′ tQ′ refl refl gPQ′
    -- target, last factor: χ(t₃X, t₃Y).
    tS′ = typed-chi tX3 tY3 refl refl gS1
    gS′1 : tF 1 (sF 2 (tF 3 X)) ≐ sF 1 (sF 2 (tF 3 Y))
    gS′1 = ≐-trans (globT2 tX3 refl) gS1
    tL3 = typed-lft12 st2X tY3 refl refl gS′1
    gOut′ : tF 3 (comp 3 (lft 2 3 (lft 1 2 (sF 2 (sF 3 X)) (sF 3 Y)) (rgt 1 3 X (tF 2 (tF 3 Y))))
                         (rgt 2 3 (lft 1 3 (sF 2 (sF 3 X)) Y) (rgt 1 2 (tF 3 X) (tF 2 (tF 3 Y)))))
            ≐ sF 3 (cmp chiO (tF 3 X) (tF 3 Y))
    gOut′ = ≐-trans (tgt-comp3 tP′ tQ′ refl refl gPQ′)
              (≐-trans (tgt-rgt23 tC3 tA3 refl refl gQ′)
                (≐-trans (cong-comp2 (t-t tA3 refl) refl tC3 refl gQ′
                            tL3 refl tC3 refl
                            (≐-trans (tgt-lft12 st2X tY3 refl refl gS′1) (≐-sym (src-rgt12 tt2Y tX3 refl refl gR1)))
                            (≐-trans (tgt-lft13 ss2X ty refl dy gL1)
                                     (cong-lft12 ss2X refl tY3 refl gA2 st2X refl tY3 refl gS′1
                                                 (globS3 tx dx) (≐-refl tY3)))
                            (≐-refl tC3))
                  (≐-sym (src-chi tX3 tY3 refl refl gS1))))

  ----------------------------------------------------------------------
  -- So every operation of P preserves NF, and the theorem holds outright.

  cmpNF4 : CmpNF4
  cmpNF4 = record
    { r-nf    = λ ha hg nf → NF-r (fst (ha here)) (snd (ha here)) (fst (ha (there here))) (snd (ha (there here))) (hg here) (nf here) (nf (there here))
    ; t-nf    = λ ha hg nf → NF-t (fst (ha here)) (snd (ha here)) (fst (ha (there here))) (snd (ha (there here))) (hg here) (nf here) (nf (there here))
    ; iota-nf = λ ha hg nf → NF-iota (fst (ha here)) (snd (ha here)) (fst (ha (there here))) (snd (ha (there here))) (hg here) (nf here) (nf (there here))
    ; h-nf    = λ ha hg nf → NF-h (fst (ha here)) (snd (ha here)) (fst (ha (there here))) (snd (ha (there here))) (hg here) (nf here) (nf (there here))
    }

  open Main cmpNF4 public
