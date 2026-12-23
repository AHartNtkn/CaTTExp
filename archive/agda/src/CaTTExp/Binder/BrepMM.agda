------------------------------------------------------------------------
-- BREP with list apices and multimap entries (spec §9.3 (E1)–(E2),
-- chapter 8 §8.0, amendments M1–M3; ledger S40(e), Agda part; design in
-- notes/archive/chapter8-brep-agda.md, option B).
--
-- The binder kernel has unary maps only. This module adds, beside
-- BREP's formers (CaTTExp.Binder.Brep, kept as `old`):
--
--   former         arguments                     type
--   ⟪–⟫  (lst k)   S₁ … S_k : ⋆   (k ≠ 1)         ⋆
--   ⟪L, –, R⟫      L (a objects), Φ (n objects),  ⟪L, Φ, R⟫ → ⟪L, S, R⟫
--    (act a n b)   S, R (b objects),
--                  f : ⟪Φ⟫ → S    (a + b ≥ 1)
--
-- where ⟪S⟫ := S for a single object (`lstT`), so a list of length one
-- is never formed. ⟪S₁ … S_k⟫ is the kernel reading of an input list:
-- the multimap type (S₁, …, S_k ▸ T) is read as the map type
-- ⟪S₁ … S_k⟫ → T. The slot action ⟪L, f, R⟫ is one-slot planar
-- substitution: g ∘_j f := ⟪L, f, R⟫ ; g. Neither former has any rule
-- beyond its type: ⟪–⟫ has no universal property, and the coherence of
-- slot actions (associativity, units, interchange of two slots, their
-- action on cells) is not encoded; see the scope notes.
--
-- Residual BREP (`rsd`), Θ = pt with list apices. Over Γ: a bound part
-- Δ (positive, or empty), and a cone target given by a list of entries
--
--   e_i  =  (L_i, Φ, R_i ▸ T_i)       i < k, k ≥ 1
--
-- with L_i, R_i lists of objects free of Δ (lengths a_i, b_i, the
-- *shape* [(a_0, b_0), …]), T_i a sort of Δ or free of Δ, and Φ the
-- apex block: it occurs exactly once in every entry and never in an
-- output (M1–M3; Φ may be empty). The formers:
--
--   ∀        none          ⋆                                  (BREP-form)
--   π_g      a model σ : Δ ⟪L_g, ∀Δ.Ψ, R_g⟫ → T_g[σ]            (BREP-leg)
--   Λ        none          ⟪Φ⟫ → ∀Δ.Ψ, for bodies             (BREP-intro)
--                          c_i : ⟪L_i, Φ, R_i⟫ → T_i over Γ, Δ
--   β_g, β⁻_g a model σ    ⟪L_g, Λc, R_g⟫ ; π_g,σ ⇒ c_g[σ]    (BREP-β)
--                          and back
--   η, η⁻    none          Λ(⟪L_i, f, R_i⟫ ; π_i,X)_i ⇒ f     (BREP-η)
--                          and back, for f : ⟪Φ⟫ → ∀Δ.Ψ over Γ
--
-- For the shape [(0,0)] these have the same telescope layout and
-- analogous types as Brep's ∀, π, Λ, β, η at pt (with the apex a list);
-- they are distinct formers, and Brep's also act on cells. The chapter 8 instances: A\C is ∀ at Δ = (), shape
-- [(1,0)], L_0 = A, T_0 = C; C/A is shape [(0,1)]; the legs are e^ℓ
-- and e^r (CaTTExp.Binder.BrepGB). The (E2) instances U ⊗ V and I are
-- Brep's own ∀ at pt over Δ = (X, m : ⟪U,V⟫ → X) and (X, x : ⟪⟫ → X):
-- a multimap entry of Δ whose input list is free of Δ is an ordinary
-- entry with an X-free source, which INIT's positivity admits.
--
-- How data are passed: as in Brep, by tag entries tag A t := t →_A t
-- after Δ in the binder's telescope:
--
--   Δ ⧺ entry tags                              (∀, π)
--   Δ ⧺ entry tags ⧺ Φ-tags ⧺ body tags         (Λ, β, β⁻)
--   Δ ⧺ entry tags ⧺ Φ-tags ▸ tag (⟪Φ⟫ → ∀) f   (η, η⁻)
--
-- where the entry tags are, entry by entry, a_i L-tags, b_i R-tags and
-- one T-tag (all of type ⋆), the Φ-tags are n objects (n is part of the
-- former), and the body tags are c_0 … c_{k-1}. The former carries the
-- shape and n, so the split point is determined by the former.
--
-- The signature also carries (DES)'s destructors (CaTTExp.Binder.Des) as
-- `dz`, so that terms the mark judgment calls inv, such as κ₀ of clause
-- (a′) (CaTTExp.Binder.BrepGBMark), have inverses.
--
-- Scope and honesty notes.
--   * The slot action is a former with a type and no laws. The β and η
--     types use it only at the outer composite ⟪L, –, R⟫ ; π, which is
--     all the instance types and the outer-slot level-0 cut goals need. Rows at an
--     inner slot (curried through \ and /, Lemma R) and goals at levels
--     ≥ 1 need the slot-action coherence and its action on cells: not
--     encoded (ledger S40, open).
--   * Residual BREP has ∀, π, Λ, β, η on maps only: no Λ/β/η on cells,
--     no cone rule (for Δ empty, the cone rule is vacuous: the only
--     model is the empty one), and the inverse laws of β, η and the
--     coherence clauses are not encoded for `rsd` (BrepCoh has them for
--     Brep's own formers only).
--   * Multimap entries of Δ (E2) whose input list mentions a sort, such
--     as m : (X, X ▸ X), are rejected: positivity is INIT's, whose
--     sources are a sort or free of Δ, and a list containing a sort is
--     neither. Admitting them needs the slot action on model-morphism
--     cylinders (ledger S40, open).
--   * L_i, R_i, Φ free of Δ is a strict fragment of the target
--     condition; T_i as in Brep (`tgtOK`).
--   * Marks: the gap marks (M4) and the mix mark of \ᵐ are not encoded:
--     CaTTExp.Binder.Mark has no mix mark (ledger S40, open).
--   * ⟪–⟫ objects are first class: they may be list items, targets T_i
--     or sources of Δ entries. ⟪A, ⟪B, C⟫⟫ is a well-typed object,
--     syntactically distinct from ⟪A, B, C⟫, but residuals relate the
--     two (Λ's at Φ = [⟪P,Q⟫] and at Φ = [P, Q] have the same type), as
--     reading ⟪–⟫ as an iterated ⊗ would. The translation of
--     Gray/Biclosed formulas never produces a nested list. Conservativity
--     of the list-extended kernel over chapter 8's multimap judgment is
--     neither claimed nor proved.
--   * That the result types are well formed is not proved (BinderLaws);
--     it is checked on examples (CaTTExp.Binder.BrepGB).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Init using (module ConstructionT)
open import CaTTExp.Binder.Brep
import CaTTExp.Binder.Des as Des

module CaTTExp.Binder.BrepMM where

------------------------------------------------------------------------
-- Formers.

data RKind : Set where
  rAll rLeg rLam rBeta rBetaI rEta rEtaI : RKind

rcode : RKind → Nat
rcode rAll   = 0
rcode rLeg   = 1
rcode rLam   = 2
rcode rBeta  = 3
rcode rBetaI = 4
rcode rEta   = 5
rcode rEtaI  = 6

private
  rdecode : Nat → RKind
  rdecode 0 = rAll
  rdecode 1 = rLeg
  rdecode 2 = rLam
  rdecode 3 = rBeta
  rdecode 4 = rBetaI
  rdecode 5 = rEta
  rdecode _ = rEtaI

  rdecode-code : ∀ k → rdecode (rcode k) ≡ k
  rdecode-code rAll   = refl
  rdecode-code rLeg   = refl
  rdecode-code rLam   = refl
  rdecode-code rBeta  = refl
  rdecode-code rBetaI = refl
  rdecode-code rEta   = refl
  rdecode-code rEtaI  = refl

  rcode-inj : ∀ k l → T (rcode k ==ℕ rcode l) → k ≡ l
  rcode-inj k l h =
    trans (sym (rdecode-code k)) (trans (cong rdecode (==ℕ-sound _ _ h)) (rdecode-code l))

  T∧ : ∀ {a b} → T (a ∧ b) → T a × T b
  T∧ {true} p = tt , p

-- A shape: the lengths (a_i, b_i) of L_i and R_i, entry by entry.
Shape : Set
Shape = List (Nat × Nat)

_==Sh_ : Shape → Shape → Bool
[]             ==Sh []             = true
((a , b) ∷ s)  ==Sh ((c , d) ∷ t)  = (a ==ℕ c) ∧ ((b ==ℕ d) ∧ (s ==Sh t))
_              ==Sh _              = false

==Sh-sound : ∀ s t → T (s ==Sh t) → s ≡ t
==Sh-sound [] [] _ = refl
==Sh-sound ((a , b) ∷ s) ((c , d) ∷ t) h =
  let (h₁ , h₂) = T∧ {a ==ℕ c} h
      (h₃ , h₄) = T∧ {b ==ℕ d} h₂ in
  cong₂ _∷_ (cong₂ _,_ (==ℕ-sound a c h₁) (==ℕ-sound b d h₃)) (==Sh-sound s t h₄)

data MF : Set where
  old : BF → MF                       -- BREP's formers
  lst : Nat → MF                      -- ⟪S₁ … S_k⟫, k ≠ 1
  act : Nat → Nat → Nat → MF          -- ⟪L, –, R⟫ with |L| = a, |Φ| = n, |R| = b
  rsd : RKind → Shape → Nat → MF      -- residual BREP: kind, shape, |Φ|
  -- (DES)'s destructors, so that inv-marked terms (clause (a′),
  -- CaTTExp.Binder.BrepGBMark) have inverses beside these formers.
  dz  : Des.DesF → MF

_==MF_ : MF → MF → Bool
old a       ==MF old b       = a ==BF b
lst k       ==MF lst l       = k ==ℕ l
act a n b   ==MF act c m d   = (a ==ℕ c) ∧ ((n ==ℕ m) ∧ (b ==ℕ d))
rsd k s n   ==MF rsd l t m   = (rcode k ==ℕ rcode l) ∧ ((s ==Sh t) ∧ (n ==ℕ m))
dz a        ==MF dz b        = a Des.==D b
_           ==MF _           = false

==MF-sound : ∀ x y → T (x ==MF y) → x ≡ y
==MF-sound (old a) (old b) h = cong old (==BF-sound a b h)
==MF-sound (lst k) (lst l) h = cong lst (==ℕ-sound k l h)
==MF-sound (act a n b) (act c m d) h =
  let (h₁ , h₂) = T∧ {a ==ℕ c} h
      (h₃ , h₄) = T∧ {n ==ℕ m} h₂ in
  trans (cong (λ z → act z n b) (==ℕ-sound a c h₁))
        (cong₂ (act c) (==ℕ-sound n m h₃) (==ℕ-sound b d h₄))
==MF-sound (rsd k s n) (rsd l t m) h =
  let (h₁ , h₂) = T∧ {rcode k ==ℕ rcode l} h
      (h₃ , h₄) = T∧ {s ==Sh t} h₂ in
  trans (cong (λ z → rsd z s n) (rcode-inj k l h₁))
        (cong₂ (rsd l) (==Sh-sound s t h₃) (==ℕ-sound n m h₄))
==MF-sound (dz a) (dz b) h = cong dz (Des.==D-sound a b h)

------------------------------------------------------------------------
-- The construction.

-- Generic in the former set B, given injections of BREP's formers,
-- the list former, the slot action and residual BREP (as the other
-- constructions are, so that these formers can sit beside further
-- binders: CaTTExp.Kernel). `MMConstruction` below is the instance at MF.

module MMConstructionG (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c)
  (inO : BF → B) (inL : Nat → B) (inA : Nat → Nat → Nat → B)
  (inR : RKind → Shape → Nat → B)
  (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx)
  (lim? : B → Maybe P.Ctx) (lst? : B → Maybe Nat) (res? : B → Maybe Bool) where

  -- BREP's operation sources (S77(k), S77(m)): lims, lists and
  -- cotensors as proposed, each confirmed against these formers.
  resShape : Bool → Shape
  resShape true  = (1 , 0) ∷ []
  resShape false = (0 , 1) ∷ []

  srcMM : SrcO B
  srcMM = record
    { lim? = lim? ; lst? = lst? ; res? = res?
    ; lstB = inL ; slotB = inA
    ; resAllB = λ l → inR rAll (resShape l) 0
    ; resLamB = λ l → inR rLam (resShape l) 1
    ; resLegB = λ l → inR rLeg (resShape l) 0 }

  open Syntax K B
  open BrepConstruction K B _==K_ ==K-sound _==B_ ==B-sound inO top? shape srcMM public
  open ConstructionT K B (λ _ → inO (brep kAll badΘ)) top? (λ _ → false)
    using (sorts; mTm; tgtOK; bvPre; ⟪_⟫)
  open Equality _==K_ ==K-sound _==B_ ==B-sound using () renaming (_==Ty_ to _≈Ty_; _==Tm_ to _≈Tm_)

  ----------------------------------------------------------------------
  -- Lists and the slot action, as terms.

  -- ⟪xs⟫, with ⟪x⟫ := x.
  lstT : List Tm → Tm
  lstT (x ∷ []) = x
  lstT xs       = bnd (inL (lengthL xs)) 0 ε ⟪ xs ⟫

  -- ⟪L, f, R⟫ for f : ⟪Φ⟫ → S; f itself when L and R are empty.
  actT : List Tm → List Tm → Tm → List Tm → Tm → Tm
  actT [] Φ S [] f = f
  actT L  Φ S R  f = bnd (inA (lengthL L) (lengthL Φ) (lengthL R)) 0 ε ⟪ L ++ Φ ++ (S ∷ R ++ (f ∷ [])) ⟫

  -- bvar 0 s, …, bvar 0 (s + n - 1).
  bvRange : Nat → Nat → List Tm
  bvRange s zero    = []
  bvRange s (suc n) = bvar 0 s ∷ bvRange (suc s) n

  objs : Nat → Ctx
  objs zero    = ε
  objs (suc n) = objs n ▸ ⋆

  isε : Ctx → Bool
  isε ε = true
  isε _ = false

  isNil : ∀ {A : Set} → List A → Bool
  isNil [] = true
  isNil _  = false

  ----------------------------------------------------------------------
  -- Residual BREP: layout.

  θn : Shape → Nat
  θn []             = 0
  θn ((a , b) ∷ sh) = a + b + 1 + θn sh

  rtags : RKind → Shape → Nat → Nat
  rtags rAll   sh n = θn sh
  rtags rLeg   sh n = θn sh
  rtags rLam   sh n = θn sh + n + lengthL sh
  rtags rBeta  sh n = θn sh + n + lengthL sh
  rtags rBetaI sh n = θn sh + n + lengthL sh
  rtags rEta   sh n = θn sh + n + 1
  rtags rEtaI  sh n = θn sh + n + 1

  -- An entry: its L-tags, R-tags and T-tag.
  Entry : Set
  Entry = List (Ty × Tm) × (List (Ty × Tm) × (Ty × Tm))

  entL entR : Entry → List Tm
  entL e = mapL snd (fst e)
  entR e = mapL snd (fst (snd e))

  entT : Entry → Tm
  entT e = snd (snd (snd e))

  splitEnts : Shape → List (Ty × Tm) → Maybe (List Entry × List (Ty × Tm))
  splitEnts []             ts = just ([] , ts)
  splitEnts ((a , b) ∷ sh) ts = go (drop (a + b) ts)
    where
    go : List (Ty × Tm) → Maybe (List Entry × List (Ty × Tm))
    go []        = nothing
    go (t ∷ ts′) = splitEnts sh ts′ >>= λ r →
                   just (((take a ts , (take b (drop a ts) , t)) ∷ fst r) , snd r)

  record RParts : Set where
    field
      Δ    : Ctx
      Tθ   : Ctx              -- Δ ⧺ entry tags (the telescope of ∀ and π)
      m    : Nat              -- len Δ
      ents : List Entry
      Φ    : List (Ty × Tm)   -- the apex tags
      rest : List (Ty × Tm)   -- body tags (Λ, β) or the f tag (η)
      tags : List (Ty × Tm)

  rparts : RKind → Shape → Nat → Ctx → Maybe RParts
  rparts k sh n Tel =
    let nt = rtags k sh n in
    if nt <ℕ suc (len Tel)
    then (untagAll (lastN nt Tel) >>= λ ts →
          splitEnts sh ts >>= λ r →
          just (record
            { Δ    = dropR nt Tel
            ; Tθ   = dropR (nt ∸ θn sh) Tel
            ; m    = len Tel ∸ nt
            ; ents = fst r
            ; Φ    = take n (snd r)
            ; rest = drop n (snd r)
            ; tags = ts
            }))
    else nothing

  ----------------------------------------------------------------------
  -- Terms.

  allR : Shape → Ctx → Tm
  allR sh Tθ = bnd (inR rAll sh 0) 0 Tθ ⟨⟩

  legR : Shape → Ctx → Nat → Sub → Tm
  legR sh Tθ g σ = bnd (inR rLeg sh 0) g Tθ σ

  -- ⟪L, Φ, R⟫, the source of an entry at the apex list Φ.
  srcAt : Entry → List Tm → Tm
  srcAt e Φ = lstT (entL e ++ Φ ++ entR e)

  -- ⟪L, S, R⟫.
  midAt : Entry → Tm → Tm
  midAt e S = lstT (entL e ++ S ∷ entR e)

  -- ⟪L_g, f, R_g⟫ ; π_g at σ, for f : ⟪Φ⟫ → ∀Δ.Ψ.
  throughLeg : Shape → Ctx → List Tm → Sub → Nat → Entry → Tm → Tm
  throughLeg sh Tθ Φ σ g e f =
    comp (actT (entL e) Φ (allR sh Tθ) (entR e) f)
         (arr ⋆ (srcAt e Φ) (midAt e (allR sh Tθ))) (entT e) (legR sh Tθ g σ)

  ----------------------------------------------------------------------
  -- Side conditions.

  -- An object tag free of Δ.
  objFree : Ty × Tm → Bool
  objFree (A , t) = (A ≈Ty ⋆) ∧ not (mTm 0 t)

  entOK : Nat → Entry → Bool
  entOK ns (ls , (rs , (A , t))) =
    allL objFree ls ∧ allL objFree rs ∧ (A ≈Ty ⋆) ∧ tgtOK ns t

  bodiesOK : List Tm → List Entry → List (Ty × Tm) → Bool
  bodiesOK Φ []       []             = true
  bodiesOK Φ (e ∷ es) ((A , c) ∷ bs) = (A ≈Ty arr ⋆ (srcAt e Φ) (entT e)) ∧ bodiesOK Φ es bs
  bodiesOK Φ _        _              = false

  rkindOK : RKind → Shape → Nat → Nat → RParts → Bool
  rkindOK rAll   sh n y p = (y ==ℕ 0) ∧ (n ==ℕ 0)
  rkindOK rLeg   sh n y p = (y <ℕ lengthL sh) ∧ (n ==ℕ 0)
  rkindOK rLam   sh n y p =
    (y ==ℕ 0) ∧ bodiesOK (mapL snd (RParts.Φ p)) (RParts.ents p) (RParts.rest p)
  rkindOK rBeta  sh n y p =
    (y <ℕ lengthL sh) ∧ bodiesOK (mapL snd (RParts.Φ p)) (RParts.ents p) (RParts.rest p)
  rkindOK rBetaI sh n y p = rkindOK rBeta sh n y p
  rkindOK rEta   sh n y p = (y ==ℕ 0) ∧ etaOK (RParts.rest p)
    where
    etaOK : List (Ty × Tm) → Bool
    etaOK ((A , f) ∷ []) =
      (A ≈Ty arr ⋆ (lstT (mapL snd (RParts.Φ p))) (allR sh (RParts.Tθ p))) ∧ not (mTm 0 f)
    etaOK _ = false
  rkindOK rEtaI  sh n y p = rkindOK rEta sh n y p

  rside : RKind → Shape → Nat → Nat → Ctx → Bool
  rside k sh n y Tel with rparts k sh n Tel
  ... | nothing = false
  ... | just p  =
    not (isNil sh) ∧ boundOK (RParts.Δ p) ∧
    allL (λ { (A , t) → bbTy 0 (RParts.m p) A ∧ bbTm 0 (RParts.m p) t }) (RParts.tags p) ∧
    allL (entOK (sorts (RParts.Δ p))) (RParts.ents p) ∧
    allL objFree (RParts.Φ p) ∧
    rkindOK k sh n y p

  ----------------------------------------------------------------------
  -- Results.

  rargs : RKind → Shape → Nat → Nat → Ctx → Ctx
  rargs k sh n y Tel with rparts k sh n Tel
  ... | nothing = ε
  ... | just p  = go k
    where
    go : RKind → Ctx
    go rLeg   = RParts.Δ p
    go rBeta  = RParts.Δ p
    go rBetaI = RParts.Δ p
    go _      = ε

  rres : RKind → Shape → Nat → Nat → Ctx → Ty
  rres k sh n y Tel with rparts k sh n Tel
  ... | nothing = ⋆
  ... | just p  = go k
    where
    Tθ   = RParts.Tθ p
    Φs   = mapL snd (RParts.Φ p)
    all′ = allR sh Tθ
    σ₀   = bvPre (RParts.m p)

    legTy : Maybe Entry → Ty
    legTy (just e) = arr ⋆ (midAt e all′) (entT e)
    legTy nothing  = ⋆

    -- β_g: ⟪L_g, Λc, R_g⟫ ; π_g ⇒ c_g (d = true) or back.
    betaTy : Bool → Maybe Entry → Maybe (Ty × Tm) → Ty
    betaTy d (just e) (just (_ , c)) =
      let lhs = throughLeg sh Tθ Φs σ₀ y e (bnd (inR rLam sh n) 0 Tel ⟨⟩)
          A   = arr ⋆ (srcAt e Φs) (entT e) in
      if d then arr A lhs c else arr A c lhs
    betaTy d _ _ = ⋆

    -- The bodies ⟪L_i, f, R_i⟫ ; π_i, appended as tags.
    bodyTel : Ctx → Nat → List Entry → Tm → Ctx
    bodyTel acc g []       f = acc
    bodyTel acc g (e ∷ es) f =
      bodyTel (acc ▸ tag (arr ⋆ (srcAt e Φs) (entT e)) (throughLeg sh Tθ Φs σ₀ g e f)) (suc g) es f

    -- η: Λ(⟪L_i, f, R_i⟫ ; π_i)_i ⇒ f (d = true) or back.
    etaTy : Bool → List (Ty × Tm) → Ty
    etaTy d ((_ , f) ∷ []) =
      let lam = bnd (inR rLam sh n) 0 (bodyTel (dropR 1 Tel) 0 (RParts.ents p) f) ⟨⟩
          A   = arr ⋆ (lstT Φs) all′ in
      if d then arr A lam f else arr A f lam
    etaTy d _ = ⋆

    go : RKind → Ty
    go rAll   = ⋆
    go rLeg   = legTy (nth y (RParts.ents p))
    go rLam   = arr ⋆ (lstT Φs) all′
    go rBeta  = betaTy true  (nth y (RParts.ents p)) (nth y (RParts.rest p))
    go rBetaI = betaTy false (nth y (RParts.ents p)) (nth y (RParts.rest p))
    go rEta   = etaTy true  (RParts.rest p)
    go rEtaI  = etaTy false (RParts.rest p)

  ----------------------------------------------------------------------
  -- The interface of the list former and the slot action (residual
  -- BREP's is rside, rargs, rres above).

  lstSide : Nat → Nat → Ctx → Bool
  lstSide k y Tel = (y ==ℕ 0) ∧ isε Tel ∧ not (k ==ℕ 1)

  actSide : Nat → Nat → Nat → Nat → Ctx → Bool
  actSide a n b y Tel = (y ==ℕ 0) ∧ isε Tel ∧ (0 <ℕ a + b)

  actArgs : Nat → Nat → Nat → Ctx
  actArgs a n b = objs (a + n + suc b) ▸ arr ⋆ (lstT (bvRange a n)) (bvar 0 (a + n))

  actRes : Nat → Nat → Nat → Ty
  actRes a n b =
    arr ⋆ (lstT (bvRange 0 a ++ bvRange a n ++ bvRange (a + n + 1) b))
          (lstT (bvRange 0 a ++ bvar 0 (a + n) ∷ bvRange (a + n + 1) b))

------------------------------------------------------------------------
-- The instance at MF, and its interface.

limMF : MF → Maybe P.Ctx
limMF (old b) = limBF b
limMF _       = nothing

lstMF : MF → Maybe Nat
lstMF (lst k) = just k
lstMF _       = nothing

resMF : MF → Maybe Bool
resMF (rsd rAll ((1 , 0) ∷ []) 0) = just true
resMF (rsd rAll ((0 , 1) ∷ []) 0) = just false
resMF _                           = nothing

module MMConstruction (K : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx) where

  open Syntax K MF
  open MMConstructionG K MF _==K_ ==K-sound _==MF_ ==MF-sound old lst act rsd top? shape limMF lstMF resMF public

  mmSide : MF → Nat → Ctx → Bool
  mmSide (old b)     y Tel = side b y Tel
  mmSide (lst k)     y Tel = lstSide k y Tel
  mmSide (act a n b) y Tel = actSide a n b y Tel
  mmSide (rsd k sh n) y Tel = rside k sh n y Tel
  mmSide (dz b)       y Tel = Des.DesConstruction.side K MF dz b y Tel

  mmArgs : MF → Nat → Ctx → Ctx
  mmArgs (old b)      y Tel = args b y Tel
  mmArgs (lst k)      y Tel = objs k
  mmArgs (act a n b)  y Tel = actArgs a n b
  mmArgs (rsd k sh n) y Tel = rargs k sh n y Tel
  mmArgs (dz b)       y Tel = Des.DesConstruction.args K MF dz b y Tel

  mmRes : MF → Nat → Ctx → Ty
  mmRes (old b)      y Tel = res b y Tel
  mmRes (lst k)      y Tel = ⋆
  mmRes (act a n b)  y Tel = actRes a n b
  mmRes (rsd k sh n) y Tel = rres k sh n y Tel
  mmRes (dz b)       y Tel = Des.DesConstruction.res K MF dz b y Tel

------------------------------------------------------------------------
-- The signature.

record MBase : Set₁ where
  field
    K         : Set
    _==K_     : K → K → Bool
    ==K-sound : ∀ k l → T (k ==K l) → k ≡ l
    ty        : K → Syntax.Ty K MF
    Valid     : K → Set
    valid?    : (k : K) → Maybe (Valid k)
    top?      : K → Bool

mmSig : MBase → (P.Ctx → Maybe P.Ctx) → Signature
mmSig b shape = record
  { K         = K
  ; _==K_     = _==K_
  ; ==K-sound = ==K-sound
  ; B         = MF
  ; _==B_     = _==MF_
  ; ==B-sound = ==MF-sound
  ; ty        = ty
  ; Valid     = Valid
  ; valid?    = valid?
  ; bside     = MMConstruction.mmSide K _==K_ ==K-sound top? shape
  ; bargs     = MMConstruction.mmArgs K _==K_ ==K-sound top? shape
  ; bres      = MMConstruction.mmRes K _==K_ ==K-sound top? shape
  }
  where open MBase b
