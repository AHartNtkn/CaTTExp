------------------------------------------------------------------------
-- Ledger F10f (T-init with inv marks; notes/universe-free-principles.md
-- §6a, T-init).
--
-- T-init at n = 0, 1-truncated, for finitary signatures with
-- inv-marked unary operations, such as ℤ = μ(X, z : ⊤ → X, s : X → X inv).
--
-- A signature has base operations o : Op₀, each with a parameter
-- category A₀ o and an arity ar₀ o (as in CaTTExp.Descent.TInit), and a
-- set J of unary, parameter-free operations s_j : X → X carrying the
-- mark `inv`.  J has decidable equality.  A model of the marked
-- signature (an *inv-model*) is an algebra (X, α : P X → X) of the
-- unmarked polynomial functor P X = Σ_o A₀ o × X^(ar₀ o) + Σ_j X,
-- together with, for each j, a functor r_j : X → X and natural
-- isomorphisms id ≅ r_j ∘ s_j and s_j ∘ r_j ≅ id (`InvData`): the
-- 1-truncated reading of "s_j is invertible".  Morphisms are TInit's
-- pseudo algebra maps: InvData is structure, but a pseudo map preserves
-- it up to isomorphism automatically (s_j is an equivalence), so
-- morphisms carry no extra data.  Initiality (`InitialInv`) is TInit's 2-categorical
-- notion restricted to inv-models: every inv-model receives a pseudo
-- map, and any two pseudo endomaps are naturally isomorphic.
--
-- What is machine-checked (`tinit-inv`): if every parameter A₀ o is
-- trunc 0, then the carrier of any initial inv-model is trunc 0.
-- Proof: the category T whose objects are trees over the signature
-- extended by formal inverses s_j⁻ (`Op⁺`), with arrows between two
-- trees the componentwise arrows between their normal forms (adjacent
-- s_j s_j⁻ and s_j⁻ s_j cancelled, `norm`), is trunc 0 (`T-T0`), is an
-- algebra (`βT`), and is an inv-model (`TInv`: the cancellation laws
-- are `FB`, `BF` on normal trees).  For any inv-model μ the
-- interpretation of trees (s_j⁻ ↦ r_j) gives a pseudo algebra map
-- S : T → μ (`SAlg`).  With h : μ → T from initiality, S ∘ h ≅ id by
-- uniqueness, so μ is a retract up to natural isomorphism of the trunc 0
-- category T, hence trunc 0.  No function extensionality is used.
-- The hypothesis is satisfiable: when every A₀ o is trunc 0 (T is
-- defined only under this hypothesis), T itself is an initial inv-model
-- in the sense of `InitialInv`, whose uniqueness clause asks for a
-- natural isomorphism of underlying functors, not an algebra 2-cell
-- (`TC-initial`: existence by `SAlg`; uniqueness because every pseudo
-- endomap h of T has an arrow t → h t, built by induction on t from
-- the square of h and, at s_j⁻, from TInv's η and ε; T is a thin
-- groupoid, so these arrows assemble into a natural isomorphism).
--
-- What is NOT machine-checked:
--   * that INIT's μΔ for a context with inv-marked operations, read in
--     Cat, satisfies `InitialInv` (as for TInit: argued);
--   * inv marks on operations with parameters or arity ≠ 1, and inv
--     marks given by bi-invertibility data rather than by an inverse
--     functor with two natural isomorphisms (in Cat the two readings
--     agree, which is not encoded);
--   * index sets J without decidable equality;
--   * n ≥ 1 (vacuous in 1-categories) and the ω-categorical model.
------------------------------------------------------------------------
module CaTTExp.Descent.TInitInv where

open import CaTTExp.Prelude
open import CaTTExp.Descent.CocartLemmas
open import CaTTExp.Descent.TruncGrpdModel using (l0; T0; Trunc; IsGrpd; Thin; One)
open import CaTTExp.Descent.TInit

data Dec (P : Set) : Set where
  yes : P → Dec P
  no  : ¬ P → Dec P

one-T0 : T0 One
one-T0 = (λ _ → record { inv = tt ; left = refl ; right = refl }) , (λ _ _ → refl)

module InvSig (Op₀ : Set) (A₀ : Op₀ → Cat) (ar₀ : Op₀ → Nat)
              (J : Set) (_≟_ : (j j' : J) → Dec (j ≡ j')) where

  ----------------------------------------------------------------------
  -- The marked signature, read as an unmarked one (OpΣ), and its
  -- extension by formal inverses (Op⁺).

  data OpΣ : Set where
    bop  : Op₀ → OpΣ
    ivop : J → OpΣ

  AΣ : OpΣ → Cat
  AΣ (bop o)  = A₀ o
  AΣ (ivop j) = One

  arΣ : OpΣ → Nat
  arΣ (bop o)  = ar₀ o
  arΣ (ivop j) = 1

  data Op⁺ : Set where
    bop⁺ : Op₀ → Op⁺
    fwd  : J → Op⁺
    bwd  : J → Op⁺

  A⁺ : Op⁺ → Cat
  A⁺ (bop⁺ o) = A₀ o
  A⁺ (fwd j)  = One
  A⁺ (bwd j)  = One

  ar⁺ : Op⁺ → Nat
  ar⁺ (bop⁺ o) = ar₀ o
  ar⁺ (fwd j)  = 1
  ar⁺ (bwd j)  = 1

  module SΣ = Sig OpΣ AΣ arΣ
  module Σ⁺ = Sig Op⁺ A⁺ ar⁺

  open SΣ using (AlgMap; algComp; algId)

  PC : Cat → Cat
  PC X = SΣ.P.PC X

  Pf : ∀ {X Y : Cat} → Functor X Y → Functor (PC X) (PC Y)
  Pf F = SΣ.PF.Pf F
  open Σ⁺ using (Tree; node; THom; TV; W)

  ----------------------------------------------------------------------
  -- Inv-models.

  ιF : ∀ {X : Cat} (j : J) → Functor X (PC X)
  ιF {X} j = record
    { F₀ = λ x → ivop j , tt , (x ∷ [])
    ; F₁ = λ f → refl , (tt , (f , tt))
    ; F-id = refl
    ; F-∘ = λ _ _ → refl }

  sOp : ∀ {X : Cat} (α : Functor (PC X) X) (j : J) → Functor X X
  sOp α j = α ∘F ιF j

  record InvData (X : Cat) (α : Functor (PC X) X) : Set where
    field
      r : J → Functor X X
      η : ∀ j → NatIso idF (r j ∘F sOp α j)
      ε : ∀ j → NatIso (sOp α j ∘F r j) idF

  record InitialInv (μ : Cat) (α : Functor (PC μ) μ) : Set₁ where
    field
      init : ∀ (Y : Cat) (β : Functor (PC Y) Y) → InvData Y β → AlgMap μ α Y β
      uniq : ∀ (h h' : AlgMap μ α μ α) → NatIso (AlgMap.fun h) (AlgMap.fun h')

  ----------------------------------------------------------------------
  -- Normal forms of trees over Op⁺.

  -- The rebuilt nodes use tt for the One parameter (⊤ has eta), and
  -- functors such as rT need not produce normal trees: hom-sets of T
  -- are always compared after `norm`.
  cancF : (j j' : J) → Tree → Dec (j ≡ j') → Tree
  cancF j j' w (yes _) = w
  cancF j j' w (no _)  = node (fwd j) tt (node (bwd j') tt (w ∷ []) ∷ [])

  cancB : (j j' : J) → Tree → Dec (j ≡ j') → Tree
  cancB j j' w (yes _) = w
  cancB j j' w (no _)  = node (bwd j) tt (node (fwd j') tt (w ∷ []) ∷ [])

  -- s_j applied to a normal tree.
  smartF : J → Tree → Tree
  smartF j (node (bop⁺ o) a ts)       = node (fwd j) tt (node (bop⁺ o) a ts ∷ [])
  smartF j (node (fwd j') a ts)       = node (fwd j) tt (node (fwd j') a ts ∷ [])
  smartF j (node (bwd j') a (w ∷ [])) = cancF j j' w (j ≟ j')

  -- s_j⁻ applied to a normal tree.
  smartB : J → Tree → Tree
  smartB j (node (bop⁺ o) a ts)       = node (bwd j) tt (node (bop⁺ o) a ts ∷ [])
  smartB j (node (fwd j') a (w ∷ [])) = cancB j j' w (j ≟ j')
  smartB j (node (bwd j') a ts)       = node (bwd j) tt (node (bwd j') a ts ∷ [])

  mutual
    norm : Tree → Tree
    norm (node (bop⁺ o) a ts)      = node (bop⁺ o) a (normV ts)
    norm (node (fwd j) a (t ∷ [])) = smartF j (norm t)
    norm (node (bwd j) a (t ∷ [])) = smartB j (norm t)

    normV : ∀ {n} → Vec Tree n → Vec Tree n
    normV []       = []
    normV (t ∷ ts) = norm t ∷ normV ts

  -- Normality: no s_j directly above s_j⁻, and no s_j⁻ directly above s_j.
  OKF : J → Tree → Set
  OKF j (node (bop⁺ o) a ts) = ⊤
  OKF j (node (fwd j') a ts) = ⊤
  OKF j (node (bwd j') a ts) = ¬ (j ≡ j')

  OKB : J → Tree → Set
  OKB j (node (bop⁺ o) a ts) = ⊤
  OKB j (node (fwd j') a ts) = ¬ (j ≡ j')
  OKB j (node (bwd j') a ts) = ⊤

  mutual
    Nrm : Tree → Set
    Nrm (node (bop⁺ o) a ts)      = NrmV ts
    Nrm (node (fwd j) a (t ∷ [])) = Nrm t × OKF j t
    Nrm (node (bwd j) a (t ∷ [])) = Nrm t × OKB j t

    NrmV : ∀ {n} → Vec Tree n → Set
    NrmV []       = ⊤
    NrmV (t ∷ ts) = Nrm t × NrmV ts

  smartF-nrm : ∀ j v → Nrm v → Nrm (smartF j v)
  smartF-nrm j (node (bop⁺ o) a ts) n = n , tt
  smartF-nrm j (node (fwd j') a (w ∷ [])) n = n , tt
  smartF-nrm j (node (bwd j') a (w ∷ [])) n = go (j ≟ j')
    where
    go : (d : Dec (j ≡ j')) → Nrm (cancF j j' w d)
    go (yes _) = fst n
    go (no q)  = n , q

  smartB-nrm : ∀ j v → Nrm v → Nrm (smartB j v)
  smartB-nrm j (node (bop⁺ o) a ts) n = n , tt
  smartB-nrm j (node (fwd j') a (w ∷ [])) n = go (j ≟ j')
    where
    go : (d : Dec (j ≡ j')) → Nrm (cancB j j' w d)
    go (yes _) = fst n
    go (no q)  = n , q
  smartB-nrm j (node (bwd j') a (w ∷ [])) n = n , tt

  mutual
    norm-nrm : ∀ t → Nrm (norm t)
    norm-nrm (node (bop⁺ o) a ts)      = normV-nrm ts
    norm-nrm (node (fwd j) a (t ∷ [])) = smartF-nrm j (norm t) (norm-nrm t)
    norm-nrm (node (bwd j) a (t ∷ [])) = smartB-nrm j (norm t) (norm-nrm t)

    normV-nrm : ∀ {n} (ts : Vec Tree n) → NrmV (normV ts)
    normV-nrm []       = tt
    normV-nrm (t ∷ ts) = norm-nrm t , normV-nrm ts

  -- Cancellation on normal trees.
  cancF-self : ∀ j w → cancF j j w (j ≟ j) ≡ w
  cancF-self j w with j ≟ j
  ... | yes _ = refl
  ... | no q  = ⊥-elim (q refl)

  cancB-self : ∀ j w → cancB j j w (j ≟ j) ≡ w
  cancB-self j w with j ≟ j
  ... | yes _ = refl
  ... | no q  = ⊥-elim (q refl)

  smartF-ok : ∀ j w → OKF j w → smartF j w ≡ node (fwd j) tt (w ∷ [])
  smartF-ok j (node (bop⁺ o) a ts) _ = refl
  smartF-ok j (node (fwd j') a ts) _ = refl
  smartF-ok j (node (bwd j') a (w ∷ [])) ok = go (j ≟ j')
    where
    go : (d : Dec (j ≡ j')) → cancF j j' w d ≡ node (fwd j) tt (node (bwd j') a (w ∷ []) ∷ [])
    go (yes p) = ⊥-elim (ok p)
    go (no _)  = refl

  smartB-ok : ∀ j w → OKB j w → smartB j w ≡ node (bwd j) tt (w ∷ [])
  smartB-ok j (node (bop⁺ o) a ts) _ = refl
  smartB-ok j (node (fwd j') a (w ∷ [])) ok = go (j ≟ j')
    where
    go : (d : Dec (j ≡ j')) → cancB j j' w d ≡ node (bwd j) tt (node (fwd j') a (w ∷ []) ∷ [])
    go (yes p) = ⊥-elim (ok p)
    go (no _)  = refl
  smartB-ok j (node (bwd j') a ts) _ = refl

  FB : ∀ j v → Nrm v → smartF j (smartB j v) ≡ v
  FB j (node (bop⁺ o) a ts) _ = cancF-self j _
  FB j (node (fwd j') a (w ∷ [])) n = go (j ≟ j')
    where
    go : (d : Dec (j ≡ j')) → smartF j (cancB j j' w d) ≡ node (fwd j') a (w ∷ [])
    go (yes refl) = smartF-ok j w (snd n)
    go (no _)     = cancF-self j _
  FB j (node (bwd j') a (w ∷ [])) _ = cancF-self j _

  BF : ∀ j v → Nrm v → smartB j (smartF j v) ≡ v
  BF j (node (bop⁺ o) a ts) _ = cancB-self j _
  BF j (node (fwd j') a (w ∷ [])) _ = cancB-self j _
  BF j (node (bwd j') a (w ∷ [])) n = go (j ≟ j')
    where
    go : (d : Dec (j ≡ j')) → smartB j (cancF j j' w d) ≡ node (bwd j') a (w ∷ [])
    go (yes refl) = smartB-ok j w (snd n)
    go (no _)     = cancB-self j _

  ----------------------------------------------------------------------
  -- Arrows between normal forms.

  private
    module W = Cat W

  cancFH : ∀ j j' (d : Dec (j ≡ j')) {w w'} (g : THom w w')
         → THom (cancF j j' w d) (cancF j j' w' d)
  cancFH j j' (yes _) g = g
  cancFH j j' (no _)  g = refl , (tt , ((refl , (tt , (g , tt))) , tt))

  cancBH : ∀ j j' (d : Dec (j ≡ j')) {w w'} (g : THom w w')
         → THom (cancB j j' w d) (cancB j j' w' d)
  cancBH j j' (yes _) g = g
  cancBH j j' (no _)  g = refl , (tt , ((refl , (tt , (g , tt))) , tt))

  smartFH : ∀ j {v v'} → THom v v' → THom (smartF j v) (smartF j v')
  smartFH j {node (bop⁺ o) a ts} {node .(bop⁺ o) b us} (refl , p) = refl , (tt , ((refl , p) , tt))
  smartFH j {node (fwd j') a ts} {node .(fwd j') b us} (refl , p) = refl , (tt , ((refl , p) , tt))
  smartFH j {node (bwd j') a (w ∷ [])} {node .(bwd j') b (w' ∷ [])} (refl , (_ , (g , tt))) =
    cancFH j j' (j ≟ j') g

  smartBH : ∀ j {v v'} → THom v v' → THom (smartB j v) (smartB j v')
  smartBH j {node (bop⁺ o) a ts} {node .(bop⁺ o) b us} (refl , p) = refl , (tt , ((refl , p) , tt))
  smartBH j {node (fwd j') a (w ∷ [])} {node .(fwd j') b (w' ∷ [])} (refl , (_ , (g , tt))) =
    cancBH j j' (j ≟ j') g
  smartBH j {node (bwd j') a ts} {node .(bwd j') b us} (refl , p) = refl , (tt , ((refl , p) , tt))

  eqH : ∀ {v v'} → v ≡ v' → THom v v'
  eqH {v} refl = Cat.id W {v}

  ----------------------------------------------------------------------
  -- The category T and its inv-model structure.

  module _ (par : ∀ o → T0 (A₀ o)) where

    par⁺ : ∀ i → T0 (A⁺ i)
    par⁺ (bop⁺ o) = par o
    par⁺ (fwd j)  = one-T0
    par⁺ (bwd j)  = one-T0

    wthin : ∀ {v v'} (f g : THom v v') → f ≡ g
    wthin {v} {v'} = Σ⁺.W-thin par⁺ {v} {v'}

    TC : Cat
    TC = record
      { Ob = Tree
      ; Hom = λ t u → THom (norm t) (norm u)
      ; id = λ {t} → W.id {norm t}
      ; _∘_ = λ {s} {t} {u} g f → W._∘_ {norm s} {norm t} {norm u} g f
      ; idl = λ {s} {t} f → W.idl {norm s} {norm t} f
      ; idr = λ {s} {t} f → W.idr {norm s} {norm t} f
      ; assoc = λ {r} {s} {t} {u} h g f → W.assoc {norm r} {norm s} {norm t} {norm u} h g f }

    private
      module Tm = Cat TC
      module VT = V TC

    T-T0 : T0 TC
    T-T0 = (λ {s} {t} f → record
              { inv = Cat.IsIso.inv (Σ⁺.W-grpd par⁺ {norm s} {norm t} f)
              ; left = wthin {norm s} {norm s} _ _
              ; right = wthin {norm t} {norm t} _ _ })
         , (λ {s} {t} f g → wthin {norm s} {norm t} f g)

    convV : ∀ {n} {ts us : Vec Tree n} → VT.VH ts us → TV (normV ts) (normV us)
    convV {ts = []}     {[]}     _        = tt
    convV {ts = _ ∷ ts} {_ ∷ us} (f , fs) = f , convV {ts = ts} {us} fs

    βT₀ : SΣ.P.POb TC → Tree
    βT₀ (bop o , a , ts)  = node (bop⁺ o) a ts
    βT₀ (ivop j , a , ts) = node (fwd j) a ts

    βT₁ : ∀ {x y} → SΣ.P.PHom TC x y → Tm.Hom (βT₀ x) (βT₀ y)
    βT₁ {bop o , a , ts} {.(bop o) , b , us} (refl , (u , fs)) = refl , (u , convV {ts = ts} {us} fs)
    βT₁ {ivop j , a , t ∷ []} {.(ivop j) , b , u ∷ []} (refl , (_ , (f , tt))) = smartFH j f

    βT : Functor (PC TC) TC
    βT = record
      { F₀ = βT₀ ; F₁ = λ {x} {y} → βT₁ {x} {y}
      ; F-id = λ {x} → wthin {norm (βT₀ x)} {norm (βT₀ x)} _ _
      ; F-∘ = λ {x} {y} {z} _ _ → wthin {norm (βT₀ x)} {norm (βT₀ z)} _ _ }

    rT : J → Functor TC TC
    rT j = record
      { F₀ = λ t → node (bwd j) tt (t ∷ [])
      ; F₁ = λ {t} {u} f → smartBH j {norm t} {norm u} f
      ; F-id = λ {t} → wthin {smartB j (norm t)} {smartB j (norm t)} _ _
      ; F-∘ = λ {t} {_} {u} _ _ → wthin {smartB j (norm t)} {smartB j (norm u)} _ _ }

    T-grpd : IsGrpd TC
    T-grpd = fst T-T0

    TInv : InvData TC βT
    TInv = record
      { r = rT
      ; η = λ j → record
          { θ = λ t → eqH (sym (BF j (norm t) (norm-nrm t)))
          ; θ-iso = λ t → T-grpd {t} {node (bwd j) tt (node (fwd j) tt (t ∷ []) ∷ [])} _
          ; nat = λ {t} {u} _ → wthin {norm t} {smartB j (smartF j (norm u))} _ _ }
      ; ε = λ j → record
          { θ = λ t → eqH (FB j (norm t) (norm-nrm t))
          ; θ-iso = λ t → T-grpd {node (fwd j) tt (node (bwd j) tt (t ∷ []) ∷ [])} {t} _
          ; nat = λ {t} {u} _ → wthin {smartF j (smartB j (norm t))} {norm u} _ _ } }

    --------------------------------------------------------------------
    -- Interpretation of T in an inv-model: a pseudo algebra map.

    module Interp (μ : Cat) (α : Functor (PC μ) μ) (μi : InvData μ α) where
      private
        module μ = Cat μ
        module α = Functor α
        module Vμ = V μ
        module μi = InvData μi
        R : J → Functor μ μ
        R = μi.r
        module R j = Functor (R j)
        P⁺ = Σ⁺.P.PC μ

      -- The algebra for the extended signature: s_j⁻ ↦ r_j.
      α⁺₀ : Σ⁺.P.POb μ → μ.Ob
      α⁺₀ (bop⁺ o , a , xs)    = α.F₀ (bop o , a , xs)
      α⁺₀ (fwd j , a , xs)     = α.F₀ (ivop j , a , xs)
      α⁺₀ (bwd j , a , x ∷ []) = R.F₀ j x

      α⁺₁ : ∀ {x y} → Σ⁺.P.PHom μ x y → μ.Hom (α⁺₀ x) (α⁺₀ y)
      α⁺₁ {bop⁺ o , a , xs} {.(bop⁺ o) , b , ys} (refl , p) = α.F₁ {bop o , a , xs} {bop o , b , ys} (refl , p)
      α⁺₁ {fwd j , a , xs} {.(fwd j) , b , ys} (refl , p) = α.F₁ {ivop j , a , xs} {ivop j , b , ys} (refl , p)
      α⁺₁ {bwd j , a , x ∷ []} {.(bwd j) , b , y ∷ []} (refl , (_ , (f , tt))) = R.F₁ j f

      α⁺-id : ∀ {x} → α⁺₁ {x} {x} (Cat.id P⁺ {x}) ≡ μ.id
      α⁺-id {bop⁺ o , a , xs}    = α.F-id {bop o , a , xs}
      α⁺-id {fwd j , a , xs}     = α.F-id {ivop j , a , xs}
      α⁺-id {bwd j , a , x ∷ []} = R.F-id j

      α⁺-∘ : ∀ {x y z} (g : Σ⁺.P.PHom μ y z) (f : Σ⁺.P.PHom μ x y)
           → α⁺₁ {x} {z} (Cat._∘_ P⁺ {x} {y} {z} g f) ≡ α⁺₁ {y} {z} g μ.∘ α⁺₁ {x} {y} f
      α⁺-∘ {bop⁺ o , a , xs} {.(bop⁺ o) , b , ys} {.(bop⁺ o) , c , zs} (refl , g) (refl , f) =
        α.F-∘ {bop o , a , xs} {bop o , b , ys} {bop o , c , zs} (refl , g) (refl , f)
      α⁺-∘ {fwd j , a , xs} {.(fwd j) , b , ys} {.(fwd j) , c , zs} (refl , g) (refl , f) =
        α.F-∘ {ivop j , a , xs} {ivop j , b , ys} {ivop j , c , zs} (refl , g) (refl , f)
      α⁺-∘ {bwd j , a , x ∷ []} {.(bwd j) , b , y ∷ []} {.(bwd j) , c , z ∷ []}
           (refl , (_ , (g , tt))) (refl , (_ , (f , tt))) = R.F-∘ j g f

      α⁺ : Functor P⁺ μ
      α⁺ = record { F₀ = α⁺₀ ; F₁ = λ {x} {y} → α⁺₁ {x} {y}
                  ; F-id = λ {x} → α⁺-id {x} ; F-∘ = λ {x} {y} {z} → α⁺-∘ {x} {y} {z} }

      module K = Σ⁺.S μ α⁺
      K₀ = K.s₀
      K₁ : ∀ {s t} → THom s t → μ.Hom (K₀ s) (K₀ t)
      K₁ {s} {t} = K.s₁ {s} {t}

      SF : Functor TC μ
      SF = record
        { F₀ = λ t → K₀ (norm t)
        ; F₁ = λ {t} {u} f → K₁ {norm t} {norm u} f
        ; F-id = λ {t} → K.s-id {norm t}
        ; F-∘ = λ {s} {t} {u} g f → K.s-∘ {norm s} {norm t} {norm u} g f }

      -- Components of the square S ∘ βT ≅ α ∘ Pf S.

      smn : ∀ {n} (ts : Vec Tree n) → Vμ.VH (K.smap (normV ts)) (vmap (λ t → K₀ (norm t)) ts)
      smn []       = tt
      smn (t ∷ ts) = μ.id , smn ts

      smn⁻ : ∀ {n} (ts : Vec Tree n) → Vμ.VH (vmap (λ t → K₀ (norm t)) ts) (K.smap (normV ts))
      smn⁻ []       = tt
      smn⁻ (t ∷ ts) = μ.id , smn⁻ ts

      smn-l : ∀ {n} (ts : Vec Tree n)
            → Vμ.v∘ {xs = K.smap (normV ts)} {vmap (λ t → K₀ (norm t)) ts} {K.smap (normV ts)} (smn⁻ ts) (smn ts) ≡ Vμ.vid
      smn-l []       = refl
      smn-l (t ∷ ts) = cong₂ _,_ (μ.idl _) (smn-l ts)

      smn-r : ∀ {n} (ts : Vec Tree n)
            → Vμ.v∘ {xs = vmap (λ t → K₀ (norm t)) ts} {K.smap (normV ts)} {vmap (λ t → K₀ (norm t)) ts} (smn ts) (smn⁻ ts) ≡ Vμ.vid
      smn-r []       = refl
      smn-r (t ∷ ts) = cong₂ _,_ (μ.idl _) (smn-r ts)

      θC : ∀ j j' w (d : Dec (j ≡ j'))
         → μ.Hom (K₀ (cancF j j' w d)) (α.F₀ (ivop j , tt , K₀ (node (bwd j') tt (w ∷ [])) ∷ []))
      θC j .j w (yes refl) = Cat.IsIso.inv (NatIso.θ-iso (μi.ε j) (K₀ w))
      θC j j' w (no _)     = μ.id

      θC-iso : ∀ j j' w (d : Dec (j ≡ j')) → μ.IsIso (θC j j' w d)
      θC-iso j .j w (yes refl) = CR.inv-iso μ (NatIso.θ-iso (μi.ε j) (K₀ w))
      θC-iso j j' w (no _)     = CR.id-iso μ

      θF : ∀ j v → μ.Hom (K₀ (smartF j v)) (α.F₀ (ivop j , tt , K₀ v ∷ []))
      θF j (node (bop⁺ o) a ts)       = μ.id
      θF j (node (fwd j') a ts)       = μ.id
      θF j (node (bwd j') a (w ∷ [])) = θC j j' w (j ≟ j')

      θF-iso : ∀ j v → μ.IsIso (θF j v)
      θF-iso j (node (bop⁺ o) a ts)       = CR.id-iso μ
      θF-iso j (node (fwd j') a ts)       = CR.id-iso μ
      θF-iso j (node (bwd j') a (w ∷ [])) = θC-iso j j' w (j ≟ j')

      natC : ∀ j j' (d : Dec (j ≡ j')) {w w'} (h : THom w w')
           → θC j j' w' d μ.∘ K₁ (cancFH j j' d h)
             ≡ α.F₁ {ivop j , tt , K₀ (node (bwd j') tt (w ∷ [])) ∷ []}
                    {ivop j , tt , K₀ (node (bwd j') tt (w' ∷ [])) ∷ []}
                    (refl , (tt , (R.F₁ j' (K₁ h) , tt)))
               μ.∘ θC j j' w d
      natC j .j (yes refl) {w} {w'} h = NatIso.nat (ni-inv (μi.ε j)) (K₁ {w} {w'} h)
      natC j j' (no _) h = trans (μ.idl _) (sym (μ.idr _))

      natF : ∀ j {v v'} (g : THom v v')
           → θF j v' μ.∘ K₁ (smartFH j g)
             ≡ α.F₁ {ivop j , tt , K₀ v ∷ []} {ivop j , tt , K₀ v' ∷ []} (refl , (tt , (K₁ g , tt)))
               μ.∘ θF j v
      natF j {node (bop⁺ o) a ts} {node .(bop⁺ o) b us} (refl , p) = trans (μ.idl _) (sym (μ.idr _))
      natF j {node (fwd j') a ts} {node .(fwd j') b us} (refl , p) = trans (μ.idl _) (sym (μ.idr _))
      natF j {node (bwd j') a (w ∷ [])} {node .(bwd j') b (w' ∷ [])} (refl , (_ , (h , tt))) =
        natC j j' (j ≟ j') h

      θS₀ : ∀ x → μ.Hom (Functor.F₀ (SF ∘F βT) x) (Functor.F₀ (α ∘F Pf SF) x)
      θS₀ (bop o , a , ts)       = α.F₁ {bop o , a , K.smap (normV ts)} {bop o , a , vmap (λ t → K₀ (norm t)) ts}
                                        (refl , (Cat.id (A₀ o) , smn ts))
      θS₀ (ivop j , a , t ∷ []) = θF j (norm t)

      θS-iso : ∀ x → μ.IsIso (θS₀ x)
      θS-iso (bop o , a , ts) = F-iso α {bop o , a , K.smap (normV ts)} {bop o , a , vmap (λ t → K₀ (norm t)) ts}
        (record { inv = refl , (Cat.id (A₀ o) , smn⁻ ts)
                ; left = cong (λ q → refl , q) (cong₂ _,_ (Cat.idl (A₀ o) _) (smn-l ts))
                ; right = cong (λ q → refl , q) (cong₂ _,_ (Cat.idl (A₀ o) _) (smn-r ts)) })
      θS-iso (ivop j , a , t ∷ []) = θF-iso j (norm t)

      vnS : ∀ {n} {ts us : Vec Tree n} (fs : VT.VH ts us)
          → Vμ.v∘ {xs = K.smap (normV ts)} {K.smap (normV us)} {vmap (λ t → K₀ (norm t)) us}
                  (smn us) (K.sV {ss = normV ts} {normV us} (convV {ts = ts} {us} fs))
            ≡ Vμ.v∘ {xs = K.smap (normV ts)} {vmap (λ t → K₀ (norm t)) ts} {vmap (λ t → K₀ (norm t)) us}
                  (SΣ.PF.vF SF {xs = ts} {us} fs) (smn ts)
      vnS {ts = []}     {[]}     _        = refl
      vnS {ts = t ∷ ts} {u ∷ us} (f , fs) =
        cong₂ _,_ (trans (μ.idl _) (sym (μ.idr _))) (vnS {ts = ts} {us} fs)

      natS : ∀ {x y} (f : SΣ.P.PHom TC x y)
           → θS₀ y μ.∘ Functor.F₁ (SF ∘F βT) {x} {y} f ≡ Functor.F₁ (α ∘F Pf SF) {x} {y} f μ.∘ θS₀ x
      natS {bop o , a , ts} {.(bop o) , b , us} (refl , (u , fs)) =
        trans (sym (α.F-∘ {bop o , a , K.smap (normV ts)} {bop o , b , K.smap (normV us)}
                          {bop o , b , vmap (λ t → K₀ (norm t)) us}
                          (refl , (Cat.id (A₀ o) , smn us)) (refl , (u , K.sV {ss = normV ts} {normV us} (convV {ts = ts} {us} fs)))))
        (trans (cong (λ q → α.F₁ {bop o , a , K.smap (normV ts)} {bop o , b , vmap (λ t → K₀ (norm t)) us} (refl , q))
                     (cong₂ _,_ (trans (Cat.idl (A₀ o) u) (sym (Cat.idr (A₀ o) u))) (vnS {ts = ts} {us} fs)))
               (α.F-∘ {bop o , a , K.smap (normV ts)} {bop o , a , vmap (λ t → K₀ (norm t)) ts}
                      {bop o , b , vmap (λ t → K₀ (norm t)) us}
                      (refl , (u , SΣ.PF.vF SF {xs = ts} {us} fs)) (refl , (Cat.id (A₀ o) , smn ts))))
      natS {ivop j , a , t ∷ []} {.(ivop j) , b , u ∷ []} (refl , (_ , (f , tt))) = natF j {norm t} {norm u} f

      SAlg : AlgMap TC βT μ α
      SAlg = record
        { fun = SF
        ; sq = record { θ = θS₀ ; θ-iso = θS-iso ; nat = λ {x} {y} f → natS {x} {y} f } }

    --------------------------------------------------------------------
    -- T-init with inv marks at n = 0.

    tinit-inv : ∀ (μ : Cat) (α : Functor (PC μ) μ) → InvData μ α → InitialInv μ α → Trunc μ l0
    tinit-inv μ α μi ini = grpd , thin
      where
      module μ = Cat μ
      open CR μ
      module I = InitialInv ini
      module SI = Interp μ α μi
      hA : AlgMap μ α TC βT
      hA = I.init TC βT TInv
      shA : AlgMap μ α μ α
      shA = algComp SI.SAlg hA
      H = AlgMap.fun hA
      module H = Functor H
      module SF = Functor SI.SF
      ν : NatIso (AlgMap.fun shA) idF
      ν = I.uniq shA (algId α)
      module ν = NatIso ν

      rep : ∀ {x y} (f : μ.Hom x y) → f ≡ (ν.θ y μ.∘ SF.F₁ {H.F₀ x} {H.F₀ y} (H.F₁ f)) μ.∘ μ.IsIso.inv (ν.θ-iso x)
      rep {x} {y} f = conj (ν.θ-iso x) (ν.nat {x} {y} f)

      thin : Thin μ
      thin {x} {y} f g =
        trans (rep f)
          (trans (cong (λ k → (ν.θ y μ.∘ SF.F₁ {H.F₀ x} {H.F₀ y} k) μ.∘ μ.IsIso.inv (ν.θ-iso x))
                       (snd T-T0 {H.F₀ x} {H.F₀ y} (H.F₁ f) (H.F₁ g)))
                 (sym (rep g)))

      grpd : IsGrpd μ
      grpd {x} {y} f =
        subst μ.IsIso (sym (rep f))
          (iso-∘ (iso-∘ (ν.θ-iso y) (F-iso SI.SF {H.F₀ x} {H.F₀ y} (T-grpd {H.F₀ x} {H.F₀ y} (H.F₁ f))))
                 (inv-iso (ν.θ-iso x)))

    --------------------------------------------------------------------
    -- The hypothesis is satisfiable: T is an initial inv-model.

    private
      cmp : ∀ x y z → Tm.Hom y z → Tm.Hom x y → Tm.Hom x z
      cmp x y z g f = Tm._∘_ {x} {y} {z} g f

      iv : ∀ x y → Tm.Hom x y → Tm.Hom y x
      iv x y f = Cat.IsIso.inv (T-grpd {x} {y} f)

    module Ends (h : AlgMap TC βT TC βT) where
      private
        H = AlgMap.fun h
        module H = Functor H
        module sq = NatIso (AlgMap.sq h)
        module TI = InvData TInv
        H₀ = H.F₀
        H₁ : ∀ x y → Tm.Hom x y → Tm.Hom (H₀ x) (H₀ y)
        H₁ x y f = H.F₁ {x} {y} f
        sT : J → Tree → Tree
        sT j t = node (fwd j) tt (t ∷ [])
        rT₀ : J → Tree → Tree
        rT₀ j t = node (bwd j) tt (t ∷ [])

      mutual
        -- An arrow t → H t, by induction on t.
        toH : ∀ t → Tm.Hom t (H₀ t)
        toH (node (bop⁺ o) a ts) =
          cmp (node (bop⁺ o) a ts) (node (bop⁺ o) a (vmap H₀ ts)) (H₀ (node (bop⁺ o) a ts))
            (iv (H₀ (node (bop⁺ o) a ts)) (node (bop⁺ o) a (vmap H₀ ts)) (sq.θ (bop o , a , ts)))
            (βT₁ {bop o , a , ts} {bop o , a , vmap H₀ ts} (refl , (Cat.id (A₀ o) , toHV ts)))
        toH (node (fwd j) a (t ∷ [])) =
          cmp (sT j t) (sT j (H₀ t)) (H₀ (sT j t))
            (iv (H₀ (sT j t)) (sT j (H₀ t)) (sq.θ (ivop j , tt , t ∷ [])))
            (βT₁ {ivop j , tt , t ∷ []} {ivop j , tt , H₀ t ∷ []} (refl , (tt , (toH t , tt))))
        toH (node (bwd j) a (t ∷ [])) =
          cmp u (rT₀ j (sT j u)) (H₀ u)
            (cmp (rT₀ j (sT j u)) (rT₀ j (sT j (H₀ u))) (H₀ u)
               (iv (H₀ u) (rT₀ j (sT j (H₀ u))) (NatIso.θ (TI.η j) (H₀ u)))
               (Functor.F₁ (rT j) {sT j u} {sT j (H₀ u)} f))
            (NatIso.θ (TI.η j) u)
          where
          u = rT₀ j t
          -- s u → t → H t → H (s u) → s (H u)
          f : Tm.Hom (sT j u) (sT j (H₀ u))
          f = cmp (sT j u) (H₀ (sT j u)) (sT j (H₀ u))
                (sq.θ (ivop j , tt , u ∷ []))
                (cmp (sT j u) (H₀ t) (H₀ (sT j u))
                   (H₁ t (sT j u) (iv (sT j u) t (NatIso.θ (TI.ε j) t)))
                   (cmp (sT j u) t (H₀ t) (toH t) (NatIso.θ (TI.ε j) t)))

        toHV : ∀ {n} (ts : Vec Tree n) → VT.VH ts (vmap H₀ ts)
        toHV []       = tt
        toHV (t ∷ ts) = toH t , toHV ts

    TC-initial : InitialInv TC βT
    TC-initial = record
      { init = λ Y β Yi → Interp.SAlg Y β Yi
      ; uniq = λ h h' →
          let module E = Ends h ; module E' = Ends h' in record
          { θ = λ t → cmp (Functor.F₀ (AlgMap.fun h) t) t (Functor.F₀ (AlgMap.fun h') t)
                          (E'.toH t) (iv t (Functor.F₀ (AlgMap.fun h) t) (E.toH t))
          ; θ-iso = λ t → T-grpd {Functor.F₀ (AlgMap.fun h) t} {Functor.F₀ (AlgMap.fun h') t} _
          ; nat = λ {x} {y} _ → wthin {norm (Functor.F₀ (AlgMap.fun h) x)} {norm (Functor.F₀ (AlgMap.fun h') y)} _ _ } }
