------------------------------------------------------------------------
-- SUB, comprehension of an object on its cells by a closed level
-- profile (spec §6.9, ledger S64(c⁗)(ii′); notes/groupoid-core.md §2),
-- as binder heads beside FULL (CaTTExp.Binder.Full), on the shared
-- comprehension syntax (CaTTExp.Binder.Comprehension). The groupoid
-- core is the profile with no restricted level and an inv tail.
--
-- The rule. Over Γ: an object L, the terminal object T (a constant
-- with `top?`), and a profile π = (ms₁, …, ms_n; τ), τ ∈ {[], [inv]}.
-- The profile is carried by telescope entries: ms_j on an entry of
-- type tag ⋆ T (j = 1 … n), then τ on an entry of type tag ⋆ L. Closed
-- profiles here: every ms_j and τ a sublist of [inv] (`inv` is closed
-- by (COH); other marks would need a closure certificate, not encoded).
--
--   former   telescope                         type
--   sub      T, L, π                           ⋆                      (SUB-form)
--   ι        T, L, π                           sub → L                (SUB-form)
--   intro    T, L, π, W, h, D₁, ρ₁, …, Dₙ, ρₙ,   W → sub                (SUB-uni)
--            [X, D_{n+1}, ρ_{n+1}]
--   ε, ε⁻    (as intro)                        ι ∘ ⟨h⟩ ⇒ h and back   (SUB-uni)
--   η, η⁻    T, L, π, W, f                     ⟨ι ∘ f⟩ ⇒ f and back   (SUB-η)
--   mk_n     (⋆)^ms                            as in Comprehension
--
-- SUB-uni's premises are telescope entries typed by the KERNEL's mark
-- parameter (as FULL's, through the mark ascription mk):
--   * level j ≤ n: D_j is a generic j-cell α of W (a disk of depth j
--     over the maps T → W, over a generic boundary), and
--     ρ_j := tag A (mk^{ms_j}(α ▹ h)), the right whisker of α by h;
--   * tail (τ = [inv]): a generic object X, D_{n+1} a generic
--     level-(n+1) cell α of 𝒦(X, W), and ρ_{n+1} := tag A (mk^{[inv]}(α ▹ h)).
--
-- (SUB-mark) and the tail's use rule are one clause on arbitrary terms
-- (`subMarksOf`, for MarksBG's term hook): a whisker α ▹ v, with v the
-- ι of a sub or a composite ending in one, gets
--   * ms_j when α is a level-j cell (1 ≤ j ≤ n) of 𝒦(T, –) (a cell of
--     points: the domain T is checked);
--   * inv when α is a level-j cell with j ≥ n + 1 and τ = [inv], over
--     any domain (sound: α ▹ f lies in Sub, which is grpd_{n+1}
--     (SUB-grpd), and whiskering by ι keeps inv).
-- (SUB-grpd) is a former mark: an occurrence of sub with τ = [inv]
-- carries grpd_{n+1} (`subFormerMarks`).
--
-- Scope and honesty notes.
--   * intro, ε, ε⁻ are on maps only: the (higher) clause (k-cells
--     between maps, premises at W ⊗ Dᵏ) is not encoded. η, η⁻ are on
--     maps; the inverse laws are not encoded.
--   * BinderLaws for this interface and TermStable for `subMarksOf`
--     (hence MarkSub/MarkRen for a SUB kernel) are not proved; the
--     certified checker (CaTTExp.Binder.CheckWith) is sound for any
--     interface and mark function, which is what the examples use.
--   * Only built-in closed marks (sublists of [inv]) are accepted.
--   * SUB-η's result type mentions ⟨ι ∘ f⟩, whose premises are not
--     judged when η is typed (the checker does not check result types);
--     that they hold is the tail's use rule / SUB-mark through the term
--     hook, tested in SubOnlyExamples by typing ⟨f ; ι⟩ itself.
--   * When L is syntactically T, the profile cannot be read (the first
--     profile entry is taken for the tail), so Sub(⊤; π) with n ≥ 1 is
--     not expressible. A limit of expressiveness, not of soundness.
--   * The instance must give `top?` true only on terminal objects.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Comprehension using (module Comprehension)

module CaTTExp.Binder.Sub where

------------------------------------------------------------------------
-- Formers.

data SKind : Set where
  sSub sIota sIntro sEps sEpsI sEta sEtaI sMk : SKind

scode : SKind → Nat
scode sSub   = 0
scode sIota  = 1
scode sIntro = 2
scode sEps   = 3
scode sEpsI  = 4
scode sEta   = 5
scode sEtaI  = 6
scode sMk    = 7

_==S_ : SKind → SKind → Bool
a ==S b = scode a ==ℕ scode b

==S-sound : ∀ a b → T (a ==S b) → a ≡ b
==S-sound sSub   sSub   _ = refl
==S-sound sIota  sIota  _ = refl
==S-sound sIntro sIntro _ = refl
==S-sound sEps   sEps   _ = refl
==S-sound sEpsI  sEpsI  _ = refl
==S-sound sEta   sEta   _ = refl
==S-sound sEtaI  sEtaI  _ = refl
==S-sound sMk    sMk    _ = refl

==S-refl : ∀ k → T (k ==S k)
==S-refl k = ==ℕ-refl (scode k)

------------------------------------------------------------------------

module SubConstruction (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c)
  (inj : SKind → B) (top? : K → Bool) where

  open Syntax K B
  open Comprehension K B _==K_ ==K-sound _==B_ ==B-sound (inj sMk) public
  open Equality _==K_ ==K-sound _==B_ ==B-sound using () renaming (_==Ty_ to _≈Ty_; _==Tm_ to _≈Tm_; _==Ctx_ to _≈Ctx_)

  isTop : Tm → Bool
  isTop (cst k) = top? k
  isTop _       = false

  -- a closed built-in mark list: a sublist of [inv]
  closedMs : List Mark → Bool
  closedMs []           = true
  closedMs (minv ∷ ms) = closedMs ms
  closedMs _            = false

  isInvTail : List Mark → Bool
  isInvTail ms = minv ∈M ms

  ----------------------------------------------------------------------
  -- The base telescope T, L, π.

  record Base : Set where
    constructor base
    field
      Tob Lob : Tm
      prof    : List (List Mark)   -- ms₁ … msₙ
      tail    : List Mark          -- [] or [inv]
      size    : Nat                -- number of entries: 3 + n

  nOf : Base → Nat
  nOf b = len′ (Base.prof b)
    where
    len′ : List (List Mark) → Nat
    len′ []       = 0
    len′ (_ ∷ xs) = suc (len′ xs)

  -- the profile entries after T, L: (ms, tag ⋆ T)…, then (τ, tag ⋆ L);
  -- returns the profile, the tail, and the remaining entries.
  readProf : Tm → Tm → List (List Mark × Ty)
           → Maybe (List (List Mark) × List Mark × List (List Mark × Ty))
  readProf T′ L′ [] = nothing
  readProf T′ L′ ((ms , A) ∷ es) =
    if A ≈Ty tag ⋆ L′ then just ([] , ms , es)
    else if A ≈Ty tag ⋆ T′ then
      (readProf T′ L′ es >>= λ { (ps , τ , rest) → just (ms ∷ ps , τ , rest) })
    else nothing

  lenE : ∀ {X : Set} → List X → Nat
  lenE []       = 0
  lenE (_ ∷ xs) = suc (lenE xs)

  allL : ∀ {X : Set} → (X → Bool) → List X → Bool
  allL f []       = true
  allL f (x ∷ xs) = f x ∧ allL f xs

  baseE : List (List Mark × Ty) → Maybe (Base × List (List Mark × Ty))
  baseE (([] , tT) ∷ ([] , tL) ∷ es) with untag tT | untag tL
  ... | just (⋆ , T′) | just (⋆ , L′) with readProf T′ L′ es
  ...   | just (ps , τ , rest) =
    if isTop T′ ∧ overΓ L′ ∧ allL closedMs ps ∧ closedMs τ
    then just (base T′ L′ ps τ (3 + lenE ps) , rest) else nothing
  ...   | nothing = nothing
  baseE _ | _ | _ = nothing
  baseE _ = nothing

  baseOf : Ctx → Maybe Base
  baseOf Tel with baseE (entries Tel)
  ... | just (b , []) = just b
  ... | _             = nothing

  subOf iotaOf : Ctx → Tm
  subOf Tb  = bnd (inj sSub) 0 Tb ⟨⟩
  iotaOf Tb = bnd (inj sIota) 0 Tb ⟨⟩

  ----------------------------------------------------------------------
  -- Whiskers α ▹ h of a cell α between maps D → W by h : W → Z, and
  -- their types.

  -- dim of a type
  dimT : Ty → Nat
  dimT ⋆           = 0
  dimT (arr A _ _) = suc (dimT A)

  wh : Tm → Ty → Tm → Tm → Tm
  wh c C z h = Cy.rwT 0 (dimT C ∸ 1) c C z h

  -- the type of α ▹ h, for α : C with C over maps D → W
  whTy : Ty → Tm → Tm → Ty
  whTy ⋆             z h = ⋆
  whTy (arr ⋆ D W)   z h = arr ⋆ D z
  whTy (arr A s t)   z h = arr (whTy A z h) (wh s A z h) (wh t A z h)

  ----------------------------------------------------------------------
  -- Generic disks. A disk of depth j over the map type M at telescope
  -- position o: 2j boundary entries and the top cell (at o + 2j).

  dtyAt : Ty → Nat → Nat → Ty
  dtyAt M o zero    = M
  dtyAt M o (suc i) = arr (dtyAt M o i) (bvar 0 (o + (i + i))) (bvar 0 (suc (o + (i + i))))

  diskEs : Ty → Nat → Nat → List (List Mark × Ty)
  diskEs M o j = go j ++ (([] , dtyAt M o j) ∷ [])
    where
    go : Nat → List (List Mark × Ty)
    go zero    = []
    go (suc i) = go i ++ (([] , dtyAt M o i) ∷ ([] , dtyAt M o i) ∷ [])

  premE-ty : List Mark → Tm → Ty → Tm → Tm → Ty
  premE-ty ms α C z h = let A = whTy C z h in tag A (mkOf ms A (wh α C z h))

  -- a premise entry ρ := tag A (mk^ms(α ▹ h))
  premE : List Mark → Tm → Ty → Tm → Tm → (List Mark × Ty)
  premE ms α C z h =
    let A = whTy C z h in [] , tag A (mkOf ms A (wh α C z h))

  -- The canonical entries after T, L, π, W, h, starting at position o:
  -- for each level j = 1 … n a disk over T → W and its premise, then
  -- the tail block.
  levelEs : Base → Tm → Tm → Nat → Nat → List (List Mark) → List (List Mark × Ty)
  levelEs b W h o j [] =
    if isInvTail (Base.tail b)
    then (let M  = arr ⋆ (bvar 0 o) W
              o′ = suc o
              j′ = j
          in (([] , ⋆) ∷ diskEs M o′ j′)
             ++ (premE (minv ∷ []) (bvar 0 (o′ + (j′ + j′))) (dtyAt M o′ j′) (Base.Lob b) h ∷ []))
    else []
  levelEs b W h o j (ms ∷ mss) =
    let M = arr ⋆ (Base.Tob b) W
    in diskEs M o j
       ++ (premE ms (bvar 0 (o + (j + j))) (dtyAt M o j) (Base.Lob b) h ∷ [])
       ++ levelEs b W h (o + suc (suc (j + j))) (suc j) mss

  premEntriesOf : Base → Tm → Tm → List (List Mark × Ty)
  premEntriesOf b W h = levelEs b W h (Base.size b + 2) 1 (Base.prof b)

  _≈Es_ : List (List Mark × Ty) → List (List Mark × Ty) → Bool
  []              ≈Es []              = true
  ((ms , A) ∷ es) ≈Es ((ns , B) ∷ fs) = (ms ==Ms ns) ∧ (A ≈Ty B) ∧ (es ≈Es fs)
  _               ≈Es _               = false

  record Ext : Set where
    constructor ext
    field
      b  : Base
      Tb : Ctx
      W  : Tm
      h  : Tm

  -- T, L, π, W, h, premises   (intro, ε, ε⁻; maps only)
  extI : Ctx → Maybe Ext
  extI Tel with baseE (entries Tel)
  ... | just (b , (([] , tW) ∷ ([] , th) ∷ ρs)) with untag tW | untag th
  ...   | just (⋆ , W′) | just (B′ , h′) =
    if overΓ W′ ∧ overΓ h′ ∧ (B′ ≈Ty arr ⋆ W′ (Base.Lob b)) ∧
       (ρs ≈Es premEntriesOf b W′ h′)
    then just (ext b (takeC (Base.size b) Tel) W′ h′) else nothing
  ...   | _ | _ = nothing
  extI Tel | _ = nothing

  -- T, L, π, W, f   (η, η⁻)
  extE : Ctx → Maybe Ext
  extE Tel with baseE (entries Tel)
  ... | just (b , (([] , tW) ∷ ([] , tf) ∷ [])) with untag tW | untag tf
  ...   | just (⋆ , W′) | just (B′ , f′) =
    let Tb = takeC (Base.size b) Tel in
    if overΓ W′ ∧ overΓ f′ ∧ (B′ ≈Ty arr ⋆ W′ (subOf Tb))
    then just (ext b Tb W′ f′) else nothing
  ...   | _ | _ = nothing
  extE Tel | _ = nothing

  ----------------------------------------------------------------------
  -- Side condition, arguments, result types.

  side : SKind → Nat → Ctx → Bool
  side sSub   y Tel = (y ==ℕ 0) ∧ is-just (baseOf Tel)
  side sIota  y Tel = side sSub y Tel
  side sIntro y Tel = (y ==ℕ 0) ∧ is-just (extI Tel)
  side sEps   y Tel = side sIntro y Tel
  side sEpsI  y Tel = side sIntro y Tel
  side sEta   y Tel = (y ==ℕ 0) ∧ is-just (extE Tel)
  side sEtaI  y Tel = side sEta y Tel
  side sMk    y Tel = is-just (marksOf Tel)

  args : SKind → Nat → Ctx → Ctx
  args sMk y Tel with marksOf Tel
  ... | just ms = diskArgs y ms
  ... | nothing = ε
  args _   y Tel = ε

  introTelOf : Ctx → Base → Tm → Tm → Ctx
  introTelOf Tb b W h =
    addAll (Tb ▸ tag ⋆ W ▸ tag (arr ⋆ W (Base.Lob b)) h) (premEntriesOf b W h)

  introOf : Ctx → Base → Tm → Tm → Tm
  introOf Tb b W h = bnd (inj sIntro) 0 (introTelOf Tb b W h) ⟨⟩

  res : SKind → Nat → Ctx → Ty
  res sSub  y Tel = ⋆
  res sIota y Tel with baseOf Tel
  ... | just b  = arr ⋆ (subOf Tel) (Base.Lob b)
  ... | nothing = ⋆
  res sIntro y Tel with extI Tel
  ... | just (ext b Tb W h) = arr ⋆ W (subOf Tb)
  ... | nothing = ⋆
  res sEps y Tel with extI Tel
  ... | just (ext b Tb W h) =
    arr (arr ⋆ W (Base.Lob b)) (comp (introOf Tb b W h) (arr ⋆ W (subOf Tb)) (Base.Lob b) (iotaOf Tb)) h
  ... | nothing = ⋆
  res sEpsI y Tel with res sEps y Tel
  ... | arr A s t = arr A t s
  ... | ⋆         = ⋆
  res sEta y Tel with extE Tel
  ... | just (ext b Tb W f) =
    arr (arr ⋆ W (subOf Tb))
        (introOf Tb b W (comp f (arr ⋆ W (subOf Tb)) (Base.Lob b) (iotaOf Tb))) f
  ... | nothing = ⋆
  res sEtaI y Tel with res sEta y Tel
  ... | arr A s t = arr A t s
  ... | ⋆         = ⋆
  res sMk y Tel = dtyB y

  ----------------------------------------------------------------------
  -- (SUB-grpd): marks of a former occurrence.

  subFormerMarks : SKind → Nat → Ctx → List Mark
  subFormerMarks sSub _ Tel with baseOf Tel
  ... | just b  = if isInvTail (Base.tail b) then mgrpd (suc (nOf b)) ∷ [] else []
  ... | nothing = []
  subFormerMarks sEps  _ _ = minv ∷ []
  subFormerMarks sEpsI _ _ = minv ∷ []
  subFormerMarks sEta  _ _ = minv ∷ []
  subFormerMarks sEtaI _ _ = minv ∷ []
  subFormerMarks _     _ _ = []

  ----------------------------------------------------------------------
  -- (SUB-mark) and the tail's use rule, as a clause on arbitrary terms.

  isIotaS : Tm → Maybe Base
  isIotaS (bnd b zero Tb ⟨⟩) = if b ==B inj sIota then baseOf Tb else nothing
  isIotaS _                  = nothing

  -- read the type back from a sphere substitution (pairs s, t)
  tyOfSph : List Tm → Maybe Ty
  tyOfSph ts = go ⋆ ts
    where
    go : Ty → List Tm → Maybe Ty
    go A []            = just A
    go A (s ∷ t ∷ rest) = go (arr A s t) rest
    go A (_ ∷ [])      = nothing

  subList : Sub → List Tm
  subList ⟨⟩       = []
  subList (σ ,ₛ t) = subList σ ++ (t ∷ [])

  -- split the last three
  last3 : List Tm → Maybe (List Tm × Tm × Tm × Tm)
  last3 xs = go [] xs
    where
    go : List Tm → List Tm → Maybe (List Tm × Tm × Tm × Tm)
    go acc (a ∷ b ∷ c ∷ []) = just (acc , a , b , c)
    go acc (x ∷ rest)       = go (acc ++ (x ∷ [])) rest
    go acc []               = nothing

  baseDom : Ty → Maybe Tm
  baseDom ⋆             = nothing
  baseDom (arr ⋆ D _)   = just D
  baseDom (arr A _ _)   = baseDom A

  nthMs : Nat → List (List Mark) → List Mark
  nthMs _       []         = []
  nthMs zero    (ms ∷ _)   = ms
  nthMs (suc k) (_ ∷ mss)  = nthMs k mss

  domMs : Maybe Tm → Base → Nat → List Mark
  domMs (just D) b j = if D ≈Tm Base.Tob b then nthMs (j ∸ 1) (Base.prof b) else []
  domMs nothing  b j = []

  -- the marks of t = c ▹ v (a whisker along 0 of a level-j cell, j ≥ 1)
  -- with v ending in the ι of a sub
  subAt : Tm → List Mark
  subAt t@(coh _ _ σ) with last3 (subList σ)
  ... | nothing = []
  ... | just (sp , c , z , v) with tyOfSph sp | orElse (isIotaS v) (endsIn isIotaS v)
  ...   | just C | just b =
    let j = dimT C ∸ 1 in
    if (t ≈Tm wh c C z v) ∧ (0 <ℕ j) then
      (if j <ℕ suc (nOf b)
       then domMs (baseDom C) b j
       else (if isInvTail (Base.tail b) then minv ∷ [] else []))
    else []
  ...   | _ | _ = []
  subAt _ = []

  -- the marks t itself gets (not those of its subterms, which are
  -- judged on their own)
  subMarksOf : Tm → List Mark
  subMarksOf t = subAt t
