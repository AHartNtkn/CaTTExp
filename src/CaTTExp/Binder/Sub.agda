------------------------------------------------------------------------
-- SUB, comprehension of an object on its cells by a closed level
-- profile (spec §6.9, ledger S64(c⁗)(ii′), (ii″); notes/groupoid-core.md
-- §2), as binder heads beside FULL (CaTTExp.Binder.Full), on the shared
-- comprehension syntax (CaTTExp.Binder.Comprehension). The groupoid
-- core is the profile with no restricted level and an inv tail.
--
-- The rule. Over Γ: an object L, the terminal object T (a constant
-- with `top?`), and a profile π = (ms₁, …, ms_n; τ), τ ∈ {[], [inv]}.
-- The profile is carried by telescope entries: ms_j on an entry of
-- type tag ⋆ T (j = 1 … n), then τ on an entry of type tag ⋆ L. The
-- number of levels n is the occurrence's selector (bnd b n Tel ⟨⟩):
-- the reader takes exactly n level entries, so the reading does not
-- depend on whether L and T are distinct terms (with n found by
-- matching L, substituting L := T broke the side condition,
-- CaTTExp.Binder.SubSideUnstable). Closed profiles here: every ms_j
-- and τ a sublist of [inv] (`inv` is closed by (COH); other marks
-- would need a closure certificate, not encoded).
--
--   former   telescope                         type
--   sub      T, L, π                           ⋆                      (SUB-form)
--   ι        T, L, π                           sub → L                (SUB-form)
--   intro    T, L, π, W, h, D₁, ρ₁, …, Dₙ, ρₙ,   W → sub                (SUB-uni)
--            [X, D_{n+1}, ρ_{n+1}]
--   ε, ε⁻    (as intro)                        ι ∘ ⟨h⟩ ⇒ h and back   (SUB-uni)
--   η, η⁻    T, L, π, W, f                     ⟨ι ∘ f⟩ ⇒ f and back   (SUB-η)
--   ε-laws   (as intro)                        ε ∗ ε⁻ ⇛ 1, ε⁻ ∗ ε ⇛ 1
--   η-laws   (as η)                            η ∗ η⁻ ⇛ 1, η⁻ ∗ η ⇛ 1
--   mk_n     (⋆)^ms                            as in Comprehension
--
-- every SUB former except mk (whose selector is a dimension) carrying
-- selector n for a profile with n levels.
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
-- Former marks (`subFormerMarks`): (SUB-grpd), an occurrence of sub
-- with τ = [inv] carries grpd_{n+1} (read from the tail entry's marks
-- and the selector); ε, ε⁻, η, η⁻ and the four inverse laws carry inv.
--
-- The inverse laws are formers whose types are the cells, marked inv
-- (as FULL's kEpsL … kEtaR): ε and ε⁻ (η and η⁻) are inverse pairs
-- witnessed by cells, with no definitional equality.
--
-- Laws. The BinderLaws of this interface (CaTTExp.Binder.SubLaws,
-- SubScope), the stability of the former marks and of the term hook
-- under substitution (CaTTExp.Binder.SubMarkStable), and MarkSub /
-- MarkRen for CaTT + SUB under MarksBG (CaTTExp.Binder.SubOnly).
--
-- Scope and honesty notes.
--   * intro, ε, ε⁻ and their laws are on maps only: the (higher)
--     clause (k-cells between maps, premises at W ⊗ Dᵏ) is not encoded
--     (ledger S64(c⁗)(ii‴), open). η, η⁻ are on maps.
--   * Only built-in closed marks (sublists of [inv]) are accepted.
--   * SUB-η's result type mentions ⟨ι ∘ f⟩, whose premises are not
--     judged when η is typed (the checker does not check result types);
--     that they hold is the tail's use rule / SUB-mark through the term
--     hook, tested in SubOnlyExamples by typing ⟨f ; ι⟩ itself.
--   * The instance must give `top?` (constants) and `topB?` (formers
--     with an empty telescope, e.g. ⊤ as lim_ε) true only on terminal
--     objects.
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
  sEpsL sEpsR sEtaL sEtaR : SKind   -- the inverse laws

scode : SKind → Nat
scode sSub   = 0
scode sIota  = 1
scode sIntro = 2
scode sEps   = 3
scode sEpsI  = 4
scode sEta   = 5
scode sEtaI  = 6
scode sMk    = 7
scode sEpsL  = 8
scode sEpsR  = 9
scode sEtaL  = 10
scode sEtaR  = 11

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
==S-sound sEpsL  sEpsL  _ = refl
==S-sound sEpsR  sEpsR  _ = refl
==S-sound sEtaL  sEtaL  _ = refl
==S-sound sEtaR  sEtaR  _ = refl

==S-refl : ∀ k → T (k ==S k)
==S-refl k = ==ℕ-refl (scode k)

------------------------------------------------------------------------

module SubConstruction (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c)
  (inj : SKind → B) (top? : K → Bool) (topB? : B → Bool) where

  open Syntax K B
  open Comprehension K B _==K_ ==K-sound _==B_ ==B-sound (inj sMk) public
  open Equality _==K_ ==K-sound _==B_ ==B-sound using () renaming (_==Ty_ to _≈Ty_; _==Tm_ to _≈Tm_; _==Ctx_ to _≈Ctx_)

  isTop : Tm → Bool
  isTop (cst k)           = top? k
  isTop (bnd b zero ε ⟨⟩) = topB? b
  isTop _                 = false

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

  lenE : ∀ {X : Set} → List X → Nat
  lenE []       = 0
  lenE (_ ∷ xs) = suc (lenE xs)

  allL : ∀ {X : Set} → (X → Bool) → List X → Bool
  allL f []       = true
  allL f (x ∷ xs) = f x ∧ allL f xs

  nOf : Base → Nat
  nOf b = lenE (Base.prof b)

  Es : Set
  Es = List (List Mark × Ty)

  Prof : Set
  Prof = List (List Mark) × List Mark × Es

  consP : List Mark → Maybe Prof → Maybe Prof
  consP ms (just (ps , τ , rest)) = just (ms ∷ ps , τ , rest)
  consP ms nothing                = nothing

  -- the profile entries after T, L: n entries (ms, tag ⋆ T), then
  -- (τ, tag ⋆ L), n being the occurrence's selector; returns the
  -- profile, the tail, and the remaining entries. The count is given,
  -- not found by matching L: a profile read by matching L is not
  -- stable under substitution (L := T), CaTTExp.Binder.SubSideUnstable.
  readProf : Nat → Tm → Tm → Es → Maybe Prof
  readProf _       T′ L′ [] = nothing
  readProf zero    T′ L′ ((ms , A) ∷ es) =
    if A ≈Ty tag ⋆ L′ then just ([] , ms , es) else nothing
  readProf (suc n) T′ L′ ((ms , A) ∷ es) =
    if A ≈Ty tag ⋆ T′ then consP ms (readProf n T′ L′ es) else nothing

  baseR : Tm → Tm → Maybe Prof → Maybe (Base × Es)
  baseR T′ L′ (just (ps , τ , rest)) =
    if isTop T′ ∧ overΓ L′ ∧ allL closedMs ps ∧ closedMs τ
    then just (base T′ L′ ps τ (3 + lenE ps) , rest) else nothing
  baseR T′ L′ nothing = nothing

  baseU : Nat → Maybe (Ty × Tm) → Maybe (Ty × Tm) → Es → Maybe (Base × Es)
  baseU n (just (⋆ , T′)) (just (⋆ , L′)) es = baseR T′ L′ (readProf n T′ L′ es)
  baseU n _ _ _ = nothing

  baseE : Nat → Es → Maybe (Base × Es)
  baseE n (([] , tT) ∷ ([] , tL) ∷ es) = baseU n (untag tT) (untag tL) es
  baseE n _ = nothing

  onlyB : Maybe (Base × Es) → Maybe Base
  onlyB (just (b , [])) = just b
  onlyB _               = nothing

  -- the base telescope of an occurrence with selector n (n levels)
  baseOf : Nat → Ctx → Maybe Base
  baseOf n Tel = onlyB (baseE n (entries Tel))

  -- Sub(L; π) and ι, for a profile with n levels
  subOf iotaOf : Nat → Ctx → Tm
  subOf n Tb  = bnd (inj sSub) n Tb ⟨⟩
  iotaOf n Tb = bnd (inj sIota) n Tb ⟨⟩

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

  -- the boundary entries of a disk of depth i
  diskBd : Ty → Nat → Nat → Es
  diskBd M o zero    = []
  diskBd M o (suc i) = diskBd M o i ++ (([] , dtyAt M o i) ∷ ([] , dtyAt M o i) ∷ [])

  diskEs : Ty → Nat → Nat → Es
  diskEs M o j = diskBd M o j ++ (([] , dtyAt M o j) ∷ [])

  premE-ty : List Mark → Tm → Ty → Tm → Tm → Ty
  premE-ty ms α C z h = let A = whTy C z h in tag A (mkOf ms A (wh α C z h))

  -- a premise entry ρ := tag A (mk^ms(α ▹ h))
  premE : List Mark → Tm → Ty → Tm → Tm → (List Mark × Ty)
  premE ms α C z h = [] , premE-ty ms α C z h

  -- The canonical entries after T, L, π, W, h, starting at position o:
  -- for each level j = 1 … n a disk over T → W and its premise, then
  -- the tail block.
  tailEs : Base → Tm → Tm → Nat → Nat → Es
  tailEs b W h o j =
    let M  = arr ⋆ (bvar 0 o) W
        o′ = suc o
    in (([] , ⋆) ∷ diskEs M o′ j)
       ++ (premE (minv ∷ []) (bvar 0 (o′ + (j + j))) (dtyAt M o′ j) (Base.Lob b) h ∷ [])

  levelEs : Base → Tm → Tm → Nat → Nat → List (List Mark) → Es
  levelEs b W h o j [] =
    if isInvTail (Base.tail b) then tailEs b W h o j else []
  levelEs b W h o j (ms ∷ mss) =
    let M = arr ⋆ (Base.Tob b) W
    in diskEs M o j
       ++ (premE ms (bvar 0 (o + (j + j))) (dtyAt M o j) (Base.Lob b) h ∷ [])
       ++ levelEs b W h (o + suc (suc (j + j))) (suc j) mss

  premEntriesOf : Base → Tm → Tm → Es
  premEntriesOf b W h = levelEs b W h (Base.size b + 2) 1 (Base.prof b)

  _≈Es_ : Es → Es → Bool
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

  -- T, L, π, W, h, premises   (intro, ε, ε⁻ and ε's inverse laws; maps only)
  extIU : Base → Ctx → Maybe (Ty × Tm) → Maybe (Ty × Tm) → Es → Maybe Ext
  extIU b Tb (just (⋆ , W′)) (just (B′ , h′)) ρs =
    if overΓ W′ ∧ overΓ h′ ∧ (B′ ≈Ty arr ⋆ W′ (Base.Lob b)) ∧ (ρs ≈Es premEntriesOf b W′ h′)
    then just (ext b Tb W′ h′) else nothing
  extIU _ _ _ _ _ = nothing

  extIM : Ctx → Maybe (Base × Es) → Maybe Ext
  extIM Tel (just (b , (([] , tW) ∷ ([] , th) ∷ ρs))) =
    extIU b (takeC (Base.size b) Tel) (untag tW) (untag th) ρs
  extIM _ _ = nothing

  extI : Nat → Ctx → Maybe Ext
  extI n Tel = extIM Tel (baseE n (entries Tel))

  -- T, L, π, W, f   (η, η⁻ and η's inverse laws)
  extEU : Base → Ctx → Maybe (Ty × Tm) → Maybe (Ty × Tm) → Maybe Ext
  extEU b Tb (just (⋆ , W′)) (just (B′ , f′)) =
    if overΓ W′ ∧ overΓ f′ ∧ (B′ ≈Ty arr ⋆ W′ (subOf (nOf b) Tb))
    then just (ext b Tb W′ f′) else nothing
  extEU _ _ _ _ = nothing

  extEM : Ctx → Maybe (Base × Es) → Maybe Ext
  extEM Tel (just (b , (([] , tW) ∷ ([] , tf) ∷ []))) =
    extEU b (takeC (Base.size b) Tel) (untag tW) (untag tf)
  extEM _ _ = nothing

  extE : Nat → Ctx → Maybe Ext
  extE n Tel = extEM Tel (baseE n (entries Tel))

  ----------------------------------------------------------------------
  -- Side condition, arguments, result types.

  side : SKind → Nat → Ctx → Bool
  side sSub   y Tel = is-just (baseOf y Tel)
  side sIota  y Tel = side sSub y Tel
  side sIntro y Tel = is-just (extI y Tel)
  side sEps   y Tel = side sIntro y Tel
  side sEpsI  y Tel = side sIntro y Tel
  side sEpsL  y Tel = side sIntro y Tel
  side sEpsR  y Tel = side sIntro y Tel
  side sEta   y Tel = is-just (extE y Tel)
  side sEtaI  y Tel = side sEta y Tel
  side sEtaL  y Tel = side sEta y Tel
  side sEtaR  y Tel = side sEta y Tel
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
  introOf Tb b W h = bnd (inj sIntro) (nOf b) (introTelOf Tb b W h) ⟨⟩

  resIota : Ctx → Maybe Base → Ty
  resIota Tel (just b) = arr ⋆ (subOf (nOf b) Tel) (Base.Lob b)
  resIota Tel nothing  = ⋆

  onExt : (Ext → Ty) → Maybe Ext → Ty
  onExt F (just e) = F e
  onExt F nothing  = ⋆

  -- ⟨h⟩ : W → Sub
  introTy : Ext → Ty
  introTy (ext b Tb W h) = arr ⋆ W (subOf (nOf b) Tb)

  -- ε_h : ι ∘ ⟨h⟩ ⇒ h
  epsTy : Ext → Ty
  epsTy (ext b Tb W h) =
    arr (arr ⋆ W (Base.Lob b))
        (comp (introOf Tb b W h) (arr ⋆ W (subOf (nOf b) Tb)) (Base.Lob b) (iotaOf (nOf b) Tb)) h

  -- η_f : ⟨ι ∘ f⟩ ⇒ f
  etaTy : Ext → Ty
  etaTy (ext b Tb W f) =
    arr (arr ⋆ W (subOf (nOf b) Tb))
        (introOf Tb b W (comp f (arr ⋆ W (subOf (nOf b) Tb)) (Base.Lob b) (iotaOf (nOf b) Tb))) f

  revTy : Ty → Ty
  revTy (arr A s t) = arr A t s
  revTy ⋆           = ⋆

  res : SKind → Nat → Ctx → Ty
  res sSub   y Tel = ⋆
  res sIota  y Tel = resIota Tel (baseOf y Tel)
  res sIntro y Tel = onExt introTy (extI y Tel)
  res sEps   y Tel = onExt epsTy (extI y Tel)
  res sEpsI  y Tel = revTy (res sEps y Tel)
  res sEpsL  y Tel = lawL (res sEps y Tel) (bnd (inj sEps) y Tel ⟨⟩) (bnd (inj sEpsI) y Tel ⟨⟩)
  res sEpsR  y Tel = lawR (res sEps y Tel) (bnd (inj sEps) y Tel ⟨⟩) (bnd (inj sEpsI) y Tel ⟨⟩)
  res sEta   y Tel = onExt etaTy (extE y Tel)
  res sEtaI  y Tel = revTy (res sEta y Tel)
  res sEtaL  y Tel = lawL (res sEta y Tel) (bnd (inj sEta) y Tel ⟨⟩) (bnd (inj sEtaI) y Tel ⟨⟩)
  res sEtaR  y Tel = lawR (res sEta y Tel) (bnd (inj sEta) y Tel ⟨⟩) (bnd (inj sEtaI) y Tel ⟨⟩)
  res sMk    y Tel = dtyB y

  ----------------------------------------------------------------------
  -- Former marks: (SUB-grpd), and inv on ε, ε⁻, η, η⁻ and the four
  -- inverse laws.

  -- the marks of the telescope's entries
  telMarks : Ctx → List (List Mark)
  telMarks ε             = []
  telMarks (Δ ▸[ ms ] _) = telMarks Δ ++ (ms ∷ [])

  nthMs : Nat → List (List Mark) → List Mark
  nthMs _       []         = []
  nthMs zero    (ms ∷ _)   = ms
  nthMs (suc k) (_ ∷ mss)  = nthMs k mss

  -- An occurrence sub with selector n is grpd_{n+1} when the tail
  -- entry (entry 2 + n, after T, L and the n levels) carries inv. This
  -- reads only marks and the selector, which substitution does not
  -- change, so it is stable as an equation (MarksBGSubst.FormerStable);
  -- on an occurrence whose side condition holds it is the tail read by
  -- baseOf (CaTTExp.Binder.SubMarkStable.grpd-agrees).
  subFormerMarks : SKind → Nat → Ctx → List Mark
  subFormerMarks sSub   y Tel =
    if isInvTail (nthMs (suc (suc y)) (telMarks Tel)) then mgrpd (suc y) ∷ [] else []
  subFormerMarks sIota  _ _ = []
  subFormerMarks sIntro _ _ = []
  subFormerMarks sMk    _ _ = []
  subFormerMarks _      _ _ = minv ∷ []

  ----------------------------------------------------------------------
  -- (SUB-mark) and the tail's use rule, as a clause on arbitrary terms.

  isIotaS : Tm → Maybe Base
  isIotaS (bnd b y Tb ⟨⟩) = if b ==B inj sIota then baseOf y Tb else nothing
  isIotaS _               = nothing

  -- read the type back from a sphere substitution (pairs s, t)
  tyGo : Ty → List Tm → Maybe Ty
  tyGo A []             = just A
  tyGo A (s ∷ t ∷ rest) = tyGo (arr A s t) rest
  tyGo A (_ ∷ [])       = nothing

  tyOfSph : List Tm → Maybe Ty
  tyOfSph ts = tyGo ⋆ ts

  subList : Sub → List Tm
  subList ⟨⟩       = []
  subList (σ ,ₛ t) = subList σ ++ (t ∷ [])

  -- split the last three
  l3Go : List Tm → List Tm → Maybe (List Tm × Tm × Tm × Tm)
  l3Go acc (a ∷ b ∷ c ∷ []) = just (acc , a , b , c)
  l3Go acc (x ∷ rest)       = l3Go (acc ++ (x ∷ [])) rest
  l3Go acc []               = nothing

  last3 : List Tm → Maybe (List Tm × Tm × Tm × Tm)
  last3 xs = l3Go [] xs

  baseDom : Ty → Maybe Tm
  baseDom ⋆             = nothing
  baseDom (arr ⋆ D _)   = just D
  baseDom (arr A _ _)   = baseDom A

  domMs : Maybe Tm → Base → Nat → List Mark
  domMs (just D) b j = if D ≈Tm Base.Tob b then nthMs (j ∸ 1) (Base.prof b) else []
  domMs nothing  b j = []

  -- the marks of a level-j cell (j ≥ 1) α : C whiskered by v ending in
  -- the ι of a sub with base b
  levelMs : Ty → Base → List Mark
  levelMs C b =
    let j = dimT C ∸ 1 in
    if j <ℕ suc (nOf b)
    then domMs (baseDom C) b j
    else (if isInvTail (Base.tail b) then minv ∷ [] else [])

  subAtB : Tm → Tm → Tm → Tm → Maybe Ty → Maybe Base → List Mark
  subAtB t c z v (just C) (just b) =
    if (t ≈Tm wh c C z v) ∧ (0 <ℕ (dimT C ∸ 1)) then levelMs C b else []
  subAtB _ _ _ _ _ _ = []

  subAtL : Tm → Maybe (List Tm × Tm × Tm × Tm) → List Mark
  subAtL t (just (sp , c , z , v)) =
    subAtB t c z v (tyOfSph sp) (orElse (isIotaS v) (endsIn isIotaS v))
  subAtL t nothing = []

  -- the marks of t = c ▹ v (a whisker along 0 of a level-j cell, j ≥ 1)
  -- with v ending in the ι of a sub
  subAt : Tm → List Mark
  subAt t@(coh _ _ σ) = subAtL t (last3 (subList σ))
  subAt _             = []

  -- the marks t itself gets (not those of its subterms, which are
  -- judged on their own)
  subMarksOf : Tm → List Mark
  subMarksOf t = subAt t
