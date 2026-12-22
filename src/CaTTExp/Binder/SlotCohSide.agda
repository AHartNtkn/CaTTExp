------------------------------------------------------------------------
-- The side condition of (SLOT-coh), the coherence former of planar
-- substitution (notes/slot-coherence.md §2), generic in the former set:
-- `lstB?` recognizes the list former ⟪–⟫, `actB?` the slot action
-- ⟪L, –, R⟫ (|L|, |Φ|, |R|), `pcB?` (SLOT-coh) itself. Instantiated by
-- CaTTExp.Binder.BrepMMSlot and CaTTExp.Kernel.
------------------------------------------------------------------------
open import CaTTExp.Prelude

module CaTTExp.Binder.SlotCohSide (K B : Set)
  (lstB? : B → Maybe Nat) (actB? : B → Maybe (Nat × (Nat × Nat))) (pcB? : B → Bool)
  (desB? : B → Bool) where

open import CaTTExp.Binder.Syntax K B
import CaTTExp.Pure as P
open import CaTTExp.PastingCheck P.∅ using () renaming (checkPs to checkPs₀)

isNil : ∀ {A : Set} → List A → Bool
isNil [] = true
isNil _  = false

isεC : Ctx → Bool
isεC ε = true
isεC _ = false

data Tr : Set where
  wire : Nat → Tr
  node : Nat → List Tr → Tr

mutual
  _==Tr_ : Tr → Tr → Bool
  wire x    ==Tr wire y    = x ==ℕ y
  node j ts ==Tr node k us = (j ==ℕ k) ∧ (ts ==Trs us)
  _         ==Tr _         = false

  _==Trs_ : List Tr → List Tr → Bool
  []       ==Trs []       = true
  (t ∷ ts) ==Trs (u ∷ us) = (t ==Tr u) ∧ (ts ==Trs us)
  _        ==Trs _        = false

-- An entry of Π: an object; a node ⟪xs⟫ → y, with the representative
-- of its collapsed class (the least node joined to it by inv cells);
-- or an inv cell (notes/slot-coherence.md §2.4).
data Kd : Set where
  ob : Kd
  nd : List Nat → Nat → Nat → Kd
  cl : Kd

lookupK : List Kd → Nat → Maybe Kd
lookupK []       _       = nothing
lookupK (k ∷ ks) zero    = just k
lookupK (k ∷ ks) (suc i) = lookupK ks i

isOb : List Kd → Nat → Bool
isOb ks j with lookupK ks j
... | just ob = true
... | _       = false

objVar : List Kd → Tm → Maybe Nat
objVar ks (bvar zero j) = if isOb ks j then just j else nothing
objVar ks _             = nothing

objVars : List Kd → Sub → Maybe (List Nat)
objVars ks ⟨⟩       = just []
objVars ks (σ ,ₛ t) = objVars ks σ >>= λ xs → objVar ks t >>= λ x → just (xs ++ (x ∷ []))

domOf : List Kd → Tm → Maybe (List Nat)
domOf ks (bnd b zero Δ σ) = if is-just (lstB? b) ∧ isεC Δ then objVars ks σ else nothing
domOf ks t = objVar ks t >>= λ x → just (x ∷ [])

lenL : ∀ {a} {X : Set a} → List X → Nat
lenL []       = 0
lenL (_ ∷ xs) = suc (lenL xs)

-- Objects and nodes are unmarked; cells are marked inv (exactly).
entryK : List Kd → List Mark → Ty → Maybe Kd
entryK ks []         ⋆           = just ob
entryK ks []         (arr ⋆ X Y) = domOf ks X >>= λ xs → objVar ks Y >>= λ y → just (nd xs y (lenL ks))
entryK ks (m ∷ [])   (arr (arr _ _ _) _ _) = if m ==M minv then just cl else nothing
entryK ks _          _           = nothing

kindsOf : Ctx → Maybe (List Kd)
kindsOf ε             = just []
kindsOf (Π ▸[ ms ] A) = kindsOf Π >>= λ ks → entryK ks ms A >>= λ k → just (ks ++ (k ∷ []))

-- Collapsing: the 2-cells α : f ⇒ f′ join the classes of f and f′.
tysOf : Ctx → List Ty
tysOf ε            = []
tysOf (Π ▸[ _ ] A) = tysOf Π ++ (A ∷ [])

nodeAt : List Kd → Tm → Maybe Nat
nodeAt ks (bvar zero j) with lookupK ks j
... | just (nd _ _ r) = just r
... | _               = nothing
nodeAt ks _ = nothing

edge : List Kd → Ty → Maybe (Nat × Nat)
edge ks (arr (arr ⋆ _ _) s t) = nodeAt ks s >>= λ a → nodeAt ks t >>= λ b → just (a , b)
edge ks _ = nothing

merge : Nat → Nat → List Kd → List Kd
merge a b []                = []
merge a b (nd xs y r ∷ ks)  =
  nd xs y (if (r ==ℕ a) ∨ (r ==ℕ b) then (if a <ℕ b then a else b) else r) ∷ merge a b ks
merge a b (k ∷ ks)          = k ∷ merge a b ks

collapse : List Kd → List Ty → List Kd
collapse ks []       = ks
collapse ks (A ∷ As) with edge ks A
... | just (a , b) = collapse (merge a b ks) As
... | nothing      = collapse ks As

-- The class of a cell: that of its lowest source map.
lowMap : List Kd → Ty → Maybe Nat
lowMap ks (arr (arr ⋆ _ _) s _) = nodeAt ks s
lowMap ks (arr B _ _)           = lowMap ks B
lowMap ks ⋆                     = nothing

nthL : ∀ {a} {X : Set a} → List X → Nat → Maybe X
nthL []       _       = nothing
nthL (x ∷ xs) zero    = just x
nthL (x ∷ xs) (suc i) = nthL xs i

-- The two maps at the lowest level of a cell type, with their hom.
lowest : Ty → Tm → Tm → Maybe (Tm × (Tm × (Tm × Tm)))
lowest ⋆             s u = nothing
lowest (arr ⋆ X Y)   s u = just (X , (Y , (s , u)))
lowest (arr B s′ u′) s u = lowest B s′ u′

-- (A cell is classed only if its lowest maps are two nodes; a 2-cell
-- with a composite face is a square, and a cell over one is not
-- classed, §2.5.)
classOf : List Kd → List Ty → Nat → Maybe Nat
classOf ks As j with lookupK ks j
... | just (nd _ _ r) = just r
... | just cl         = nthL As j >>= λ A → if nodeFaced A then lowMap ks A else nothing
  where
  nodeFaced : Ty → Bool
  nodeFaced (arr B s t) with lowest B s t
  ... | just (_ , (_ , (p , q))) = is-just (nodeAt ks p) ∧ is-just (nodeAt ks q)
  ... | nothing                  = true
  nodeFaced ⋆ = true
... | _               = nothing

-- Each class, read in its hom (desuspended once), is a pasting context.
posIn : List Nat → Nat → Maybe Nat
posIn []       j = nothing
posIn (x ∷ xs) j = if x ==ℕ j then just 0 else (posIn xs j >>= λ i → just (suc i))

posT : List Nat → Tm → Maybe Nat
posT ms (bvar zero j) = posIn ms j
posT ms _             = nothing

desus : List Nat → Ty → Maybe P.Ty
desus ms ⋆           = nothing
desus ms (arr ⋆ _ _) = just P.⋆
desus ms (arr B s t) = desus ms B >>= λ B′ → posT ms s >>= λ i → posT ms t >>= λ k → just (P.arr B′ (P.var i) (P.var k))

buildP : List Kd → List Ty → List Nat → List Nat → P.Ctx → Maybe P.Ctx
buildP ks As ms []       acc = just acc
buildP ks As ms (j ∷ js) acc with lookupK ks j
... | just cl = nthL As j >>= desus ms >>= λ B → buildP ks As ms js (acc P.▸ B)
... | _       = buildP ks As ms js (acc P.▸ P.⋆)

sameClass : List Kd → List Ty → Nat → Nat → Bool
sameClass ks As c j with classOf ks As j
... | just r  = r ==ℕ c
... | nothing = false

isRep : List Kd → Nat → Bool
isRep ks j with lookupK ks j
... | just (nd _ _ r) = r ==ℕ j
... | _               = false

isCl : List Kd → Nat → Bool
isCl ks j with lookupK ks j
... | just cl = true
... | _       = false

psOK : Maybe P.Ctx → Bool
psOK (just c) = is-just (checkPs₀ c)
psOK nothing  = false

classPs : List Kd → List Ty → Nat → Bool
classPs ks As c =
  let ms = filter (sameClass ks As c) (upto0 (lenL ks)) in
  psOK (buildP ks As ms ms P.ε)
  where
  upto0 : Nat → List Nat
  upto0 zero    = []
  upto0 (suc n) = upto0 n ++ (n ∷ [])

-- Every cell has a class, and every class is a pasting context.
cellsOK : List Kd → List Ty → Bool
cellsOK ks As =
  all (λ j → not (isCl ks j) ∨ is-just (classOf ks As j)) (upto1 (lenL ks)) ∧
  all (λ j → not (isRep ks j) ∨ classPs ks As j) (upto1 (lenL ks))
  where
  upto1 : Nat → List Nat
  upto1 zero    = []
  upto1 (suc n) = upto1 n ++ (n ∷ [])

-- Object terms, flattened (lists nest).
mutual
  flatObj : List Kd → Tm → Maybe (List Nat)
  flatObj ks (bvar zero j) = if isOb ks j then just (j ∷ []) else nothing
  flatObj ks (bnd b zero Δ σ) = if is-just (lstB? b) ∧ isεC Δ then flatSub ks σ else nothing
  flatObj ks _ = nothing

  flatSub : List Kd → Sub → Maybe (List Nat)
  flatSub ks ⟨⟩       = just []
  flatSub ks (σ ,ₛ t) = flatSub ks σ >>= λ xs → flatObj ks t >>= λ ys → just (xs ++ ys)

wires : List Nat → List Tr
wires []       = []
wires (x ∷ xs) = wire x ∷ wires xs

-- Composition of forests: F then G plugs F's trees into G's wires.
mutual
  plugT : Tr → List Tr → Maybe (Tr × List Tr)
  plugT (wire x)    []       = nothing
  plugT (wire x)    (t ∷ ts) = just (t , ts)
  plugT (node j cs) ts       = plugF cs ts >>= λ r → just (node j (fst r) , snd r)

  plugF : List Tr → List Tr → Maybe (List Tr × List Tr)
  plugF []       ts = just ([] , ts)
  plugF (c ∷ cs) ts = plugT c ts >>= λ r → plugF cs (snd r) >>= λ r′ → just (fst r ∷ fst r′ , snd r′)

compose : List Tr → List Tr → Maybe (List Tr)
compose F G = plugF G F >>= λ r → if isNil (snd r) then just (fst r) else nothing

-- A slot action's arguments ⟪L ++ Φ ++ S ∷ R ++ f⟫, split off its
-- last b + 1 entries (R and f) and its first a entries (L).
takeEnd : Nat → Sub → Sub × Sub      -- (all but the last b, the last b)
takeEnd zero    σ        = σ , ⟨⟩
takeEnd (suc b) ⟨⟩       = ⟨⟩ , ⟨⟩
takeEnd (suc b) (σ ,ₛ t) = let r = takeEnd b σ in fst r , (snd r ,ₛ t)

lenS : Sub → Nat
lenS ⟨⟩       = 0
lenS (σ ,ₛ _) = suc (lenS σ)

-- Images of maps over Π.
mutual
  img : List Kd → Tm → Maybe (List Tr)
  img ks (bvar zero j) with lookupK ks j
  ... | just (nd xs y r) = just (node r (wires xs) ∷ [])
  ... | _              = nothing
  img ks (bnd c zero Δ (σ ,ₛ f)) with actB? c | isεC Δ
  ... | just (a , (n , b)) | true =
    let r = takeEnd b σ ; l = takeEnd (lenS (fst r) ∸ a) (fst r) in
    flatSub ks (fst l) >>= λ Ls → flatSub ks (snd r) >>= λ Rs → img ks f >>= λ F →
    just (wires Ls ++ (F ++ wires Rs))
  ... | _ | _ = nothing
  img ks (coh Δ (arr ⋆ _ _) σ) = chain ks Δ σ
  img ks _ = nothing

  -- A one-dimensional coherence is the composite of its chain.
  chain : List Kd → Ctx → Sub → Maybe (List Tr)
  chain ks (ε ▸[ _ ] ⋆) (⟨⟩ ,ₛ t)       = flatObj ks t >>= λ xs → just (wires xs)
  chain ks (Δ ▸[ _ ] ⋆) (σ ,ₛ t)        = chain ks Δ σ
  chain ks (Δ ▸[ _ ] arr ⋆ _ _) (σ ,ₛ t) = chain ks Δ σ >>= λ F → img ks t >>= λ G → compose F G
  chain ks _ _ = nothing

kdObjs : Maybe Kd → List Nat
kdObjs (just (nd xs y _)) = y ∷ xs
kdObjs _                = []

mutual
  usedT : List Kd → Tr → List Nat
  usedT ks (wire x)    = x ∷ []
  usedT ks (node j cs) = j ∷ (kdObjs (lookupK ks j) ++ usedF ks cs)

  usedF : List Kd → List Tr → List Nat
  usedF ks []       = []
  usedF ks (t ∷ ts) = usedT ks t ++ usedF ks ts

upto : Nat → List Nat
upto zero    = []
upto (suc n) = upto n ++ (n ∷ [])

orNil : Maybe (List Nat) → List Nat
orNil (just xs) = xs
orNil nothing   = []

-- Fullness, read on the collapsed context: every object and every
-- class (its representative) occurs; cells need not.
needed : List Kd → Nat → Bool
needed ks j with lookupK ks j
... | just ob         = true
... | just (nd _ _ r) = r ==ℕ j
... | _               = false

full : List Kd → List Tr → Tm → Tm → Bool
full ks F X Y = all (λ i → not (needed ks i) ∨ elem i (usedF ks F ++ (orNil (flatObj ks X) ++ orNil (flatObj ks Y))))
                    (upto (lenL ks))

-- The terms the former's type may be built from.
mutual
  okTm : Tm → Bool
  okTm (bvar zero _)                  = true
  okTm (coh _ _ σ)                    = okSub σ
  okTm (bnd b zero Δ σ)               =
    (((is-just (lstB? b) ∨ is-just (actB? b)) ∧ isεC Δ) ∨ pcB? b ∨ desB? b) ∧ okSub σ
  okTm _                              = false

  okSub : Sub → Bool
  okSub ⟨⟩       = true
  okSub (σ ,ₛ t) = okSub σ ∧ okTm t

okTy : Ty → Bool
okTy ⋆           = true
okTy (arr B s u) = okTy B ∧ okTm s ∧ okTm u

sameImg : List Kd → Tm → Tm → Maybe (List Tr) → Maybe (List Tr) → Bool
sameImg ks X Y (just F) (just G) = (F ==Trs G) ∧ full ks F X Y ∧ full ks G X Y
sameImg ks X Y _        _        = false

atBottom : List Kd → Maybe (Tm × (Tm × (Tm × Tm))) → Bool
atBottom ks (just (X , (Y , (s , u)))) = sameImg ks X Y (img ks s) (img ks u)
atBottom ks nothing                    = false

------------------------------------------------------------------------
-- The rewriting form (notes/slot-coherence.md §2.5): inv 2-cells
-- between composites, as in a cylinder context (two copies of Π, a
-- node e_x : x₀ → x₁ per object, an inv square f₁ ∘ ⟪e, …⟫ ⇒ e ∘ f₀
-- per node). Used when some inv 2-cell is not between two nodes.
--
-- Each cell, between maps into one object, is a rule between planar
-- trees. Its leaves are matched by position (both sides have the same
-- domain list). Each rule is oriented so that the lexicographic path
-- order, with nodes ordered by their position in Π, decreases; the
-- rules must not overlap (no critical pairs). Then the lowest maps of
-- the type are compared by normal form.

-- Leaves renamed by position.
mutual
  posT′ : Nat → Tr → Tr × Nat
  posT′ n (wire _)    = wire n , suc n
  posT′ n (node j cs) = let r = posF′ n cs in node j (fst r) , snd r

  posF′ : Nat → List Tr → List Tr × Nat
  posF′ n []       = [] , n
  posF′ n (c ∷ cs) = let r = posT′ n c ; r′ = posF′ (snd r) cs in fst r ∷ fst r′ , snd r′

byPos : Tr → Tr
byPos t = fst (posT′ 0 t)

mutual
  sizeT : Tr → Nat
  sizeT (wire _)    = 1
  sizeT (node _ cs) = suc (sizeF cs)

  sizeF : List Tr → Nat
  sizeF []       = 0
  sizeF (c ∷ cs) = sizeT c + sizeF cs

mutual
  hasWire : Nat → Tr → Bool
  hasWire i (wire k)    = i ==ℕ k
  hasWire i (node _ cs) = hasWireF i cs

  hasWireF : Nat → List Tr → Bool
  hasWireF i []       = false
  hasWireF i (c ∷ cs) = hasWire i c ∨ hasWireF i cs

-- The lexicographic path order, with fuel sizeT s + sizeT t (each
-- recursive call lowers the sum).
mutual
  lpo : Nat → Tr → Tr → Bool
  lpo zero    _           _           = false
  lpo (suc n) (wire _)    _           = false
  lpo (suc n) (node f ss) (wire i)    = hasWireF i ss
  lpo (suc n) (node f ss) (node g ts) =
    anyGe n ss (node g ts) ∨
    ((g <ℕ f) ∧ allGt n (node f ss) ts) ∨
    ((f ==ℕ g) ∧ lexGt n ss ts ∧ allGt n (node f ss) ts)

  lpoGe : Nat → Tr → Tr → Bool
  lpoGe n s t = (s ==Tr t) ∨ lpo n s t

  anyGe : Nat → List Tr → Tr → Bool
  anyGe n []       t = false
  anyGe n (s ∷ ss) t = lpoGe n s t ∨ anyGe n ss t

  allGt : Nat → Tr → List Tr → Bool
  allGt n s []       = true
  allGt n s (t ∷ ts) = lpo n s t ∧ allGt n s ts

  lexGt : Nat → List Tr → List Tr → Bool
  lexGt n (s ∷ ss) (t ∷ ts) = if s ==Tr t then lexGt n ss ts else lpo n s t
  lexGt n _        _        = false

gtR : Tr → Tr → Bool
gtR s t = lpo (sizeT s + sizeT t) s t

isNode : Tr → Bool
isNode (node _ _) = true
isNode (wire _)   = false

-- A cell into an object, as an oriented rule (left side a node).
orient : Tr → Tr → Maybe (Tr × Tr)
orient l r =
  let l′ = byPos l ; r′ = byPos r in
  if isNode l′ ∧ gtR l′ r′ then just (l′ , r′)
  else if isNode r′ ∧ gtR r′ l′ then just (r′ , l′) else nothing

ruleOf : List Kd → Ty → Maybe (Tr × Tr)
ruleOf ks (arr (arr ⋆ _ _) s t) with img ks s | img ks t
... | just (l ∷ []) | just (r ∷ []) = orient l r
... | _             | _             = nothing
ruleOf ks _ = nothing

-- Every cell gives a rule.
rulesOf : List Kd → List Ty → Nat → Maybe (List (Tr × Tr))
rulesOf ks As zero    = just []
rulesOf ks As (suc j) =
  rulesOf ks As j >>= λ rs →
  if isCl ks j then (nthL As j >>= ruleOf ks >>= λ r → just (rs ++ (r ∷ []))) else just rs

-- Overlaps: unification with leaves as variables.
mutual
  unif : Tr → Tr → Bool
  unif (wire _)    _           = true
  unif _           (wire _)    = true
  unif (node j ps) (node k qs) = (j ==ℕ k) ∧ unifL ps qs

  unifL : List Tr → List Tr → Bool
  unifL []       []       = true
  unifL (p ∷ ps) (q ∷ qs) = unif p q ∧ unifL ps qs
  unifL _        _        = false

-- The proper subtrees that are nodes.
mutual
  innerT : Tr → List Tr
  innerT (wire _)    = []
  innerT (node _ cs) = innerF cs

  innerF : List Tr → List Tr
  innerF []                 = []
  innerF (wire x ∷ cs)      = innerF cs
  innerF (node j ds ∷ cs)   = node j ds ∷ (innerF ds ++ innerF cs)

-- Rule i against rule k: no overlap at the root (i ≠ k), none inside.
noOverlap : List (Tr × Tr) → Bool
noOverlap rs = all (λ ik → ok₂ (fst ik) (snd ik)) (pairs (lenL rs))
  where
  pairs : Nat → List (Nat × Nat)
  pairs n = concatP (upto n)
    where
    concatP : List Nat → List (Nat × Nat)
    concatP []       = []
    concatP (i ∷ is) = mapP i (upto n) ++ concatP is
      where
      mapP : Nat → List Nat → List (Nat × Nat)
      mapP i []       = []
      mapP i (k ∷ ks) = (i , k) ∷ mapP i ks
  ok₂ : Nat → Nat → Bool
  ok₂ i k with nthL rs i | nthL rs k
  ... | just (l , _) | just (l′ , _) =
    ((i ==ℕ k) ∨ not (unif l l′)) ∧ all (λ u → not (unif u l′)) (innerT l)
  ... | _ | _ = false

-- Normal forms, innermost first. The fuel bounds the depth plus the
-- chains of successive root rewrites; running out refuses, so it can
-- only make the check stricter.
match : Tr → Tr → Maybe (List Tr)
matchL : List Tr → List Tr → Maybe (List Tr)
match (wire _)    t           = just (t ∷ [])
match (node j ps) (node k ts) = if j ==ℕ k then matchL ps ts else nothing
match (node _ _)  (wire _)    = nothing
matchL []       []       = just []
matchL (p ∷ ps) (t ∷ ts) = match p t >>= λ a → matchL ps ts >>= λ b → just (a ++ b)
matchL _        _        = nothing

rootStep : List (Tr × Tr) → Tr → Maybe Tr
rootStep []             t = nothing
rootStep ((l , r) ∷ rs) t with match l t
... | just θ  = plugT r θ >>= λ p → if isNil (snd p) then just (fst p) else nothing
... | nothing = rootStep rs t

mutual
  normT : Nat → List (Tr × Tr) → Tr → Maybe Tr
  normT zero    rs t           = nothing
  normT (suc n) rs (wire x)    = just (wire x)
  normT (suc n) rs (node j cs) = normF n rs cs >>= λ cs′ → again n rs (node j cs′) (rootStep rs (node j cs′))

  again : Nat → List (Tr × Tr) → Tr → Maybe Tr → Maybe Tr
  again n rs t (just u) = normT n rs u
  again n rs t nothing  = just t

  normF : Nat → List (Tr × Tr) → List Tr → Maybe (List Tr)
  normF n rs []       = just []
  normF n rs (c ∷ cs) = normT n rs c >>= λ c′ → normF n rs cs >>= λ cs′ → just (c′ ∷ cs′)

fuel : Nat
fuel = 1000

-- Classes: the nodes of each rule are joined.
mutual
  nodesT : Tr → List Nat
  nodesT (wire _)    = []
  nodesT (node j cs) = j ∷ nodesF cs

  nodesF : List Tr → List Nat
  nodesF []       = []
  nodesF (c ∷ cs) = nodesT c ++ nodesF cs

repOf : List Kd → Nat → Nat
repOf ks j with lookupK ks j
... | just (nd _ _ r) = r
... | _               = j

joinAll : List Kd → List Nat → List Kd
joinAll ks []           = ks
joinAll ks (a ∷ [])     = ks
joinAll ks (a ∷ b ∷ js) = joinAll (merge (repOf ks a) (repOf ks b) ks) (b ∷ js)

joinRules : List Kd → List (Tr × Tr) → List Kd
joinRules ks []             = ks
joinRules ks ((l , r) ∷ rs) = joinRules (joinAll ks (nodesT l ++ nodesT r)) rs

-- The variables of Π that a type mentions (arguments only: coh's
-- telescope and type are closed).
mutual
  varsTm : Tm → List Nat
  varsTm (bvar zero j)   = j ∷ []
  varsTm (coh _ _ σ)     = varsSub σ
  varsTm (bnd _ _ _ σ)   = varsSub σ
  varsTm _               = []

  varsSub : Sub → List Nat
  varsSub ⟨⟩       = []
  varsSub (σ ,ₛ t) = varsSub σ ++ varsTm t

varsTy : Ty → List Nat
varsTy ⋆           = []
varsTy (arr B s u) = varsTy B ++ (varsTm s ++ varsTm u)

-- Fullness: every object and every class occurs in the type (a
-- variable, or an object of a node the type mentions). Unlike §2.4 it
-- is read on the whole type, not on each lowest map: the cylinder
-- comparison f₁ ∘ ⟪c₁⟫ ⇒ e ∘ f₀ ∘ ⟪c₀⟫ uses the copy-1 objects on one
-- side and the copy-0 ones on the other, and its inverse law has the
-- same map on both sides.
fullRW : List Kd → List Kd → Ty → Bool
fullRW ks₀ ks₁ A =
  let vs = varsTy A in
  all (λ i → not (needed ks₁ i) ∨ elem i (vs ++ (objsOf vs ++ mapN (repOf ks₁) vs))) (upto (lenL ks₀))
  where
  mapN : (Nat → Nat) → List Nat → List Nat
  mapN g []       = []
  mapN g (j ∷ js) = g j ∷ mapN g js
  objsOf : List Nat → List Nat
  objsOf []       = []
  objsOf (j ∷ js) = kdObjs (lookupK ks₀ j) ++ objsOf js

sameNF : List (Tr × Tr) → Maybe (List Tr) → Maybe (List Tr) → Bool
sameNF rs (just F) (just G) with normF fuel rs F | normF fuel rs G
... | just F′ | just G′ = F′ ==Trs G′
... | _       | _       = false
sameNF rs _        _        = false

atBottomRW : List Kd → List (Tr × Tr) → Maybe (Tm × (Tm × (Tm × Tm))) → Bool
atBottomRW ks₀ rs (just (X , (Y , (s , u)))) = sameNF rs (img ks₀ s) (img ks₀ u)
atBottomRW ks₀ rs nothing                    = false

is2 : Ty → Bool
is2 (arr (arr ⋆ _ _) _ _) = true
is2 _                     = false

-- Some inv 2-cell is not between two nodes.
rwMode : List Kd → List Ty → Bool
rwMode ks As = not (all (λ j → not (isCl ks j) ∨ okCell (nthL As j)) (upto (lenL ks)))
  where
  okCell : Maybe Ty → Bool
  okCell (just A) = not (is2 A) ∨ is-just (edge ks A)
  okCell nothing  = true

-- Cells over composites. Cells between nodes (and their higher cells)
-- are collapsed first, as in §2.4. A 2-cell with a composite boundary
-- is a *square*; it gives a rule on the collapsed trees. Squares with
-- the same rule form a group, and the 3-cells between them are its
-- *fillers*: a 3-cell whose two faces each mention exactly one square
-- (their other cells collapsed node cells). The squares and fillers of
-- each group must form a tree; the group is then one rule.

is3 : Ty → Bool
is3 (arr (arr (arr ⋆ _ _) _ _) _ _) = true
is3 _                               = false

hasClass : List Kd → List Ty → Nat → Bool
hasClass ks As j = is-just (classOf ks As j)

isSq : List Kd → List Ty → Nat → Bool
isSq ks As j = isCl ks j ∧ not (hasClass ks As j) ∧ is2orNo (nthL As j)
  where
  is2orNo : Maybe Ty → Bool
  is2orNo (just A) = is2 A
  is2orNo nothing  = false

isFill : List Kd → List Ty → Nat → Bool
isFill ks As j = isCl ks j ∧ not (hasClass ks As j) ∧ is3orNo (nthL As j)
  where
  is3orNo : Maybe Ty → Bool
  is3orNo (just A) = is3 A
  is3orNo nothing  = false

-- The squares a 2-cell term mentions.
sqsIn : List Kd → List Ty → Tm → List Nat
sqsIn ks As t = filter (isSq ks As) (varsTm t)

single : List Nat → Maybe Nat
single (a ∷ []) = just a
single _        = nothing

-- A filler's two faces: the squares it joins.
sameRule : Maybe (Tr × Tr) → Maybe (Tr × Tr) → Bool
sameRule (just (l , r)) (just (l′ , r′)) = (l ==Tr l′) ∧ (r ==Tr r′)
sameRule _              _                = false

faces : List Kd → List Ty → Ty → Maybe (Nat × Nat)
faces ks As (arr (arr (arr ⋆ X Y) p q) γ δ) =
  if clean γ ∧ clean δ then
    (single (sqsIn ks As γ) >>= λ a → single (sqsIn ks As δ) >>= λ b →
     if atArity a ∧ atArity b then just (a , b) else nothing)
  else nothing
  where
  -- The filler sits at its squares' own arity, unwhiskered: its lowest
  -- maps, as a rule, are the squares' rule (a filler on f ∘ s_a would
  -- not join s_a itself).
  atArity : Nat → Bool
  atArity a = sameRule (ruleOf ks (arr (arr ⋆ X Y) p q)) (nthL As a >>= ruleOf ks)
  -- A face is built from allowed heads, and its other cells are
  -- classed (collapsed node cells): no other filler, no unclassed cell.
  clean : Tm → Bool
  clean t = okTm t ∧ all (λ v → not (isCl ks v) ∨ hasClass ks As v ∨ isSq ks As v) (varsTm t)
faces ks As _ = nothing

ruleAt : List Kd → List Ty → Nat → Maybe (Tr × Tr)
ruleAt ks As j = nthL As j >>= ruleOf ks


-- The group of square a: its squares, and the fillers between them.
inGroup : List Kd → List Ty → Nat → Nat → Bool
inGroup ks As a j =
  (isSq ks As j ∧ sameRule (ruleAt ks As a) (ruleAt ks As j)) ∨
  (isFill ks As j ∧ facesIn (nthL As j >>= faces ks As))
  where
  facesIn : Maybe (Nat × Nat) → Bool
  facesIn (just (b , c)) = sameRule (ruleAt ks As a) (ruleAt ks As b)
  facesIn nothing        = false

-- Connected components by relabelling: each vertex carries a label.
relabel : Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
relabel a b []             = []
relabel a b ((v , l) ∷ vs) = (v , (if l ==ℕ b then a else l)) ∷ relabel a b vs

labelOf : Nat → List (Nat × Nat) → Nat
labelOf v []              = v
labelOf v ((w , l) ∷ ws)  = if v ==ℕ w then l else labelOf v ws

joinE : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
joinE ls []             = ls
joinE ls ((a , b) ∷ es) = joinE (relabel (labelOf a ls) (labelOf b ls) ls) es

pairUp : List Nat → List (Nat × Nat)
pairUp []       = []
pairUp (v ∷ vs) = (v , v) ∷ pairUp vs

-- The first square of its group (a representative).
firstSq : List Kd → List Ty → Nat → Bool
firstSq ks As a = isSq ks As a ∧ all (λ j → not (j <ℕ a) ∨ not (isSq ks As j) ∨ not (sameRule (ruleAt ks As a) (ruleAt ks As j)))
                                     (upto (lenL ks))

-- A group is a tree: its fillers, as undirected edges between its
-- squares, connect them, and there is one fewer filler than squares.
-- (Inverted, a tree of invertible cells is contractible; the order of
-- the entries and the direction of each filler do not matter.)
groupTree : List Kd → List Ty → Nat → Bool
groupTree ks As a =
  let ms = filter (inGroup ks As a) (upto (lenL ks))
      vs = filter (isSq ks As) ms
      es = edgesOf (filter (isFill ks As) ms)
      ls = joinE (pairUp vs) es
      r  = labelOf a ls
  in (suc (lenL es) ==ℕ lenL vs) ∧ all (λ v → labelOf v ls ==ℕ r) vs
  where
  edgesOf : List Nat → List (Nat × Nat)
  edgesOf []       = []
  edgesOf (j ∷ js) with nthL As j >>= faces ks As
  ... | just bc = bc ∷ edgesOf js
  ... | nothing = edgesOf js

-- Every cell is classed (§2.4), a square with a rule, or a filler whose
-- faces are squares of one group; each node class is a pasting context
-- and each group is a tree.
cellsRW : List Kd → List Ty → Bool
cellsRW ks As =
  all (λ j → not (isCl ks j) ∨ hasClass ks As j ∨ (isSq ks As j ∧ is-just (ruleAt ks As j)) ∨
             (isFill ks As j ∧ goodFill (nthL As j >>= faces ks As))) (upto (lenL ks)) ∧
  all (λ j → not (isRep ks j) ∨ classPs ks As j) (upto (lenL ks)) ∧
  all (λ a → not (firstSq ks As a) ∨ groupTree ks As a) (upto (lenL ks))
  where
  goodFill : Maybe (Nat × Nat) → Bool
  goodFill (just (b , c)) = sameRule (ruleAt ks As b) (ruleAt ks As c)
  goodFill nothing        = false

-- One rule per group.
groupRules : List Kd → List Ty → Nat → Maybe (List (Tr × Tr))
groupRules ks As zero    = just []
groupRules ks As (suc j) =
  groupRules ks As j >>= λ rs →
  if firstSq ks As j then (ruleAt ks As j >>= λ r → just (rs ++ (r ∷ []))) else just rs

sideRW : List Ty → List Kd → Ty → Bool
sideRW As ks₀ (arr B s u) =
  let ks = collapse ks₀ As in
  cellsRW ks As ∧ go ks (groupRules ks As (lenL ks))
  where
  go : List Kd → Maybe (List (Tr × Tr)) → Bool
  go ks (just rs) = noOverlap rs ∧ okTy B ∧ okTm s ∧ okTm u ∧ atBottomRW ks rs (lowest B s u) ∧
                    fullRW ks (joinRules ks rs) (arr B s u)
  go ks nothing   = false
sideRW As ks₀ ⋆ = false

sideA : List Ty → Maybe (List Kd) → Ty → Bool
sideA As (just ks₀) (arr B s u) =
  if rwMode ks₀ As then sideRW As ks₀ (arr B s u) else
  (let ks = collapse ks₀ As in
   cellsOK ks As ∧ okTy B ∧ okTm s ∧ okTm u ∧ atBottom ks (lowest B s u))
sideA _  _          _           = false

shSide : Ctx → Bool
shSide ε             = false
shSide (Π ▸[ ms ] A) = isNil ms ∧ isNil (fvTel (Π ▸[ ms ] A)) ∧ sideA (tysOf Π) (kindsOf Π) A

shArgs : Ctx → Ctx
shArgs ε            = ε
shArgs (Π ▸[ _ ] _) = Π

shRes : Ctx → Ty
shRes ε            = ⋆
shRes (_ ▸[ _ ] A) = A

