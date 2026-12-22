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

classOf : List Kd → List Ty → Nat → Maybe Nat
classOf ks As j with lookupK ks j
... | just (nd _ _ r) = just r
... | just cl         = nthL As j >>= lowMap ks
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

-- The two maps at the lowest level of a cell type, with their hom.
lowest : Ty → Tm → Tm → Maybe (Tm × (Tm × (Tm × Tm)))
lowest ⋆             s u = nothing
lowest (arr ⋆ X Y)   s u = just (X , (Y , (s , u)))
lowest (arr B s′ u′) s u = lowest B s′ u′

sameImg : List Kd → Tm → Tm → Maybe (List Tr) → Maybe (List Tr) → Bool
sameImg ks X Y (just F) (just G) = (F ==Trs G) ∧ full ks F X Y ∧ full ks G X Y
sameImg ks X Y _        _        = false

atBottom : List Kd → Maybe (Tm × (Tm × (Tm × Tm))) → Bool
atBottom ks (just (X , (Y , (s , u)))) = sameImg ks X Y (img ks s) (img ks u)
atBottom ks nothing                    = false

sideA : List Ty → Maybe (List Kd) → Ty → Bool
sideA As (just ks₀) (arr B s u) =
  let ks = collapse ks₀ As in
  cellsOK ks As ∧ okTy B ∧ okTm s ∧ okTm u ∧ atBottom ks (lowest B s u)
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

