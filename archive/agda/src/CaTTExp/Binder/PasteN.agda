------------------------------------------------------------------------
-- Chains of cells in any dimension, and cells inserted into them
-- (ledger S52 (b3): J1 at cells of dimension ≥ 3 over corrected
-- 2-cells, CaTTExp.Binder.BrepInit).
--
-- CaTTExp.Binder.Paste3 with the hom x → y replaced by a sphere B of
-- any dimension k: a chain is a list of (k+1)-cells u₁ : g₀ ⇒ g₁, …,
-- uₙ : gₙ₋₁ ⇒ gₙ between k-cells of B, composed along trees `E`
-- (`vR` the composite rwT k 0, `vL` the form lwT k 0). On top of
-- that:
--
--   * `Cl`, a cell with its type, and `whiskCl`, the whisker of a cell
--     of any dimension > k+1 into a tree along a path (right whiskers
--     at vR nodes, left at vL nodes), with its type;
--   * coherence steps between two trees over the same atoms, whose
--     leaves may also be identities on the chain's k-cells (`LS`);
--   * insertion contexts `QI`: the chain's pasting context with, at
--     some leaves, a chain of (k+2)-cells attached (each inserted cell
--     top-dimensional with variable boundaries, as in BrepInit's
--     `lift`), and `cohQI`, a coherence over such a context given its
--     type as a function of the context's variables;
--   * `dcoh`, the (k+2)-cell that whiskers one inserted cell into a
--     tree, as one composition coherence.
--
-- Nothing here is proved well typed: it is a term builder, and the
-- certified checker checks the result. For k = 1 the chain functions
-- are written to give Paste3's terms (design intent, not tested).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature
open import CaTTExp.Naturality.DimOne using (K₁)

module CaTTExp.Binder.PasteN (𝕊 : Signature) where

open Signature 𝕊
import CaTTExp.Binder.Cyl 𝕊 K₁ as Cy
open import CaTTExp.Binder.Paste3 𝕊 public
  using (E; lf; vR; vL; Leaf; leaf; lt; lu; Dir′; L′; R′; nthL; lenL)
open Leaf using (ls)

private
  v : Nat → Tm
  v = var
  bad : Tm
  bad = coh ε ⋆ ⟨⟩

------------------------------------------------------------------------
-- The generic k-sphere: variables x₀, y₀ : ⋆, x₁, y₁ : x₀ → y₀, …,
-- and the type of its k-cells.

sphTy : Nat → Ty
sphTy zero    = ⋆
sphTy (suc k) = arr (sphTy k) (v (k + k)) (v (suc (k + k)))

sphCtx : Nat → Ctx
sphCtx zero    = ε
sphCtx (suc k) = sphCtx k ▸ sphTy k ▸ sphTy k

-- The identity on a k-cell g of the sphere B (dim B = k).
idK : Ty → Tm → Tm
idK B g = coh (sphCtx k ▸ sphTy k) (arr (sphTy k) (v (k + k)) (v (k + k))) (Cy.sphSub B ,ₛ g)
  where k = dim B

------------------------------------------------------------------------
-- Cells with their types.

record Cl : Set where
  constructor cl
  field ct : Tm
        cty : Ty
open Cl public

srcT tgtT : Ty → Tm
srcT ⋆           = bad
srcT (arr _ s _) = s
tgtT ⋆           = bad
tgtT (arr _ _ t) = t

baseT : Ty → Ty
baseT ⋆           = ⋆
baseT (arr A _ _) = A

toLeaf : Cl → Leaf
toLeaf c = leaf (ct c) (srcT (cty c)) (tgtT (cty c))

-- The types of the whiskers rwT k j c C z h and lwT k j h x c C.
rwTy : Nat → Nat → Ty → Tm → Tm → Ty
rwTy k j ⋆ z h                  = ⋆
rwTy k zero    (arr B s m) z h  = arr B s z
rwTy k (suc j) (arr C a a′) z h = arr (rwTy k j C z h) (Cy.rwT k j a C z h) (Cy.rwT k j a′ C z h)

lwTy : Nat → Nat → Tm → Tm → Ty → Ty
lwTy k j h x ⋆                  = ⋆
lwTy k zero    h x (arr B m t)  = arr B x t
lwTy k (suc j) h x (arr C a a′) = arr (lwTy k j h x C) (Cy.lwT k j h x a C) (Cy.lwT k j h x a′ C)

-- Vertical composite of two cells along their common boundary.
vcCl : Cl → Cl → Cl
vcCl Φ Ψ = cl (Cy.rwT (dim (cty Φ) ∸ 1) 0 (ct Φ) (cty Φ) (tgtT (cty Ψ)) (ct Ψ))
              (arr (baseT (cty Φ)) (srcT (cty Φ)) (tgtT (cty Ψ)))

vcsCl : Cl → List Cl → Cl
vcsCl acc []       = acc
vcsCl acc (c ∷ cs) = vcsCl (vcCl acc c) cs

------------------------------------------------------------------------
-- Chains in a sphere B.

ev : Ty → List Leaf → E → Tm × Tm × Tm
ev B ls (lf i) = lt (nthL ls i) , Leaf.ls (nthL ls i) , lu (nthL ls i)
ev B ls (vR e₁ e₂) with ev B ls e₁ | ev B ls e₂
... | a , s , m | b , _ , t = Cy.rwT (dim B) 0 a (arr B s m) t b , s , t
ev B ls (vL e₁ e₂) with ev B ls e₁ | ev B ls e₂
... | a , s , m | b , _ , t = Cy.lwT (dim B) 0 a s b (arr B m t) , s , t

trm : Tm × Tm × Tm → Tm
trm (a , _ , _) = a

evCl : Ty → List Leaf → E → Cl
evCl B ls e with ev B ls e
... | a , s , t = cl a (arr B s t)

-- The pasting context of a chain of n (k+1)-cells: the sphere, g₀,
-- then gᵢ, uᵢ : gᵢ₋₁ ⇒ gᵢ.
gIx : Nat → Nat → Nat
gIx k zero    = k + k
gIx k (suc j) = suc (k + k + (j + j))

Qn : Nat → Nat → Ctx
Qn k zero    = sphCtx k ▸ sphTy k
Qn k (suc n) = Qn k n ▸ sphTy k ▸ arr (sphTy k) (v (gIx k n)) (v (gIx k (suc n)))

varLeaves : Nat → Nat → List Leaf
varLeaves k n = go 0 n
  where
  go : Nat → Nat → List Leaf
  go i zero    = []
  go i (suc r) = leaf (v (suc (gIx k (suc i)))) (v (gIx k i)) (v (gIx k (suc i))) ∷ go (suc i) r

actSub : Ty → List Leaf → Sub
actSub B []       = ⟨⟩
actSub B (l ∷ ls) = go (Cy.sphSub B ,ₛ Leaf.ls l) (l ∷ ls)
  where
  go : Sub → List Leaf → Sub
  go σ []       = σ
  go σ (l ∷ ls) = go (σ ,ₛ lu l ,ₛ lt l) ls

-- A leaf of a step: an atom of the chain, or the identity on its j-th
-- k-cell (g₀ the first atom's source, gⱼ the j-th atom's target).
data LS : Set where
  at  : Nat → LS
  idg : Nat → LS

gAt : List Leaf → Nat → Tm
gAt ls zero    = Leaf.ls (nthL ls 0)
gAt ls (suc j) = lu (nthL ls j)

specs : Ty → List Leaf → List LS → List Leaf
specs B ls []           = []
specs B ls (at i ∷ xs)  = nthL ls i ∷ specs B ls xs
specs B ls (idg j ∷ xs) = leaf (idK B (gAt ls j)) (gAt ls j) (gAt ls j) ∷ specs B ls xs

allAt : Nat → List LS
allAt n = go 0 n
  where
  go : Nat → Nat → List LS
  go i zero    = []
  go i (suc r) = at i ∷ go (suc i) r

-- A coherence between two trees over the atoms (one coh over Qn).
cohStep : Ty → List Leaf → List LS → E → List LS → E → Cl
cohStep B ls sl e₁ tl e₂ =
  cl (coh (Qn k n) (arr (arr (sphTy k) (v (gIx k 0)) (v (gIx k n)))
                        (trm (ev (sphTy k) (specs (sphTy k) vl sl) e₁))
                        (trm (ev (sphTy k) (specs (sphTy k) vl tl) e₂)))
          (actSub B ls))
     (arr (arr B (gAt ls 0) (gAt ls n)) (trm (ev B (specs B ls sl) e₁)) (trm (ev B (specs B ls tl) e₂)))
  where
  k = dim B
  n = lenL ls
  vl = varLeaves k n

------------------------------------------------------------------------
-- Whiskers into a tree.

whiskCl : Ty → List Leaf → E → List Dir′ → Cl → Cl
whiskCl B ls (vR e₁ e₂) (L′ ∷ p) c with whiskCl B ls e₁ p c | ev B ls e₂
... | Ψ | (b , _ , t) = cl (Cy.rwT k j (ct Ψ) (cty Ψ) t b) (rwTy k j (cty Ψ) t b)
  where k = dim B
        j = dim (cty Ψ) ∸ suc k
whiskCl B ls (vL e₁ e₂) (R′ ∷ p) c with ev B ls e₁ | whiskCl B ls e₂ p c
... | (a , s , _) | Ψ = cl (Cy.lwT k j a s (ct Ψ) (cty Ψ)) (lwTy k j a s (cty Ψ))
  where k = dim B
        j = dim (cty Ψ) ∸ suc k
whiskCl B ls e _ c = c

-- Φ at a path, with the new chain and tree after it (Paste3's gstep).
gstepCl : Ty → List Leaf → E → List Dir′ → Cl → List Leaf → E → Cl
gstepCl B ls e p Φ ls′ e′ with whiskCl B ls e p Φ
... | Ψ = cl (ct Ψ) (arr (baseT (cty Ψ)) (srcT (cty Ψ)) (trm (ev B ls′ e′)))

-- Is the path to leaf j of a tree legal for whiskCl (right child only
-- under vL, left only under vR)? If so, the path.
pathTo : E → Nat → Maybe (List Dir′)
pathTo (lf i) j = if i ==ℕ j then just [] else nothing
pathTo (vR e₁ e₂) j with pathTo e₁ j
... | just p  = just (L′ ∷ p)
... | nothing = nothing
pathTo (vL e₁ e₂) j with pathTo e₂ j
... | just p  = just (R′ ∷ p)
... | nothing = nothing

------------------------------------------------------------------------
-- Insertion contexts: the chain with, at leaf i, rᵢ cells of dimension
-- k+2 attached (u = u⁰ ⇛ u¹ ⇛ … ⇛ u^rᵢ, each step a variable).

record Slot : Set where
  constructor slot
  field sgs sgt : Nat
        sus sds : List Nat
open Slot public

private
  nthN : List Nat → Nat → Nat
  nthN []       _       = 0
  nthN (x ∷ _)  zero    = x
  nthN (_ ∷ xs) (suc n) = nthN xs n

  insC : Nat → Nat → Nat → Nat → Ctx → Nat → Ctx × (List Nat × List Nat)
  insC k gp g pu Γ zero    = Γ , ([] , [])
  insC k gp g pu Γ (suc r)
    with insC k gp g (len Γ)
           (Γ ▸ arr (sphTy k) (v gp) (v g) ▸ arr (arr (sphTy k) (v gp) (v g)) (v pu) (v (len Γ))) r
  ... | Γ′ , (us , ds) = Γ′ , (len Γ ∷ us , suc (len Γ) ∷ ds)

  qiGo : Nat → Nat → Ctx → List Nat → Ctx × List Slot
  qiGo k gp Γ [] = Γ , []
  qiGo k gp Γ (r ∷ rs)
    with insC k gp (len Γ) (suc (len Γ)) (Γ ▸ sphTy k ▸ arr (sphTy k) (v gp) (v (len Γ))) r
  ... | Γ₁ , (us , ds) with qiGo k (len Γ) Γ₁ rs
  ...   | Γ₂ , sl = Γ₂ , (slot gp (len Γ) (suc (len Γ) ∷ us) ds ∷ sl)

QI : Nat → List Nat → Ctx × List Slot
QI k rs = qiGo k (k + k) (sphCtx k ▸ sphTy k) rs

-- The variables of an insertion context, as leaves and cells.
record View : Set where
  constructor view
  field vB    : Ty
        vLeaf : Nat → Nat → Leaf    -- leaf i, version t
        vCell : Nat → Nat → Cl      -- leaf i, inserted cell t (from 1)
open View public

private
  nthS : List Slot → Nat → Slot
  nthS []       _       = slot 0 0 [] []
  nthS (x ∷ _)  zero    = x
  nthS (_ ∷ xs) (suc n) = nthS xs n

varView : Nat → List Slot → View
varView k sl = view (sphTy k) lv cv
  where
  lv : Nat → Nat → Leaf
  lv i t = leaf (v (nthN (sus (nthS sl i)) t)) (v (sgs (nthS sl i))) (v (sgt (nthS sl i)))
  cv : Nat → Nat → Cl
  cv i zero    = cl bad ⋆
  cv i (suc t) = cl (v (nthN (sds (nthS sl i)) t))
                    (arr (arr (sphTy k) (v (sgs (nthS sl i))) (v (sgt (nthS sl i))))
                         (v (nthN (sus (nthS sl i)) t)) (v (nthN (sus (nthS sl i)) (suc t))))

-- The values of an insertion context: per leaf, the leaf and the
-- inserted cells (each with the next version of the leaf it reaches).
record SlotVal : Set where
  constructor sv
  field svLeaf : Leaf
        svIns  : List (Tm × Tm)    -- (next version uᵗ, inserted cell)
open SlotVal public

qiRs : List SlotVal → List Nat
qiRs []       = []
qiRs (s ∷ ss) = lenP (svIns s) ∷ qiRs ss
  where
  lenP : List (Tm × Tm) → Nat
  lenP []       = 0
  lenP (_ ∷ xs) = suc (lenP xs)

qiSub : Ty → List SlotVal → Sub
qiSub B []       = ⟨⟩
qiSub B (s ∷ ss) = go (Cy.sphSub B ,ₛ Leaf.ls (svLeaf s)) (s ∷ ss)
  where
  ins : Sub → List (Tm × Tm) → Sub
  ins σ []             = σ
  ins σ ((u , d) ∷ xs) = ins (σ ,ₛ u ,ₛ d) xs
  go : Sub → List SlotVal → Sub
  go σ []       = σ
  go σ (s ∷ ss) = go (ins (σ ,ₛ lu (svLeaf s) ,ₛ lt (svLeaf s)) (svIns s)) ss

-- A coherence over the insertion context of the given values, its type
-- a function of the context's variables (k = dim B). Its type is that
-- type substituted, i.e. exactly what the checker infers.
cohQI : Ty → List SlotVal → (View → Ty) → Cl
cohQI B vals Tf with QI (dim B) (qiRs vals)
... | Γ , sl = cl (coh Γ Tv σ) (Tv [ σ ]ty)
  where
  Tv = Tf (varView (dim B) sl)
  σ  = qiSub B vals

-- The leaves of a view at the given versions (version t at the listed
-- leaves, 0 elsewhere), n leaves.
leavesAt : View → Nat → List (Nat × Nat) → List Leaf
leavesAt V n vs = go 0 n
  where
  ver : Nat → List (Nat × Nat) → Nat
  ver i []             = 0
  ver i ((j , t) ∷ xs) = if i ==ℕ j then t else ver i xs
  go : Nat → Nat → List Leaf
  go i zero    = []
  go i (suc r) = vLeaf V i (ver i vs) ∷ go (suc i) r

setL : List Leaf → Nat → Leaf → List Leaf
setL []       _       _ = []
setL (_ ∷ xs) zero    y = y ∷ xs
setL (x ∷ xs) (suc n) y = x ∷ setL xs n y

-- δ : lt (ls j) ⇛ lt l′ whiskered into the tree e, as one composition
-- coherence over the chain with δ inserted at j.
dcoh : Ty → List Leaf → E → Nat → Leaf → Tm → Cl
dcoh B ls e j l′ δ = cohQI B (vals 0 ls) Tf
  where
  n = lenL ls
  vals : Nat → List Leaf → List SlotVal
  vals i []       = []
  vals i (l ∷ xs) = sv l (if i ==ℕ j then ((lt l′ , δ) ∷ []) else []) ∷ vals (suc i) xs
  Tf : View → Ty
  Tf V = arr (arr (vB V) (gAt l0 0) (gAt l0 n)) (trm (ev (vB V) l0 e)) (trm (ev (vB V) l1 e))
    where
    l0 = leavesAt V n []
    l1 = leavesAt V n ((j , 1) ∷ [])

-- The same cell in whisker form where the path to j is legal, else as
-- dcoh. (δ given with its type.)
dcell : Ty → List Leaf → E → Nat → Leaf → Cl → Cl
dcell B ls e j l′ δ with pathTo e j
... | just p  = whiskCl B ls e p δ
... | nothing = dcoh B ls e j l′ (ct δ)

------------------------------------------------------------------------
-- Subtrees.

takeL dropL : Nat → List Leaf → List Leaf
takeL zero    _        = []
takeL (suc n) []       = []
takeL (suc n) (x ∷ xs) = x ∷ takeL n xs
dropL zero    xs       = xs
dropL (suc n) []       = []
dropL (suc n) (_ ∷ xs) = dropL n xs

subAt : E → List Dir′ → E
subAt (vR e₁ e₂) (L′ ∷ p) = subAt e₁ p
subAt (vR e₁ e₂) (R′ ∷ p) = subAt e₂ p
subAt (vL e₁ e₂) (L′ ∷ p) = subAt e₁ p
subAt (vL e₁ e₂) (R′ ∷ p) = subAt e₂ p
subAt e          _        = e

minLf cntLf : E → Nat
minLf (lf i)     = i
minLf (vR e₁ _)  = minLf e₁
minLf (vL e₁ _)  = minLf e₁
cntLf (lf _)     = 1
cntLf (vR e₁ e₂) = cntLf e₁ + cntLf e₂
cntLf (vL e₁ e₂) = cntLf e₁ + cntLf e₂

-- Leaves renumbered by f.
mapE : (Nat → Nat) → E → E
mapE f (lf i)     = lf (f i)
mapE f (vR e₁ e₂) = vR (mapE f e₁) (mapE f e₂)
mapE f (vL e₁ e₂) = vL (mapE f e₁) (mapE f e₂)

-- The subtree at p replaced by one leaf (its first index), the later
-- leaves renumbered.
collapse : E → List Dir′ → E
collapse e p = go e p
  where
  i₀ r : Nat
  i₀ = minLf (subAt e p)
  r  = cntLf (subAt e p)
  sh : Nat → Nat
  sh i = if i <ℕ i₀ + r then i else (i ∸ (r ∸ 1))
  go : E → List Dir′ → E
  go (vR e₁ e₂) (L′ ∷ p) = vR (go e₁ p) (mapE sh e₂)
  go (vR e₁ e₂) (R′ ∷ p) = vR (mapE sh e₁) (go e₂ p)
  go (vL e₁ e₂) (L′ ∷ p) = vL (go e₁ p) (mapE sh e₂)
  go (vL e₁ e₂) (R′ ∷ p) = vL (mapE sh e₁) (go e₂ p)
  go _          _        = lf i₀

-- The leaves of a chain with the subtree at p replaced by its composite.
collapseL : Ty → List Leaf → E → List Dir′ → List Leaf
collapseL B ls e p with ev B ls (subAt e p)
... | a , s , t = takeL i₀ ls ++ (leaf a s t ∷ dropL (i₀ + cntLf (subAt e p)) ls)
  where i₀ = minLf (subAt e p)

-- dcell inside a subtree es of the chain (dcoh over the subtree's own
-- leaves when the path is not legal).
dcellSub : Ty → List Leaf → E → Nat → Leaf → Cl → Cl
dcellSub B ls es j l′ δ with pathTo es j
... | just p  = whiskCl B ls es p δ
... | nothing = dcoh B (takeL (cntLf es) (dropL (minLf es) ls)) (mapE (λ i → i ∸ minLf es) es)
                     (j ∸ minLf es) l′ (ct δ)

eqE : E → E → Bool
eqE (lf i)     (lf j)     = i ==ℕ j
eqE (vR a b)   (vR c d)   = eqE a c ∧ eqE b d
eqE (vL a b)   (vL c d)   = eqE a c ∧ eqE b d
eqE _          _          = false

------------------------------------------------------------------------
-- Naturality squares. A chain step s : P ⇛ P′ whose chain has one leaf
-- (the "c-leaf") replaced by another, joined by an inserted cell δ,
-- gives a square
--
--   D ∗ s′  ⇛  s ∗ D′     (D : P ⇛ P[c′], D′ : P′ ⇛ P′[c′], δ whiskered in)
--
-- one dimension up. Each builder returns the square and the forms of D
-- and D′ it uses, with conversions (coherences) from and to the
-- canonical form `dcell` of the chain at that stage when they differ.

-- The square of a coherence step over atoms ls (c-leaf atom j, its
-- other version l′, δ : lt (ls j) ⇛ lt l′).
posAt : List LS → Nat → Nat
posAt []           j = 0
posAt (at i ∷ xs)  j = if i ==ℕ j then 0 else suc (posAt xs j)
posAt (idg _ ∷ xs) j = suc (posAt xs j)

sqType : Cl → Cl → Cl → Cl → Ty
sqType D s′ s D′ = arr (arr (baseT (cty D)) (srcT (cty D)) (tgtT (cty s′))) (ct (vcCl D s′)) (ct (vcCl s D′))

oneIns : List Leaf → Nat → Leaf → Tm → List SlotVal
oneIns ls j l′ δ = go 0 ls
  where
  go : Nat → List Leaf → List SlotVal
  go i []       = []
  go i (l ∷ xs) = sv l (if i ==ℕ j then ((lt l′ , δ) ∷ []) else []) ∷ go (suc i) xs

sqCoh : Ty → List Leaf → List LS → E → List LS → E → Nat → Leaf → Cl → Cl
sqCoh B ls sl e₁ tl e₂ j l′ δ = cohQI B (oneIns ls j l′ (ct δ)) Tf
  where
  n = lenL ls
  Tf : View → Ty
  Tf V = sqType D s′ s D′
    where
    a0 = leavesAt V n []
    a1 = leavesAt V n ((j , 1) ∷ [])
    s  = cohStep (vB V) a0 sl e₁ tl e₂
    s′ = cohStep (vB V) a1 sl e₁ tl e₂
    jS = posAt sl j
    jT = posAt tl j
    D  = dcell (vB V) (specs (vB V) a0 sl) e₁ jS (vLeaf V j 1) (vCell V j 1)
    D′ = dcell (vB V) (specs (vB V) a0 tl) e₂ jT (vLeaf V j 1) (vCell V j 1)

-- A conversion between two forms of the cell whiskering δ into a chain:
-- one coherence over the chain with δ inserted at j, its two sides given
-- as functions of the view.
convQI : Ty → List Leaf → Nat → Leaf → Cl → (View → Cl) → (View → Cl) → Cl
convQI B ls j l′ δ F G = cohQI B (oneIns ls j l′ (ct δ)) Tf
  where
  Tf : View → Ty
  Tf V = arr (cty (F V)) (ct (F V)) (ct (G V))

-- The square of a step Φ at path p, Φ off the c-leaf j: one coherence
-- over the chain with the subtree at p collapsed to a leaf φ (Φ
-- inserted there) and δ at the c-leaf. Returns (conv-in?, square,
-- conv-out?) as a list of (window offset, cell) pairs: offset 0 is the
-- D before the step, 1 the D after it, and the square is at width 2.
record Sq : Set where
  constructor sqr
  field sqC      : Cl            -- the square
        sqD sqD′ : Cl            -- its D and D′ (actual)
        sqInF    : View → Cl     -- the form of D over the chain before (δ at the c-leaf)
        sqOutF   : View → Cl     -- the form of D′ over the chain after
open Sq public

sqDisj : Ty → List Leaf → E → List Dir′ → Cl → List Leaf → E → Nat → Leaf → Cl → Sq
sqDisj B ls e p Φ ls′ e′ j l′ δ =
  sqr (cohQI B vals Tf) (dcell B lc0 e* j* l′ δ) (dcell B lc1 e* j* l′ δ) inF outF
  where
  es  = subAt e p
  es′ = subAt e′ p
  i₀  = minLf es
  r   = cntLf es
  r′  = cntLf es′
  e*  = collapse e p
  j*  = if j <ℕ i₀ then j else (j ∸ (r ∸ 1))
  jN  = if j <ℕ i₀ then j else ((j ∸ r) + r′)
  n*  = lenL ls ∸ (r ∸ 1)
  lc0 = collapseL B ls e p
  lc1 = collapseL B ls′ e′ p
  vals : List SlotVal
  vals = go 0 lc0
    where
    go : Nat → List Leaf → List SlotVal
    go i []       = []
    go i (l ∷ xs) =
      sv l (if i ==ℕ i₀ then ((trm (ev B ls′ es′) , ct Φ) ∷ [])
            else if i ==ℕ j* then ((lt l′ , ct δ) ∷ []) else []) ∷ go (suc i) xs
  Tf : View → Ty
  Tf V = sqType D s′ s D′
    where
    a : Nat → Nat → List Leaf
    a tφ tx = leavesAt V n* ((i₀ , tφ) ∷ (j* , tx) ∷ [])
    s  = gstepCl (vB V) (a 0 0) e* p (vCell V i₀ 1) (a 1 0) e*
    s′ = gstepCl (vB V) (a 0 1) e* p (vCell V i₀ 1) (a 1 1) e*
    D  = dcell (vB V) (a 0 0) e* j* (vLeaf V j* 1) (vCell V j* 1)
    D′ = dcell (vB V) (a 1 0) e* j* (vLeaf V j* 1) (vCell V j* 1)
  inF outF : View → Cl
  inF  V = dcell (vB V) (collapseL (vB V) (leavesAt V (lenL ls) []) e p) e* j* (vLeaf V j 1) (vCell V j 1)
  outF V = dcell (vB V) (collapseL (vB V) (leavesAt V (lenL ls′) []) e′ p) e* j* (vLeaf V jN 1) (vCell V jN 1)

-- The square of a step Φ at path p whose subtree contains the c-leaf,
-- given Φ (at c), Φ′ (at c′) and Ω : DΦ ∗ Φ′ ⇛ Φ ∗ DΦ′ (DΦ, DΦ′ the
-- cells whiskering δ, δN into Φ's source and target subtrees, `dcellSub`):
--
--   w(DΦ) ∗ w(Φ′)  ⇛  w(DΦ ∗ Φ′)  ⇛  w(Φ ∗ DΦ′)  ⇛  w(Φ) ∗ w(DΦ′)
--
-- (w the whisker into the tree at p; the outer two are coherences over
-- the chain with the subtree collapsed and two cells inserted there).
-- ls, ls′ the chains at c before and after; lsc, lsc′ at c′; j, jN the
-- c-leaf before and after; l′, lN′ its versions at c′.
phiParts : Ty → List Leaf → List Leaf → E → List Dir′ → List Leaf → List Leaf → E
         → Nat → Leaf → Cl → Nat → Leaf → Cl → Cl × Cl
phiParts B ls lsc e p ls′ lsc′ e′ j l′ δ jN lN′ δN =
  dcellSub B ls (subAt e p) j l′ δ , dcellSub B ls′ (subAt e′ p) jN lN′ δN

module SqPhi (B : Ty) (ls lsc : List Leaf) (e : E) (p : List Dir′) (ls′ lsc′ : List Leaf) (e′ : E)
             (j : Nat) (l′ : Leaf) (δ : Cl) (jN : Nat) (lN′ : Leaf) (δN : Cl) (Φ Φ′ Ω : Cl) where
  es  = subAt e p
  es′ = subAt e′ p
  i₀  = minLf es
  e*  = collapse e p
  n*  = lenL ls ∸ (cntLf es ∸ 1)
  DΦ  = fst (phiParts B ls lsc e p ls′ lsc′ e′ j l′ δ jN lN′ δN)
  DΦ′ = snd (phiParts B ls lsc e p ls′ lsc′ e′ j l′ δ jN lN′ δN)
  wΩ  = whiskCl B ls e p Ω
  -- w X ∗ w Y ⇛ w (X ∗ Y), and back, over the collapsed chain with
  -- X, Y inserted at φ.
  two : List Leaf → Tm → Cl → Tm → Cl → List SlotVal
  two lc φ₁ X φ₂ Y = go 0 lc
    where
    go : Nat → List Leaf → List SlotVal
    go i []       = []
    go i (l ∷ xs) = sv l (if i ==ℕ i₀ then ((φ₁ , ct X) ∷ (φ₂ , ct Y) ∷ []) else []) ∷ go (suc i) xs
  wv : View → Nat → Cl → Cl
  wv V t c = whiskCl (vB V) (leavesAt V n* ((i₀ , t) ∷ [])) e* p c
  dI dO : Cl
  dI = cohQI B (two (collapseL B ls e p) (trm (ev B lsc es)) DΦ (trm (ev B lsc′ es′)) Φ′) Tf
    where
    Tf : View → Ty
    Tf V = arr (arr (baseT (cty wX)) (srcT (cty wX)) (tgtT (cty wY))) (ct (vcCl wX wY))
               (ct (wv V 0 (vcCl (vCell V i₀ 1) (vCell V i₀ 2))))
      where
      wX = wv V 0 (vCell V i₀ 1)
      wY = wv V 1 (vCell V i₀ 2)
  dO = cohQI B (two (collapseL B ls e p) (trm (ev B ls′ es′)) Φ (trm (ev B lsc′ es′)) DΦ′) Tf
    where
    Tf : View → Ty
    Tf V = arr (arr (baseT (cty wX)) (srcT (cty wX)) (tgtT (cty wY)))
               (ct (wv V 0 (vcCl (vCell V i₀ 1) (vCell V i₀ 2)))) (ct (vcCl wX wY))
      where
      wX = wv V 0 (vCell V i₀ 1)
      wY = wv V 1 (vCell V i₀ 2)
  inF outF : View → Cl
  inF  V = whiskCl (vB V) (leavesAt V (lenL ls) []) e p
             (dcellSub (vB V) (leavesAt V (lenL ls) []) es j (vLeaf V j 1) (vCell V j 1))
  outF V = whiskCl (vB V) (leavesAt V (lenL ls′) []) e′ p
             (dcellSub (vB V) (leavesAt V (lenL ls′) []) es′ jN (vLeaf V jN 1) (vCell V jN 1))

  result : Sq
  result = sqr (vcCl (vcCl dI wΩ) dO) (whiskCl B ls e p DΦ) (whiskCl B ls′ e′ p DΦ′) inF outF

sqPhi : Ty → List Leaf → List Leaf → E → List Dir′ → List Leaf → List Leaf → E
      → Nat → Leaf → Cl → Nat → Leaf → Cl → Cl → Cl → Cl → Sq
sqPhi B ls lsc e p ls′ lsc′ e′ j l′ δ jN lN′ δN Φ Φ′ Ω = SqPhi.result B ls lsc e p ls′ lsc′ e′ j l′ δ jN lN′ δN Φ Φ′ Ω

------------------------------------------------------------------------
-- Composing squares along a chain one dimension up: the chain
-- [s₁ … sᵢ₋₁, Dᵢ, sᵢ′ …] is rewritten window by window.

-- The tree with a window of width w (1 or 2) at leaf i, n leaves, and
-- the path to the window.
leftRange : Nat → Nat → E
leftRange a zero    = lf a
leftRange a (suc r) = vR (leftRange a r) (lf (a + suc r))

around : Nat → Nat → Nat → E × List Dir′
around n i w = shape (0 <ℕ i) (i + w <ℕ n)
  where
  win : E
  win = if w ==ℕ 1 then lf i else vR (lf i) (lf (suc i))
  pre suf : E
  pre = leftRange 0 (i ∸ 1)
  suf = leftRange (i + w) (n ∸ (i + w) ∸ 1)
  shape : Bool → Bool → E × List Dir′
  shape false false = win , []
  shape true  false = vL pre win , (R′ ∷ [])
  shape false true  = vR win suf , (L′ ∷ [])
  shape true  true  = vL pre (vR win suf) , (R′ ∷ L′ ∷ [])

data WOp : Set where
  win : Nat → Nat → Cl → List Leaf → WOp   -- position, width, cell, new leaves

replaceL : List Leaf → Nat → Nat → List Leaf → List Leaf
replaceL ls i w new = takeL i ls ++ (new ++ dropL (i + w) ls)

runWin : Ty → List Leaf → E → List WOp → E → List Cl
runWin B ls e [] e′ =
  if eqE e e′ then [] else (cohStep B ls (allAt (lenL ls)) e (allAt (lenL ls)) e′ ∷ [])
runWin B ls e (win i w Φ new ∷ ops) e′ =
  pre ++ (gstepCl B ls t₁ p Φ ls′ t₁′ ∷ runWin B ls′ t₁′ ops e′)
  where
  t₁ = fst (around (lenL ls) i w)
  p  = snd (around (lenL ls) i w)
  ls′ = replaceL ls i w new
  t₁′ = fst (around (lenL ls′) i (lenL new))
  pre : List Cl
  pre = if eqE e t₁ then [] else (cohStep B ls (allAt (lenL ls)) e (allAt (lenL ls)) t₁ ∷ [])

-- The stage before a step: the chain at c, the c-leaf, its version at
-- c′, and the inserted cell.
record Stg : Set where
  constructor stg
  field gLs : List Leaf
        gJ  : Nat
        gL′ : Leaf
        gδ  : Cl
open Stg public

-- The square of a coherence step (canonical forms on both sides).
sqCohS : Ty → List Leaf → List LS → E → List LS → E → Nat → Leaf → Cl → Sq
sqCohS B ls sl e₁ tl e₂ j l′ δ =
  sqr (sqCoh B ls sl e₁ tl e₂ j l′ δ)
      (dcell B (specs B ls sl) e₁ jS l′ δ) (dcell B (specs B ls tl) e₂ jT l′ δ) inF outF
  where
  jS = posAt sl j
  jT = posAt tl j
  inF outF : View → Cl
  inF  V = dcell (vB V) (leavesAt V (lenL (specs B ls sl)) []) e₁ jS (vLeaf V jS 1) (vCell V jS 1)
  outF V = dcell (vB V) (leavesAt V (lenL (specs B ls tl)) []) e₂ jT (vLeaf V jT 1) (vCell V jT 1)

-- The right whisker of a cell by a cell one dimension down.
rwhisk : Cl → Cl → Cl
rwhisk c s = cl (Cy.rwT k j (ct c) (cty c) (tgtT (cty s)) (ct s)) (rwTy k j (cty c) (tgtT (cty s)) (ct s))
  where k = dim (baseT (cty s))
        j = dim (cty c) ∸ suc k

-- The window ops of the squares, stage by stage: at stage i the chain of
-- (k+2)-cells is [s₁ … sᵢ₋₁, D, sᵢ′ …] with D at leaf i, in the form the
-- previous square left it (given for the first stage); a conversion to
-- the form the square takes, whiskered by sᵢ′, is composed before the
-- square when the forms differ.
sqRun : Ty → Nat → (View → Cl) → Cl → List (Stg × Cl × Cl × Sq) → List WOp
sqRun B i F D [] = []
sqRun B i F D ((g , s , s′ , q) ∷ rest) =
  win i 2 Φ (toLeaf s ∷ toLeaf (sqD′ q) ∷ []) ∷ sqRun B (suc i) (sqOutF q) (sqD′ q) rest
  where
  Φ : Cl
  Φ = if ct D ==Tm ct (sqD q) then sqC q
      else vcCl (rwhisk (convQI B (gLs g) (gJ g) (gL′ g) (gδ g) F (sqInF q)) s′) (sqC q)
