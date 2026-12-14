------------------------------------------------------------------------
-- Cells between unary multimaps as kernel cells (ledger S26j, step 2).
--
-- Step 1 (CaTTExp.Binder.Multimap) made every unary multimap derivable
-- in the biclosed checker a kernel 1-cell. This module extends that
-- to cells between unary multimaps, which is where (GB-dcut)'s directed
-- goals and (GB-cut)'s higher goals live.
--
-- Which cells. A kernel k-cell between maps X → Z is a k-cell of the
-- hom 𝒦(X, Z) = Hom_lax(X, Z) = X\Z (notes/conventions.md §4: "2-cells
-- of 𝒦 are lax transformations", and evaluation X ⊗ Hom_lax(X, Y) → Y
-- puts the argument first). By the left-evaluation row such a cell is
-- a multimap (X, ⟦Dᵏ⟧ ▸ Z): its time slot is in gap 1, after the input
-- (spec §8.1: "(B, ⟦Dᵏ⟧ ▸ C) is a lax k-cell between maps B → C").
-- So the admitted cell types (`okTy`) are a unary operation (X ▸ Z)
-- over atom formulas, and cells `hom m 1 A s t` over admitted A.
--
-- Nullary multimaps. A point ( ▸ Z) is a kernel map ⊤ → Z, where ⊤ is
-- the point object: the `unit` head of GCF, which has exactly the rule
-- of `LimHeads`' lim_ε (`unit-is-lim`) but is a separate head, with no
-- terminality or uni here. A
-- k-cell between points has its time slot in gap 0, the only gap, so
-- the admitted gap of `hom m g A s t` is the number of inputs of A's
-- base (1 or 0). An
-- invertible cell (mode inv) is an entry marked inv; an invertible
-- result is a plain kernel cell (its invertibility is not passed to the
-- kernel's mark judgment here).
--
-- The head. mmc_{k,Φ,t} has arity k objects followed by one kernel
-- cell per entry of Φ (marked inv when the entry is), and type the
-- kernel image of t's biclosed type. Types mention the boundaries of
-- cells, which are biclosed terms; their kernel image (`trTm`) is the
-- argument for a variable, and otherwise the mmc head of the term on
-- its **canonical support**: the entries it and its type use, closed
-- under the entries their types use, and the atoms all of these use,
-- each kept in its original order and renumbered (`canon`). The side
-- condition requires every head to be canonical (every entry and every
-- atom is used), like coh's requirement that its pasting context be
-- exactly the support of its type, and requires the inferred type to be
-- admitted, well formed, sorted, and to use only the k atoms. So each
-- biclosed term in a context has one kernel image, and a term written directly
-- and the same term met as a boundary are the same kernel term
-- (`MultimapCellsExamples`, `curry-boundary`).
--
-- This file is the construction; the stability laws are
-- `MultimapCellsLaws` and the presupposition law (in the kernel with
-- plain CaTT's side condition and rule (MARK)) is `MultimapCellsPresup`:
-- the canonical head of every boundary passes the side condition with
-- the renamed type (`MultimapCellsWf.sub-mmcTy`), and the kernel images
-- commute with the renaming onto a support (`MultimapCellsComm`).
-- Step 1's heads keep their presupposition law (`MultimapPresup`). Like
-- mm, mmc trusts `infer`, so it inherits `glue`'s stated typing rule;
-- like mm, it also asks that its context, term and type pass the
-- here-node scope check `sortedT`/`sortedY` (one sort since 2026-12-14:
-- no sort discipline in here nodes; see `Multimap`, `MultimapSorted`,
-- `Gray.Biclosed.OneSort`). Shapes in head types (ledger S26m (3)):
-- the construction is parametric in a predicate sh? on shapes and an
-- object shpT Θ for each (`CellsConstruction`); formulas may mention
-- ⟦Θ⟧ = rep Θ where sh? Θ holds (`atomFmS`, `okTyS`, `mmcTyS`), read as
-- shpT Θ. The standalone signature GCF here admits no shape (noShape),
-- so `okTy`, `mmcTy` and the presupposition law `MultimapCellsPresup`
-- are about atom types only; `Binder.OneSignature` admits the
-- shapes with a built pure context (`OneSignature.shapeCtx`), with
-- ⟦Θ⟧ = μ(Δ_⟨Θ⟩) (INIT's free object).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Embed using (Binders)
open import CaTTExp.Binder.HeadSpec using (HeadSpec; specBinders)
open import CaTTExp.Binder.GrayForm
open import CaTTExp.Binder.Multimap using (MMI; mmi; atoms; mctx; mterm; _==MM_; ==MM-sound; atomFm; atomFmS; noShape; sortedT; sortedY)
import CaTTExp.Gray.Biclosed.Syntax as GB
import CaTTExp.Gray.Biclosed.Typing as GT
import CaTTExp.Gray.Biclosed.SubstDef as GS
import CaTTExp.Pure as P
open import CaTTExp.Binder.LimHeads using (module LimConstruction; limF)

module CaTTExp.Binder.MultimapCells where

------------------------------------------------------------------------
-- Admitted types.

-- The number of inputs of a type's base operation: a cell's time slot
-- goes after them (gap 1 for a unary base, gap 0 for a point).
inputs : GB.CTy → Nat
inputs (GB.op (xs GB.▸ _))  = GT.length xs
inputs (GB.hom _ _ A _ _)   = inputs A

-- Formulas over the k atoms and the shapes sh? admits (`atomFmS`).
okTyS : (GB.Shape → Bool) → Nat → GB.CTy → Bool
okTyS sh? k (GB.op ((x ∷ []) GB.▸ z)) = atomFmS sh? k x ∧ atomFmS sh? k z
okTyS sh? k (GB.op ([] GB.▸ z))       = atomFmS sh? k z
okTyS sh? k (GB.op _)                 = false
okTyS sh? k (GB.hom _ g A _ _)        = (g ==ℕ inputs A) ∧ okTyS sh? k A

-- No shapes: the standalone signature GCF.
okTy : Nat → GB.CTy → Bool
okTy = okTyS noShape

------------------------------------------------------------------------
-- Supports.

-- Membership and position in a list of naturals.
idx : Nat → List Nat → Nat
idx i []       = 0
idx i (j ∷ js) = if i ==ℕ j then 0 else suc (idx i js)

-- Context variables of a term, in order of occurrence.
mutual
  varsT : GB.Tm → List Nat
  varsT (GB.var i)          = i ∷ []
  varsT (GB.comp f gs)      = varsT f ++ varsTs gs
  varsT (GB.glue a x b)     = varsT a ++ varsT x ++ varsT b
  varsT (GB.here _ _ _ ts)  = varsTs ts
  varsT _                   = []

  varsTs : List GB.Tm → List Nat
  varsTs []       = []
  varsTs (t ∷ ts) = varsT t ++ varsTs ts

varsY : GB.CTy → List Nat
varsY (GB.op _)          = []
varsY (GB.hom _ _ A s t) = varsY A ++ varsT s ++ varsT t

-- Object atoms of formulas, terms and types, in order of occurrence.
atF : GB.Fm → List Nat
atF (GB.obj i)  = i ∷ []
atF (GB.rep _)  = []
atF (GB.shp _)  = []
atF (x GB.⊗ y)  = atF x ++ atF y
atF (x GB.\\ y) = atF x ++ atF y
atF (x GB.// y) = atF x ++ atF y

atFs : List GB.Fm → List Nat
atFs []       = []
atFs (x ∷ xs) = atF x ++ atFs xs

mutual
  atT : GB.Tm → List Nat
  atT (GB.mP U V)         = atF U ++ atF V
  atT (GB.eL A C)         = atF A ++ atF C
  atT (GB.eR A C)         = atF A ++ atF C
  atT (GB.idt A)          = atF A
  atT (GB.comp f gs)      = atT f ++ atTs gs
  atT (GB.glue a x b)     = atT a ++ atT x ++ atT b
  atT (GB.here _ _ φs ts) = atFs φs ++ atTs ts
  atT _                   = []

  atTs : List GB.Tm → List Nat
  atTs []       = []
  atTs (t ∷ ts) = atT t ++ atTs ts

atY : GB.CTy → List Nat
atY (GB.op (xs GB.▸ z))  = atFs xs ++ atF z
atY (GB.hom _ _ A s t)   = atY A ++ atT s ++ atT t

nthY : GB.Ctx → Nat → GB.CTy
nthY Φ j with GT.lookup Φ j
... | just A  = A
... | nothing = GB.op ([] GB.▸ GB.obj 0)

-- The entries a term needs: the variables it and its type use, closed under the
-- dependencies of their types, listed in context order. In a
-- well-formed context entry j's type mentions only entries below j, so
-- one sweep from the top closes the set.
upTo : Nat → List Nat
upTo zero    = []
upTo (suc n) = upTo n ++ (n ∷ [])

closeFrom : GB.Ctx → Nat → List Nat → List Nat
closeFrom Φ zero    S = S
closeFrom Φ (suc j) S = closeFrom Φ j (if elem j S then S ++ varsY (nthY Φ j) else S)

record Canon : Set where
  constructor canonOf
  field
    cidx   : MMI          -- the canonical head
    catoms : List Nat     -- its atoms, as atoms of the original
    cvars  : List Nat     -- its entries, as entries of the original
open Canon public

varsYM : Maybe GB.CTy → List Nat
varsYM (just A) = varsY A
varsYM nothing  = []

-- The entries a term needs to start with: those it uses and those its
-- type uses (a type may use entries its term does not).
supStart : GB.Ctx → GB.Tm → List Nat
supStart Φ u = varsT u ++ varsYM (GT.infer Φ u)

-- The entries of Φ in the closure of X, in increasing order.
supVarsFrom : GB.Ctx → List Nat → List Nat
supVarsFrom Φ X = filter (λ j → elem j (closeFrom Φ (GT.length Φ) X)) (upTo (GT.length Φ))

-- The entries of a term's support and its atoms, in increasing order.
supVars : GB.Ctx → GB.Tm → List Nat
supVars Φ u = supVarsFrom Φ (supStart Φ u)

concatAt : GB.Ctx → List Nat
concatAt []       = []
concatAt (A ∷ As) = atY A ++ concatAt As

atYM : Maybe GB.CTy → List Nat
atYM (just A) = atY A
atYM nothing  = []

-- The atoms of the support's types, of the term, and of its type.
supAtomsOf : GB.Ctx → GB.Tm → List Nat
supAtomsOf Φ u = concatAt (GT.map (nthY Φ) (supVars Φ u)) ++ atT u ++ atYM (GT.infer Φ u)

supAtoms : Nat → GB.Ctx → GB.Tm → List Nat
supAtoms k Φ u = filter (λ i → elem i (supAtomsOf Φ u)) (upTo k)

-- The renaming onto a support: atoms and entries to their positions.
-- Entries outside the support (never used by the term) go to pt.
renOf : List Nat → List Nat → GS.Sub
renOf as vs = GS.sub (λ i → GB.obj (idx i as))
                     (λ j → if elem j vs then GB.var (idx j vs) else GB.pt)

canon : Nat → GB.Ctx → GB.Tm → Canon
canon k Φ u = canonOf (mmi (GT.length as) Φ′ (GS.sT ren u)) as vs
  where
  vs  = supVars Φ u
  as  = supAtoms k Φ u
  ren = renOf as vs
  Φ′  = GT.map (GS.sY ren) (GT.map (nthY Φ) vs)

------------------------------------------------------------------------
-- The type of an mmc head.

isCanon : MMI → Bool
isCanon (mmi k Φ t) = cidx (canon k Φ t) ==MM mmi k Φ t

-- Every atom the head mentions, in its context or its term, is one of
-- its k atoms.
atomsBelow : Nat → GB.Ctx → GB.Tm → Bool
atomsBelow k Φ t = all (λ i → i <ℕ k) (concatAt Φ ++ atT t)

mmcTyS : (GB.Shape → Bool) → MMI → Maybe GB.CTy
mmcTyS sh? (mmi k Φ t) =
  if isCanon (mmi k Φ t) ∧ all (okTyS sh? k) Φ ∧ GT.wfCtx Φ ∧ atomsBelow k Φ t ∧ all (sortedY k) Φ ∧ sortedT k t
  then (GT.infer Φ t >>= λ A → if okTyS sh? k A ∧ GT.wf Φ A ∧ all (λ i → i <ℕ k) (atY A) ∧ sortedY k A
                               then just A else nothing)
  else nothing

mmcTy : MMI → Maybe GB.CTy
mmcTy = mmcTyS noShape

------------------------------------------------------------------------
-- The construction, as a HeadSpec family (CaTTExp.Binder.HeadSpec):
-- arity and type are written with free variables (atom i is var i,
-- entry j is var (k + j)), and HeadSpec closes them.

--
-- Shapes (ledger S26m (3); spec §8.1, §8.8, one sort). sh? says which
-- shapes ⟦Θ⟧ = rep Θ head types may mention, and shpT Θ is the kernel
-- object read for ⟦Θ⟧: in `Binder.OneSignature`, sh? admits the shapes
-- with a built pure context ⟨Θ⟩ (`shapeCtx`) and shpT Θ is INIT's free
-- object μ(Δ_⟨Θ⟩). shpT is only
-- read at shapes sh? admits (`fmV` is only applied to formulas that
-- pass `atomFmS sh?`); the lemmas about fmV take hypotheses on shpT at
-- those shapes (`MultimapCellsScope`, `MultimapCellsComm`). GCF admits
-- no shape (noShape).
module CellsConstruction (K B : Set) (injG : GBF → B) (injC : MMI → B) (unitB : B)
                         (sh? : GB.Shape → Bool) (shpT : GB.Shape → Syntax.Tm K B) where

  open Syntax K B
  open GrayFormConstruction K B injG public

  -- The point object ⊤ (a head with lim_ε's rule; no terminality or
  -- uni here), the source of a nullary multimap.
  topT : Tm
  topT = bnd unitB 0 ε ⟨⟩

  fmV : GB.Fm → Tm
  fmV (GB.obj i)  = var i
  fmV (GB.rep Θ)  = shpT Θ  -- read only where sh? Θ holds
  fmV (GB.shp _)  = var 0   -- unreachable: atomFmS never admits shp
  fmV (x GB.⊗ y)  = fmV x ⊗ᵗ fmV y
  fmV (x GB.\\ y) = fmV x \\ᵗ fmV y
  fmV (x GB.// y) = fmV x //ᵗ fmV y

  -- Variables j for j in a list, after ρ.
  varsOf : Sub → List Nat → Sub
  varsOf ρ []       = ρ
  varsOf ρ (j ∷ js) = varsOf (ρ ,ₛ var j) js

  -- The kernel arguments of a canonical support, in a context with k
  -- atoms in front.
  supArgs : Nat → Canon → Sub
  supArgs k c = varsOf (varsOf ⟨⟩ (catoms c)) (GT.map (k +_) (cvars c))

  -- The image of a term that is not a variable.
  trHead : Nat → GB.Ctx → GB.Tm → Tm
  trHead k Φ u = bnd (injC (cidx (canon k Φ u))) 0 ε (supArgs k (canon k Φ u))

  trTm : Nat → GB.Ctx → GB.Tm → Tm
  trTm k Φ (GB.var j) = var (k + j)
  trTm k Φ u          = trHead k Φ u

  trTy : Nat → GB.Ctx → GB.CTy → Ty
  trTy k Φ (GB.op ((x ∷ []) GB.▸ z)) = arr ⋆ (fmV x) (fmV z)
  trTy k Φ (GB.op ([] GB.▸ z))       = arr ⋆ topT (fmV z)
  trTy k Φ (GB.op _)                 = ⋆
  trTy k Φ (GB.hom _ _ A s t)        = arr (trTy k Φ A) (trTm k Φ s) (trTm k Φ t)

  marksOf : GB.CTy → List Mark
  marksOf (GB.hom GB.inv _ _ _ _) = minv ∷ []
  marksOf _                       = []

  atomsTel : Nat → Ctx
  atomsTel zero    = ε
  atomsTel (suc k) = atomsTel k ▸ ⋆

  -- Entry j's type is read over the whole Φ: its boundaries only use
  -- entries below j, and their canonical images do not depend on the
  -- rest of Φ.
  cellsTel : Nat → GB.Ctx → Ctx → GB.Ctx → Ctx
  cellsTel k Φ Θ []       = Θ
  cellsTel k Φ Θ (A ∷ As) = cellsTel k Φ (Θ ▸[ marksOf A ] trTy k Φ A) As

  arity : Nat → GB.Ctx → Ctx
  arity k Φ = cellsTel k Φ (atomsTel k) Φ

  resC : MMI → Ty
  resC b with mmcTyS sh? b
  ... | just A  = trTy (atoms b) (mctx b) A
  ... | nothing = ⋆

  mmcApp : MMI → Sub → Tm
  mmcApp b ts = bnd (injC b) 0 ε ts

------------------------------------------------------------------------
-- The Gray object formers and the mmc heads together.

-- `unit` is the point object ⊤: a head with exactly the rule of
-- `LimHeads`' lim_ε (`unit-is-lim` below), not lim_ε itself. In the
-- combined signature `Binder.OneSignature` the point object is lim_ε
-- itself (S26m (1)); this standalone instance keeps its own head.
data GCF : Set where
  gform : GBF → GCF
  mmc   : MMI → GCF
  unit  : GCF

_==GC_ : GCF → GCF → Bool
gform a ==GC gform b = a ==G b
mmc a   ==GC mmc b   = a ==MM b
unit    ==GC unit    = true
_       ==GC _       = false

==GC-sound : ∀ a b → T (a ==GC b) → a ≡ b
==GC-sound (gform a) (gform b) p = cong gform (==G-sound a b p)
==GC-sound (mmc a)   (mmc b)   p = cong mmc (==MM-sound a b p)
==GC-sound unit      unit      _ = refl
==GC-sound (gform _) (mmc _)   ()
==GC-sound (gform _) unit      ()
==GC-sound (mmc _)   (gform _) ()
==GC-sound (mmc _)   unit      ()
==GC-sound unit      (gform _) ()
==GC-sound unit      (mmc _)   ()

module GCInterface (K : Set) where
  open Syntax K GCF
  open CellsConstruction K GCF gform mmc unit noShape (λ _ → bnd unit 0 ε ⟨⟩) public

  hctxGC : GCF → Nat → Ctx
  hctxGC (gform _) _ = ε ▸ ⋆ ▸ ⋆
  hctxGC (mmc b)   _ = arity (atoms b) (mctx b)
  hctxGC unit      _ = ε

  htyGC : GCF → Nat → Ty
  htyGC (gform _) _ = ⋆
  htyGC (mmc b)   _ = resC b
  htyGC unit      _ = ⋆

  hokGC : GCF → Nat → Bool
  hokGC (gform _) y = y ==ℕ 0
  hokGC (mmc b)   y = (y ==ℕ 0) ∧ is-just (mmcTy b)
  hokGC unit      y = y ==ℕ 0

  -- unit's rule is lim_ε's (LimHeads, any cone shape): same arity,
  -- type and side condition.
  module _ (shape : P.Ctx → Maybe P.Ctx) where
    private module L = LimConstruction K GCF (λ _ → unit) shape

    unit-is-lim : ∀ y → (hctxGC unit y ≡ L.hctx (limF P.ε) y) × (htyGC unit y ≡ L.hty (limF P.ε) y)
                        × (hokGC unit y ≡ L.hok (limF P.ε) y)
    unit-is-lim y = refl , refl , sym (∧-true (y ==ℕ 0))
      where
      ∧-true : ∀ b → (b ∧ true) ≡ b
      ∧-true true  = refl
      ∧-true false = refl

cellSpec : (K : Set) → HeadSpec K
cellSpec K = record
  { H = GCF ; _==H_ = _==GC_ ; ==H-sound = ==GC-sound
  ; hctx = hctxGC ; hty = htyGC ; hok = hokGC }
  where open GCInterface K

cellBinders : (K : Set) → Binders K
cellBinders K = specBinders (cellSpec K)
