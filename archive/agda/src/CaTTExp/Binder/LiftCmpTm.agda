------------------------------------------------------------------------
-- A prototype of the comparison translation (ledger S79 (c′), (b′);
-- notes/catt-aesthetic-audit.md §3.7): one function that, for two
-- closed terms t₁, t₂ over (closeCtx Γ), builds the comparison t↑
-- from t₁ to t₂ by recursion on the pair, clause by clause:
--
--   t₁ = t₂ syntactically          untouched (no cell: `same`)
--   coh Q B γ₁ / coh Q B γ₂        the coh clause: the naturality
--                                  filler K₁ of (Q, B) at the selection
--                                  of touched arguments, substituted
--                                  with (γ₁(q), γ₂(q), γ(q)↑)
--                                  (CaTTExp.Binder.Cyl's fillK, liftOne)
--   two closures of a ∀ (Φ = pt)   φ := Λ_{T₂}(π^{T₁})   (LiftForallCmp)
--   two closures of a Λ            θ : g₁ ; φ ⇒ g₂        (LamClause)
--   two legs at one model σ        β⁻_φ : π₁_σ ⇒ φ ; π₂_σ
--   legs of one ∀ T at models      the cone clause: the cone rule of
--                                  Brep.args (the lax-general reading;
--                                  the kernel's strong-morphism cone
--                                  also needs θ inv, open with (c″))
--     σ₁, σ₂ (entries sorts, or    cone_{σ₁,σ₂,h} : π_{σ₁} ; h_j ⇒ π_{σ₂},
--     maps between parameters      with model morphism h := the
--     and sorts)
--                                  comparisons of the model's entries,
--                                  id / unitors for untouched ones
--                                  (2026-12-18; partly touched models
--                                  2026-12-19)
--   anything else                  `fail`
--
-- The output is a *term*; nothing here is trusted. The examples
-- (CaTTExp.Binder.LiftCmpTmExamples) check its types with the certified
-- checker of `liftSig`. Scope, inherited from the clauses: K₁ covers
-- coherences of dimension 1 only; the ∀ and Λ clauses need binder-free
-- telescope entry closures, Φ = pt and (for Λ) a weight that is a
-- variable. The cone clause handles models whose entries are sorts or
-- maps whose endpoints are parameters or sorts of the model; an
-- untouched sort gets the identity component, a map its comparison
-- (or the identity 2-cell) between a right unitor (untouched target
-- sort) and a reverse left unitor (untouched source sort), and an
-- untouched result sort is handled by a reverse right unitor in front
-- of the cone (2026-12-19); other entry shapes fail. It also needs T to be its own minimal
-- re-closure (the cone's output legs are closed again with no declared
-- targets), and T the same in both terms (legs of two closures at two
-- models: not built). There is no clause yet for β, η, cone or Λ on
-- cells as terms being compared (those fail). The scope conditions are
-- not tested by the function: outside them it may return an ill-typed
-- `cell`, which only the checker catches. Some helpers (srcOf, tgtOf,
-- comp2) read types with the checker's `tyOf` and fall back to junk
-- when it fails; that too only the external checker catches. Examples
-- cover maps parameter → sort and sort → sort with the sorts (untouched,
-- touched), (touched, touched) and (untouched, untouched); the other
-- endpoint combinations are handled by the same rule but not tested.
-- The orientation is Naturality.Raw's: x↑ : x⁻ → x⁺ for an object,
-- f↑ : f⁻ ; y↑ ⇒ x↑ ; f⁺ for f : x → y (untouched factors omitted),
-- with ⁻ = t₁ and ⁺ = t₂.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep
import CaTTExp.Binder.BrepExamples as BE
import CaTTExp.Naturality.DimOne as D1
open import CaTTExp.Naturality.Raw using (Sel; ◇; _◂_)
open import CaTTExp.Binder.LiftExamples using (module O; module C)
open import CaTTExp.Binder.LiftForallCmp

module CaTTExp.Binder.LiftCmpTm where

import CaTTExp.Binder.Lift as Lift
open Lift BE.𝕊 using (liftSig; fromMaybe; uTm) renaming (BL to BL′)
open import CaTTExp.Binder.LiftClose BE.𝕊 using (closeCtx)
import CaTTExp.Binder.Cyl liftSig D1.K₁ as Cy

data Res : Set where
  same : Res
  cell : C.Tm → Res
  fail : Res

module Translate (Γ : O.Ctx) where
  open C

  Γᶜ : Ctx
  Γᶜ = closeCtx Γ

  data K3 : Set where
    isAll isLam isLeg other : K3

  kindOf : Tm → K3
  kindOf (bnd (brep kAll _ , _ , _) _ _ _) = isAll
  kindOf (bnd (brep kLam _ , _ , _) _ _ _) = isLam
  kindOf (bnd (brep kLeg _ , _ , _) _ _ _) = isLeg
  kindOf _                                  = other

  isVar : Tm → Bool
  isVar (var _) = true
  isVar _       = false

  takeA dropA : Nat → Sub → Sub
  takeA p ⟨⟩       = ⟨⟩
  takeA p (σ ,ₛ t) = if lenₛ σ <ℕ p then (takeA p σ ,ₛ t) else takeA p σ
  dropA p ⟨⟩       = ⟨⟩
  dropA p (σ ,ₛ t) = if lenₛ σ <ℕ p then ⟨⟩ else (dropA p σ ,ₛ t)

  -- The ∀ a leg is about, and the leg's model.
  allOf : Tm → Tm
  allOf (bnd (brep _ φ′ , p , _) y Δ ts) = bnd (brep kAll φ′ , p , 0) y Δ (takeA p ts)
  allOf t                               = t

  modelOf : Tm → Sub
  modelOf (bnd (_ , p , _) _ _ ts) = dropA p ts
  modelOf _                        = ⟨⟩

  -- A Λ's weight and target, read off its checked type.
  wtOf tgOf : Tm → Tm
  wtOf t = go (fromMaybe ⋆ (tyOf Γᶜ t))
    where
    go : Ty → Tm
    go (arr _ w _) = w
    go ⋆           = var 0
  tgOf t = go (fromMaybe ⋆ (tyOf Γᶜ t))
    where
    go : Ty → Tm
    go (arr _ _ u) = u
    go ⋆           = var 0

  binder : K3 → K3 → Tm → Tm → Res
  binder isAll isAll t₁ t₂ = cell (Cmp.φ Γ t₁ t₂)
  binder isLam isLam t₁ t₂ =
    if (wtOf t₁ ==Tm wtOf t₂) ∧ isVar (wtOf t₁)
    then cell (Cmp.LamClause.θ Γ (tgOf t₁) (tgOf t₂) (wtOf t₁) t₁ t₂)
    else fail
  binder isLeg isLeg t₁ t₂ =
    if modelOf t₁ ==Sub modelOf t₂
    then cell (Cmp.βOfI Γ (allOf t₁) (allOf t₂) (allOf t₁) (allOf t₂) (modelOf t₁))
    else fail
  binder _ _ _ _ = fail

  -- The cone rule at (σ₁, σ₂, h) for the ∀ a leg is about.
  coneAt : Tm → Sub → Sub → Sub → Tm
  coneAt (bnd (brep _ φ′ , p , _) y Δ ts) σ₁ σ₂ h =
    bnd (brep kCone φ′ , p , 0) y Δ (takeA p ts ++ₛ σ₁ ++ₛ σ₂ ++ₛ h)
  coneAt t _ _ _ = t

  -- The endpoints of a 1-cell, read off its checked type.
  srcOf tgtOf : Tm → Tm
  srcOf t = go (fromMaybe ⋆ (tyOf Γᶜ t))
    where
    go : Ty → Tm
    go (arr _ s _) = s
    go ⋆           = var 0
  tgtOf t = go (fromMaybe ⋆ (tyOf Γᶜ t))
    where
    go : Ty → Tm
    go (arr _ _ u) = u
    go ⋆           = var 0

  -- Identities and right unitors (f ; id ⇒ f, and its reverse).
  idC : Tm → Tm
  idC x = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ x)

  Ps1 : Ctx
  Ps1 = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)

  fid : Tm
  fid = Cy.rwT 0 0 (var 2) (arr ⋆ (var 0) (var 1)) (var 1) (idC (var 1))

  ruC ruIC : Tm → Tm
  ruC  f = coh Ps1 (arr (arr ⋆ (var 0) (var 1)) fid (var 2)) (⟨⟩ ,ₛ srcOf f ,ₛ tgtOf f ,ₛ f)
  ruIC f = coh Ps1 (arr (arr ⋆ (var 0) (var 1)) (var 2) fid) (⟨⟩ ,ₛ srcOf f ,ₛ tgtOf f ,ₛ f)

  -- The open telescope of the ∀ a leg is about (the model's entry
  -- types, then the θ-tag).
  telOfT : Tm → O.Ctx
  telOfT t = go (uTm (allOf t))
    where
    go : O.Tm → O.Ctx
    go (O.bnd _ _ Δ _) = Δ
    go _               = O.ε

  entryTys : O.Ctx → List O.Ty
  entryTys O.ε              = []
  entryTys (Δ O.▸[ _ ] A)   = entryTys Δ ++ (A ∷ [])

  nth : ∀ {A : Set} → Nat → List A → Maybe A
  nth _       []       = nothing
  nth zero    (x ∷ _)  = just x
  nth (suc n) (_ ∷ xs) = nth n xs

  touchedAt : List Res → Nat → Bool
  touchedAt rs j with nth j rs
  ... | just (cell _) = true
  ... | _             = false

  -- Left unitors (f ⇒ id ; f), in the whisker form of the cylinders
  -- (Cy.lwT, as Cy.L builds h_x ; f⁺), and identity 2-cells.
  fidL : Tm
  fidL = Cy.lwT 0 0 (idC (var 0)) (var 0) (var 2) (arr ⋆ (var 0) (var 1))

  luIC id2 : Tm → Tm
  luIC f = coh Ps1 (arr (arr ⋆ (var 0) (var 1)) (var 2) fidL) (⟨⟩ ,ₛ srcOf f ,ₛ tgtOf f ,ₛ f)
  id2  f = coh Ps1 (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 2)) (⟨⟩ ,ₛ srcOf f ,ₛ tgtOf f ,ₛ f)

  -- Vertical composite of 2-cells a : f ⇒ g, b : g ⇒ k.
  comp2 : Tm → Tm → Tm
  comp2 a b = Cy.rwT 1 0 a (fromMaybe ⋆ (tyOf Γᶜ a)) (tgtOf b) b

  -- An endpoint of a map entry: a parameter (no factor in the
  -- cylinder), a sort X_i of the model (a factor h_i, touched or
  -- not), or anything else (not handled).
  data End : Set where
    noFac : End
    fac   : Bool → End
    bad   : End

  endOf : List Res → O.Tm → End
  endOf rs (O.var _)          = noFac
  endOf rs (O.bvar zero i)    = fac (touchedAt rs i)
  endOf rs _                  = bad

  -- The model morphism's component at one entry, from the entry's
  -- comparison. A sort: id when untouched, its comparison when
  -- touched. A map y : s → u whose endpoints are parameters or sorts
  -- of the model: the morphism's component has the cylinder type
  -- y₁ ; [h_u] ⇒ [h_s] ; y₂ with a factor at every sort endpoint
  -- (h = id at an untouched one), while y's comparison has a factor
  -- only at a touched endpoint. So the component is y's comparison
  -- (the identity 2-cell if y is untouched), preceded by the right
  -- unitor y₁ ; id ⇒ y₁ when u is an untouched sort and followed by
  -- the reverse left unitor y₂ ⇒ id ; y₂ when s is an untouched sort.
  -- (Maps from a parameter into a sort, 2026-12-19 earlier; maps
  -- between sorts, 2026-12-19.) Any other entry type is not handled
  -- (nothing).
  compAt : List Res → O.Ty → Tm → Tm → Res → Maybe Tm
  compAt rs O.⋆ y₁ y₂ same     = just (idC y₁)
  compAt rs O.⋆ y₁ y₂ (cell c) = just c
  compAt rs (O.arr O.⋆ s u) y₁ y₂ r = adapt (endOf rs s) (endOf rs u) r
    where
    pre : End → Maybe Tm
    pre (fac false) = just (ruC y₁)
    pre _           = nothing
    post : End → Maybe Tm
    post (fac false) = just (luIC y₂)
    post _           = nothing
    base : Res → Maybe Tm
    base (cell c) = just c
    base _        = nothing
    cat : Maybe Tm → Maybe Tm → Maybe Tm
    cat (just a) (just b) = just (comp2 a b)
    cat (just a) nothing  = just a
    cat nothing  b        = b
    chain : End → End → Res → Maybe Tm
    chain es eu r with cat (pre eu) (cat (base r) (post es))
    ... | just c  = just c
    ... | nothing = just (id2 y₁)
    -- y untouched with a touched endpoint is rejected (it cannot be
    -- well typed: y₁, y₂ would have different types).
    ok : End → End → Res → Bool
    ok bad _   _    = false
    ok _   bad _    = false
    ok (fac true) _ same = false
    ok _ (fac true) same = false
    ok _   _   fail = false
    ok _   _   _    = true
    adapt : End → End → Res → Maybe Tm
    adapt es eu r = if ok es eu r then chain es eu r else nothing
  compAt _ _ _ _ _ = nothing

  -- All components, entry by entry (the model's entries are the
  -- arguments after the parameters; the θ-tag has no component).
  subList : Sub → List Tm
  subList ⟨⟩       = []
  subList (σ ,ₛ t) = subList σ ++ (t ∷ [])

  compsL : List Res → List O.Ty → List Tm → List Tm → List Res → Maybe Sub
  compsL rs (A ∷ As) (y₁ ∷ ys₁) (y₂ ∷ ys₂) (r ∷ rs′) = consM (compAt rs A y₁ y₂ r) (compsL rs As ys₁ ys₂ rs′)
    where
    consFront : Tm → Sub → Sub
    consFront c ⟨⟩       = ⟨⟩ ,ₛ c
    consFront c (ρ ,ₛ t) = consFront c ρ ,ₛ t
    consM : Maybe Tm → Maybe Sub → Maybe Sub
    consM (just c) (just ρ) = just (consFront c ρ)
    consM _        _        = nothing
  compsL rs _ [] [] [] = just ⟨⟩
  compsL rs _ _  _  _  = nothing

  -- The leg's cylinder: cone_{σ₁,σ₂,h} : π₁ ; h_j ⇒ π₂, preceded by the
  -- reverse right unitor π₁ ⇒ π₁ ; id when the result sort X_j is
  -- untouched (h_j = id, and the cylinder omits the factor).
  legRes : Tm → Tm → Maybe (List Res) → Res
  legRes t₁ t₂ (just rs) = fin (compsL rs (entryTys (telOfT t₁)) (subList (modelOf t₁)) (subList (modelOf t₂)) rs)
    where
    jRes : Nat
    jRes = sortOfTel (telOfT t₁)
      where
      sortOfTel : O.Ctx → Nat
      sortOfTel (_ O.▸[ _ ] O.arr _ (O.bvar _ j) _) = j
      sortOfTel _                                   = 0
    fin : Maybe Sub → Res
    fin (just h) =
      if allOf t₁ ==Tm allOf t₂
      then cell (if touchedAt rs jRes then coneAt t₁ (modelOf t₁) (modelOf t₂) h
                 else Cy.rwT 1 0 (ruIC t₁) (arr (arr ⋆ (srcOf t₁) (tgtOf t₁)) t₁
                                              (Cy.rwT 0 0 t₁ (arr ⋆ (srcOf t₁) (tgtOf t₁)) (tgtOf t₁) (idC (tgtOf t₁))))
                                     t₂ (coneAt t₁ (modelOf t₁) (modelOf t₂) h))
      else fail
    fin nothing = fail
  legRes t₁ t₂ nothing  = fail

  consRes : Maybe (List Res) → Res → Maybe (List Res)
  consRes (just rs) r = just (rs ++ (r ∷ []))
  consRes nothing   _ = nothing

  step : Maybe (Sel × Sub) → Tm → Tm → Res → Maybe (Sel × Sub)
  step (just (Y , ρ)) a b same     = just (Y ◂ false , Cy.liftOne ρ a a a false)
  step (just (Y , ρ)) a b (cell c) = just (Y ◂ true , Cy.liftOne ρ a b c true)
  step _              _ _ _        = nothing

  pOfB : BL′ → Nat
  pOfB (_ , p , _) = p

  -- Legs at different models go to the cone clause; everything else
  -- to `binder`.
  legOr : K3 → K3 → Tm → Tm → Bool → Maybe (List Res) → Res
  legOr isLeg isLeg t₁ t₂ false h = legRes t₁ t₂ h
  legOr k₁    k₂    t₁ t₂ _     _ = binder k₁ k₂ t₁ t₂

  cohRes : Ctx → Ty → Maybe (Sel × Sub) → Res
  cohRes Q B (just (Y , ρ)) = cell (Cy.fillK Q B Y [ ρ ]tm)
  cohRes Q B nothing        = fail

  mutual
    cmpTm : Tm → Tm → Res
    cmpTm t₁ t₂ = if t₁ ==Tm t₂ then same else go t₁ t₂

    go : Tm → Tm → Res
    go (coh Q B γ₁) (coh Q′ B′ γ₂) =
      if (Q ==Ctx Q′) ∧ (B ==Ty B′) then cohRes Q B (cmpArgs γ₁ γ₂) else fail
    go (bnd b₁ y₁ Δ₁ ts₁) (bnd b₂ y₂ Δ₂ ts₂) =
      legOr (kindOf (bnd b₁ y₁ Δ₁ ts₁)) (kindOf (bnd b₂ y₂ Δ₂ ts₂)) (bnd b₁ y₁ Δ₁ ts₁) (bnd b₂ y₂ Δ₂ ts₂)
            (modelOf (bnd b₁ y₁ Δ₁ ts₁) ==Sub modelOf (bnd b₂ y₂ Δ₂ ts₂))
            (cmpModel (pOfB b₁) ts₁ ts₂)
    go _ _ = fail

    -- The comparisons of a model's entries (the arguments after the
    -- first p, the parameters), in order.
    cmpModel : Nat → Sub → Sub → Maybe (List Res)
    cmpModel p ⟨⟩        ⟨⟩        = just []
    cmpModel p (σ₁ ,ₛ a) (σ₂ ,ₛ b) =
      if lenₛ σ₁ <ℕ p then just [] else consRes (cmpModel p σ₁ σ₂) (cmpTm a b)
    cmpModel p _         _         = nothing

    cmpArgs : Sub → Sub → Maybe (Sel × Sub)
    cmpArgs ⟨⟩         ⟨⟩         = just (◇ , ⟨⟩)
    cmpArgs (γ₁ ,ₛ a)  (γ₂ ,ₛ b)  = step (cmpArgs γ₁ γ₂) a b (cmpTm a b)
    cmpArgs _          _          = nothing
