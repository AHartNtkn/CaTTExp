------------------------------------------------------------------------
-- β on a 2-cell body has no closed counterpart under Lift's output rule
-- (ledger S79 (b′); notes/conjectures/closed-binder-translation-
-- verification.md; the example is §2 of the response
-- answered/closed-binder-translation-full-analysis-2026-12-22.md).
--
-- Over (A): Δ = (X, x : A → X), D_X = (Y, y : X → Y), U_Y = (Z, z : Y → Z).
-- In the scope A, X, x, Y, y: g = Λ_{U_Y}(y ; z), p_Y = π^{U_Y}_{(Y,1_Y)},
-- c = x ; (g ; p_Y) : A → Y. Over Δ at τ = (X, 1_X): a = Λ_D(c) ; π^D_τ,
-- b = c[τ] (written out), d = β^D_{c,τ} : a ⇒ b. T = β^Δ on the 2-cell
-- body d at σ = (A, 1_A), a 3-cell. Control: c₀ = x ; y.
--
-- Checked (all refl, `checks-ok`):
--  * open: T and id_T are typed by BREP, for c and for c₀;
--  * closed (closeIn, minimal closure): c₀ passes; for c, T and even
--    Λ_Δ(d) are rejected, although closing succeeds, reopens to the
--    open term and the side condition of Λ holds: the closed checker
--    checks the stored index, and there the closed inner β's target R
--    is not the closure of b (over (A, X, x) as a context: same
--    erasure, different closed terms, `Γ3Probe`);
--  * repairing the index by hand (the stored body's declared type ends
--    at R; erasure unchanged, `Patch`): Λ_Δ(d) and T are then accepted,
--    but T's returned type is ill-formed (both faces are rejected) and
--    id_T is rejected. The output is recomputed from the erasure by
--    `resM`, so the explicit b and d's inferred target are reclosed
--    differently there, and a declared target (a head over P) cannot
--    name the projection, whose index mentions the formal slot X.
--
-- Where the two faces must meet (`Slots`, `Slots3`, `Ends`): T's
-- source face is (Λ_Δ d ▹ π) ∗ β_b and ends at β_b's own target; its
-- target face is β_a ∗ d[σ] and ends at d[σ]'s target. Rewriting T's
-- returned type by hand (the generated Λ_Δ(d) by the repaired head,
-- which a declaration over P can name; the copies of b[σ] by d's
-- target, which needs the formal slots) makes one face typed or the
-- other, never both: the two ends are three-way distinct closed terms
-- erasing to b[σ] (β_b's target, d[σ]'s target, b[σ]'s minimal
-- closure), each forced by a head's own output rule.
--
-- Also shown: the closed checker returns an output type without
-- checking it (T is "typed" at an ill-formed type).
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Brep
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
import CaTTExp.Binder.BrepExamples as BE
open import CaTTExp.Binder.LiftExamples using (module O; module C; ΓA)

module CaTTExp.Binder.LiftBetaCellObs where

open import CaTTExp.Binder.Signature
import CaTTExp.Binder.Lift as Lift
open Lift BE.𝕊 using (uTm; uTy; uTel; fromMaybe)
open import CaTTExp.Binder.LiftClose BE.𝕊 using (closeIn; closeCtx; closeTyIn)

open BrepConstruction BE.NK BF (λ _ _ → true) (λ { BE.⊤c BE.⊤c _ → refl }) _==BF_ ==BF-sound
       (λ x → x) (λ _ → true) coneShape (limSrcO (λ x → x) limBF)
  using (comp; tag)

module Open where
  open O

  idc : Tm → Tm
  idc X = coh (ε ▸ ⋆) (arr ⋆ (var 0) (var 0)) (⟨⟩ ,ₛ X)

  -- ∀(Y, y : S → Y).Y, with S as seen from inside the telescope.
  Tθ : Tm → Ctx
  Tθ S = ε ▸ ⋆ ▸ arr ⋆ S (bvar 0 0) ▸ tag ⋆ (bvar 0 0)

  -- depth 2 (inside the inner β's index): A = var 0, X = bvar 1 0,
  -- x = bvar 1 1, Y = bvar 0 0, y = bvar 0 1.
  UY : Tm
  UY = bnd (brep kAll pt) 0 (Tθ (bvar 1 0)) ⟨⟩

  g : Tm
  g = bnd (brep kLam pt) 0
        (Tθ (bvar 1 0) ▸ tag ⋆ (bvar 2 0) ▸ tag (arr ⋆ (bvar 2 0) (bvar 0 0))
           (comp (bvar 1 1) (arr ⋆ (bvar 2 0) (bvar 1 0)) (bvar 0 0) (bvar 0 1))) ⟨⟩

  pY : Tm
  pY = bnd (brep kLeg pt) 0 (Tθ (bvar 1 0)) (⟨⟩ ,ₛ bvar 0 0 ,ₛ idc (bvar 0 0))

  cN c0 : Tm
  cN = comp (bvar 1 1) (arr ⋆ (var 0) (bvar 1 0)) (bvar 0 0)
         (comp g (arr ⋆ (bvar 1 0) UY) (bvar 0 0) pY)
  c0 = comp (bvar 1 1) (arr ⋆ (var 0) (bvar 1 0)) (bvar 0 0) (bvar 0 1)

  -- depth 1 (inside the outer β's index): X = bvar 0 0, x = bvar 0 1.
  TelD : Tm → Ctx
  TelD c = Tθ (bvar 1 0) ▸ tag ⋆ (var 0) ▸ tag (arr ⋆ (var 0) (bvar 0 0)) c

  τ : Sub
  τ = ⟨⟩ ,ₛ bvar 0 0 ,ₛ idc (bvar 0 0)

  ∀D : Tm
  ∀D = bnd (brep kAll pt) 0 (Tθ (bvar 1 0)) ⟨⟩

  aOf dOf : Tm → Tm
  aOf c = comp (bnd (brep kLam pt) 0 (TelD c) ⟨⟩) (arr ⋆ (var 0) ∀D) (bvar 0 0)
               (bnd (brep kLeg pt) 0 (Tθ (bvar 1 0)) τ)
  dOf c = bnd (brep kBeta pt) 0 (TelD c) τ

  -- b = c[τ], written out.
  UX gX pX : Tm
  UX = bnd (brep kAll pt) 0 (Tθ (bvar 1 0)) ⟨⟩
  gX = bnd (brep kLam pt) 0
        (Tθ (bvar 1 0) ▸ tag ⋆ (bvar 1 0) ▸ tag (arr ⋆ (bvar 1 0) (bvar 0 0))
           (comp (idc (bvar 1 0)) (arr ⋆ (bvar 1 0) (bvar 1 0)) (bvar 0 0) (bvar 0 1))) ⟨⟩
  pX = bnd (brep kLeg pt) 0 (Tθ (bvar 1 0)) (⟨⟩ ,ₛ bvar 0 0 ,ₛ idc (bvar 0 0))

  bN b0 : Tm
  bN = comp (bvar 0 1) (arr ⋆ (var 0) (bvar 0 0)) (bvar 0 0)
         (comp gX (arr ⋆ (bvar 0 0) UX) (bvar 0 0) pX)
  b0 = comp (bvar 0 1) (arr ⋆ (var 0) (bvar 0 0)) (bvar 0 0) (idc (bvar 0 0))

  -- The outer β at σ = (A, 1_A) over (A), body d : a ⇒ b.
  TelO : Tm → Tm → Ctx
  TelO c b = Tθ (var 0) ▸ tag ⋆ (var 0)
           ▸ tag (arr (arr ⋆ (var 0) (bvar 0 0)) (aOf c) b) (dOf c)

  T3 : Tm → Tm → Tm
  T3 c b = bnd (brep kBeta pt) 0 (TelO c b) (⟨⟩ ,ₛ var 0 ,ₛ idc (var 0))

  -- The same 2-cell d over the context (A, X, x) (control for its type).
  Γ3 : Ctx
  Γ3 = ΓA ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)

-- Identity on a 3-cell of type B (in either syntax, via a sphere).
module Id (S : Signature) where
  open Signature S
  sph : Ty → Sub
  sph ⋆ = ⟨⟩
  sph (arr B s t) = sph B ,ₛ s ,ₛ t
  D3 : Ctx
  D3 = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ arr ⋆ (var 0) (var 1)
       ▸ arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3) ▸ arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3)
       ▸ arr (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3)) (var 4) (var 5)
  idOn : Ty → Tm → Tm
  idOn B t = coh D3 (arr (arr (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3)) (var 4) (var 5)) (var 6) (var 6)) (sph B ,ₛ t)

module IO = Id BE.𝕊
module IC = Id (Lift.liftSig BE.𝕊)

openOK : O.Tm → O.Tm → List Bool
openOK c b = is-just (O.tyOf ΓA t) ∷ is-just idT ∷ []
  where
  t = Open.T3 c b
  idT : Maybe O.Ty
  idT = O.tyOf ΓA t >>= λ B → O.tyOf ΓA (IO.idOn B t)

closedOK : O.Tm → O.Tm → List Bool
closedOK c b = is-just (C.tyOf (closeCtx ΓA) tc) ∷ is-just idT ∷ []
  where
  tc = closeIn ΓA (Open.T3 c b)
  idT : Maybe C.Ty
  idT = C.tyOf (closeCtx ΓA) tc >>= λ B → C.tyOf (closeCtx ΓA) (IC.idOn B tc)

-- Λ_Δ on the same 2-cell body (same index as the outer β).
lamOK : O.Tm → O.Tm → List Bool
lamOK c b = is-just (O.tyOf ΓA l) ∷ is-just (C.tyOf (closeCtx ΓA) (closeIn ΓA l)) ∷ []
  where
  l = O.bnd (brep kLam pt) 0 (Open.TelO c b) O.⟨⟩

-- The 2-cell d and its explicit faces over Γ3 = (A, X, x), closed.
module Γ3Probe (c b : O.Tm) where
  ts : O.Sub
  ts = O.⟨⟩ O.,ₛ O.var 1 O.,ₛ O.var 2
  d3 a3 b3 : O.Tm
  d3 = O.opTm 0 ts (Open.dOf c)
  a3 = O.opTm 0 ts (Open.aOf c)
  b3 = O.opTm 0 ts b
  Γ3ᶜ : C.Ctx
  Γ3ᶜ = closeCtx Open.Γ3
  dTy : Maybe C.Ty
  dTy = C.tyOf Γ3ᶜ (closeIn Open.Γ3 d3)
  src tgt : Maybe C.Ty → C.Tm
  src (just (C.arr _ s _)) = s
  src _ = C.var 99
  tgt (just (C.arr _ _ t)) = t
  tgt _ = C.var 99
  probe : List Bool
  probe = is-just (O.tyOf Open.Γ3 d3)
    ∷ (O.tyOf Open.Γ3 d3 >>= λ B → just (B O.==Ty O.arr (O.arr O.⋆ (O.var 0) (O.var 1)) a3 b3)) ≡? 
    ∷ is-just dTy
    ∷ (src dTy C.==Tm closeIn Open.Γ3 a3)
    ∷ (tgt dTy C.==Tm closeIn Open.Γ3 b3)
    ∷ (uTm (tgt dTy) O.==Tm b3)
    ∷ []
    where
    _≡? : Maybe Bool → Bool
    just x ≡? = x
    nothing ≡? = false

diag : O.Tm → O.Tm → List Bool
diag c b = (uTm (closeIn ΓA l) O.==Tm l) ∷ (uTm (closeIn ΓA t) O.==Tm t)
  ∷ is-just (Lift.liftTel₀ BE.𝕊 1 (closeCtx ΓA) (Open.TelO c b)) ∷ []
  where
  l = O.bnd (brep kLam pt) 0 (Open.TelO c b) O.⟨⟩
  t = Open.T3 c b

module LL = Lift BE.𝕊
diag2 : O.Tm → O.Tm → List Bool
diag2 c b = go (closeIn ΓA (O.bnd (brep kLam pt) 0 (Open.TelO c b) O.⟨⟩))
  where
  go : C.Tm → List Bool
  go (C.bnd (b′ , p , m) y Δᶜ _) =
    C.scTel? 0 Δᶜ ∷ LL.refsOK p m Δᶜ ∷ O.bside b′ y (LL.reopen p m Δᶜ)
    ∷ is-just (LL.argsM b′ y p m Δᶜ) ∷ is-just (LL.resM b′ y p m Δᶜ)
    ∷ C.scTel? 0 (LL.bargsᶜ (b′ , p , m) y Δᶜ) ∷ C.scTy? 0 (LL.bresᶜ (b′ , p , m) y Δᶜ) ∷ []
  go _ = []

------------------------------------------------------------------------
-- Repairing the index by hand: the stored body's declared type takes
-- the target the closed inner β actually has (R), not the minimal
-- closure of c[τ]. Erasure is unchanged.
module Patch (c b : O.Tm) where
  open Γ3Probe c b using (dTy; tgt)

  -- free variables (all at depth 0 in a closed term) to bound
  -- variables of the enclosing index
  mutual
    vb : C.Tm → C.Tm
    vb (C.var i) = C.bvar 0 i
    vb (C.coh Q B σ) = C.coh Q B (vbS σ)
    vb (C.bnd f y Δ σ) = C.bnd f y Δ (vbS σ)
    vb t = t
    vbS : C.Sub → C.Sub
    vbS C.⟨⟩ = C.⟨⟩
    vbS (σ C.,ₛ t) = vbS σ C.,ₛ vb t

  R : C.Tm
  R = vb (tgt dTy)

  patch : C.Ctx → C.Ctx
  patch (Δ C.▸[ ms ] C.arr (C.arr B a _) t u) = Δ C.▸[ ms ] C.arr (C.arr B a R) t u
  patch Δ = Δ

  re : C.Tm → C.Tm
  re (C.bnd f y Δ σ) = C.bnd f y (patch Δ) σ
  re t = t

  lamᶜ Tᶜ : C.Tm
  lamᶜ = re (closeIn ΓA (O.bnd (brep kLam pt) 0 (Open.TelO c b) O.⟨⟩))
  Tᶜ = re (closeIn ΓA (Open.T3 c b))

  idT : Maybe C.Ty
  idT = C.tyOf (closeCtx ΓA) Tᶜ >>= λ B → C.tyOf (closeCtx ΓA) (IC.idOn B Tᶜ)

  probe : List Bool
  probe = (uTm lamᶜ O.==Tm O.bnd (brep kLam pt) 0 (Open.TelO c b) O.⟨⟩)
    ∷ is-just (C.tyOf (closeCtx ΓA) lamᶜ)
    ∷ (uTm Tᶜ O.==Tm Open.T3 c b)
    ∷ is-just (C.tyOf (closeCtx ΓA) Tᶜ)
    ∷ is-just idT ∷ []

module Faces (c b : O.Tm) where
  open Patch c b using (Tᶜ)
  faces : Maybe C.Ty → List Bool
  faces (just (C.arr B s t)) = is-just (C.tyOf (closeCtx ΓA) s) ∷ is-just (C.tyOf (closeCtx ΓA) t) ∷ []
  faces _ = []
  probe : List Bool
  probe = faces (C.tyOf (closeCtx ΓA) Tᶜ)


------------------------------------------------------------------------
-- Is there a well-formed closed type with T's erasure? Replace, in T's
-- returned type, every subterm erasing to b[σ] by the target of the
-- closed d[σ] found there (what a declaration over the formal slots
-- could name, once instantiated).
module Slots (c b : O.Tm) where
  open Patch c b using (Tᶜ)
  σo : O.Sub
  σo = O.⟨⟩ O.,ₛ O.var 0 O.,ₛ Open.idc (O.var 0)
  bσ dσ : O.Tm
  bσ = O.opTm 0 σo b
  dσ = O.opTm 0 σo (Open.dOf c)
  Γᶜ = closeCtx ΓA

  mutual
    findD : C.Tm → Maybe C.Tm
    findD t = if uTm t O.==Tm dσ then just t else findIn t
    findIn : C.Tm → Maybe C.Tm
    findIn (C.coh _ _ σ) = findS σ
    findIn (C.bnd _ _ _ σ) = findS σ
    findIn _ = nothing
    findS : C.Sub → Maybe C.Tm
    findS C.⟨⟩ = nothing
    findS (σ C.,ₛ t) with findD t
    ... | just u = just u
    ... | nothing = findS σ
  findTy : Maybe C.Ty → Maybe C.Tm
  findTy (just (C.arr B s t)) with findD t
  ... | just u = just u
  ... | nothing = findD s
  findTy _ = nothing

  tgtOf : Maybe C.Tm → Maybe C.Tm
  tgtOf (just t) with C.tyOf Γᶜ t
  ... | just (C.arr _ _ u) = just u
  ... | _ = nothing
  tgtOf nothing = nothing

  R′ : Maybe C.Tm
  R′ = tgtOf (findTy (C.tyOf Γᶜ Tᶜ))

  mutual
    rp : C.Tm → C.Tm → C.Tm
    rp r t = if uTm t O.==Tm bσ then r else rpIn r t
    rpIn : C.Tm → C.Tm → C.Tm
    rpIn r (C.coh Q B σ) = C.coh Q B (rpS r σ)
    rpIn r (C.bnd f y Δ σ) = C.bnd f y Δ (rpS r σ)
    rpIn r t = t
    rpS : C.Tm → C.Sub → C.Sub
    rpS r C.⟨⟩ = C.⟨⟩
    rpS r (σ C.,ₛ t) = rpS r σ C.,ₛ rp r t
  rpTy : C.Tm → C.Ty → C.Ty
  rpTy r C.⋆ = C.⋆
  rpTy r (C.arr B s t) = C.arr (rpTy r B) (rp r s) (rp r t)

  fixed : Maybe C.Ty
  fixed = R′ >>= λ r → C.tyOf Γᶜ Tᶜ >>= λ B → just (rpTy r B)

  probe : List Bool
  probe = is-just R′ ∷ fc fixed
    where
    fc : Maybe C.Ty → List Bool
    fc (just (C.arr B s t)) = is-just (C.tyOf Γᶜ s) ∷ is-just (C.tyOf Γᶜ t)
      ∷ (C.tyOf Γᶜ s >>= λ S → C.tyOf Γᶜ t >>= λ U → just (S C.==Ty U)) ≡? ∷ []
      where
      _≡? : Maybe Bool → Bool
      just x ≡? = x
      nothing ≡? = false
    fc _ = []

-- Only the generated Λ_Δ(d) is replaced (by the patched-index head,
-- declarable over P), and the copies of b[σ] (needing the slots).
module Slots3 (c b : O.Tm) where
  open Slots c b using (R′; rp; rpTy; Γᶜ)
  open Patch c b using (Tᶜ; lamᶜ)
  lamO : O.Tm
  lamO = O.bnd (brep kLam pt) 0 (Open.TelO c b) O.⟨⟩
  mutual
    rl : C.Tm → C.Tm
    rl t = if uTm t O.==Tm lamO then lamᶜ else rlIn t
    rlIn : C.Tm → C.Tm
    rlIn (C.coh Q B σ) = C.coh Q B (rlS σ)
    rlIn (C.bnd f y Δ σ) = C.bnd f y Δ (rlS σ)
    rlIn t = t
    rlS : C.Sub → C.Sub
    rlS C.⟨⟩ = C.⟨⟩
    rlS (σ C.,ₛ t) = rlS σ C.,ₛ rl t
  rlY : C.Ty → C.Ty
  rlY C.⋆ = C.⋆
  rlY (C.arr B s t) = C.arr (rlY B) (rl s) (rl t)

  fixedL fixedLB : Maybe C.Ty
  fixedL  = C.tyOf Γᶜ Tᶜ >>= λ B → just (rlY B)
  fixedLB = R′ >>= λ r → C.tyOf Γᶜ Tᶜ >>= λ B → just (rpTy r (rlY B))

  fc : Maybe C.Ty → List Bool
  fc (just (C.arr B s t)) = is-just (C.tyOf Γᶜ s) ∷ is-just (C.tyOf Γᶜ t)
    ∷ (C.tyOf Γᶜ s >>= λ S → C.tyOf Γᶜ t >>= λ U → just (S C.==Ty U)) ≡? ∷ []
    where
    _≡? : Maybe Bool → Bool
    just x ≡? = x
    nothing ≡? = false
  fc _ = []

  probe : List Bool
  probe = fc fixedL ++ fc fixedLB

-- The two forced ends: the 1-cell the source face ends at (β_b's own
-- target) and d[σ]'s target. Same erasure b[σ], different closed terms,
-- and both differ from the minimal closure of b[σ].
module Ends (c b : O.Tm) where
  open Slots c b using (R′; Γᶜ; bσ)
  open Slots3 c b using (fixedL)
  srcEnd : Maybe C.Ty → Maybe C.Tm
  srcEnd (just (C.arr _ s _)) with C.tyOf Γᶜ s
  ... | just (C.arr _ _ u) = just u
  ... | _ = nothing
  srcEnd _ = nothing
  eqT : Maybe C.Tm → Maybe C.Tm → Bool
  eqT (just x) (just y) = x C.==Tm y
  eqT _ _ = false
  erases : Maybe C.Tm → Bool
  erases (just x) = uTm x O.==Tm bσ
  erases nothing = false
  probe : List Bool
  probe = erases (srcEnd fixedL) ∷ erases R′ ∷ eqT (srcEnd fixedL) R′
    ∷ eqT (srcEnd fixedL) (just (closeIn ΓA bσ)) ∷ eqT R′ (just (closeIn ΓA bσ)) ∷ []

checks : List Bool
checks = openOK Open.c0 Open.b0 ++ openOK Open.cN Open.bN
  ++ closedOK Open.c0 Open.b0 ++ closedOK Open.cN Open.bN
  ++ lamOK Open.cN Open.bN ++ diag Open.cN Open.bN ++ diag2 Open.cN Open.bN
  ++ Γ3Probe.probe Open.c0 Open.b0 ++ Γ3Probe.probe Open.cN Open.bN
  ++ Patch.probe Open.cN Open.bN ++ Faces.probe Open.cN Open.bN ++ Faces.probe Open.c0 Open.b0
  ++ Slots.probe Open.cN Open.bN ++ Slots3.probe Open.cN Open.bN ++ Ends.probe Open.cN Open.bN

checks-ok : checks ≡
  true ∷ true ∷ true ∷ true ∷                                   -- open, c₀ and c
  true ∷ true ∷ false ∷ false ∷                                 -- closed, c₀ passes, c fails
  true ∷ false ∷                                                -- Λ_Δ(d): open yes, closed no
  true ∷ true ∷ true ∷                                          -- closing reopens
  true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷              -- Λ's side condition holds
  true ∷ true ∷ true ∷ true ∷ true ∷ true ∷                     -- c₀ over (A, X, x)
  true ∷ true ∷ true ∷ true ∷ false ∷ true ∷                    -- c: d's target R ≠ closed b
  true ∷ true ∷ true ∷ true ∷ false ∷                           -- patched index: id_T rejected
  false ∷ false ∷                                               -- T's faces ill-formed
  true ∷ true ∷                                                 -- control faces
  true ∷ false ∷ true ∷ false ∷                                 -- b's copies := d's target: target face typed, source not
  true ∷ false ∷ false ∷                                        -- Λ_Δ(d) := patched head: source face typed, target not
  false ∷ true ∷ false ∷                                        -- both: target typed, source not
  true ∷ true ∷ false ∷ false ∷ false ∷ []                      -- the two forced ends differ, and differ from b's closure
checks-ok = refl
