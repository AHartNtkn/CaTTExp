------------------------------------------------------------------------
-- DESC₀ over a discrete colimit (spec §9.2, rule (DESC₀)), as a binder
-- interface, in the slice the native checker implements (checker/
-- README.md, "DESC₀, first slice"; checker/vignettes/16-desc.ktt).
--
-- The datum. S = μ(X, i_j : A_j → X) (j < n, n ≥ 1) is BREP's ∀ at
-- the one-object diagram pt over the telescope
--
--   Δ = (X : ⋆, i_0 : A_0 → X, …, i_{n-1} : A_{n-1} → X)
--
-- with every A_j free of Δ and every entry unmarked (a marked sort
-- makes μ a localisation, not a discrete colimit; descent along a
-- truncation is DESC-tr, not this rule). A gluing datum is one map
-- p_j : E_j → A_j per piece. Each A_j must be grpd₁: then p_j is
-- cocartesian (Lemma G0), so no cocartesian structure is written. The
-- formers:
--
--   former      type
--   glue        ⋆                                          (DESC₀)
--   gp          glue → S
--   gin_j       E_j → glue
--   gsq_j       gin_j ; gp  ⇒  p_j ; ι_j          (ι_j := Λ(i_j) : A_j → S)
--
-- (the comparison E_j → glue ×_S A_j into the pseudo pullback, and its
-- invertibility, are not formers; see the scope notes).
--
-- How the datum is passed. As in CaTTExp.Binder.Brep, data over Γ are
-- tag entries `tag A t = t →_A t` of the binder's telescope, which the
-- kernel's telescope premise types:
--
--   tag ⋆ S ▸ (for each j:  tag ⋆ asc(A_j) ▸ tag ⋆ E_j ▸ tag (E_j → A_j) p_j)
--
-- asc(A) is the ascription former: one argument entry (a : ⋆)^{grpd 1}
-- and type ⋆. Typing the tag `tag ⋆ asc(A_j)` runs the kernel's mark
-- premise on the argument A_j, so the telescope premise is exactly
-- "A_j is grpd₁" in Γ, judged by whatever mark judgment the kernel
-- instance uses (FULL's mk device, CaTTExp.Binder.Full). asc is an
-- encoding of that premise, not a construction; nothing else reads it.
-- It is still an ordinary object former, so a term may use asc(A) as an
-- object outside DESC₀. That is sound: asc(A) is interpreted as A, and
-- its one argument premise is exactly that A is grpd₁.
-- The side condition checks that S has the shape above, that the asc
-- tags are asc(A_j) for S's own A_j, that p_j's tag type is E_j → A_j,
-- and that no tag mentions a variable of the telescope (tags are data).
-- All formers have selector 0 and no arguments.
--
-- Scope and honesty notes.
--   * Discrete colimits with grpd₁ pieces only (as the native slice).
--     Diagrams with arrows, pieces needing a cocartesian structure,
--     DESC_{k≥1}, DESC-univ and DESC-tr are not encoded.
--   * The comparison E_j → glue ×_S A_j is a Λ into a *pseudo*
--     pullback (inv-marked diagram arrows). BREP's diagrams
--     (CaTTExp.Binder.Brep) are pure contexts without marks, so the
--     pseudo pullback, and with it the comparison and the (DESC₀)
--     invertibility clause on it, cannot be stated in this kernel yet
--     (ledger: seam item, notes/archive/integrated-kernel.md).
--   * gsq is inv: that is a head-mark clause of the kernel's mark
--     judgment (CaTTExp.Kernel), as for DES.
--   * The stability laws (BinderLaws) for this interface are not
--     proved; the certified checker is sound for any interface.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Brep using (BF; brep; kAll; kLam; pt; module BrepConstruction; noSrcO; limSrcO; SrcO)
import CaTTExp.Binder.Des as Des

module CaTTExp.Binder.Desc0 where

------------------------------------------------------------------------
-- Formers.

data GF : Set where
  gGlue gGp gAsc : GF
  gGin gGsq      : Nat → GF

gcode : GF → Nat × Nat
gcode gGlue    = 0 , 0
gcode gGp      = 1 , 0
gcode gAsc     = 2 , 0
gcode (gGin j) = 3 , j
gcode (gGsq j) = 4 , j

_==GF_ : GF → GF → Bool
gGlue  ==GF gGlue  = true
gGp    ==GF gGp    = true
gAsc   ==GF gAsc   = true
gGin i ==GF gGin j = i ==ℕ j
gGsq i ==GF gGsq j = i ==ℕ j
_      ==GF _      = false

==GF-sound : ∀ a b → T (a ==GF b) → a ≡ b
==GF-sound gGlue    gGlue    _ = refl
==GF-sound gGp      gGp      _ = refl
==GF-sound gAsc     gAsc     _ = refl
==GF-sound (gGin i) (gGin j) p = cong gGin (==ℕ-sound i j p)
==GF-sound (gGsq i) (gGsq j) p = cong gGsq (==ℕ-sound i j p)

------------------------------------------------------------------------
-- The construction, over constants K and any former set B into which
-- BREP's and DESC₀'s formers inject.

module Desc0Construction (K B : Set)
  (_==K_ : K → K → Bool) (==K-sound : ∀ k l → T (k ==K l) → k ≡ l)
  (_==B_ : B → B → Bool) (==B-sound : ∀ b c → T (b ==B c) → b ≡ c)
  (inO : BF → B) (inG : GF → B) (inD : Des.DesF → B)
  (top? : K → Bool) (shape : P.Ctx → Maybe P.Ctx) where

  open Syntax K B
  open BrepConstruction K B _==K_ ==K-sound _==B_ ==B-sound inO top? shape (noSrcO inO)
    using (tag; untag; lamOf; mapL; allL; lengthL; nth)
  open Des.DesConstruction K B inD using (comp)
  open Equality _==K_ ==K-sound _==B_ ==B-sound using () renaming (_==Ty_ to _≈Ty_; _==Tm_ to _≈Tm_)
  open import CaTTExp.Binder.Init using (module ConstructionT)
  open ConstructionT K B (λ _ → inO (brep kAll pt)) top? (λ _ → false) using (mTm; mTy)

  maybe′ : ∀ {A C : Set} → (A → C) → C → Maybe A → C
  maybe′ f d (just x) = f x
  maybe′ f d nothing  = d

  ----------------------------------------------------------------------
  -- The ascription asc(A) : ⋆, with A marked grpd₁.

  ascT : Tm → Tm
  ascT A = bnd (inG gAsc) 0 ε (⟨⟩ ,ₛ A)

  ascArgs : Ctx
  ascArgs = ε ▸[ mgrpd 1 ∷ [] ] ⋆

  ----------------------------------------------------------------------
  -- Reading S = ∀(X, i_j : A_j → X).X back.

  -- The sort entry, then the operations.
  opsOf : Ctx → Maybe (List Tm)
  opsOf (ε ▸[ [] ] ⋆) = just []
  opsOf (Δ ▸[ [] ] A) = opsOf Δ >>= λ as → srcsOne A >>= λ a → just (as ++ (a ∷ []))
    where
    srcsOne : Ty → Maybe Tm
    srcsOne (arr ⋆ A (bvar 0 0)) = if lcTm? 0 A then just A else nothing
    srcsOne _                    = nothing
  opsOf _ = nothing

  -- S's telescope Δ ▸ tag ⋆ X, its pieces' sources (n ≥ 1).
  record SInfo : Set where
    field
      TθS : Ctx
      As  : List Tm

  sInfo : Tm → Maybe SInfo
  sInfo (bnd b zero (Δ ▸[ [] ] arr ⋆ (bvar 0 0) (bvar 0 0)) ⟨⟩) =
    if b ==B inO (brep kAll pt)
    then (opsOf Δ >>= λ { [] → nothing
                        ; (a ∷ as) → just (record { TθS = Δ ▸ tag ⋆ (bvar 0 0) ; As = a ∷ as }) })
    else nothing
  sInfo _ = nothing

  ----------------------------------------------------------------------
  -- The telescope: tag ⋆ S, then (asc A_j, E_j, p_j) per piece.

  record Datum : Set where
    field
      S   : Tm
      si  : SInfo
      Es  : List Tm
      ps  : List Tm

  entriesL : Ctx → List (List Mark × Ty)
  entriesL ε             = []
  entriesL (Δ ▸[ ms ] A) = entriesL Δ ++ ((ms , A) ∷ [])

  -- A tag entry: unmarked, of the form t →_A t, mentioning no variable
  -- of the telescope.
  dataTag : List Mark × Ty → Maybe (Ty × Tm)
  dataTag ([] , A) = untag A >>= λ p → if mTy 0 (fst p) ∨ mTm 0 (snd p) then nothing else just p
  dataTag _        = nothing

  pieces : List Tm → List (List Mark × Ty) → Maybe (List Tm × List Tm)
  pieces []       []               = just ([] , [])
  pieces (A ∷ As) (a ∷ e ∷ p ∷ es) =
    dataTag a >>= λ { (Ta , ta) →
    dataTag e >>= λ { (Te , E) →
    dataTag p >>= λ { (Tp , f) →
    if (Ta ≈Ty ⋆) ∧ (ta ≈Tm ascT A) ∧ (Te ≈Ty ⋆) ∧ (Tp ≈Ty arr ⋆ E A)
    then (pieces As es >>= λ r → just ((E ∷ fst r) , (f ∷ snd r)))
    else nothing } } }
  pieces _ _ = nothing

  datum : Ctx → Maybe Datum
  datum Tel with entriesL Tel
  ... | []       = nothing
  ... | (s ∷ es) =
    dataTag s >>= λ { (Ts , S) →
    if Ts ≈Ty ⋆
    then (sInfo S >>= λ si →
          pieces (SInfo.As si) es >>= λ r →
          just (record { S = S ; si = si ; Es = fst r ; ps = snd r }))
    else nothing }

  ----------------------------------------------------------------------
  -- Terms built from the datum.

  glueT : Ctx → Tm
  glueT Tel = bnd (inG gGlue) 0 Tel ⟨⟩

  gpT : Ctx → Tm
  gpT Tel = bnd (inG gGp) 0 Tel ⟨⟩

  ginT : Ctx → Nat → Tm
  ginT Tel j = bnd (inG (gGin j)) 0 Tel ⟨⟩

  -- ι_j = Λ(i_j) : A_j → S, the colimit's leg (i_j is entry j + 1 of Δ).
  legT : SInfo → Nat → Tm → Tm
  legT si j A = lamOf (SInfo.TθS si) A (arr ⋆ A (bvar 0 0)) (bvar 0 (suc j))

  ----------------------------------------------------------------------
  -- The interface.

  side : GF → Nat → Ctx → Bool
  side gAsc     y Tel = (y ==ℕ 0) ∧ isε Tel
    where isε : Ctx → Bool
          isε ε = true
          isε _ = false
  side gGlue    y Tel = (y ==ℕ 0) ∧ is-just (datum Tel)
  side gGp      y Tel = (y ==ℕ 0) ∧ is-just (datum Tel)
  side (gGin j) y Tel = (y ==ℕ 0) ∧ maybe′ (λ d → j <ℕ lengthL (Datum.Es d)) false (datum Tel)
  side (gGsq j) y Tel = (y ==ℕ 0) ∧ maybe′ (λ d → j <ℕ lengthL (Datum.Es d)) false (datum Tel)

  args : GF → Nat → Ctx → Ctx
  args gAsc y Tel = ascArgs
  args _    y Tel = ε

  res : GF → Nat → Ctx → Ty
  res gAsc  y Tel = ⋆
  res gGlue y Tel = ⋆
  res gGp   y Tel with datum Tel
  ... | just d  = arr ⋆ (glueT Tel) (Datum.S d)
  ... | nothing = ⋆
  res (gGin j) y Tel with datum Tel
  ... | just d  = maybe′ (λ E → arr ⋆ E (glueT Tel)) ⋆ (nth j (Datum.Es d))
  ... | nothing = ⋆
  res (gGsq j) y Tel with datum Tel
  ... | nothing = ⋆
  ... | just d with nth j (Datum.Es d) | nth j (Datum.ps d) | nth j (SInfo.As (Datum.si d))
  ...   | just E | just p | just A =
          let S = Datum.S d in
          arr (arr ⋆ E S)
              (comp 0 ⟨⟩ E (glueT Tel) (ginT Tel j) S (gpT Tel))
              (comp 0 ⟨⟩ E A p S (legT (Datum.si d) j A))
  ...   | _ | _ | _ = ⋆
