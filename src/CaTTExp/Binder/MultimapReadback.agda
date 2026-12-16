------------------------------------------------------------------------
-- Readback for the closed-coherence heads (ledger S40(j);
-- notes/residuals-unary.md §3.2–3.3).
--
-- The mmc heads of CaTTExp.Binder.MultimapCells type the boundaries of
-- their entries and results as *canonical* heads applied to variables
-- (trTm). So a kernel cell whose boundary is a head applied to a
-- kernel composite, e.g. curry(q ∘ p) with q ∘ p the kernel's coh
-- composite of two maps, has no mmc type. S2^cl's ccoh reads such
-- boundaries back into biclosed terms. This module adds that, as one
-- more head family mmr beside mmc:
--
--   mmr_{k,Φ,t,π,ρ}  arity: k atoms and one kernel cell per entry of Φ,
--                    type:  the kernel reading of t's inferred type,
--
-- where π gives, for some cell entries of Φ, and ρ, for the result,
-- an alternative *presentation* of the two boundaries as readback
-- terms (RTm): entry variables, mmc heads applied to atoms and readback
-- terms, and kernel composites of two 1-cells. The kernel type uses the
-- presentation (trR); the side condition reads it back (rb) and asks
-- that the read-back boundaries be exactly the biclosed boundaries of
-- the entry (resp. of infer Φ t). All other checks are mmc's, except
-- canonicity, which only serves to make mmc's images unique.
--
-- Readback of a kernel composite of 1-cells f : X → Y, g : Y → Z is the
-- planar composite comp g (f): the checker's composition of unary
-- operations. This is the "L's coherence inside one hom" clause of §3.2
-- at its first case (binary composition of 1-cells); composites of
-- higher cells inside one hom are not covered here.
--
-- What is proved: the head family is a HeadSpec instance (so the
-- binder laws and the honest (op) rule come from HeadSpec.Laws).
-- What is not proved: the presupposition law (that the kernel type of a
-- valid mmr head is well formed), which MultimapCellsPresup proves for
-- mmc. The side condition checks that every head node of a presentation
-- is a valid mmc head with arguments in scope, but the typing of
-- presentations in the kernel is checked in examples only
-- (MultimapReadbackExamples).
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Binder.Syntax as Syntax
open import CaTTExp.Binder.Embed using (Binders)
open import CaTTExp.Binder.HeadSpec using (HeadSpec; specBinders)
open import CaTTExp.Binder.GrayForm
open import CaTTExp.Binder.Multimap using (MMI; mmi; atoms; mctx; mterm; _==MM_; ==MM-sound; atomFm; noShape; sortedT; sortedY)
open import CaTTExp.Binder.MultimapCells using (okTy; mmcTy; atomsBelow; atY; module CellsConstruction)
import CaTTExp.Gray.Biclosed.Syntax as GB
import CaTTExp.Gray.Biclosed.Typing as GT
import CaTTExp.Gray.Biclosed.SubstDef as GS

module CaTTExp.Binder.MultimapReadback where

------------------------------------------------------------------------
-- Readback terms.

data RTm : Set where
  rvar  : Nat → RTm                             -- entry j of Φ
  rhd   : MMI → List Nat → List RTm → RTm        -- mmc head, atom args, cell args
  rcomp : GB.Fm → GB.Fm → GB.Fm → RTm → RTm → RTm -- f : X → Y, g : Y → Z, kernel f ; g

mutual
  eqR : RTm → RTm → Bool
  eqR (rvar i)          (rvar j)              = i ==ℕ j
  eqR (rhd b as ts)     (rhd c bs us)         = (b ==MM c) ∧ eqNs as bs ∧ eqRs ts us
  eqR (rcomp X Y Z f g) (rcomp X′ Y′ Z′ f′ g′) =
    GB.eqFm X X′ ∧ GB.eqFm Y Y′ ∧ GB.eqFm Z Z′ ∧ eqR f f′ ∧ eqR g g′
  eqR _ _ = false

  eqRs : List RTm → List RTm → Bool
  eqRs []       []       = true
  eqRs (t ∷ ts) (u ∷ us) = eqR t u ∧ eqRs ts us
  eqRs _        _        = false

  eqNs : List Nat → List Nat → Bool
  eqNs []       []       = true
  eqNs (i ∷ is) (j ∷ js) = (i ==ℕ j) ∧ eqNs is js
  eqNs _        _        = false

mutual
  eqR-sound : ∀ t u → T (eqR t u) → t ≡ u
  eqR-sound (rvar i) (rvar j) p = cong rvar (==ℕ-sound i j p)
  eqR-sound (rhd b as ts) (rhd c bs us) p =
    let p₁ = ∧-fst p ; p₂ = ∧-snd {b ==MM c} p in
    cong₃′ rhd (==MM-sound b c p₁) (eqNs-sound as bs (∧-fst p₂)) (eqRs-sound ts us (∧-snd {eqNs as bs} p₂))
  eqR-sound (rcomp X Y Z f g) (rcomp X′ Y′ Z′ f′ g′) p =
    let q₁ = ∧-fst p ; r₁ = ∧-snd {GB.eqFm X X′} p
        q₂ = ∧-fst r₁ ; r₂ = ∧-snd {GB.eqFm Y Y′} r₁
        q₃ = ∧-fst r₂ ; r₃ = ∧-snd {GB.eqFm Z Z′} r₂
        q₄ = ∧-fst r₃ ; q₅ = ∧-snd {eqR f f′} r₃ in
    cong₅ rcomp (GB.eqFm-sound X X′ q₁) (GB.eqFm-sound Y Y′ q₂) (GB.eqFm-sound Z Z′ q₃)
                (eqR-sound f f′ q₄) (eqR-sound g g′ q₅)
  eqR-sound (rvar _)        (rhd _ _ _)       ()
  eqR-sound (rvar _)        (rcomp _ _ _ _ _) ()
  eqR-sound (rhd _ _ _)     (rvar _)          ()
  eqR-sound (rhd _ _ _)     (rcomp _ _ _ _ _) ()
  eqR-sound (rcomp _ _ _ _ _) (rvar _)        ()
  eqR-sound (rcomp _ _ _ _ _) (rhd _ _ _)     ()

  eqRs-sound : ∀ ts us → T (eqRs ts us) → ts ≡ us
  eqRs-sound []       []       _ = refl
  eqRs-sound (t ∷ ts) (u ∷ us) p =
    cong₂ _∷_ (eqR-sound t u (∧-fst p)) (eqRs-sound ts us (∧-snd {eqR t u} p))
  eqRs-sound []      (_ ∷ _) ()
  eqRs-sound (_ ∷ _) []      ()

  eqNs-sound : ∀ is js → T (eqNs is js) → is ≡ js
  eqNs-sound []       []       _ = refl
  eqNs-sound (i ∷ is) (j ∷ js) p =
    cong₂ _∷_ (==ℕ-sound i j (∧-fst p)) (eqNs-sound is js (∧-snd {i ==ℕ j} p))
  eqNs-sound []      (_ ∷ _) ()
  eqNs-sound (_ ∷ _) []      ()

  cong₃′ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′}
         → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
  cong₃′ f refl refl refl = refl

  cong₅ : ∀ {A B C D E F : Set} (f : A → B → C → D → E → F) {a a′ b b′ c c′ d d′ e e′}
        → a ≡ a′ → b ≡ b′ → c ≡ c′ → d ≡ d′ → e ≡ e′ → f a b c d e ≡ f a′ b′ c′ d′ e′
  cong₅ f refl refl refl refl refl = refl

------------------------------------------------------------------------
-- Readback into biclosed terms.

nthN : List Nat → Nat → Nat
nthN []       _       = 0
nthN (i ∷ _)  zero    = i
nthN (_ ∷ is) (suc j) = nthN is j

nthT : List GB.Tm → Nat → GB.Tm
nthT []       _       = GB.pt
nthT (t ∷ _)  zero    = t
nthT (_ ∷ ts) (suc j) = nthT ts j

mutual
  rb : RTm → GB.Tm
  rb (rvar j)          = GB.var j
  rb (rhd b as ts)     = GS.sT (GS.sub (λ i → GB.obj (nthN as i)) (nthT (rbs ts))) (mterm b)
  rb (rcomp _ _ _ f g) = GB.comp (rb g) (rb f ∷ [])

  rbs : List RTm → List GB.Tm
  rbs []       = []
  rbs (t ∷ ts) = rb t ∷ rbs ts

-- Every head node is a valid mmc head, applied to atoms below k and to
-- as many readback terms as it has entries; variables are entries of Φ;
-- composite endpoints are atom formulas, and the two factors read back
-- to unary operations X ▸ Y and Y ▸ Z over Φ (so X, Y, Z are not free
-- annotations).
isOp : GB.Ctx → GB.Tm → GB.Fm → GB.Fm → Bool
isOp Φ u X Y = GT.eqMaybeTy (GT.infer Φ u) (GB.op ((X ∷ []) GB.▸ Y))

mutual
  validR : Nat → GB.Ctx → RTm → Bool
  validR k Φ (rvar j)          = j <ℕ GT.length Φ
  validR k Φ (rhd b as ts)     =
    is-just (mmcTy b) ∧ (GT.length as ==ℕ atoms b) ∧ all (λ i → i <ℕ k) as
      ∧ (GT.length ts ==ℕ GT.length (mctx b)) ∧ validRs k Φ ts
  validR k Φ (rcomp X Y Z f g) =
    atomFm k X ∧ atomFm k Y ∧ atomFm k Z ∧ validR k Φ f ∧ validR k Φ g
      ∧ isOp Φ (rb f) X Y ∧ isOp Φ (rb g) Y Z

  validRs : Nat → GB.Ctx → List RTm → Bool
  validRs k Φ []       = true
  validRs k Φ (t ∷ ts) = validR k Φ t ∧ validRs k Φ ts

------------------------------------------------------------------------
-- Presentations and the head index.

Pres : Set
Pres = Maybe (RTm × RTm)

eqP : Pres → Pres → Bool
eqP nothing        nothing        = true
eqP (just (s , u)) (just (s′ , u′)) = eqR s s′ ∧ eqR u u′
eqP _ _ = false

eqP-sound : ∀ p q → T (eqP p q) → p ≡ q
eqP-sound nothing nothing _ = refl
eqP-sound (just (s , u)) (just (s′ , u′)) h =
  cong just (cong₂ _,_ (eqR-sound s s′ (∧-fst h)) (eqR-sound u u′ (∧-snd {eqR s s′} h)))
eqP-sound nothing  (just _) ()
eqP-sound (just _) nothing  ()

eqPs : List Pres → List Pres → Bool
eqPs []       []       = true
eqPs (p ∷ ps) (q ∷ qs) = eqP p q ∧ eqPs ps qs
eqPs _        _        = false

eqPs-sound : ∀ ps qs → T (eqPs ps qs) → ps ≡ qs
eqPs-sound []       []       _ = refl
eqPs-sound (p ∷ ps) (q ∷ qs) h = cong₂ _∷_ (eqP-sound p q (∧-fst h)) (eqPs-sound ps qs (∧-snd {eqP p q} h))
eqPs-sound []      (_ ∷ _) ()
eqPs-sound (_ ∷ _) []      ()

record RMI : Set where
  constructor rmi
  field
    rbase : MMI          -- k, Φ, t (not required to be canonical)
    rents : List Pres    -- one presentation slot per entry of Φ
    rres  : Pres         -- presentation of the result's boundaries
open RMI public

_==RM_ : RMI → RMI → Bool
rmi b ps p ==RM rmi c qs q = (b ==MM c) ∧ eqPs ps qs ∧ eqP p q

==RM-sound : ∀ a b → T (a ==RM b) → a ≡ b
==RM-sound (rmi b ps p) (rmi c qs q) h =
  let h₁ = ∧-fst h ; h₂ = ∧-snd {b ==MM c} h in
  cong₃′ rmi (==MM-sound b c h₁) (eqPs-sound ps qs (∧-fst h₂)) (eqP-sound p q (∧-snd {eqPs ps qs} h₂))

------------------------------------------------------------------------
-- The side condition.

-- A presentation agrees with a biclosed cell type: it is valid and its
-- readback is exactly the type's boundaries. An absent presentation
-- always agrees (the canonical reading is used).
presOk : Nat → GB.Ctx → Pres → GB.CTy → Bool
presOk k Φ nothing        _                   = true
presOk k Φ (just (s , u)) (GB.hom _ _ _ s′ u′) = validR k Φ s ∧ validR k Φ u ∧ GB.eqTm (rb s) s′ ∧ GB.eqTm (rb u) u′
presOk k Φ (just _)       (GB.op _)           = false

presAll : Nat → GB.Ctx → List Pres → GB.Ctx → Bool
presAll k Φ []       []       = true
presAll k Φ (p ∷ ps) (A ∷ As) = presOk k Φ p A ∧ presAll k Φ ps As
presAll k Φ _        _        = false

rmrTy : RMI → Maybe GB.CTy
rmrTy (rmi (mmi k Φ t) ps p) =
  if all (okTy k) Φ ∧ GT.wfCtx Φ ∧ atomsBelow k Φ t ∧ all (sortedY k) Φ ∧ sortedT k t
       ∧ presAll k Φ ps Φ
  then (GT.infer Φ t >>= λ A →
          if okTy k A ∧ GT.wf Φ A ∧ all (λ i → i <ℕ k) (atY A) ∧ sortedY k A ∧ presOk k Φ p A
          then just A else nothing)
  else nothing

------------------------------------------------------------------------
-- Head set: the Gray formers, mmc, the point, and mmr.

data RCF : Set where
  rform : GBF → RCF
  rmmc  : MMI → RCF
  runit : RCF
  rmmr  : RMI → RCF

_==RC_ : RCF → RCF → Bool
rform a ==RC rform b = a ==G b
rmmc a  ==RC rmmc b  = a ==MM b
runit   ==RC runit   = true
rmmr a  ==RC rmmr b  = a ==RM b
_       ==RC _       = false

==RC-sound : ∀ a b → T (a ==RC b) → a ≡ b
==RC-sound (rform a) (rform b) p = cong rform (==G-sound a b p)
==RC-sound (rmmc a)  (rmmc b)  p = cong rmmc (==MM-sound a b p)
==RC-sound runit     runit     _ = refl
==RC-sound (rmmr a)  (rmmr b)  p = cong rmmr (==RM-sound a b p)
==RC-sound (rform _) (rmmc _)  ()
==RC-sound (rform _) runit     ()
==RC-sound (rform _) (rmmr _)  ()
==RC-sound (rmmc _)  (rform _) ()
==RC-sound (rmmc _)  runit     ()
==RC-sound (rmmc _)  (rmmr _)  ()
==RC-sound runit     (rform _) ()
==RC-sound runit     (rmmc _)  ()
==RC-sound runit     (rmmr _)  ()
==RC-sound (rmmr _)  (rform _) ()
==RC-sound (rmmr _)  (rmmc _)  ()
==RC-sound (rmmr _)  runit     ()

module RInterface (K : Set) where
  open Syntax K RCF
  open CellsConstruction K RCF rform rmmc runit noShape (λ _ → bnd runit 0 ε ⟨⟩) public

  -- The binary composite of 1-cells, plain CaTT's coherence.
  comp2 : Tm → Tm → Tm → Tm → Tm → Tm
  comp2 x y f z g =
    coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3))
        (arr ⋆ (var 0) (var 3)) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ z ,ₛ g)

  atomArgs : Sub → List Nat → Sub
  atomArgs ρ []       = ρ
  atomArgs ρ (i ∷ is) = atomArgs (ρ ,ₛ var i) is

  -- The kernel reading of a readback term over k atoms.
  mutual
    trR : Nat → RTm → Tm
    trR k (rvar j)          = var (k + j)
    trR k (rhd b as ts)     = bnd (rmmc b) 0 ε (trRs k (atomArgs ⟨⟩ as) ts)
    trR k (rcomp X Y Z f g) = comp2 (fmV X) (fmV Y) (trR k f) (fmV Z) (trR k g)

    trRs : Nat → Sub → List RTm → Sub
    trRs k ρ []       = ρ
    trRs k ρ (t ∷ ts) = trRs k (ρ ,ₛ trR k t) ts

  -- A cell type, read with its presentation when there is one.
  trP : Nat → GB.Ctx → Pres → GB.CTy → Ty
  trP k Φ (just (s , u)) (GB.hom _ _ A _ _) = arr (trTy k Φ A) (trR k s) (trR k u)
  trP k Φ _              A                  = trTy k Φ A

  telR : Nat → GB.Ctx → Ctx → List Pres → GB.Ctx → Ctx
  telR k Φ Θ (p ∷ ps) (A ∷ As) = telR k Φ (Θ ▸[ marksOf A ] trP k Φ p A) ps As
  telR k Φ Θ _        []       = Θ
  telR k Φ Θ []       (A ∷ As) = telR k Φ (Θ ▸[ marksOf A ] trTy k Φ A) [] As

  arityR : RMI → Ctx
  arityR (rmi (mmi k Φ _) ps _) = telR k Φ (atomsTel k) ps Φ

  resR : RMI → Ty
  resR r with rmrTy r
  ... | just A  = trP (atoms (rbase r)) (mctx (rbase r)) (rres r) A
  ... | nothing = ⋆

  mmrApp : RMI → Sub → Tm
  mmrApp r ts = bnd (rmmr r) 0 ε ts

  hctxR : RCF → Nat → Ctx
  hctxR (rform _) _ = ε ▸ ⋆ ▸ ⋆
  hctxR (rmmc b)  _ = arity (atoms b) (mctx b)
  hctxR runit     _ = ε
  hctxR (rmmr r)  _ = arityR r

  htyR : RCF → Nat → Ty
  htyR (rform _) _ = ⋆
  htyR (rmmc b)  _ = resC b
  htyR runit     _ = ⋆
  htyR (rmmr r)  _ = resR r

  hokR : RCF → Nat → Bool
  hokR (rform _) y = y ==ℕ 0
  hokR (rmmc b)  y = (y ==ℕ 0) ∧ is-just (mmcTy b)
  hokR runit     y = y ==ℕ 0
  hokR (rmmr r)  y = (y ==ℕ 0) ∧ is-just (rmrTy r)

readbackSpec : (K : Set) → HeadSpec K
readbackSpec K = record
  { H = RCF ; _==H_ = _==RC_ ; ==H-sound = ==RC-sound
  ; hctx = hctxR ; hty = htyR ; hok = hokR }
  where open RInterface K

readbackBinders : (K : Set) → Binders K
readbackBinders K = specBinders (readbackSpec K)
