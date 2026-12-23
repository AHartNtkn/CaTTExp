------------------------------------------------------------------------
-- S40(b): the one-sort reading of chapter 8 (spec §8.1, §8.8;
-- notes/design-decisions.md §10; notes/one-sort-closed-structure.md).
--
-- Under one sort the shapes ⟦Θ⟧ (`rep Θ`) are chapter 7's free objects,
-- so an object variable of a template may be instantiated by any
-- formula, a shape included.  The former two-sort discipline
-- (`SortDisc`: kernel instances KInst are the data-sorted AdmI
-- instances) is dropped, and the bridge GB-shape (`shp`, `iP`,
-- `shapeR`, module `ShapeRow`) is retired: those constructors stay in
-- the syntax only as the record of the two-sort design. OInst below
-- excludes the shape row and shp-valued object substitutions; it does
-- not restrict Γ or the term arguments (which could mention iP).
--
-- Results (no postulates):
--   * here-adm   : every here node that `infer` accepts is an AdmI
--                  instance (its recorded substitution is well typed
--                  against the template context);
--   * OInst      : one-sort kernel instances: AdmI instances over a
--                  template whose row is not the retired shape row and
--                  whose object substitution is shp-free (Γ and the term
--                  arguments are not restricted); no sort condition;
--                  OInst and the two-sort KInst are incomparable;
--   * oinst→inst : they are AdmI instances, so `inst-typed` and
--                  `inst-dir` apply;
--   * oinst-subst: closed under every well-typed substitution whose
--                  object part is shp-free (no data-sortedness asked);
--   * the step-4′ instance (notes/one-sort-closed-structure.md §7.1):
--                  the left-evaluation c at n = 0 with the template's
--                  data variable sent to ⟦D⁰⟧, of type
--                  (X₁ ▸ X₀ \ ⟦D⁰⟧), is accepted by `infer`
--                  (`step4-infers`), is a one-sort kernel instance
--                  (`step4-oinst`), and its recorded substitution is
--                  data-sorted for no S (`step4-not-dsub`), so the
--                  two-sort kernel rejected this here node;
--   * unit-subsingleton, unit-inhabited (towards A1, spec §8.1) in the
--                  poset model: the unit ⟦D⁰⟧ is interpreted as the
--                  one-point poset (its carrier has exactly one element),
--                  so any two multimaps into it agree pointwise.  No
--                  multimap space is constructed here, and uniqueness up
--                  to the model's equality ≈c is not stated.
------------------------------------------------------------------------
module CaTTExp.Gray.Biclosed.OneSort where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Syntax
open import CaTTExp.Gray.Biclosed.Typing
open import CaTTExp.Gray.Biclosed.Subst using (_⊢_∶_; ⊢in; app; if-inv)
open import CaTTExp.Gray.Biclosed.Instances
  using (AdmI; inst-c; inst-ε; inst-subst; ⨾-typed; _⨾_; module Comp)
open import CaTTExp.Gray.Biclosed.SortDisc using (DSub; tmplData; nonRep)
open import CaTTExp.Gray.Biclosed.Templates using (here!)

------------------------------------------------------------------------
-- here nodes accepted by infer are AdmI instances

private
  eqMaybe-sound : ∀ m B → T (eqMaybeTy m B) → m ≡ just B
  eqMaybe-sound (just A) B p = cong just (eqTy-sound A B p)

argsOk→app : ∀ Γ σ ts Δ → T (argsOk Γ σ ts Δ) →
             ∀ i A → lookup Δ i ≡ just A → infer Γ (nthT ts i) ≡ just (sY σ A)
argsOk→app Γ σ []       []       _ i       A ()
argsOk→app Γ σ (x ∷ xs) (B ∷ Bs) p zero    .B refl =
  eqMaybe-sound (infer Γ x) (sY σ B) (∧-fst p)
argsOk→app Γ σ (x ∷ xs) (B ∷ Bs) p (suc i) A e =
  argsOk→app Γ σ xs Bs (∧-snd {eqMaybeTy (infer Γ x) (sY σ B)} p) i A e

-- the recorded instance (φs, ts) is a well-typed substitution against
-- the template context, and A is the substituted goal
here-typed : ∀ Γ t e φs ts A → infer Γ (here t e φs ts) ≡ just A →
             T (okT t) × (Γ ⊢ instS φs ts ∶ ctx t) × (A ≡ sY (instS φs ts) (goal t e))
here-typed Γ t e φs ts A eq
  with if-inv (okT t ∧ (length φs ==ℕ nObj t) ∧ (length ts ==ℕ nCtx t)
                 ∧ argsOk Γ (instS φs ts) ts (ctx t)) eq
... | p , refl = ∧-fst p , ⊢in (argsOk→app Γ (instS φs ts) ts (ctx t) args) , refl
  where
  args : T (argsOk Γ (instS φs ts) ts (ctx t))
  args = ∧-snd {length ts ==ℕ nCtx t} (∧-snd {length φs ==ℕ nObj t} (∧-snd {okT t} p))

here-adm : ∀ Γ t e φs ts A → infer Γ (here t e φs ts) ≡ just A → AdmI Γ A
here-adm Γ t gc φs ts A eq = let (ok , h , e) = here-typed Γ t gc φs ts A eq in inst-c t ok (instS φs ts) h e
here-adm Γ t gε φs ts A eq = let (ok , h , e) = here-typed Γ t gε φs ts A eq in inst-ε t ok (instS φs ts) h e

------------------------------------------------------------------------
-- The one-sort fragment

-- rows other than the retired shape row
oneRow : Row → Bool
oneRow (shapeR _ _ _ _) = false
oneRow _                = true

-- formulas not using the retired data atom ⟦Θ⟧♭
shpFree : Fm → Bool
shpFree (obj _)  = true
shpFree (rep _)  = true
shpFree (shp _)  = false
shpFree (a ⊗ b)  = shpFree a ∧ shpFree b
shpFree (a \\ b) = shpFree a ∧ shpFree b
shpFree (a // b) = shpFree a ∧ shpFree b

SFree : Sub → Set
SFree σ = ∀ i → T (shpFree (fo σ i))

private
  ∧I : ∀ {a b} → T a → T b → T (a ∧ b)
  ∧I {true} _ q = q

sF-free : ∀ φ a → (∀ i → T (shpFree (φ i))) → T (shpFree a) → T (shpFree (sF φ a))
sF-free φ (obj i)  h _ = h i
sF-free φ (rep _)  h _ = tt
sF-free φ (shp _)  h ()
sF-free φ (a ⊗ b)  h p = ∧I (sF-free φ a h (∧-fst p)) (sF-free φ b h (∧-snd {shpFree a} p))
sF-free φ (a \\ b) h p = ∧I (sF-free φ a h (∧-fst p)) (sF-free φ b h (∧-snd {shpFree a} p))
sF-free φ (a // b) h p = ∧I (sF-free φ a h (∧-fst p)) (sF-free φ b h (∧-snd {shpFree a} p))

sfree-⨾ : ∀ σ τ → SFree σ → SFree τ → SFree (σ ⨾ τ)
sfree-⨾ σ τ sσ sτ i = sF-free (fo τ) (fo σ i) sτ (sσ i)

-- One-sort kernel instances: no condition on the sorts of the
-- substitution's images, beyond not using the retired ⟦Θ⟧♭.
data OInst (Γ : Ctx) (A : CTy) : Set where
  oinst-c : (t : Tmpl) → T (okT t) → T (oneRow (row t)) → (σ : Sub) → Γ ⊢ σ ∶ ctx t →
            SFree σ → A ≡ sY σ (cgoal t) → OInst Γ A
  oinst-ε : (t : Tmpl) → T (okT t) → T (oneRow (row t)) → (σ : Sub) → Γ ⊢ σ ∶ ctx t →
            SFree σ → A ≡ sY σ (egoal t) → OInst Γ A

oinst→inst : ∀ {Γ A} → OInst Γ A → AdmI Γ A
oinst→inst (oinst-c t ok _ σ h _ e) = inst-c t ok σ h e
oinst→inst (oinst-ε t ok _ σ h _ e) = inst-ε t ok σ h e

oinst-subst : ∀ {Θ Γ A τ} → OInst Γ A → Θ ⊢ τ ∶ Γ → SFree τ → OInst Θ (sY τ A)
oinst-subst {τ = τ} (oinst-c t ok o σ h s refl) k sτ =
  oinst-c t ok o (σ ⨾ τ) (⨾-typed h k) (sfree-⨾ σ τ s sτ) (Comp.sY-⨾ σ τ (cgoal t))
oinst-subst {τ = τ} (oinst-ε t ok o σ h s refl) k sτ =
  oinst-ε t ok o (σ ⨾ τ) (⨾-typed h k) (sfree-⨾ σ τ s sτ) (Comp.sY-⨾ σ τ (egoal t))

------------------------------------------------------------------------
-- The step-4′ instance: a data input with the data variable sent to a
-- shape.  Template: left evaluation, Φ = X₁, A = X₀, C = X₂, n = 0;
-- instance X₀ ↦ X₀, X₁ ↦ X₁, X₂ ↦ ⟦D⁰⟧; context f : (X₀ ⊗ X₁ ▸ ⟦D⁰⟧);
-- argument b := f ∘ m.

private
  o0 o1 o2 r0 : Fm
  o0 = obj 0
  o1 = obj 1
  o2 = obj 2
  r0 = rep (disk 0)

step4-t : Tmpl
step4-t = tmpl (evLR (o1 ∷ []) o0 o2) 1 inv 0

step4-φs : List Fm
step4-φs = o0 ∷ o1 ∷ r0 ∷ []

step4-ts : List Tm
step4-ts = comp (var 0) (mP o0 o1 ∷ []) ∷ []

step4-Γ : Ctx
step4-Γ = op (((o0 ⊗ o1) ∷ []) ▸ r0) ∷ []

step4-A : CTy
step4-A = op ((o1 ∷ []) ▸ (o0 \\ r0))

step4-infers : infer step4-Γ (here step4-t gc step4-φs step4-ts) ≡ just step4-A
step4-infers = refl

step4-sfree : SFree (instS step4-φs step4-ts)
step4-sfree zero                   = tt
step4-sfree (suc zero)             = tt
step4-sfree (suc (suc zero))       = tt
step4-sfree (suc (suc (suc i)))    = tt

step4-oinst : OInst step4-Γ step4-A
step4-oinst =
  let (ok , h , e) = here-typed step4-Γ step4-t gc step4-φs step4-ts step4-A step4-infers
  in oinst-c step4-t ok tt (instS step4-φs step4-ts) h step4-sfree e

-- the two-sort kernel's condition fails for this instance, whatever S
step4-not-dsub : ∀ S → ¬ DSub (tmplData step4-t) S (instS step4-φs step4-ts)
step4-not-dsub S d = fst (d 2 here!)

------------------------------------------------------------------------
-- Amendment A1 in the poset model: the unit ⟦D⁰⟧ is terminal.

open import CaTTExp.Gray.Biclosed.Poset using (U; nat; inC-nat; defC)
open import CaTTExp.Gray.Biclosed.PosetModel using (IF; fmC)

unit-point : ∀ u → IF (rep (disk 0)) u → u ≡ nat zero
unit-point u q with inC-nat 0 u q
... | zero , refl , _ = refl
... | suc _ , _ , ()

-- any two elements of the unit agree (so two multimaps into it agree
-- pointwise on their values); defC gives one element.
unit-subsingleton : ∀ u v → IF (rep (disk 0)) u → IF (rep (disk 0)) v → u ≡ v
unit-subsingleton u v p q = trans (unit-point u p) (sym (unit-point v q))

unit-inhabited : IF (rep (disk 0)) (defC (fmC (rep (disk 0))))
unit-inhabited = tt
