------------------------------------------------------------------------
-- The mark hypotheses of CaTTExp.Opaque.Conservative, discharged for a
-- mark judgment with the two clauses the kernel uses at variables and
-- at sealed heads:
--
--   (MARK)      x has the marks declared on its entry;
--   (opq-mark)  hd j σ has the marks Mⱼ stored when head j was sealed.
--
-- Coherences get no marks here (the kernel's coh clauses are the
-- subject of the open item in notes/opaque-definitions.md §6). Given
-- that the body b has the stored marks Mₙ over Δₙ, the theorem holds
-- with no mark hypothesis left: `conservativeEx`.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Opaque.Syntax as S
import CaTTExp.Opaque.Typing as Typ
import CaTTExp.Opaque.Subst as Sb
import CaTTExp.Opaque.Conservative as Cons

module CaTTExp.Opaque.Example where

Mark : Set
Mark = Nat

open S Mark

-- marks of entry i (by level); none out of range
entryMarks : Ctx → Nat → List Mark
entryMarks ε             i = []
entryMarks (Γ ▸[ ms ] _) i = if i ==ℕ len Γ then ms else entryMarks Γ i

markEx : (Nat → List Mark) → Ctx → Mark → Tm → Bool
markEx M Γ m (var i)     = elem m (entryMarks Γ i)
markEx M Γ m (coh _ _ _) = false
markEx M Γ m (hd j _)    = elem m (M j)

all-elem : ∀ {p : Mark → Bool} m ms → T (elem m ms) → T (all p ms) → T (p m)
all-elem {p} m (k ∷ ms) e a with m ==ℕ k in q
... | true  = subst (λ x → T (p x)) (sym (==ℕ-sound m k (subst T (sym q) tt))) (∧-fst a)
... | false = all-elem m ms e (∧-snd {p k} a)

module Instance
  (ps   : Ctx → Bool)
  (side : Ctx → Ty → Tm → Tm → Bool)
  (M    : Nat → List Mark)
  where

  module Base (I : List (Ctx × Ty)) where
    open Typ Mark ps side (markEx M) I
    open Sb Mark ps side (markEx M) I using (MarkSub)

    sub-len : ∀ {Δ σ Γ} → Δ ⊢sub σ ∶ Γ → lenₛ σ ≡ len Γ
    sub-len (⟨⟩-wf _)    = refl
    sub-len (,-wf s _ _) = cong suc (sub-len s)

    lookup-marks : ∀ {Δ σ Γ m} i → Δ ⊢sub σ ∶ Γ → T (elem m (entryMarks Γ i)) →
                   T (markEx M Δ m (lookupₛ σ i))
    lookup-marks i (⟨⟩-wf _) ()
    lookup-marks {Δ} {σ ,ₛ t} {Γ ▸[ ms ] A} {m} i (,-wf s d mk) e
      rewrite sub-len s with i ==ℕ len Γ
    ... | true  = all-elem {markEx M Δ · t} m ms e mk
      where _·_ : (Mark → Tm → Bool) → Tm → Mark → Bool
            (f · x) k = f k x
    ... | false = lookup-marks i s e

    markSub : MarkSub
    markSub (var-wf {i} _ _) h s = lookup-marks i s h
    markSub (coh-wf _ _ _ _ _ _ _) () s
    markSub (hd-wf _ _) h s = h

  module Seal
    (I  : List (Ctx × Ty))
    (Δₙ : Ctx) (Bₙ : Ty) (b : Tm)
    where
    open Cons Mark ps side (markEx M) I Δₙ Bₙ b

    len-unf' : ∀ Γ → len (unfCtx Γ) ≡ len Γ
    len-unf' ε            = refl
    len-unf' (Γ ▸[ _ ] _) = cong suc (len-unf' Γ)

    entry-unf : ∀ Γ i → entryMarks (unfCtx Γ) i ≡ entryMarks Γ i
    entry-unf ε             i = refl
    entry-unf (Γ ▸[ ms ] _) i rewrite len-unf' Γ with i ==ℕ len Γ
    ... | true  = refl
    ... | false = entry-unf Γ i

    -- (opq-mark) is justified: the body has the stored marks.
    module _ (bodyMarks : ∀ m → T (elem m (M n)) → T (markEx M Δₙ m b))
             (body : Δₙ B.⊢tm b ∶ Bₙ) where

      markUnf : MarkUnfOcc
      markUnf {Γ} {var i} {m} _ h = subst (λ X → T (elem m X)) (sym (entry-unf Γ i)) h
      markUnf {t = coh _ _ _} _ ()
      markUnf {Γ} {hd j σ} {m} (g , _) h with j ==ℕ n in q
      ... | false = h
      ... | true  rewrite ==ℕ-sound j n (subst T (sym q) tt) =
        Base.markSub I body (bodyMarks m h) g

      conservativeEx : BS.WFI → NFI → T (nfCtx n Δₙ) → T (nfTy n Bₙ) →
                       ∀ {Γ t A} → T (nfCtx n Γ) → T (nfTm n t) → T (nfTy n A) →
                       Γ E.⊢tm t ∶ A → Γ B.⊢tm t ∶ A
      conservativeEx wfi nfi nfΔ nfB =
        conservative wfi (Base.markSub I) nfi nfΔ nfB body (occ⇒MarkUnf markUnf)

------------------------------------------------------------------------
-- A closed instance: the hypotheses can all be met, in a case that uses
-- head n. One head, Δₙ = (x : ⋆ marked 7), Bₙ = ⋆, body x, stored
-- marks [7]. An extended derivation of hd 0 (x) unfolds to x, and the
-- head application can fill an entry marked 7 only by (opq-mark).
-- (Contributed by the independent review of this module.)

module Closed where
  psT : Ctx → Bool
  psT _ = true
  sideT : Ctx → Ty → Tm → Tm → Bool
  sideT _ _ _ _ = true
  M₀ : Nat → List Mark
  M₀ 0 = 7 ∷ []
  M₀ _ = []

  Δ₀ : Ctx
  Δ₀ = ε ▸[ 7 ∷ [] ] ⋆

  open Instance psT sideT M₀
  open Seal [] Δ₀ ⋆ (var 0)
  module E₀ = Typ Mark psT sideT (markEx M₀) ((Δ₀ , ⋆) ∷ [])
  module B₀ = Typ Mark psT sideT (markEx M₀) []
  module BS₀ = Sb Mark psT sideT (markEx M₀) []
  open Cons Mark psT sideT (markEx M₀) [] Δ₀ ⋆ (var 0) using (NFI; tm'; occ⇒MarkUnf)

  body₀ : Δ₀ B₀.⊢tm var 0 ∶ ⋆
  body₀ = B₀.var-wf (B₀.▸-wf B₀.ε-wf (B₀.⋆-wf B₀.ε-wf)) refl

  wfi₀ : BS₀.WFI
  wfi₀ j Δ B ()

  nfi₀ : NFI
  nfi₀ j Δ B ()

  wΓ : Δ₀ E₀.⊢ctx
  wΓ = E₀.▸-wf E₀.ε-wf (E₀.⋆-wf E₀.ε-wf)

  -- an extended derivation that uses head 0 …
  dE : Δ₀ E₀.⊢tm hd 0 (⟨⟩ ,ₛ var 0) ∶ ⋆
  dE = E₀.hd-wf refl (E₀.,-wf (E₀.⟨⟩-wf wΓ) (E₀.var-wf wΓ refl) tt)

  -- … and its unfolding in the base system
  dB : Δ₀ B₀.⊢tm var 0 ∶ ⋆
  dB = tm' wfi₀ (Base.markSub []) nfi₀ tt tt body₀ (occ⇒MarkUnf (markUnf (λ m h → h) body₀)) dE

  -- the head application fills an entry marked 7, by (opq-mark)
  dM : Δ₀ E₀.⊢sub ⟨⟩ ,ₛ hd 0 (⟨⟩ ,ₛ var 0) ∶ Δ₀
  dM = E₀.,-wf (E₀.⟨⟩-wf wΓ) dE tt
