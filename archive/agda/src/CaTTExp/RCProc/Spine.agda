------------------------------------------------------------------------
-- Spines: vertical composites of 2-cells that alternate low cells and
-- marked cells (ledger C1d, Theorem A piece A1, move (d′) of the plan
-- in notes/rc-generator.md stage 3c).
--
-- Over A = x → y in Γ, a spine p ⇝ q is
--
--   L₀, h₁, L₁, h₂, …, hₙ, Lₙ
--
-- with low cells Lᵢ (Glue3.LowT) and arbitrary cells hᵢ : mᵢ ⇒ mᵢ′,
-- typed L₀ : p ⇒ m₁, Lᵢ : mᵢ′ ⇒ mᵢ₊₁, Lₙ : mₙ′ ⇒ q. Its term is
--
--   nf = L₀ ∗₁ (h₁ ∗₁ (L₁ ∗₁ (h₂ ∗₁ … (hₙ ∗₁ Lₙ))))
--
-- and `marks` lists the triples (mᵢ, hᵢ, mᵢ′).
--
--   same   : two spines p ⇝ q with the same marks have Eqv terms
--            (only the low cells differ, `cancelE`);
--   app    : the spine of S then S′ (the last low cell of S and the
--            first of S′ composed), with marks S ++ marks S′, and
--   app-nf : nf S ∗₁ nf S′ ⇄ nf (app S S′);
--   one    : a single cell h as a spine (identities around it),
--   one-nf : h ⇄ nf (one h);
--   low    : a single low cell as a spine, nf (low L) ≡ L.
--
-- So any bracketing of a vertical composite of low and marked cells is
-- Eqv to any other with the same marked cells in the same order.
------------------------------------------------------------------------
module CaTTExp.RCProc.Spine where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Derived using (tm-ty; tm-ctx; idS)
open import CaTTExp.RCProc.Eg using (vcomp)
open import CaTTExp.RCProc.Glue3 using (LowT; low-vcomp; retarget)
open import CaTTExp.RCProc.Glue3Eqv
  using (Eqv; symE; _⊙_; congLE; congRE; assocE; cancelE; vc-wf; unitE; reflE; id₂; id₂-wf; low-id₂)

------------------------------------------------------------------------
-- The right unit law (Glue3Eqv has the left one, `unitE`).

private
  A′ : Ty
  A′ = arr ⋆ (var 0) (var 1)

  -- a, b, f, g, h : f ⇒ g.
  Θu : Ctx
  Θu = ε ▸ ⋆ ▸ ⋆ ▸ A′ ▸ A′ ▸ arr A′ (var 2) (var 3)

  Ru : Tm
  Ru = vcomp A′ (var 2) (var 3) (var 3) (var 4) (id₂ (var 0) (var 1) (var 3))

  Tr Tr′ : Ty
  Tr  = arr (arr A′ (var 2) (var 3)) Ru (var 4)
  Tr′ = arr (arr A′ (var 2) (var 3)) (var 4) Ru

  dTr  = snd (from-just (infer Θu (coh Θu Tr (idS 5))))
  dTr′ = snd (from-just (infer Θu (coh Θu Tr′ (idS 5))))

runitE : ∀ {Γ x y f g h} → Γ ⊢tm h ∶ arr (arr ⋆ x y) f g →
         Eqv Γ (arr (arr ⋆ x y) f g) (vcomp (arr ⋆ x y) f g g h (id₂ x y g)) h
runitE {Γ} {x} {y} {f} {g} {h} dh = (coh Θu Tr σ , retarget dTr sσ) , (coh Θu Tr′ σ , retarget dTr′ sσ)
  where
  σ = ⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ g ,ₛ h
  b : (Γ ⊢tm x ∶ ⋆) × (Γ ⊢tm y ∶ ⋆) × (Γ ⊢tm f ∶ arr ⋆ x y) × (Γ ⊢tm g ∶ arr ⋆ x y)
  b with tm-ty dh
  ... | arr-wf df dg with tm-ty df
  ...   | arr-wf dx dy = dx , dy , df , dg
  sσ : Γ ⊢sub σ ∶ Θu
  sσ = ,-wf (,-wf (,-wf (,-wf (,-wf (⟨⟩-wf (tm-ctx dh)) (fst b)) (fst (snd b))) (fst (snd (snd b)))) (snd (snd (snd b)))) dh

module _ {Γ : Ctx} {x y : Tm} where
  private
    A = arr ⋆ x y

  data Spine : Tm → Tm → Set where
    end  : ∀ {p q} (L : Tm) → Γ ⊢tm L ∶ arr A p q → LowT Γ L → Spine p q
    step : ∀ {p q} (L : Tm) → ∀ {m} → Γ ⊢tm L ∶ arr A p m → LowT Γ L →
           (h : Tm) → ∀ {m′} → Γ ⊢tm h ∶ arr A m m′ → Spine m′ q → Spine p q

  nf : ∀ {p q} → Spine p q → Tm
  nf {p} {q} (end L _ _)                       = L
  nf {p} {q} (step L {m} _ _ h {m′} _ S) = vcomp A p m q L (vcomp A m m′ q h (nf S))

  marks : ∀ {p q} → Spine p q → List (Tm × Tm × Tm)
  marks (end _ _ _)                   = []
  marks (step _ {m} _ _ h {m′} _ S) = (m , h , m′) ∷ marks S

  nf-wf : ∀ {p q} (S : Spine p q) → Γ ⊢tm nf S ∶ arr A p q
  nf-wf (end L dL _)               = dL
  nf-wf (step L dL _ h dh S) = vc-wf dL (vc-wf dh (nf-wf S))

  ----------------------------------------------------------------------
  -- Spines with the same marks.

  private
    ∷-inj : ∀ {X : Set} {a b : X} {as bs} → a ∷ as ≡ b ∷ bs → (a ≡ b) × (as ≡ bs)
    ∷-inj refl = refl , refl

    []≢∷ : ∀ {X : Set} {a : X} {as} → [] ≡ a ∷ as → ⊥
    []≢∷ ()

    ×-inj : ∀ {X Y : Set} {a a′ : X} {b b′ : Y} → (a , b) ≡ (a′ , b′) → (a ≡ a′) × (b ≡ b′)
    ×-inj refl = refl , refl


  same : ∀ {p q} (S S′ : Spine p q) → marks S ≡ marks S′ → Eqv Γ (arr A p q) (nf S) (nf S′)
  same (end L dL lL) (end L′ dL′ lL′) e = cancelE dL dL′ lL lL′
  same (end _ _ _) (step _ _ _ _ _ _) e = ⊥-elim ([]≢∷ e)
  same (step _ _ _ _ _ _) (end _ _ _) e = ⊥-elim ([]≢∷ (sym e))
  same (step L {m} dL lL h {m′} dh S) (step L′ {n} dL′ lL′ h′ {n′} dh′ S′) e
    with ∷-inj e
  ... | e₁ , e₂ with ×-inj e₁
  ... | refl , e₃ with ×-inj e₃
  ... | refl , refl =
    congLE (vc-wf dh (nf-wf S)) (cancelE dL dL′ lL lL′) ⊙
    congRE dL′ (congRE dh (same S S′ e₂))

  ----------------------------------------------------------------------
  -- Prefixing a low cell, and concatenation.

  prefix : ∀ {p m q} (L : Tm) → Γ ⊢tm L ∶ arr A p m → LowT Γ L → Spine m q → Spine p q
  prefix {p} {m} L dL lL (end L′ dL′ lL′) =
    end (vcomp A p m _ L L′) (vc-wf dL dL′) (low-vcomp dL dL′ lL lL′)
  prefix {p} {m} L dL lL (step L′ dL′ lL′ h dh S) =
    step (vcomp A p m _ L L′) (vc-wf dL dL′) (low-vcomp dL dL′ lL lL′) h dh S

  prefix-marks : ∀ {p m q} L (dL : Γ ⊢tm L ∶ arr A p m) (lL : LowT Γ L) (S : Spine m q) → marks (prefix L dL lL S) ≡ marks S
  prefix-marks L dL lL (end _ _ _)            = refl
  prefix-marks L dL lL (step _ _ _ _ _ _) = refl

  prefix-nf : ∀ {p m q} L (dL : Γ ⊢tm L ∶ arr A p m) (lL : LowT Γ L) (S : Spine m q) →
              Eqv Γ (arr A p q) (vcomp A p m q L (nf S)) (nf (prefix L dL lL S))
  prefix-nf L dL lL (end L′ dL′ lL′)       = reflE (vc-wf dL dL′)
  prefix-nf L dL lL (step L′ dL′ lL′ h dh S) = symE (assocE dL dL′ (vc-wf dh (nf-wf S)))

  app : ∀ {p m q} → Spine p m → Spine m q → Spine p q
  app (end L dL lL)              S′ = prefix L dL lL S′
  app (step L dL lL h dh S) S′ = step L dL lL h dh (app S S′)

  app-marks : ∀ {p m q} (S : Spine p m) (S′ : Spine m q) → marks (app S S′) ≡ marks S ++ marks S′
  app-marks (end L dL lL)              S′ = prefix-marks L dL lL S′
  app-marks (step L {m} dL lL h {m′} dh S) S′ = cong ((m , h , m′) ∷_) (app-marks S S′)

  app-nf : ∀ {p m q} (S : Spine p m) (S′ : Spine m q) →
           Eqv Γ (arr A p q) (vcomp A p m q (nf S) (nf S′)) (nf (app S S′))
  app-nf (end L dL lL)              S′ = prefix-nf L dL lL S′
  app-nf (step L dL lL h dh S) S′ =
    assocE dL (vc-wf dh (nf-wf S)) (nf-wf S′) ⊙
    congRE dL (assocE dh (nf-wf S) (nf-wf S′) ⊙ congRE dh (app-nf S S′))

  ----------------------------------------------------------------------
  -- One cell, one low cell.

  private
    bd : ∀ {c u v} → Γ ⊢tm c ∶ arr A u v → (Γ ⊢tm u ∶ A) × (Γ ⊢tm v ∶ A)
    bd dc with tm-ty dc
    ... | arr-wf du dv = du , dv

  one : ∀ {m m′} (h : Tm) → Γ ⊢tm h ∶ arr A m m′ → Spine m m′
  one {m} {m′} h dh =
    step (id₂ x y m) (id₂-wf (fst (bd dh))) (low-id₂ (fst (bd dh))) h dh
         (end (id₂ x y m′) (id₂-wf (snd (bd dh))) (low-id₂ (snd (bd dh))))

  one-marks : ∀ {m m′} h (dh : Γ ⊢tm h ∶ arr A m m′) → marks (one h dh) ≡ (m , h , m′) ∷ []
  one-marks h dh = refl

  -- h ⇄ id ∗ (h ∗ id).
  one-nf : ∀ {m m′} h (dh : Γ ⊢tm h ∶ arr A m m′) → Eqv Γ (arr A m m′) h (nf (one h dh))
  one-nf {m} {m′} h dh =
    symE (runitE dh) ⊙ symE (unitE (vc-wf dh (id₂-wf (snd (bd dh)))))

  low : ∀ {p q} (L : Tm) → Γ ⊢tm L ∶ arr A p q → LowT Γ L → Spine p q
  low = end
