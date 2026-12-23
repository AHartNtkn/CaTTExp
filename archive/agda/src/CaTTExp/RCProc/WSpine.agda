------------------------------------------------------------------------
-- Whiskering a spine of generators by a 1-cell (ledger C1d, Theorem A
-- piece A1, step R1 of notes/rc-generator.md stage 3c, revised (S3)).
--
-- A generator over a → b is H_{m,n}[θ] for θ the column substitution
-- of walks λ : a ⇝ v and ρ : w ⇝ b around a 2-variable x : s ⇒ t over
-- v → w (`Gen`; m = ∣λ∣, n = ∣ρ∣). A spine (RCProc.Spine) is
-- generated (`Gens`) when each of its marked cells is a generator.
--
-- For e : b → z, the right whisker (RCProc.WhiskerOps.rwG) of the term
-- of a generated spine S is Eqv to the term of a generated spine
-- `rwSp S` over a → z: low cells stay low, and each generator, once
-- whiskered, is κ ∗ (a generator with ρ extended by path e) ∗ κ by
-- RCProc.Nest.nestE, with the κ's merged into the neighbouring low
-- cells. `lwSp` is the same for left whiskers by T : u → a.
------------------------------------------------------------------------
module CaTTExp.RCProc.WSpine where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Derived using (tm-ty; tm-ctx)
open import CaTTExp.GraphFillerTotal
  using (∣_∣; Walk; nil; cons; wgo; wsub; wgo-ty; wgo-seg; seg-end; walk-end; wgo-keep; walkCh; walk-++; pathCh; path; tgtOf)
open import CaTTExp.GraphFillerTotal.Chains using (chainC; vtx; +-zero; T→<)
open import CaTTExp.RCProc.ColSub using (colSub; appCh)
open import CaTTExp.RCProc.Walk using (θg)
open import CaTTExp.RCProc.Eg using (vcomp; eg-H-wf)
open import CaTTExp.RCProc.NestSub using (cmC; cpC)
open import CaTTExp.RCProc.Glue3 using (LowT; low-coh; graph-chain; low-vcomp)
open import CaTTExp.RCProc.Glue3Eqv using (Eqv; symE; _⊙_; congLE; congRE; assocE; vc-wf; reflE)
open import CaTTExp.RCProc.Spine
open import CaTTExp.RCProc.WhiskerOps
import CaTTExp.RCProc.Nest as Nst
import CaTTExp.RCProc.NestCoh as NC
import CaTTExp.RCProc.Whisker as W

------------------------------------------------------------------------
-- Walk substitutions.

wgo-appCh : ∀ Γ σ τ y p → wgo Γ (appCh σ τ) y p ≡ appCh σ (wgo Γ τ y p)
wgo-appCh Γ σ τ y []      = refl
wgo-appCh Γ σ τ y (e ∷ p) = wgo-appCh Γ σ (τ ,ₛ var (tgtOf Γ e) ,ₛ var e) (tgtOf Γ e) p

θg-colSub : ∀ Γ a lp w s t x rp → θg Γ a lp w s t x rp ≡ colSub (wsub Γ a lp) w s t x (wsub Γ w rp)
θg-colSub Γ a lp w s t x rp = wgo-appCh Γ (wsub Γ a lp ,ₛ var w ,ₛ s ,ₛ t ,ₛ var x) (⟨⟩ ,ₛ var w) w rp

module _ {Γ a lp v} (da : Γ ⊢tm var a ∶ ⋆) (wl : Walk Γ a lp v) where
  wsub-wf : Γ ⊢sub wsub Γ a lp ∶ chainC ∣ lp ∣
  wsub-wf = subst (λ k → Γ ⊢sub wsub Γ a lp ∶ chainC k) (+-zero ∣ lp ∣)
                  (wgo-ty (,-wf (⟨⟩-wf (tm-ctx da)) da) refl wl)

  wsub-0 : lookupₛ (wsub Γ a lp) 0 ≡ var a
  wsub-0 = wgo-keep (⟨⟩ ,ₛ var a) a lp 0 (T→< 0 _ tt)

  wsub-end : lookupₛ (wsub Γ a lp) (vtx ∣ lp ∣) ≡ var v
  wsub-end = trans (cong (λ k → lookupₛ (wsub Γ a lp) (vtx k)) (sym (+-zero ∣ lp ∣)))
                   (trans (seg-end lp (wgo-seg lp refl refl)) (cong var (walk-end wl)))

------------------------------------------------------------------------
-- Generators.

record Gen (Γ : Ctx) (a b : Nat) : Set where
  constructor gen
  field
    {lp rp} : List Nat
    {v w x} : Nat
    {s t}   : Tm
    da : Γ ⊢tm var a ∶ ⋆
    wl : Walk Γ a lp v
    dx : Γ ⊢tm var x ∶ arr (arr ⋆ (var v) (var w)) s t
    wr : Walk Γ w rp b

  m n : Nat
  m = ∣ lp ∣
  n = ∣ rp ∣

  θ : Sub
  θ = colSub (wsub Γ a lp) w s t x (wsub Γ w rp)

  hd bd⁻ bd⁺ : Tm
  hd  = W.Col.H m n θ
  bd⁻ = cmC m n [ θ ]tm
  bd⁺ = cpC m n [ θ ]tm

  hd-wf : Γ ⊢tm hd ∶ arr (arr ⋆ (var a) (var b)) bd⁻ bd⁺
  hd-wf = subst (λ Θ → Γ ⊢tm W.Col.H m n Θ ∶ arr (arr ⋆ (var a) (var b)) (cmC m n [ Θ ]tm) (cpC m n [ Θ ]tm))
                (θg-colSub Γ a lp w s t x rp) (eg-H-wf da wl dx wr refl refl)

IsGen : Ctx → Nat → Nat → Tm → Tm → Tm → Set
IsGen Γ a b m h m′ = Σ (Gen Γ a b) λ g → (m ≡ Gen.bd⁻ g) × (h ≡ Gen.hd g) × (m′ ≡ Gen.bd⁺ g)

Gens : ∀ {Γ a b p q} → Spine {Γ} {var a} {var b} p q → Set
Gens (end _ _ _) = ⊤
Gens {Γ} {a} {b} (step _ {m} _ _ h {m′} _ S) = IsGen Γ a b m h m′ × Gens S

prefix-gens : ∀ {Γ a b p m q} L (dL : Γ ⊢tm L ∶ arr (arr ⋆ (var a) (var b)) p m) (lL : LowT Γ L)
              (S : Spine {Γ} {var a} {var b} m q) → Gens S → Gens (prefix L dL lL S)
prefix-gens L dL lL (end _ _ _)        gs = tt
prefix-gens L dL lL (step _ _ _ _ _ _) gs = gs

------------------------------------------------------------------------
-- A generator, whiskered on the right.

module RwGen {Γ a b z e} (g : Gen Γ a b) (de : Γ ⊢tm e ∶ arr ⋆ (var b) (var z)) where
  open Gen g

  private
    wΓ = tm-ctx da

    dbz : (Γ ⊢tm var b ∶ ⋆) × (Γ ⊢tm var z ∶ ⋆)
    dbz with tm-ty de
    ... | arr-wf d₁ d₂ = d₁ , d₂

    dw : Γ ⊢tm var w ∶ ⋆
    dw with tm-ty dx
    ... | arr-wf ds _ with tm-ty ds
    ...   | arr-wf _ q = q

    τ₁ τs₁ : Sub
    τ₁  = ⟨⟩ ,ₛ var a
    τs₁ = ⟨⟩ ,ₛ var b ,ₛ var z ,ₛ e

    sτ₁ : Γ ⊢sub τ₁ ∶ chainC 0
    sτ₁ = ,-wf (⟨⟩-wf wΓ) da

    sτs₁ : Γ ⊢sub τs₁ ∶ chainC 1
    sτs₁ = ,-wf (,-wf (,-wf (⟨⟩-wf wΓ) (fst dbz)) (snd dbz)) de

    sτ₀  = wsub-wf da wl
    sτs₀ = wsub-wf dw wr

  -- The flat generator.
  g′ : Gen Γ a z
  g′ = gen da (walk-++ (walkCh 0 τ₁ sτ₁ refl refl) (walkCh m (wsub Γ a lp) sτ₀ (wsub-0 da wl) (wsub-end da wl)))
              dx
              (walk-++ (walkCh n (wsub Γ w rp) sτs₀ (wsub-0 dw wr) (wsub-end dw wr)) (walkCh 1 τs₁ sτs₁ refl refl))

  κ⁻ H′ κ⁺ : Tm
  κ⁻ = Nst.κ̃⁻ {m₁ = 0} {n₁ = 1} da sτ₁ refl refl sτ₀ (wsub-0 da wl) (wsub-end da wl) dx sτs₀ (wsub-0 dw wr) (wsub-end dw wr) sτs₁ refl refl
         [ Nst.θ {m₁ = 0} {n₁ = 1} da sτ₁ refl refl sτ₀ (wsub-0 da wl) (wsub-end da wl) dx sτs₀ (wsub-0 dw wr) (wsub-end dw wr) sτs₁ refl refl ]tm
  H′ = Nst.Hθ {m₁ = 0} {n₁ = 1} da sτ₁ refl refl sτ₀ (wsub-0 da wl) (wsub-end da wl) dx sτs₀ (wsub-0 dw wr) (wsub-end dw wr) sτs₁ refl refl
  κ⁺ = Nst.κ̃⁺ {m₁ = 0} {n₁ = 1} da sτ₁ refl refl sτ₀ (wsub-0 da wl) (wsub-end da wl) dx sτs₀ (wsub-0 dw wr) (wsub-end dw wr) sτs₁ refl refl
         [ Nst.θ {m₁ = 0} {n₁ = 1} da sτ₁ refl refl sτ₀ (wsub-0 da wl) (wsub-end da wl) dx sτs₀ (wsub-0 dw wr) (wsub-end dw wr) sτs₁ refl refl ]tm

  nE = Nst.nestE {m₁ = 0} {n₁ = 1} da sτ₁ refl refl sτ₀ (wsub-0 da wl) (wsub-end da wl) dx sτs₀ (wsub-0 dw wr) (wsub-end dw wr) sτs₁ refl refl
  dκ⁻ = Nst.κ̃⁻-wf {m₁ = 0} {n₁ = 1} da sτ₁ refl refl sτ₀ (wsub-0 da wl) (wsub-end da wl) dx sτs₀ (wsub-0 dw wr) (wsub-end dw wr) sτs₁ refl refl
  dκ⁺ = Nst.κ̃⁺-wf {m₁ = 0} {n₁ = 1} da sτ₁ refl refl sτ₀ (wsub-0 da wl) (wsub-end da wl) dx sτs₀ (wsub-0 dw wr) (wsub-end dw wr) sτs₁ refl refl

  lκ⁻ : LowT Γ κ⁻
  lκ⁻ = low-coh dκ⁻ (graph-chain ∣ path (NC.NestCmp.c⁻′ {m₁ = 0} {m₀ = m} {n₀ = n} {n₁ = 1} sτ₁ sτ₀ sτs₀ sτs₁) ∣)

  lκ⁺ : LowT Γ κ⁺
  lκ⁺ = low-coh dκ⁺ (graph-chain ∣ path (NC.NestCmp.c⁺₀ {m₁ = 0} {m₀ = m} {n₀ = n} {n₁ = 1} sτ₁ sτ₀ sτs₀ sτs₁) ∣)

  c⁻H c⁺H : Tm
  c⁻H = cmC (Gen.m g′) (Gen.n g′) [ θg Γ a (Gen.lp g′) w s t x (Gen.rp g′) ]tm
  c⁺H = cpC (Gen.m g′) (Gen.n g′) [ θg Γ a (Gen.lp g′) w s t x (Gen.rp g′) ]tm

  dH′ : Γ ⊢tm H′ ∶ arr (arr ⋆ (var a) (var z)) c⁻H c⁺H
  dH′ = eg-H-wf da (Gen.wl g′) dx (Gen.wr g′) refl refl

  isGen′ : IsGen Γ a z (cmC (Gen.m g′) (Gen.n g′) [ θg Γ a (Gen.lp g′) w s t x (Gen.rp g′) ]tm) H′
                       (cpC (Gen.m g′) (Gen.n g′) [ θg Γ a (Gen.lp g′) w s t x (Gen.rp g′) ]tm)
  isGen′ = g′ , cong (cmC (Gen.m g′) (Gen.n g′) [_]tm) e′ , cong (W.Col.H (Gen.m g′) (Gen.n g′)) e′ ,
                cong (cpC (Gen.m g′) (Gen.n g′) [_]tm) e′
    where e′ = θg-colSub Γ a (Gen.lp g′) w s t x (Gen.rp g′)

------------------------------------------------------------------------
-- A generated spine, whiskered on the right.

module RwSp {Γ a b z e} (de : Γ ⊢tm e ∶ arr ⋆ (var b) (var z)) where
  R : Tm → Tm
  R p = rw⁻ (var a) (var b) p p p (var z) e

  rwSp : ∀ {p q} (S : Spine {Γ} {var a} {var b} p q) → Gens S →
         Σ (Spine {Γ} {var a} {var z} (R p) (R q)) λ S′ → Gens S′ ×
           Eqv Γ (arr (arr ⋆ (var a) (var z)) (R p) (R q)) (rwG (var a) (var b) p q (nf S) (var z) e) (nf S′)
  rwSp (end L dL lL) _ = end _ (rw-wf dL de) (rw-low dL de lL) , tt , reflE (rw-wf dL de)
  rwSp {p} {q} (step L dL lL h dh S) ((g , refl , refl , refl) , gs) with rwSp S gs
  ... | S′ , gs′ , E =
    step (vcomp (arr ⋆ (var a) (var z)) (R p) (R (Gen.bd⁻ g)) c⁻H (rwG (var a) (var b) p (Gen.bd⁻ g) L (var z) e) κ⁻)
         (vc-wf dRL dκ⁻) (low-vcomp dRL dκ⁻ (rw-low dL de lL) lκ⁻)
         H′ dH′ (prefix κ⁺ dκ⁺ lκ⁺ S′) ,
    (isGen′ , prefix-gens κ⁺ dκ⁺ lκ⁺ S′ gs′) ,
    (E1 ⊙ (E2 ⊙ (E3 ⊙ (E4 ⊙ E5))))
    where
    open RwGen g de
    dN  = nf-wf S
    dRL = rw-wf dL de
    dRN = rw-wf dN de
    S″  = prefix κ⁺ dκ⁺ lκ⁺ S′
    E1 = rw-dist dL (vc-wf dh dN) de
    E2 = congRE dRL (rw-dist dh dN de)
    E3 = congRE dRL (congLE dRN nE)
    E4 = congRE dRL (assocE dκ⁻ (vc-wf dH′ dκ⁺) dRN ⊙
                     congRE dκ⁻ (assocE dH′ dκ⁺ dRN ⊙ congRE dH′ (congRE dκ⁺ E ⊙ prefix-nf κ⁺ dκ⁺ lκ⁺ S′)))
    E5 = symE (assocE dRL dκ⁻ (vc-wf dH′ (nf-wf S″)))

------------------------------------------------------------------------
-- A generator, whiskered on the left.

module LwGen {Γ u a b T} (g : Gen Γ a b) (dT : Γ ⊢tm T ∶ arr ⋆ (var u) (var a)) where
  open Gen g

  private
    wΓ = tm-ctx da

    du : Γ ⊢tm var u ∶ ⋆
    du with tm-ty dT
    ... | arr-wf d₁ _ = d₁

    db : Γ ⊢tm var b ∶ ⋆
    db with tm-ty hd-wf
    ... | arr-wf d₁ _ with tm-ty d₁
    ...   | arr-wf _ q = q

    dw : Γ ⊢tm var w ∶ ⋆
    dw with tm-ty dx
    ... | arr-wf ds _ with tm-ty ds
    ...   | arr-wf _ q = q

    τ₁ τs₁ : Sub
    τ₁  = ⟨⟩ ,ₛ var u ,ₛ var a ,ₛ T
    τs₁ = ⟨⟩ ,ₛ var b

    sτ₁ : Γ ⊢sub τ₁ ∶ chainC 1
    sτ₁ = ,-wf (,-wf (,-wf (⟨⟩-wf wΓ) du) da) dT

    sτs₁ : Γ ⊢sub τs₁ ∶ chainC 0
    sτs₁ = ,-wf (⟨⟩-wf wΓ) db

    sτ₀  = wsub-wf da wl
    sτs₀ = wsub-wf dw wr

  g′ : Gen Γ u b
  g′ = gen du (walk-++ (walkCh 1 τ₁ sτ₁ refl refl) (walkCh m (wsub Γ a lp) sτ₀ (wsub-0 da wl) (wsub-end da wl)))
              dx
              (walk-++ (walkCh n (wsub Γ w rp) sτs₀ (wsub-0 dw wr) (wsub-end dw wr)) (walkCh 0 τs₁ sτs₁ refl refl))

  private
    hθ : Sub
    hθ = Nst.θ {m₁ = 1} {n₁ = 0} du sτ₁ refl refl sτ₀ (wsub-0 da wl) (wsub-end da wl) dx sτs₀ (wsub-0 dw wr) (wsub-end dw wr) sτs₁ refl refl

  κ⁻ H′ κ⁺ : Tm
  κ⁻ = Nst.κ̃⁻ {m₁ = 1} {n₁ = 0} du sτ₁ refl refl sτ₀ (wsub-0 da wl) (wsub-end da wl) dx sτs₀ (wsub-0 dw wr) (wsub-end dw wr) sτs₁ refl refl [ hθ ]tm
  H′ = Nst.Hθ {m₁ = 1} {n₁ = 0} du sτ₁ refl refl sτ₀ (wsub-0 da wl) (wsub-end da wl) dx sτs₀ (wsub-0 dw wr) (wsub-end dw wr) sτs₁ refl refl
  κ⁺ = Nst.κ̃⁺ {m₁ = 1} {n₁ = 0} du sτ₁ refl refl sτ₀ (wsub-0 da wl) (wsub-end da wl) dx sτs₀ (wsub-0 dw wr) (wsub-end dw wr) sτs₁ refl refl [ hθ ]tm

  nE  = Nst.nestE {m₁ = 1} {n₁ = 0} du sτ₁ refl refl sτ₀ (wsub-0 da wl) (wsub-end da wl) dx sτs₀ (wsub-0 dw wr) (wsub-end dw wr) sτs₁ refl refl
  dκ⁻ = Nst.κ̃⁻-wf {m₁ = 1} {n₁ = 0} du sτ₁ refl refl sτ₀ (wsub-0 da wl) (wsub-end da wl) dx sτs₀ (wsub-0 dw wr) (wsub-end dw wr) sτs₁ refl refl
  dκ⁺ = Nst.κ̃⁺-wf {m₁ = 1} {n₁ = 0} du sτ₁ refl refl sτ₀ (wsub-0 da wl) (wsub-end da wl) dx sτs₀ (wsub-0 dw wr) (wsub-end dw wr) sτs₁ refl refl

  lκ⁻ : LowT Γ κ⁻
  lκ⁻ = low-coh dκ⁻ (graph-chain ∣ path (NC.NestCmp.c⁻′ {m₁ = 1} {m₀ = m} {n₀ = n} {n₁ = 0} sτ₁ sτ₀ sτs₀ sτs₁) ∣)

  lκ⁺ : LowT Γ κ⁺
  lκ⁺ = low-coh dκ⁺ (graph-chain ∣ path (NC.NestCmp.c⁺₀ {m₁ = 1} {m₀ = m} {n₀ = n} {n₁ = 0} sτ₁ sτ₀ sτs₀ sτs₁) ∣)

  c⁻H c⁺H : Tm
  c⁻H = cmC (Gen.m g′) (Gen.n g′) [ θg Γ u (Gen.lp g′) w s t x (Gen.rp g′) ]tm
  c⁺H = cpC (Gen.m g′) (Gen.n g′) [ θg Γ u (Gen.lp g′) w s t x (Gen.rp g′) ]tm

  dH′ : Γ ⊢tm H′ ∶ arr (arr ⋆ (var u) (var b)) c⁻H c⁺H
  dH′ = eg-H-wf du (Gen.wl g′) dx (Gen.wr g′) refl refl

  isGen′ : IsGen Γ u b c⁻H H′ c⁺H
  isGen′ = g′ , cong (cmC (Gen.m g′) (Gen.n g′) [_]tm) e′ , cong (W.Col.H (Gen.m g′) (Gen.n g′)) e′ ,
                cong (cpC (Gen.m g′) (Gen.n g′) [_]tm) e′
    where e′ = θg-colSub Γ u (Gen.lp g′) w s t x (Gen.rp g′)

------------------------------------------------------------------------
-- A generated spine, whiskered on the left.

module LwSp {Γ u a b T} (dT : Γ ⊢tm T ∶ arr ⋆ (var u) (var a)) where
  Lf : Tm → Tm
  Lf p = lw⁻ (var u) (var a) T (var b) p p p

  lwSp : ∀ {p q} (S : Spine {Γ} {var a} {var b} p q) → Gens S →
         Σ (Spine {Γ} {var u} {var b} (Lf p) (Lf q)) λ S′ → Gens S′ ×
           Eqv Γ (arr (arr ⋆ (var u) (var b)) (Lf p) (Lf q)) (lwG (var u) (var a) T (var b) p q (nf S)) (nf S′)
  lwSp (end L dL lL) _ = end _ (lw-wf dT dL) (lw-low dT dL lL) , tt , reflE (lw-wf dT dL)
  lwSp {p} {q} (step L dL lL h dh S) ((g , refl , refl , refl) , gs) with lwSp S gs
  ... | S′ , gs′ , E =
    step (vcomp (arr ⋆ (var u) (var b)) (Lf p) (Lf (Gen.bd⁻ g)) c⁻H (lwG (var u) (var a) T (var b) p (Gen.bd⁻ g) L) κ⁻)
         (vc-wf dRL dκ⁻) (low-vcomp dRL dκ⁻ (lw-low dT dL lL) lκ⁻)
         H′ dH′ (prefix κ⁺ dκ⁺ lκ⁺ S′) ,
    (isGen′ , prefix-gens κ⁺ dκ⁺ lκ⁺ S′ gs′) ,
    (E1 ⊙ (E2 ⊙ (E3 ⊙ (E4 ⊙ E5))))
    where
    open LwGen g dT
    dN  = nf-wf S
    dRL = lw-wf dT dL
    dRN = lw-wf dT dN
    S″  = prefix κ⁺ dκ⁺ lκ⁺ S′
    E1 = lw-dist dT dL (vc-wf dh dN)
    E2 = congRE dRL (lw-dist dT dh dN)
    E3 = congRE dRL (congLE dRN nE)
    E4 = congRE dRL (assocE dκ⁻ (vc-wf dH′ dκ⁺) dRN ⊙
                     congRE dκ⁻ (assocE dH′ dκ⁺ dRN ⊙ congRE dH′ (congRE dκ⁺ E ⊙ prefix-nf κ⁺ dκ⁺ lκ⁺ S′)))
    E5 = symE (assocE dRL dκ⁻ (vc-wf dH′ (nf-wf S″)))
