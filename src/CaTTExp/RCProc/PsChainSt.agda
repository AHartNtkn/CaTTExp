------------------------------------------------------------------------
-- The bottom and top edge paths of a pasting context of dimension ≤ 2,
-- along its derivation (ledger C1d, Theorem A piece A1, step R3 of
-- notes/rc-generator.md stage 3c).
--
-- `C0 Γ x bp tp` (dangling object x) says: every edge c → d of Γ has
-- c < d; every object is ≤ x; bp and tp are walks 0 ⇝ x, and their
-- edges are exactly the edges among srcVars 1 Γ, resp. tgtVars 1 Γ.
-- `C1 Γ x y c bp lp` (dangling 1-cell, or 2-cell, of the column over
-- x → y whose current top is c) says the same with lp ++ [c] for the
-- top path, and that c is the last entry of tgtVars 1 Γ.
--
-- `c-pss`, `c-e0`, `c-e1`, `c-d1` are the steps of the derivation.
------------------------------------------------------------------------
module CaTTExp.RCProc.PsChainSt where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.Weakening ∅ cattSide using (lookup-top; lookup-wk)
open import CaTTExp.GraphFillerTotal using (Walk; nil; cons; walk-++)
open import CaTTExp.GraphFillerTotal.Chains
  using (_≤_; z≤n; s≤s; _<_; ≤-refl; ≤-step; ≤-trans; _∈_; ∈-here; ∈-there; ∈-++; ∈-++l; ∈-++r; inj₁; inj₂; _⊎_)
open import CaTTExp.GraphFillerTotal.Range using (lookup-<; lookup-cases)
open import CaTTExp.RCProc.PsChain

sv tv : Ctx → List Nat
sv Γ = srcVars 1 Γ
tv Γ = tgtVars 1 Γ

record C0 (Γ : Ctx) (x : Nat) (bp tp : List Nat) : Set where
  field
    inc : Incr Γ
    obj : ∀ v → lookup Γ v ≡ just ⋆ → v ≤ x
    wP  : Walk Γ 0 bp x
    P⊆  : ∀ {e} → e ∈ bp → e ∈ sv Γ
    ⊆P  : ∀ {e a b} → e ∈ sv Γ → Edge Γ e a b → e ∈ bp
    wQ  : Walk Γ 0 tp x
    Q⊆  : ∀ {e} → e ∈ tp → e ∈ tv Γ
    ⊆Q  : ∀ {e a b} → e ∈ tv Γ → Edge Γ e a b → e ∈ tp

record C1 (Γ : Ctx) (x y c : Nat) (bp lp : List Nat) : Set where
  field
    inc : Incr Γ
    obj : ∀ v → lookup Γ v ≡ just ⋆ → v ≤ y
    wP  : Walk Γ 0 bp y
    P⊆  : ∀ {e} → e ∈ bp → e ∈ sv Γ
    ⊆P  : ∀ {e a b} → e ∈ sv Γ → Edge Γ e a b → e ∈ bp
    wL  : Walk Γ 0 lp x
    lc  : Edge Γ c x y
    R   : List Nat
    eR  : tv Γ ≡ snoc R c
    c∉R : c ∈ R → ⊥
    T⊆  : ∀ {e} → e ∈ lp ++ (c ∷ []) → e ∈ tv Γ
    ⊆T  : ∀ {e a b} → e ∈ tv Γ → Edge Γ e a b → e ∈ lp ++ (c ∷ [])

private
  ∈-snoc : ∀ {e} xs a → e ∈ xs ++ (a ∷ []) → (e ∈ xs) ⊎ (e ≡ a)
  ∈-snoc {e} xs a h with ∈-++ {e} xs (a ∷ []) h
  ... | inj₁ q = inj₁ q
  ... | inj₂ q with ∈-∷ {e} {a} {[]} q
  ...   | inj₁ r = inj₂ r
  ...   | inj₂ ()

  snoc-l : ∀ {e} xs a → e ∈ xs → e ∈ xs ++ (a ∷ [])
  snoc-l {e} xs a h = ∈-++l {e} xs (a ∷ []) h

  snoc-r : ∀ xs a → a ∈ xs ++ (a ∷ [])
  snoc-r xs a = ∈-++r {a} xs (a ∷ []) (∈-here a [])

  no-edge0 : ∀ {e a b} → Edge (ε ▸ ⋆) e a b → ⊥
  no-edge0 {e} le with lookup-cases ε ⋆ e le
  ... | inj₁ (_ , ())
  ... | inj₂ (() , _)

  in0 : ∀ {e} → e ∈ (0 ∷ []) → e ≡ 0
  in0 {e} h with ∈-∷ {e} {0} {[]} h
  ... | inj₁ r = r
  ... | inj₂ ()

c-pss : C0 (ε ▸ ⋆) 0 [] []
c-pss = record
  { inc = λ {e} le → ⊥-elim (no-edge0 {e} le)
  ; obj = obj
  ; wP = nil ; P⊆ = λ () ; ⊆P = λ {e} _ le → ⊥-elim (no-edge0 {e} le)
  ; wQ = nil ; Q⊆ = λ () ; ⊆Q = λ {e} _ le → ⊥-elim (no-edge0 {e} le) }
  where
  obj : ∀ v → lookup (ε ▸ ⋆) v ≡ just ⋆ → v ≤ 0
  obj v lv with lookup-cases ε ⋆ v lv
  ... | inj₁ (refl , _) = z≤n
  ... | inj₂ (() , _)

------------------------------------------------------------------------
-- A new bottom edge f : x → n, from a dangling object x.

module _ {Γ x bp tp} (C : C0 Γ x bp tp) (lx : lookup Γ x ≡ just ⋆) where
  private
    module C = C0 C
    n = len Γ
    B = arr ⋆ (var x) (var n)
    Γ′ = Γ ▸ ⋆ ▸ B

    xn : x < n
    xn = lookup-< {Γ} lx

    edge-new : ∀ {e a b} → Edge Γ′ e a b → (e ≡ suc n × a ≡ x × b ≡ n) ⊎ (e < n × Edge Γ e a b)
    edge-new {e} le with lk2 Γ ⋆ B e le
    ... | top refl refl = inj₁ (refl , refl , refl)
    ... | mid refl ()
    ... | old l q = inj₂ (l , q)

    -- An edge among the boundary entries sv Γ′ or tv Γ′ ...
    old-or-f : ∀ {e a b} xs → (∀ {m} → m ∈ xs → m < n) → e ∈ (xs ++ (n ∷ [])) ++ (suc n ∷ []) → Edge Γ′ e a b →
               (e ≡ suc n) ⊎ (e ∈ xs × Edge Γ e a b)
    old-or-f {e} xs bd h le with ∈-snoc (xs ++ (n ∷ [])) (suc n) h
    ... | inj₂ r = inj₁ r
    ... | inj₁ q with ∈-snoc xs n q
    ...   | inj₁ r = inj₂ (r , lk-old {Γ} {⋆} {B} {e} (bd r) le)
    ...   | inj₂ refl with lk2 Γ ⋆ B n le
    ...     | top r _ = ⊥-elim (<-irrefl (subst (λ k → suc n ≤ k) (sym r) ≤-refl))
    ...     | mid _ ()
    ...     | old l _ = ⊥-elim (<-irrefl l)

  c-e0 : C1 Γ′ x n (suc n) (bp ++ (suc n ∷ [])) tp
  c-e0 = record
    { inc = λ {e} → inc′ {e}
    ; obj = obj′
    ; wP = walk-++ (walk-wk2 C.wP) (cons (lookup-top (Γ ▸ ⋆) B) nil)
    ; P⊆ = P⊆′
    ; ⊆P = ⊆P′
    ; wL = walk-wk2 C.wQ
    ; lc = lookup-top (Γ ▸ ⋆) B
    ; R = tv Γ ++ (n ∷ [])
    ; eR = refl
    ; c∉R = c∉R′
    ; T⊆ = T⊆′
    ; ⊆T = ⊆T′ }
    where
    inc′ : Incr Γ′
    inc′ {e} le with edge-new {e} le
    ... | inj₁ (refl , refl , refl) = xn
    ... | inj₂ (_ , q) = C.inc q

    obj′ : ∀ v → lookup Γ′ v ≡ just ⋆ → v ≤ n
    obj′ v lv with lk2 Γ ⋆ B v lv
    ... | top _ ()
    ... | mid refl _ = ≤-refl
    ... | old _ q = <→≤ (≤-<-trans (C.obj v q) xn)

    P⊆′ : ∀ {e} → e ∈ bp ++ (suc n ∷ []) → e ∈ sv Γ′
    P⊆′ {e} h with ∈-snoc bp (suc n) h
    ... | inj₁ q    = snoc-l (sv Γ ++ (n ∷ [])) (suc n) (snoc-l (sv Γ) n (C.P⊆ q))
    ... | inj₂ refl = snoc-r (sv Γ ++ (n ∷ [])) (suc n)

    ⊆P′ : ∀ {e a b} → e ∈ sv Γ′ → Edge Γ′ e a b → e ∈ bp ++ (suc n ∷ [])
    ⊆P′ {e} h le with old-or-f {e} (sv Γ) (srcVars-bd 1 Γ) h le
    ... | inj₁ refl    = snoc-r bp (suc n)
    ... | inj₂ (q , l) = snoc-l bp (suc n) (C.⊆P q l)

    c∉R′ : suc n ∈ tv Γ ++ (n ∷ []) → ⊥
    c∉R′ h with ∈-snoc (tv Γ) n h
    ... | inj₁ q = <-irrefl (≤-trans (≤-step ≤-refl) (tgtVars-bd 1 Γ q))
    ... | inj₂ r = <-irrefl (subst (λ k → suc n ≤ k) r ≤-refl)

    T⊆′ : ∀ {e} → e ∈ tp ++ (suc n ∷ []) → e ∈ tv Γ′
    T⊆′ {e} h with ∈-snoc tp (suc n) h
    ... | inj₁ q    = snoc-l (tv Γ ++ (n ∷ [])) (suc n) (snoc-l (tv Γ) n (C.Q⊆ q))
    ... | inj₂ refl = snoc-r (tv Γ ++ (n ∷ [])) (suc n)

    ⊆T′ : ∀ {e a b} → e ∈ tv Γ′ → Edge Γ′ e a b → e ∈ tp ++ (suc n ∷ [])
    ⊆T′ {e} h le with old-or-f {e} (tv Γ) (tgtVars-bd 1 Γ) h le
    ... | inj₁ refl    = snoc-r tp (suc n)
    ... | inj₂ (q , l) = snoc-l tp (suc n) (C.⊆Q q l)

------------------------------------------------------------------------
-- A new 2-cell α : c ⇒ n in the column over x → y.

module _ {Γ x y c bp lp} (C : C1 Γ x y c bp lp) where
  private
    module C = C1 C
    open Forward {Γ} C.inc
    n = len Γ
    A = arr ⋆ (var x) (var y)
    B = arr A (var c) (var n)
    Γ′ = Γ ▸ A ▸ B

    old-edge : ∀ {e a b} → Edge Γ′ e a b → (e ≡ n × a ≡ x × b ≡ y) ⊎ (e < n × Edge Γ e a b)
    old-edge {e} le with lk2 Γ A B e le
    ... | top _ ()
    ... | mid refl refl = inj₁ (refl , refl , refl)
    ... | old l q = inj₂ (l , q)

    R⊆ : ∀ {e} → e ∈ C.R → e ∈ tv Γ
    R⊆ {e} h = subst (e ∈_) (sym C.eR) (snoc-l C.R c h)

    c∉lp : c ∈ lp → ⊥
    c∉lp h = <-irrefl (<-≤-trans (C.inc C.lc) (walk-tgt C.wL h C.lc))

    eR′ : tv Γ′ ≡ snoc C.R n
    eR′ = trans (cong (λ z → snoc (dropLastᴸ z) n) C.eR) (cong (λ z → snoc z n) (dropLast-snoc C.R c))

  c-e1 : C1 Γ′ x y n bp lp
  c-e1 = record
    { inc = λ {e} → inc′ {e}
    ; obj = obj′
    ; wP = walk-wk2 C.wP
    ; P⊆ = C.P⊆
    ; ⊆P = λ {e} h le → C.⊆P h (lk-old {Γ} {A} {B} {e} (srcVars-bd 1 Γ h) le)
    ; wL = walk-wk2 C.wL
    ; lc = lookup-wk (Γ ▸ A) n B (lookup-top Γ A)
    ; R = C.R
    ; eR = eR′
    ; c∉R = λ h → <-irrefl (tgtVars-bd 1 Γ (R⊆ h))
    ; T⊆ = T⊆′
    ; ⊆T = ⊆T′ }
    where
    inc′ : Incr Γ′
    inc′ {e} le with old-edge {e} le
    ... | inj₁ (refl , refl , refl) = C.inc C.lc
    ... | inj₂ (_ , q) = C.inc q

    obj′ : ∀ v → lookup Γ′ v ≡ just ⋆ → v ≤ y
    obj′ v lv with lk2 Γ A B v lv
    ... | top _ ()
    ... | mid _ ()
    ... | old _ q = C.obj v q

    T⊆′ : ∀ {e} → e ∈ lp ++ (n ∷ []) → e ∈ tv Γ′
    T⊆′ {e} h with ∈-snoc lp n h
    ... | inj₂ refl = subst (n ∈_) (sym eR′) (snoc-r C.R n)
    ... | inj₁ q with ∈-snoc C.R c (subst (e ∈_) C.eR (C.T⊆ (∈-++l {e} lp (c ∷ []) q)))
    ...   | inj₁ r    = subst (e ∈_) (sym eR′) (snoc-l C.R n r)
    ...   | inj₂ refl = ⊥-elim (c∉lp q)

    ⊆T′ : ∀ {e a b} → e ∈ tv Γ′ → Edge Γ′ e a b → e ∈ lp ++ (n ∷ [])
    ⊆T′ {e} h le with ∈-snoc C.R n (subst (e ∈_) eR′ h)
    ... | inj₂ refl = snoc-r lp n
    ... | inj₁ r with ∈-snoc lp c (C.⊆T (R⊆ r) (lk-old {Γ} {A} {B} {e} (tgtVars-bd 1 Γ (R⊆ r)) le))
    ...   | inj₁ q    = snoc-l lp n q
    ...   | inj₂ refl = ⊥-elim (C.c∉R r)

------------------------------------------------------------------------
-- Closing the column: the dangling cell becomes the object y.

c-d1 : ∀ {Γ x y c bp lp} → C1 Γ x y c bp lp → C0 Γ y bp (lp ++ (c ∷ []))
c-d1 C = record
  { inc = C.inc ; obj = C.obj ; wP = C.wP ; P⊆ = C.P⊆ ; ⊆P = C.⊆P
  ; wQ = walk-++ C.wL (cons C.lc nil) ; Q⊆ = C.T⊆ ; ⊆Q = C.⊆T }
  where module C = C1 C
