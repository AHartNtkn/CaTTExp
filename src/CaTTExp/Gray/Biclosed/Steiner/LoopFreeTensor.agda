------------------------------------------------------------------------
-- A strongly loop-free factor times a loop-free factor is loop-free
-- (ledger D3; notes/conjectures/answered/loop-free-steiner-tensor-
-- 2026-12-14.md, Lemma 6.1).
--
-- For a code a ∷ K with a strongly loop-free (a `Height`) and K
-- loop-free (a `LoopFree`), both with the unitality data of
-- `TensorUnital`, the product basis is loop-free (`tensorLF`).
--
-- Proof.  The atom faces of (i, x) are Steiner's tensor formula
--   ⟨i ⊗ x⟩^α_n (j, y) = [deg j + deg y = n] ⟨i⟩^α_{deg j}(j) ·
--                          ⟨x⟩^{flip (deg j) α}_{deg y}(y),
-- which is `tch` of TensorUnital, read through `down-ch` (`face-ch`).
-- A common element (j, y) of ⟨i ⊗ x⟩⁺_n and ⟨i′ ⊗ x′⟩⁻_n gives, by the
-- support lemmas `supp⁺`/`supp⁻` for the strong height hA of a,
-- either hA i < hA i′, or j = i = i′.  In the second case deg i ≤ n
-- and the K-parts meet at level q = n − deg i: x <_q x′ if deg i is
-- even, x′ <_q x if deg i is odd.  So the height
--   Hₙ (i, x) = hA i · Mₙ + sₙ (i, x),
--   sₙ (i, x) = h_q x            if deg i ≤ n is even  (q = n − deg i)
--             = bₙ ∸ h_q x       if deg i ≤ n is odd
--             = 0                if deg i > n,
-- with bₙ a bound for every h_q, q ≤ n, and Mₙ = bₙ + 1, increases
-- along <ₙ.
--
-- Also: a loop-free atom times the unit code is loop-free (`unitLF`),
-- so every code whose atoms are strong except the last, which is only
-- loop-free, is loop-free (`code-loopFree`); this covers Dⁿ ⊗ M of
-- spec §5.3.2.
-- No postulates.
------------------------------------------------------------------------
open import CaTTExp.Prelude using (Nat)
open import CaTTExp.Gray.Biclosed.Steiner.Codes using (FB)

module CaTTExp.Gray.Biclosed.Steiner.LoopFreeTensor (nmFB : Nat → FB) where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Steiner.Arith
open import CaTTExp.Gray.Biclosed.Steiner.Sum
open import CaTTExp.Gray.Biclosed.Steiner.Codes
open import CaTTExp.Gray.Biclosed.Steiner.StrongSteiner
open import CaTTExp.Gray.Biclosed.Steiner.CellData
  using (module CD; sel; T-subst; nz-+; nz-*ˡ; nz-*ʳ; <-step; <-self; ∸-lt; ∸-∸; +∸)
open import CaTTExp.Gray.Biclosed.Steiner.LoopFree using (module LF; anyb)
open import CaTTExp.Gray.Biclosed.Steiner.TensorSteiner nmFB using (codeFB; maxl; maxE)
open import CaTTExp.Gray.Biclosed.Steiner.TensorUnital nmFB
  using (AtomOK; AllOK; []ᵒ; _∷ᵒ_; code-CD)
open Codes nmFB

------------------------------------------------------------------------
-- Arithmetic and Booleans

NZ : Nat → Set
NZ n = T (not (n ==ℕ 0))

private
  NZb : Nat → Bool
  NZb n = not (n ==ℕ 0)

  zeroNZ : NZ 0 → ⊥
  zeroNZ ()

  T-true : ∀ {b} → T b → b ≡ true
  T-true {true} _ = refl

  ∧-intro : ∀ {p q} → T p → T q → T (p ∧ q)
  ∧-intro {true} _ q = q

  ∨-l : ∀ {p} q → T p → T (p ∨ q)
  ∨-l {true} q _ = tt

  ∨-r : ∀ p {q} → T q → T (p ∨ q)
  ∨-r true  _ = tt
  ∨-r false r = r

  ∸-nzˡ : ∀ p n → NZ (p ∸ n) → NZ p
  ∸-nzˡ zero    zero    ()
  ∸-nzˡ zero    (suc n) ()
  ∸-nzˡ (suc p) n       _ = tt

  sel-nz : ∀ b v → NZ (sel b v) → T b × NZ v
  sel-nz true  v p = tt , p
  sel-nz false v ()

  <-+l : ∀ a b c → T (b <ℕ c) → T (a + b <ℕ a + c)
  <-+l zero    b c p = p
  <-+l (suc a) b c p = <-+l a b c p

  <-+r : ∀ a b c → T (a <ℕ b) → T (a <ℕ b + c)
  <-+r zero    (suc b) c _ = tt
  <-+r (suc a) (suc b) c p = <-+r a b c p

  <-cancel : ∀ a b c → T (a + b <ℕ a + c) → T (b <ℕ c)
  <-cancel zero    b c p = p
  <-cancel (suc a) b c p = <-cancel a b c p

  -- a·M + s < b·M + t when a < b and s < M
  <-lex : ∀ a b M s t → T (a <ℕ b) → T (s <ℕ M) → T (a * M + s <ℕ b * M + t)
  <-lex zero    (suc b) M s t _ p = <-+r s (M + b * M) t (<-+r s M (b * M) p)
  <-lex (suc a) (suc b) M s t q p =
    T-subst (cong₂ _<ℕ_ (sym (+-assoc M (a * M) s)) (sym (+-assoc M (b * M) t)))
            (<-+l M (a * M + s) (b * M + t) (<-lex a b M s t q p))

  -- ≤ written as < suc
  ≤-trans : ∀ a b c → T (a <ℕ suc b) → T (b <ℕ suc c) → T (a <ℕ suc c)
  ≤-trans zero    b       c       _ _ = tt
  ≤-trans (suc a) zero    c       () _
  ≤-trans (suc a) (suc b) zero    _ ()
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  ≤-max-l : ∀ a b → T (a <ℕ suc (max a b))
  ≤-max-l zero    b       = tt
  ≤-max-l (suc a) zero    = <-self a
  ≤-max-l (suc a) (suc b) = ≤-max-l a b

  ≤-max-r : ∀ a b c → T (c <ℕ suc b) → T (c <ℕ suc (max a b))
  ≤-max-r a       b       zero    _ = tt
  ≤-max-r zero    b       (suc c) p = p
  ≤-max-r (suc a) zero    (suc c) ()
  ≤-max-r (suc a) (suc b) (suc c) p = ≤-max-r a b c p

  ≤-split : ∀ q n → T (q <ℕ suc (suc n)) → (q ≡ suc n) ⊎ T (q <ℕ suc n)
  ≤-split zero          n       _ = inj₂ tt
  ≤-split (suc zero)    zero    _ = inj₁ refl
  ≤-split (suc (suc q)) zero    ()
  ≤-split (suc q)       (suc n) p with ≤-split q n p
  ... | inj₁ e = inj₁ (cong suc e)
  ... | inj₂ r = inj₂ r

  ≤-or-> : ∀ a b → T (a <ℕ suc b) ⊎ T (b <ℕ a)
  ≤-or-> zero    b       = inj₁ tt
  ≤-or-> (suc a) zero    = inj₂ tt
  ≤-or-> (suc a) (suc b) = ≤-or-> a b

  le-+ : ∀ a b → T (a <ℕ suc (a + b))
  le-+ zero    b = tt
  le-+ (suc a) b = le-+ a b

  le-+r : ∀ a b → T (b <ℕ suc (a + b))
  le-+r zero    b = <-self b
  le-+r (suc a) b = <-step b (suc (a + b)) (le-+r a b)

  -- a < b ≤ m gives m ∸ b < m ∸ a
  ∸-anti : ∀ m a b → T (a <ℕ b) → T (b <ℕ suc m) → T ((m ∸ b) <ℕ (m ∸ a))
  ∸-anti (suc m) zero    (suc b) _ q = ∸-lt m b
  ∸-anti (suc m) (suc a) (suc b) p q = ∸-anti m a b p q
  ∸-anti zero    zero    (suc b) _ ()
  ∸-anti zero    (suc a) (suc b) _ ()

------------------------------------------------------------------------
-- Lists

private
  Σ-nz : ∀ {A : Set} (xs : List A) (f : A → Nat) → NZ (Σl xs f) → Σ A (λ x → NZ (f x))
  Σ-nz []       f ()
  Σ-nz (x ∷ xs) f p with nz-+ (f x) (Σl xs f) p
  ... | inj₁ q = x , q
  ... | inj₂ q = Σ-nz xs f q

  anyb-elim : ∀ {A : Set} (xs : List A) (p : A → Bool) → T (anyb xs p) → Σ A (λ z → T (p z))
  anyb-elim []       p ()
  anyb-elim {A} (x ∷ xs) p q = go (p x) refl q
    where
      go : ∀ b → p x ≡ b → T (b ∨ anyb xs p) → Σ A (λ z → T (p z))
      go true  e _ = x , T-subst (sym e) tt
      go false e r = anyb-elim xs p r

  one≢zero : 1 ≡ 0 → ⊥
  one≢zero ()

  anyb-at : ∀ {A : Set} (E : Enum A) (p : A → Bool) z xs → T (p z) →
            (Σl xs (δ E z) ≡ 0 → ⊥) → T (anyb xs p)
  anyb-at E p z []       pz nz = ⊥-elim (nz refl)
  anyb-at E p z (x ∷ xs) pz nz = go (eqb E z x) refl
    where
      go : ∀ b → eqb E z x ≡ b → T (p x ∨ anyb xs p)
      go true  e with eqb-sound E {z} {x} (T-subst (sym e) tt)
      ... | refl = ∨-l (anyb xs p) pz
      go false e = ∨-r (p x) (anyb-at E p z xs pz
                     (λ w → nz (trans (cong (λ b → (if b then 1 else 0) + Σl xs (δ E z)) e) w)))

  anyb-intro : ∀ {A : Set} (E : Enum A) (p : A → Bool) z → T (p z) → T (anyb (els E) p)
  anyb-intro E p z pz = anyb-at E p z (els E) pz (λ w → one≢zero (trans (sym (count E z)) w))

  δ-nz : ∀ {A : Set} (E : Enum A) x y → NZ (δ E x y) → x ≡ y
  δ-nz E x y p = go (eqb E x y) refl p
    where
      go : ∀ b → eqb E x y ≡ b → NZ (if b then 1 else 0) → x ≡ y
      go true  e _ = eqb-sound E (T-subst (sym e) tt)
      go false e ()

------------------------------------------------------------------------
-- Faces through cell data

module FaceCh (B : FB) where
  open CD B using (CellData; down-ch)

  face-ch : ∀ {x} (C : CellData x) α q → T (q <ℕ suc (fdeg B x)) → ∀ y →
            LF.face B α q x y ≡ CellData.ch C α q y
  face-ch {x} C α q lq y =
    trans (down-ch C α (fdeg B x ∸ q) (∸-lt (fdeg B x) q) y)
          (cong (λ k → CellData.ch C α k y) (∸-∸ (fdeg B x) q lq))

  -- a nonzero entry of ch α p is a nonzero face entry
  face-nz : ∀ {x} (C : CellData x) α p y → NZ (CellData.ch C α p y) → NZ (LF.face B α p x y)
  face-nz {x} C α p y q with ≤-or-> p (fdeg B x)
  ... | inj₁ le = T-subst (cong NZb (sym (face-ch C α p le y))) q
  ... | inj₂ gt = ⊥-elim (zeroNZ (T-subst (cong NZb (CellData.above C α p y gt)) q))

open FaceCh

------------------------------------------------------------------------
-- Supports of the faces of a strongly loop-free basis

module Supp (B : FB) (HB : SS.Height B) where
  open SS B using (down; lt₁)
  open SS.Height HB
  private
    E  = enumC B
    cs = els E
    d  = fbd B

  -- y in ⟨a⟩⁺ after m steps: y = a or a is below y
  supp⁺ : ∀ m a y → NZ (down true m (δ E a) y) → (y ≡ a) ⊎ T (h a <ℕ h y)
  supp⁺ zero    a y p = inj₁ (sym (δ-nz E a y p))
  supp⁺ (suc m) a y p
    with Σ-nz cs (λ x → down true m (δ E a) x * d true x y)
              (∸-nzˡ (Σl cs (λ x → down true m (δ E a) x * d true x y))
                     (Σl cs (λ x → down true m (δ E a) x * d false x y)) p)
  ... | x , q with supp⁺ m a x (nz-*ˡ (down true m (δ E a) x) (d true x y) q)
  ...   | inj₁ e = inj₂ (T-subst (cong (λ z → h z <ℕ h y) e)
                          (up x y (∨-r (not (d false y x ==ℕ 0)) (nz-*ʳ (down true m (δ E a) x) (d true x y) q))))
  ...   | inj₂ r = inj₂ (<-trans (h a) (h x) (h y) r
                          (up x y (∨-r (not (d false y x ==ℕ 0)) (nz-*ʳ (down true m (δ E a) x) (d true x y) q))))

  -- y in ⟨c⟩⁻ after m steps: y = c or y is below c
  supp⁻ : ∀ m c y → NZ (down false m (δ E c) y) → (y ≡ c) ⊎ T (h y <ℕ h c)
  supp⁻ zero    c y p = inj₁ (sym (δ-nz E c y p))
  supp⁻ (suc m) c y p
    with Σ-nz cs (λ x → down false m (δ E c) x * d false x y)
              (∸-nzˡ (Σl cs (λ x → down false m (δ E c) x * d false x y))
                     (Σl cs (λ x → down false m (δ E c) x * d true x y)) p)
  ... | x , q with supp⁻ m c x (nz-*ˡ (down false m (δ E c) x) (d false x y) q)
  ...   | inj₁ e = inj₂ (T-subst (cong (λ z → h y <ℕ h z) e)
                          (up y x (∨-l (not (d true y x ==ℕ 0)) (nz-*ʳ (down false m (δ E c) x) (d false x y) q))))
  ...   | inj₂ r = inj₂ (<-trans (h y) (h x) (h c)
                          (up y x (∨-l (not (d true y x ==ℕ 0)) (nz-*ʳ (down false m (δ E c) x) (d false x y) q))) r)

------------------------------------------------------------------------
-- Strong times loop-free

module _ (a : AC) (K : Code) (o : AtomOK a) (os : AllOK K)
         (HA : SS.Height (fbA a)) (LK : LF.LoopFree (codeFB K)) where
  private
    BA = fbA a
    BK = codeFB K
    BT = codeFB (a ∷ K)
    EA = enumA a
    EK = enumEl K
    hA = SS.Height.h HA
    hK = LF.LoopFree.h LK

    CA : ∀ i → CD.CellData BA i
    CA i = CD.Atom.atomCD BA (AtomOK.degs o) (AtomOK.chain o) (AtomOK.unital o) i

    CK : ∀ x → CD.CellData BK x
    CK x = code-CD K os x

    CT : ∀ u → CD.CellData BT u
    CT u = code-CD (a ∷ K) (o ∷ᵒ os) u

    chA : Ix a → Bool → Nat → Ix a → Nat
    chA i = CD.CellData.ch (CA i)

    chK : El K → Bool → Nat → El K → Nat
    chK x = CD.CellData.ch (CK x)

    open Supp BA HA

    -- a bound for every h_q, q ≤ n
    maxq : Nat → El K → Nat
    maxq zero    x = hK zero x
    maxq (suc n) x = max (hK (suc n) x) (maxq n x)

    maxq-≥ : ∀ n q x → T (q <ℕ suc n) → T (hK q x <ℕ suc (maxq n x))
    maxq-≥ zero    zero    x _ = <-self (hK zero x)
    maxq-≥ zero    (suc q) x ()
    maxq-≥ (suc n) q       x lq with ≤-split q n lq
    ... | inj₁ refl = ≤-max-l (hK (suc n) x) (maxq n x)
    ... | inj₂ r    = ≤-max-r (hK (suc n) x) (maxq n x) (hK q x) (maxq-≥ n q x r)

    bnd : Nat → Nat
    bnd n = maxl (els EK) (maxq n)

    hK-≤ : ∀ n q x → T (q <ℕ suc n) → T (hK q x <ℕ suc (bnd n))
    hK-≤ n q x lq = ≤-trans (hK q x) (maxq n x) (bnd n) (maxq-≥ n q x lq) (maxE EK (maxq n) x)

    M : Nat → Nat
    M n = suc (bnd n)

    sE : Bool → Nat → Nat → El K → Nat
    sE true  n q x = hK q x
    sE false n q x = bnd n ∸ hK q x

    sB : Bool → Nat → Ix a → El K → Nat
    sB true  n i x = sE (even (degA a i)) n (n ∸ degA a i) x
    sB false n i x = 0

    s : Nat → El (a ∷ K) → Nat
    s n (i , x) = sB (degA a i <ℕ suc n) n i x

  H : Nat → El (a ∷ K) → Nat
  H n (i , x) = hA i * M n + s n (i , x)

  private
    sE-< : ∀ b n q x → T (q <ℕ suc n) → T (sE b n q x <ℕ M n)
    sE-< true  n q x lq = hK-≤ n q x lq
    sE-< false n q x lq = ∸-lt (bnd n) (hK q x)

    sB-< : ∀ b n i x → T (sB b n i x <ℕ M n)
    sB-< true  n i x = sE-< (even (degA a i)) n (n ∸ degA a i) x (∸-lt n (degA a i))
    sB-< false n i x = tt

    s-< : ∀ n u → T (s n u <ℕ M n)
    s-< n (i , x) = sB-< (degA a i <ℕ suc n) n i x

    lexA : ∀ n i x i′ x′ → T (hA i <ℕ hA i′) → T (H n (i , x) <ℕ H n (i′ , x′))
    lexA n i x i′ x′ r = <-lex (hA i) (hA i′) (M n) (s n (i , x)) (s n (i′ , x′)) r (s-< n (i , x))

    flip-ev : ∀ {P} → even P ≡ true → ∀ α → flip P α ≡ α
    flip-ev {P} e α = cong (λ b → if b then α else not α) e

    flip-od : ∀ {P} → even P ≡ false → ∀ α → flip P α ≡ not α
    flip-od {P} e α = cong (λ b → if b then α else not α) e

    -- same first factor: compare in K at level n − deg i
    sameA : ∀ n i x x′ j y → j ≡ i → T ((degA a j + deg K y) ==ℕ n) →
            T (n <ℕ degA a i + deg K x) → T (n <ℕ degA a i + deg K x′) →
            NZ (chK x (flip (degA a j) true) (deg K y) y) →
            NZ (chK x′ (flip (degA a j) false) (deg K y) y) →
            T (H n (i , x) <ℕ H n (i , x′))
    sameA n i x x′ j y refl e l₁ l₂ q⁺ q⁻ = kcase (even (degA a i)) refl
      where
        P  = degA a i
        dy = deg K y

        sum : P + dy ≡ n
        sum = ==-sound (P + dy) n e

        Pb : (P <ℕ suc n) ≡ true
        Pb = T-true (T-subst (cong (λ m → P <ℕ suc m) sum) (le-+ P dy))

        qd : n ∸ P ≡ dy
        qd = trans (cong (_∸ P) (sym sum)) (+∸ P dy)

        dn : T (dy <ℕ suc n)
        dn = T-subst (cong (λ m → dy <ℕ suc m) sum) (le-+r P dy)

        dQ : ∀ z → T (n <ℕ P + deg K z) → T (dy <ℕ deg K z)
        dQ z l = <-cancel P dy (deg K z) (T-subst (cong (λ m → m <ℕ P + deg K z) (sym sum)) l)

        fK : ∀ α z → NZ (chK z α dy y) → NZ (LF.face BK α dy z y)
        fK α z p = face-nz BK (CK z) α dy y p

        sV : ∀ b → even P ≡ b → ∀ z → s n (i , z) ≡ sE b n dy z
        sV b ev z = trans (cong (λ c → sB c n i z) Pb)
                          (trans (cong (λ c → sE c n (n ∸ P) z) ev) (cong (λ q → sE b n q z) qd))

        mk : ∀ z z′ → NZ (chK z true dy y) → NZ (chK z′ false dy y) →
             T (n <ℕ P + deg K z) → T (n <ℕ P + deg K z′) → T (LF.ltn BK dy z z′)
        mk z z′ p p′ l l′ =
          ∧-intro (dQ z l) (∧-intro (dQ z′ l′)
            (anyb-intro EK (λ w → not (LF.face BK true dy z w ==ℕ 0) ∧ not (LF.face BK false dy z′ w ==ℕ 0)) y
              (∧-intro (fK true z p) (fK false z′ p′))))

        kcase : ∀ b → even P ≡ b → T (H n (i , x) <ℕ H n (i , x′))
        kcase true ev =
          <-+l (hA i * M n) (s n (i , x)) (s n (i , x′))
            (T-subst (cong₂ _<ℕ_ (sym (sV true ev x)) (sym (sV true ev x′)))
              (LF.LoopFree.up LK dy x x′
                (mk x x′ (T-subst (cong (λ α → NZb (chK x α dy y)) (flip-ev {P} ev true)) q⁺)
                         (T-subst (cong (λ α → NZb (chK x′ α dy y)) (flip-ev {P} ev false)) q⁻) l₁ l₂)))
        kcase false ev =
          <-+l (hA i * M n) (s n (i , x)) (s n (i , x′))
            (T-subst (cong₂ _<ℕ_ (sym (sV false ev x)) (sym (sV false ev x′)))
              (∸-anti (bnd n) (hK dy x′) (hK dy x)
                (LF.LoopFree.up LK dy x′ x
                  (mk x′ x (T-subst (cong (λ α → NZb (chK x′ α dy y)) (flip-od {P} ev false)) q⁻)
                           (T-subst (cong (λ α → NZb (chK x α dy y)) (flip-od {P} ev true)) q⁺) l₂ l₁))
                (hK-≤ n dy x dn)))

    combine : ∀ n i x i′ x′ j y →
              T (n <ℕ degA a i + deg K x) → T (n <ℕ degA a i′ + deg K x′) →
              NZ (CD.CellData.ch (CT (i , x)) true n (j , y)) →
              NZ (CD.CellData.ch (CT (i′ , x′)) false n (j , y)) →
              T (H n (i , x) <ℕ H n (i′ , x′))
    combine n i x i′ x′ j y l₁ l₂ p⁺ p⁻
      with sel-nz ((degA a j + deg K y) ==ℕ n) (chA i true (degA a j) j * chK x (flip (degA a j) true) (deg K y) y) p⁺
         | sel-nz ((degA a j + deg K y) ==ℕ n) (chA i′ false (degA a j) j * chK x′ (flip (degA a j) false) (deg K y) y) p⁻
    ... | e , q⁺ | _ , q⁻
      with supp⁺ (degA a i ∸ degA a j) i j
                 (face-nz BA (CA i) true (degA a j) j
                   (nz-*ˡ (chA i true (degA a j) j) (chK x (flip (degA a j) true) (deg K y) y) q⁺))
         | supp⁻ (degA a i′ ∸ degA a j) i′ j
                 (face-nz BA (CA i′) false (degA a j) j
                   (nz-*ˡ (chA i′ false (degA a j) j) (chK x′ (flip (degA a j) false) (deg K y) y) q⁻))
    ... | inj₂ r | inj₂ r′ = lexA n i x i′ x′ (<-trans (hA i) (hA j) (hA i′) r r′)
    ... | inj₁ w | inj₂ r′ = lexA n i x i′ x′ (T-subst (cong (λ z → hA z <ℕ hA i′) w) r′)
    ... | inj₂ r | inj₁ w′ = lexA n i x i′ x′ (T-subst (cong (λ z → hA i <ℕ hA z) w′) r)
    ... | inj₁ w | inj₁ w′ =
      T-subst (cong (λ z → H n (i , x) <ℕ H n (z , x′)) ii′)
        (sameA n i x x′ j y w e l₁ (T-subst (cong (λ z → n <ℕ degA a z + deg K x′) (sym ii′)) l₂)
          (nz-*ʳ (chA i true (degA a j) j) (chK x (flip (degA a j) true) (deg K y) y) q⁺)
          (nz-*ʳ (chA i′ false (degA a j) j) (chK x′ (flip (degA a j) false) (deg K y) y) q⁻))
      where ii′ : i ≡ i′
            ii′ = trans (sym w) w′

    up : ∀ n u v → T (LF.ltn BT n u v) → T (H n u <ℕ H n v)
    up n (i , x) (i′ , x′) l
      with anyb-elim (els (enumEl (a ∷ K)))
             (λ w → not (LF.face BT true n (i , x) w ==ℕ 0) ∧ not (LF.face BT false n (i′ , x′) w ==ℕ 0))
             (∧-snd {n <ℕ deg (a ∷ K) (i′ , x′)} (∧-snd {n <ℕ deg (a ∷ K) (i , x)} l))
    ... | (j , y) , pm =
      combine n i x i′ x′ j y l₁ l₂
        (T-subst (cong NZb (face-ch BT (CT (i , x)) true n (<-step n (deg (a ∷ K) (i , x)) l₁) (j , y)))
          (∧-fst {not (LF.face BT true n (i , x) (j , y) ==ℕ 0)} pm))
        (T-subst (cong NZb (face-ch BT (CT (i′ , x′)) false n (<-step n (deg (a ∷ K) (i′ , x′)) l₂) (j , y)))
          (∧-snd {not (LF.face BT true n (i , x) (j , y) ==ℕ 0)} pm))
      where
        l₁ : T (n <ℕ deg (a ∷ K) (i , x))
        l₁ = ∧-fst l
        l₂ : T (n <ℕ deg (a ∷ K) (i′ , x′))
        l₂ = ∧-fst (∧-snd {n <ℕ deg (a ∷ K) (i , x)} l)

  tensorLF : LF.LoopFree BT
  tensorLF = record { h = H ; up = up }

------------------------------------------------------------------------
-- A loop-free atom times the unit code

module _ (a : AC) (o : AtomOK a) (LA : LF.LoopFree (fbA a)) where
  private
    BA = fbA a
    BT = codeFB (a ∷ [])
    EA = enumA a
    hA = LF.LoopFree.h LA

    CA : ∀ i → CD.CellData BA i
    CA i = CD.Atom.atomCD BA (AtomOK.degs o) (AtomOK.chain o) (AtomOK.unital o) i

    CT : ∀ u → CD.CellData BT u
    CT u = code-CD (a ∷ []) (o ∷ᵒ []ᵒ) u

    chA : Ix a → Bool → Nat → Ix a → Nat
    chA i = CD.CellData.ch (CA i)

    H1 : Nat → El (a ∷ []) → Nat
    H1 n (i , tt) = hA n i

    -- an entry of ⟨i⟩^α_{deg j} at degree n
    atN : ∀ α n i j → T ((degA a j + 0) ==ℕ n) → NZ (chA i α (degA a j) j) → NZ (LF.face BA α n i j)
    atN α n i j e p = face-nz BA (CA i) α n j
                        (T-subst (cong (λ k → NZb (chA i α k j)) (trans (sym (+-zero (degA a j))) (==-sound _ n e))) p)

    up1 : ∀ n u v → T (LF.ltn BT n u v) → T (H1 n u <ℕ H1 n v)
    up1 n (i , tt) (i′ , tt) l
      with anyb-elim (els (enumEl (a ∷ [])))
             (λ w → not (LF.face BT true n (i , tt) w ==ℕ 0) ∧ not (LF.face BT false n (i′ , tt) w ==ℕ 0))
             (∧-snd {n <ℕ deg (a ∷ []) (i′ , tt)} (∧-snd {n <ℕ deg (a ∷ []) (i , tt)} l))
    ... | (j , tt) , pm with
          sel-nz ((degA a j + 0) ==ℕ n) (chA i true (degA a j) j * 1)
            (T-subst (cong NZb (face-ch BT (CT (i , tt)) true n (<-step n (deg (a ∷ []) (i , tt)) l₁) (j , tt)))
              (∧-fst {not (LF.face BT true n (i , tt) (j , tt) ==ℕ 0)} pm))
        | sel-nz ((degA a j + 0) ==ℕ n) (chA i′ false (degA a j) j * 1)
            (T-subst (cong NZb (face-ch BT (CT (i′ , tt)) false n (<-step n (deg (a ∷ []) (i′ , tt)) l₂) (j , tt)))
              (∧-snd {not (LF.face BT true n (i , tt) (j , tt) ==ℕ 0)} pm))
      where
        l₁ : T (n <ℕ deg (a ∷ []) (i , tt))
        l₁ = ∧-fst l
        l₂ : T (n <ℕ deg (a ∷ []) (i′ , tt))
        l₂ = ∧-fst (∧-snd {n <ℕ deg (a ∷ []) (i , tt)} l)
    ... | e , q⁺ | _ , q⁻ =
      LF.LoopFree.up LA n i i′
        (∧-intro (T-subst (cong (n <ℕ_) (+-zero (degA a i))) (∧-fst l))
          (∧-intro (T-subst (cong (n <ℕ_) (+-zero (degA a i′))) (∧-fst (∧-snd {n <ℕ deg (a ∷ []) (i , tt)} l)))
            (anyb-intro EA (λ w → not (LF.face BA true n i w ==ℕ 0) ∧ not (LF.face BA false n i′ w ==ℕ 0)) j
              (∧-intro (atN true n i j e (nz-*ˡ (chA i true (degA a j) j) 1 q⁺))
                       (atN false n i′ j e (nz-*ˡ (chA i′ false (degA a j) j) 1 q⁻))))))

  unitLF : LF.LoopFree BT
  unitLF = record { h = H1 ; up = up1 }

------------------------------------------------------------------------
-- Every code with strong atoms except a loop-free last one

data AllSL : Code → Set where
  lastL : ∀ {a} → AtomOK a → LF.LoopFree (fbA a) → AllSL (a ∷ [])
  consL : ∀ {a K} → AtomOK a → SS.Height (fbA a) → AllSL K → AllSL (a ∷ K)

okSL : ∀ {K} → AllSL K → AllOK K
okSL (lastL o _)   = o ∷ᵒ []ᵒ
okSL (consL o _ s) = o ∷ᵒ okSL s

code-loopFree : ∀ K → AllSL K → LF.LoopFree (codeFB K)
code-loopFree []      ()
code-loopFree (a ∷ []) (lastL o L) = unitLF a o L
code-loopFree (a ∷ K) (consL o HA s) = tensorLF a K o (okSL s) HA (code-loopFree K s)
