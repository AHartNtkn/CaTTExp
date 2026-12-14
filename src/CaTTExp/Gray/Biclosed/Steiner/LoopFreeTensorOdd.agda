------------------------------------------------------------------------
-- A loop-free atom times a code with an odd-dual height is loop-free:
-- the order M ⊗ Dⁿ of spec §5.3.2 (ledger D3; the verified answer
-- loop-free-steiner-tensor-2026-12-14, Lemma 6.1 with odd duality).
--
-- For (i, x) in a ∷ K, a common element (j, y) of ⟨i ⊗ x⟩⁺_n and
-- ⟨i′ ⊗ x′⟩⁻_n has deg j + deg y = n, and its K-parts lie in the faces
-- ⟨x⟩^{flip (deg j) +}_{deg y} and ⟨x′⟩^{flip (deg j) −}_{deg y}.  Since
-- flip (deg j) β = flip (deg y + 1) (flip (n + 1) β), the sign is
-- flip (deg y + 1) γ with γ = flip (n + 1) + fixed by n, which is the
-- sign of the odd dual's faces.  So an `OddHeight` on K (a height
-- increasing along the odd dual's face supports) compares x and x′ in
-- a direction fixed by n, or gives x = x′ = y; in the second case the
-- a-parts meet at level n − deg x, where the loop-free height of a
-- applies.  Height:
--   Hₙ (i, x) = h′ₙ x · Mₙ + [deg x ≤ n] h^a_{n − deg x} i,
--   h′ₙ = h if γ = +, b ∸ h if γ = −.
-- `oddLF` is the theorem.  `unitOdd` moves an OddHeight on an atom to
-- the atom times the unit code.  `LoopFreeOddExamples.oddGlobe` gives
-- an OddHeight on every globe, hence M ⊗ Dⁿ loop-free for every n and
-- M = the 8-cell K of `LoopFree` (`KD-loopFree`).
-- No postulates.
------------------------------------------------------------------------
open import CaTTExp.Prelude using (Nat)
open import CaTTExp.Gray.Biclosed.Steiner.Codes using (FB)

module CaTTExp.Gray.Biclosed.Steiner.LoopFreeTensorOdd (nmFB : Nat → FB) where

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
open import CaTTExp.Gray.Biclosed.Steiner.LoopFreeTensor nmFB using (NZ; module FaceCh)
open Codes nmFB
open FaceCh

------------------------------------------------------------------------
-- Arithmetic and Booleans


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
-- flip arithmetic

private
  even-suc : ∀ d → even (suc d) ≡ not (even d)
  even-suc zero          = refl
  even-suc (suc zero)    = refl
  even-suc (suc (suc d)) = even-suc d

  flip-suc : ∀ d α → flip (suc d) α ≡ not (flip d α)
  flip-suc d α rewrite even-suc d = go (even d) α
    where go : ∀ b α → (if not b then α else not α) ≡ not (if b then α else not α)
          go true  true  = refl
          go true  false = refl
          go false true  = refl
          go false false = refl

  flip-+ : ∀ a b α → flip (a + b) α ≡ flip a (flip b α)
  flip-+ zero    b α = refl
  flip-+ (suc a) b α = trans (flip-suc (a + b) α)
                      (trans (cong not (flip-+ a b α)) (sym (flip-suc a (flip b α))))

  flip-not : ∀ d α → flip d (not α) ≡ not (flip d α)
  flip-not d α = go (even d) α
    where go : ∀ b α → (if b then not α else not (not α)) ≡ not (if b then α else not α)
          go true  α     = refl
          go false true  = refl
          go false false = refl

  flip-invol : ∀ d α → flip d (flip d α) ≡ α
  flip-invol d α = go (even d) α
    where go : ∀ b α → (if b then (if b then α else not α) else not (if b then α else not α)) ≡ α
          go true  α     = refl
          go false true  = refl
          go false false = refl

  flip-comm : ∀ a b α → flip a (flip b α) ≡ flip b (flip a α)
  flip-comm a b α = go (even a) (even b) α
    where go : ∀ p q α → (if p then (if q then α else not α) else not (if q then α else not α)) ≡
                         (if q then (if p then α else not α) else not (if p then α else not α))
          go true  true  α     = refl
          go true  false α     = refl
          go false true  α     = refl
          go false false true  = refl
          go false false false = refl

  notnot : ∀ α → not (not α) ≡ α
  notnot true  = refl
  notnot false = refl

  -- the sign of the K-face, read through the odd dual
  flip-odd : ∀ dj dy n β → dj + dy ≡ n → flip dj β ≡ flip (suc dy) (flip (suc n) β)
  flip-odd dj dy n β e = sym
    (trans (flip-suc dy (flip (suc n) β))
    (trans (cong (λ z → not (flip dy z)) (flip-suc n β))
    (trans (cong not (flip-not dy (flip n β)))
    (trans (notnot (flip dy (flip n β)))
    (trans (cong (λ m → flip dy (flip m β)) (sym e))
    (trans (cong (flip dy) (flip-+ dj dy β))
    (trans (flip-comm dy dj (flip dy β))
           (cong (flip dj) (flip-invol dy β)))))))))

  <-cancelʳ : ∀ a b c → T (a + c <ℕ b + c) → T (a <ℕ b)
  <-cancelʳ a b c p = <-cancel c a b (T-subst (cong₂ _<ℕ_ (+-comm a c) (+-comm b c)) p)

------------------------------------------------------------------------
-- An odd-dual height

module _ (B : FB) where
  record OddHeight : Set where
    field
      h    : Cell B → Nat
      sup⁺ : ∀ q x y → NZ (LF.face B (flip (suc q) true) q x y) → (y ≡ x) ⊎ T (h x <ℕ h y)
      sup⁻ : ∀ q x y → NZ (LF.face B (flip (suc q) false) q x y) → (y ≡ x) ⊎ T (h y <ℕ h x)

------------------------------------------------------------------------
-- Loop-free times odd-height

module _ (a : AC) (K : Code) (o : AtomOK a) (os : AllOK K)
         (LA : LF.LoopFree (fbA a)) (OK : OddHeight (codeFB K)) where
  private
    BA = fbA a
    BK = codeFB K
    BT = codeFB (a ∷ K)
    EA = enumA a
    EK = enumEl K
    hA = LF.LoopFree.h LA
    hK = OddHeight.h OK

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

    -- a bound for every level height of a up to n
    maxq : Nat → Ix a → Nat
    maxq zero    i = hA zero i
    maxq (suc n) i = max (hA (suc n) i) (maxq n i)

    maxq-≥ : ∀ n q i → T (q <ℕ suc n) → T (hA q i <ℕ suc (maxq n i))
    maxq-≥ zero    zero    i _ = <-self (hA zero i)
    maxq-≥ zero    (suc q) i ()
    maxq-≥ (suc n) q       i lq with ≤-split q n lq
    ... | inj₁ refl = ≤-max-l (hA (suc n) i) (maxq n i)
    ... | inj₂ r    = ≤-max-r (hA (suc n) i) (maxq n i) (hA q i) (maxq-≥ n q i r)

    bnd : Nat → Nat
    bnd n = maxl (els EA) (maxq n)

    hA-≤ : ∀ n q i → T (q <ℕ suc n) → T (hA q i <ℕ suc (bnd n))
    hA-≤ n q i lq = ≤-trans (hA q i) (maxq n i) (bnd n) (maxq-≥ n q i lq) (maxE EA (maxq n) i)

    M : Nat → Nat
    M n = suc (bnd n)

    bK : Nat
    bK = maxl (els EK) hK

    γ : Nat → Bool
    γ n = flip (suc n) true

    hB : Bool → El K → Nat
    hB true  x = hK x
    hB false x = bK ∸ hK x

    sB : Bool → Nat → Ix a → El K → Nat
    sB true  n i x = hA (n ∸ deg K x) i
    sB false n i x = 0

    s : Nat → El (a ∷ K) → Nat
    s n (i , x) = sB (deg K x <ℕ suc n) n i x

  H : Nat → El (a ∷ K) → Nat
  H n (i , x) = hB (γ n) x * M n + s n (i , x)

  private
    s-< : ∀ n u → T (s n u <ℕ M n)
    s-< n (i , x) = go (deg K x <ℕ suc n)
      where go : ∀ b → T (sB b n i x <ℕ M n)
            go true  = hA-≤ n (n ∸ deg K x) i (∸-lt n (deg K x))
            go false = tt

    -- x below x′ in the n-direction
    lexK : ∀ n i x i′ x′ → T (hB (γ n) x <ℕ hB (γ n) x′) → T (H n (i , x) <ℕ H n (i′ , x′))
    lexK n i x i′ x′ r = <-lex (hB (γ n) x) (hB (γ n) x′) (M n) (s n (i , x)) (s n (i′ , x′)) r (s-< n (i , x))

    up⁺ : ∀ n x x′ → T (hK x <ℕ hK x′) → γ n ≡ true → T (hB (γ n) x <ℕ hB (γ n) x′)
    up⁺ n x x′ r e = T-subst (cong (λ b → hB b x <ℕ hB b x′) (sym e)) r

    up⁻ : ∀ n x x′ → T (hK x′ <ℕ hK x) → γ n ≡ false → T (hB (γ n) x <ℕ hB (γ n) x′)
    up⁻ n x x′ r e = T-subst (cong (λ b → hB b x <ℕ hB b x′) (sym e))
                       (∸-anti bK (hK x′) (hK x) r (maxE EK hK x))

    -- same second factor: compare in a at level n − deg x
    sameK : ∀ n i i′ x j → T ((degA a j + deg K x) ==ℕ n) →
            T (n <ℕ degA a i + deg K x) → T (n <ℕ degA a i′ + deg K x) →
            NZ (chA i true (degA a j) j) → NZ (chA i′ false (degA a j) j) →
            T (H n (i , x) <ℕ H n (i′ , x))
    sameK n i i′ x j e l₁ l₂ p⁺ p⁻ =
      <-+l (hB (γ n) x * M n) (s n (i , x)) (s n (i′ , x))
        (T-subst (cong₂ _<ℕ_ (sym (sV i)) (sym (sV i′)))
          (LF.LoopFree.up LA dj i i′
            (∧-intro (<-cancelʳ dj (degA a i) dx (T-subst (cong (λ m → m <ℕ degA a i + dx) (sym sum)) l₁))
              (∧-intro (<-cancelʳ dj (degA a i′) dx (T-subst (cong (λ m → m <ℕ degA a i′ + dx) (sym sum)) l₂))
                (anyb-intro EA (λ w → not (LF.face BA true dj i w ==ℕ 0) ∧ not (LF.face BA false dj i′ w ==ℕ 0)) j
                  (∧-intro (face-nz BA (CA i) true dj j p⁺) (face-nz BA (CA i′) false dj j p⁻)))))))
      where
        dj = degA a j
        dx = deg K x
        sum : dj + dx ≡ n
        sum = ==-sound (dj + dx) n e
        xb : (dx <ℕ suc n) ≡ true
        xb = T-true (T-subst (cong (λ m → dx <ℕ suc m) sum) (le-+r dj dx))
        qd : n ∸ dx ≡ dj
        qd = trans (cong (_∸ dx) (trans (sym sum) (+-comm dj dx))) (+∸ dx dj)
        sV : ∀ z → s n (z , x) ≡ hA dj z
        sV z = trans (cong (λ c → sB c n z x) xb) (cong (λ q → hA q z) qd)

    combine : ∀ n i x i′ x′ j y →
              T (n <ℕ degA a i + deg K x) → T (n <ℕ degA a i′ + deg K x′) →
              NZ (CD.CellData.ch (CT (i , x)) true n (j , y)) →
              NZ (CD.CellData.ch (CT (i′ , x′)) false n (j , y)) →
              T (H n (i , x) <ℕ H n (i′ , x′))
    combine n i x i′ x′ j y l₁ l₂ p⁺ p⁻
      with sel-nz ((degA a j + deg K y) ==ℕ n) (chA i true (degA a j) j * chK x (flip (degA a j) true) (deg K y) y) p⁺
         | sel-nz ((degA a j + deg K y) ==ℕ n) (chA i′ false (degA a j) j * chK x′ (flip (degA a j) false) (deg K y) y) p⁻
    ... | e , q⁺ | _ , q⁻ = go (γ n) refl
      where
        dj = degA a j
        dy = deg K y
        sum : dj + dy ≡ n
        sum = ==-sound (dj + dy) n e
        a⁺ = nz-*ˡ (chA i true dj j) (chK x (flip dj true) dy y) q⁺
        a⁻ = nz-*ˡ (chA i′ false dj j) (chK x′ (flip dj false) dy y) q⁻
        k⁺ : NZ (LF.face BK (flip (suc dy) (γ n)) dy x y)
        k⁺ = T-subst (cong (λ β → NZb (LF.face BK β dy x y)) (flip-odd dj dy n true sum))
               (face-nz BK (CK x) (flip dj true) dy y (nz-*ʳ (chA i true dj j) (chK x (flip dj true) dy y) q⁺))
        k⁻ : NZ (LF.face BK (flip (suc dy) (not (γ n))) dy x′ y)
        k⁻ = T-subst (cong (λ β → NZb (LF.face BK β dy x′ y))
                      (trans (flip-odd dj dy n false sum) (cong (flip (suc dy)) (flip-not (suc n) true))))
               (face-nz BK (CK x′) (flip dj false) dy y (nz-*ʳ (chA i′ false dj j) (chK x′ (flip dj false) dy y) q⁻))
        -- equal second factors: x = y = x′
        eqc : y ≡ x → y ≡ x′ → T (H n (i , x) <ℕ H n (i′ , x′))
        eqc refl refl = sameK n i i′ y j e l₁ l₂ a⁺ a⁻
        go : ∀ b → γ n ≡ b → T (H n (i , x) <ℕ H n (i′ , x′))
        go true g with OddHeight.sup⁺ OK dy x y (T-subst (cong (λ c → NZb (LF.face BK (flip (suc dy) c) dy x y)) g) k⁺)
                     | OddHeight.sup⁻ OK dy x′ y (T-subst (cong (λ c → NZb (LF.face BK (flip (suc dy) (not c)) dy x′ y)) g) k⁻)
        ... | inj₁ w | inj₁ w′ = eqc w w′
        ... | inj₁ w | inj₂ r′ = lexK n i x i′ x′ (up⁺ n x x′ (T-subst (cong (λ z → hK z <ℕ hK x′) w) r′) g)
        ... | inj₂ r | inj₁ w′ = lexK n i x i′ x′ (up⁺ n x x′ (T-subst (cong (λ z → hK x <ℕ hK z) w′) r) g)
        ... | inj₂ r | inj₂ r′ = lexK n i x i′ x′ (up⁺ n x x′ (<-trans (hK x) (hK y) (hK x′) r r′) g)
        go false g with OddHeight.sup⁻ OK dy x y (T-subst (cong (λ c → NZb (LF.face BK (flip (suc dy) c) dy x y)) g) k⁺)
                      | OddHeight.sup⁺ OK dy x′ y (T-subst (cong (λ c → NZb (LF.face BK (flip (suc dy) (not c)) dy x′ y)) g) k⁻)
        ... | inj₁ w | inj₁ w′ = eqc w w′
        ... | inj₁ w | inj₂ r′ = lexK n i x i′ x′ (up⁻ n x x′ (T-subst (cong (λ z → hK x′ <ℕ hK z) w) r′) g)
        ... | inj₂ r | inj₁ w′ = lexK n i x i′ x′ (up⁻ n x x′ (T-subst (cong (λ z → hK z <ℕ hK x) w′) r) g)
        ... | inj₂ r | inj₂ r′ = lexK n i x i′ x′ (up⁻ n x x′ (<-trans (hK x′) (hK y) (hK x) r′ r) g)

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

  oddLF : LF.LoopFree BT
  oddLF = record { h = H ; up = up }

------------------------------------------------------------------------
-- An OddHeight on an atom gives one on the atom times the unit code

module _ (a : AC) (o : AtomOK a) (OA : OddHeight (fbA a)) where
  private
    BA = fbA a
    BT = codeFB (a ∷ [])
    EA = enumA a
    hA′ = OddHeight.h OA

    CA : ∀ i → CD.CellData BA i
    CA i = CD.Atom.atomCD BA (AtomOK.degs o) (AtomOK.chain o) (AtomOK.unital o) i

    CT : ∀ u → CD.CellData BT u
    CT u = code-CD (a ∷ []) (o ∷ᵒ []ᵒ) u

    hT : El (a ∷ []) → Nat
    hT (i , tt) = hA′ i

    ∸-zero : ∀ p q → T (p <ℕ suc q) → p ∸ q ≡ 0
    ∸-zero zero    zero    _ = refl
    ∸-zero zero    (suc q) _ = refl
    ∸-zero (suc p) zero    ()
    ∸-zero (suc p) (suc q) l = ∸-zero p q l

    -- a common cell of a unit-code face is one of the atom's face
    toA : ∀ β q i j → NZ (LF.face BT β q (i , tt) (j , tt)) → (j ≡ i) ⊎ NZ (LF.face BA β q i j)
    toA β q i j nz with ≤-or-> q (deg (a ∷ []) (i , tt))
    ... | inj₁ lq with sel-nz ((degA a j + 0) ==ℕ q) (CD.CellData.ch (CA i) β (degA a j) j * 1)
                      (T-subst (cong NZb (face-ch BT (CT (i , tt)) β q lq (j , tt))) nz)
    ...   | e , p = inj₂ (face-nz BA (CA i) β q j
                       (T-subst (cong (λ k → NZb (CD.CellData.ch (CA i) β k j))
                                      (trans (sym (+-zero (degA a j))) (==-sound _ q e)))
                                (nz-*ˡ (CD.CellData.ch (CA i) β (degA a j) j) 1 p)))
    toA β q i j nz | inj₂ gq =
      inj₁ (cong fst (sym (δ-nz (enumEl (a ∷ [])) (i , tt) (j , tt)
        (T-subst (cong (λ k → NZb (SS.down BT β k (δ (enumEl (a ∷ [])) (i , tt)) (j , tt)))
                       (∸-zero (deg (a ∷ []) (i , tt)) q (<-step (deg (a ∷ []) (i , tt)) q gq)))
                 nz))))

    supT : ∀ β (sup : ∀ q x y → NZ (LF.face BA (flip (suc q) β) q x y) → (y ≡ x) ⊎ T (if β then (hA′ x <ℕ hA′ y) else (hA′ y <ℕ hA′ x)))
           q u v → NZ (LF.face BT (flip (suc q) β) q u v) → (v ≡ u) ⊎ T (if β then (hT u <ℕ hT v) else (hT v <ℕ hT u))
    supT β sup q (i , tt) (j , tt) nz with toA (flip (suc q) β) q i j nz
    ... | inj₁ e = inj₁ (cong (_, tt) e)
    ... | inj₂ p with sup q i j p
    ...   | inj₁ e = inj₁ (cong (_, tt) e)
    ...   | inj₂ c = inj₂ c

  unitOdd : OddHeight BT
  unitOdd = record { h = hT ; sup⁺ = supT true (OddHeight.sup⁺ OA) ; sup⁻ = supT false (OddHeight.sup⁻ OA) }
