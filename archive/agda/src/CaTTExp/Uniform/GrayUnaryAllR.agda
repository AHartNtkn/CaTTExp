------------------------------------------------------------------------
-- The right family (SigP.varOp true) in the Gray reading, in every
-- degree, at every cut including cut 0: the mirror of GrayUnaryAll's
-- left family, using its face lemmas, Par, Bounded and OpFace.
-- Results: VarR.varR-src / varR-tgt / -src-sub / -tgt-sub for
-- SigP.varOp true k n, every k ≥ 0 and every n.
------------------------------------------------------------------------
module CaTTExp.Uniform.GrayUnaryAllR where

open import CaTTExp.Prelude
open import Agda.Builtin.String using (String)
open import CaTTExp.Join.Quiver using (_⊎_; inj₁; inj₂)
open import CaTTExp.Uniform.ListKit
open import CaTTExp.Uniform.SuppAlg
open import CaTTExp.Uniform.SigP
open import CaTTExp.Uniform.GrayTab
open import CaTTExp.Uniform.FreeChain using (lt-ne; gt-nlt; gt-ne; <-irr; ==-refl; T→≡; <-trans′)
open import CaTTExp.Uniform.GrayUnary using (FaceOf; face-first; module GEv)
open import CaTTExp.Uniform.GrayUnaryAll
open FaceOf
open Par
open Bounded

private
  lt-suc : ∀ n → T (n <ℕ suc n)
  lt-suc zero    = tt
  lt-suc (suc n) = lt-suc n

  ifT : ∀ {A : Set} {b} {x y : A} → b ≡ true → (if b then x else y) ≡ x
  ifT refl = refl
  ifF : ∀ {A : Set} {b} {x y : A} → b ≡ false → (if b then x else y) ≡ y
  ifF refl = refl

  ≡⇒≈T : ∀ {O K} {A B : Tab O K} → A ≡ B → A ≈T B
  ≡⇒≈T refl = ≈T-refl

  +-zeroR : ∀ a → a + 0 ≡ a
  +-zeroR zero    = refl
  +-zeroR (suc a) = cong suc (+-zeroR a)

  +-sucR : ∀ a b → a + suc b ≡ suc (a + b)
  +-sucR zero    b = refl
  +-sucR (suc a) b = cong suc (+-sucR a b)

  lt-suc-cases : ∀ i d → T (i <ℕ suc d) → T (i <ℕ d) ⊎ (i ≡ d)
  lt-suc-cases zero    zero    _ = inj₂ refl
  lt-suc-cases zero    (suc d) _ = inj₁ tt
  lt-suc-cases (suc i) (suc d) p with lt-suc-cases i d p
  ... | inj₁ q = inj₁ q
  ... | inj₂ e = inj₂ (cong suc e)

  le-lt : ∀ a b c → T (a <ℕ suc b) → T (b <ℕ c) → T (a <ℕ c)
  le-lt zero    b       (suc c) _ _ = tt
  le-lt (suc a) (suc b) (suc c) p q = le-lt a b c p q

  ≈T-lo : ∀ {O K} {X Y : Tab O K} → X ≈T Y → lo X ≡ lo Y
  ≈T-lo h = fst (snd h)
  ≈T-hi : ∀ {O K} {X Y : Tab O K} → X ≈T Y → hi X ≡ hi Y
  ≈T-hi h = fst (snd (snd h))
  ≈T-s : ∀ {O K} {X Y : Tab O K} → X ≈T Y → ∀ l → s X l ≈S s Y l
  ≈T-s h = fst (snd (snd (snd h)))
  ≈T-t : ∀ {O K} {X Y : Tab O K} → X ≈T Y → ∀ l → t X l ≈S t Y l
  ≈T-t h = fst (snd (snd (snd (snd h))))
  ≈T-top : ∀ {O K} {X Y : Tab O K} → X ≈T Y → top X ≈S top Y
  ≈T-top h = snd (snd (snd (snd (snd h))))

  ==-sound : ∀ a b → (a ==ℕ b) ≡ true → a ≡ b
  ==-sound zero    zero    _ = refl
  ==-sound (suc a) (suc b) e = cong suc (==-sound a b e)

  lt-suc-ne : ∀ a b → T (a <ℕ suc b) → (a ==ℕ b) ≡ false → T (a <ℕ b)
  lt-suc-ne zero    zero    _ ()
  lt-suc-ne zero    (suc b) _ _ = tt
  lt-suc-ne (suc a) (suc b) p e = lt-suc-ne a b p e

  ≡true→T : ∀ {b} → b ≡ true → T b
  ≡true→T refl = tt

  inR-pred : ∀ l d → inR l (suc d) ≡ true → (l ==ℕ d) ≡ false → inR l d ≡ true
  inR-pred (suc l) d e q = T→≡ (lt-suc-ne (suc l) d (≡true→T e) q)

  par-≡ : ∀ {O K} {A A′ B B′ : Tab O K} → A ≡ A′ → B ≡ B′ → Par A B → Par A′ B′
  par-≡ refl refl p = p

  par-sym : ∀ {O K} {A B : Tab O K} → Par A B → Par B A
  par-sym p = record { p-lo = sym (p-lo p) ; p-hi = sym (p-hi p) ; p-s = λ l → ≈S-sym (p-s p l) ; p-t = λ l → ≈S-sym (p-t p l) }

  bd-≡ : ∀ {O K} {D D′} {A A′ : Tab O K} → D ≡ D′ → A ≡ A′ → Bounded D A → Bounded D′ A′
  bd-≡ refl refl b = b

------------------------------------------------------------------------
-- The right family's stage tables: the fixed cell (table W) is on the
-- source side; HR s W F is the stage-s head on W, F.

module ClosedR {O K : Set} (k : Nat) where
  K1 K2 : Nat
  K1 = suc k
  K2 = suc K1

  dn : Nat → Nat
  dn s = tagBase (hTR k s)

  dn-eq : ∀ s → dn s ≡ suc (suc (k + s))
  dn-eq zero    = cong (λ e → suc (suc e)) (sym (+-zeroR k))
  dn-eq (suc s) = refl

  dn-suc : ∀ s → dn (suc s) ≡ suc (dn s)
  dn-suc s = trans (cong (λ e → suc (suc e)) (+-sucR k s)) (cong suc (sym (dn-eq s)))

  dn-pos : ∀ s → T (0 <ℕ dn s)
  dn-pos zero    = tt
  dn-pos (suc s) = tt

  mutual
    LT TT : Nat → Nat → Tab O K → Tab O K → Tab O K
    LT zero    D Z W = pasteT D K2 (lftT K1 D (FT false K1 W) Z) (rgtT K1 K2 W (FT true K1 Z))
    LT (suc s) D Z W = pasteT D (suc (dn s)) (LT s D Z W) (HR s W (FT true (dn s) Z))
    TT zero    D Z W = pasteT K2 D (rgtT K1 K2 W (FT false K1 Z)) (lftT K1 D (FT true K1 W) Z)
    TT (suc s) D Z W = pasteT (suc (dn s)) D (HR s W (FT false (dn s) Z)) (TT s D Z W)

    HR : Nat → Tab O K → Tab O K → Tab O K
    HR s W F = apply (opSh (hTR k s)) (in4 (LT s (dn s) F W) (TT s (dn s) F W) W F)

  mutual
    LT-cong : ∀ s D {Z Z′ : Tab O K} (W : Tab O K) → Z ≈T Z′ → LT s D Z W ≈T LT s D Z′ W
    LT-cong zero    D W h = pasteT-cong D K2 (apply-cong (lftSh K1 D) (in2-cong ≈T-refl h))
                                             (apply-cong (rgtSh K1 K2) (in2-cong ≈T-refl (ft-cong true K1 h)))
    LT-cong (suc s) D W h = pasteT-cong D (suc (dn s)) (LT-cong s D W h) (HR-cong s W (ft-cong true (dn s) h))

    TT-cong : ∀ s D {Z Z′ : Tab O K} (W : Tab O K) → Z ≈T Z′ → TT s D Z W ≈T TT s D Z′ W
    TT-cong zero    D W h = pasteT-cong K2 D (apply-cong (rgtSh K1 K2) (in2-cong ≈T-refl (ft-cong false K1 h)))
                                             (apply-cong (lftSh K1 D) (in2-cong ≈T-refl h))
    TT-cong (suc s) D W h = pasteT-cong (suc (dn s)) D (HR-cong s W (ft-cong false (dn s) h)) (TT-cong s D W h)

    HR-cong : ∀ s (W : Tab O K) {F F′ : Tab O K} → F ≈T F′ → HR s W F ≈T HR s W F′
    HR-cong s W h = apply-cong (opSh (hTR k s)) (in4-cong (LT-cong s (dn s) W h) (TT-cong s (dn s) W h) ≈T-refl h)

  fft : ∀ b′ a b j {Z Zj : Tab O K} → T (0 <ℕ a) → T (a <ℕ j) → FaceOf b j Z Zj → FT b′ a Zj ≈T FT b′ a Z
  fft b′ a b j a0 aj fZ = face-uniq (face-trans a0 aj (ft-face b′ a _ a0) fZ) (ft-face b′ a _ a0)

  private
    sbF : ∀ {b j} {X X′ A : Tab O K} → X ≡ X′ → FaceOf b j X A → FaceOf b j X′ A
    sbF refl f = f
    sd : ∀ d → T (d <ℕ suc (suc d))
    sd d = <-trans′ d (suc d) (suc (suc d)) (lt-suc d) (lt-suc (suc d))
    sj : ∀ d j → T (suc d <ℕ j) → T (d <ℕ suc j)
    sj d j lt = <-trans′ d (suc d) (suc j) (lt-suc d) (<-trans′ (suc d) j (suc j) lt (lt-suc j))

  mutual
    FN-L : ∀ s D j b (Z W A Zj : Tab O K) → T (dn s <ℕ suc j) → T (j <ℕ D) →
           FaceOf b j (LT s D Z W) A → FaceOf b j Z Zj → A ≈T LT s j Zj W
    FN-L zero D j b Z W A Zj sj′ jD fA fZ with lt-suc-cases K2 j sj′
    ... | inj₂ refl =
      ≈T-trans (F-rgt-eq b K2 D _ _ A (FT b K2 P0) tt jD (sbF (pasteT-gt D K2 _ _ jD) fA) (ft-face b K2 P0 tt))
        (≈T-trans (apply-cong (compSh K2) (in2-cong (F-lft-gt b K1 K2 D (FT false K1 W) Z (FT b K2 P0) Zj tt (lt-suc K1) jD (ft-face b K2 P0 tt) fZ)
                    (apply-cong (rgtSh K1 K2) (in2-cong ≈T-refl (≈T-sym (fft true K1 b K2 tt (lt-suc K1) fZ))))))
          (≡⇒≈T (sym (pasteT-eq K2 _ _))))
      where P0 = lftT K1 D (FT false K1 W) Z
    ... | inj₁ lt =
      ≈T-trans (F-rgt-gt b K2 j D _ _ A (FT b j P0) tt lt jD (sbF (pasteT-gt D K2 _ _ (<-trans′ K2 j D lt jD)) fA) (ft-face b j P0 j0))
        (≈T-trans (apply-cong (rgtSh K2 j) (in2-cong (F-lft-gt b K1 j D (FT false K1 W) Z (FT b j P0) Zj tt K1j jD (ft-face b j P0 j0) fZ)
                    (apply-cong (rgtSh K1 K2) (in2-cong ≈T-refl (≈T-sym (fft true K1 b j tt K1j fZ))))))
          (≡⇒≈T (sym (pasteT-gt j K2 _ _ lt))))
      where P0 = lftT K1 D (FT false K1 W) Z
            K1j = <-trans′ K1 K2 j (lt-suc K1) lt
            j0 = <-trans′ 0 K2 j tt lt
    FN-L (suc s) D j b Z W A Zj sj′ jD fA fZ with lt-suc-cases (suc d) j (subst (λ e → T (e <ℕ suc j)) (dn-suc s) sj′)
      where d = dn s
    ... | inj₂ refl =
      ≈T-trans (F-rgt-eq b (suc d) D _ _ A (FT b (suc d) L0) tt jD (sbF (pasteT-gt D (suc d) _ _ jD) fA) (ft-face b (suc d) L0 tt))
        (≈T-trans (apply-cong (compSh (suc d)) (in2-cong (FN-L s D (suc d) b Z W (FT b (suc d) L0) Zj (sd d) jD (ft-face b (suc d) L0 tt) fZ)
                    (HR-cong s W (≈T-sym (fft true d b (suc d) (dn-pos s) (lt-suc d) fZ)))))
          (≡⇒≈T (sym (pasteT-eq (suc d) _ _))))
      where d = dn s
            L0 = LT s D Z W
    ... | inj₁ lt =
      ≈T-trans (F-rgt-gt b (suc d) j D _ _ A (FT b j L0) tt lt jD (sbF (pasteT-gt D (suc d) _ _ (<-trans′ (suc d) j D lt jD)) fA) (ft-face b j L0 j0))
        (≈T-trans (apply-cong (rgtSh (suc d) j) (in2-cong (FN-L s D j b Z W (FT b j L0) Zj (sj d j lt) jD (ft-face b j L0 j0) fZ)
                    (HR-cong s W (≈T-sym (fft true d b j (dn-pos s) dj fZ)))))
          (≡⇒≈T (sym (pasteT-gt j (suc d) _ _ lt))))
      where d = dn s
            L0 = LT s D Z W
            dj = <-trans′ d (suc d) j (lt-suc d) lt
            j0 = <-trans′ 0 (suc d) j tt lt

    FN-T : ∀ s D j b (Z W A Zj : Tab O K) → T (dn s <ℕ suc j) → T (j <ℕ D) →
           FaceOf b j (TT s D Z W) A → FaceOf b j Z Zj → A ≈T TT s j Zj W
    FN-T zero D j b Z W A Zj sj′ jD fA fZ with lt-suc-cases K2 j sj′
    ... | inj₂ refl =
      ≈T-trans (F-lft-eq b K2 D _ _ A (FT b K2 Q0) tt jD (sbF (pasteT-lt K2 D _ _ jD) fA) (ft-face b K2 Q0 tt))
        (≈T-trans (apply-cong (compSh K2) (in2-cong (apply-cong (rgtSh K1 K2) (in2-cong ≈T-refl (≈T-sym (fft false K1 b K2 tt (lt-suc K1) fZ))))
                    (F-lft-gt b K1 K2 D (FT true K1 W) Z (FT b K2 Q0) Zj tt (lt-suc K1) jD (ft-face b K2 Q0 tt) fZ)))
          (≡⇒≈T (sym (pasteT-eq K2 _ _))))
      where Q0 = lftT K1 D (FT true K1 W) Z
    ... | inj₁ lt =
      ≈T-trans (F-lft-gt b K2 j D _ _ A (FT b j Q0) tt lt jD (sbF (pasteT-lt K2 D _ _ (<-trans′ K2 j D lt jD)) fA) (ft-face b j Q0 j0))
        (≈T-trans (apply-cong (lftSh K2 j) (in2-cong (apply-cong (rgtSh K1 K2) (in2-cong ≈T-refl (≈T-sym (fft false K1 b j tt K1j fZ))))
                    (F-lft-gt b K1 j D (FT true K1 W) Z (FT b j Q0) Zj tt K1j jD (ft-face b j Q0 j0) fZ)))
          (≡⇒≈T (sym (pasteT-lt K2 j _ _ lt))))
      where Q0 = lftT K1 D (FT true K1 W) Z
            K1j = <-trans′ K1 K2 j (lt-suc K1) lt
            j0 = <-trans′ 0 K2 j tt lt
    FN-T (suc s) D j b Z W A Zj sj′ jD fA fZ with lt-suc-cases (suc d) j (subst (λ e → T (e <ℕ suc j)) (dn-suc s) sj′)
      where d = dn s
    ... | inj₂ refl =
      ≈T-trans (F-lft-eq b (suc d) D _ _ A (FT b (suc d) T0) tt jD (sbF (pasteT-lt (suc d) D _ _ jD) fA) (ft-face b (suc d) T0 tt))
        (≈T-trans (apply-cong (compSh (suc d)) (in2-cong (HR-cong s W (≈T-sym (fft false d b (suc d) (dn-pos s) (lt-suc d) fZ)))
                    (FN-T s D (suc d) b Z W (FT b (suc d) T0) Zj (sd d) jD (ft-face b (suc d) T0 tt) fZ)))
          (≡⇒≈T (sym (pasteT-eq (suc d) _ _))))
      where d = dn s
            T0 = TT s D Z W
    ... | inj₁ lt =
      ≈T-trans (F-lft-gt b (suc d) j D _ _ A (FT b j T0) tt lt jD (sbF (pasteT-lt (suc d) D _ _ (<-trans′ (suc d) j D lt jD)) fA) (ft-face b j T0 j0))
        (≈T-trans (apply-cong (lftSh (suc d) j) (in2-cong (HR-cong s W (≈T-sym (fft false d b j (dn-pos s) dj fZ)))
                    (FN-T s D j b Z W (FT b j T0) Zj (sj d j lt) jD (ft-face b j T0 j0) fZ)))
          (≡⇒≈T (sym (pasteT-lt (suc d) j _ _ lt))))
      where d = dn s
            T0 = TT s D Z W
            dj = <-trans′ d (suc d) j (lt-suc d) lt
            j0 = <-trans′ 0 (suc d) j tt lt

module ParR {O K : Set} (k : Nat) where
  open ClosedR {O} {K} k

  par0′ : ∀ (X W : Tab O K) →
          Par (compT K2 (lftT K1 K2 (FT false K1 W) X) (rgtT K1 K2 W (FT true K1 X)))
              (compT K2 (rgtT K1 K2 W (FT false K1 X)) (lftT K1 K2 (FT true K1 W) X))
  par0′ X W = record { p-lo = f-lo fWs ; p-hi = f-hi fXt ; p-s = sl ; p-t = tl }
    where
    fXs = ft-face false K1 X tt
    fXt = ft-face true K1 X tt
    fWs = ft-face false K1 W tt
    fWt = ft-face true K1 W tt
    sl : ∀ l → _ ≈S _
    sl zero = ≈S-refl
    sl (suc l) with vw k l
    ... | vlt a b c rewrite c | a | f-s fWs (suc l) | a = ≈S-refl
    ... | veq e a b c rewrite c | a | b with k ==ℕ 0
    ...   | true  rewrite f-top fWs | f-top fXs | e = ≈S-refl
    ...   | false rewrite f-top fWs | f-top fXs | e = ≈S-refl
    sl (suc l) | vgt a b c rewrite c = ≈S-refl
    tl : ∀ l → _ ≈S _
    tl zero = ≈S-refl
    tl (suc l) with vw k l
    ... | vlt a b c rewrite c | a | f-t fXt (suc l) | a = ≈S-refl
    ... | veq e a b c rewrite c | a | b with k ==ℕ 0
    ...   | true  rewrite f-top fXt | f-top fWt | e = ≈S-refl
    ...   | false rewrite f-top fXt | f-top fWt | e = ≈S-refl
    tl (suc l) | vgt a b c rewrite c = ≈S-refl

  -- the heads on the left of TT, on the right of LT
  parS : ∀ n (X W : Tab O K) →
         Par (compT (suc (dn n)) (HR n W (FT false (dn n) X)) (TT n (suc (dn n)) X W))
             (compT (suc (dn n)) (LT n (suc (dn n)) X W) (HR n W (FT true (dn n) X)))
  parS n X W = record { p-lo = plo ; p-hi = phi ; p-s = sl ; p-t = tl }
    where
    d = dn n
    d0 = dn-pos n
    L0 = LT n (suc d) X W
    T0 = TT n (suc d) X W
    F⁻ = FT false d X
    F⁺ = FT true d X
    fA = ft-face false d L0 d0
    fA′ = ft-face true d T0 d0
    FNa : FT false d L0 ≈T LT n d F⁻ W
    FNa = FN-L n (suc d) d false X W (FT false d L0) F⁻ (lt-suc d) (lt-suc d) fA (ft-face false d X d0)
    FNb : FT true d T0 ≈T TT n d F⁺ W
    FNb = FN-T n (suc d) d true X W (FT true d T0) F⁺ (lt-suc d) (lt-suc d) fA′ (ft-face true d X d0)
    insL = in4 (LT n d F⁻ W) (TT n d F⁻ W) W F⁻
    insR = in4 (LT n d F⁺ W) (TT n d F⁺ W) W F⁺
    plo : lo (LT n d F⁻ W) ≡ lo L0
    plo = trans (sym (≈T-lo FNa)) (f-lo fA)
    phi : hi T0 ≡ hi (TT n d F⁺ W)
    phi = trans (sym (f-hi fA′)) (≈T-hi FNb)
    sl : ∀ l → s (compT (suc d) (HR n W F⁻) T0) l ≈S s (compT (suc d) L0 (HR n W F⁺)) l
    sl l = go (inR l (suc d)) refl
      where
      go2 : inR l (suc d) ≡ true → ∀ c → (l ==ℕ d) ≡ c → s (HR n W F⁻) l ≈S s L0 l
      go2 e true q = ≈S-trans (≡⇒≈S (trans (ifT e) (cong (evalLE insL) (ifT q))))
                       (≈S-trans (≈S-sym (≈T-top FNa))
                         (≡⇒≈S (trans (f-top fA) (cong (s L0) (sym (==-sound l d q))))))
      go2 e false q = ≈S-trans (≡⇒≈S (trans (ifT e) (cong (evalLE insL) (ifF q))))
                        (≈S-trans (≈S-sym (≈T-s FNa l))
                          (≡⇒≈S (trans (f-s fA l) (ifT (inR-pred l d e q)))))
      go : ∀ c → inR l (suc d) ≡ c → s (compT (suc d) (HR n W F⁻) T0) l ≈S s (compT (suc d) L0 (HR n W F⁺)) l
      go true  e = ≈S-trans (≡⇒≈S (ifT e)) (≈S-trans (go2 e (l ==ℕ d) refl) (≡⇒≈S (sym (ifT e))))
      go false e = ≡⇒≈S (trans (ifF e) (sym (ifF e)))
    tl : ∀ l → t (compT (suc d) (HR n W F⁻) T0) l ≈S t (compT (suc d) L0 (HR n W F⁺)) l
    tl l = go (inR l (suc d)) refl
      where
      go2 : inR l (suc d) ≡ true → ∀ c → (l ==ℕ d) ≡ c → t T0 l ≈S t (HR n W F⁺) l
      go2 e true q = ≈S-trans (≡⇒≈S (trans (cong (t T0) (==-sound l d q)) (sym (f-top fA′))))
                       (≈S-trans (≈T-top FNb)
                         (≡⇒≈S (sym (trans (ifT e) (cong (evalLE insR) (ifT q))))))
      go2 e false q = ≈S-trans (≡⇒≈S (sym (trans (f-t fA′ l) (ifT (inR-pred l d e q)))))
                        (≈S-trans (≈T-t FNb l)
                          (≡⇒≈S (sym (trans (ifT e) (cong (evalLE insR) (ifF q))))))
      go : ∀ c → inR l (suc d) ≡ c → t (compT (suc d) (HR n W F⁻) T0) l ≈S t (compT (suc d) L0 (HR n W F⁺)) l
      go true  e = ≈S-trans (≡⇒≈S (ifT e)) (≈S-trans (go2 e (l ==ℕ d) refl) (≡⇒≈S (sym (ifT e))))
      go false e = ≡⇒≈S (trans (ifF e) (sym (ifF e)))

  par : ∀ s (X W : Tab O K) → Par (LT s (dn s) X W) (TT s (dn s) X W)
  par zero    X W = par-≡ (sym (pasteT-eq K2 _ _)) (sym (pasteT-eq K2 _ _)) (par0′ X W)
  par (suc s) X W =
    par-≡ (trans (sym (pasteT-eq (suc (dn s)) _ _)) (cong (λ D → LT (suc s) D X W) (sym (dn-suc s))))
          (trans (sym (pasteT-eq (suc (dn s)) _ _)) (cong (λ D → TT (suc s) D X W) (sym (dn-suc s))))
          (par-sym (parS s X W))

  bnd : ∀ s (X W : Tab O K) → Bounded (dn s) (LT s (dn s) X W) × Bounded (dn s) (TT s (dn s) X W)
  bnd zero    X W =
    bd-≡ refl (sym (pasteT-eq K2 _ _)) (apply-bd (compSh K2) (in2 (lftT K1 K2 (FT false K1 W) X) (rgtT K1 K2 W (FT true K1 X)))) ,
    bd-≡ refl (sym (pasteT-eq K2 _ _)) (apply-bd (compSh K2) (in2 (rgtT K1 K2 W (FT false K1 X)) (lftT K1 K2 (FT true K1 W) X)))
  bnd (suc n) X W =
    bd-≡ (sym (dn-suc n)) (trans (sym (pasteT-eq (suc (dn n)) _ _)) (cong (λ D → LT (suc n) D X W) (sym (dn-suc n))))
         (apply-bd (compSh (suc (dn n))) (in2 (LT n (suc (dn n)) X W) (HR n W (FT true (dn n) X)))) ,
    bd-≡ (sym (dn-suc n)) (trans (sym (pasteT-eq (suc (dn n)) _ _)) (cong (λ D → TT (suc n) D X W) (sym (dn-suc n))))
         (apply-bd (compSh (suc (dn n))) (in2 (HR n W (FT false (dn n) X)) (TT n (suc (dn n)) X W)))

open import CaTTExp.Uniform.UnaryRaiseChain using (module UTerms)
open UTerms (λ _ _ _ _ _ → 0) (λ _ _ _ _ → 0)
  using (face-dim; dim-paste-eq; dim-paste-lt; dim-paste-gt)

private
  dim-paste-le : ∀ x y p D → dim x ≡ p → dim y ≡ D → T (p <ℕ suc D) → dim (paste x y) ≡ D
  dim-paste-le x y p D ex ey pD with lt-suc-cases p D pD
  ... | inj₁ lt = dim-paste-lt x y p D ex ey lt
  ... | inj₂ eq = trans (dim-paste-eq x y p ex (trans ey (sym eq))) eq

  dim-paste-ge : ∀ x y p D → dim x ≡ D → dim y ≡ p → T (p <ℕ suc D) → dim (paste x y) ≡ D
  dim-paste-ge x y p D ex ey pD with lt-suc-cases p D pD
  ... | inj₁ lt = dim-paste-gt x y D p ex ey lt
  ... | inj₂ eq = dim-paste-eq x y D ex (trans ey eq)

module EvR {O K : Set} (gen : Nat → String → Tab O K) (tg : Tag → Tab O K → Tab O K → Tab O K) (k : Nat) where
  open EvBase gen tg
  open ClosedR {O} {K} k

  Fv : Tm
  Fv = v K2 "F"
  W : Tab O K
  W = gen K2 "F"

  st : Nat → Stage
  st s = varStage true k s Fv

  E-eq : ∀ s y → Stage.E (st s) y ≡ opT (hTR k s) Fv y
  E-eq zero    y = refl
  E-eq (suc s) y = refl

  mdim-eq : ∀ s → Stage.mdim (st s) ≡ dn s
  mdim-eq zero    = refl
  mdim-eq (suc s) = trans (cong suc (mdim-eq s)) (sym (dn-suc s))

  HeadOK : Nat → Set
  HeadOK s = ∀ (W′ F : Tab O K) → tg (hTR k s) W′ F ≈T HR s W′ F

  module AtD (D : Nat) where
    Z : Tab O K
    Z = gen D "Y"
    z : Tm
    z = v D "Y"

    record Ok (s : Nat) : Set where
      field
        L≈ : ev (Stage.Lf (st s) z) ≈T LT s D Z W
        T≈ : ev (Stage.Tf (st s) z) ≈T TT s D Z W
        Ld : dim (Stage.Lf (st s) z) ≡ D
        Td : dim (Stage.Tf (st s) z) ≡ D
    open Ok

    faceM : ∀ s b → T (dn s <ℕ D) → ev (face (Stage.mdim (st s)) b z) ≈T FT b (dn s) Z
    faceM s b p = subst (λ i → ev (face i b z) ≈T FT b (dn s) Z) (sym (mdim-eq s)) (faceT-ev b (dn s) D "Y" (dn-pos s) p)

    step : ∀ s → HeadOK s → T (suc (dn s) <ℕ suc D) → Ok s → Ok (suc s)
    step s hok p ok = record
      { L≈ = ≈T-trans (≡⇒≈T (ev-paste′ (Stage.Lf (st s) z) e⁺ D (suc (dn s)) (Ld ok) (dimE x⁺)))
               (pasteT-cong D (suc (dn s)) (L≈ ok) (headEv true))
      ; T≈ = ≈T-trans (≡⇒≈T (ev-paste′ e⁻ (Stage.Tf (st s) z) (suc (dn s)) D (dimE x⁻) (Td ok)))
               (pasteT-cong (suc (dn s)) D (headEv false) (T≈ ok))
      ; Ld = dim-paste-ge (Stage.Lf (st s) z) e⁺ (suc (dn s)) D (Ld ok) (dimE x⁺) p
      ; Td = dim-paste-le e⁻ (Stage.Tf (st s) z) (suc (dn s)) D (dimE x⁻) (Td ok) p
      }
      where
      m = Stage.mdim (st s)
      x⁻ = face m false z
      x⁺ = face m true z
      e⁻ = Stage.E (st s) x⁻
      e⁺ = Stage.E (st s) x⁺
      dimE : ∀ y → dim (Stage.E (st s) y) ≡ suc (dn s)
      dimE y = cong dim (E-eq s y)
      headEv : ∀ b → ev (Stage.E (st s) (face m b z)) ≈T HR s W (FT b (dn s) Z)
      headEv b = ≈T-trans (≡⇒≈T (cong ev (E-eq s (face m b z))))
                   (≈T-trans (hok W (ev (face m b z))) (HR-cong s W (faceM s b p)))

    base : T (K1 <ℕ D) → Ok zero
    base p = record
      { L≈ = ≈T-trans (≡⇒≈T (ev-paste′ P0 Q0 D K2 dP dQ))
               (pasteT-cong D K2
                 (≈T-trans (≡⇒≈T (trans (ev-paste′ (face K1 false Fv) z K1 D (face-dim K1 K2 false "F" (lt-suc K1)) refl) (pasteT-lt K1 D _ _ p)))
                   (apply-cong (lftSh K1 D) (in2-cong (faceT-ev false K1 K2 "F" tt (lt-suc K1)) ≈T-refl)))
                 (≈T-trans (≡⇒≈T (trans (ev-paste′ Fv (face K1 true z) K2 K1 refl (face-dim K1 D true "Y" p)) (pasteT-gt K2 K1 _ _ (lt-suc K1))))
                   (apply-cong (rgtSh K1 K2) (in2-cong ≈T-refl (faceT-ev true K1 D "Y" tt p)))))
      ; T≈ = ≈T-trans (≡⇒≈T (ev-paste′ Q1 P1 K2 D dQ′ dP′))
               (pasteT-cong K2 D
                 (≈T-trans (≡⇒≈T (trans (ev-paste′ Fv (face K1 false z) K2 K1 refl (face-dim K1 D false "Y" p)) (pasteT-gt K2 K1 _ _ (lt-suc K1))))
                   (apply-cong (rgtSh K1 K2) (in2-cong ≈T-refl (faceT-ev false K1 D "Y" tt p))))
                 (≈T-trans (≡⇒≈T (trans (ev-paste′ (face K1 true Fv) z K1 D (face-dim K1 K2 true "F" (lt-suc K1)) refl) (pasteT-lt K1 D _ _ p)))
                   (apply-cong (lftSh K1 D) (in2-cong (faceT-ev true K1 K2 "F" tt (lt-suc K1)) ≈T-refl))))
      ; Ld = dim-paste-ge P0 Q0 K2 D dP dQ p
      ; Td = dim-paste-le Q1 P1 K2 D dQ′ dP′ p
      }
      where
      P0 = paste (face K1 false Fv) z
      Q0 = paste Fv (face K1 true z)
      Q1 = paste Fv (face K1 false z)
      P1 = paste (face K1 true Fv) z
      dP : dim P0 ≡ D
      dP = dim-paste-lt (face K1 false Fv) z K1 D (face-dim K1 K2 false "F" (lt-suc K1)) refl p
      dQ : dim Q0 ≡ K2
      dQ = dim-paste-gt Fv (face K1 true z) K2 K1 refl (face-dim K1 D true "Y" p) (lt-suc K1)
      dP′ : dim P1 ≡ D
      dP′ = dim-paste-lt (face K1 true Fv) z K1 D (face-dim K1 K2 true "F" (lt-suc K1)) refl p
      dQ′ : dim Q1 ≡ K2
      dQ′ = dim-paste-gt Fv (face K1 false z) K2 K1 refl (face-dim K1 D false "Y" p) (lt-suc K1)

  ok-all : ∀ s D → (∀ i → T (i <ℕ s) → HeadOK i) → T (dn s <ℕ suc D) → AtD.Ok D s
  ok-all zero    D hs p = AtD.base D p
  ok-all (suc s) D hs p =
    AtD.step D s (hs s (lt-suc s)) p′ (ok-all s D (λ i q → hs i (<-trans′ i s (suc s) q (lt-suc s)))
                                         (<-trans′ (dn s) (suc (dn s)) (suc D) (lt-suc (dn s)) p′))
    where p′ = subst (λ e → T (e <ℕ suc D)) (dn-suc s) p

module FuelR {O K : Set} (k : Nat) where
  open ClosedR {O} {K} k

  HeadOKf : (Tag → Tab O K → Tab O K → Tab O K) → Nat → Set
  HeadOKf tg s = ∀ (W′ F : Tab O K) → tg (hTR k s) W′ F ≈T HR s W′ F

  sq-ok : ∀ f (W′ Y′ : Tab O K) → tgF (suc f) (hTR k zero) W′ Y′ ≈T HR zero W′ Y′
  sq-ok f W′ Y′ = apply-cong (opSh (sqT K2)) (in4-cong hS hT ≈T-refl ≈T-refl)
    where
    open EvBase (envO (sqT K2) W′ Y′) (tgF f)
    fs : ∀ b x → ev (face K1 b (v K2 x)) ≈T FT b K1 (envO (sqT K2) W′ Y′ K2 x)
    fs b x = faceT-ev b K1 K2 x tt (lt-suc K1)
    hS = ≈T-trans (apply-cong (compSh K2) (in2-cong (apply-cong (lftSh K1 K2) (in2-cong (fs false "F") ≈T-refl))
                                                    (apply-cong (rgtSh K1 K2) (in2-cong ≈T-refl (fs true "G")))))
                  (≡⇒≈T (sym (pasteT-eq K2 _ _)))
    hT = ≈T-trans (apply-cong (compSh K2) (in2-cong (apply-cong (rgtSh K1 K2) (in2-cong ≈T-refl (fs false "G")))
                                                    (apply-cong (lftSh K1 K2) (in2-cong (fs true "F") ≈T-refl))))
                  (≡⇒≈T (sym (pasteT-eq K2 _ _)))

  Qb : ∀ N j f → T (j <ℕ suc N) → T (j <ℕ suc f) → HeadOKf (tgF (suc f)) j
  Qb N zero f _ _ W′ Y′ = sq-ok f W′ Y′
  Qb (suc N) (suc j) (suc f) pN pf W′ Y′ =
    apply-cong (opSh (hTR k (suc j))) (in4-cong (AtD.Ok.L≈ ok) (AtD.Ok.T≈ ok) ≈T-refl ≈T-refl)
    where
    open EvR (envO (hTR k (suc j)) W′ Y′) (tgF (suc f)) k using (module AtD; ok-all)
    ok = ok-all (suc j) (dn (suc j)) (λ i q → Qb N i f (le-lt i j (suc N) q pN) (le-lt i j (suc f) q pf))
                (lt-suc (dn (suc j)))

  Q : ∀ j f → T (j <ℕ suc f) → HeadOKf (tgF (suc f)) j
  Q j f p = Qb j j f (lt-suc j) p

  QAll : ∀ j → HeadOKf tgAll j
  QAll j = Q j (tagBase (hTR k j)) (tb j)
    where
    lt-plus : ∀ k n → T (n <ℕ suc (suc (k + n)))
    lt-plus zero    n = <-trans′ n (suc n) (suc (suc n)) (lt-suc n) (lt-suc (suc n))
    lt-plus (suc k) n = <-trans′ n (suc (suc (k + n))) (suc (suc (suc (k + n)))) (lt-plus k n) (lt-suc (suc (suc (k + n))))
    tb : ∀ j → T (j <ℕ suc (tagBase (hTR k j)))
    tb zero    = tt
    tb (suc j) = <-trans′ j (suc (k + suc j)) (suc (suc (k + suc j))) (lt-plus k (suc j)) (lt-suc (suc (k + suc j)))

------------------------------------------------------------------------
-- Result (right family), every cut k ≥ 0 and every n.

open import CaTTExp.Uniform.FreeP using (Sub; sub)
open import CaTTExp.Uniform.FreeGray using (sub-ev)

module VarR (k n : Nat) where
  private
    K2 d : Nat
    K2 = suc (suc k)
    d = suc (suc (k + n))
    tV : Tag
    tV = varT true k n
    Fv Yv : Tm
    Fv = v K2 "F"
    Yv = v d "Y"
    lt-n : ∀ k n → T (n <ℕ suc (suc (k + n)))
    lt-n zero    n = <-trans′ n (suc n) (suc (suc n)) (lt-suc n) (lt-suc (suc n))
    lt-n (suc k) n = <-trans′ n (suc (suc (k + n))) (suc (suc (suc (k + n)))) (lt-n k n) (lt-suc (suc (suc (k + n))))

  module _ {O K : Set} (ρ : Nat → String → Tab O K) where
    private
      open ClosedR {O} {K} k using (LT; TT; dn; dn-eq)
      W Y : Tab O K
      W = ρ K2 "F"
      Y = ρ d "Y"
      dnd : dn n ≡ d
      dnd = dn-eq n
      ple : T (dn n <ℕ suc d)
      ple = subst (λ e → T (e <ℕ suc d)) (sym dnd) (lt-suc d)
      module In = EvR (envO tV W Y) (tgF d) k
      okIn : In.AtD.Ok d n
      okIn = In.ok-all n d (λ i q → FuelR.Q k i (suc (k + n)) (<-trans′ i n (suc (suc (k + n))) q (lt-n k n))) ple
      module Out = EvR ρ tgAll k
      okOut : Out.AtD.Ok d n
      okOut = Out.ok-all n d (λ i _ → FuelR.QAll k i) ple
      pr : Par (LT n d Y W) (TT n d Y W)
      pr = par-≡ (cong (λ D → LT n D Y W) dnd) (cong (λ D → TT n D Y W) dnd) (ParR.par k n Y W)
      bL = bd-≡ dnd (cong (λ D → LT n D Y W) dnd) (fst (ParR.bnd k n Y W))
      bT = bd-≡ dnd (cong (λ D → TT n D Y W) dnd) (snd (ParR.bnd k n Y W))
      module OF = OpFace tV (Eval.ev (envO tV W Y) cmAll (tgF d) (OpSpec.srcO (varOp true k n)))
                    (Eval.ev (envO tV W Y) cmAll (tgF d) (OpSpec.tgtO (varOp true k n)))
                    W Y (LT n d Y W) (TT n d Y W) refl bL bT pr (In.AtD.Ok.L≈ okIn) (In.AtD.Ok.T≈ okIn)

    varR-src : Eval.ev ρ cmAll tgAll (sF (suc d) (opT tV Fv Yv)) ≈T Eval.ev ρ cmAll tgAll (OpSpec.srcO (varOp true k n))
    varR-src = ≈T-trans OF.faceS (≈T-sym (Out.AtD.Ok.L≈ okOut))

    varR-tgt : Eval.ev ρ cmAll tgAll (tF (suc d) (opT tV Fv Yv)) ≈T Eval.ev ρ cmAll tgAll (OpSpec.tgtO (varOp true k n))
    varR-tgt = ≈T-trans OF.faceT (≈T-sym (Out.AtD.Ok.T≈ okOut))

  module _ {O K : Set} (gt : Nat → String → Tab O K) (σ : Sub) where
    varR-src-sub : Eval.ev gt cmAll tgAll (sF (suc d) (sub σ (opT tV Fv Yv)))
                   ≈T Eval.ev gt cmAll tgAll (sub σ (OpSpec.srcO (varOp true k n)))
    varR-src-sub =
      ≈T-trans (≡⇒≈T (sub-ev gt σ (sF (suc d) (opT tV Fv Yv))))
        (≈T-trans (varR-src (λ _ x → Eval.ev gt cmAll tgAll (σ x)))
                  (≡⇒≈T (sym (sub-ev gt σ (OpSpec.srcO (varOp true k n))))))

    varR-tgt-sub : Eval.ev gt cmAll tgAll (tF (suc d) (sub σ (opT tV Fv Yv)))
                   ≈T Eval.ev gt cmAll tgAll (sub σ (OpSpec.tgtO (varOp true k n)))
    varR-tgt-sub =
      ≈T-trans (≡⇒≈T (sub-ev gt σ (tF (suc d) (opT tV Fv Yv))))
        (≈T-trans (varR-tgt (λ _ x → Eval.ev gt cmAll tgAll (σ x)))
                  (≡⇒≈T (sym (sub-ev gt σ (OpSpec.tgtO (varOp true k n))))))

  varR-fields : (OpSpec.applied (varOp true k n) ≡ opT tV Fv Yv) × (dim (OpSpec.applied (varOp true k n)) ≡ suc d)
  varR-fields = refl , refl
