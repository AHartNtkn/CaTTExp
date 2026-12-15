------------------------------------------------------------------------
-- ν is a functor on shape maps (ledger E16, increment 2b).
--
-- νM θ = resize ∘ ν(f_θ): a cell of ν(S) (a table of pairs of chains,
-- entry k in degree k) goes to the table of images under f_θ, cut or
-- padded to the length of T. We compare tables entrywise (`at zP`):
--
--   * `resize-at`: resizing keeps every entry below the new length;
--   * `mapT-at`: ν(f) acts entrywise;
--   * `cell-deg`: entry k of a cell is in degree k.
--
-- Results:
--   * `νM-cong`: shape maps with the same action on chains have the same
--     ν (so the chain-level equalities of CaTTExp.Strict.GrayTensor.Functor
--     lift to ν);
--   * `νM-id`: ν(id) ≃ id;
--   * `νM-comp`: ν(ψ ∘ θ) ≃ ν(ψ) ∘ ν(θ). When T is shorter than S the
--     entries of θ(x) above len T are in degrees with no generator of T,
--     so they are zero and cutting them loses nothing (Top0).
-- Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.NuFunctor where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega using (ωCat; _≤_; z≤n; s≤s; _<_; ≤-refl; ≤-trans; ≤-suc)
open import CaTTExp.Strict.Tables
open import CaTTExp.Strict.Nu
open import CaTTExp.Strict.Expr using (Functor)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at)
open import CaTTExp.Strict.NuMap using (module LinHom; Hom; mapT; fP)
open import CaTTExp.Strict.Cylinder using (lin-units)
open import CaTTExp.Strict.GrayTensor.Resize
open import CaTTExp.Strict.GrayTensor.OmegaS
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu
open import CaTTExp.Strict.GrayTensor.ShapeMaps using (idM)
open import CaTTExp.Strict.GrayTensor.Compose
open import CaTTExp.Strict.GrayTensor.Functor using (vec-ext)
open import CaTTExp.Gray.Cover using (_⊎_; inj₁; inj₂)

------------------------------------------------------------------------
-- Entries of tables.

module _ (𝕄 : CMon) where
  at-padT : ∀ {m} (x : Tab 𝕄 m) k → at (zP 𝕄) (padT 𝕄 x) k ≡ at (zP 𝕄) x k
  at-padT []      zero    = refl
  at-padT []      (suc k) = refl
  at-padT (e ∷ r) zero    = refl
  at-padT (e ∷ r) (suc k) = at-padT r k

  at-initT : ∀ {m} (x : Tab 𝕄 (suc m)) k → k < m → at (zP 𝕄) (initT 𝕄 x) k ≡ at (zP 𝕄) x k
  at-initT {suc m} (e ∷ r) zero    _       = refl
  at-initT {suc m} (e ∷ r) (suc k) (s≤s l) = at-initT r k l

  at-out : ∀ {m} (x : Tab 𝕄 m) k → m ≤ k → at (zP 𝕄) x k ≡ zP 𝕄
  at-out []      k       _       = refl
  at-out (e ∷ r) (suc k) (s≤s l) = at-out r k l

module _ (K : ADC) where
  private
    𝕄 = ADC.𝕄 K

  up-at : ∀ {L₁ L₂} (p : L₁ ≤′ L₂) x k → at (zP 𝕄) (fst (Functor.F (up K p) x)) k ≡ at (zP 𝕄) (fst x) k
  up-at ≤′-refl     x k = refl
  up-at (≤′-step p) x k = trans (at-padT 𝕄 (fst (Functor.F (up K p) x)) k) (up-at p x k)

  down-at : ∀ {L₁ L₂} (p : L₁ ≤′ L₂) t x k → k < suc L₁ →
            at (zP 𝕄) (fst (Functor.F (down K p t) x)) k ≡ at (zP 𝕄) (fst x) k
  down-at ≤′-refl            t x k l = refl
  down-at {L₁} (≤′-step {n} p) t x k l =
    trans (down-at p t (Functor.F (drop K n (t (suc n) (s≤s (≤′→≤ p)))) x) k l)
          (at-initT 𝕄 (fst x) k (≤-trans l (s≤s (≤′→≤ p))))

  resize-at : ∀ L₁ L₂ t x k → k < suc L₂ →
              at (zP 𝕄) (fst (Functor.F (resize K L₁ L₂ t) x)) k ≡ at (zP 𝕄) (fst x) k
  resize-at L₁ L₂ t x k l with ≤-total L₁ L₂
  ... | inj₁ p = up-at (≤→≤′ p) x k
  ... | inj₂ p = down-at (≤→≤′ p) t x k l

module _ {K K′ : ADC} (φ : Hom K K′) (L : Nat) where
  private
    module K  = ADC K
    module K′ = ADC K′

  mapT-at : ∀ {m} (x : Tab K.𝕄 m) k → at (zP K′.𝕄) (mapT φ L x) k ≡ fP φ L (at (zP K.𝕄) x k)
  mapT-at []      k       = sym (cong₂ _,_ (Hom.f-ε φ) (Hom.f-ε φ))
  mapT-at (e ∷ r) zero    = refl
  mapT-at (e ∷ r) (suc k) = mapT-at r k

------------------------------------------------------------------------
-- Entry k of a cell is in degree k.

module _ (K : ADC) (L : Nat) where
  open ADC K
  private
    +-suc′ : ∀ a b → a + suc b ≡ suc (a + b)
    +-suc′ zero    b = refl
    +-suc′ (suc a) b = cong suc (+-suc′ a b)

    +0′ : ∀ a → a + 0 ≡ a
    +0′ zero    = refl
    +0′ (suc a) = cong suc (+0′ a)

  Deg2 : Nat → P 𝕄 → Set
  Deg2 k e = (π k (fst e) ≡ fst e) × (π k (snd e) ≡ snd e)

  cnd-deg : ∀ {m} j p (r : Tab 𝕄 m) → Cnd K L j p r → ∀ k → Deg2 (j + k) (at (zP 𝕄) r k)
  cnd-deg j p []      _       k       = π-ε (j + k) , π-ε (j + k)
  cnd-deg j p (e ∷ r) ((du , dv , _) , c) zero =
    subst (λ i → Deg2 i e) (sym (+0′ j)) (du , dv)
  cnd-deg j p (e ∷ r) (_ , c) (suc k) =
    subst (λ i → Deg2 i (at (zP 𝕄) r k)) (sym (+-suc′ j k)) (cnd-deg (suc j) e r c k)

  cell-deg : ∀ (x : Cell K L) k → Deg2 k (at (zP 𝕄) (fst x) k)
  cell-deg (((u , v) ∷ r) , ((du , dv , _) , c , _)) zero    = du , dv
  cell-deg (((u , v) ∷ r) , (_ , c , _))              (suc k) = cnd-deg 1 (u , v) r c k

------------------------------------------------------------------------
-- ν of shape maps.

private
  cmp : ∀ k n → (k < suc n) ⊎ (n < k)
  cmp zero    n       = inj₁ (s≤s z≤n)
  cmp (suc k) zero    = inj₂ (s≤s z≤n)
  cmp (suc k) (suc n) with cmp k n
  ... | inj₁ l = inj₁ (s≤s l)
  ... | inj₂ l = inj₂ (s≤s l)

  hom : ∀ {S T} (θ : ShapeMap S T) → Hom (adc (Shape.B S)) (adc (Shape.B T))
  hom {S} {T} θ = LinHom.hom (Shape.B S) (Shape.B T) (ShapeMap.Q θ) (ShapeMap.ch θ) (ShapeMap.dq θ) (ShapeMap.aq θ)

-- entry k of νM θ x, below len T
νM-at : ∀ {S T} (θ : ShapeMap S T) (x : Cell (adc (Shape.B S)) (len S)) k → k < suc (len T) →
        at (zP (chainMon (Shape.N T))) (fst (Functor≈.F (νM {S} {T} θ) x)) k
        ≡ fP (hom θ) (len S) (at (zP (chainMon (Shape.N S))) (fst x) k)
νM-at {S} {T} θ x k l =
  trans (resize-at (adc (Shape.B T)) (len S) (len T) (top0S T) (Functor.F (LinHom.νQ (Shape.B S) (Shape.B T) (ShapeMap.Q θ) (ShapeMap.ch θ) (ShapeMap.dq θ) (ShapeMap.aq θ) (len S)) x) k l)
        (mapT-at (hom θ) (len S) (fst x) k)

νM-cong : ∀ {S T} (θ θ′ : ShapeMap S T) → (∀ c → MapFacts.f θ c ≡ MapFacts.f θ′ c) →
          _≃F_ {νS S} {νS T} (νM {S} {T} θ) (νM {S} {T} θ′)
νM-cong {S} {T} θ θ′ h x =
  ≡-cell (adc (Shape.B T)) (len T)
    (vec-ext (zP (chainMon (Shape.N T))) _ _ λ k l →
      trans (νM-at θ x k l)
        (trans (cong₂ _,_ (h (fst (at (zP (chainMon (Shape.N S))) (fst x) k))) (h (snd (at (zP (chainMon (Shape.N S))) (fst x) k))))
               (sym (νM-at θ′ x k l))))

νM-id : ∀ S → _≃F_ {νS S} {νS S} (νM {S} {S} (idM S)) (idF {νS S})
νM-id S x =
  ≡-cell (adc (Shape.B S)) (len S)
    (vec-ext (zP (chainMon (Shape.N S))) _ _ λ k l →
      trans (νM-at (idM S) x k l)
            (cong₂ _,_ (lin-units (fst (at (zP (chainMon (Shape.N S))) (fst x) k)))
                       (lin-units (snd (at (zP (chainMon (Shape.N S))) (fst x) k)))))

νM-comp : ∀ {S T U} (ψ : ShapeMap T U) (θ : ShapeMap S T) →
          _≃F_ {νS S} {νS U} (νM {S} {U} (_∘M_ {S} {T} {U} ψ θ))
                             (_∘F_ {νS S} {νS T} {νS U} (νM {T} {U} ψ) (νM {S} {T} θ))
νM-comp {S} {T} {U} ψ θ x =
  ≡-cell (adc (Shape.B U)) (len U) (vec-ext (zP (chainMon (Shape.N U))) _ _ entry)
  where
  zS = zP (chainMon (Shape.N S))
  zT = zP (chainMon (Shape.N T))
  e : Nat → P (chainMon (Shape.N S))
  e k = at zS (fst x) k
  y = Functor≈.F (νM {S} {T} θ) x
  fθ = MapFacts.f θ
  fψ = MapFacts.f ψ

  comp-pt : ∀ c → MapFacts.f (_∘M_ {S} {T} {U} ψ θ) c ≡ fψ (fθ c)
  comp-pt c = CompM.lin-Qc ψ θ c

  -- above len T, the image under θ of an entry of a cell is zero
  vanish : ∀ k → len T < k → ∀ u → prj k (Basis.gdeg (Shape.B S)) u ≡ u → fθ u ≡ 0c
  vanish k lk u du = top0S T k lk (fθ u) (trans (sym (MapFacts.f-π θ k u)) (cong fθ du))

  entry : ∀ k → k < suc (len U) →
          at (zP (chainMon (Shape.N U))) (fst (Functor≈.F (νM {S} {U} (_∘M_ {S} {T} {U} ψ θ)) x)) k
          ≡ at (zP (chainMon (Shape.N U))) (fst (Functor≈.F (νM {T} {U} ψ) y)) k
  entry k l with cmp k (len T)
  ... | inj₁ lT =
    trans (νM-at (_∘M_ {S} {T} {U} ψ θ) x k l)
      (trans (cong₂ _,_ (comp-pt (fst (e k))) (comp-pt (snd (e k))))
        (sym (trans (νM-at ψ y k l) (cong (fP (hom ψ) (len T)) (νM-at θ x k lT)))))
  ... | inj₂ lT =
    trans (νM-at (_∘M_ {S} {T} {U} ψ θ) x k l)
      (trans (cong₂ _,_ (trans (comp-pt (fst (e k))) (trans (cong fψ (vanish k lT (fst (e k)) (fst (cell-deg (adc (Shape.B S)) (len S) x k)))) (lin-0 (ShapeMap.Q ψ))))
                        (trans (comp-pt (snd (e k))) (trans (cong fψ (vanish k lT (snd (e k)) (snd (cell-deg (adc (Shape.B S)) (len S) x k)))) (lin-0 (ShapeMap.Q ψ)))))
        (sym (trans (νM-at ψ y k l)
               (trans (cong (fP (hom ψ) (len T)) (at-out (chainMon (Shape.N T)) (fst y) k lT))
                      (cong₂ _,_ (lin-0 (ShapeMap.Q ψ)) (lin-0 (ShapeMap.Q ψ)))))))
