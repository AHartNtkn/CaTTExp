------------------------------------------------------------------------
-- The Gray tensor of maps of shapes (ledger E16, increment 2).
--
-- For maps of finite complexes θ : K → K′, φ : L → L′ given on the
-- basis (CaTTExp.Strict.NuMap.LinHom: matrices Qθ, Qφ with the checks
-- ChainQ, DegQ, AugQ), θ ⊗ φ : K ⊗ L → K′ ⊗ L′ sends k ⊗ l to
-- θ(k) ⊗ φ(l) (Steiner 2004 §7: ⊗ is a functor on augmented directed
-- complexes). On chains in matrix form (row k, column l: the
-- coefficient of k ⊗ l, CaTTExp.Strict.TensorBasis)
--     Fm X = Σ_k Qθ(k) ⊗ φ(X k)                 (`Fm`).
--
-- `chainM`: Fm is a chain map in the ∂⁺/∂⁻-form,
--     Fm (∂⁺X) + ∂′⁻(Fm X) = Fm (∂⁻X) + ∂′⁺(Fm X).
-- The column parts (∂_K ⊗ id) cancel by θ's chain condition, and the
-- row parts (id ⊗ ∂_L with the sign of the row) by φ's, read with ∂⁺
-- and ∂⁻ exchanged on rows of odd degree; θ preserves degrees, so it
-- preserves the parity of rows (`rowW-osum=`).
-- `Q⊗` is the matrix of θ ⊗ φ in the layout of TensorLay.B⊗, and the
-- three checks ChainQ, DegQ, AugQ hold for it (`ch⊗`, `dq⊗`, `aq⊗`),
-- so θ ⊗ φ is a map of complexes and ν(θ ⊗ φ) a strict functor.
-- No Hyp is needed. Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.MapTensor where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms using (at; unit)
open import CaTTExp.Strict.Generation using (Hyp; dP; dM)
open import CaTTExp.Strict.BasisCheck using (mapV; zipV; at-zip; at-map; lin-⊙; lin-lin; lin-zip; deg-at)
open import CaTTExp.Strict.TensorBasis
open import CaTTExp.Strict.NuMap using (module LinHom; Hom)
open import CaTTExp.Strict.Cylinder using (even; units; lin-units; lin-hom)
open import CaTTExp.Strict.GlobBasis using (vextV)
open import CaTTExp.Gray.Cover using (_⊎_; inj₁; inj₂)

------------------------------------------------------------------------
-- Generic lemmas.

private
  not-not : ∀ b → not (not b) ≡ b
  not-not true  = refl
  not-not false = refl

  sg-flip : ∀ b α → sg (not b) α ≡ sg b (not α)
  sg-flip true  α = refl
  sg-flip false α = sym (not-not α)

  at-+m : ∀ {N M} (X Y : Mat N M) k → at 0c (X +m Y) k ≡ at 0c X k +c at 0c Y k
  at-+m []      []      k       = sym (+c-id 0c)
  at-+m (x ∷ X) (y ∷ Y) zero    = refl
  at-+m (x ∷ X) (y ∷ Y) (suc k) = at-+m X Y k

  midm : ∀ {N M} (a b c d : Mat N M) → (a +m b) +m (c +m d) ≡ (a +m c) +m (b +m d)
  midm a b c d =
    trans (+m-assoc a b (c +m d))
      (trans (cong (a +m_) (trans (sym (+m-assoc b c d)) (trans (cong (_+m d) (+m-comm b c)) (+m-assoc c b d))))
             (sym (+m-assoc a c (b +m d))))

-- rowW commutes with osum F when every F k has the parity of row k.
rowW-osum= : ∀ {N P M} (gs : Vec Nat N) (gs′ : Vec Nat P) h α (F : Vec (Vec Nat N) P) (X : Mat P M) →
             (∀ k → k < P → ∀ k′ → at 0 (at 0c F k) k′ ≡ 0 ⊎ even (at 0 gs k′) ≡ even (at 0 gs′ k)) →
             rowW gs h α (osum F X) ≡ osum F (rowW gs′ h α X)
rowW-osum= gs []         h α []      []      p = rowW-0 gs h α
rowW-osum= gs (g′ ∷ gs′) h α (f ∷ F) (x ∷ X) p =
  trans (rowW-+ gs h α (outer f x) (osum F X))
    (cong₂ _+m_ (trans (outer-row gs h α f x (not (even g′)) par)
                       (cong (λ s → outer f (lin x (h s))) (trans (sg-flip (even g′) (not α))
                                                                      (cong (sg (even g′)) (not-not α)))))
                (rowW-osum= gs gs′ h α F X (λ k l → p (suc k) (s≤s l))))
  where
  par : ∀ k′ → at 0 f k′ ≡ 0 ⊎ even (at 0 gs k′) ≡ not (not (even g′))
  par k′ with p 0 (s≤s z≤n) k′
  ... | inj₁ z = inj₁ z
  ... | inj₂ e = inj₂ (trans e (sym (not-not (even g′))))

------------------------------------------------------------------------
-- The matrix-level chain map.

module MatMap {N N′ M M′ : Nat} (B : Basis N) (B′ : Basis N′) (C : Basis M) (C′ : Basis M′)
              (Qθ : Vec (Chn N′) N) (Qφ : Vec (Chn M′) M)
              (chθ : LinHom.ChainQ B B′ Qθ) (dqθ : LinHom.DegQ B B′ Qθ)
              (chφ : LinHom.ChainQ C C′ Qφ) (dqφ : LinHom.DegQ C C′ Qφ) (aqφ : LinHom.AugQ C C′ Qφ) where
  private
    module B  = Basis B
    module B′ = Basis B′
    module C  = Basis C
    module C′ = Basis C′
    module T  = Tensor B C
    module T′ = Tensor B′ C′
    gK  = B.gdeg
    gK′ = B′.gdeg

  gφ : Chn M → Chn M′
  gφ x = lin x Qφ

  Fm : Mat N M → Mat N′ M′
  Fm X = osum Qθ (mapV gφ X)

  private
    φfd : ∀ a → gφ (lin a C.bplus) +c lin (gφ a) C′.bminus ≡ gφ (lin a C.bminus) +c lin (gφ a) C′.bplus
    φfd = Hom.f-∂ (LinHom.hom C C′ Qφ chφ dqφ aqφ)

  mapV-+ : ∀ {P} (X Y : Mat P M) → mapV gφ (X +m Y) ≡ mapV gφ X +m mapV gφ Y
  mapV-+ []      []      = refl
  mapV-+ (x ∷ X) (y ∷ Y) = cong₂ _∷_ (lin-+ x y Qφ) (mapV-+ X Y)

  mapV-0 : ∀ {P} → mapV gφ (0m {P} {M}) ≡ 0m
  mapV-0 {zero}  = refl
  mapV-0 {suc P} = cong₂ _∷_ (lin-0 Qφ) mapV-0

  mapV-osum : ∀ {P R} (F : Vec (Vec Nat R) P) (X : Mat P M) → mapV gφ (osum F X) ≡ osum F (mapV gφ X)
  mapV-osum []      []      = mapV-0
  mapV-osum (f ∷ F) (x ∷ X) =
    trans (mapV-+ (outer f x) (osum F X)) (cong₂ _+m_ (row f) (mapV-osum F X))
    where
    row : ∀ {R} (f : Vec Nat R) → mapV gφ (outer f x) ≡ outer f (gφ x)
    row []      = refl
    row (a ∷ f) = cong₂ _∷_ (lin-⊙ a x Qφ) (row f)

  Fm-+ : ∀ X Y → Fm (X +m Y) ≡ Fm X +m Fm Y
  Fm-+ X Y = trans (cong (osum Qθ) (mapV-+ X Y)) (osum-+ Qθ (mapV gφ X) (mapV gφ Y))

  Fm-0 : Fm 0m ≡ 0m
  Fm-0 = trans (cong (osum Qθ) mapV-0) (osum-0 Qθ)

  -- θ preserves the degree, hence the parity, of rows
  parθ : ∀ k → k < N → ∀ k′ → at 0 (at 0c Qθ k) k′ ≡ 0 ⊎ even (at 0 gK′ k′) ≡ even (at 0 gK k)
  parθ k kN k′ with deg-at (at 0 gK k) gK′ (at 0c Qθ k) k′ (dqθ k kN)
  ... | inj₁ z = inj₁ z
  ... | inj₂ e = inj₂ (cong even e)

  private
    Y : Mat N M → Mat N M′
    Y X = mapV gφ X

    colL colR : Bool → Mat N M → Mat N′ M′
    colL α X = osum (mapV (λ v → lin v Qθ) (T.bK α)) (Y X)   -- θ ∂^α
    colR α X = osum (mapV (λ v → lin v (T′.bK α)) Qθ) (Y X)  -- ∂′^α θ

    rowL rowR : Bool → Mat N M → Mat N′ M′
    rowL α X = osum Qθ (mapV gφ (T.rowD α X))                 -- φ ∂^α on rows
    rowR α X = osum Qθ (rowW gK T′.bL α (Y X))                 -- ∂′^α φ on rows

    FmD : ∀ α X → Fm (T.D α X) ≡ colL α X +m rowL α X
    FmD α X =
      trans (Fm-+ (osum (T.bK α) X) (T.rowD α X))
        (cong (_+m rowL α X) (trans (cong (osum Qθ) (mapV-osum (T.bK α) X)) (osum-osum Qθ (T.bK α) (Y X))))

    DFm : ∀ α X → T′.D α (Fm X) ≡ colR α X +m rowR α X
    DFm α X = cong₂ _+m_ (osum-osum (T′.bK α) Qθ (Y X)) (rowW-osum= gK′ gK T′.bL α Qθ (Y X) parθ)

    bK-at : ∀ α k → at 0c (T.bK α) k ≡ (if α then at 0c B.bplus k else at 0c B.bminus k)
    bK-at true  k = refl
    bK-at false k = refl

    colEq : ∀ X → colL true X +m colR false X ≡ colL false X +m colR true X
    colEq X =
      trans (sym (osum-+F (mapV (λ v → lin v Qθ) B.bplus) (mapV (λ v → lin v B′.bminus) Qθ) (Y X)))
        (trans (cong (λ F → osum F (Y X)) (vextV 0c (zipV _+c_ (mapV (λ v → lin v Qθ) B.bplus) (mapV (λ v → lin v B′.bminus) Qθ)) (zipV _+c_ (mapV (λ v → lin v Qθ) B.bminus) (mapV (λ v → lin v B′.bplus) Qθ)) pt))
               (osum-+F (mapV (λ v → lin v Qθ) B.bminus) (mapV (λ v → lin v B′.bplus) Qθ) (Y X)))
      where
      pt : ∀ k → k < N →
           at 0c (zipV _+c_ (mapV (λ v → lin v Qθ) B.bplus) (mapV (λ v → lin v B′.bminus) Qθ)) k ≡
           at 0c (zipV _+c_ (mapV (λ v → lin v Qθ) B.bminus) (mapV (λ v → lin v B′.bplus) Qθ)) k
      pt k kN =
        trans (at-zip _+c_ 0c 0c 0c (+c-id 0c) (mapV (λ v → lin v Qθ) B.bplus) (mapV (λ v → lin v B′.bminus) Qθ) k)
          (trans (cong₂ _+c_ (at-map (λ v → lin v Qθ) 0c 0c (lin-0 Qθ) B.bplus k) (at-map (λ v → lin v B′.bminus) 0c 0c (lin-0 B′.bminus) Qθ k))
            (trans (chθ k kN)
              (sym (trans (at-zip _+c_ 0c 0c 0c (+c-id 0c) (mapV (λ v → lin v Qθ) B.bminus) (mapV (λ v → lin v B′.bplus) Qθ) k)
                          (cong₂ _+c_ (at-map (λ v → lin v Qθ) 0c 0c (lin-0 Qθ) B.bminus k) (at-map (λ v → lin v B′.bplus) 0c 0c (lin-0 B′.bplus) Qθ k))))))

    rowEq : ∀ X → rowL true X +m rowR false X ≡ rowL false X +m rowR true X
    rowEq X =
      trans (sym (osum-+ Qθ (mapV gφ (T.rowD true X)) (rowW gK T′.bL false (Y X)))) (trans (cong (osum Qθ) (vextV 0c (mapV gφ (T.rowD true X) +m rowW gK T′.bL false (Y X)) (mapV gφ (T.rowD false X) +m rowW gK T′.bL true (Y X)) pt)) (osum-+ Qθ (mapV gφ (T.rowD false X)) (rowW gK T′.bL true (Y X))))
      where
      rowAt : ∀ α k → at 0c (mapV gφ (T.rowD α X)) k ≡ gφ (lin (at 0c X k) (T.bL (sg (even (at 0 gK k)) α)))
      rowAt α k = trans (at-map gφ 0c 0c (lin-0 Qφ) (T.rowD α X) k)
                        (cong gφ (at-zip (λ g x → lin x (T.bL (sg (even g) α))) 0 0c 0c (lin-0 (T.bL (sg (even 0) α))) gK X k))
      rowAt′ : ∀ α k → at 0c (rowW gK T′.bL α (Y X)) k ≡ lin (gφ (at 0c X k)) (T′.bL (sg (even (at 0 gK k)) α))
      rowAt′ α k = trans (at-zip (λ g x → lin x (T′.bL (sg (even g) α))) 0 0c 0c (lin-0 (T′.bL (sg (even 0) α))) gK (Y X) k)
                         (cong (λ v → lin v (T′.bL (sg (even (at 0 gK k)) α))) (at-map gφ 0c 0c (lin-0 Qφ) X k))
      parity : ∀ x b → gφ (lin x (T.bL (sg b true))) +c lin (gφ x) (T′.bL (sg b false)) ≡
                       gφ (lin x (T.bL (sg b false))) +c lin (gφ x) (T′.bL (sg b true))
      parity x true  = φfd x
      parity x false = sym (φfd x)
      pt : ∀ k → k < N → at 0c (mapV gφ (T.rowD true X) +m rowW gK T′.bL false (Y X)) k ≡
                         at 0c (mapV gφ (T.rowD false X) +m rowW gK T′.bL true (Y X)) k
      pt k _ =
        trans (at-+m (mapV gφ (T.rowD true X)) (rowW gK T′.bL false (Y X)) k) (trans (cong₂ _+c_ (rowAt true k) (rowAt′ false k))
          (trans (parity (at 0c X k) (even (at 0 gK k)))
            (sym (trans (at-+m (mapV gφ (T.rowD false X)) (rowW gK T′.bL true (Y X)) k) (cong₂ _+c_ (rowAt false k) (rowAt′ true k))))))

  chainM : ∀ X → Fm (T.D true X) +m T′.D false (Fm X) ≡ Fm (T.D false X) +m T′.D true (Fm X)
  chainM X =
    trans (cong₂ _+m_ (FmD true X) (DFm false X))
      (trans (midm (colL true X) (rowL true X) (colR false X) (rowR false X))
        (trans (cong₂ _+m_ (colEq X) (rowEq X))
          (trans (midm (colL false X) (colR true X) (rowL false X) (rowR true X))
                 (sym (cong₂ _+m_ (FmD false X) (DFm true X))))))

------------------------------------------------------------------------
-- The matrix of θ ⊗ φ in the layout, and its checks.

module TensorMap {N N′ M M′ : Nat} (B : Basis N) (B′ : Basis N′) (C : Basis M) (C′ : Basis M′)
                 (HB : Hyp B) (HC : Hyp C)
                 (Qθ : Vec (Chn N′) N) (Qφ : Vec (Chn M′) M)
                 (chθ : LinHom.ChainQ B B′ Qθ) (dqθ : LinHom.DegQ B B′ Qθ) (aqθ : LinHom.AugQ B B′ Qθ)
                 (chφ : LinHom.ChainQ C C′ Qφ) (dqφ : LinHom.DegQ C C′ Qφ) (aqφ : LinHom.AugQ C C′ Qφ) where
  open MatMap B B′ C C′ Qθ Qφ chθ dqθ chφ dqφ aqφ public
  private
    module B  = Basis B
    module B′ = Basis B′
    module C  = Basis C
    module C′ = Basis C′
    module T  = Tensor B C
    module T′ = Tensor B′ C′
    module L  = TensorLay B C
    module L′ = TensorLay B′ C′
    gK  = B.gdeg
    gK′ = B′.gdeg
    gL′ = C′.gdeg

    lin-unit : ∀ {P m} i → i < m → (vs : Vec (Vec Nat P) m) → lin (unit {m} i) vs ≡ at 0c vs i
    lin-unit {P} {suc m} zero    _       (v ∷ vs) =
      trans (cong₂ _+c_ (trans (+c-comm v 0c) (+c-id v)) (lin-0 vs)) (trans (+c-comm v 0c) (+c-id v))
    lin-unit {P} {suc m} (suc i) (s≤s l) (v ∷ vs) = trans (+c-id (lin (unit {m} i) vs)) (lin-unit i l vs)

    G : Vec Nat N → Vec Nat M → Chn (N′ * M′)
    G u v = flatA gK′ (Fm (outer u v))

    G-+ : ∀ u v w → G u (v +c w) ≡ G u v +c G u w
    G-+ u v w = trans (cong (λ Z → flatA gK′ (Fm Z)) (outer-+r u v w))
                  (trans (cong (flatA gK′) (Fm-+ (outer u v) (outer u w))) (flat-+ gK′ (Fm (outer u v)) (Fm (outer u w))))

    G-0 : ∀ u → G u 0c ≡ 0c
    G-0 u = trans (cong (λ Z → flatA gK′ (Fm Z)) (outer-0r u)) (trans (cong (flatA gK′) Fm-0) (flat-0 gK′))

    linR-G : ∀ {P} (us : Vec (Vec Nat N) P) (X : Mat P M) →
             linR X (mapV (λ u → mapV (G u) (units M)) us) ≡ flatA gK′ (Fm (osum us X))
    linR-G []       []      = sym (trans (cong (flatA gK′) Fm-0) (flat-0 gK′))
    linR-G (u ∷ us) (x ∷ X) =
      trans (cong₂ _+c_ (trans (lin-hom (G u) (G-+ u) (G-0 u) x (units M)) (cong (G u) (lin-units x))) (linR-G us X))
            (sym (trans (cong (flatA gK′) (Fm-+ (outer u x) (osum us X))) (flat-+ gK′ (Fm (outer u x)) (Fm (osum us X)))))

  Q⊗ : Vec (Chn (N′ * M′)) (N * M)
  Q⊗ = flatA gK (mapV (λ u → mapV (G u) (units M)) (units N))

  linQ : ∀ c → lin c Q⊗ ≡ flatA gK′ (Fm (unflat gK c))
  linQ c =
    trans (cong (λ c′ → lin c′ Q⊗) (sym (flat-unflat gK c)))
      (trans (lin-flat gK (unflat gK c) (mapV (λ u → mapV (G u) (units M)) (units N)))
        (trans (linR-G (units N) (unflat gK c)) (cong (λ Y → flatA gK′ (Fm Y)) (osum-units (unflat gK c)))))

  private
    Qat : ∀ i → i < N * M → at 0c Q⊗ i ≡ flatA gK′ (Fm (unflat gK (unit i)))
    Qat i l = trans (sym (lin-unit i l Q⊗)) (linQ (unit i))

    bd-at : ∀ α i → i < N * M → at 0c (flatA gK (L.fam α)) i ≡ flatA gK (T.D α (unflat gK (unit i)))
    bd-at α i l = trans (sym (lin-unit i l (flatA gK (L.fam α)))) (L.d⊗ α (unit i))

  ch⊗ : LinHom.ChainQ L.B⊗ L′.B⊗ Q⊗
  ch⊗ i l =
    trans (cong₂ _+c_ (trans (cong (λ v → lin v Q⊗) (bd-at true i l)) (linQ _))
                      (trans (cong (λ v → lin v (flatA gK′ (L′.fam false))) (Qat i l)) (L′.d⊗ false _)))
      (trans (cong₂ (λ a b → flatA gK′ (Fm a) +c flatA gK′ (T′.D false b)) (unflat-flat gK (T.D true X)) (unflat-flat gK′ (Fm X)))
        (trans (sym (flat-+ gK′ _ _))
          (trans (cong (flatA gK′) (chainM X))
            (trans (flat-+ gK′ _ _)
              (sym (trans (cong₂ _+c_ (trans (cong (λ v → lin v Q⊗) (bd-at false i l)) (linQ _))
                                      (trans (cong (λ v → lin v (flatA gK′ (L′.fam true))) (Qat i l)) (L′.d⊗ true _)))
                          (cong₂ (λ a b → flatA gK′ (Fm a) +c flatA gK′ (T′.D true b)) (unflat-flat gK (T.D false X)) (unflat-flat gK′ (Fm X)))))))))
    where
    X = unflat gK (unit i)

  -- the image of the generator k ⊗ l
  module Gen (HB′ : Hyp B′) (HC′ : Hyp C′) (i : Nat) (l : i < N * M) where
    open TensorOrd B C HB HC using (gen⊗)

    k  = fst (gen⊗ i l)
    m  = fst (snd (gen⊗ i l))
    kN = fst (snd (snd (gen⊗ i l)))
    mM = fst (snd (snd (snd (gen⊗ i l))))
    fl = fst (snd (snd (snd (snd (gen⊗ i l)))))
    gi = snd (snd (snd (snd (snd (gen⊗ i l)))))

    unf : unflat gK (unit i) ≡ outer (unit k) (unit m)
    unf = trans (cong (unflat gK) (sym fl)) (unflat-flat gK (outer (unit k) (unit m)))

    Fm-gen : Fm (unflat gK (unit i)) ≡ outer (at 0c Qθ k) (at 0c Qφ m)
    Fm-gen =
      trans (cong Fm unf)
        (trans (cong (osum Qθ) (mapV-outer (unit k) (unit m)))
          (trans (osum-outer Qθ (unit k) (gφ (unit m)))
                 (cong₂ outer (lin-unit k kN Qθ) (lin-unit m mM Qφ))))
      where
      mapV-outer : ∀ {R} (f : Vec Nat R) x → mapV gφ (outer f x) ≡ outer f (gφ x)
      mapV-outer []      x = refl
      mapV-outer (a ∷ f) x = cong₂ _∷_ (lin-⊙ a x Qφ) (mapV-outer f x)

  dq⊗ : Hyp B′ → Hyp C′ → LinHom.DegQ L.B⊗ L′.B⊗ Q⊗
  dq⊗ HB′ HC′ i l =
    trans (cong₂ (λ g v → prj g L′.gdeg⊗ v) gi (Qat i l))
      (trans (cong (λ v → prj (at 0 gK k + at 0 C.gdeg m) L′.gdeg⊗ (flatA gK′ v)) Fm-gen)
        (trans (SupS→prj _ L′.gdeg⊗ _ (L′.supS-flat _ (outer (at 0c Qθ k) (at 0c Qφ m)) sup))
          (sym (trans (Qat i l) (cong (flatA gK′) Fm-gen)))))
    where
    open Gen HB′ HC′ i l
    sθ : ∀ k′ → at 0 (at 0c Qθ k) k′ ≡ 0 ⊎ at 0 gK′ k′ ≡ at 0 gK k
    sθ k′ = deg-at (at 0 gK k) gK′ (at 0c Qθ k) k′ (dqθ k kN)
    sφ : ∀ m′ → at 0 (at 0c Qφ m) m′ ≡ 0 ⊎ at 0 gL′ m′ ≡ at 0 C.gdeg m
    sφ m′ = deg-at (at 0 C.gdeg m) gL′ (at 0c Qφ m) m′ (dqφ m mM)
    sup : SupM gK′ gL′ (at 0 gK k + at 0 C.gdeg m) (outer (at 0c Qθ k) (at 0c Qφ m))
    sup k′ = subst (Sup (λ h → at 0 gK′ k′ + h ≡ at 0 gK k + at 0 C.gdeg m) gL′)
                   (sym (at-map (λ a → a ⊙ at 0c Qφ m) 0 0c refl (at 0c Qθ k) k′)) (go (sθ k′))
      where
      P = λ h → at 0 gK′ k′ + h ≡ at 0 gK k + at 0 C.gdeg m
      go : at 0 (at 0c Qθ k) k′ ≡ 0 ⊎ at 0 gK′ k′ ≡ at 0 gK k → Sup P gL′ (at 0 (at 0c Qθ k) k′ ⊙ at 0c Qφ m)
      go (inj₁ z) = subst (λ a → Sup P gL′ (a ⊙ at 0c Qφ m)) (sym z) (sup-0 P gL′)
      go (inj₂ e) = sup-⊙ P gL′ (at 0c Qφ m) (at 0 (at 0c Qθ k) k′)
                      (λ m′ → hd m′ (sφ m′))
        where
        hd : ∀ m′ → at 0 (at 0c Qφ m) m′ ≡ 0 ⊎ at 0 gL′ m′ ≡ at 0 C.gdeg m → at 0 (at 0c Qφ m) m′ ≡ 0 ⊎ P (at 0 gL′ m′)
        hd m′ (inj₁ z) = inj₁ z
        hd m′ (inj₂ e′) = inj₂ (cong₂ _+_ e e′)

  aq⊗ : Hyp B′ → Hyp C′ → LinHom.AugQ L.B⊗ L′.B⊗ Q⊗
  aq⊗ HB′ HC′ i l =
    trans (cong (augm L′.gdeg⊗) (trans (Qat i l) (cong (flatA gK′) Fm-gen)))
      (trans (L′.augm-flat (outer (at 0c Qθ k) (at 0c Qφ m)))
        (trans (augM-outer gK′ gL′ (at 0c Qθ k) (at 0c Qφ m))
          (trans (cong₂ _*_ (aqθ k kN) (aqφ m mM))
            (trans (if* (at 0 gK k) (at 0 C.gdeg m)) (cong (λ g → if g ==ℕ 0 then 1 else 0) (sym gi))))))
    where
    open Gen HB′ HC′ i l
    if* : ∀ a b → (if a ==ℕ 0 then 1 else 0) * (if b ==ℕ 0 then 1 else 0) ≡ (if a + b ==ℕ 0 then 1 else 0)
    if* zero    zero    = refl
    if* zero    (suc b) = refl
    if* (suc a) zero    = refl
    if* (suc a) (suc b) = refl
