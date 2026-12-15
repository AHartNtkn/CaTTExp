------------------------------------------------------------------------
-- Maps of shapes that send atoms to atoms (ledger E16, increment 5c).
--
-- `Sends θ k k′`: the map θ : S → T sends every row of the atom ⟨k⟩
-- of S (both signs, at every depth, CaTTExp.Strict.Atoms.entK) to the
-- corresponding row of the atom ⟨k′⟩ of T.
--
-- `sends-deg`: if θ sends ⟨k⟩ to ⟨k′⟩, then deg k = deg k′ (from the
-- degree check of θ; it is derived, not assumed, below).
--
-- `νM-atom`: if θ sends ⟨k⟩ to ⟨k′⟩, then the strict functor ν(θ) sends the cell ⟨k⟩ of νS to the cell ⟨k′⟩ of νT (as
-- cells, i.e. as tables of rows, CaTTExp.Strict.NuWords.ιν).
--
-- `sends⊗`: if θ sends ⟨k⟩ to ⟨k′⟩ and φ sends ⟨l⟩ to ⟨l′⟩, then
-- θ ⊗ φ sends ⟨k ⊗ l⟩ to ⟨k′ ⊗ l′⟩. The proof is
-- Steiner's atom formula (CaTTExp.Strict.TensorUnit, `Pair.entF`)
--     ⟨x ⊗ y⟩^α_d = Σ_{a ≤ d} ⟨x⟩^α_a ⊗ ⟨y⟩^{σ_a α}_{d − a}
-- on both sides, with θ ⊗ φ acting termwise as θ(u) ⊗ φ(v)
-- (CaTTExp.Strict.GrayTensor.Functor, `TF.Fm-outer`); the signs σ_a
-- depend only on deg x − a, which θ preserves. Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.AtomSend where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_; ≤-refl; ≤-trans)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_; zP)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms
open import CaTTExp.Strict.Generation using (Hyp; ≤-dec)
open import CaTTExp.Strict.Nu using (≡-cell)
open import CaTTExp.Strict.NuWords using (ιν)
open import CaTTExp.Strict.TensorBasis
open import CaTTExp.Strict.TensorUnit using (module TensorUnit; module AtomF) renaming (S to ΣS)
open import CaTTExp.Gray.Cover using (_⊎_; inj₁; inj₂)
open import CaTTExp.Strict.Cylinder using (even)
open import CaTTExp.Strict.GrayTensor.OmegaS using (Functor≈)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap; νM)
open import CaTTExp.Strict.GrayTensor.ShapeMaps
open import CaTTExp.Strict.GrayTensor.Compose using (module MapFacts)
open import CaTTExp.Strict.GrayTensor.Functor using (module TF; vec-ext)
open import CaTTExp.Strict.GrayTensor.NuFunctor using (νM-at)
open import CaTTExp.Strict.GrayTensor.AtomMap using (atAll; module AtomMapM)
open import CaTTExp.Strict.GrayTensor.Globes using (globeG; globeShape)
open import CaTTExp.Strict.GlobBasis using (module GB)

private
  ar0 : ∀ d m → d ≤ m → d + (m ∸ d) ≡ m
  ar0 zero    m       _       = refl
  ar0 (suc d) (suc m) (s≤s l) = cong suc (ar0 d m l)

  beyond : ∀ n j → n < j → Σ Nat (λ j′ → j ≡ suc (n + j′))
  beyond zero    (suc j) _       = j , refl
  beyond (suc n) (suc j) (s≤s l) with beyond n j l
  ... | j′ , refl = j′ , refl

  ==-sound : ∀ m n → (m ==ℕ n) ≡ true → m ≡ n
  ==-sound zero    zero    _ = refl
  ==-sound (suc m) (suc n) e = cong suc (==-sound m n e)

  -- a unit chain concentrated in degree j sits at a generator of degree j
  unit-prj : ∀ {m} (gs : Vec Nat m) k j → k < m → unit {m} k ≡ prj j gs (unit k) → at 0 gs k ≡ j
  unit-prj (g ∷ gs) zero    j _       e = go (g ==ℕ j) refl (hd e)
    where
    hd : ∀ {m a b} {u v : Vec Nat m} → _≡_ {A = Vec Nat (suc m)} (a ∷ u) (b ∷ v) → a ≡ b
    hd refl = refl
    go : ∀ b → (g ==ℕ j) ≡ b → 1 ≡ (if g ==ℕ j then 1 else 0) → g ≡ j
    go true  q _ = ==-sound g j q
    go false q h = ⊥-elim (sucz (trans h (cong (λ b → if b then 1 else 0) q)))
      where
      sucz : ∀ {n} → suc n ≡ 0 → ⊥
      sucz ()
  unit-prj (g ∷ gs) (suc k) j (s≤s l) e = unit-prj gs k j l (tl e)
    where
    tl : ∀ {m a b} {u v : Vec Nat m} → _≡_ {A = Vec Nat (suc m)} (a ∷ u) (b ∷ v) → u ≡ v
    tl refl = refl

------------------------------------------------------------------------
-- Sending atoms.

-- θ sends the rows of ⟨k⟩ to those of ⟨k′⟩, at every depth
Sends : ∀ {S T} (θ : ShapeMap S T) → Nat → Nat → Set
Sends {S} {T} θ k k′ =
  ∀ a → (MapFacts.f θ (fst (Atom.entK (Shape.B S) k a)) ≡ fst (Atom.entK (Shape.B T) k′ a)) ×
        (MapFacts.f θ (snd (Atom.entK (Shape.B S) k a)) ≡ snd (Atom.entK (Shape.B T) k′ a))

module _ {S T : Shape} (θ : ShapeMap S T) where
  private
    module S = Shape S
    module T = Shape T
    module AS = Atom S.B
    module AT = Atom T.B
    module DS = AS.Cells.Deg (Hyp.dd S.H) (Hyp.deg-dp S.H) (Hyp.deg-dm S.H)
    module DT = AT.Cells.Deg (Hyp.dd T.H) (Hyp.deg-dp T.H) (Hyp.deg-dm T.H)
    f = MapFacts.f θ

  -- maps of shapes preserve degrees, so atoms go to atoms of the same degree
  sends-deg : ∀ k k′ → k < S.N → k′ < T.N → Sends θ k k′ → AS.deg k ≡ AT.deg k′
  sends-deg k k′ kN k′N h =
    sym (unit-prj (Basis.gdeg T.B) k′ (AS.deg k) k′N
      (trans (sym (fst (h 0)))
        (trans (cong f (sym (prj-unit (Basis.gdeg S.B) k (AS.deg k) kN refl)))
          (trans (MapFacts.f-π θ (AS.deg k) (unit k)) (cong (prj (AS.deg k) (Basis.gdeg T.B)) (fst (h 0)))))))

  -- the same, indexed by degree
  sends-ent : ∀ k k′ → AS.deg k ≡ AT.deg k′ → Sends θ k k′ →
              ∀ j → (f (fst (AS.ent k j)) ≡ fst (AT.ent k′ j)) × (f (snd (AS.ent k j)) ≡ snd (AT.ent k′ j))
  sends-ent k k′ e h j with ≤-dec j (AS.deg k)
  ... | inj₁ l =
    subst (λ c → (f (fst c) ≡ fst (AT.ent k′ j)) × (f (snd c) ≡ snd (AT.ent k′ j))) (sym eS)
      (subst (λ c → (f (fst (AS.entK k (AS.deg k ∸ j))) ≡ fst c) × (f (snd (AS.entK k (AS.deg k ∸ j))) ≡ snd c)) (sym eT)
        (h (AS.deg k ∸ j)))
    where
    eS : AS.ent k j ≡ AS.entK k (AS.deg k ∸ j)
    eS = DS.ent-in k j (AS.deg k ∸ j) (sym (ar0 j (AS.deg k) l))
    eT : AT.ent k′ j ≡ AT.entK k′ (AS.deg k ∸ j)
    eT = DT.ent-in k′ j (AS.deg k ∸ j) (trans (sym e) (sym (ar0 j (AS.deg k) l)))
  ... | inj₂ l with beyond (AS.deg k) j l
  ...   | j′ , refl =
    subst (λ c → (f (fst c) ≡ fst (AT.ent k′ (suc (AS.deg k + j′)))) × (f (snd c) ≡ snd (AT.ent k′ (suc (AS.deg k + j′))))) (sym (DS.ent-out k j′))
      (subst (λ c → (f 0c ≡ fst c) × (f 0c ≡ snd c)) (sym eT) (lin-0 (ShapeMap.Q θ) , lin-0 (ShapeMap.Q θ)))
    where
    eT : AT.ent k′ (suc (AS.deg k + j′)) ≡ (0c , 0c)
    eT = trans (cong (λ d → AT.ent k′ (suc (d + j′))) e) (DT.ent-out k′ j′)

  -- ν(θ) sends the cell ⟨k⟩ to the cell ⟨k′⟩
  νM-atom : ∀ k k′ (kN : k < S.N) (k′N : k′ < T.N) (kL : AS.deg k ≤ len S) (k′L : AT.deg k′ ≤ len T) →
            Sends θ k k′ →
            Functor≈.F (νM {S} {T} θ) (ιν S.B S.H (len S) (k , kN , kL)) ≡ ιν T.B T.H (len T) (k′ , k′N , k′L)
  νM-atom k k′ kN k′N kL k′L h =
    ≡-cell (adc T.B) (len T)
      (vec-ext (zP (chainMon T.N)) _ _ λ j jl →
        trans (νM-at {S} {T} θ (ιν S.B S.H (len S) (k , kN , kL)) j jl)
          (trans (cong₂ _,_ (cong (λ c → f (fst c)) (A j)) (cong (λ c → f (snd c)) (A j)))
            (trans (cong₂ _,_ (fst (sends-ent k k′ e h j)) (snd (sends-ent k k′ e h j)))
                   (sym (atAll T.B T.H (len T) k′ k′N k′L j)))))
    where
    e = sends-deg k k′ kN k′N h
    A : ∀ j → at (zP (chainMon S.N)) (fst (ιν S.B S.H (len S) (k , kN , kL))) j ≡ AS.ent k j
    A = atAll S.B S.H (len S) k kN kL


------------------------------------------------------------------------
-- Tensors of maps send tensors of atoms to tensors of atoms.

module Send⊗ {S S′ T T′ : Shape} (θ : ShapeMap S S′) (φ : ShapeMap T T′)
             (k k′ l l′ : Nat) (kN : k < Shape.N S) (k′N : k′ < Shape.N S′) (lM : l < Shape.N T) (l′M : l′ < Shape.N T′)
             (sk : Sends θ k k′) (sl : Sends φ l l′) where
  private
    module S  = Shape S
    module S′ = Shape S′
    module T  = Shape T
    module T′ = Shape T′
    gK  = Basis.gdeg S.B
    gK′ = Basis.gdeg S′.B
    module P  = TensorUnit.Pair S.B T.B S.H T.H S.dgp S.dgm T.dgp T.dgm k l kN lM
    module P′ = TensorUnit.Pair S′.B T′.B S′.H T′.H S′.dgp S′.dgm T′.dgp T′.dgm k′ l′ k′N l′M
    module M  = TensorM θ φ
    fθ = MapFacts.f θ
    fφ = MapFacts.f φ
    ek = sends-deg θ k k′ kN k′N sk

    Fm-S : ∀ (g : Nat → Mat S.N T.N) n → M.Fm (ΣS g n) ≡ ΣS (λ a → M.Fm (g a)) n
    Fm-S g zero    = M.Fm-0
    Fm-S g (suc n) = trans (M.Fm-+ (ΣS g n) (g n)) (cong (_+m M.Fm (g n)) (Fm-S g n))

    S-ext′ : ∀ {N M} (g h : Nat → Mat N M) n → (∀ a → g a ≡ h a) → ΣS g n ≡ ΣS h n
    S-ext′ g h zero    p = refl
    S-ext′ g h (suc n) p = cong₂ _+m_ (S-ext′ g h n p) (p n)

    EK : ∀ α a → fθ (P.Kx.E α a) ≡ P′.Kx.E α a
    EK true  a = snd (sk a)
    EK false a = fst (sk a)

    EL : ∀ γ c → fφ (P.Ly.E γ c) ≡ P′.Ly.E γ c
    EL true  c = snd (sl c)
    EL false c = fst (sl c)

    par= : ∀ a → P.par a ≡ P′.par a
    par= a = cong (λ d → even (d ∸ a)) ek

    Tm= : ∀ α d a → M.Fm (P.Tm α d a) ≡ P′.Tm α d a
    Tm= α d a =
      trans (TF.Fm-outer θ φ (P.Kx.E α a) (P.Ly.E (sg (P.par a) α) (d ∸ a)))
        (cong₂ outer (EK α a)
          (trans (EL (sg (P.par a) α) (d ∸ a)) (cong (λ p → P′.Ly.E (sg p α) (d ∸ a)) (par= a))))

    F= : ∀ α d → TF.f⊗ θ φ (flatA gK (P.F α d)) ≡ flatA gK′ (P′.F α d)
    F= α d =
      trans (TF.f⊗-flat θ φ (P.F α d))
        (cong (flatA gK′) (trans (Fm-S (P.Tm α d) (suc d)) (S-ext′ _ _ (suc d) (Tm= α d))))

    E⊗ : ∀ i → flatA gK (outer (unit {S.N} k) (unit {T.N} l)) ≡ unit {S.N * T.N} i →
         ∀ d → Atom.entK (Shape.B (S ⊗S T)) i d ≡ (flatA gK (P.F false d) , flatA gK (P.F true d))
    E⊗ i ei d = P.entF i ei d

    E⊗′ : ∀ i′ → flatA gK′ (outer (unit {S′.N} k′) (unit {T′.N} l′)) ≡ unit {S′.N * T′.N} i′ →
          ∀ d → Atom.entK (Shape.B (S′ ⊗S T′)) i′ d ≡ (flatA gK′ (P′.F false d) , flatA gK′ (P′.F true d))
    E⊗′ i′ ei′ d = P′.entF i′ ei′ d

    fst⊗ : ∀ i i′ → flatA gK (outer (unit {S.N} k) (unit {T.N} l)) ≡ unit {S.N * T.N} i →
           flatA gK′ (outer (unit {S′.N} k′) (unit {T′.N} l′)) ≡ unit {S′.N * T′.N} i′ →
           ∀ d → TF.f⊗ θ φ (fst (Atom.entK (Shape.B (S ⊗S T)) i d)) ≡ fst (Atom.entK (Shape.B (S′ ⊗S T′)) i′ d)
    fst⊗ i i′ ei ei′ d =
      trans (cong (λ c → TF.f⊗ θ φ (fst c)) (E⊗ i ei d)) (trans (F= false d) (sym (cong fst (E⊗′ i′ ei′ d))))

    snd⊗ : ∀ i i′ → flatA gK (outer (unit {S.N} k) (unit {T.N} l)) ≡ unit {S.N * T.N} i →
           flatA gK′ (outer (unit {S′.N} k′) (unit {T′.N} l′)) ≡ unit {S′.N * T′.N} i′ →
           ∀ d → TF.f⊗ θ φ (snd (Atom.entK (Shape.B (S ⊗S T)) i d)) ≡ snd (Atom.entK (Shape.B (S′ ⊗S T′)) i′ d)
    snd⊗ i i′ ei ei′ d =
      trans (cong (λ c → TF.f⊗ θ φ (snd c)) (E⊗ i ei d)) (trans (F= true d) (sym (cong snd (E⊗′ i′ ei′ d))))

  sends⊗ : ∀ i i′ → flatA gK (outer (unit {S.N} k) (unit {T.N} l)) ≡ unit {S.N * T.N} i →
           flatA gK′ (outer (unit {S′.N} k′) (unit {T′.N} l′)) ≡ unit {S′.N * T′.N} i′ →
           Sends (_⊗M_ {S} {S′} {T} {T′} θ φ) i i′
  sends⊗ i i′ ei ei′ d = fst⊗ i i′ ei ei′ d , snd⊗ i i′ ei ei′ d

------------------------------------------------------------------------
-- The map ι : λDⁿ → S of an atom sends the top atom of the globe to ⟨k⟩.

module SendsGlobe (S : Shape) (k : Nat) (kN : k < Shape.N S) where
  private
    module S = Shape S
    module AS = Atom S.B
    module DS = AS.Cells.Deg (Hyp.dd S.H) (Hyp.deg-dp S.H) (Hyp.deg-dm S.H)
    n = AS.deg k
    G = globeG n
    module AG = Atom (GB.basis G)
    module DG = AG.Cells.Deg (Hyp.dd (GB.hyp G)) (Hyp.deg-dp (GB.hyp G)) (Hyp.deg-dm (GB.hyp G))
    module I = AtomMapM S k kN
    module FS = AtomF S.B S.H S.dgp S.dgm k kN
    module FG = AtomF (GB.basis G) (GB.hyp G) (Shape.dgp (globeShape n)) (Shape.dgm (globeShape n)) I.τ I.τN

    ∸+ : ∀ a m → a ≤ m → (m ∸ a) + a ≡ m
    ∸+ zero    zero    _       = refl
    ∸+ zero    (suc m) _       = cong suc (∸+ zero m z≤n)
    ∸+ (suc a) (suc m) (s≤s l) = trans (+-suc (m ∸ a) a) (cong suc (∸+ a m l))
      where
      +-suc : ∀ x y → x + suc y ≡ suc (x + y)
      +-suc zero    y = refl
      +-suc (suc x) y = cong suc (+-suc x y)

    ∸≤ : ∀ a b → a ∸ b ≤ a
    ∸≤ zero    zero    = z≤n
    ∸≤ zero    (suc b) = z≤n
    ∸≤ (suc a) zero    = ≤-refl _
    ∸≤ (suc a) (suc b) = ≤-trans (∸≤ a b) (sucr a)
      where
      sucr : ∀ a → a ≤ suc a
      sucr zero    = z≤n
      sucr (suc a) = s≤s (sucr a)

  sendsι : Sends I.ι I.τ k
  sendsι a with ≤-dec a n
  ... | inj₁ l =
    trans (cong (λ c → MapFacts.f I.ι (fst c)) (sym eG)) (trans (fst (I.rowsτ (n ∸ a) (∸≤ n a))) (cong fst eS)) ,
    trans (cong (λ c → MapFacts.f I.ι (snd c)) (sym eG)) (trans (snd (I.rowsτ (n ∸ a) (∸≤ n a))) (cong snd eS))
    where
    eG : AG.ent I.τ (n ∸ a) ≡ AG.entK I.τ a
    eG = DG.ent-in I.τ (n ∸ a) a (trans I.deg-τ (sym (∸+ a n l)))
    eS : AS.ent k (n ∸ a) ≡ AS.entK k a
    eS = DS.ent-in k (n ∸ a) a (sym (∸+ a n l))
  ... | inj₂ l with beyond n a l
  ...   | j , refl =
    trans (cong (λ c → MapFacts.f I.ι (fst c)) zG) (trans (lin-0 I.Q) (sym (cong fst (FS.zX j)))) ,
    trans (cong (λ c → MapFacts.f I.ι (snd c)) zG) (trans (lin-0 I.Q) (sym (cong snd (FS.zX j))))
    where
    zG : AG.entK I.τ (suc (n + j)) ≡ (0c , 0c)
    zG = trans (cong (λ d → AG.entK I.τ (suc (d + j))) (sym I.deg-τ)) (FG.zX j)

------------------------------------------------------------------------
-- For atoms ⟨k⟩ of S and ⟨l⟩ of T, ν(ι_k ⊗ ι_l) sends the top atom of
-- λDⁿ ⊗ λDᵐ to the atom ⟨k ⊗ l⟩ of S ⊗ T.

module SendsGlobePair (S T : Shape) (k l : Nat) (kN : k < Shape.N S) (lM : l < Shape.N T) where
  private
    module Ik = AtomMapM S k kN
    module Il = AtomMapM T l lM
    Gk = globeShape (Atom.deg (Shape.B S) k)
    Gl = globeShape (Atom.deg (Shape.B T) l)

  ιk : ShapeMap Gk S
  ιk = Ik.ι

  ιl : ShapeMap Gl T
  ιl = Il.ι

  sendsιι : ∀ i₀ i →
            flatA (Basis.gdeg (Shape.B Gk)) (outer (unit {Shape.N Gk} Ik.τ) (unit {Shape.N Gl} Il.τ)) ≡ unit {Shape.N Gk * Shape.N Gl} i₀ →
            flatA (Basis.gdeg (Shape.B S)) (outer (unit {Shape.N S} k) (unit {Shape.N T} l)) ≡ unit {Shape.N S * Shape.N T} i →
            Sends (_⊗M_ {Gk} {S} {Gl} {T} ιk ιl) i₀ i
  sendsιι i₀ i e₀ e =
    Send⊗.sends⊗ ιk ιl Ik.τ k Il.τ l Ik.τN kN Il.τN lM (SendsGlobe.sendsι S k kN) (SendsGlobe.sendsι T l lM) i₀ i e₀ e

  νιι-top : ∀ i₀ i (i₀N : i₀ < Shape.N Gk * Shape.N Gl) (iN : i < Shape.N S * Shape.N T)
              (i₀L : Atom.deg (Shape.B (Gk ⊗S Gl)) i₀ ≤ len (Gk ⊗S Gl)) (iL : Atom.deg (Shape.B (S ⊗S T)) i ≤ len (S ⊗S T)) →
            flatA (Basis.gdeg (Shape.B Gk)) (outer (unit {Shape.N Gk} Ik.τ) (unit {Shape.N Gl} Il.τ)) ≡ unit {Shape.N Gk * Shape.N Gl} i₀ →
            flatA (Basis.gdeg (Shape.B S)) (outer (unit {Shape.N S} k) (unit {Shape.N T} l)) ≡ unit {Shape.N S * Shape.N T} i →
            Functor≈.F (νM {Gk ⊗S Gl} {S ⊗S T} (_⊗M_ {Gk} {S} {Gl} {T} ιk ιl))
                       (ιν (Shape.B (Gk ⊗S Gl)) (Shape.H (Gk ⊗S Gl)) (len (Gk ⊗S Gl)) (i₀ , i₀N , i₀L))
            ≡ ιν (Shape.B (S ⊗S T)) (Shape.H (S ⊗S T)) (len (S ⊗S T)) (i , iN , iL)
  νιι-top i₀ i i₀N iN i₀L iL e₀ e =
    νM-atom (_⊗M_ {Gk} {S} {Gl} {T} ιk ιl) i₀ i i₀N iN i₀L iL (sendsιι i₀ i e₀ e)
