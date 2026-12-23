------------------------------------------------------------------------
-- Atom maps between globular shapes send generators to generators
-- (ledger E16, increment 5d, first step).
--
-- For a globular presentation D (CaTTExp.Strict.GlobBasis.GData), the
-- rows of the atoms of its faces are rows of the atom one step up
-- (`GFace`): ⟨s x⟩ at depth a is (⟨x⟩⁻ at depth a+1, and on the other
-- side ⟨x⟩⁻ at depth 1 for a = 0, ⟨x⟩⁺ at depth a+1 above), by the
-- globularity equations s s = s t, t s = t t.
--
-- `Descent`: so a map of shapes θ : globS D₁ → globS D₂ that sends the
-- atom ⟨x⟩ to ⟨x′⟩ (`AtomSend.Sends`) sends ⟨s x⟩ to ⟨s x′⟩ and ⟨t x⟩
-- to ⟨t x′⟩.
--
-- `reach`: every generator of the globe λDⁿ other than the top one is
-- a face (s or t) of a generator one degree higher.
--
-- `Images`: hence, for maps θ, θ′ : λDᵈ → globS D₂ that both send the
-- top atom to ⟨k⟩, every generator a of λDᵈ is sent by both to one
-- common atom ⟨a′⟩ of globS D₂ (`img`), and θ, θ′ agree on all chains
-- (`agree`). Nothing is postulated.
------------------------------------------------------------------------
module CaTTExp.Strict.GrayTensor.GlobSends where

open import CaTTExp.Prelude
open import CaTTExp.Strict.Omega using (_≤_; z≤n; s≤s; _<_; ≤-refl; ≤-trans)
open import CaTTExp.Strict.Tables using (Vec; []; _∷_)
open import CaTTExp.Strict.FreeADC
open import CaTTExp.Strict.Atoms
open import CaTTExp.Strict.GlobBasis using (GData; module GB; Σg)
open import CaTTExp.Strict.GlobAtoms using (module GA)
open import CaTTExp.Gray.Cover using (_⊎_; inj₁; inj₂)
open import CaTTExp.Strict.GrayTensor.Shape
open import CaTTExp.Strict.GrayTensor.ShapeNu using (ShapeMap)
open import CaTTExp.Strict.GrayTensor.Compose using (module MapFacts; _∘M_; module CompM)
open import CaTTExp.Strict.GrayTensor.Functor using (vec-ext)
open import CaTTExp.Strict.GrayTensor.Assoc using (lin-unit)
open import CaTTExp.Strict.GrayTensor.Globes using (globeG; globeShape; globe-deg)
open import CaTTExp.Strict.GrayTensor.AtomSend using (Sends; sends-deg)

private
  1≤0 : 1 ≤ 0 → ⊥
  1≤0 ()

  ∸c-00 : ∀ {m} → 0c {m} ∸c 0c ≡ 0c
  ∸c-00 {zero}  = refl
  ∸c-00 {suc m} = cong (0 ∷_) ∸c-00

  -- move an equation f L′ ≡ R′ along L ≡ L′ and R ≡ R′
  along : ∀ {A B : Set} (f : A → B) {L L′ : A} {R R′ : B} → L ≡ L′ → R ≡ R′ → f L′ ≡ R′ → f L ≡ R
  along f eL eR h = trans (cong f eL) (trans h (sym eR))

------------------------------------------------------------------------
-- Rows of the atoms of faces.

module GFace (D : GData) where
  open GData D
  private
    module A = Atom (GB.basis D)

  -- below a point every row vanishes
  pt-zero : ∀ p → p < N → gd p ≡ 0 → ∀ b → A.entK p (suc b) ≡ (0c , 0c)
  pt-zero p pN e zero    = subst (λ d → A.entK p (suc d) ≡ (0c , 0c)) e (GA.entK-bot D p pN)
  pt-zero p pN e (suc b) =
    trans (cong A.step (pt-zero p pN e b))
      (cong₂ _,_ (trans (cong₂ _∸c_ (lin-0 (Basis.bminus (GB.basis D))) (lin-0 (Basis.bplus (GB.basis D)))) ∸c-00)
                 (trans (cong₂ _∸c_ (lin-0 (Basis.bplus (GB.basis D))) (lin-0 (Basis.bminus (GB.basis D)))) ∸c-00))

  module _ (x : Nat) (xN : x < N) (p : 1 ≤ gd x) where
    private
      cl = GB.claim D x xN p
      sN′ = sN x xN p
      tN′ = tN x xN p

    fs : ∀ a → fst (A.entK (s x) a) ≡ fst (A.entK x (suc a))
    fs a = sym (cong fst (cl a))

    ss0 : snd (A.entK (s x) 0) ≡ fst (A.entK x 1)
    ss0 = sym (cong fst (cl 0))

    ts : ∀ a → snd (A.entK (t x) a) ≡ snd (A.entK x (suc a))
    ts a = sym (cong snd (cl a))

    ft0 : fst (A.entK (t x) 0) ≡ snd (A.entK x 1)
    ft0 = sym (cong snd (cl 0))

    private
      goS : ∀ g → gd x ≡ g → ∀ b → snd (A.entK (s x) (suc b)) ≡ snd (A.entK x (suc (suc b)))
      goS zero          e b = ⊥-elim (1≤0 (subst (1 ≤_) e p))
      goS (suc zero)    e b =
        trans (cong snd (pt-zero (s x) sN′ (trans (ds x xN p) (cong (_∸ 1) e)) b))
          (sym (trans (cong snd (cl (suc b))) (cong snd (pt-zero (t x) tN′ (trans (dt x xN p) (cong (_∸ 1) e)) b))))
      goS (suc (suc g)) e b =
        trans (cong snd (GB.claim D (s x) sN′ ps b))
          (trans (cong (λ y → snd (A.entK y b)) (gtt x xN p2))
            (sym (trans (cong snd (cl (suc b))) (cong snd (GB.claim D (t x) tN′ pt b)))))
        where
        p2 : 2 ≤ gd x
        p2 = subst (2 ≤_) (sym e) (s≤s (s≤s z≤n))
        ps : 1 ≤ gd (s x)
        ps = subst (1 ≤_) (sym (trans (ds x xN p) (cong (_∸ 1) e))) (s≤s z≤n)
        pt : 1 ≤ gd (t x)
        pt = subst (1 ≤_) (sym (trans (dt x xN p) (cong (_∸ 1) e))) (s≤s z≤n)

      goT : ∀ g → gd x ≡ g → ∀ b → fst (A.entK (t x) (suc b)) ≡ fst (A.entK x (suc (suc b)))
      goT zero          e b = ⊥-elim (1≤0 (subst (1 ≤_) e p))
      goT (suc zero)    e b =
        trans (cong fst (pt-zero (t x) tN′ (trans (dt x xN p) (cong (_∸ 1) e)) b))
          (sym (trans (cong fst (cl (suc b))) (cong fst (pt-zero (s x) sN′ (trans (ds x xN p) (cong (_∸ 1) e)) b))))
      goT (suc (suc g)) e b =
        trans (cong fst (GB.claim D (t x) tN′ pt b))
          (trans (cong (λ y → fst (A.entK y b)) (sym (gss x xN p2)))
            (sym (trans (cong fst (cl (suc b))) (cong fst (GB.claim D (s x) sN′ ps b)))))
        where
        p2 : 2 ≤ gd x
        p2 = subst (2 ≤_) (sym e) (s≤s (s≤s z≤n))
        ps : 1 ≤ gd (s x)
        ps = subst (1 ≤_) (sym (trans (ds x xN p) (cong (_∸ 1) e))) (s≤s z≤n)
        pt : 1 ≤ gd (t x)
        pt = subst (1 ≤_) (sym (trans (dt x xN p) (cong (_∸ 1) e))) (s≤s z≤n)

    ssS : ∀ b → snd (A.entK (s x) (suc b)) ≡ snd (A.entK x (suc (suc b)))
    ssS = goS (gd x) refl

    ftS : ∀ b → fst (A.entK (t x) (suc b)) ≡ fst (A.entK x (suc (suc b)))
    ftS = goT (gd x) refl

------------------------------------------------------------------------
-- Sending faces.

module Descent (D₁ D₂ : GData) (L₁ L₂ : Nat)
               (lim₁ : ∀ i → i < GData.N D₁ → GData.gd D₁ i < L₁) (lim₂ : ∀ i → i < GData.N D₂ → GData.gd D₂ i < L₂)
               (θ : ShapeMap (globS D₁ L₁ lim₁) (globS D₂ L₂ lim₂)) where
  private
    module D₁ = GData D₁
    module D₂ = GData D₂
    module F₁ = GFace D₁
    module F₂ = GFace D₂
    f = MapFacts.f θ

  -- θ preserves the degree of a sent generator
  gd-sent : ∀ x x′ → x < D₁.N → x′ < D₂.N → Sends θ x x′ → D₂.gd x′ ≡ D₁.gd x
  gd-sent x x′ xN x′N h =
    trans (sym (GB.gdeg-at D₂ x′ x′N)) (trans (sym (sends-deg θ x x′ xN x′N h)) (GB.gdeg-at D₁ x xN))

  module _ (x x′ : Nat) (xN : x < D₁.N) (x′N : x′ < D₂.N) (p : 1 ≤ D₁.gd x) (h : Sends θ x x′) where
    private
      p′ : 1 ≤ D₂.gd x′
      p′ = subst (1 ≤_) (sym (gd-sent x x′ xN x′N h)) p

    sends-s : Sends θ (D₁.s x) (D₂.s x′)
    sends-s zero    = along f (F₁.fs x xN p 0) (F₂.fs x′ x′N p′ 0) (fst (h 1)) ,
                      along f (F₁.ss0 x xN p) (F₂.ss0 x′ x′N p′) (fst (h 1))
    sends-s (suc b) = along f (F₁.fs x xN p (suc b)) (F₂.fs x′ x′N p′ (suc b)) (fst (h (suc (suc b)))) ,
                      along f (F₁.ssS x xN p b) (F₂.ssS x′ x′N p′ b) (snd (h (suc (suc b))))

    sends-t : Sends θ (D₁.t x) (D₂.t x′)
    sends-t zero    = along f (F₁.ft0 x xN p) (F₂.ft0 x′ x′N p′) (snd (h 1)) ,
                      along f (F₁.ts x xN p 0) (F₂.ts x′ x′N p′ 0) (snd (h 1))
    sends-t (suc b) = along f (F₁.ftS x xN p b) (F₂.ftS x′ x′N p′ b) (fst (h (suc (suc b)))) ,
                      along f (F₁.ts x xN p (suc b)) (F₂.ts x′ x′N p′ (suc b)) (snd (h (suc (suc b))))

    sN-sent : D₂.s x′ < D₂.N
    sN-sent = D₂.sN x′ x′N p′

    tN-sent : D₂.t x′ < D₂.N
    tN-sent = D₂.tN x′ x′N p′

------------------------------------------------------------------------
-- Every non-top generator of a globe is a face one degree down.

Up : GData → Nat → Set
Up D a = Σ Nat λ b → (b < GData.N D) × (1 ≤ GData.gd D b) × (GData.gd D b ≡ suc (GData.gd D a)) ×
                     ((GData.s D b ≡ a) ⊎ (GData.t D b ≡ a))

private
  <ℕ-sound : ∀ m n → (m <ℕ n) ≡ true → m < n
  <ℕ-sound zero    (suc n) e = s≤s z≤n
  <ℕ-sound (suc m) (suc n) e = s≤s (<ℕ-sound m n e)
  <ℕ-sound zero    zero    ()
  <ℕ-sound (suc m) zero    ()

  <ℕ-complete : ∀ m n → m < n → (m <ℕ n) ≡ true
  <ℕ-complete zero    (suc n) _       = refl
  <ℕ-complete (suc m) (suc n) (s≤s l) = <ℕ-complete m n l

  ≤-of-not< : ∀ m n → (m <ℕ n) ≡ false → n ≤ m
  ≤-of-not< m       zero    _ = z≤n
  ≤-of-not< zero    (suc n) ()
  ≤-of-not< (suc m) (suc n) e = s≤s (≤-of-not< m n e)

  ≤-antisym : ∀ {m n} → m ≤ n → n ≤ m → m ≡ n
  ≤-antisym z≤n     z≤n     = refl
  ≤-antisym (s≤s a) (s≤s b) = cong suc (≤-antisym a b)

module ReachΣ (D : GData) (top : Nat) (l0 : 0 < GData.N D) (g0 : GData.gd D 0 ≡ 0)
              (ih : ∀ a → a < GData.N D → (a ≡ top) ⊎ Up D a) where
  private
    module D = GData D
    module E = GData (Σg D)

  private
    gd1 : E.gd 1 ≡ 1
    gd1 rewrite <ℕ-complete 0 D.N l0 = cong suc g0

    s1 : E.s 1 ≡ 0
    s1 rewrite g0 = refl

    t1 : E.t 1 ≡ suc D.N
    t1 rewrite g0 = refl

    one : 1 < E.N
    one = s≤s (s≤s z≤n)

    in-gd : ∀ k → k < D.N → E.gd (suc k) ≡ suc (D.gd k)
    in-gd k l rewrite <ℕ-complete k D.N l = refl

    in-s : ∀ b → 1 ≤ D.gd b → E.s (suc b) ≡ suc (D.s b)
    in-s b p with D.gd b
    ... | suc _ = refl

    in-t : ∀ b → 1 ≤ D.gd b → E.t (suc b) ≡ suc (D.t b)
    in-t b p with D.gd b
    ... | suc _ = refl

    lift : ∀ k → k < D.N → Up D k → Up (Σg D) (suc k)
    lift k kN (b , bN , pb , eb , st) =
      suc b , s≤s (≤-trans bN (sucr D.N)) ,
      subst (1 ≤_) (sym (in-gd b bN)) (s≤s z≤n) ,
      trans (in-gd b bN) (trans (cong suc eb) (cong suc (sym (in-gd k kN)))) ,
      side st
      where
      sucr : ∀ a → a ≤ suc a
      sucr zero    = z≤n
      sucr (suc a) = s≤s (sucr a)
      side : (D.s b ≡ k) ⊎ (D.t b ≡ k) → (E.s (suc b) ≡ suc k) ⊎ (E.t (suc b) ≡ suc k)
      side (inj₁ e) = inj₁ (trans (in-s b pb) (cong suc e))
      side (inj₂ e) = inj₂ (trans (in-t b pb) (cong suc e))

  reachΣ : ∀ a → a < E.N → (a ≡ suc top) ⊎ Up (Σg D) a
  reachΣ zero    _       = inj₂ (1 , one , subst (1 ≤_) (sym gd1) (s≤s z≤n) , gd1 , inj₁ s1)
  reachΣ (suc k) (s≤s l) = split (k <ℕ D.N) refl
    where
    split : ∀ bo → (k <ℕ D.N) ≡ bo → (suc k ≡ suc top) ⊎ Up (Σg D) (suc k)
    split true  e = go (ih k kN)
      where
      kN = <ℕ-sound k D.N e
      go : (k ≡ top) ⊎ Up D k → (suc k ≡ suc top) ⊎ Up (Σg D) (suc k)
      go (inj₁ q) = inj₁ (cong suc q)
      go (inj₂ u) = inj₂ (lift k kN u)
    split false e = inj₂ (1 , one , subst (1 ≤_) (sym gd1) (s≤s z≤n) , trans gd1 (cong suc (sym gdN)) , inj₂ (trans t1 (cong suc (sym kN))))
      where
      pred≤ : ∀ {a b} → suc a ≤ suc b → a ≤ b
      pred≤ (s≤s q) = q
      kN : k ≡ D.N
      kN = ≤-antisym (pred≤ l) (≤-of-not< k D.N e)
      gdN : E.gd (suc k) ≡ 0
      gdN rewrite e = refl

reach : ∀ n a → a < GData.N (globeG n) → (a ≡ n) ⊎ Up (globeG n) a
reach zero    zero    _ = inj₁ refl
reach zero    (suc a) (s≤s ())
reach (suc n) a l = ReachΣ.reachΣ (globeG n) n (zero< n) (gd0 n) (reach n) a l
  where
  zero< : ∀ n → 0 < GData.N (globeG n)
  zero< zero    = s≤s z≤n
  zero< (suc n) = s≤s z≤n
  gd0 : ∀ n → GData.gd (globeG n) 0 ≡ 0
  gd0 zero    = refl
  gd0 (suc n) = refl

------------------------------------------------------------------------
-- Images of generators under maps out of a globe.

module Images (d : Nat) (D₂ : GData) (L₂ : Nat) (lim₂ : ∀ i → i < GData.N D₂ → GData.gd D₂ i < L₂)
              (θ θ′ : ShapeMap (globeShape d) (globS D₂ L₂ lim₂))
              (k : Nat) (kN : k < GData.N D₂) (hθ : Sends θ d k) (hθ′ : Sends θ′ d k) where
  private
    G = globeG d
    module G = GData G
    module D₂ = GData D₂
    module Dθ  = Descent G D₂ (suc d) L₂ (λ i l → s≤s (globe-deg d i l)) lim₂ θ
    module Dθ′ = Descent G D₂ (suc d) L₂ (λ i l → s≤s (globe-deg d i l)) lim₂ θ′

    ∸-step : ∀ m g → suc g ≤ m → m ∸ suc g < m ∸ g
    ∸-step (suc m) zero    _       = s≤s (≤-refl′ m)
      where
      ≤-refl′ : ∀ m → m ∸ 0 ≤ m
      ≤-refl′ zero    = z≤n
      ≤-refl′ (suc m) = s≤s (≤-refl′ m)
    ∸-step (suc m) (suc g) (s≤s l) = ∸-step m g l

    <-≤ : ∀ {a b c} → a < b → b < suc c → a < c
    <-≤ p (s≤s q) = ≤-trans p q

  Img : Nat → Set
  Img a = Σ Nat λ a′ → (a′ < D₂.N) × Sends θ a a′ × Sends θ′ a a′

  private
    go : ∀ fuel a → a < G.N → d ∸ G.gd a < fuel → Img a
    go zero    a aN ()
    go (suc fl) a aN lt = step (reach d a aN)
      where
      step : (a ≡ d) ⊎ Up G a → Img a
      step (inj₁ refl) = k , kN , hθ , hθ′
      step (inj₂ (b , bN , pb , eb , st)) = face st
        where
        ra : d ∸ G.gd b < fl
        ra = <-≤ (subst (λ g → d ∸ g < d ∸ G.gd a) (sym eb)
                    (∸-step d (G.gd a) (subst (_≤ d) eb (globe-deg d b bN)))) lt
        ib = go fl b bN ra
        b′ = fst ib
        b′N = fst (snd ib)
        hb = fst (snd (snd ib))
        hb′ = snd (snd (snd ib))
        face : (G.s b ≡ a) ⊎ (G.t b ≡ a) → Img a
        face (inj₁ refl) = D₂.s b′ , Dθ.sN-sent b b′ bN b′N pb hb , Dθ.sends-s b b′ bN b′N pb hb , Dθ′.sends-s b b′ bN b′N pb hb′
        face (inj₂ refl) = D₂.t b′ , Dθ.tN-sent b b′ bN b′N pb hb , Dθ.sends-t b b′ bN b′N pb hb , Dθ′.sends-t b b′ bN b′N pb hb′

    fuel< : ∀ a → d ∸ a < suc d
    fuel< a = s≤s (∸≤ d a)
      where
      ∸≤ : ∀ m a → m ∸ a ≤ m
      ∸≤ zero    zero    = z≤n
      ∸≤ zero    (suc a) = z≤n
      ∸≤ (suc m) zero    = s≤s (∸≤ m zero)
      ∸≤ (suc m) (suc a) = ≤-trans (∸≤ m a) (sucr m)
        where
        sucr : ∀ m → m ≤ suc m
        sucr zero    = z≤n
        sucr (suc m) = s≤s (sucr m)

  -- the common image of every generator
  img : ∀ a → a < G.N → Img a
  img a aN = go (suc d) a aN (fuel< (G.gd a))

  -- θ and θ′ agree on all chains
  agree : ∀ c → MapFacts.f θ c ≡ MapFacts.f θ′ c
  agree c = cong (lin c) Qeq
    where
    Qeq : ShapeMap.Q θ ≡ ShapeMap.Q θ′
    Qeq = vec-ext 0c (ShapeMap.Q θ) (ShapeMap.Q θ′) λ a aN →
      let ia = img a aN in
      trans (sym (lin-unit a aN (ShapeMap.Q θ)))
        (trans (fst (fst (snd (snd ia)) 0)) (trans (sym (fst (snd (snd (snd ia)) 0))) (lin-unit a aN (ShapeMap.Q θ′))))

------------------------------------------------------------------------
-- Sending composes.

sends-∘ : ∀ {S T U} (ψ : ShapeMap T U) (θ : ShapeMap S T) a b c → Sends θ a b → Sends ψ b c → Sends (_∘M_ {S} {T} {U} ψ θ) a c
sends-∘ {S} ψ θ a b c hθ hψ j =
  trans (CompM.lin-Qc ψ θ (fst (Atom.entK (Shape.B S) a j))) (trans (cong (MapFacts.f ψ) (fst (hθ j))) (fst (hψ j))) ,
  trans (CompM.lin-Qc ψ θ (snd (Atom.entK (Shape.B S) a j))) (trans (cong (MapFacts.f ψ) (snd (hθ j))) (snd (hψ j)))
