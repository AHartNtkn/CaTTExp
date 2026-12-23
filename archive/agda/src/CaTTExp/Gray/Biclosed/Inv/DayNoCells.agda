------------------------------------------------------------------------
-- Ledger C5b′: the model 𝔖̂ (Steiner/DayModel.dayModel ob) does not
-- carry the cell structure Inv/CellStr for every valuation ob of the
-- object variables: for one valuation (P below) it has none.  No
-- postulates.
--
-- In 𝔖̂ an object variable is valued by an arbitrary setoid presheaf on
-- Steiner codes, and a 1-cell at gap 0 of ([] ▸ obj 0) is an operation
-- (D¹ ▸ obj 0), i.e. a natural family on y(λD¹).  A presheaf need not
-- have composites of its composable 1-cells: that is a gluing (Segal)
-- condition along λD¹ ∨ λD¹, which nerves satisfy and arbitrary
-- presheaves do not.
--
-- The witness: P is the union of two edges of the square □ = λD¹ ⊗ λD¹,
-- the bottom edge (0,0) → (1,0) and the right edge (1,0) → (1,1), as a
-- sub-presheaf of y(□): an element at K is a map K → λD¹ tagged with an
-- edge, and two elements are equal when their composites into □ are.
-- The cells x (bottom edge) and y (right edge) are composable, but any
-- cell z with ∂⁻z = ∂⁻x and ∂⁺z = ∂⁺y would be a map λD¹ → □ through
-- one edge joining (0,0) to (1,1); its top element lies in one of the
-- two edges, and either face then contradicts the matrix entries.
--
-- `no-cellstr`: with every object variable valued as P, there is no
-- CellStr for dayModel.  Only the fields T-vc, vc-src and vc-tgt are
-- used, so even composition of 1-cells fails.
------------------------------------------------------------------------
open import CaTTExp.Prelude using (Nat)
open import CaTTExp.Gray.Biclosed.Steiner.Codes using (FB)

module CaTTExp.Gray.Biclosed.Inv.DayNoCells (nmFB : Nat → FB) where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Syntax
open import CaTTExp.Gray.Biclosed.Model using (Model; dsrc) renaming (D to Dg)
open import CaTTExp.Gray.Biclosed.Steiner.Codes using (Code; AC; globe)
open import CaTTExp.Gray.Biclosed.Steiner.Globe using (GCell; top; src; tgt)
open import CaTTExp.Gray.Biclosed.Steiner.Sum using (fz)
open import CaTTExp.Gray.Biclosed.Steiner.Arith using (*-zero; _*_)
open import CaTTExp.Gray.Biclosed.RowSem using (CellAt; cellAt)
import CaTTExp.Gray.Biclosed.Inv.CellStr as CS
open import CaTTExp.Gray.Biclosed.Steiner.Psh nmFB
open import CaTTExp.Gray.Biclosed.Steiner.PshOps nmFB
open import CaTTExp.Gray.Biclosed.Steiner.GlobeMaps nmFB using (G; d0)
open import CaTTExp.Gray.Biclosed.Steiner.Sem nmFB
open import CaTTExp.Gray.Biclosed.Steiner.DayModel nmFB

------------------------------------------------------------------------
-- The square and its two edges.

Sq : Code
Sq = G 1 ++ G 1

-- ι false: the bottom edge x ↦ (x, 0); ι true: the right edge x ↦ (1, x)
ι : Bool → Map (G 1) Sq
ι false = idMap (G 1) ⊗ₘ d0 false
ι true  = d0 true ⊗ₘ idMap (G 1)

------------------------------------------------------------------------
-- The presheaf P: the union of the two edges, inside y(□).

PU : Set
PU = Σ Code (λ K → Bool × Map K (G 1))

emb : PU → Σ Code (λ K → Map K Sq)
emb (K , b , f) = K , (ι b ∘M f)

data _∼P_ : PU → PU → Set where
  pm : ∀ {K b b′} {f f′ : Map K (G 1)} → (ι b ∘M f) ≈M (ι b′ ∘M f′) → (K , b , f) ∼P (K , b′ , f′)

private
  resP′ : ∀ {K₁ K₂ K′} → Maybe (K₂ ≡ K′) → Map K₁ K₂ → Bool → Map K′ (G 1) → PU
  resP′ {K₁} (just refl) g b f = K₁ , b , (f ∘M g)
  resP′      nothing     g b f = G 1 , false , idMap (G 1)

resP : ∀ {K₁ K₂} → Map K₁ K₂ → PU → PU
resP {K₂ = K₂} g (K′ , b , f) = resP′ (decCode K₂ K′) g b f

resP-at : ∀ {K₁ K} (g : Map K₁ K) b (f : Map K (G 1)) → resP g (K , b , f) ≡ (K₁ , b , (f ∘M g))
resP-at {K = K} g b f = cong (λ m → resP′ m g b f) (decCode-refl K)

private
  ∼P-≡ : ∀ {x y} → x ≡ y → x ∼P y
  ∼P-≡ {K , b , f} refl = pm ≈M-refl

  ∼P-trans : ∀ {x y z} → x ∼P y → y ∼P z → x ∼P z
  ∼P-trans (pm e) (pm e′) = pm (≈M-trans _ e e′)

  assoc-step : ∀ {K₁ K} b b′ (f : Map K (G 1)) (f′ : Map K (G 1)) (g g′ : Map K₁ K) →
               (ι b ∘M f) ≈M (ι b′ ∘M f′) → g ≈M g′ → (ι b ∘M (f ∘M g)) ≈M (ι b′ ∘M (f′ ∘M g′))
  assoc-step b b′ f f′ g g′ e eg =
    ≈M-trans ((ι b ∘M f) ∘M g) (≈M-sym (∘M-assoc (ι b) f g))
    (≈M-trans ((ι b′ ∘M f′) ∘M g′) (∘M-cong e eg) (∘M-assoc (ι b′) f′ g′))

  rcongP : ∀ {K₁ K₂} {g g′ : Map K₁ K₂} {x x′} → g ≈M g′ → x ∼P x′ → resP g x ∼P resP g′ x′
  rcongP {K₂ = K₂} {g} {g′} eg (pm {K} {b} {b′} {f} {f′} e) = go (decCode K₂ K)
    where go : (m : Maybe (K₂ ≡ K)) → resP′ m g b f ∼P resP′ m g′ b′ f′
          go (just refl) = pm (assoc-step b b′ f f′ g g′ e eg)
          go nothing     = pm ≈M-refl

P : Psh
P = record
  { U = PU
  ; At = λ K x → fst x ≡ K
  ; _∼_ = _∼P_
  ; ∼-refl = ∼P-≡ refl
  ; ∼-sym = λ { (pm e) → pm (≈M-sym e) }
  ; ∼-trans = ∼P-trans
  ; res = resP
  ; res-cong = rcongP
  ; At-res = λ { g {K , b , f} refl → cong fst (resP-at g b f) }
  ; At-∼ = λ { (pm _) a → a }
  ; res-id = λ { {K} {.K , b , f} refl → ∼P-trans (∼P-≡ (resP-at (idMap K) b f)) (pm (∘M-cong ≈M-refl (∘M-idr f))) }
  ; res-∘ = λ { {K} {L} {M} f g {.M , b , h} refl →
      ∼P-trans (∼P-≡ (resP-at (g ∘M f) b h))
      (∼P-trans (pm (∘M-cong ≈M-refl (≈M-sym (∘M-assoc h g f))))
      (∼P-trans (∼P-≡ (sym (resP-at f b (h ∘M g)))) (∼P-≡ (cong (resP f) (sym (resP-at g b h)))))) }
  ; def = G 1 , false , idMap (G 1)
  }

------------------------------------------------------------------------
-- The valuation, and two composable 1-cells x (bottom) and y (right).

ob : Nat → Psh
ob _ = P

open Sem ob
open DayModel ob using (dayModel; δv)

D1 : Fm
D1 = Dg 1

M₁ : MTy
M₁ = (D1 ∷ []) ▸ obj 0

private
  pinv : ∀ {K b b′} {f f′ : Map K (G 1)} → (K , b , f) ∼P (K , b′ , f′) → (ι b ∘M f) ≈M (ι b′ ∘M f′)
  pinv (pm e) = e

  ylift : ∀ b {w w′ : Σ Code (λ K → Map K (G 1))} → _∼_ (yP (G 1)) w w′ → (fst w , b , snd w) ∼P (fst w′ , b , snd w′)
  ylift b {K , f} {K′ , f′} e with yst (G 1) e
  ... | refl = pm (∘M-cong ≈M-refl (yinv (G 1) e))

-- the operation (D¹ ▸ obj 0) of an edge: an element (K , h) of y(λD¹) goes to h on that edge
module Edge (b : Bool) where
  eraw : List Code → List Uni → PU
  eraw Ks []      = def P
  eraw Ks (u ∷ _) = fst (co D1 u) , b , snd (co D1 u)

  eAt : ∀ Ks us → AtL (D1 ∷ []) Ks us → At P (concat Ks) (eraw Ks us)
  eAt Ks us a with AtL-one a
  ... | one K (_ , (_ , h)) refl refl (refl , refl) = trans (cong fst (co-id D1 (K , h))) (sym (++-[] K))

  ecg : ∀ Ks us vs → AtL (D1 ∷ []) Ks us → AtL (D1 ∷ []) Ks vs → us ∼L vs → eraw Ks us ∼P eraw Ks vs
  ecg Ks us vs a a′ e with AtL-one a | AtL-one a′
  ... | one K u refl refl _ | one _ v _ refl _ = ylift b (co-cong D1 (fst e))

  ent : ∀ {Ks′ Ks} (hs : Maps Ks′ Ks) us → AtL (D1 ∷ []) Ks us →
        eraw Ks′ (resL hs us) ∼P resP (⊗s hs) (eraw Ks us)
  ent hs us a with AtL-one a
  ent {K′ ∷ []} (h ∷ []) _ a | one K (_ , (_ , f)) refl refl (refl , refl) =
    ∼P-trans (∼P-≡ (cong (λ w → fst w , b , snd w) (trans (co-id D1 (res (yP (G 1)) h (K , f))) (yres (G 1) h f))))
    (∼P-trans (∼P-≡ (sym (resP-at h b f)))
    (∼P-trans (rcongP (≈M-sym (⊗-unitʳ h)) (∼P-≡ refl))
              (∼P-≡ (trans (res-cast P (++-[] K′) (++-[] K) (h ⊗ₘ idMap []) (K , b , f))
                           (cong (λ w → resP (h ⊗ₘ idMap []) (fst w , b , snd w)) (sym (co-id D1 (K , f))))))))

  edge : Val
  edge = mk M₁ eraw (ok eAt ecg ent)

x y : Val
x = Edge.edge false
y = Edge.edge true

open CS dayModel using (CellStr) renaming (∂ to ∂c)
open CellStr

M₀ : MTy
M₀ = [] ▸ obj 0

cx : CellAt dayModel 1 0 M₀ x
cx = cellAt [] [] refl refl refl

cy : CellAt dayModel 1 0 M₀ y
cy = cellAt [] [] refl refl refl

private
  s1 : Slot (D1 ∷ []) 0 (Dg 1)
  s1 = slot [] [] refl refl

  ≈-raw : ∀ {M r r′ o o′} → mk M r o ≈ mk M r′ o′ → ∀ Ks us → AtL (ins M) Ks us → _∼_ ⟦ out M ⟧ (r Ks us) (r′ Ks us)
  ≈-raw (≈c h) = h

  -- the α-face of a cell (D¹ ▸ obj 0) is its value at the point d0 α
  face≈ : ∀ {r r′} {o : Ok M₁ r} {o′ : Ok M₁ r′} α β →
          pc (mk M₁ r o) 0 (δv α 0) ≈ pc (mk M₁ r′ o′) 0 (δv β 0) →
          r ([] ∷ []) ((D1 , ([] , d0 α)) ∷ []) ∼P r′ ([] ∷ []) ((D1 , ([] , d0 β)) ∷ [])
  face≈ {o = o} {o′} α β e =
    ≈-raw (≈-trans (≈-sym (≈-≡ (pc-just o (Val.vok (δv α 0)) 0 s1))) (≈-trans e (≈-≡ (pc-just o′ (Val.vok (δv β 0)) 0 s1))))
          [] [] tt

  faces≈ : ∀ {r r′} {o : Ok M₁ r} {o′ : Ok M₁ r′} α β →
           r ([] ∷ []) ((D1 , ([] , d0 α)) ∷ []) ∼P r′ ([] ∷ []) ((D1 , ([] , d0 β)) ∷ []) →
           pc (mk M₁ r o) 0 (δv α 0) ≈ pc (mk M₁ r′ o′) 0 (δv β 0)
  faces≈ {o = o} {o′} α β h =
    ≈-trans (≈-≡ (pc-just o (Val.vok (δv α 0)) 0 s1))
    (≈-trans (≈c H) (≈-sym (≈-≡ (pc-just o′ (Val.vok (δv β 0)) 0 s1))))
    where
      H : ∀ Ks us → AtL [] Ks us → _ ∼P _
      H Ks us a with AtL-nil a
      ... | refl , refl = h

  eface : ∀ b α → Edge.eraw b ([] ∷ []) ((D1 , ([] , d0 α)) ∷ []) ≡ ([] , b , d0 α)
  eface b α = cong (λ w → fst w , b , snd w) (co-id D1 ([] , d0 α))

  -- the two edges meet at (1, 0)
  meet : (ι false ∘M d0 true) ≈M (ι true ∘M d0 false)
  meet = ≈m λ { tt (a , (c , tt)) → pe a c }
    where
      pe : ∀ a c → mat (ι false ∘M d0 true) tt (a , (c , tt)) ≡ mat (ι true ∘M d0 false) tt (a , (c , tt))
      pe top     top     = refl
      pe top     (src fz) = refl
      pe top     (tgt fz) = refl
      pe (src fz) top     = refl
      pe (src fz) (src fz) = refl
      pe (src fz) (tgt fz) = refl
      pe (tgt fz) top     = refl
      pe (tgt fz) (src fz) = refl
      pe (tgt fz) (tgt fz) = refl

xy-comp : ∂c true 0 0 x ≈ ∂c false 0 0 y
xy-comp = faces≈ {r = Edge.eraw false} {r′ = Edge.eraw true} {o = Val.vok x} {o′ = Val.vok y} true false (∼P-trans (∼P-≡ (eface false true)) (∼P-trans (pm meet) (∼P-≡ (sym (eface true false)))))

------------------------------------------------------------------------
-- No cell joins (0,0) to (1,1).

private
  z3 : ∀ a b c → a * 0 + (b * 0 + (c * 0 + 0)) ≡ 0
  z3 a b c rewrite *-zero a | *-zero b | *-zero c = refl

  -- a point on the right edge is not (0,0)
  right≠ : ∀ (q : Map [] (G 1)) → (ι true ∘M q) ≈M (ι false ∘M d0 false) → ⊥
  right≠ q e with trans (sym (z3 (mat q tt (top , tt)) (mat q tt (src fz , tt)) (mat q tt (tgt fz , tt)))) (≈mat e tt (src fz , (src fz , tt)))
  ... | ()

  -- a point on the bottom edge is not (1,1)
  bottom≠ : ∀ (q : Map [] (G 1)) → (ι false ∘M q) ≈M (ι true ∘M d0 true) → ⊥
  bottom≠ q e with trans (sym (z3 (mat q tt (top , tt)) (mat q tt (src fz , tt)) (mat q tt (tgt fz , tt)))) (≈mat e tt (tgt fz , (tgt fz , tt)))
  ... | ()

  cell1 : ∀ {z} → CellAt dayModel 1 0 M₀ z → z ∶ M₁
  cell1 (cellAt [] [] refl refl t) = t
  cell1 (cellAt [] (_ ∷ _) () _ _)
  cell1 (cellAt (_ ∷ _) _ _ () _)

  u₁ : Uni
  u₁ = D1 , (G 1 , idMap (G 1))

  a₁ : AtL (D1 ∷ []) (G 1 ∷ []) (u₁ ∷ [])
  a₁ = (refl , refl) , tt

  -- the faces of a cell are restrictions of its top element
  topface : ∀ {r} (o : Ok M₁ r) α →
            r ([] ∷ []) ((D1 , ([] , d0 α)) ∷ []) ∼P resP (d0 α ⊗ₘ idMap []) (r (G 1 ∷ []) (u₁ ∷ []))
  topface {r} o α =
    ∼P-trans (vcong o ([] ∷ []) _ _ ((refl , refl) , tt) (AtL-res (D1 ∷ []) (d0 α ∷ []) (u₁ ∷ []) a₁)
                    (∼u (∼-trans (yP (G 1)) (yeq (G 1) (≈M-sym (∘M-idl (d0 α)))) (∼-≡ (yP (G 1)) (sym (yres (G 1) (d0 α) (idMap (G 1)))))) , tt))
             (vnat o (d0 α ∷ []) (u₁ ∷ []) a₁)

  at-res : ∀ α b (f : Map (G 1) (G 1)) →
           resP (d0 α ⊗ₘ idMap []) (G 1 , b , f) ≡ ([] , b , (f ∘M (d0 α ⊗ₘ idMap [])))
  at-res α b f = resP-at (d0 α ⊗ₘ idMap []) b f

  joins′ : ∀ b (f : Map (G 1) (G 1)) →
           ([] , b , (f ∘M (d0 false ⊗ₘ idMap []))) ∼P ([] , false , d0 false) →
           ([] , b , (f ∘M (d0 true ⊗ₘ idMap []))) ∼P ([] , true , d0 true) → ⊥
  joins′ true  f e⁻ e⁺ = right≠ (f ∘M (d0 false ⊗ₘ idMap [])) (pinv {K = []} {b = true} {b′ = false} {f = f ∘M (d0 false ⊗ₘ idMap [])} {f′ = d0 false} e⁻)
  joins′ false f e⁻ e⁺ = bottom≠ (f ∘M (d0 true ⊗ₘ idMap [])) (pinv {K = []} {b = false} {b′ = true} {f = f ∘M (d0 true ⊗ₘ idMap [])} {f′ = d0 true} e⁺)

  joins : ∀ (e : PU) → fst e ≡ G 1 →
          resP (d0 false ⊗ₘ idMap []) e ∼P ([] , false , d0 false) →
          resP (d0 true ⊗ₘ idMap []) e ∼P ([] , true , d0 true) → ⊥
  joins (K , b , f) refl e⁻ e⁺ =
    joins′ b f (subst (λ w → w ∼P ([] , false , d0 false)) (at-res false b f) e⁻)
               (subst (λ w → w ∼P ([] , true , d0 true)) (at-res true b f) e⁺)

  key : ∀ (z : Val) → z ∶ M₁ → ∂c false 0 0 z ≈ ∂c false 0 0 x → ∂c true 0 0 z ≈ ∂c true 0 0 y → ⊥
  key (mk .M₁ r o) refl e⁻ e⁺ =
    joins (r (G 1 ∷ []) (u₁ ∷ [])) (vAt o (G 1 ∷ []) (u₁ ∷ []) a₁)
      (∼P-trans (∼P-sym (topface o false)) (∼P-trans (face≈ {r = r} {r′ = Edge.eraw false} {o = o} {o′ = Val.vok x} false false e⁻) (∼P-≡ (eface false false))))
      (∼P-trans (∼P-sym (topface o true)) (∼P-trans (face≈ {r = r} {r′ = Edge.eraw true} {o = o} {o′ = Val.vok y} true true e⁺) (∼P-≡ (eface true true))))
    where
      ∼P-sym : ∀ {a b} → a ∼P b → b ∼P a
      ∼P-sym (pm e) = pm (≈M-sym e)

------------------------------------------------------------------------
-- The theorem.

no-cellstr : CellStr → ⊥
no-cellstr C =
  key (vc C 0 0 x y) (cell1 (T-vc C {j = 0} {m = 0} cx cy xy-comp))
      (vc-src C cx cy xy-comp) (vc-tgt C cx cy xy-comp)
