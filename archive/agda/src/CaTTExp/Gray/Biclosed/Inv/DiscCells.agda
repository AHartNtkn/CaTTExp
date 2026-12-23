------------------------------------------------------------------------
-- Non-vacuity of the strictly-invertible reading of inv (ledger C5b):
-- the discrete model with thin globes (DiscModel.agda) carries the
-- cell structure of Inv/CellStr.agda, and in it invertible cells need
-- not be identities.
--
-- In DiscModel a cell of dimension k ≥ 1 at gap g is an operation with
-- a two-element input {0, 1} in slot g; its 0-dimensional faces are the
-- operations obtained by fixing that input to 0 resp. 1, and its higher
-- faces have the same values.  So its hom ω-category of cells is the
-- codiscrete groupoid on the 0-cells, with only identities above
-- dimension 1:
--   x ∘₀ y      takes x's values at 0 and y's values at 1     (spl)
--   x ∘ⱼ y = x  for j ≥ 1 (composable cells then agree)
--   x⁻¹         swaps 0 and 1 for a 1-cell                     (flp)
--   x⁻¹ = x     above dimension 1
-- Every cell is invertible (allInv), which gives the fields Inv-whS,
-- Inv-arg, Inv-r and Inv-rinv at once.  No postulates.
------------------------------------------------------------------------
module CaTTExp.Gray.Biclosed.Inv.DiscCells where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Syntax
open import CaTTExp.Gray.Biclosed.ListOps
open import CaTTExp.Gray.Biclosed.Rows using (H; B; rgap; leq)
open import CaTTExp.Gray.Biclosed.ListLemmas using (++-assoc; ++-[]; length-++; take-drop; drop; map-++; concatIns-++)
open import CaTTExp.Gray.Biclosed.Model
open import CaTTExp.Gray.Biclosed.Disc
open import CaTTExp.Gray.Biclosed.DiscModel
open import CaTTExp.Gray.Biclosed.ModelFacts discModel
  using (Args; []; _∷_; Args-++; cmpFrom; T-cmpFrom; whS; T-whS; degen; T-degen; retype)
open import CaTTExp.Gray.Biclosed.RowSem discModel
  using (CellAt; cellAt; face-cell; rS; rinvS; T-rS; T-rinvS)
import CaTTExp.Gray.Biclosed.Inv.CellStr as CS
open CS discModel using (IsInv; iv; ivC; ivS; ivT; ivL; ivR; ∂; ∂^)

------------------------------------------------------------------------
-- Discreteness: related inputs are equal, so typing needs no
-- monotonicity argument

LeL-eq : ∀ {Fs us vs} → InL Fs us → InL Fs vs → LeL Fs us vs → us ≡ vs
LeL-eq []       []         []       = refl
LeL-eq {F ∷ Fs} {u ∷ us} {v ∷ vs} (q ∷ qs) (q′ ∷ qs′) (l ∷ ls) =
  cong₂ _∷_ (leC-eq (fmC F) u v q q′ l) (LeL-eq qs qs′ ls)

mkTy : ∀ v M → prof v ≡ M → (∀ {us} → InL (ins M) us → IF (out M) (ap v us)) → v ∶ᵥ M
mkTy v M e tin′ =
  tyd e tin′ (λ {us} {vs} q q′ l → subst (λ z → LF (out M) (ap v us) (ap v z)) (LeL-eq q q′ l)
                                         (leC-refl (fmC (out M)) (ap v us) (tin′ q)))

-- equality of typed operations, pointwise
≈-typed : ∀ {x y M} → x ∶ᵥ M → y ∶ᵥ M → (∀ {ws} → InL (ins M) ws → ap x ws ≡ ap y ws) → x ≈ᵥ y
≈-typed {x} {y} {M} tx ty h =
  ≈-intro (trans (tprof tx) (sym (tprof ty))) (λ ws q → h (subst (λ N → InL (ins N) ws) (tprof tx) q))

-- ... with one input slot singled out
≈-slot : ∀ {x y P X Q Z} → x ∶ᵥ ((P ++ X ∷ Q) ▸ Z) → y ∶ᵥ ((P ++ X ∷ Q) ▸ Z) →
         (∀ {as u cs} → InL P as → IF X u → InL Q cs → ap x (as ++ u ∷ cs) ≡ ap y (as ++ u ∷ cs)) → x ≈ᵥ y
≈-slot {x} {y} {P} {X} {Q} tx ty h = ≈-typed tx ty go
  where
  go : ∀ {ws} → InL (P ++ X ∷ Q) ws → ap x ws ≡ ap y ws
  go q with InL-split P q
  ... | sp2 a (u ∷ cs) refl ia (iu ∷ ic) = h ia iu ic

-- ... with the inputs cut at a gap
≈-gap : ∀ {x y P Q Z} → x ∶ᵥ ((P ++ Q) ▸ Z) → y ∶ᵥ ((P ++ Q) ▸ Z) →
        (∀ {as cs} → InL P as → InL Q cs → ap x (as ++ cs) ≡ ap y (as ++ cs)) → x ≈ᵥ y
≈-gap {x} {y} {P} {Q} tx ty h = ≈-typed tx ty go
  where
  go : ∀ {ws} → InL (P ++ Q) ws → ap x ws ≡ ap y ws
  go q with InL-split P q
  ... | sp2 a cs refl ia ic = h ia ic

------------------------------------------------------------------------
-- The values of a slot of a globe Dᵏ⁺¹

b2n : Bool → Nat
b2n true  = 1
b2n false = 0

bit : ∀ k {u} → IF (D (suc k)) u → Σ Bool (λ b → u ≡ nat (b2n b))
bit k {u} q with inC-nat _ u q
... | zero , refl , _       = false , refl
... | suc zero , refl , _   = true , refl
... | suc (suc p) , refl , ()

IF-bit : ∀ k b → IF (D (suc k)) (nat (b2n b))
IF-bit k true  = tt
IF-bit k false = tt

------------------------------------------------------------------------
-- Evaluating faces and degeneracies

apδ : ∀ α n {u} → IF (D (suc n)) u → ap (δV α (suc n)) (u ∷ []) ≡ u
apδ α n {u} q with inC-nat _ u q
... | p , refl , _ = cong (λ z → nat (unNat z)) (co-id (D (suc n)) (nat p) q)

apσ : ∀ n {u} → IF (D (suc (suc n))) u → ap (σV (suc n)) (u ∷ []) ≡ u
apσ n {u} q with inC-nat _ u q
... | p , refl , _ = cong (λ z → nat (unNat z)) (co-id (D (suc (suc n))) (nat p) q)

ev-face0 : ∀ {x P Q Z as cs} α i → x ∶ᵥ ((P ++ D 1 ∷ Q) ▸ Z) → i ≡ length P → InL P as → InL Q cs →
           ap (pcV x i (δV α 0)) (as ++ cs) ≡ ap x (as ++ nat (b2n α) ∷ cs)
ev-face0 {x} {P} {Q} {Z} {as} {cs} true  i tx e ia ic =
  evPC {P = P} {Y = D 1} {Q = Q} {Z = Z} {Xs = []} {as = as} {bs = []} {cs = cs} tx (T-δV true 0) e ia [] ic
ev-face0 {x} {P} {Q} {Z} {as} {cs} false i tx e ia ic =
  evPC {P = P} {Y = D 1} {Q = Q} {Z = Z} {Xs = []} {as = as} {bs = []} {cs = cs} tx (T-δV false 0) e ia [] ic

ev-face : ∀ {x P Q Z as u cs} α n i → x ∶ᵥ ((P ++ D (suc (suc n)) ∷ Q) ▸ Z) → i ≡ length P →
          InL P as → IF (D (suc n)) u → InL Q cs →
          ap (pcV x i (δV α (suc n))) (as ++ u ∷ cs) ≡ ap x (as ++ u ∷ cs)
ev-face {x} {P} {Q} {Z} {as} {u} {cs} α n i tx e ia iu ic =
  trans (evPC {P = P} {Y = D (suc (suc n))} {Q = Q} {Z = Z} {Xs = D (suc n) ∷ []} {as = as} {bs = u ∷ []} {cs = cs}
              tx (T-δV α (suc n)) e ia (iu ∷ []) ic)
        (cong (λ z → ap x (as ++ z ∷ cs)) (apδ α n iu))

ev-degen0 : ∀ {w P Q Z as u cs} i → w ∶ᵥ ((P ++ Q) ▸ Z) → i ≡ length P → InL P as → IF (D 1) u → InL Q cs →
            ap (degen 0 i w) (as ++ u ∷ cs) ≡ ap w (as ++ cs)
ev-degen0 {w} {P} {Q} {Z} {as} {u} {cs} .(length P) tw refl ia iu ic =
  trans (evPC {P = P} {Y = D 0} {Q = Q} {Z = Z} {Xs = D 1 ∷ []} {as = as} {bs = u ∷ []} {cs = cs}
              (T-unCV {P = P} {c = cpt} {Q = Q} tw) (T-σV 0) refl ia (iu ∷ []) ic)
        (evUn {c = cpt} {P = P} {Q = Q} tw ia tt ic)

ev-degen : ∀ {w P Q Z as u cs} n i → w ∶ᵥ ((P ++ D (suc n) ∷ Q) ▸ Z) → i ≡ length P →
           InL P as → IF (D (suc (suc n))) u → InL Q cs →
           ap (degen (suc n) i w) (as ++ u ∷ cs) ≡ ap w (as ++ u ∷ cs)
ev-degen {w} {P} {Q} {Z} {as} {u} {cs} n i tw e ia iu ic =
  trans (evPC {P = P} {Y = D (suc n)} {Q = Q} {Z = Z} {Xs = D (suc (suc n)) ∷ []} {as = as} {bs = u ∷ []} {cs = cs}
              tw (T-σV (suc n)) e ia (iu ∷ []) ic)
        (cong (λ z → ap w (as ++ z ∷ cs)) (apσ n iu))

------------------------------------------------------------------------
-- Composition along a 0-dimensional boundary, and the inverse of a
-- 1-cell

isZ : U → Bool
isZ u = unNat u ==ℕ 0

spl : Nat → Val → Val → Val
spl g x y = mk (prof x) (λ us → if isZ (hdU (drop g us)) then ap x us else ap y us)

flipU : U → U
flipU u = if isZ u then nat 1 else nat 0

flp : Nat → Val → Val
flp g x = mk (prof x) (λ us → ap x (take g us ++ flipU (hdU (drop g us)) ∷ drop (suc g) us))

ifP : ∀ {A : Set} (P : A → Set) b {a c} → P a → P c → P (if b then a else c)
ifP P true  pa pc′ = pa
ifP P false pa pc′ = pc′

ev-spl : ∀ g x y {M ws} → prof x ≡ M → InL (ins M) ws →
         ap (spl g x y) ws ≡ (if isZ (hdU (drop g ws)) then ap x ws else ap y ws)
ev-spl g x y refl q = ap-ty (spl g x y) q

cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′} →
        a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
cong₃ f refl refl refl = refl

ev-spl-at : ∀ x y {P X Q Z as u cs} i → prof x ≡ ((P ++ X ∷ Q) ▸ Z) → i ≡ length P →
            InL P as → IF X u → InL Q cs →
            ap (spl i x y) (as ++ u ∷ cs) ≡ (if isZ u then ap x (as ++ u ∷ cs) else ap y (as ++ u ∷ cs))
ev-spl-at x y {P} {X} {Q} {Z} {as} {u} {cs} i e refl ia iu ic =
  trans (ev-spl (length P) x y e (InL-++ ia (iu ∷ ic)))
        (subst (λ k → (if isZ (hdU (drop k (as ++ u ∷ cs))) then ap x (as ++ u ∷ cs) else ap y (as ++ u ∷ cs))
                      ≡ (if isZ u then ap x (as ++ u ∷ cs) else ap y (as ++ u ∷ cs)))
               (InL-len ia)
               (cong (λ l → if isZ (hdU l) then ap x (as ++ u ∷ cs) else ap y (as ++ u ∷ cs)) (drop-len as (u ∷ cs))))

ev-flp : ∀ x {P X Q Z as u cs} i → prof x ≡ ((P ++ X ∷ Q) ▸ Z) → i ≡ length P →
         InL P as → IF X u → InL Q cs → ap (flp i x) (as ++ u ∷ cs) ≡ ap x (as ++ flipU u ∷ cs)
ev-flp x {P} {X} {Q} {Z} {as} {u} {cs} i refl refl ia iu ic =
  trans (ap-ty (flp (length P) x) (InL-++ ia (iu ∷ ic)))
  (subst (λ k → ap x (take k (as ++ u ∷ cs) ++ flipU (hdU (drop k (as ++ u ∷ cs))) ∷ drop (suc k) (as ++ u ∷ cs))
                ≡ ap x (as ++ flipU u ∷ cs))
         (InL-len ia)
         (cong₃ (λ a d b → ap x (a ++ flipU (hdU d) ∷ b))
                (take-len as (u ∷ cs)) (drop-len as (u ∷ cs)) (drop-suc-len as u cs)))

------------------------------------------------------------------------
-- Cells in canonical form

canon : ∀ {k g M x} → CellAt k g M x → x ∶ᵥ ((take g (ins M) ++ dsrc k ++ drop g (ins M)) ▸ out M)
canon {k} {.(length pre)} {M} (cellAt pre post sp refl ty) =
  retypeV ty (cong₂ (λ a b → (a ++ dsrc k ++ b) ▸ out M) (sym e₁) (sym e₂))
  where
  e₁ : take (length pre) (ins M) ≡ pre
  e₁ = trans (cong (take (length pre)) (sym sp)) (take-len pre post)
  e₂ : drop (length pre) (ins M) ≡ post
  e₂ = trans (cong (drop (length pre)) (sym sp)) (drop-len pre post)

lpOf : ∀ {k g M x} → CellAt k g M x → length (take g (ins M)) ≡ g
lpOf {M = M} (cellAt pre post sp refl ty) =
  cong length (trans (cong (take (length pre)) (sym sp)) (take-len pre post))

mkCell : ∀ {k k′ g M x v} → CellAt k′ g M x →
         v ∶ᵥ ((take g (ins M) ++ dsrc k ++ drop g (ins M)) ▸ out M) → CellAt k g M v
mkCell {g = g} {M = M} c tv = cellAt (take g (ins M)) (drop g (ins M)) (take-drop g (ins M)) (lpOf c) tv

T-spl : ∀ g {x y M} → x ∶ᵥ M → y ∶ᵥ M → spl g x y ∶ᵥ M
T-spl g {x} {y} {M} tx ty =
  mkTy (spl g x y) M (tprof tx)
    (λ {us} q → subst (IF (out M)) (sym (ev-spl g x y (tprof tx) q))
                  (ifP (IF (out M)) (isZ (hdU (drop g us))) (tin tx q) (tin ty q)))

T-flp : ∀ {x P k Q Z} i → x ∶ᵥ ((P ++ D (suc k) ∷ Q) ▸ Z) → i ≡ length P →
        flp i x ∶ᵥ ((P ++ D (suc k) ∷ Q) ▸ Z)
T-flp {x} {P} {k} {Q} {Z} i tx e = mkTy (flp i x) _ (tprof tx) go
  where
  go : ∀ {us} → InL (P ++ D (suc k) ∷ Q) us → IF Z (ap (flp i x) us)
  go q with InL-split P q
  ... | sp2 a (u ∷ cs) refl ia (iu ∷ ic) =
    subst (IF Z) (sym (ev-flp x i (tprof tx) e ia iu ic))
          (tin tx (InL-++ ia (ifP (IF (D (suc k))) (isZ u) tt tt ∷ ic)))

------------------------------------------------------------------------
-- The compositions and inverses

vcD : Nat → Nat → Val → Val → Val
vcD zero    g x y = spl g x y
vcD (suc j) g x y = x

invD : Nat → Nat → Val → Val
invD zero    g x = flp g x
invD (suc n) g x = x

vc-congD : ∀ j g {x x′ y y′} → x ≈ᵥ x′ → y ≈ᵥ y′ → vcD j g x y ≈ᵥ vcD j g x′ y′
vc-congD zero g {x} {x′} {y} {y′} p q =
  ≈-intro (eprof p)
    (λ ws w → trans (ev-spl g x y refl w)
              (trans (cong₂ (λ a b → if isZ (hdU (drop g ws)) then a else b) (efn p ws) (efn q ws))
                     (sym (ev-spl g x′ y′ (sym (eprof p)) w))))
vc-congD (suc j) g p q = p

T-vcD : ∀ {j m g M x y} → CellAt (suc (m + j)) g M x → CellAt (suc (m + j)) g M y →
        ∂^ true j (suc m) g x ≈ᵥ ∂^ false j (suc m) g y →
        CellAt (suc (m + j)) g M (vcD j g x y)
T-vcD {zero} {m} {g} cx cy h = mkCell cx (T-spl g (canon cx) (canon cy))
T-vcD {suc j} cx cy h = cx

vc-srcD : ∀ {j g M x y} → CellAt (suc j) g M x → CellAt (suc j) g M y →
          ∂ true j g x ≈ᵥ ∂ false j g y → ∂ false j g (vcD j g x y) ≈ᵥ ∂ false j g x
vc-srcD {zero} {g} {M} {x} {y} cx cy h =
  ≈-gap (canon (face-cell false (T-vcD {0} {0} cx cy h))) (canon (face-cell false cx))
    (λ ia ic → trans (ev-face0 false g (T-spl g tx ty) e ia ic)
               (trans (ev-spl-at x y g (tprof tx) e ia tt ic) (sym (ev-face0 false g tx e ia ic))))
  where
  tx = canon cx
  ty = canon cy
  e = sym (lpOf cx)
vc-srcD {suc j} cx cy h = ≈ᵥ-refl

vc-tgtD : ∀ {j g M x y} → CellAt (suc j) g M x → CellAt (suc j) g M y →
          ∂ true j g x ≈ᵥ ∂ false j g y → ∂ true j g (vcD j g x y) ≈ᵥ ∂ true j g y
vc-tgtD {zero} {g} {M} {x} {y} cx cy h =
  ≈-gap (canon (face-cell true (T-vcD {0} {0} cx cy h))) (canon (face-cell true cy))
    (λ ia ic → trans (ev-face0 true g (T-spl g tx ty) e ia ic)
               (trans (ev-spl-at x y g (tprof tx) e ia tt ic) (sym (ev-face0 true g ty e ia ic))))
  where
  tx = canon cx
  ty = canon cy
  e = sym (lpOf cx)
vc-tgtD {suc j} cx cy h = h

vc-faceD : ∀ {j m g M x y} α → CellAt (suc (suc m + j)) g M x → CellAt (suc (suc m + j)) g M y →
           ∂^ true j (suc (suc m)) g x ≈ᵥ ∂^ false j (suc (suc m)) g y →
           ∂ α (suc m + j) g (vcD j g x y) ≈ᵥ vcD j g (∂ α (suc m + j) g x) (∂ α (suc m + j) g y)
vc-faceD {zero} {m} {g} {M} {x} {y} α cx cy h =
  ≈-slot (canon (face-cell α (T-vcD {0} {suc m} cx cy h)))
         (T-spl g (canon (face-cell α cx)) (canon (face-cell α cy)))
    (λ {as} {u} {cs} ia iu ic →
       trans (ev-face α (m + 0) g (T-spl g tx ty) e ia iu ic)
       (trans (ev-spl-at x y g (tprof tx) e ia iu ic)
       (sym (trans (ev-spl-at (∂ α (suc m + 0) g x) (∂ α (suc m + 0) g y) g (tprof (canon (face-cell α cx))) e ia iu ic)
                   (cong₂ (λ a b → if isZ u then a else b)
                          (ev-face α (m + 0) g tx e ia iu ic) (ev-face α (m + 0) g ty e ia iu ic))))))
  where
  tx = canon cx
  ty = canon cy
  e = sym (lpOf cx)
vc-faceD {suc j} α cx cy h = ≈ᵥ-refl

vc-unit-lD : ∀ {j g M x} → CellAt (suc j) g M x → vcD j g (degen j g (∂ false j g x)) x ≈ᵥ x
vc-unit-lD {zero} {g} {M} {x} cx = ≈-slot (T-spl g td tx) tx pw
  where
  tx = canon cx
  e = sym (lpOf cx)
  tf = canon (face-cell false cx)
  d  = degen 0 g (∂ false 0 g x)
  td = T-degen {n = 0} tf (lpOf cx)
  pw : ∀ {as u cs} → InL (take g (ins M)) as → IF (D 1) u → InL (drop g (ins M)) cs →
       ap (spl g d x) (as ++ u ∷ cs) ≡ ap x (as ++ u ∷ cs)
  pw {as} {u} {cs} ia iu ic with bit 0 {u} iu
  ... | false , refl = trans (ev-spl-at d x g (tprof td) e ia iu ic)
                       (trans (ev-degen0 g tf e ia iu ic) (ev-face0 false g tx e ia ic))
  ... | true  , refl = ev-spl-at d x g (tprof td) e ia iu ic
vc-unit-lD {suc j} {g} {M} {x} cx =
  ≈-slot (T-degen {n = suc j} tf (lpOf cx)) tx
    (λ ia iu ic → trans (ev-degen j g tf e ia iu ic) (ev-face false j g tx e ia iu ic))
  where
  tx = canon cx
  e = sym (lpOf cx)
  tf = canon (face-cell false cx)

vc-unit-rD : ∀ {j g M x} → CellAt (suc j) g M x → vcD j g x (degen j g (∂ true j g x)) ≈ᵥ x
vc-unit-rD {zero} {g} {M} {x} cx = ≈-slot (T-spl g tx td) tx pw
  where
  tx = canon cx
  e = sym (lpOf cx)
  tf = canon (face-cell true cx)
  d  = degen 0 g (∂ true 0 g x)
  td = T-degen {n = 0} tf (lpOf cx)
  pw : ∀ {as u cs} → InL (take g (ins M)) as → IF (D 1) u → InL (drop g (ins M)) cs →
       ap (spl g x d) (as ++ u ∷ cs) ≡ ap x (as ++ u ∷ cs)
  pw {as} {u} {cs} ia iu ic with bit 0 {u} iu
  ... | false , refl = ev-spl-at x d g (tprof tx) e ia iu ic
  ... | true  , refl = trans (ev-spl-at x d g (tprof tx) e ia iu ic)
                       (trans (ev-degen0 g tf e ia iu ic) (ev-face0 true g tx e ia ic))
vc-unit-rD {suc j} cx = ≈ᵥ-refl

vc-assocD : ∀ {j g M x y z} → CellAt (suc j) g M x → CellAt (suc j) g M y → CellAt (suc j) g M z →
            ∂ true j g x ≈ᵥ ∂ false j g y → ∂ true j g y ≈ᵥ ∂ false j g z →
            vcD j g (vcD j g x y) z ≈ᵥ vcD j g x (vcD j g y z)
vc-assocD {zero} {g} {M} {x} {y} {z} cx cy cz h₁ h₂ =
  ≈-slot (T-spl g (T-spl g tx ty) tz) (T-spl g tx (T-spl g ty tz)) pw
  where
  tx = canon cx
  ty = canon cy
  tz = canon cz
  e = sym (lpOf cx)
  pw : ∀ {as u cs} → InL (take g (ins M)) as → IF (D 1) u → InL (drop g (ins M)) cs →
       ap (spl g (spl g x y) z) (as ++ u ∷ cs) ≡ ap (spl g x (spl g y z)) (as ++ u ∷ cs)
  pw {as} {u} {cs} ia iu ic with bit 0 {u} iu
  ... | false , refl = trans (ev-spl-at (spl g x y) z g (tprof tx) e ia iu ic)
                       (trans (ev-spl-at x y g (tprof tx) e ia iu ic)
                              (sym (ev-spl-at x (spl g y z) g (tprof tx) e ia iu ic)))
  ... | true  , refl = trans (ev-spl-at (spl g x y) z g (tprof tx) e ia iu ic)
                       (sym (trans (ev-spl-at x (spl g y z) g (tprof tx) e ia iu ic)
                                   (ev-spl-at y z g (tprof ty) e ia iu ic)))
vc-assocD {suc j} cx cy cz h₁ h₂ = ≈ᵥ-refl

vc-degenD : ∀ {j m g M a b} → CellAt (suc (m + j)) g M a → CellAt (suc (m + j)) g M b →
            ∂^ true j (suc m) g a ≈ᵥ ∂^ false j (suc m) g b →
            vcD j g (degen (suc (m + j)) g a) (degen (suc (m + j)) g b) ≈ᵥ degen (suc (m + j)) g (vcD j g a b)
vc-degenD {zero} {m} {g} {M} {a} {b} ca cb h =
  ≈-slot (T-spl g tda tdb) (T-degen {n = suc (m + 0)} (T-spl g ta tb) (lpOf ca))
    (λ {as} {u} {cs} ia iu ic →
       trans (ev-spl-at (degen (suc (m + 0)) g a) (degen (suc (m + 0)) g b) g (tprof tda) e ia iu ic)
       (trans (cong₂ (λ p q → if isZ u then p else q)
                     (ev-degen (m + 0) g ta e ia iu ic) (ev-degen (m + 0) g tb e ia iu ic))
       (sym (trans (ev-degen (m + 0) g (T-spl g ta tb) e ia iu ic) (ev-spl-at a b g (tprof ta) e ia iu ic)))))
  where
  ta = canon ca
  tb = canon cb
  e = sym (lpOf ca)
  tda = T-degen {n = suc (m + 0)} ta (lpOf ca)
  tdb = T-degen {n = suc (m + 0)} tb (lpOf ca)
vc-degenD {suc j} ca cb h = ≈ᵥ-refl

------------------------------------------------------------------------
-- Every cell is invertible, and inverses are as chosen

allInv : ∀ {n g M x} → CellAt (suc n) g M x → IsInv vcD n g M x
allInv {zero} {g} {M} {x} cx = record
  { iv  = f
  ; ivC = mkCell cx tf
  ; ivS = ≈-gap (canon (face-cell false (mkCell {k = 1} cx tf))) (canon (face-cell true cx))
            (λ ia ic → trans (ev-face0 false g tf e ia ic)
                       (trans (ev-flp x g (tprof tx) e ia tt ic) (sym (ev-face0 true g tx e ia ic))))
  ; ivT = ≈-gap (canon (face-cell true (mkCell {k = 1} cx tf))) (canon (face-cell false cx))
            (λ ia ic → trans (ev-face0 true g tf e ia ic)
                       (trans (ev-flp x g (tprof tx) e ia tt ic) (sym (ev-face0 false g tx e ia ic))))
  ; ivL = ≈-slot (T-spl g tx tf) (T-degen {n = 0} t⁻ (lpOf cx)) ptL
  ; ivR = ≈-slot (T-spl g tf tx) (T-degen {n = 0} t⁺ (lpOf cx)) ptR
  }
  where
  tx = canon cx
  e  = sym (lpOf cx)
  f  = flp g x
  tf = T-flp g tx e
  t⁻ = canon (face-cell false cx)
  t⁺ = canon (face-cell true cx)
  ptL : ∀ {as u cs} → InL (take g (ins M)) as → IF (D 1) u → InL (drop g (ins M)) cs →
        ap (spl g x f) (as ++ u ∷ cs) ≡ ap (degen 0 g (∂ false 0 g x)) (as ++ u ∷ cs)
  ptL {as} {u} {cs} ia iu ic with bit 0 {u} iu
  ... | false , refl = trans (ev-spl-at x f g (tprof tx) e ia iu ic)
                       (sym (trans (ev-degen0 g t⁻ e ia iu ic) (ev-face0 false g tx e ia ic)))
  ... | true  , refl = trans (ev-spl-at x f g (tprof tx) e ia iu ic)
                       (trans (ev-flp x g (tprof tx) e ia iu ic)
                       (sym (trans (ev-degen0 g t⁻ e ia iu ic) (ev-face0 false g tx e ia ic))))
  ptR : ∀ {as u cs} → InL (take g (ins M)) as → IF (D 1) u → InL (drop g (ins M)) cs →
        ap (spl g f x) (as ++ u ∷ cs) ≡ ap (degen 0 g (∂ true 0 g x)) (as ++ u ∷ cs)
  ptR {as} {u} {cs} ia iu ic with bit 0 {u} iu
  ... | false , refl = trans (ev-spl-at f x g (tprof tf) e ia iu ic)
                       (trans (ev-flp x g (tprof tx) e ia iu ic)
                       (sym (trans (ev-degen0 g t⁺ e ia iu ic) (ev-face0 true g tx e ia ic))))
  ... | true  , refl = trans (ev-spl-at f x g (tprof tf) e ia iu ic)
                       (sym (trans (ev-degen0 g t⁺ e ia iu ic) (ev-face0 true g tx e ia ic)))
allInv {suc n} cx = record
  { iv = _ ; ivC = cx ; ivS = ≈ᵥ-refl ; ivT = ≈ᵥ-refl
  ; ivL = ≈ᵥ-sym (vc-unit-lD {suc n} cx) ; ivR = ≈ᵥ-sym (vc-unit-lD {suc n} cx) }

invv-≈D : ∀ {n g M x} → CellAt (suc n) g M x → (i : IsInv vcD n g M x) → invD n g x ≈ᵥ iv i
invv-≈D {zero} {g} {M} {x} cx i = ≈-slot (T-flp g tx e) ti pw
  where
  tx = canon cx
  ti = canon (ivC i)
  e  = sym (lpOf cx)
  pw : ∀ {as u cs} → InL (take g (ins M)) as → IF (D 1) u → InL (drop g (ins M)) cs →
       ap (flp g x) (as ++ u ∷ cs) ≡ ap (iv i) (as ++ u ∷ cs)
  pw {as} {u} {cs} ia iu ic with bit 0 {u} iu
  ... | false , refl = trans (ev-flp x g (tprof tx) e ia iu ic)
                       (trans (sym (ev-face0 true g tx e ia ic))
                       (trans (sym (efn (ivS i) (as ++ cs))) (ev-face0 false g ti e ia ic)))
  ... | true  , refl = trans (ev-flp x g (tprof tx) e ia iu ic)
                       (trans (sym (ev-face0 false g tx e ia ic))
                       (trans (sym (efn (ivT i) (as ++ cs))) (ev-face0 true g ti e ia ic)))
invv-≈D {suc n} {g} {M} {x} cx i =
  ≈-slot tx ti
    (λ {as} {u} {cs} ia iu ic →
       trans (sym (ev-face true n g tx e ia iu ic))
       (trans (sym (efn (ivS i) (as ++ u ∷ cs))) (ev-face false n g ti e ia iu ic)))
  where
  tx = canon cx
  ti = canon (ivC i)
  e  = sym (lpOf cx)

------------------------------------------------------------------------
-- The cell structure

discCells : CS.CellStr discModel
discCells = record
  { vc = vcD
  ; invv = invD
  ; vc-cong = vc-congD
  ; glob = λ α β n → ≈ᵥ-refl
  ; T-vc = λ {j} {m} {g} {M} {x} {y} → T-vcD {j} {m} {g} {M} {x} {y}
  ; vc-src = λ {j} {g} {M} {x} {y} → vc-srcD {j} {g} {M} {x} {y}
  ; vc-tgt = λ {j} {g} {M} {x} {y} → vc-tgtD {j} {g} {M} {x} {y}
  ; vc-face = λ {j} {m} {g} {M} {x} {y} → vc-faceD {j} {m} {g} {M} {x} {y}
  ; vc-unit-l = λ {j} {g} {M} {x} → vc-unit-lD {j} {g} {M} {x}
  ; vc-unit-r = λ {j} {g} {M} {x} → vc-unit-rD {j} {g} {M} {x}
  ; vc-assoc = λ {j} {g} {M} {x} {y} {z} → vc-assocD {j} {g} {M} {x} {y} {z}
  ; xch = λ _ _ _ _ _ _ _ _ → ≈ᵥ-refl
  ; vc-degen = λ {j} {m} {g} {M} {a} {b} → vc-degenD {j} {m} {g} {M} {a} {b}
  ; invv-≈ = λ {n} {g} {M} {x} → invv-≈D {n} {g} {M} {x}
  ; Inv-whS = λ {F} {d} {Ms₁} {Ms₂} {vs₁} {vs₂} {Z} Fty a₁ a₂ _ →
      allInv (cellAt (concatIns Ms₁) (concatIns Ms₂) refl refl (T-whS {F} {suc d} {Ms₁} {Ms₂} {vs₁} {vs₂} {Z} Fty a₁ a₂))
  ; Inv-arg = λ {F} {Ms₁} {Y} {Ms₂} {Z} {vs₁} {x} {vs₂} {Pre} {Post} {d} Fty a₁ tx a₂ _ →
      allInv (argCell {F} {Ms₁} {Y} {Ms₂} {Z} {vs₁} {x} {vs₂} {Pre} {Post} {d} Fty a₁ tx a₂)
  ; Inv-r = λ ρ bd cx _ → allInv (T-rS ρ cx)
  ; Inv-rinv = λ ρ bd cy _ → allInv (T-rinvS ρ bd cy)
  }
  where
  argCell : ∀ {F Ms₁ Y Ms₂ Z vs₁ x vs₂ Pre Post d} →
            F ∶ᵥ ((map out Ms₁ ++ Y ∷ map out Ms₂) ▸ Z) → Args vs₁ Ms₁ →
            x ∶ᵥ ((Pre ++ D (suc d) ∷ Post) ▸ Y) → Args vs₂ Ms₂ →
            CellAt (suc d) (sumIns Ms₁ + length Pre) ((concatIns Ms₁ ++ Pre ++ Post ++ concatIns Ms₂) ▸ Z)
                   (cmpFrom F 0 (vs₁ ++ x ∷ vs₂))
  argCell {F} {Ms₁} {Y} {Ms₂} {Z} {vs₁} {x} {vs₂} {Pre} {Post} {d} Fty a₁ tx a₂ =
    cellAt (concatIns Ms₁ ++ Pre) (Post ++ concatIns Ms₂)
      (++-assoc (concatIns Ms₁) Pre (Post ++ concatIns Ms₂))
      (length-++ (concatIns Ms₁) Pre)
      (retype (T-cmpFrom {P = []} {R = []} {Ms = Ms₁ ++ My ∷ Ms₂}
                 (retype Fty (cong (_▸ Z) (trans (sym (map-++ out Ms₁ (My ∷ Ms₂)))
                                                 (sym (++-[] (map out (Ms₁ ++ My ∷ Ms₂)))))))
                 (Args-++ a₁ (tx ∷ a₂)) refl)
              (cong (_▸ Z) E))
    where
    My = (Pre ++ D (suc d) ∷ Post) ▸ Y
    E : concatIns (Ms₁ ++ My ∷ Ms₂) ++ [] ≡ (concatIns Ms₁ ++ Pre) ++ dsrc (suc d) ++ Post ++ concatIns Ms₂
    E = trans (++-[] _) (trans (concatIns-++ Ms₁ (My ∷ Ms₂))
        (trans (cong (concatIns Ms₁ ++_) (trans (++-assoc Pre (dsrc (suc d) ++ Post) (concatIns Ms₂))
                                                (cong (Pre ++_) (++-assoc (dsrc (suc d)) Post (concatIns Ms₂)))))
               (sym (++-assoc (concatIns Ms₁) Pre _))))
