------------------------------------------------------------------------
-- Facts about strict invertibility in a model with cell composition
-- (Inv/CellStr.agda): identities are invertible, inverses are
-- invertible, top composites of invertible cells are invertible, and
-- whiskering an invertible cell by identities of lower cells keeps it
-- invertible.  And the collar composite used for glue: its typing,
-- faces and invertibility.  No postulates.
------------------------------------------------------------------------
open import CaTTExp.Gray.Biclosed.Model
import CaTTExp.Gray.Biclosed.Inv.CellStr as CS

module CaTTExp.Gray.Biclosed.Inv.Facts (𝔐 : Model) (𝒞 : CS.CellStr 𝔐) where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Syntax
open import CaTTExp.Gray.Biclosed.ListOps
open import CaTTExp.Gray.Biclosed.ListLemmas using (+-zero)
open Model 𝔐
open import CaTTExp.Gray.Biclosed.ModelFacts 𝔐
open import CaTTExp.Gray.Biclosed.RowSem 𝔐
open CS 𝔐
open CellStr 𝒞

Inv : Nat → Nat → MTy → V → Set
Inv = IsInv vc

------------------------------------------------------------------------
-- Congruences

∂-cong : ∀ α n g {x x′} → x ≈ x′ → ∂ α n g x ≈ ∂ α n g x′
∂-cong α n g p = pc-cong g p ≈-refl

∂^-cong : ∀ α j m g {x x′} → x ≈ x′ → ∂^ α j m g x ≈ ∂^ α j m g x′
∂^-cong α j zero    g p = p
∂^-cong α j (suc m) g p = ∂^-cong α j m g (∂-cong α (m + j) g p)

degen-cong : ∀ n g {w w′} → w ≈ w′ → degen n g w ≈ degen n g w′
degen-cong zero    g p = pc-cong g (unC-cong cpt g p) ≈-refl
degen-cong (suc n) g p = pc-cong g p ≈-refl

------------------------------------------------------------------------
-- Cells: faces, identities, iterated identities

T-degen-cell : ∀ {n g M w} → CellAt n g M w → CellAt (suc n) g M (degen n g w)
T-degen-cell (cellAt pre post sp len ty) = cellAt pre post sp len (T-degen ty len)

degen-∂ : ∀ {n g M w} α → CellAt n g M w → ∂ α n g (degen n g w) ≈ w
degen-∂ α (cellAt pre post sp len ty) = face-degen α ty len

T-lift : ∀ {j g M a} m → CellAt (suc j) g M a → CellAt (suc (m + j)) g M (lift j m g a)
T-lift zero    ca = ca
T-lift (suc m) ca = T-degen-cell (T-lift m ca)

lift-∂ : ∀ {j g M a} α m → CellAt (suc j) g M a → ∂ α (suc m + j) g (lift j (suc m) g a) ≈ lift j m g a
lift-∂ α m ca = degen-∂ α (T-lift m ca)

lift-∂^ : ∀ {j g M a} α m → CellAt (suc j) g M a → ∂^ α j (suc m) g (lift j m g a) ≈ ∂ α j g a
lift-∂^ α zero     ca = ≈-refl
lift-∂^ {j} {g} α (suc m) ca = ≈-trans (∂^-cong α j (suc m) g (lift-∂ α m ca)) (lift-∂^ α m ca)

-- faces of faces (co-globularity)
glob-cell : ∀ {n g M x} α β → CellAt (suc (suc n)) g M x →
            ∂ α n g (∂ β (suc n) g x) ≈ ∂ α n g (∂ α (suc n) g x)
glob-cell {n} {g} {M} {x} α β (cellAt pre post sp refl ty) =
  ≈-trans (pc-at (pc x (length pre) (δ β (suc n))) (δ α n) (sym (+-zero (length pre))))
  (≈-trans (seq {P = pre} {Y = D (suc (suc n))} {Q = post} {P′ = []} {X = D (suc n)} {Q′ = []}
              ty (T-δ β (suc n)) (T-δ α n))
  (≈-trans (pc-cong (length pre) ≈-refl (glob α β n))
  (≈-trans (≈-sym (seq {P = pre} {Y = D (suc (suc n))} {Q = post} {P′ = []} {X = D (suc n)} {Q′ = []}
              ty (T-δ α (suc n)) (T-δ α n)))
           (pc-at (pc x (length pre) (δ α (suc n))) (δ α n) (+-zero (length pre))))))

-- the j-dimensional faces of either face of a cell are its j-dimensional faces
∂^-glob : ∀ {j m g M x} α β → CellAt (suc (suc m + j)) g M x →
          ∂^ α j (suc m) g (∂ β (suc m + j) g x) ≈ ∂^ α j (suc (suc m)) g x
∂^-glob {j} {m} {g} α β cx = ∂^-cong α j m g (glob-cell α β cx)

------------------------------------------------------------------------
-- Iterated faces of a lower composite

∂^-vc : ∀ {j g M} m {x y} → CellAt (suc (m + j)) g M x → CellAt (suc (m + j)) g M y →
        ∂^ true j (suc m) g x ≈ ∂^ false j (suc m) g y →
        (∂^ false j (suc m) g (vc j g x y) ≈ ∂^ false j (suc m) g x) ×
        (∂^ true j (suc m) g (vc j g x y) ≈ ∂^ true j (suc m) g y)
∂^-vc zero cx cy h = vc-src cx cy h , vc-tgt cx cy h
∂^-vc {j} {g} {M} (suc m) {x} {y} cx cy h =
  go false , go true
  where
  fx : ∀ α → CellAt (suc (m + j)) g M (∂ α (suc m + j) g x)
  fx α = face-cell α cx
  fy : ∀ α → CellAt (suc (m + j)) g M (∂ α (suc m + j) g y)
  fy α = face-cell α cy
  hf : ∀ α → ∂^ true j (suc m) g (∂ α (suc m + j) g x) ≈ ∂^ false j (suc m) g (∂ α (suc m + j) g y)
  hf α = ≈-trans (∂^-glob {j} {m} true α cx) (≈-trans h (≈-sym (∂^-glob {j} {m} false α cy)))
  go : ∀ α → ∂^ α j (suc (suc m)) g (vc j g x y) ≈ ∂^ α j (suc (suc m)) g (if α then y else x)
  go false = ≈-trans (∂^-cong false j (suc m) g (vc-face false cx cy h))
                     (fst (∂^-vc m (fx false) (fy false) (hf false)))
  go true  = ≈-trans (∂^-cong true j (suc m) g (vc-face true cx cy h))
                     (snd (∂^-vc m (fx true) (fy true) (hf true)))

------------------------------------------------------------------------
-- Invertibility

inv-≈ : ∀ {n g M x x′} → x ≈ x′ → Inv n g M x → Inv n g M x′
inv-≈ {n} {g} p i = record
  { iv = iv i ; ivC = ivC i
  ; ivS = ≈-trans (ivS i) (∂-cong true n g p)
  ; ivT = ≈-trans (ivT i) (∂-cong false n g p)
  ; ivL = ≈-trans (vc-cong n g (≈-sym p) ≈-refl) (≈-trans (ivL i) (degen-cong n g (∂-cong false n g p)))
  ; ivR = ≈-trans (vc-cong n g ≈-refl (≈-sym p)) (≈-trans (ivR i) (degen-cong n g (∂-cong true n g p)))
  }

-- identities
inv-degen : ∀ {n g M w} → CellAt n g M w → Inv n g M (degen n g w)
inv-degen {n} {g} {M} {w} cw = record
  { iv = d ; ivC = cd
  ; ivS = ≈-trans (degen-∂ false cw) (≈-sym (degen-∂ true cw))
  ; ivT = ≈-trans (degen-∂ true cw) (≈-sym (degen-∂ false cw))
  ; ivL = ≈-trans (vc-cong n g e ≈-refl) (≈-trans (vc-unit-l cd) e)
  ; ivR = ≈-trans (vc-cong n g ≈-refl e′) (≈-trans (vc-unit-r cd) e′)
  }
  where
  d  = degen n g w
  cd = T-degen-cell cw
  e : d ≈ degen n g (∂ false n g d)
  e = degen-cong n g (≈-sym (degen-∂ false cw))
  e′ : d ≈ degen n g (∂ true n g d)
  e′ = degen-cong n g (≈-sym (degen-∂ true cw))

-- the inverse is invertible
inv-sym : ∀ {n g M x} → CellAt (suc n) g M x → (i : Inv n g M x) → Inv n g M (iv i)
inv-sym {n} {g} {M} {x} cx i = record
  { iv = x ; ivC = cx
  ; ivS = ≈-sym (ivT i)
  ; ivT = ≈-sym (ivS i)
  ; ivL = ≈-trans (ivR i) (degen-cong n g (≈-sym (ivS i)))
  ; ivR = ≈-trans (ivL i) (degen-cong n g (≈-sym (ivT i)))
  }

-- composites of invertible cells
inv-comp : ∀ {n g M x y} → CellAt (suc n) g M x → CellAt (suc n) g M y →
           ∂ true n g x ≈ ∂ false n g y → Inv n g M x → Inv n g M y → Inv n g M (vc n g x y)
inv-comp {n} {g} {M} {x} {y} cx cy h ix iy = record
  { iv = z′ ; ivC = cz′
  ; ivS = ≈-trans (vc-src cy′ cx′ h′) (≈-trans (ivS iy) (≈-sym (vc-tgt cx cy h)))
  ; ivT = ≈-trans (vc-tgt cy′ cx′ h′) (≈-trans (ivT ix) (≈-sym (vc-src cx cy h)))
  ; ivL =
      vc n g (vc n g x y) z′
        ≈⟨ vc-assoc cx cy cz′ h (≈-sym (≈-trans (vc-src cy′ cx′ h′) (ivS iy))) ⟩
      vc n g x (vc n g y z′)
        ≈⟨ vc-cong n g ≈-refl (≈-sym (vc-assoc cy cy′ cx′ (≈-sym (ivS iy)) h′)) ⟩
      vc n g x (vc n g (vc n g y y′) x′)
        ≈⟨ vc-cong n g ≈-refl (vc-cong n g (≈-trans (ivL iy) (degen-cong n g e₁)) ≈-refl) ⟩
      vc n g x (vc n g (degen n g (∂ false n g x′)) x′)
        ≈⟨ vc-cong n g ≈-refl (vc-unit-l cx′) ⟩
      vc n g x x′
        ≈⟨ ivL ix ⟩
      degen n g (∂ false n g x)
        ≈⟨ degen-cong n g (≈-sym (vc-src cx cy h)) ⟩
      degen n g (∂ false n g (vc n g x y)) ∎
  ; ivR =
      vc n g z′ (vc n g x y)
        ≈⟨ vc-assoc cy′ cx′ cxy h′ (≈-trans (ivT ix) (≈-sym (vc-src cx cy h))) ⟩
      vc n g y′ (vc n g x′ (vc n g x y))
        ≈⟨ vc-cong n g ≈-refl (≈-sym (vc-assoc cx′ cx cy (ivT ix) h)) ⟩
      vc n g y′ (vc n g (vc n g x′ x) y)
        ≈⟨ vc-cong n g ≈-refl (vc-cong n g (≈-trans (ivR ix) (degen-cong n g h)) ≈-refl) ⟩
      vc n g y′ (vc n g (degen n g (∂ false n g y)) y)
        ≈⟨ vc-cong n g ≈-refl (vc-unit-l cy) ⟩
      vc n g y′ y
        ≈⟨ ivR iy ⟩
      degen n g (∂ true n g y)
        ≈⟨ degen-cong n g (≈-sym (vc-tgt cx cy h)) ⟩
      degen n g (∂ true n g (vc n g x y)) ∎
  }
  where
  x′  = iv ix
  y′  = iv iy
  cx′ = ivC ix
  cy′ = ivC iy
  -- y′ then x′ compose: ∂⁺ y′ = ∂⁻ y = ∂⁺ x = ∂⁻ x′
  h′ : ∂ true n g y′ ≈ ∂ false n g x′
  h′ = ≈-trans (ivT iy) (≈-trans (≈-sym h) (≈-sym (ivS ix)))
  z′  = vc n g y′ x′
  cz′ = T-vc {m = 0} cy′ cx′ h′
  cxy = T-vc {m = 0} cx cy h
  e₁ : ∂ false n g y ≈ ∂ false n g x′
  e₁ = ≈-trans (≈-sym h) (≈-sym (ivS ix))

------------------------------------------------------------------------
-- Whiskering an invertible cell by identities of lower cells
--   x ↦ 1^(m)_a ∘_j x ∘_j 1^(m)_c   (x of dimension suc (suc m + j))

module Whisker {j m g M a c x} (ca : CellAt (suc j) g M a) (cc : CellAt (suc j) g M c)
               (cx : CellAt (suc (suc m + j)) g M x)
               (h₁ : ∂ true j g a ≈ ∂^ false j (suc (suc m)) g x)
               (h₂ : ∂^ true j (suc (suc m)) g x ≈ ∂ false j g c) where
  n = suc m + j
  A  = lift j (suc m) g a
  A′ = lift j m g a
  C  = lift j (suc m) g c
  C′ = lift j m g c
  cA = T-lift (suc m) ca
  cC = T-lift (suc m) cc
  cA′ = T-lift m ca
  cC′ = T-lift m cc

  W : V → V
  W z = vc j g (vc j g A z) C

  -- typing of W z, for any z with x's j-dimensional faces
  module At {z} (cz : CellAt (suc n) g M z)
            (k₁ : ∂^ false j (suc (suc m)) g z ≈ ∂^ false j (suc (suc m)) g x)
            (k₂ : ∂^ true j (suc (suc m)) g z ≈ ∂^ true j (suc (suc m)) g x) where
    hAz : ∂^ true j (suc (suc m)) g A ≈ ∂^ false j (suc (suc m)) g z
    hAz = ≈-trans (lift-∂^ true (suc m) ca) (≈-trans h₁ (≈-sym k₁))
    cAz = T-vc {j} {suc m} cA cz hAz
    hAzC : ∂^ true j (suc (suc m)) g (vc j g A z) ≈ ∂^ false j (suc (suc m)) g C
    hAzC = ≈-trans (snd (∂^-vc {j} (suc m) cA cz hAz))
           (≈-trans k₂ (≈-trans h₂ (≈-sym (lift-∂^ false (suc m) cc))))
    cW = T-vc {j} {suc m} cAz cC hAzC
    -- the faces of W z are the whiskered faces of z
    face : ∀ α → ∂ α n g (W z) ≈ vc j g (vc j g A′ (∂ α n g z)) C′
    face α =
      ≈-trans (vc-face {j} {m} α cAz cC hAzC)
      (vc-cong j g (≈-trans (vc-face {j} {m} α cA cz hAz) (vc-cong j g (lift-∂ α m ca) ≈-refl)) (lift-∂ α m cc))

  -- the inverse of x has x's j-dimensional faces
  module Inverse (ix : Inv n g M x) where
    x′  = iv ix
    cx′ = ivC ix
    k₁ : ∂^ false j (suc (suc m)) g x′ ≈ ∂^ false j (suc (suc m)) g x
    k₁ = ≈-trans (∂^-cong false j (suc m) g (ivS ix)) (∂^-glob {j} {m} false true cx)
    k₂ : ∂^ true j (suc (suc m)) g x′ ≈ ∂^ true j (suc (suc m)) g x
    k₂ = ≈-trans (∂^-cong true j (suc m) g (ivT ix)) (∂^-glob {j} {m} true false cx)

  open At cx ≈-refl ≈-refl public

  -- whiskering keeps x invertible
  inv-W : Inv n g M x → Inv n g M (W x)
  inv-W ix = record
    { iv = W x′ ; ivC = I.cW
    ; ivS = ≈-trans (I.face false) (≈-trans (cg (ivS ix)) (≈-sym (face true)))
    ; ivT = ≈-trans (I.face true) (≈-trans (cg (ivT ix)) (≈-sym (face false)))
    ; ivL = two x x′ cx cx′ (≈-sym (ivS ix)) ≈-refl ≈-refl k₁ k₂ (ivL ix) false ≈-refl
    ; ivR = two x′ x cx′ cx (ivT ix) k₁ k₂ ≈-refl ≈-refl (ivR ix) true ≈-refl
    }
    where
    open Inverse ix
    module I = At cx′ k₁ k₂
    cg : ∀ {u u′} → u ≈ u′ → vc j g (vc j g A′ u) C′ ≈ vc j g (vc j g A′ u′) C′
    cg p = vc-cong j g (vc-cong j g ≈-refl p) ≈-refl
    AA : vc n g A A ≈ A
    AA = ≈-trans (vc-cong n g (degen-cong n g (≈-sym (lift-∂ false m ca))) ≈-refl) (vc-unit-l cA)
    CC : vc n g C C ≈ C
    CC = ≈-trans (vc-cong n g (degen-cong n g (≈-sym (lift-∂ false m cc))) ≈-refl) (vc-unit-l cC)
    -- the common computation, for y ∘ y′ ≈ degen (∂^α of x)
    two : ∀ y y′ (cy : CellAt (suc n) g M y) (cy′ : CellAt (suc n) g M y′) →
          ∂ true n g y ≈ ∂ false n g y′ →
          (k₁y : ∂^ false j (suc (suc m)) g y ≈ ∂^ false j (suc (suc m)) g x) →
          (k₂y : ∂^ true j (suc (suc m)) g y ≈ ∂^ true j (suc (suc m)) g x) →
          (k₁y′ : ∂^ false j (suc (suc m)) g y′ ≈ ∂^ false j (suc (suc m)) g x) →
          (k₂y′ : ∂^ true j (suc (suc m)) g y′ ≈ ∂^ true j (suc (suc m)) g x) →
          ∀ {w} → vc n g y y′ ≈ degen n g w → ∀ α → w ≈ ∂ α n g x →
          vc n g (W y) (W y′) ≈ degen n g (∂ α n g (W x))
    two y y′ cy cy′ hyy k₁y k₂y k₁y′ k₂y′ {w} e α ew =
      vc n g (vc j g (vc j g A y) C) (vc j g (vc j g A y′) C)
        ≈⟨ ≈-sym (xch {j} {m} Y.cAz Y′.cAz cC cC hP hCC Y.hAzC Y′.hAzC) ⟩
      vc j g (vc n g (vc j g A y) (vc j g A y′)) (vc n g C C)
        ≈⟨ vc-cong j g (≈-sym (xch {j} {m} cA cA cy cy′ hAA hyy Y.hAz Y′.hAz)) CC ⟩
      vc j g (vc j g (vc n g A A) (vc n g y y′)) C
        ≈⟨ vc-cong j g (vc-cong j g AA e) ≈-refl ⟩
      vc j g (vc j g A (degen n g w)) C
        ≈⟨ vc-cong j g (vc-degen {j} {m} cA′ cw hA′w) ≈-refl ⟩
      vc j g (degen n g (vc j g A′ w)) C
        ≈⟨ vc-degen {j} {m} cA′w cC′ hA′wC′ ⟩
      degen n g (vc j g (vc j g A′ w) C′)
        ≈⟨ degen-cong n g (≈-trans (cg ew) (≈-sym (face α))) ⟩
      degen n g (∂ α n g (W x)) ∎
      where
      module Y  = At cy k₁y k₂y
      module Y′ = At cy′ k₁y′ k₂y′
      hAA : ∂ true n g A ≈ ∂ false n g A
      hAA = ≈-trans (lift-∂ true m ca) (≈-sym (lift-∂ false m ca))
      hCC : ∂ true n g C ≈ ∂ false n g C
      hCC = ≈-trans (lift-∂ true m cc) (≈-sym (lift-∂ false m cc))
      hP : ∂ true n g (vc j g A y) ≈ ∂ false n g (vc j g A y′)
      hP = ≈-trans (vc-face {j} {m} true cA cy Y.hAz)
           (≈-trans (vc-cong j g (≈-trans (lift-∂ true m ca) (≈-sym (lift-∂ false m ca))) hyy)
                    (≈-sym (vc-face {j} {m} false cA cy′ Y′.hAz)))
      cw : CellAt (suc (m + j)) g M w
      cw = cell-≈ (≈-sym ew) (face-cell α cx)
      -- w has x's j-dimensional faces
      wβ : ∀ β → ∂^ β j (suc m) g w ≈ ∂^ β j (suc (suc m)) g x
      wβ β = ≈-trans (∂^-cong β j (suc m) g ew) (∂^-glob {j} {m} β α cx)
      hA′w : ∂^ true j (suc m) g A′ ≈ ∂^ false j (suc m) g w
      hA′w = ≈-trans (lift-∂^ true m ca) (≈-trans h₁ (≈-sym (wβ false)))
      cA′w = T-vc {j} {m} cA′ cw hA′w
      hA′wC′ : ∂^ true j (suc m) g (vc j g A′ w) ≈ ∂^ false j (suc m) g C′
      hA′wC′ = ≈-trans (snd (∂^-vc {j} m cA′ cw hA′w))
               (≈-trans (wβ true) (≈-trans h₂ (≈-sym (lift-∂^ false m cc))))
