------------------------------------------------------------------------
-- Examples for cells between unary multimaps as kernel cells
-- (CaTTExp.Binder.MultimapCells), checked by the certified checker
-- with plain CaTT's side condition and rule (MARK). Every statement is
-- `refl`.
--
--  * Currying as an operation: the canonical head `curry` on
--    (A, B, C, f) is curry(f) : B → A\C, and the same head on
--    (A, B, C, g) is curry(g).
--  * Currying a 2-cell: from a kernel 2-cell β : f ⇒ g between maps
--    A ⊗ B → C, the directed cut (GB-dcut) of the left-evaluation row
--    at k = 1, gap 1, gives a kernel 2-cell curry(f) ⇒ curry(g), whose
--    boundaries are exactly the curry head on f and on g
--    (`curry-boundary`).
--  * Its collars are the n = 0 comparison cells ε_f, ε_g of (GB-cut),
--    which are binary-multimap cells and so not kernel cells
--    themselves; they enter only inside the biclosed term.
--  * Rejections: non-canonical heads (an unused entry; an unused
--    atom), each otherwise well typed; a cell at gap 0 (oplax, not a
--    kernel cell); β not a 2-cell from f to g.
--  * The sort check: an instance that infers but sends the template's
--    data variable to a representable is accepted under one sort (`one-sort`).
--  * Nullary multimaps: a point x : ( ▸ A) is a kernel map ⊤ → A, with
--    ⊤ the `unit` head (lim_ε's rule); f ∘ x is the map ⊤ → B, and whiskering
--    a cell α : x ⇒ y between points (gap 0, the only gap) by f is a
--    kernel 2-cell f ∘ x ⇒ f ∘ y between the heads on x and on y.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.MultimapCells
open import CaTTExp.Binder.Multimap using (MMI; mmi)
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Embed using (extend)
import CaTTExp.Gray.Biclosed.Syntax as GB
import CaTTExp.Gray.Biclosed.Typing as GT
open import CaTTExp.Binder.Multimap using (sortedT)

module CaTTExp.Binder.MultimapCellsExamples where

𝕊 : Signature
𝕊 = extend P.∅ (cellBinders P.K)

open Signature 𝕊
open GCInterface K using (_⊗ᵗ_; _\\ᵗ_; mmcApp; topT)
open import CaTTExp.Binder.Typing 𝕊
open import CaTTExp.Binder.CheckWith 𝕊 cattSide varMark

inferTy : Ctx → Tm → Maybe Ty
inferTy Γ t = infer Γ t >>= λ r → just (fst r)

wellTyped : Ctx → Tm → Bool
wellTyped Γ t with ctx? Γ | inferTy Γ t
... | just w | just A = is-just (checkTy (sizeTy A) Γ w A)
... | _      | _      = false

v : Nat → Tm
v = var

a b c : Tm
a = v 0
b = v 1
c = v 2

o0 o1 o2 : GB.Fm
o0 = GB.obj 0
o1 = GB.obj 1
o2 = GB.obj 2

φ : List GB.Fm
φ = o0 ∷ o1 ∷ o2 ∷ []

-- The maps A ⊗ B → C.
F : GB.CTy
F = GB.op (((o0 GB.⊗ o1) ∷ []) GB.▸ o2)

evL : GB.Row
evL = GB.evLR (o1 ∷ []) o0 o2

-- f ∘ m, and curry(f) and ε_f at n = 0, for f the context variable i.
fm : Nat → GB.Tm
fm i = GB.comp (GB.var i) (GB.mP o0 o1 ∷ [])

curryT ε-T : Nat → GB.Tm
curryT i = GB.here (GB.tmpl evL 1 GB.inv 0) GB.gc φ (fm i ∷ [])
ε-T    i = GB.here (GB.tmpl evL 1 GB.inv 0) GB.gε φ (fm i ∷ [])

-- The canonical curry head.
curry : MMI
curry = mmi 3 (F ∷ []) (curryT 0)

------------------------------------------------------------------------
-- Context: A B C : ⋆, f g : A ⊗ B → C, β : f ⇒ g.

Γβ : Ctx
Γβ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (a ⊗ᵗ b) c ▸ arr ⋆ (a ⊗ᵗ b) c
       ▸ arr (arr ⋆ (a ⊗ᵗ b) c) (v 3) (v 4)

curry-on : Tm → Tm
curry-on h = mmcApp curry (⟨⟩ ,ₛ a ,ₛ b ,ₛ c ,ₛ h)

curry-ty : (inferTy Γβ (curry-on (v 3)) ∷ inferTy Γβ (curry-on (v 4)) ∷ [])
         ≡ (just (arr ⋆ b (a \\ᵗ c)) ∷ just (arr ⋆ b (a \\ᵗ c)) ∷ [])
curry-ty = refl

-- Φ for the curried cell: f, g, β (at gap 1: a kernel 2-cell).
Φβ : GB.Ctx
Φβ = F ∷ F ∷ GB.hom GB.dir 1 F (GB.var 0) (GB.var 1) ∷ []

-- d of (GB-dcut) for the left-evaluation row, k = 1, gap 1.
curryCell : GB.Tm
curryCell = GB.here (GB.tmpl evL 1 GB.dir 1) GB.gc φ
  ( curryT 0 ∷ curryT 1 ∷ fm 0 ∷ fm 1 ∷ ε-T 0 ∷ ε-T 1
  ∷ GB.comp (GB.var 2) (GB.mP o0 o1 ∷ []) ∷ [])

argsβ : Sub
argsβ = ⟨⟩ ,ₛ a ,ₛ b ,ₛ c ,ₛ v 3 ,ₛ v 4 ,ₛ v 5

-- The curried 2-cell, with boundaries the curry head on f and on g.
curry-boundary : inferTy Γβ (mmcApp (mmi 3 Φβ curryCell) argsβ)
               ≡ just (arr (arr ⋆ b (a \\ᵗ c)) (curry-on (v 3)) (curry-on (v 4)))
curry-boundary = refl

curry-cell-wf : wellTyped Γβ (mmcApp (mmi 3 Φβ curryCell) argsβ) ≡ true
curry-cell-wf = refl

------------------------------------------------------------------------
-- Rejections.

Φβ0 : GB.Ctx
Φβ0 = F ∷ F ∷ GB.hom GB.dir 0 F (GB.var 0) (GB.var 1) ∷ []

curryCell0 : GB.Tm
curryCell0 = GB.here (GB.tmpl evL 0 GB.dir 1) GB.gc φ
  ( curryT 0 ∷ curryT 1 ∷ fm 0 ∷ fm 1 ∷ ε-T 0 ∷ ε-T 1
  ∷ GB.comp (GB.var 2) (GB.mP o0 o1 ∷ []) ∷ [])

rejected : ( is-just (infer Γβ (mmcApp (mmi 3 (F ∷ F ∷ []) (curryT 1)) (⟨⟩ ,ₛ a ,ₛ b ,ₛ c ,ₛ v 3 ,ₛ v 4)))   -- unused entry 0
           ∷ is-just (infer Γβ (mmcApp (mmi 4 (F ∷ []) (curryT 0)) (⟨⟩ ,ₛ a ,ₛ b ,ₛ c ,ₛ a ,ₛ v 3)))  -- unused atom 3
           ∷ is-just (infer Γβ (mmcApp (mmi 3 Φβ0 curryCell0) argsβ))                                -- gap 0: not a kernel cell
           ∷ is-just (infer Γβ (mmcApp (mmi 3 Φβ curryCell) (⟨⟩ ,ₛ a ,ₛ b ,ₛ c ,ₛ v 4 ,ₛ v 3 ,ₛ v 5)))  -- β is not g ⇒ f
           ∷ [])
         ≡ (false ∷ false ∷ false ∷ false ∷ [])
rejected = refl

------------------------------------------------------------------------
-- Conservativity over plain CaTT (no constants).

open import CaTTExp.Binder.Embed using (module CaTT)
open CaTT P.∅ (cellBinders P.K) (λ ()) using (tm-iff; ctx-iff; ty-iff; sub-iff) public

------------------------------------------------------------------------
-- One sort (spec §8.1, decided 2026-12-14). The same curry instance with
-- the template's data variable sent to the representable ⟦D⁰⟧ infers
-- (an AdmI instance) and now passes the here-node check: there is no
-- sort discipline. Until 2026-12-14 `sortedT` rejected it (two-sort KInst).

r0 : GB.Fm
r0 = GB.rep (GB.disk 0)

Fr : GB.CTy
Fr = GB.op (((o0 GB.⊗ o1) ∷ []) GB.▸ r0)

shapeT : GB.Tm
shapeT = GB.here (GB.tmpl evL 1 GB.inv 0) GB.gc (o0 ∷ o1 ∷ r0 ∷ []) (fm 0 ∷ [])

one-sort : is-just (GT.infer (Fr ∷ []) shapeT) ∷ sortedT 2 shapeT ∷ [] ≡ true ∷ true ∷ []
one-sort = refl

-- the scope part of the check still bites: a data variable whose image
-- has a head variable that is not an atom below k is rejected
scopeT : GB.Tm
scopeT = GB.here (GB.tmpl evL 1 GB.inv 0) GB.gc (o0 ∷ o1 ∷ o2 ∷ []) (fm 0 ∷ [])

out-of-scope : sortedT 2 scopeT ∷ sortedT 3 scopeT ∷ [] ≡ false ∷ true ∷ []
out-of-scope = refl

------------------------------------------------------------------------
-- Nullary multimaps: points as kernel maps out of ⊤ (lim_ε's rule).
-- Context: A B : ⋆, x y : ⊤ → A, α : x ⇒ y, f : A → B.

Pt : GB.Fm → GB.CTy
Pt z = GB.op ([] GB.▸ z)

Γpt : Ctx
Γpt = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ topT a ▸ arr ⋆ topT a ▸ arr (arr ⋆ topT a) (v 2) (v 3) ▸ arr ⋆ a b

-- f ∘ x, on its canonical support (A, B; x, f).
fx : MMI
fx = mmi 2 (Pt o0 ∷ GB.op ((o0 ∷ []) GB.▸ o1) ∷ []) (GB.comp (GB.var 1) (GB.var 0 ∷ []))

fx-on : Tm → Tm
fx-on p = mmcApp fx (⟨⟩ ,ₛ a ,ₛ b ,ₛ p ,ₛ v 5)

point-map : (inferTy Γpt (fx-on (v 2)) ∷ inferTy Γpt (fx-on (v 3)) ∷ [])
          ≡ (just (arr ⋆ topT b) ∷ just (arr ⋆ topT b) ∷ [])
point-map = refl

-- f ∘ α : f ∘ x ⇒ f ∘ y, a cell between points at gap 0.
Φα : GB.Ctx
Φα = Pt o0 ∷ Pt o0 ∷ GB.hom GB.dir 0 (Pt o0) (GB.var 0) (GB.var 1) ∷ GB.op ((o0 ∷ []) GB.▸ o1) ∷ []

whisk : MMI
whisk = mmi 2 Φα (GB.comp (GB.var 3) (GB.var 2 ∷ []))

argsα : Sub
argsα = ⟨⟩ ,ₛ a ,ₛ b ,ₛ v 2 ,ₛ v 3 ,ₛ v 4 ,ₛ v 5

point-cell : inferTy Γpt (mmcApp whisk argsα)
           ≡ just (arr (arr ⋆ topT b) (fx-on (v 2)) (fx-on (v 3)))
point-cell = refl

point-cell-wf : wellTyped Γpt (mmcApp whisk argsα) ≡ true
point-cell-wf = refl

-- A cell between points at gap 1 is rejected (there is no gap 1).
Φα1 : GB.Ctx
Φα1 = Pt o0 ∷ Pt o0 ∷ GB.hom GB.dir 1 (Pt o0) (GB.var 0) (GB.var 1) ∷ GB.op ((o0 ∷ []) GB.▸ o1) ∷ []

point-gap1 : is-just (infer Γpt (mmcApp (mmi 2 Φα1 (GB.comp (GB.var 3) (GB.var 2 ∷ []))) argsα)) ≡ false
point-gap1 = refl
