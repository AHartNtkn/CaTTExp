------------------------------------------------------------------------
-- Examples for readback (CaTTExp.Binder.MultimapReadback; ledger
-- S40(j), notes/residuals-unary.md §3.3). Checked by the certified
-- checker with plain CaTT's side condition and rule (MARK). Every
-- statement is `refl`.
--
-- Context: A B C D : ⋆, p : A ⊗ B → D, q : D → C, g : A ⊗ B → C, and
-- β : q ∘ p ⇒ g, where q ∘ p is the *kernel* composite (plain CaTT's
-- coherence comp2), not an mmc head. mmc cannot take β as an entry,
-- since mmc types the boundary of an entry by the canonical head of
-- the biclosed term comp q (p). mmr can: the entry's source is
-- presented as rcomp p q, which reads back to comp q (p).
--
-- The result is the curried 2-cell
--   curry(q ∘ p) ⇒ curry(g) : B → A\C
-- whose source is the curry head applied to the kernel composite: a
-- head nested over a kernel coherence, the shape of boundary the
-- flattening and functoriality cells of S2^cl need.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.MultimapReadback
open import CaTTExp.Binder.Multimap using (MMI; mmi)
open import CaTTExp.Binder.Signature
open import CaTTExp.Binder.Embed using (extend)
import CaTTExp.Gray.Biclosed.Syntax as GB

module CaTTExp.Binder.MultimapReadbackExamples where

𝕊 : Signature
𝕊 = extend P.∅ (readbackBinders P.K)

open Signature 𝕊
open RInterface K using (_⊗ᵗ_; _\\ᵗ_; comp2; mmrApp)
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

a b c d : Tm
a = v 0
b = v 1
c = v 2
d = v 3

o0 o1 o2 o3 : GB.Fm
o0 = GB.obj 0
o1 = GB.obj 1
o2 = GB.obj 2
o3 = GB.obj 3

φ : List GB.Fm
φ = o0 ∷ o1 ∷ o2 ∷ []

AB : GB.Fm
AB = o0 GB.⊗ o1

F Fp Fq : GB.CTy
F  = GB.op ((AB ∷ []) GB.▸ o2)
Fp = GB.op ((AB ∷ []) GB.▸ o3)
Fq = GB.op ((o3 ∷ []) GB.▸ o2)

evL : GB.Row
evL = GB.evLR (o1 ∷ []) o0 o2

-- data of the left row: h ∘ m_{A,B} : (A, B ▸ C)
fmOf : GB.Tm → GB.Tm
fmOf h = GB.comp h (GB.mP o0 o1 ∷ [])

curryOf ε-Of : GB.Tm → GB.Tm
curryOf h = GB.here (GB.tmpl evL 1 GB.inv 0) GB.gc φ (fmOf h ∷ [])
ε-Of    h = GB.here (GB.tmpl evL 1 GB.inv 0) GB.gε φ (fmOf h ∷ [])

-- the canonical curry head of MultimapCells (atoms A, B, C; entry f)
curry : MMI
curry = mmi 3 (F ∷ []) (curryOf (GB.var 0))

qp : GB.Tm
qp = GB.comp (GB.var 1) (GB.var 0 ∷ [])

-- Φ: p, q, g, β : comp q (p) ⇒ g at gap 1
Φβ : GB.Ctx
Φβ = Fp ∷ Fq ∷ F ∷ GB.hom GB.dir 1 F qp (GB.var 2) ∷ []

-- d of (GB-dcut) for the left row, k = 1, gap 1
cell : GB.Tm
cell = GB.here (GB.tmpl evL 1 GB.dir 1) GB.gc φ
  ( curryOf qp ∷ curryOf (GB.var 2) ∷ fmOf qp ∷ fmOf (GB.var 2) ∷ ε-Of qp ∷ ε-Of (GB.var 2)
  ∷ GB.comp (GB.var 3) (GB.mP o0 o1 ∷ []) ∷ [])

pqR : RTm
pqR = rcomp AB o3 o2 (rvar 0) (rvar 1)

atomsABC : List Nat
atomsABC = 0 ∷ 1 ∷ 2 ∷ []

presβ : List Pres
presβ = nothing ∷ nothing ∷ nothing ∷ just (pqR , rvar 2) ∷ []

presRes : Pres
presRes = just (rhd curry atomsABC (pqR ∷ []) , rhd curry atomsABC (rvar 2 ∷ []))

r : RMI
r = rmi (mmi 4 Φβ cell) presβ presRes

Γβ : Ctx
Γβ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆
       ▸ arr ⋆ (a ⊗ᵗ b) d ▸ arr ⋆ d c ▸ arr ⋆ (a ⊗ᵗ b) c
       ▸ arr (arr ⋆ (a ⊗ᵗ b) c) (comp2 (a ⊗ᵗ b) d (v 4) c (v 5)) (v 6)

args : Sub
args = ⟨⟩ ,ₛ a ,ₛ b ,ₛ c ,ₛ d ,ₛ v 4 ,ₛ v 5 ,ₛ v 6 ,ₛ v 7

curry-on : Tm → Tm
curry-on h = bnd (rmmc curry) 0 ε (⟨⟩ ,ₛ a ,ₛ b ,ₛ c ,ₛ h)

-- The curried cell, with source the curry head on the kernel composite.
nested-boundary : inferTy Γβ (mmrApp r args)
                ≡ just (arr (arr ⋆ b (a \\ᵗ c)) (curry-on (comp2 (a ⊗ᵗ b) d (v 4) c (v 5))) (curry-on (v 6)))
nested-boundary = refl

nested-wf : wellTyped Γβ (mmrApp r args) ≡ true
nested-wf = refl

------------------------------------------------------------------------
-- Rejections.

-- a presentation that does not read back to the entry's boundary
-- (q ∘ q is not comp q (p)), a result presented with the wrong target,
-- and a presentation on a 1-cell entry
badEntry badRes badOp badAnn : RMI
badEntry = rmi (mmi 4 Φβ cell) (nothing ∷ nothing ∷ nothing ∷ just (rcomp o3 o3 o2 (rvar 1) (rvar 1) , rvar 2) ∷ []) presRes
badRes   = rmi (mmi 4 Φβ cell) presβ (just (rhd curry atomsABC (pqR ∷ []) , rhd curry atomsABC (rvar 0 ∷ [])))
badOp    = rmi (mmi 4 Φβ cell) (just (rvar 0 , rvar 0) ∷ nothing ∷ nothing ∷ just (pqR , rvar 2) ∷ []) presRes

-- a composite whose annotations do not match its factors' types
badAnn = rmi (mmi 4 Φβ cell) (nothing ∷ nothing ∷ nothing ∷ just (rcomp AB o2 o2 (rvar 0) (rvar 1) , rvar 2) ∷ []) presRes

rejected : ( is-just (infer Γβ (mmrApp badAnn args))
           ∷ is-just (infer Γβ (bnd (rmmc (mmi 4 Φβ cell)) 0 ε args))  -- the same data as an mmc head
           ∷ is-just (infer Γβ (mmrApp badEntry args))
           ∷ is-just (infer Γβ (mmrApp badRes args))
           ∷ is-just (infer Γβ (mmrApp badOp args))
           ∷ [])
         ≡ (false ∷ false ∷ false ∷ false ∷ false ∷ [])
rejected = refl

------------------------------------------------------------------------
-- Conservativity over plain CaTT (no constants).

open import CaTTExp.Binder.Embed using (module CaTT)
open CaTT P.∅ (readbackBinders P.K) (λ ()) using (tm-iff; ctx-iff; ty-iff; sub-iff) public
