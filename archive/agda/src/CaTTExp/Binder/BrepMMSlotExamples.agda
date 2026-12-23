------------------------------------------------------------------------
-- Binary multimaps in the binder kernel, with the slot-action laws
-- (ledger S40(e1), S26j's binary remainder; CaTTExp.Binder.BrepMMSlot).
--
-- Every statement is `refl`, run by the certified checker
-- (CaTTExp.Binder.CheckWith) over the signature of BrepMMSlot.
--
--   * Each law at variable arguments. Exact types are checked for
--     ⟪L, α, R⟫ at k = 1 and k = 2, `nest` (functoriality, both
--     directions), `unit` and `swap`; the nested case of `nest` (L₂
--     nonempty) and the other reverses are checked well typed only.
--     ⟪L, α, R⟫ with R nonempty needs α marked inv (an unmarked α is
--     rejected, a marked one accepted). Negatives: the degenerate cases
--     the side conditions exclude, a cell whose boundary is not the
--     tower's, and a swap with g of the wrong source.
--   * The inner-slot unit row, built from BREP terms by Lemma R
--     (currying through \ and /). At L = [A]: from b : A → Z,
--       c := ⟪A, π_{(A\Z, Λb)}⟫ ; e^ℓ : ⟪A, I⟫ → Z,
--     and its cut goal
--       ε : ⟪A, Λx⟫ ; c ⇒ b,
--     as the composite of an associator, `nest` (whiskered by e^ℓ),
--     ⟪A, β_I⟫ (whiskered) and β of the residual. At R = [W] the same
--     with / and e^r (c only). This is the first row at an inner slot
--     with its level-0 goal; CaTTExp.Binder.BrepGB had the outer ones.
--   * Weakening and κ_{A,W} : ⟪A, W⟫ → A × W (spec §8.3, the comparison
--     of C1′ and (×-out)). The map W → I is !_W ; (!_I)⁻ˡ: !_W is Λ into
--     ⊤ = lim over the empty diagram, and (!_I)⁻ˡ is (DES)'s inverse of
--     !_I, which chapter 8's clause A1 marks inv. The mark judgment
--     here is (MARK) plus A1, standalone (as BrepGBMark's (a′₀)). Then
--       c_A := ⟪A, w_W⟫ ; c^{unit}_{[A]}(1_A) : ⟪A, W⟫ → A,
--       c_W := ⟪w_A, W⟫ ; c^{unit}_{[W]}(1_W) : ⟪A, W⟫ → W,
--       κ_{A,W} := Λ_{A × W}(c_A, c_W).
--     A1 is checked to be what makes (!_I)⁻ˡ typable.
--   * The (×-out) row types (for the gap-mark encoding, ledger S40,
--     thread "Get the groupoid core by comprehension"): for
--     g : ⟪L, A, W, R⟫ → Z, out(g) : ⟪L, A × W, R⟫ → Z and
--     ε : ⟪L, κ_{A,W}, R⟫ ; out(g) ⇒ g. Given as types (xoutTy,
--     xoutEpsTy); their inhabitants need C1′ and the gap mark, which
--     are not here.
--   * The pair row at an inner slot (§5): at L = [A], from
--     b : ⟪A, U, V⟫ → Z, c := ⟪A, π_{(A\Z, Λb)}⟫ ; e^ℓ : ⟪A, U ⊗ V⟫ → Z
--     and its level-0 cut goal ε : ⟪A, m_{U,V}⟫ ; c ⇒ b, built like the
--     unit row's; at R = [W], c only. The left evaluation row at apex
--     [U, V] (residual BREP's Λ and β with n = 2), exact types, and a
--     negative (a body whose apex is not after A); the other evaluation
--     rows at a nonempty apex are not checked. Goals at levels ≥ 1
--     need Λ/β on cells for residual BREP (S40(e4)), see §6.
--   * Λ and β on cells for the left residual (§6, formers rl, rb): for
--     a 2-cell α : u ⇒ v between maps ⟪A, U⟫ → C, Λα : Λu ⇒ Λv (exact
--     type), Λ on a 3-cell (exact type), and β_α in both directions,
--     whose type is checked against a hand-built
--     (⟪A, Λα⟫ ▹ e^ℓ) ∗₁ β_v ⇛ β_u ∗₁ α with well-typed sides.
--     Negatives: rl at a map body, rb at a 3-cell body, a body over
--     ⟪U, A⟫ → C in a well-formed context, and a nonempty Δ. These are
--     the left evaluation row's level-1 goals c and ε in the case where
--     the faces are Λu, Λv and the collars β_u, β_v (A\C, Δ empty);
--     arbitrary collars and ε's invertibility are not encoded. The
--     inner-slot rows' level-1 goals also need the slot laws' action on
--     cells (S40(e1)).
--   * Clause (a′) at n = 1 (§7): ⟦D¹⟧ as μ(X, s, t : ⟪⟫ → X, g : s ⇒ t)
--     with its generators, and κ₁ : T/⟦D¹⟧ → lim_{(D¹)°}(const T),
--     built as Λ of the cone whose legs are the time-slot readings
--     ⟪W, e_s⟫ ; e^r, ⟪W, e_t⟫ ; e^r and whose cell is ⟪W, e_g⟫ ▹ e^r
--     followed by a unitor. The cone over the unreversed arrow is
--     rejected, which is the ° of (a′). (a′₁) as a standalone mark
--     clause; with it (DES) gives κ₁ an inverse, without it not.
--   * Clause (a′) at n = 2 (§8): ⟦D²⟧ with its generators, and
--     κ₂ : T/⟦D²⟧ → lim_{(D²)°}(const T), whose cone uses the time-slot
--     readings of e^r at every generator, the 2-cell one being the slot
--     action on a 2-cell (cellAct at k = 2), corrected by unitors and
--     one coherence 3-cell. Exact types of the pieces and of κ₂; the
--     cone with the 2-cell not reversed is rejected, so (D²)° reverses
--     both the 1-cell and the 2-cell; (a′₂) as a standalone clause, with
--     (DES)'s inverse accepted only under it.
------------------------------------------------------------------------
open import CaTTExp.Prelude
import CaTTExp.Pure as P
open import CaTTExp.Binder.Brep using (brep; kAll; kLam; kBeta; pt)
open import CaTTExp.Binder.BrepMM using (MF; old; lst; act; rsd; dz; rLam; rBeta; Shape)
open import CaTTExp.Binder.BrepMMSlot
open import CaTTExp.Binder.LimHeadsExamples using (coneShape)
import CaTTExp.Binder.Des as Des

module CaTTExp.Binder.BrepMMSlotExamples where

data NK : Set where
  ⊤c : NK

base : SBase
base = record
  { K         = NK
  ; _==K_     = λ _ _ → true
  ; ==K-sound = λ { ⊤c ⊤c _ → refl }
  ; ty        = λ _ → Syntax.⋆
  ; Valid     = λ _ → ⊤
  ; valid?    = λ _ → just tt
  ; top?      = λ _ → true
  }
  where import CaTTExp.Binder.Syntax NK SF as Syntax

𝕊 = slotSig base coneShape

open import CaTTExp.Binder.Signature
open Signature 𝕊
open import CaTTExp.Binder.Typing 𝕊 using (cattSide)
open SlotConstruction NK (λ _ _ → true) (λ { ⊤c ⊤c _ → refl }) (λ _ → true) coneShape
import CaTTExp.Binder.CheckWith as CW
module V = CW 𝕊 cattSide varMark
open import CaTTExp.Naturality.DimOne using (K₁)
import CaTTExp.Binder.Cyl 𝕊 K₁ as Cy

ok : ∀ {a} {A : Set a} → Maybe A → Bool
ok = is-just

tyOf : Ctx → Tm → Maybe Ty
tyOf Γ t = V.infer Γ t >>= λ r → just (fst r)

wfTy : Ctx → Tm → Bool
wfTy Γ t = ok (tyOf Γ t >>= λ A → V.ctx? (Γ ▸ A) >>= λ _ → just tt)

------------------------------------------------------------------------
-- Chapter 8's connectives at SF (as in CaTTExp.Binder.BrepGB).

Xb : Tm
Xb = bvar 0 0

TθW : Tm → Ctx
TθW W = ε ▸ ⋆ ▸ arr ⋆ W Xb ▸ tag ⋆ Xb

unitT : Tm
unitT = allTm pt (TθW (lstT []))

genLam : Tm → Tm
genLam W = lamOf (TθW W) W (arr ⋆ W Xb) (bvar 0 1)

genLeg genBeta : Tm → Tm → Tm → Tm
genLeg  W z b = legTm pt (TθW W) 0 (⟨⟩ ,ₛ z ,ₛ b)
genBeta W z b = bnd (mm (old (brep kBeta pt))) 0 (TθW W ▸ tag ⋆ W ▸ tag (arr ⋆ W Xb) (bvar 0 1)) (⟨⟩ ,ₛ z ,ₛ b)

TθH : Tm → Tm → Ctx
TθH a c = ε ▸ tag ⋆ a ▸ tag ⋆ c

shL shR : Shape
shL = (1 , 0) ∷ []
shR = (0 , 1) ∷ []

lhomT rhomT : Tm → Tm → Tm
lhomT a c = allR shL (TθH a c)     -- A\C
rhomT c a = allR shR (TθH a c)     -- C/A

eLT eRT : Tm → Tm → Tm
eLT a c = legR shL (TθH a c) 0 ⟨⟩  -- e^ℓ : ⟪A, A\C⟫ → C
eRT a c = legR shR (TθH a c) 0 ⟨⟩  -- e^r : ⟪C/A, A⟫ → C

-- Λb and β for a residual with empty apex (Φ = []).
resTel : Shape → Tm → Tm → Tm → Ctx
resTel _ a c b = TθH a c ▸ tag (arr ⋆ a c) b

resLam resBeta : Shape → Tm → Tm → Tm → Tm
resLam  sh a c b = bnd (mm (rsd rLam  sh 0)) 0 (resTel sh a c b) ⟨⟩
resBeta sh a c b = bnd (mm (rsd rBeta sh 0)) 0 (resTel sh a c b) ⟨⟩

-- Vertical composite of 2-cells α : x ⇒ y, β : y ⇒ z between maps P → Q.
vc : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
vc P Q x y z p q = Cy.rwT 1 0 p (arr (arr ⋆ P Q) x y) z q

-- Right whisker of α : u ⇒ v (maps P → Q) by h : Q → Z.
rw : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
rw P Q Z u v α h = Cy.rwT 0 1 α (arr (arr ⋆ P Q) u v) Z h

-- The inverse associator f ; (g ; h) ⇒ (f ; g) ; h.
assocI : Tm → Tm → Tm → Tm → Tm → Tm → Tm → Tm
assocI x y z w f g h = coh Γa tyA′ (⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ z ,ₛ g ,ₛ w ,ₛ h)
  where
  Γa : Ctx
  Γa = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ ⋆ ▸ arr ⋆ (var 1) (var 3) ▸ ⋆ ▸ arr ⋆ (var 3) (var 5)
  tyA′ : Ty
  tyA′ = arr (arr ⋆ (var 0) (var 5))
           (cmp (var 0) (var 1) (var 5) (var 2) (cmp (var 1) (var 3) (var 5) (var 4) (var 6)))
           (cmp (var 0) (var 3) (var 5) (cmp (var 0) (var 1) (var 3) (var 2) (var 4)) (var 6))

------------------------------------------------------------------------
-- 1. The laws at variable arguments.

-- Γ₁ = (A B C : ⋆, f g : B → C, α : f ⇒ g).
Γ₁ : Ctx
Γ₁ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 1) (var 2) ▸ arr ⋆ (var 1) (var 2)
       ▸ arr (arr ⋆ (var 1) (var 2)) (var 3) (var 4)

A₁ B₁ C₁ : Tm
A₁ = var 0
B₁ = var 1
C₁ = var 2

sc1 : Tm
sc1 = cellActT (A₁ ∷ []) (B₁ ∷ []) C₁ [] 1 (⟨⟩ ,ₛ var 3 ,ₛ var 4 ,ₛ var 5)

sc1-type : tyOf Γ₁ sc1 ≡
  just (arr (arr ⋆ (lstT (A₁ ∷ B₁ ∷ [])) (lstT (A₁ ∷ C₁ ∷ [])))
            (actT (A₁ ∷ []) (B₁ ∷ []) C₁ [] (var 3)) (actT (A₁ ∷ []) (B₁ ∷ []) C₁ [] (var 4)))
sc1-type = refl

sc1-wf : wfTy Γ₁ sc1 ≡ true
sc1-wf = refl

-- A cell between cells: Ξ : α ⇛ α′ for α α′ : f ⇒ g.
Γ₂ : Ctx
Γ₂ = Γ₁ ▸ arr (arr ⋆ (var 1) (var 2)) (var 3) (var 4)
        ▸ arr (arr (arr ⋆ (var 1) (var 2)) (var 3) (var 4)) (var 5) (var 6)

sc2 : Tm
sc2 = cellActT (A₁ ∷ []) (B₁ ∷ []) C₁ [] 2 (⟨⟩ ,ₛ var 3 ,ₛ var 4 ,ₛ var 5 ,ₛ var 6 ,ₛ var 7)

sc2-type : tyOf Γ₂ sc2 ≡
  just (arr (arr (arr ⋆ (lstT (A₁ ∷ B₁ ∷ [])) (lstT (A₁ ∷ C₁ ∷ [])))
                 (actT (A₁ ∷ []) (B₁ ∷ []) C₁ [] (var 3)) (actT (A₁ ∷ []) (B₁ ∷ []) C₁ [] (var 4)))
            (cellActT (A₁ ∷ []) (B₁ ∷ []) C₁ [] 1 (⟨⟩ ,ₛ var 3 ,ₛ var 4 ,ₛ var 5))
            (cellActT (A₁ ∷ []) (B₁ ∷ []) C₁ [] 1 (⟨⟩ ,ₛ var 3 ,ₛ var 4 ,ₛ var 6)))
sc2-type = refl

sc2-wf : wfTy Γ₂ sc2 ≡ true
sc2-wf = refl

-- Negatives: k = 0; no L and R; a top cell whose boundary is not the
-- tower's (α : f ⇒ g given as a cell g ⇒ f).
sc-neg : ok (tyOf Γ₁ (cellActT (A₁ ∷ []) (B₁ ∷ []) C₁ [] 0 (⟨⟩ ,ₛ var 3)))
       ∷ ok (tyOf Γ₁ (cellActT [] (B₁ ∷ []) C₁ [] 1 (⟨⟩ ,ₛ var 3 ,ₛ var 4 ,ₛ var 5)))
       ∷ ok (tyOf Γ₁ (cellActT (A₁ ∷ []) (B₁ ∷ []) C₁ [] 1 (⟨⟩ ,ₛ var 4 ,ₛ var 3 ,ₛ var 5)))
       ∷ [] ≡ false ∷ false ∷ false ∷ []
sc-neg = refl

-- R nonempty: α must be inv. Γ₁′ is Γ₁ with α marked inv.
Γ₁′ : Ctx
Γ₁′ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 1) (var 2) ▸ arr ⋆ (var 1) (var 2)
       ▸[ minv ∷ [] ] arr (arr ⋆ (var 1) (var 2)) (var 3) (var 4)

scR : Tm
scR = cellActT [] (B₁ ∷ []) C₁ (A₁ ∷ []) 1 (⟨⟩ ,ₛ var 3 ,ₛ var 4 ,ₛ var 5)

scR-checks : ok (tyOf Γ₁ scR) ∷ ok (tyOf Γ₁′ scR) ∷ wfTy Γ₁′ scR ∷ ok (tyOf Γ₁′ sc1) ∷ []
           ≡ false ∷ true ∷ true ∷ true ∷ []
scR-checks = refl

-- nest. Γ₃ = (A B C D E : ⋆, f : B → C, g : C → D, g′ : ⟪E, C⟫ → D).
Γ₃ : Ctx
Γ₃ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 1) (var 2) ▸ arr ⋆ (var 2) (var 3)
       ▸ arr ⋆ (lstT (var 4 ∷ var 2 ∷ [])) (var 3)

-- functoriality: ⟪A, f ; g⟫ ⇒ ⟪A, f⟫ ; ⟪A, g⟫.
nest-fun : tyOf Γ₃ (nestT true (var 0 ∷ []) [] (var 1 ∷ []) (var 2) [] (var 3) [] (var 5) (var 6)) ≡
  just (arr (arr ⋆ (lstT (var 0 ∷ var 1 ∷ [])) (lstT (var 0 ∷ var 3 ∷ [])))
            (actT (var 0 ∷ []) (var 1 ∷ []) (var 3) [] (cmp (var 1) (var 2) (var 3) (var 5) (var 6)))
            (cmp (lstT (var 0 ∷ var 1 ∷ [])) (lstT (var 0 ∷ var 2 ∷ [])) (lstT (var 0 ∷ var 3 ∷ []))
                 (actT (var 0 ∷ []) (var 1 ∷ []) (var 2) [] (var 5))
                 (actT (var 0 ∷ []) (var 2 ∷ []) (var 3) [] (var 6))))
nest-fun = refl

nest-fun-rev : tyOf Γ₃ (nestT false (var 0 ∷ []) [] (var 1 ∷ []) (var 2) [] (var 3) [] (var 5) (var 6)) ≡
  just (arr (arr ⋆ (lstT (var 0 ∷ var 1 ∷ [])) (lstT (var 0 ∷ var 3 ∷ [])))
            (cmp (lstT (var 0 ∷ var 1 ∷ [])) (lstT (var 0 ∷ var 2 ∷ [])) (lstT (var 0 ∷ var 3 ∷ []))
                 (actT (var 0 ∷ []) (var 1 ∷ []) (var 2) [] (var 5))
                 (actT (var 0 ∷ []) (var 2 ∷ []) (var 3) [] (var 6)))
            (actT (var 0 ∷ []) (var 1 ∷ []) (var 3) [] (cmp (var 1) (var 2) (var 3) (var 5) (var 6))))
nest-fun-rev = refl

-- nested: ⟪A, ⟪E, f⟫ ; g′⟫ ⇒ ⟪A, E, f⟫ ; ⟪A, g′⟫, and back.
nest-in : ok (tyOf Γ₃ (nestT true  (var 0 ∷ []) (var 4 ∷ []) (var 1 ∷ []) (var 2) [] (var 3) [] (var 5) (var 7)))
        ∷ ok (tyOf Γ₃ (nestT false (var 0 ∷ []) (var 4 ∷ []) (var 1 ∷ []) (var 2) [] (var 3) [] (var 5) (var 7)))
        ∷ wfTy Γ₃ (nestT true (var 0 ∷ []) (var 4 ∷ []) (var 1 ∷ []) (var 2) [] (var 3) [] (var 5) (var 7))
        ∷ ok (tyOf Γ₃ (nestT true [] [] (var 1 ∷ []) (var 2) [] (var 3) [] (var 5) (var 6)))  -- L₁ = R₁ = []: excluded
        ∷ ok (tyOf Γ₃ (nestT true (var 0 ∷ []) [] (var 1 ∷ []) (var 2) [] (var 3) [] (var 6) (var 5)))  -- f, g swapped
        ∷ [] ≡ true ∷ true ∷ true ∷ false ∷ false ∷ []
nest-in = refl

-- unit: ⟪A, 1_B⟫ ⇒ 1_⟪A,B⟫.
unit-type : tyOf Γ₃ (unitLawT true (var 0 ∷ []) (var 1) []) ≡
  just (arr (arr ⋆ (lstT (var 0 ∷ var 1 ∷ [])) (lstT (var 0 ∷ var 1 ∷ [])))
            (actT (var 0 ∷ []) (var 1 ∷ []) (var 1) [] (idT (var 1))) (idT (lstT (var 0 ∷ var 1 ∷ []))))
unit-type = refl

unit-more : wfTy Γ₃ (unitLawT false (var 0 ∷ []) (var 1) (var 2 ∷ []))
          ∷ ok (tyOf Γ₃ (unitLawT true [] (var 1) []))
          ∷ [] ≡ true ∷ false ∷ []
unit-more = refl

-- swap: f : B → C and g : C → D in two slots of ⟪B, C⟫.
swap-ok : ok (tyOf Γ₃ (swapT true  [] (var 1 ∷ []) (var 2) [] (var 2 ∷ []) (var 3) [] (var 5) (var 6)))
        ∷ wfTy Γ₃ (swapT false [] (var 1 ∷ []) (var 2) (var 4 ∷ []) (var 2 ∷ []) (var 3) [] (var 5) (var 6))
        ∷ ok (tyOf Γ₃ (swapT true [] (var 1 ∷ []) (var 2) [] (var 1 ∷ []) (var 3) [] (var 5) (var 6)))  -- g's source is C, not B
        ∷ [] ≡ true ∷ true ∷ false ∷ []
swap-ok = refl

swap-type : tyOf Γ₃ (swapT true [] (var 1 ∷ []) (var 2) [] (var 2 ∷ []) (var 3) [] (var 5) (var 6)) ≡
  just (arr (arr ⋆ (lstT (var 1 ∷ var 2 ∷ [])) (lstT (var 2 ∷ var 3 ∷ [])))
            (cmp (lstT (var 1 ∷ var 2 ∷ [])) (lstT (var 2 ∷ var 2 ∷ [])) (lstT (var 2 ∷ var 3 ∷ []))
                 (actT [] (var 1 ∷ []) (var 2) (var 2 ∷ []) (var 5))
                 (actT (var 2 ∷ []) (var 2 ∷ []) (var 3) [] (var 6)))
            (cmp (lstT (var 1 ∷ var 2 ∷ [])) (lstT (var 1 ∷ var 3 ∷ [])) (lstT (var 2 ∷ var 3 ∷ []))
                 (actT (var 1 ∷ []) (var 2 ∷ []) (var 3) [] (var 6))
                 (actT [] (var 1 ∷ []) (var 2) (var 3 ∷ []) (var 5))))
swap-type = refl

------------------------------------------------------------------------
-- 2. The unit row at an inner slot, by Lemma R.

module UnitRowL (A Z b : Tm) where
  I AZ AI AAZ : Tm
  I   = unitT
  AZ  = lhomT A Z
  AI  = lstT (A ∷ I ∷ [])
  AAZ = lstT (A ∷ AZ ∷ [])

  b̂ r eℓ lx actx actr c : Tm
  b̂    = resLam shL A Z b                     -- ⟪⟫ → A\Z
  r    = genLeg (lstT []) AZ b̂               -- I → A\Z, rec of I at the model (A\Z, b̂)
  eℓ   = eLT A Z
  lx   = genLam (lstT [])                     -- the unit corolla ⟪⟫ → I
  actx = actT (A ∷ []) [] I [] lx              -- ⟪A, Λx⟫ : A → ⟪A, I⟫
  actr = actT (A ∷ []) (I ∷ []) AZ [] r        -- ⟪A, r⟫ : ⟪A, I⟫ → ⟪A, A\Z⟫
  c    = cmp AI AAZ Z actr eℓ                  -- the row's c : ⟪A, I⟫ → Z

  -- The cut goal ε : ⟪A, Λx⟫ ; c ⇒ b, in four steps.
  lxr : Tm
  lxr = cmp (lstT []) I AZ lx r

  t₀ t₁ t₂ t₃ : Tm
  t₀ = cmp A AI Z actx c
  t₁ = cmp A AAZ Z (cmp A AI AAZ actx actr) eℓ
  t₂ = cmp A AAZ Z (actT (A ∷ []) [] AZ [] lxr) eℓ
  t₃ = cmp A AAZ Z (actT (A ∷ []) [] AZ [] b̂) eℓ

  s₁ s₂ s₃ s₄ ε′ : Tm
  s₁ = assocI A AI AAZ Z actx actr eℓ
  s₂ = rw A AAZ Z (cmp A AI AAZ actx actr) (actT (A ∷ []) [] AZ [] lxr)
          (nestT false (A ∷ []) [] [] I [] AZ [] lx r) eℓ
  s₃ = rw A AAZ Z (actT (A ∷ []) [] AZ [] lxr) (actT (A ∷ []) [] AZ [] b̂)
          (cellActT (A ∷ []) [] AZ [] 1 (⟨⟩ ,ₛ lxr ,ₛ b̂ ,ₛ genBeta (lstT []) AZ b̂)) eℓ
  s₄ = resBeta shL A Z b
  ε′ = vc A Z t₀ t₁ b s₁ (vc A Z t₁ t₂ b s₂ (vc A Z t₂ t₃ b s₃ s₄))

module UnitRowR (W Z b : Tm) where
  I ZW IW ZWW : Tm
  I   = unitT
  ZW  = rhomT Z W
  IW  = lstT (I ∷ W ∷ [])
  ZWW = lstT (ZW ∷ W ∷ [])

  b̂ r eR c : Tm
  b̂  = resLam shR W Z b                       -- ⟪⟫ → Z/W
  r  = genLeg (lstT []) ZW b̂
  eR = eRT W Z
  c  = cmp IW ZWW Z (actT [] (I ∷ []) ZW (W ∷ []) r) eR   -- ⟪I, W⟫ → Z

-- Γu = (A Z : ⋆, b : A → Z).
Γu : Ctx
Γu = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)

module UL = UnitRowL (var 0) (var 1) (var 2)
module UR = UnitRowR (var 0) (var 1) (var 2)

unitRow-c : tyOf Γu UL.c ≡ just (arr ⋆ (lstT (var 0 ∷ unitT ∷ [])) (var 1))
unitRow-c = refl

unitRow-ε : tyOf Γu UL.ε′ ≡ just (arr (arr ⋆ (var 0) (var 1)) (cmp (var 0) UL.AI (var 1) UL.actx UL.c) (var 2))
unitRow-ε = refl

unitRow-ε-wf : wfTy Γu UL.ε′ ≡ true
unitRow-ε-wf = refl

unitRowR-c : tyOf Γu UR.c ≡ just (arr ⋆ (lstT (unitT ∷ var 0 ∷ [])) (var 1))
unitRowR-c = refl

------------------------------------------------------------------------
-- 3. A1, weakening and κ_{A,W}.

topT : Tm
topT = allTm P.ε ε

-- !_W : W → ⊤.
bangT : Tm → Tm
bangT W = bnd (mm (old (brep kLam P.ε))) 0 (ε ▸ tag ⋆ W) ⟨⟩

-- A1: !_I is inv. (MARK) plus A1.
a1Mark : Ctx → Mark → Tm → Bool
a1Mark Γ m t = varMark Γ m t ∨ ((m ==M minv) ∧ (t ==Tm bangT unitT))

module A = CW 𝕊 cattSide a1Mark

tyA : Ctx → Tm → Maybe Ty
tyA Γ t = A.infer Γ t >>= λ r → just (fst r)

-- (!_I)⁻ˡ : ⊤ → I, by (DES).
a1Inv : Tm
a1Inv = bnd (mm (dz (Des.linv 1))) 0 ε (⟨⟩ ,ₛ unitT ,ₛ topT ,ₛ bangT unitT)

-- w_W : W → I.
wT : Tm → Tm
wT W = cmp W topT unitT (bangT W) a1Inv

a1-checks : tyA ε (bangT unitT) ∷ tyA ε a1Inv ∷ [] ≡
  just (arr ⋆ unitT topT) ∷ just (arr ⋆ topT unitT) ∷ []
a1-checks = refl

-- without A1 the inverse is not typable.
a1-needed : ok (tyOf ε a1Inv) ≡ false
a1-needed = refl

-- The product A × W: BREP at the two-object discrete diagram, Δ empty.
Θ₂ : P.Ctx
Θ₂ = P.ε P.▸ P.⋆ P.▸ P.⋆

prodT : Tm → Tm → Tm
prodT A W = allTm Θ₂ (ε ▸ tag ⋆ A ▸ tag ⋆ W)

module Kappa (A W : Tm) where
  V : Tm
  V = lstT (A ∷ W ∷ [])

  module UA = UnitRowL A A (idT A)
  module UW = UnitRowR W W (idT W)

  cA cW κ : Tm
  cA = cmp V (lstT (A ∷ unitT ∷ [])) A (actT (A ∷ []) (W ∷ []) unitT [] (wT W)) UA.c
  cW = cmp V (lstT (unitT ∷ W ∷ [])) W (actT [] (A ∷ []) unitT (W ∷ []) (wT A)) UW.c
  κ  = bnd (mm (old (brep kLam Θ₂))) 0
         (ε ▸ tag ⋆ A ▸ tag ⋆ W ▸ tag ⋆ V ▸ tag (arr ⋆ V A) cA ▸ tag (arr ⋆ V W) cW) ⟨⟩

-- Γk = (A W : ⋆).
Γk : Ctx
Γk = ε ▸ ⋆ ▸ ⋆

module KA = Kappa (var 0) (var 1)

kappa-checks : tyA Γk KA.cA ∷ tyA Γk KA.cW ∷ tyA Γk KA.κ ∷ [] ≡
  just (arr ⋆ KA.V (var 0)) ∷ just (arr ⋆ KA.V (var 1)) ∷ just (arr ⋆ KA.V (prodT (var 0) (var 1))) ∷ []
kappa-checks = refl

------------------------------------------------------------------------
-- 4. The (×-out) row types: for g : ⟪L, A, W, R⟫ → Z,
--   out(g) : ⟪L, A × W, R⟫ → Z,   ε : ⟪L, κ_{A,W}, R⟫ ; out(g) ⇒ g.

xoutTy : List Tm → Tm → Tm → List Tm → Tm → Ty
xoutTy L A W R Z = arr ⋆ (lstT (L ++ prodT A W ∷ R)) Z

xoutEpsTy : List Tm → Tm → Tm → List Tm → Tm → Tm → Tm → Ty
xoutEpsTy L A W R Z g out =
  arr (arr ⋆ (lstT (L ++ A ∷ W ∷ R)) Z)
      (cmp (lstT (L ++ A ∷ W ∷ R)) (lstT (L ++ prodT A W ∷ R)) Z
           (actT L (A ∷ W ∷ []) (prodT A W) R (Kappa.κ A W)) out)
      g

-- Sanity: the composite in xoutEpsTy is well typed at a variable out.
Γx : Ctx
Γx = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (lstT (var 0 ∷ var 1 ∷ var 2 ∷ [])) (var 3)
       ▸ arr ⋆ (lstT (var 0 ∷ prodT var1 var2 ∷ [])) (var 3)
  where var1 = var 1 ; var2 = var 2

xout-src : tyA Γx (cmp (lstT (var 0 ∷ var 1 ∷ var 2 ∷ [])) (lstT (var 0 ∷ prodT (var 1) (var 2) ∷ [])) (var 3)
                       (actT (var 0 ∷ []) (var 1 ∷ var 2 ∷ []) (prodT (var 1) (var 2)) [] (Kappa.κ (var 1) (var 2)))
                       (var 5))
           ≡ just (arr ⋆ (lstT (var 0 ∷ var 1 ∷ var 2 ∷ [])) (var 3))
xout-src = refl

------------------------------------------------------------------------
-- 5. The pair row at an inner slot, and the evaluation row at a
--    nonempty apex.
--
-- U ⊗ V is Brep's ∀ at pt over (X, m : ⟪U, V⟫ → X) (as in BrepGB), and
-- m_{U,V} : ⟪U, V⟫ → U ⊗ V is its Λ at the generic model. The left
-- evaluation row at apex Φ = [U, V] is the residual BREP instance
-- itself: Λb : ⟪U, V⟫ → A\Z for b : ⟪A, U, V⟫ → Z, with
-- β : ⟪A, Λb⟫ ; e^ℓ ⇒ b. The pair row at slot 1 with L = [A]: from
-- b : ⟪A, U, V⟫ → Z,
--   c := ⟪A, π_{(A\Z, Λb)}⟫ ; e^ℓ : ⟪A, U ⊗ V⟫ → Z,
-- and its level-0 cut goal ε : ⟪A, m_{U,V}⟫ ; c ⇒ b, built as the unit
-- row's (an associator, `nest`, ⟪A, β_⊗⟫, the residual's β). Goals at
-- levels ≥ 1 need Λ/β on cells for residual BREP (ledger S40(e4)),
-- which is not encoded.

resTel₂ : Shape → Tm → Tm → Tm → Tm → Tm → Ctx
resTel₂ _ a c u v b = TθH a c ▸ tag ⋆ u ▸ tag ⋆ v ▸ tag (arr ⋆ (lstT (a ∷ u ∷ v ∷ [])) c) b

resLam₂ resBeta₂ : Shape → Tm → Tm → Tm → Tm → Tm → Tm
resLam₂  sh a c u v b = bnd (mm (rsd rLam  sh 2)) 0 (resTel₂ sh a c u v b) ⟨⟩
resBeta₂ sh a c u v b = bnd (mm (rsd rBeta sh 2)) 0 (resTel₂ sh a c u v b) ⟨⟩

tensT : Tm → Tm → Tm
tensT U V = allTm pt (TθW (lstT (U ∷ V ∷ [])))

module PairRowL (A U V Z b : Tm) where
  UV TV AZ AT AAZ AUV : Tm
  UV  = lstT (U ∷ V ∷ [])
  TV   = tensT U V
  AZ  = lhomT A Z
  AT  = lstT (A ∷ TV ∷ [])
  AAZ = lstT (A ∷ AZ ∷ [])
  AUV = lstT (A ∷ U ∷ V ∷ [])

  b̂ r eℓ m actm actr c : Tm
  b̂    = resLam₂ shL A Z U V b                -- ⟪U, V⟫ → A\Z
  r    = genLeg UV AZ b̂                       -- U ⊗ V → A\Z
  eℓ   = eLT A Z
  m    = genLam UV                            -- m_{U,V} : ⟪U, V⟫ → U ⊗ V
  actm = actT (A ∷ []) (U ∷ V ∷ []) TV [] m     -- ⟪A, m⟫ : ⟪A, U, V⟫ → ⟪A, U ⊗ V⟫
  actr = actT (A ∷ []) (TV ∷ []) AZ [] r        -- ⟪A, r⟫ : ⟪A, U ⊗ V⟫ → ⟪A, A\Z⟫
  c    = cmp AT AAZ Z actr eℓ                  -- the row's c

  mr : Tm
  mr = cmp UV TV AZ m r

  t₀ t₁ t₂ t₃ : Tm
  t₀ = cmp AUV AT Z actm c
  t₁ = cmp AUV AAZ Z (cmp AUV AT AAZ actm actr) eℓ
  t₂ = cmp AUV AAZ Z (actT (A ∷ []) (U ∷ V ∷ []) AZ [] mr) eℓ
  t₃ = cmp AUV AAZ Z (actT (A ∷ []) (U ∷ V ∷ []) AZ [] b̂) eℓ

  s₁ s₂ s₃ s₄ ε′ : Tm
  s₁ = assocI AUV AT AAZ Z actm actr eℓ
  s₂ = rw AUV AAZ Z (cmp AUV AT AAZ actm actr) (actT (A ∷ []) (U ∷ V ∷ []) AZ [] mr)
          (nestT false (A ∷ []) [] (U ∷ V ∷ []) TV [] AZ [] m r) eℓ
  s₃ = rw AUV AAZ Z (actT (A ∷ []) (U ∷ V ∷ []) AZ [] mr) (actT (A ∷ []) (U ∷ V ∷ []) AZ [] b̂)
          (cellActT (A ∷ []) (U ∷ V ∷ []) AZ [] 1 (⟨⟩ ,ₛ mr ,ₛ b̂ ,ₛ genBeta UV AZ b̂)) eℓ
  s₄ = resBeta₂ shL A Z U V b
  ε′ = vc AUV Z t₀ t₁ b s₁ (vc AUV Z t₁ t₂ b s₂ (vc AUV Z t₂ t₃ b s₃ s₄))

-- Γp = (A U V Z : ⋆, b : ⟪A, U, V⟫ → Z).
Γp : Ctx
Γp = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (lstT (var 0 ∷ var 1 ∷ var 2 ∷ [])) (var 3)

module PL = PairRowL (var 0) (var 1) (var 2) (var 3) (var 4)

-- The evaluation row at apex [U, V]: Λ and β, exact types.
evalRow-checks :
  tyOf Γp PL.b̂ ∷ tyOf Γp PL.s₄ ∷ [] ≡
  just (arr ⋆ PL.UV PL.AZ) ∷
  just (arr (arr ⋆ PL.AUV (var 3))
            (cmp PL.AUV PL.AAZ (var 3) (actT (var 0 ∷ []) (var 1 ∷ var 2 ∷ []) PL.AZ [] PL.b̂) PL.eℓ)
            (var 4)) ∷ []
evalRow-checks = refl

pairRow-c : tyOf Γp PL.c ≡ just (arr ⋆ PL.AT (var 3))
pairRow-c = refl

pairRow-ε : tyOf Γp PL.ε′ ≡ just (arr (arr ⋆ PL.AUV (var 3)) PL.t₀ (var 4))
pairRow-ε = refl

pairRow-ε-wf : wfTy Γp PL.ε′ ≡ true
pairRow-ε-wf = refl

-- Negative: the evaluation row's Λ with a body of the wrong source
-- (⟪U, A, V⟫ → Z, the apex not after A) is rejected. The body tag is
-- given b's actual type, so the context is well formed (checked) and
-- only residual BREP's check of the body against the entry rejects it.
Γpbad : Ctx
Γpbad = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (lstT (var 1 ∷ var 0 ∷ var 2 ∷ [])) (var 3)

badTel : Ctx
badTel = TθH (var 0) (var 3) ▸ tag ⋆ (var 1) ▸ tag ⋆ (var 2)
           ▸ tag (arr ⋆ (lstT (var 1 ∷ var 0 ∷ var 2 ∷ [])) (var 3)) (var 4)

evalRow-bad-ctx : is-just (V.ctx? (Γpbad ⧺ badTel)) ≡ true
evalRow-bad-ctx = refl

evalRow-bad : tyOf Γpbad (bnd (mm (rsd rLam shL 2)) 0 badTel ⟨⟩) ≡ nothing
evalRow-bad = refl

-- The pair row at slot 0 with R = [W] (c only): from b : ⟪U, V, W⟫ → Z,
-- c := ⟪π_{(Z/W, Λb)}, W⟫ ; e^r : ⟪U ⊗ V, W⟫ → Z.
module PairRowR (W U V Z b : Tm) where
  UV ZW TW ZWW : Tm
  UV  = lstT (U ∷ V ∷ [])
  ZW  = rhomT Z W
  TW  = lstT (tensT U V ∷ W ∷ [])
  ZWW = lstT (ZW ∷ W ∷ [])

  b̂ r c : Tm
  b̂ = bnd (mm (rsd rLam shR 2)) 0
        (TθH W Z ▸ tag ⋆ U ▸ tag ⋆ V ▸ tag (arr ⋆ (lstT (U ∷ V ∷ W ∷ [])) Z) b) ⟨⟩
  r = genLeg UV ZW b̂
  c = cmp TW ZWW Z (actT [] (tensT U V ∷ []) ZW (W ∷ []) r) (eRT W Z)

-- Γq = (W U V Z : ⋆, b : ⟪U, V, W⟫ → Z).
Γq : Ctx
Γq = ε ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (lstT (var 1 ∷ var 2 ∷ var 0 ∷ [])) (var 3)

module PR = PairRowR (var 0) (var 1) (var 2) (var 3) (var 4)

pairRowR-c : tyOf Γq PR.b̂ ∷ tyOf Γq PR.c ∷ [] ≡
  just (arr ⋆ PR.UV PR.ZW) ∷ just (arr ⋆ PR.TW (var 3)) ∷ []
pairRowR-c = refl

------------------------------------------------------------------------
-- 6. Λ and β on cells for the left residual (formers rl, rb).
--
-- Γc = (A C U : ⋆, u v : ⟪A, U⟫ → C, α : u ⇒ v, w : ⟪A, U⟫ → C,
--       α′ : u ⇒ v, Ξ : α ⇒ α′).

Γc : Ctx
Γc = ε ▸ ⋆ ▸ ⋆ ▸ ⋆
       ▸ arr ⋆ (lstT (var 0 ∷ var 2 ∷ [])) (var 1)
       ▸ arr ⋆ (lstT (var 0 ∷ var 2 ∷ [])) (var 1)
       ▸ arr (arr ⋆ (lstT (var 0 ∷ var 2 ∷ [])) (var 1)) (var 3) (var 4)
       ▸ arr (arr ⋆ (lstT (var 0 ∷ var 2 ∷ [])) (var 1)) (var 3) (var 4)
       ▸ arr (arr (arr ⋆ (lstT (var 0 ∷ var 2 ∷ [])) (var 1)) (var 3) (var 4)) (var 5) (var 6)

XU : Tm
XU = lstT (var 0 ∷ var 2 ∷ [])

Bc₁ Bc₂ Bc₃ : Ty
Bc₁ = arr ⋆ XU (var 1)
Bc₂ = arr Bc₁ (var 3) (var 4)
Bc₃ = arr Bc₂ (var 5) (var 6)

cTel : Ty → Tm → Ctx
cTel B t = TθH (var 0) (var 1) ▸ tag ⋆ (var 2) ▸ tag B t

ΛT : Ty → Tm → Tm
ΛT B t = bnd (mm (rsd rLam shL 1)) 0 (cTel B t) ⟨⟩

ΛC βC βCI : Ty → Tm → Tm
ΛC  B t = bnd (rl 1) 0 (cTel B t) ⟨⟩
βC  B t = bnd (rb 1 true) 0 (cTel B t) ⟨⟩
βCI B t = bnd (rb 1 false) 0 (cTel B t) ⟨⟩

AC : Tm
AC = lhomT (var 0) (var 1)

-- Λα : Λu ⇒ Λv, and Λ on the 3-cell Ξ : Λα ⇒ Λα′ — exact types.
lamCell-checks :
  tyOf Γc (ΛC Bc₂ (var 5)) ∷ tyOf Γc (ΛC Bc₃ (var 7)) ∷ [] ≡
  just (arr (arr ⋆ (lstT (var 2 ∷ [])) AC) (ΛT Bc₁ (var 3)) (ΛT Bc₁ (var 4))) ∷
  just (arr (arr (arr ⋆ (lstT (var 2 ∷ [])) AC) (ΛT Bc₁ (var 3)) (ΛT Bc₁ (var 4)))
            (ΛC Bc₂ (var 5)) (ΛC Bc₂ (var 6))) ∷ []
lamCell-checks = refl

-- β on the 2-cell α, both directions: well-typed, with well-formed types.
betaCell-wf : wfTy Γc (βC Bc₂ (var 5)) ∷ wfTy Γc (βCI Bc₂ (var 5)) ∷ [] ≡ true ∷ true ∷ []
betaCell-wf = refl

-- Negatives: rl at a map body (that is rsd's Λ, not a cell); rb at a
-- 3-cell body; rl with a body over ⟪U, A⟫ → C (apex before A).
Γc′ : Ctx
Γc′ = ε ▸ ⋆ ▸ ⋆ ▸ ⋆
        ▸ arr ⋆ (lstT (var 2 ∷ var 0 ∷ [])) (var 1)
        ▸ arr ⋆ (lstT (var 2 ∷ var 0 ∷ [])) (var 1)
        ▸ arr (arr ⋆ (lstT (var 2 ∷ var 0 ∷ [])) (var 1)) (var 3) (var 4)

cell-negs :
  tyOf Γc (ΛC Bc₁ (var 3)) ∷ tyOf Γc (βC Bc₃ (var 7)) ∷
  tyOf Γc′ (ΛC (arr (arr ⋆ (lstT (var 2 ∷ var 0 ∷ [])) (var 1)) (var 3) (var 4)) (var 5)) ∷ [] ≡
  nothing ∷ nothing ∷ nothing ∷ []
cell-negs = refl

-- Negative: a telescope with a nonempty bound part Δ (one object before
-- the tags) is rejected (rl is stated for Δ empty).
cell-neg-Δ : tyOf Γc (bnd (rl 1) 0 (ε ▸ ⋆ ▸ tag ⋆ (var 0) ▸ tag ⋆ (var 1) ▸ tag ⋆ (var 2) ▸ tag Bc₂ (var 5)) ⟨⟩) ≡ nothing
cell-neg-Δ = refl

-- The context of the last negative is well formed, so it is rejected by
-- the former's check of the body against the entry.
cell-neg-ctx : is-just (V.ctx? (Γc′ ⧺ cTel (arr (arr ⋆ (lstT (var 2 ∷ var 0 ∷ [])) (var 1)) (var 3) (var 4)) (var 5))) ≡ true
cell-neg-ctx = refl

-- The exact type of β_α, built by hand:
--   (⟪A, Λα⟫ ▹ e^ℓ) ∗₁ β_v  ⇛  β_u ∗₁ α.
module BetaCellHand where
  Λu Λv Λα eℓ XA aU aV cl xu xv wr βu βv l r : Tm
  Λu = ΛT Bc₁ (var 3)
  Λv = ΛT Bc₁ (var 4)
  Λα = ΛC Bc₂ (var 5)
  eℓ = eLT (var 0) (var 1)
  XA = lstT (var 0 ∷ AC ∷ [])
  aU = actT (var 0 ∷ []) (var 2 ∷ []) AC [] Λu
  aV = actT (var 0 ∷ []) (var 2 ∷ []) AC [] Λv
  cl = cellActT (var 0 ∷ []) (var 2 ∷ []) AC [] 1 (⟨⟩ ,ₛ Λu ,ₛ Λv ,ₛ Λα)
  xu = cmp XU XA (var 1) aU eℓ
  xv = cmp XU XA (var 1) aV eℓ
  wr = rw XU XA (var 1) aU aV cl eℓ
  βu = bnd (mm (rsd rBeta shL 1)) 0 (cTel Bc₁ (var 3)) ⟨⟩
  βv = bnd (mm (rsd rBeta shL 1)) 0 (cTel Bc₁ (var 4)) ⟨⟩
  l  = vc XU (var 1) xu xv (var 4) wr βv
  r  = vc XU (var 1) xu (var 3) (var 4) βu (var 5)

betaCell-type : tyOf Γc (βC Bc₂ (var 5)) ≡
  just (arr (arr (arr ⋆ XU (var 1)) BetaCellHand.xu (var 4)) BetaCellHand.l BetaCellHand.r)
betaCell-type = refl

-- The pieces are themselves well typed (so the type is not junk).
betaCell-pieces : wfTy Γc BetaCellHand.l ∷ wfTy Γc BetaCellHand.r ∷ [] ≡ true ∷ true ∷ []
betaCell-pieces = refl

------------------------------------------------------------------------
-- 7. Clause (a′) at n = 1: κ₁ : T/⟦D¹⟧ → lim_{(D¹)°}(const T).
--
-- ⟦D¹⟧ = μ(X, s, t : ⟪⟫ → X, g : s ⇒ t), Brep's ∀ at pt; its generators
-- are Λ at the generic model (Λ on the 2-cell g is Brep's Λ on cells).
-- With W := T/⟦D¹⟧ and e^r : ⟪W, ⟦D¹⟧⟫ → T, the time-slot reading of e^r
-- at the generators is
--   a := ⟪W, e_s⟫ ; e^r,  b := ⟪W, e_t⟫ ; e^r : W → T,
--   ⟪W, e_g⟫ ▹ e^r : a ⇒ b    (the slot action on a 1-cell, R = []).
-- The specified cone over an arrow x → y (CaTTExp.Cones, ConeOf) has
-- p_f : p_y ⇒ p_x ; F. So the cone of κ₁ is over the arrow with the
-- legs swapped, p_x := b, p_y := a, F := 1_T, its cell a ⇒ b ⇒ b ; 1_T
-- (a right unitor): the arrow of ⟦D¹⟧ is reversed, which is the ° of
-- (a′). κ₁ := Λ of that cone. The mark clause (a′₁) marks κ₁(T) inv,
-- standalone as (a′₀) in CaTTExp.Binder.BrepGBMark, and (DES) then gives
-- it an inverse.

Arr : P.Ctx
Arr = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (P.var 0) (P.var 1)

D1Tel : Ctx
D1Tel = ε ▸ ⋆ ▸ arr ⋆ (lstT []) Xb ▸ arr ⋆ (lstT []) Xb
          ▸ arr (arr ⋆ (lstT []) Xb) (bvar 0 1) (bvar 0 2) ▸ tag ⋆ Xb

D1T : Tm
D1T = allTm pt D1Tel

genS genT genG : Tm
genS = lamOf D1Tel (lstT []) (arr ⋆ (lstT []) Xb) (bvar 0 1)
genT = lamOf D1Tel (lstT []) (arr ⋆ (lstT []) Xb) (bvar 0 2)
genG = lamOf D1Tel (lstT []) (arr (arr ⋆ (lstT []) Xb) (bvar 0 1) (bvar 0 2)) (bvar 0 3)

limArrTel : Tm → Ctx
limArrTel T = ε ▸ tag ⋆ T ▸ tag ⋆ T ▸ tag (arr ⋆ T T) (idT T)

L₁ : Tm → Tm
L₁ T = allTm Arr (limArrTel T)

-- The right unitor f ⇒ f ; 1_Q.
runitI : Tm → Tm → Tm → Tm
runitI P Q f = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1))
                   (arr (arr ⋆ (var 0) (var 1)) (var 2) (cmp (var 0) (var 1) (var 1) (var 2) (idT (var 1))))
                   (⟨⟩ ,ₛ P ,ₛ Q ,ₛ f)

module Kappa1 (T : Tm) where
  W WD eR aS aT aG la lb wr cell : Tm
  W    = rhomT T D1T
  WD   = lstT (W ∷ D1T ∷ [])
  eR   = eRT D1T T
  aS   = actT (W ∷ []) [] D1T [] genS
  aT   = actT (W ∷ []) [] D1T [] genT
  aG   = cellActT (W ∷ []) [] D1T [] 1 (⟨⟩ ,ₛ genS ,ₛ genT ,ₛ genG)
  la   = cmp W WD T aS eR
  lb   = cmp W WD T aT eR
  wr   = rw W WD T aS aT aG eR                       -- a ⇒ b
  cell = vc W T la lb (cmp W T T lb (idT T)) wr (runitI W T lb)

  cellTyK : Ty
  cellTyK = arr (arr ⋆ W T) la (cmp W T T lb (idT T))

  κ₁ : Tm
  κ₁ = bnd (mm (old (brep kLam Arr))) 0
         (limArrTel T ▸ tag ⋆ W ▸ tag (arr ⋆ W T) lb ▸ tag (arr ⋆ W T) la ▸ tag cellTyK cell) ⟨⟩

-- ΓT = (T : ⋆).
ΓT : Ctx
ΓT = ε ▸ ⋆

module K1 = Kappa1 (var 0)

kappa1-pieces :
  tyOf ε D1T ∷ tyOf ε genS ∷ tyOf ε genG ∷ tyOf ΓT K1.wr ∷ tyOf ΓT K1.cell ∷ [] ≡
  just ⋆ ∷ just (arr ⋆ (lstT []) D1T) ∷
  just (arr (arr ⋆ (lstT []) D1T) genS genT) ∷
  just (arr (arr ⋆ K1.W (var 0)) K1.la K1.lb) ∷
  just K1.cellTyK ∷ []
kappa1-pieces = refl

kappa1-type : tyOf ΓT K1.κ₁ ≡ just (arr ⋆ K1.W (L₁ (var 0)))
kappa1-type = refl

-- The cone the other way round (the arrow of ⟦D¹⟧ not reversed: legs
-- p_x := a, p_y := b with the same cell) is rejected: the specified
-- cone's cell would have to be b ⇒ a ; 1_T.
kappa1-unreversed :
  ok (tyOf ΓT (bnd (mm (old (brep kLam Arr))) 0
        (limArrTel (var 0) ▸ tag ⋆ K1.W ▸ tag (arr ⋆ K1.W (var 0)) K1.la
           ▸ tag (arr ⋆ K1.W (var 0)) K1.lb ▸ tag K1.cellTyK K1.cell) ⟨⟩)) ≡ false
kappa1-unreversed = refl

-- (a′₁) as a standalone mark clause, and (DES)'s inverse of κ₁.
kappa1Arg : Tm → Maybe Tm
kappa1Arg (bnd _ _ Tel _) = firstC Tel
  where
  firstC : Ctx → Maybe Tm
  firstC ε                       = nothing
  firstC (ε ▸[ _ ] arr _ C _)    = just C
  firstC (ε ▸[ _ ] ⋆)            = nothing
  firstC (Γ ▸[ m ] x ▸[ _ ] _)   = firstC (Γ ▸[ m ] x)
kappa1Arg _ = nothing

k1Mark : Ctx → Mark → Tm → Bool
k1Mark Γ m t = varMark Γ m t ∨ ((m ==M minv) ∧ isK t (kappa1Arg t))
  where
  isK : Tm → Maybe Tm → Bool
  isK t (just C) = t ==Tm Kappa1.κ₁ C
  isK t nothing  = false

module K1M = CW 𝕊 cattSide k1Mark

k1Inv : Tm
k1Inv = bnd (mm (dz (Des.linv 1))) 0 ε (⟨⟩ ,ₛ K1.W ,ₛ L₁ (var 0) ,ₛ K1.κ₁)

kappa1-inv : (K1M.infer ΓT k1Inv >>= λ r → just (fst r)) ≡ just (arr ⋆ (L₁ (var 0)) K1.W)
kappa1-inv = refl

-- Without (a′₁), (MARK) alone does not accept the inverse.
kappa1-needed : ok (tyOf ΓT k1Inv) ≡ false
kappa1-needed = refl

-- Non-permissiveness of (a′₁): an unmarked variable of κ₁'s type gets no
-- inverse under k1Mark, an inv-marked one does under (MARK) alone.
linvOf : Tm → Tm
linvOf f = bnd (mm (dz (Des.linv 1))) 0 ε (⟨⟩ ,ₛ Kappa1.W (var 0) ,ₛ L₁ (var 0) ,ₛ f)

kappa1-negs :
  ok (K1M.infer (ΓT ▸ arr ⋆ K1.W (L₁ (var 0))) (linvOf (var 1)) >>= λ r → just (fst r)) ∷
  ok (tyOf (ΓT ▸[ minv ∷ [] ] arr ⋆ K1.W (L₁ (var 0))) (linvOf (var 1))) ∷ [] ≡
  false ∷ true ∷ []
kappa1-negs = refl

------------------------------------------------------------------------
-- 8. Clause (a′) at n = 2: κ₂ : T/⟦D²⟧ → lim_{(D²)°}(const T).
--
-- ⟦D²⟧ = μ(X, s, t : ⟪⟫ → X, f, g : s ⇒ t, α : f ⇒ g), with generators
-- by Λ at the generic model. With W := T/⟦D²⟧, the time-slot readings of
-- e^r are la, lb : W → T (at s, t), C_f, C_g : la ⇒ lb (at f, g: the
-- slot action on 1-cells, whiskered by e^r) and C_α : C_f ⇒ C_g (at α:
-- the slot action on a 2-cell, whiskered by e^r). The specified cone
-- over D² = (x, y, f, g, α) (CaTTExp.Cones, ConeOf) has
--   p_f : p_y ⇒ p_x ; f,   p_g : p_y ⇒ p_x ; g,
--   p_α : p_g ⇛ p_f ∗₁ (p_x ▹ α).
-- With const T (f = g = 1_T, α = 1), the cone of κ₂ takes
--   p_x := lb, p_y := la, p_f := C_g ∗₁ ρ, p_g := C_f ∗₁ ρ   (ρ the right unitor),
--   p_α := (C_α ∗₁ ρ) then a coherence (C_g ∗₁ ρ) ⇛ (C_g ∗₁ ρ) ∗₁ (lb ▹ 1).
-- So both the 1-cell and the 2-cell of D² are reversed: (D²)° is the
-- total dual (for disks every dual is again Dⁿ).

D2P : P.Ctx
D2P = P.ε P.▸ P.⋆ P.▸ P.⋆ P.▸ P.arr P.⋆ (P.var 0) (P.var 1) P.▸ P.arr P.⋆ (P.var 0) (P.var 1)
        P.▸ P.arr (P.arr P.⋆ (P.var 0) (P.var 1)) (P.var 2) (P.var 3)

E₀ : Ty
E₀ = arr ⋆ (lstT []) Xb

D2Tel : Ctx
D2Tel = ε ▸ ⋆ ▸ E₀ ▸ E₀ ▸ arr E₀ (bvar 0 1) (bvar 0 2) ▸ arr E₀ (bvar 0 1) (bvar 0 2)
          ▸ arr (arr E₀ (bvar 0 1) (bvar 0 2)) (bvar 0 3) (bvar 0 4) ▸ tag ⋆ Xb

D2T : Tm
D2T = allTm pt D2Tel

g2s g2t g2f g2g g2α : Tm
g2s = lamOf D2Tel (lstT []) E₀ (bvar 0 1)
g2t = lamOf D2Tel (lstT []) E₀ (bvar 0 2)
g2f = lamOf D2Tel (lstT []) (arr E₀ (bvar 0 1) (bvar 0 2)) (bvar 0 3)
g2g = lamOf D2Tel (lstT []) (arr E₀ (bvar 0 1) (bvar 0 2)) (bvar 0 4)
g2α = lamOf D2Tel (lstT []) (arr (arr E₀ (bvar 0 1) (bvar 0 2)) (bvar 0 3) (bvar 0 4)) (bvar 0 5)

-- The identity 2-cell on a map h : P → Q.
id2 : Tm → Tm → Tm → Tm
id2 P Q h = coh (ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1)) (arr (arr ⋆ (var 0) (var 1)) (var 2) (var 2)) (⟨⟩ ,ₛ P ,ₛ Q ,ₛ h)

limD2Tel : Tm → Ctx
limD2Tel T = ε ▸ tag ⋆ T ▸ tag ⋆ T ▸ tag (arr ⋆ T T) (idT T) ▸ tag (arr ⋆ T T) (idT T)
               ▸ tag (arr (arr ⋆ T T) (idT T) (idT T)) (id2 T T (idT T))

L₂ : Tm → Tm
L₂ T = allTm D2P (limD2Tel T)

-- Whiskers and composites of 3-cells.
rw3 : Ty → Tm → Tm → Tm → Tm   -- X ∗₀ h for a 3-cell X : C, h : Q → Z
rw3 C Z X h = Cy.rwT 0 2 X C Z h
wr3 : Ty → Tm → Tm → Tm → Tm   -- X ∗₁ r for a 3-cell X : C, r a 2-cell into z
wr3 C z X r = Cy.rwT 1 1 X C z r
vc3 : Ty → Tm → Tm → Tm → Tm   -- X then Y, 3-cells, Y into z
vc3 C z X Y = Cy.rwT 2 0 X C z Y

module Kappa2 (T : Tm) where
  W WD eR : Tm
  W  = rhomT T D2T
  WD = lstT (W ∷ D2T ∷ [])
  eR = eRT D2T T

  aS aT aF aG aA : Tm
  aS = actT (W ∷ []) [] D2T [] g2s
  aT = actT (W ∷ []) [] D2T [] g2t
  aF = cellActT (W ∷ []) [] D2T [] 1 (⟨⟩ ,ₛ g2s ,ₛ g2t ,ₛ g2f)
  aG = cellActT (W ∷ []) [] D2T [] 1 (⟨⟩ ,ₛ g2s ,ₛ g2t ,ₛ g2g)
  aA = cellActT (W ∷ []) [] D2T [] 2 (⟨⟩ ,ₛ g2s ,ₛ g2t ,ₛ g2f ,ₛ g2g ,ₛ g2α)

  la lb lb1 : Tm
  la  = cmp W WD T aS eR
  lb  = cmp W WD T aT eR
  lb1 = cmp W T T lb (idT T)

  Cf Cg Cα ρ : Tm
  Cf = rw W WD T aS aT aF eR                                     -- la ⇒ lb
  Cg = rw W WD T aS aT aG eR
  Cα = rw3 (arr (arr (arr ⋆ W WD) aS aT) aF aG) T aA eR          -- Cf ⇛ Cg
  ρ  = runitI W T lb                                             -- lb ⇒ lb ; 1

  Bk : Ty
  Bk = arr ⋆ W T

  pf pg : Tm
  pf = vc W T la lb lb1 Cg ρ
  pg = vc W T la lb lb1 Cf ρ

  -- lb ▹ 1_{1_T} : lb ; 1 ⇒ lb ; 1.
  lbα : Tm
  lbα = Cy.lwT 0 1 lb W (id2 T T (idT T)) (arr (arr ⋆ T T) (idT T) (idT T))

  tgtα : Tm
  tgtα = vc W T la lb1 lb1 pf lbα

  -- The coherence (c ∗₁ ρ) ⇛ (c ∗₁ ρ) ∗₁ (lb ▹ 1) over (W, T, la, lb, c : la ⇒ lb).
  cohα : Tm
  cohα = coh Γα tyα (⟨⟩ ,ₛ W ,ₛ T ,ₛ la ,ₛ lb ,ₛ Cg)
    where
    Γα : Ctx
    Γα = ε ▸ ⋆ ▸ ⋆ ▸ arr ⋆ (var 0) (var 1) ▸ arr ⋆ (var 0) (var 1)
           ▸ arr (arr ⋆ (var 0) (var 1)) (var 2) (var 3)
    v0 v1 v2 v3 v4 l1 cρ : Tm
    v0 = var 0 ; v1 = var 1 ; v2 = var 2 ; v3 = var 3 ; v4 = var 4
    l1 = cmp v0 v1 v1 v3 (idT v1)
    cρ = vc v0 v1 v2 v3 l1 v4 (runitI v0 v1 v3)
    tyα : Ty
    tyα = arr (arr (arr ⋆ v0 v1) v2 l1) cρ
              (vc v0 v1 v2 l1 l1 cρ (Cy.lwT 0 1 v3 v0 (id2 v1 v1 (idT v1)) (arr (arr ⋆ v1 v1) (idT v1) (idT v1))))

  Ck : Ty
  Ck = arr Bk la lb1

  pα : Tm
  pα = vc3 (arr Ck pg pf) tgtα (wr3 (arr (arr Bk la lb) Cf Cg) lb1 Cα ρ) cohα

  κ₂ : Tm
  κ₂ = bnd (mm (old (brep kLam D2P))) 0
         (limD2Tel T ▸ tag ⋆ W ▸ tag Bk lb ▸ tag Bk la ▸ tag Ck pf ▸ tag Ck pg
            ▸ tag (arr Ck pg tgtα) pα) ⟨⟩

module K2 = Kappa2 (var 0)

kappa2-pieces :
  ok (tyOf ε D2T) ∷ ok (tyOf ε g2α) ∷ ok (tyOf ΓT K2.Cα) ∷ ok (tyOf ΓT K2.cohα) ∷ ok (tyOf ΓT K2.pα) ∷ [] ≡
  true ∷ true ∷ true ∷ true ∷ true ∷ []
kappa2-pieces = refl

kappa2-types :
  tyOf ΓT K2.Cf ∷ tyOf ΓT K2.Cα ∷ tyOf ΓT K2.pα ∷ tyOf ΓT K2.κ₂ ∷ [] ≡
  just (arr K2.Bk K2.la K2.lb) ∷
  just (arr (arr K2.Bk K2.la K2.lb) K2.Cf K2.Cg) ∷
  just (arr K2.Ck K2.pg K2.tgtα) ∷
  just (arr ⋆ K2.W (L₂ (var 0))) ∷ []
kappa2-types = refl

-- Not reversing the 2-cell (p_f := C_f ∗₁ ρ, p_g := C_g ∗₁ ρ, with the
-- same C_α) is rejected: the specified cone needs p_g ⇛ p_f ∗₁ (…).
kappa2-unreversed :
  ok (tyOf ΓT (bnd (mm (old (brep kLam D2P))) 0
       (limD2Tel (var 0) ▸ tag ⋆ K2.W ▸ tag K2.Bk K2.lb ▸ tag K2.Bk K2.la
          ▸ tag K2.Ck K2.pg ▸ tag K2.Ck K2.pf ▸ tag (arr K2.Ck K2.pg K2.tgtα) K2.pα) ⟨⟩)) ≡ false
kappa2-unreversed = refl

-- (a′₂) as a standalone mark clause, with (DES)'s inverse.
k2Mark : Ctx → Mark → Tm → Bool
k2Mark Γ m t = varMark Γ m t ∨ ((m ==M minv) ∧ isK t (kappa1Arg t))
  where
  isK : Tm → Maybe Tm → Bool
  isK t (just C) = t ==Tm Kappa2.κ₂ C
  isK t nothing  = false

module K2M = CW 𝕊 cattSide k2Mark

k2Inv : Tm
k2Inv = bnd (mm (dz (Des.linv 1))) 0 ε (⟨⟩ ,ₛ K2.W ,ₛ L₂ (var 0) ,ₛ K2.κ₂)

kappa2-inv : (K2M.infer ΓT k2Inv >>= λ r → just (fst r)) ∷ tyOf ΓT k2Inv ∷ [] ≡
  just (arr ⋆ (L₂ (var 0)) K2.W) ∷ nothing ∷ []
kappa2-inv = refl
