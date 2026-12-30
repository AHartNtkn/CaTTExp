------------------------------------------------------------------------
-- DESC₀ over a marked 2-cell index (spec §9.2, ledger S59 (D);
-- notes/archive/desc-marked-higher-cells.md): the old descent-data shape
-- accepts a datum that no gluing restricts to; the repaired shape
-- (the comparison κ_α at a marked 2-cell is inv) rejects it.
--
-- The 1-truncated shadow, at the index Γ = (x, y, f, g : x → y,
-- α : f ⇒ g), all marked, γ constant at ⊤, so S ≃ ⊤. Fibrations over
-- ⊤ are categories; we take one-object categories, i.e. monoids (unit laws and
-- associativity). Over ⊤:
--   * E_f, E_g are functors (monoid homs) E_x → E_y; the old shape's
--     mark at a marked 1-cell (the pullback comparison over ⊤) asks
--     them to be invertible;
--   * E_α : E_f ⇒ E_g is a natural transformation: an element c of E_y
--     with c · E_f m ≡ E_g m · c; its comparison κ_α over the identity
--     cell γ(α) = 1 is E_α itself; the repaired shape asks it inv.
-- The restriction R(M) of the glued object M over S ≃ ⊤ is
-- (M, M, id, id, unit): the component over α is the transport along
-- the (identity) cocone cell.
--
-- Proved:
--   * bad-old : the datum (ℕ, ℕ, id, id, 1) has the old marks;
--   * restr-new : every restriction has the new marks;
--   * inv-transport : an isomorphism of descent data d ≅ d′ (homs φx,
--     φy and invertible square components c_f, c_g, natural, and
--     compatible at α: c_g · φy E_α ≡ E′_α · c_f) carries an inverse of
--     E_α to one of E′_α, so the new mark is invariant under
--     isomorphism (only the d → d′ data of the isomorphism are used);
--   * bad-new : the bad datum lacks the new mark (1 has no inverse);
--   * no-glue : no isomorphism R(M) ≅ bad exists, for any M. So the old
--     DESC₀ (every datum with the old marks is ≅ R(glue)) is false
--     here, and the repaired premise excludes the counterexample.
--
-- Scope (not hidden): a shadow of the rule, not the rule. It models one
-- index, at γ = ⊤, in 1-truncated one-object fibres, with the
-- restriction computed by hand (the general Fib(S) ≃ Desc^μ is cited,
-- not formalized). Sufficiency of the repaired shape is not proved here.
------------------------------------------------------------------------
module CaTTExp.Descent.DescMarkedTwoCell where

open import CaTTExp.Prelude

record Mon : Set₁ where
  field
    C   : Set
    _·_ : C → C → C
    e   : C
    idl : ∀ m → e · m ≡ m
    idr : ∀ m → m · e ≡ m
    ass : ∀ a b c → (a · b) · c ≡ a · (b · c)
open Mon

record Hom (M N : Mon) : Set where
  field
    ap  : C M → C N
    ap· : ∀ a b → ap (_·_ M a b) ≡ _·_ N (ap a) (ap b)
    ape : ap (e M) ≡ e N
open Hom

idH : (M : Mon) → Hom M M
idH M = record { ap = λ m → m ; ap· = λ _ _ → refl ; ape = refl }

-- an element with a two-sided inverse
Inv : (M : Mon) → C M → Set
Inv M c = Σ (C M) (λ c′ → (_·_ M c c′ ≡ e M) × (_·_ M c′ c ≡ e M))

-- an invertible hom
IsIso : ∀ {M N} → Hom M N → Set
IsIso {M} {N} h = Σ (Hom N M) (λ k → (∀ m → ap k (ap h m) ≡ m) × (∀ n → ap h (ap k n) ≡ n))

-- descent data over Γ = (x, y, f, g, α) at γ = ⊤
record Datum : Set₁ where
  field
    Ex Ey : Mon
    Ef Eg : Hom Ex Ey
    Eα    : C Ey
    nat   : ∀ m → _·_ Ey Eα (ap Ef m) ≡ _·_ Ey (ap Eg m) Eα
open Datum

-- the old shape's marks: transversal cells over ⊤ (trivial), and the
-- pullback comparisons at the marked 1-cells f, g
OldOK : Datum → Set
OldOK d = IsIso (Ef d) × IsIso (Eg d)

-- the repaired shape adds: κ_α (here E_α) is inv
NewOK : Datum → Set
NewOK d = OldOK d × Inv (Ey d) (Eα d)

-- the restriction of the glued object M
R : Mon → Datum
R M = record { Ex = M ; Ey = M ; Ef = idH M ; Eg = idH M ; Eα = e M
             ; nat = λ m → trans (idl M m) (sym (idr M m)) }

-- An isomorphism of descent data, 1-truncated: monoid homs φx, φy
-- (invertibility of φx, φy is not needed below and is not asked) and
-- invertible components c_f, c_g ∈ E′_y of the square cells at f, g
-- (natural: c_f · φy (E_f m) ≡ E′_f (φx m) · c_f), compatible at α:
-- c_g · φy E_α ≡ E′_α · c_f.
record DIso (d d′ : Datum) : Set where
  field
    φx : Hom (Ex d) (Ex d′)
    φy : Hom (Ey d) (Ey d′)
    cf cg : C (Ey d′)
    cf-inv : Inv (Ey d′) cf
    cg-inv : Inv (Ey d′) cg
    natf : ∀ m → _·_ (Ey d′) cf (ap φy (ap (Ef d) m)) ≡ _·_ (Ey d′) (ap (Ef d′) (ap φx m)) cf
    natg : ∀ m → _·_ (Ey d′) cg (ap φy (ap (Eg d) m)) ≡ _·_ (Ey d′) (ap (Eg d′) (ap φx m)) cg
    compα : _·_ (Ey d′) cg (ap φy (Eα d)) ≡ _·_ (Ey d′) (Eα d′) cf
open DIso

------------------------------------------------------------------------
-- The natural numbers under +.

private
  +0 : ∀ m → m + 0 ≡ m
  +0 zero    = refl
  +0 (suc m) = cong suc (+0 m)

  +ass : ∀ a b c → (a + b) + c ≡ a + (b + c)
  +ass zero    b c = refl
  +ass (suc a) b c = cong suc (+ass a b c)

  +suc : ∀ m n → m + suc n ≡ suc (m + n)
  +suc zero    n = refl
  +suc (suc m) n = cong suc (+suc m n)

ℕ+ : Mon
ℕ+ = record { C = Nat ; _·_ = _+_ ; e = 0 ; idl = λ m → refl ; idr = +0 ; ass = +ass }

bad : Datum
bad = record { Ex = ℕ+ ; Ey = ℕ+ ; Ef = idH ℕ+ ; Eg = idH ℕ+ ; Eα = 1
             ; nat = λ m → sym (trans (+suc m 0) (cong suc (+0 m))) }

idIso : (M : Mon) → IsIso (idH M)
idIso M = idH M , (λ _ → refl) , (λ _ → refl)

bad-old : OldOK bad
bad-old = idIso ℕ+ , idIso ℕ+

restr-new : ∀ M → NewOK (R M)
restr-new M = (idIso M , idIso M) , e M , idl M (e M) , idl M (e M)

-- An isomorphism of data carries an inverse of E_α to one of E′_α:
-- E′_α = c_g · φ(E_α) · c_f⁻¹ has inverse c_f · φ(a) · c_g⁻¹.
module _ {d d′ : Datum} (ι : DIso d d′) where
  private
    N = Ey d′
    _∙_ = _·_ N
    infixl 7 _∙_
    A = ap (φy ι) (Eα d)
    E′ = Eα d′
    f′ = fst (cf-inv ι)
    g′ = fst (cg-inv ι)
    as = ass N
    -- E′ = c_g ∙ A ∙ c_f⁻¹
    E′-eq : E′ ≡ (cg ι ∙ A) ∙ f′
    E′-eq = trans (sym (idr N E′))
             (trans (cong (E′ ∙_) (sym (fst (snd (cf-inv ι)))))
             (trans (sym (as E′ (cf ι) f′)) (cong (_∙ f′) (sym (compα ι)))))
    -- four-term cancellation: (x ∙ y) ∙ (z ∙ w) with y ∙ z ≡ e gives x ∙ w
    canc : ∀ x y z w → y ∙ z ≡ e N → (x ∙ y) ∙ (z ∙ w) ≡ x ∙ w
    canc x y z w p =
      trans (as x y (z ∙ w))
      (trans (cong (x ∙_) (sym (as y z w)))
      (trans (cong (λ q → x ∙ (q ∙ w)) p) (cong (x ∙_) (idl N w))))

    -- u ∙ ((v ∙ x) ∙ w) ≡ x ∙ w when u ∙ v ≡ e
    peel : ∀ u v x w → u ∙ v ≡ e N → u ∙ ((v ∙ x) ∙ w) ≡ x ∙ w
    peel u v x w p =
      trans (cong (u ∙_) (as v x w))
      (trans (sym (as u v (x ∙ w)))
      (trans (cong (_∙ (x ∙ w)) p) (idl N (x ∙ w))))

  inv-transport : Inv (Ey d) (Eα d) → Inv N E′
  inv-transport (a , l , r) = X , left , right
    where
    A′ = ap (φy ι) a
    AA′ : A ∙ A′ ≡ e N
    AA′ = trans (sym (ap· (φy ι) (Eα d) a)) (trans (cong (ap (φy ι)) l) (ape (φy ι)))
    A′A : A′ ∙ A ≡ e N
    A′A = trans (sym (ap· (φy ι) a (Eα d))) (trans (cong (ap (φy ι)) r) (ape (φy ι)))
    X = (cf ι ∙ A′) ∙ g′
    left : E′ ∙ X ≡ e N
    left = trans (cong (_∙ X) E′-eq)
           (trans (as (cg ι ∙ A) f′ X)
           (trans (cong ((cg ι ∙ A) ∙_) (peel f′ (cf ι) A′ g′ (snd (snd (cf-inv ι)))))
           (trans (canc (cg ι) A A′ g′ AA′) (fst (snd (cg-inv ι))))))
    right : X ∙ E′ ≡ e N
    right = trans (cong (X ∙_) E′-eq)
            (trans (as (cf ι ∙ A′) g′ ((cg ι ∙ A) ∙ f′))
            (trans (cong ((cf ι ∙ A′) ∙_) (peel g′ (cg ι) A f′ (snd (snd (cg-inv ι)))))
            (trans (canc (cf ι) A′ A f′ A′A) (fst (snd (cf-inv ι))))))

-- 1 has no inverse in ℕ under +
bad-new : ¬ Inv ℕ+ 1
bad-new (c , () , _)

-- no restriction is isomorphic to the bad datum
no-glue : ∀ M → ¬ DIso (R M) bad
no-glue M ι = bad-new (inv-transport ι (snd (restr-new M)))
