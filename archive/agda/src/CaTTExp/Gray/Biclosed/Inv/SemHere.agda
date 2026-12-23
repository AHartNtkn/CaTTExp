------------------------------------------------------------------------
-- Theorem S with inv read as strictly invertible (ledger C5b), generic
-- part: soundness of the coherence terms of a template instance,
--   here t gc φs ts  (the cell c = r⁻¹(b̂)) and
--   here t gε φs ts  (the identity on b̂, from r(c) to b̂),
-- where b̂ is the ball b with all its collars glued on (Inv/Sem.bhat),
-- following free-objects-proofs.md §5.4.
--
-- Compared with the flat SemHere.agda: b̂ is an element of the type
-- tyRU n of r-images of u-cells, by the soundness of gluing applied
-- level by level (chainMem, using the checker's own typing of the
-- collar chain, TemplatesTyped.glue-step); the faces of c are then
-- computed from those of b̂, and the invertibility of c, r(c) and ε
-- comes from CellStr.Inv-rinv / Inv-r and Inv/Facts.inv-degen.
------------------------------------------------------------------------
open import CaTTExp.Gray.Biclosed.Model
import CaTTExp.Gray.Biclosed.Inv.CellStr as CS

module CaTTExp.Gray.Biclosed.Inv.SemHere (𝔐 : Model) (𝒞 : CS.CellStr 𝔐) where

open import CaTTExp.Prelude
open import CaTTExp.Gray.Biclosed.Syntax
open import CaTTExp.Gray.Biclosed.Typing
open import CaTTExp.Gray.Biclosed.ListLemmas
open import Agda.Builtin.Nat using (_*_)
open Model 𝔐
open import CaTTExp.Gray.Biclosed.ModelFacts 𝔐
open import CaTTExp.Gray.Biclosed.RowSem 𝔐
open CS 𝔐
open CS.CellStr 𝒞
open import CaTTExp.Gray.Biclosed.Inv.Facts 𝔐 𝒞
open import CaTTExp.Gray.Biclosed.Inv.Sem 𝔐 𝒞
open import CaTTExp.Gray.Biclosed.Inv.SemComp 𝔐 𝒞
open import CaTTExp.Gray.Biclosed.Subst using (module Ops)
import CaTTExp.Gray.Biclosed.TemplatesTyped as TT
-- the parts of the flat proof that do not mention the interpretation
open import CaTTExp.Gray.Biclosed.SemHere 𝔐
  using (sM-H; sM-B; sT-rmap; rgap-sRow; rgap-bound; H-bound;
         dim-tyU; dim-tyB; dim-tyRU; base-tyU; base-tyB; base-tyRU; gap-tyU; gap-tyB; gap-tyRU;
         lookup-top; lookup-ball; sT-cterm; gpOK; RD; RO; rcell; rar; rdm; rgp; oval; oar; odm; ogp;
         slotSem; hiD-1; cell-gap; okT-bound; lookupAll2)

------------------------------------------------------------------------
-- Building and reading memberships of hom types up to equations

mkHom : ∀ {m g A MA s t c} k M → dim A ≡ k → baseM A ≡ M → CellAt (suc k) g M (val c) →
        ar c ≡ length (ins M) → dm c ≡ suc k → gp c ≡ g → gapIs g A → MA s → MA t →
        pc (val c) g (δ false k) ≈ val s → pc (val c) g (δ true k) ≈ val t →
        (m ≡ inv → Inv k g M (val c)) → HomMem m g A MA s t c
mkHom k M refl refl ce a d gq ga ms mt fs ft iv′ =
  record { cell = ce ; mAr = a ; mDm = d ; mGp = gq ; gapA = ga ; memS = ms ; memT = mt
         ; fS = fs ; fT = ft ; invt = iv′ }

cell′ : ∀ {m g A MA s t c} k M → dim A ≡ k → baseM A ≡ M → HomMem m g A MA s t c → CellAt (suc k) g M (val c)
cell′ k M refl refl h = cell h

fS′ : ∀ {m g A MA s t c} k → dim A ≡ k → HomMem m g A MA s t c → pc (val c) g (δ false k) ≈ val s
fS′ k refl h = fS h

fT′ : ∀ {m g A MA s t c} k → dim A ≡ k → HomMem m g A MA s t c → pc (val c) g (δ true k) ≈ val t
fT′ k refl h = fT h

invt′ : ∀ {m g A MA s t c} k M → dim A ≡ k → baseM A ≡ M → HomMem m g A MA s t c →
        m ≡ inv → Inv k g M (val c)
invt′ k M refl refl h = invt h

------------------------------------------------------------------------
-- Semantic facts about r and the template

module _ (ε : Nat → SC) where
  open Interp ε

  ⟦++⟧ : ∀ xs ys → ⟦ xs ++ ys ⟧s ≡ ⟦ xs ⟧s ++ ⟦ ys ⟧s
  ⟦++⟧ []       ys = refl
  ⟦++⟧ (x ∷ xs) ys = cong (⟦ x ⟧ ∷_) (⟦++⟧ xs ys)

  ⟦ids⟧ : ∀ L → ⟦ ids L ⟧s ≡ map idSC L
  ⟦ids⟧ []      = refl
  ⟦ids⟧ (A ∷ L) = cong (idSC A ∷_) (⟦ids⟧ L)

  ⟦slot⟧ : ∀ L y R → ⟦ ids L ++ y ∷ ids R ⟧s ≡ map idSC L ++ ⟦ y ⟧ ∷ map idSC R
  ⟦slot⟧ L y R = trans (⟦++⟧ (ids L) (y ∷ ids R)) (cong₂ (λ a b → a ++ ⟦ y ⟧ ∷ b) (⟦ids⟧ L) (⟦ids⟧ R))

  ⟦nthT⟧ : ∀ ts i → ⟦ nthT ts i ⟧ ≡ nthS ⟦ ts ⟧s i
  ⟦nthT⟧ []       i       = refl
  ⟦nthT⟧ (x ∷ xs) zero    = refl
  ⟦nthT⟧ (x ∷ xs) (suc i) = ⟦nthT⟧ xs i

  -- a substituted collar chain is interpreted as the semantic chain
  ⟦chain⟧ : ∀ φs ts t j y → ⟦ sT (instS φs ts) (chain t j y) ⟧ ≡ chainS ⟦ ts ⟧s j ⟦ sT (instS φs ts) y ⟧
  ⟦chain⟧ φs ts t zero    y = refl
  ⟦chain⟧ φs ts t (suc j) y =
    cong₃ glSC (⟦nthT⟧ ts (aM j)) (⟦chain⟧ φs ts t j y) (⟦nthT⟧ ts (aP j))
    where
    cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′} →
            a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
    cong₃ f refl refl refl = refl

  private
    toRO : ∀ {ρ k g x y} → (val y ≈ rS ρ g k (val x)) × (ar y ≡ length (ins (B ρ))) × (dm y ≡ k) ×
           gpOK k (rgap ρ g) y → RO ρ k g x y
    toRO (v , a , d , q) = record { oval = v ; oar = a ; odm = d ; ogp = q }

    slotRO : ∀ x u (L : List Fm) (c : Cor) (R : List Fm) → ⟦ u ⟧ ≡ corSC c →
             ⟦ comp x (ids L ++ u ∷ ids R) ⟧ ≡ compS ⟦ x ⟧ (map idSC L ++ corSC c ∷ map idSC R)
    slotRO x u L c R e = cong (compS _) (trans (⟦slot⟧ L u R) (cong (λ z → map idSC L ++ z ∷ map idSC R) e))

  hiD-2 : ∀ x A k → dm x ≡ k → hiD (x ∷ idSC A ∷ []) ≡ k
  hiD-2 (sc v a zero g)    A .zero    refl = refl
  hiD-2 (sc v a (suc k) g) A .(suc k) refl = refl

  hiG-2 : ∀ x A k → dm x ≡ suc k → hiG (x ∷ idSC A ∷ []) ≡ gp x
  hiG-2 (sc v a (suc k) g) A .k refl = refl

  hiG-1 : ∀ x k → dm x ≡ suc k → hiG (x ∷ []) ≡ gp x
  hiG-1 (sc v a (suc k) g) .k refl = refl

  rmapSem : ∀ ρ {k g} u → RD ρ k g ⟦ u ⟧ → RO ρ k g ⟦ u ⟧ ⟦ rmap ρ u ⟧
  rmapSem (pairR L U W R Z) {k} {g} u rd
    rewrite slotRO u (mP U W) L (cm U W) R refl =
    toRO (slotSem {L} {cm U W} {R} {Z} ⟦ u ⟧ (rcell rd) (rdm rd) (rgp rd))
  rmapSem (probeR L Δ Θ R Z) {k} {g} u rd
    rewrite slotRO u (pP Δ Θ) L (cp Δ Θ) R refl =
    toRO (slotSem {L} {cp Δ Θ} {R} {Z} ⟦ u ⟧ (rcell rd) (rdm rd) (rgp rd))
  rmapSem (unitR L R Z) {k} {g} u rd
    rewrite slotRO u pt L cpt R refl =
    toRO (slotSem {L} {cpt} {R} {Z} ⟦ u ⟧ (rcell rd) (rdm rd) (rgp rd))
  rmapSem (shapeR L Θ R Z) {k} {g} u rd
    rewrite slotRO u (iP Θ) L (cι Θ) R refl =
    toRO (slotSem {L} {cι Θ} {R} {Z} ⟦ u ⟧ (rcell rd) (rdm rd) (rgp rd))
  rmapSem (evLR Φ A C) {k} {g} u rd with rcell rd
  ... | cellAt pre post sp len tx = record
    { oval = unit-r {P = []} {Y = A} {Q = pre ++ dsrc k ++ post}
               (retype (T-pc {P = A ∷ []} {Y = A \\ C} {Q = []} (T-evL A C) tx)
                       (cong (λ l → (A ∷ l) ▸ C) (++-[] (pre ++ dsrc k ++ post))))
    ; oar  = cong suc (trans (+-zero (ar ⟦ u ⟧)) (rar rd))
    ; odm  = hiD-1 ⟦ u ⟧ k (rdm rd)
    ; ogp  = gp-ev k (rdm rd) (rgp rd)
    }
    where
    gp-ev : ∀ k → dm ⟦ u ⟧ ≡ k → gpOK k g ⟦ u ⟧ → gpOK k (suc g) (sc _ _ _ (hiG (idSC A ∷ ⟦ u ⟧ ∷ [])))
    gp-ev zero    d q = tt
    gp-ev (suc k) d q = cong suc (trans (hiG-1 ⟦ u ⟧ k d) q)
  rmapSem (evRR Φ A C) {k} {g} u rd = record
    { oval = pc-cong 0 (unit-r {P = (C // A) ∷ []} {Y = A} {Q = []} (T-evR A C)) ≈-refl
    ; oar  = trans (cong (ar ⟦ u ⟧ +_) refl) (trans (cong (_+ 1) (rar rd)) (sym (length-++ Φ (A ∷ []))))
    ; odm  = hiD-2 ⟦ u ⟧ A k (rdm rd)
    ; ogp  = gp-ev k (rdm rd) (rgp rd)
    }
    where
    gp-ev : ∀ k → dm ⟦ u ⟧ ≡ k → gpOK k g ⟦ u ⟧ → gpOK k g (sc _ _ _ (hiG (⟦ u ⟧ ∷ idSC A ∷ [])))
    gp-ev zero    d q = tt
    gp-ev (suc k) d q = trans (hiG-2 ⟦ u ⟧ A k d) q

  -- an element of a type, as a cell at a given gap
  MemCell : ∀ A {x} g → Mem A x → gapIs g A → T (leq g (length (ins (baseM A)))) →
            CellAt (dim A) g (baseM A) (val x)
  MemCell (op M) g (tx , _ , _) _ bd =
    cellAt (take g (ins M)) (drop g (ins M)) (take-drop g (ins M)) (length-take g (ins M) bd)
           (retype tx (cong (_▸ out M) (sym (take-drop g (ins M)))))
  MemCell (hom m g′ A s t) g mx refl bd = cell mx

  MemMeta : ∀ A {x} g → Mem A x → gapIs g A → (ar x ≡ length (ins (baseM A))) × (dm x ≡ dim A) × gpOK (dim A) g x
  MemMeta (op M) g (_ , a , d) _ = a , d , tt
  MemMeta (hom m g′ A s t) g mx refl = mAr mx , mDm mx , mGp mx

  toRD : ∀ ρ A {x} k g → Mem A x → gapIs g A → T (leq g (length (ins (H ρ)))) →
         dim A ≡ k → baseM A ≡ H ρ → RD ρ k g x
  toRD ρ A {x} .(dim A) g mx ga bd refl eb = record
    { rcell = subst (λ M → CellAt (dim A) g M (val x)) eb
                (MemCell A g mx ga (subst (λ M → T (leq g (length (ins M)))) (sym eb) bd))
    ; rar = trans (fst (MemMeta A g mx ga)) (cong (λ M → length (ins M)) eb)
    ; rdm = fst (snd (MemMeta A g mx ga)) ; rgp = snd (snd (MemMeta A g mx ga)) }

  ----------------------------------------------------------------------
  -- The coherence terms

  record Inst (t : Tmpl) (φs : List Fm) (ts : List Tm) : Set where
    field
      iok   : T (okT t)
      iφ    : length φs ≡ nObj t
      its   : length ts ≡ nCtx t
      iargs : All2 (λ x A → Mem (sY (instS φs ts) A) ⟦ x ⟧) ts (ctx t)
  open Inst public

  module Here (ρ : Row) (g : Nat) (md : Mode) (φs : List Fm) (ts : List Tm) where
    τ  = instS φs ts
    φ  = nthF φs
    ρ′ = sRow φ ρ
    g′ = rgap ρ g
    cs = ⟦ ts ⟧s

    tt′ : Nat → Tmpl
    tt′ n = tmpl ρ g md n

    eg′ : rgap ρ′ g ≡ g′
    eg′ = rgap-sRow φ ρ g

    eH : sM φ (H ρ) ≡ H ρ′
    eH = sM-H φ ρ
    eB : sM φ (B ρ) ≡ B ρ′
    eB = sM-B φ ρ

    module AtLevel (n : Nat) (I : Inst (tt′ n) φs ts) where
      t   = tt′ n
      bdH : T (leq g (length (ins (H ρ′))))
      bdH = H-bound φ ρ g (okT-bound ρ g md n (iok I))
      bdB : T (leq g′ (length (ins (B ρ′))))
      bdB = subst (λ h → T (leq h (length (ins (B ρ′))))) eg′ (rgap-bound ρ′ g bdH)

      entry : ∀ i {A} → lookup (ctx t) i ≡ just A → Mem (sY τ A) ⟦ nthT ts i ⟧
      entry i e = lookupAll2 (iargs I) i e

      -- the collar chain of the instance: chain j y has type mix j k
      -- (TemplatesTyped), level by level, by soundness of gluing
      chainMem : ∀ j e → n ≡ j + e → ∀ d y → Mem (sY τ (tyB t (j + d))) ⟦ sT τ y ⟧ →
                 Mem (sY τ (TT.Fixed.mix t j (j + d))) ⟦ sT τ (chain t j y) ⟧
      chainMem zero e _ d y my =
        subst (λ A → Mem (sY τ A) ⟦ sT τ y ⟧) (sym (TT.Fixed.mix0 t d)) my
      chainMem (suc i) e hn d y my =
        Glue.Out.mem
          (Glue.glueS ε am ap g′ (sY τ (tyRU t i)) (sT τ qm) (sT τ qp) (sT τ pm) (sT τ pp) ma mb
             (sY τ (TT.Fixed.mix t i (suc (i + d)))) ih
             (Ops.glueTy-sY τ (var (aM i)) (var (aP i)) g′ (tyRU t i) qm qp pm pp
                (TT.Fixed.mix t i (suc (i + d))) (TT.Fixed.mix t (suc i) (suc (i + d)))
                (TT.Fixed.glue-step t i d)))
        where
        am = nthT ts (aM i)
        ap = nthT ts (aP i)
        qm = chain t i (var (bM i))
        qp = chain t i (var (bP i))
        pm = rmap ρ (var (uM i))
        pp = rmap ρ (var (uP i))
        ma : Mem (sY τ (hom inv g′ (tyRU t i) (rmap ρ (var (uM i))) (chain t i (var (bM i))))) ⟦ nthT ts (aM i) ⟧
        ma = entry (aM i) (snd (TT.Fixed.availL t n (tyB t n ∷ []) i e hn 4))
        mb : Mem (sY τ (hom inv g′ (tyRU t i) (rmap ρ (var (uP i))) (chain t i (var (bP i))))) ⟦ nthT ts (aP i) ⟧
        mb = entry (aP i) (snd (TT.Fixed.availL t n (tyB t n ∷ []) i e hn 5))
        ih : Mem (sY τ (TT.Fixed.mix t i (suc (i + d)))) ⟦ sT τ (chain t i y) ⟧
        ih = subst (λ k → Mem (sY τ (TT.Fixed.mix t i k)) ⟦ sT τ (chain t i y) ⟧) (+-suc i d)
               (chainMem i (suc e) (trans hn (sym (+-suc i e))) (suc d) y
                  (subst (λ k → Mem (sY τ (tyB t k)) ⟦ sT τ y ⟧) (sym (+-suc i d)) my))

      -- the collared ball b̂, as an element of tyRU n
      eqT : ⟦ sT τ (chain t n (var (pos n 0))) ⟧ ≡ bhat t cs
      eqT = trans (⟦chain⟧ φs ts t n (var (pos n 0))) (cong (chainS cs n) (⟦nthT⟧ ts (pos n 0)))

      Mbh : Mem (sY τ (tyRU t n)) (bhat t cs)
      Mbh = Mem-≡ (sY τ (tyRU t n)) eqT
              (subst (λ A → Mem (sY τ A) ⟦ sT τ (chain t n (var (pos n 0))) ⟧)
                     (trans (cong (TT.Fixed.mix t n) (+-zero n)) (TT.Fixed.mix-low t n))
                     (chainMem n 0 (sym (+-zero n)) 0 (var (pos n 0))
                        (subst (λ k → Mem (sY τ (tyB t k)) ⟦ nthT ts (pos n 0) ⟧) (sym (+-zero n))
                               (entry (pos n 0) (lookup-ball τ t n)))))

      bh : V
      bh = val (bhat t cs)

      bhCell : CellAt n (rgap ρ′ g) (B ρ′) bh
      bhCell = cell-gap (sym eg′)
        (subst₂′ (λ k M → CellAt k g′ M bh) (dim-tyRU τ t n) (trans (base-tyRU τ t n) eB)
          (MemCell (sY τ (tyRU t n)) g′ Mbh (gap-tyRU τ t n)
             (subst (λ M → T (leq g′ (length (ins M)))) (sym (trans (base-tyRU τ t n) eB)) bdB)))

      cval : V
      cval = rinvS ρ′ g n bh

      cCell : CellAt n g (H ρ′) cval
      cCell = T-rinvS ρ′ bdH bhCell

      rr : rS ρ′ g n cval ≈ bh
      rr = rinv-r ρ′ bdH bhCell

      uRD : ∀ m {x} → Mem (sY τ (tyU t m)) x → RD ρ′ m g x
      uRD m mx = toRD ρ′ (sY τ (tyU t m)) m g mx (gap-tyU τ t m) bdH (dim-tyU τ t m) (trans (base-tyU τ t m) eH)

    module Top (m : Nat) (I : Inst (tt′ (suc m)) φs ts) where
      open AtLevel (suc m) I public
      top : ∀ o → lookup (ctx t) (o + m * 6) ≡ lookup (block t m ++ tyB t (suc m) ∷ []) o
      top o = lookup-top τ t m o (tyB t (suc m) ∷ [])
      Mu⁻ = entry (uM m) (top 0)
      Mu⁺ = entry (uP m) (top 1)

      rmapU : ∀ i → Mem (sY τ (tyU t m)) ⟦ nthT ts i ⟧ →
              val ⟦ sT τ (rmap ρ (var i)) ⟧ ≈ rS ρ′ g m (val ⟦ nthT ts i ⟧)
      rmapU i mu = ≈-trans (≡→≈ (cong (λ z → val ⟦ z ⟧) (sT-rmap τ ρ (var i))))
                           (oval (rmapSem ρ′ (nthT ts i) (uRD m mu)))

      -- b̂ is invertible when the template is
      ibh : md ≡ inv → Inv m (rgap ρ′ g) (B ρ′) bh
      ibh e = invConv refl (sym eg′) eB (invt′ m (sM φ (B ρ)) (dim-tyRU τ t m) (base-tyRU τ t m) Mbh e)

    -- c
    hereC : ∀ n → Inst (tt′ n) φs ts → Mem (sY τ (cgoal (tt′ n))) (hereS gc (tt′ n) φs cs)
    hereC zero I with cCell
      where open AtLevel zero I
    ... | cellAt pre post sp len ty =
      retype (retype ty (cong (_▸ out (H ρ′)) sp)) (cong (λ M → M) (sym (sM-H φ ρ))) ,
      cong (λ M → length (ins M)) (sym (sM-H φ ρ)) , refl
    hereC (suc m) I =
      mkHom m (sM φ (H ρ)) (dim-tyU τ t m) (base-tyU τ t m)
        (subst (λ M → CellAt (suc m) g M cval) (sym eH) cCell)
        (cong (λ M → length (ins M)) (sym eH)) refl refl (gap-tyU τ t m)
        Mu⁻ Mu⁺
        (face false (uM m) Mu⁻ (fS′ m (dim-tyRU τ t m) Mbh))
        (face true (uP m) Mu⁺ (fT′ m (dim-tyRU τ t m) Mbh))
        (λ e → invConv refl refl (sym eH) (Inv-rinv ρ′ bdH bhCell (ibh e)))
      where
      open Top m I
      -- the faces of c = r⁻¹(b̂) are r⁻¹ of those of b̂, which are r(u^α)
      face : ∀ α i → (mu : Mem (sY τ (tyU t m)) ⟦ nthT ts i ⟧) →
             pc bh g′ (δ α m) ≈ val ⟦ sT τ (rmap ρ (var i)) ⟧ →
             pc cval g (δ α m) ≈ val ⟦ nthT ts i ⟧
      face α i mu f =
        ≈-trans (rinv-face ρ′ α bdH bhCell)
        (≈-trans (rinv-cong ρ′ g m (≈-trans (≡→≈ (cong (λ h → pc bh h (δ α m)) eg′)) (≈-trans f (rmapU i mu))))
                 (rinv-l ρ′ (rcell (uRD m mu))))

    cS : Nat → SC
    cS n = hereS gc (tt′ n) φs cs

    R : Nat → SC
    R n = ⟦ rmap ρ′ (here (tt′ n) gc φs ts) ⟧

    rdC : ∀ n (I : Inst (tt′ n) φs ts) → RO ρ′ n g (cS n) (R n)
    rdC n I = rmapSem ρ′ (here (tt′ n) gc φs ts) (AtLevel.uRD n I n (hereC n I))

    -- r(c), in the type of the collars
    memRc : ∀ n (I : Inst (tt′ n) φs ts) → Mem (sY τ (tyRU (tt′ n) n)) (R n)
    memRc zero I with cell-≈ (≈-sym (oval (rdC zero I))) (T-rS ρ′ cCell)
      where open AtLevel zero I
    ... | cellAt pre post sp len ty =
      retype (retype ty (cong (_▸ out (B ρ′)) sp)) (sym eB) ,
      trans (oar (rdC zero I)) (cong (λ M → length (ins M)) (sym eB)) , odm (rdC zero I)
    memRc (suc m) I =
      mkHom m (sM φ (B ρ)) (dim-tyRU τ t m) (base-tyRU τ t m)
        (subst (λ M → CellAt (suc m) g′ M (val (R (suc m)))) (sym eB)
               (cell-gap eg′ (cell-≈ (≈-sym (oval rd)) (T-rS ρ′ cCell))))
        (trans (oar rd) (cong (λ M → length (ins M)) (sym eB))) (odm rd) (trans (ogp rd) eg′)
        (gap-tyRU τ t m) (memS Mbh) (memT Mbh)
        (face false {⟦ nthT ts (uM m) ⟧} (fS′ m (dim-tyU τ t m) Mc) (rmapU (uM m) Mu⁻))
        (face true {⟦ nthT ts (uP m) ⟧} (fT′ m (dim-tyU τ t m) Mc) (rmapU (uP m) Mu⁺))
        (λ e → invConv refl eg′ (sym eB)
                 (inv-≈ (≈-sym (oval rd))
                    (Inv-r ρ′ bdH cCell (invt′ m (H ρ′) (dim-tyU τ t m) (trans (base-tyU τ t m) eH) Mc e))))
      where
      open Top m I
      rd = rdC (suc m) I
      Mc = hereC (suc m) I
      face : ∀ α {y z} → pc cval g (δ α m) ≈ val y → z ≈ rS ρ′ g m (val y) →
             pc (val (R (suc m))) g′ (δ α m) ≈ z
      face α f q =
        ≈-trans (≡→≈ (cong (λ h → pc (val (R (suc m))) h (δ α m)) (sym eg′)))
        (≈-trans (pc-cong (rgap ρ′ g) (oval rd) ≈-refl)
        (≈-trans (r-face ρ′ α cCell)
        (≈-trans (rS-cong ρ′ g m f) (≈-sym q))))

    -- ε
    hereE : ∀ n → Inst (tt′ n) φs ts → Mem (sY τ (egoal (tt′ n))) (hereS gε (tt′ n) φs cs)
    hereE n I with bhCell
      where open AtLevel n I
    ... | cellAt pre post sp len ty =
      mkHom n (sM φ (B ρ)) (dim-tyRU τ t n) (base-tyRU τ t n)
        (subst (λ M → CellAt (suc n) g′ M dv) (sym eB)
               (cell-gap eg′ (cellAt pre post sp len (T-degen ty len))))
        (cong (λ M → length (ins M)) (sym eB)) refl eg′
        (gap-tyRU τ t n)
        (Mem-≡ (sY τ (tyRU t n)) (sym eqR) (memRc n I))
        (Mem-≡ (sY τ (tyRU t n)) (sym eqT) Mbh)
        (≈-trans (fd false) (≈-trans (≈-sym srcV) (≡→≈ (cong val (sym eqR)))))
        (≈-trans (fd true) (≡→≈ (cong val (sym eqT))))
        (λ _ → invConv refl eg′ (sym eB) (inv-degen (cellAt pre post sp len ty)))
      where
      open AtLevel n I
      dv = degen n (rgap ρ′ g) bh
      eqR : ⟦ sT τ (rmap ρ (cterm t)) ⟧ ≡ R n
      eqR = cong ⟦_⟧ (trans (sT-rmap τ ρ (cterm t)) (cong (rmap ρ′) (sT-cterm t φs ts (iφ I) (its I))))
      srcV : val (R n) ≈ bh
      srcV = ≈-trans (oval (rdC n I)) rr
      fd : ∀ α → pc dv g′ (δ α n) ≈ bh
      fd α = ≈-trans (≡→≈ (cong (λ h → pc dv h (δ α n)) (sym eg′))) (face-degen α ty len)
