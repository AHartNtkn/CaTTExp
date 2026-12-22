------------------------------------------------------------------------
-- Theorem A in dimension 2 (ledger C1d, piece A3, the assembly).
--
-- Let Γ ⊢ctx satisfy the hypothesis of Theorem A (TwoPathCtx.Key2Ctx)
-- and have no 3-variables. Then two parallel 2-cells u, v : p ⇒ q over
-- a → b with the same strict top chain are connected by 3-cells both
-- ways (`thmA`).
--
-- Proof. Sequentialize both (RCProc.Seq): u ⇄ nf S_u, v ⇄ nf S_v for
-- generated spines. Their generators give 2-paths P_u, P_v (`wgs`)
-- that chain from path p to path q (`chainOf`: a low cell keeps the
-- path of its boundary, `low-path`, since its strict top chain is
-- empty; a generator's boundaries have the paths of Eg.eg-pc∓). Their
-- bags are the strict top chains of u and v (RCProc.StrictGen), so
-- they agree, and TwoPath.exchange-complete makes P_u ~ P_v. Then
-- ExchangeSeq.seqE connects term P_u and term P_v. Finally nf S_u is
-- connected to κ ∗ term P_u ∗ κ by Spine.same (equal marks, `spOf`),
-- and the same on the v side. With no generators, both are low and
-- `cancelE` connects them.
------------------------------------------------------------------------
module CaTTExp.RCProc.ThmA where

open import CaTTExp.Prelude
open import CaTTExp.Pure
open import CaTTExp.PureMetatheory using (closed)
open import CaTTExp.Derived using (tm-ty; subst₂)
open import CaTTExp.GraphFillerTotal using (path; ∣_∣; Walk; nil; cons; walk; fill₁; total)
open import CaTTExp.GraphFillerTotal.Chains using (z≤n; s≤s; ≤-refl)
open import CaTTExp.Strict.Bag
open import CaTTExp.Strict.Cell
open import CaTTExp.Strict.Interp ∅ (λ ()) using (⟦_⟧; η; Bd)
import CaTTExp.Strict.Sound ∅ closed (λ ()) as Snd
open import CaTTExp.RCProc.StrictFree using (module Cx)
open import CaTTExp.RCProc.StrictGen using (gensOf; xsOf; seq-top; topT-low)
open import CaTTExp.RCProc.StrictTop using (top-eq)
open import CaTTExp.RCProc.StrictPath using (top-path)
open import CaTTExp.RCProc.TwoPath
open import CaTTExp.RCProc.TwoPathCtx
open import CaTTExp.RCProc.TwoPathTerm using (module Term)
open import CaTTExp.RCProc.ExchangeSeq using (module Seq)
open import CaTTExp.RCProc.Key2Bd using (key2-bdok)
open import CaTTExp.RCProc.Path1 using (B; B-wf)
open import CaTTExp.RCProc.Eg using (vcomp; module EgTm; eg-κ₁-wf; eg-H-wf; eg-κ₂-wf; eg-pc⁻; eg-pc⁺; path-B)
open import CaTTExp.RCProc.NestSub using (cmC; cpC)
import CaTTExp.RCProc.Whisker as W
open import CaTTExp.RCProc.Glue3 using (LowT; low-coh; graph-chain)
open import CaTTExp.RCProc.Glue3Eqv using (Eqv; _⊙_; symE; congRE; congLE; cancelE; reflE; vc-wf)
open import CaTTExp.RCProc.Spine
open import CaTTExp.RCProc.WSpine using (Gen; Gens; θg-colSub)
open import CaTTExp.RCProc.WTerm using (SpOf)
open import CaTTExp.RCProc.Seq using (sequentialize; size)
open import CaTTExp.RCProc.Walk using (θg)

------------------------------------------------------------------------
-- A 2-cell with empty strict top chain has boundaries with equal
-- top chains.

module _ {Γ} (wΓ : Γ ⊢ctx) where
  open Cx Γ

  private
    cellE : ∀ n X {B u v ρ} → Cells.IsCell ∂G Bas (suc n) X → Bd X (arr B u v) ρ → top X ≈ [] →
            top (⟦ u ⟧ ρ) ≈ top (⟦ v ⟧ ρ)
    cellE n (step S U c) {u = u} {v} {ρ} (_ , _ , _ , ce , _) (bS , bU) e =
      ≈-trans (≈-sym (≈w-top S (⟦ u ⟧ ρ) bS))
     (≈-trans (≈-sym (++-cong (cm-cong (∂G true) c [] e) (≈-refl {top S})))
     (≈-trans ce
     (≈-trans (++-cong (cm-cong (∂G false) c [] e) (≈-refl {top U}))
              (≈w-top U (⟦ v ⟧ ρ) bU))))

  empty-top : ∀ {L B m m′} → Γ ⊢tm L ∶ arr B m m′ → top (⟦ L ⟧ (η Γ)) ≈ [] →
              top (⟦ m ⟧ (η Γ)) ≈ top (⟦ m′ ⟧ (η Γ))
  empty-top {L} {B} d e = cellE (dim B) (⟦ L ⟧ (η Γ)) (fst sd) (snd sd) e
    where sd = Snd.sound ∂G Bas model d (η-valid wΓ)

------------------------------------------------------------------------
-- The theorem.

module _ {Γ} (wΓ : Γ ⊢ctx) (K : Key2Ctx Γ) (no : Cx.NoDim3 Γ) where
  open Key2Ctx K
  open TwoPaths comp2 using (WG; wg; Chain; nil; cons; bagG; Path1; _~_; src1; tgt1)
  open TwoPaths.Theorem comp2 order using (exchange-complete; path-unique)
  open Term Γ key p⁻ p⁺ using (egW; term)

  private
    ok = key2-bdok wΓ K

    toPath1 : ∀ {x p y} → Walk Γ x p y → Path1 x p y
    toPath1 nil = nil
    toPath1 (cons {x = x} {z = z} {e = e} le w) =
      cons (x , z , le) (src₀-ok Γ e le) (subst (λ m → Path1 m _ _) (sym (tgt₀-ok Γ e le)) (toPath1 w))

    lkOf : ∀ {x B} → Γ ⊢tm var x ∶ B → lookup Γ x ≡ just B
    lkOf (var-wf _ l) = l

  -- A low 2-cell keeps the path of its boundary.
  low-path : ∀ {L a b m m′} → Γ ⊢tm L ∶ arr (arr ⋆ (var a) (var b)) m m′ → LowT Γ L → path m ≡ path m′
  low-path {L} {a} {b} {m} {m′} dL lL with tm-ty dL
  ... | arr-wf dm dm′ =
    path-unique (toPath1 (walk m dm refl)) (toPath1 (walk m′ dm′ refl))
      (tups-≋ (path m) (path m′)
        (≈-trans (≈-sym (top-path dm refl))
          (≈-trans (empty-top wΓ dL (≡→≈ (trans (top-eq dL) (topT-low dL lL (s≤s (s≤s z≤n))))))
                   (top-path dm′ refl))))

  ----------------------------------------------------------------------
  -- The 2-path of a generated spine.

  module _ {a b : Nat} where
    wgOf : Gen Γ a b → WG
    wgOf g = wg (Gen.lp g) (Gen.x g) (Gen.rp g)

    wgs : List (Gen Γ a b) → List WG
    wgs []       = []
    wgs (g ∷ gs) = wgOf g ∷ wgs gs

    bag-wgs : ∀ L → bagG (wgs L) ≡ xsOf L
    bag-wgs []      = refl
    bag-wgs (g ∷ L) = cong (Gen.x g ∷_) (bag-wgs L)

    module G (g : Gen Γ a b) where
      open Gen g public
      lk : lookup Γ x ≡ just (arr (arr ⋆ (var v) (var w)) s t)
      lk = lkOf dx
      ps′ : path s ≡ p⁻ x
      ps′ = fst (ok x lk)
      pt′ : path t ≡ p⁺ x
      pt′ = fst (snd (ok x lk))
      e′ : θg Γ a lp w s t x rp ≡ θ
      e′ = θg-colSub Γ a lp w s t x rp

      open EgTm Γ a lp w s t x rp b (p⁻ x) (p⁺ x) public using (Bs; Bt; κ₁; κ₂; Hθ; c⁻θ; c⁺θ)

      dκ₁ = eg-κ₁-wf da wl dx wr ps′ pt′
      dH  = eg-H-wf  da wl dx wr ps′ pt′
      dκ₂ = eg-κ₂-wf da wl dx wr ps′ pt′

      bd⁻-path : path bd⁻ ≡ src1 (wgOf g)
      bd⁻-path = trans (cong (λ θ′ → path (cmC m n [ θ′ ]tm)) (sym e′)) (eg-pc⁻ da wl dx wr ps′ pt′)

      bd⁺-path : path bd⁺ ≡ tgt1 (wgOf g)
      bd⁺-path = trans (cong (λ θ′ → path (cpC m n [ θ′ ]tm)) (sym e′)) (eg-pc⁺ da wl dx wr ps′ pt′)

      Gx : Comp2.G comp2 x
      Gx = v , w , s , t , lk

      -- The generator as a spine with chain-filler ends.
      egSp : Spine {Γ} {var a} {var b} Bs Bt
      egSp = step κ₁ dκ₁ (low-coh dκ₁ (graph-chain ∣ path Bs ∣)) Hθ dH
                  (end κ₂ dκ₂ (low-coh dκ₂ (graph-chain ∣ path c⁺θ ∣)))

      egW-eq : egW a b (wgOf g) ≡ nf egSp
      egW-eq rewrite lk = refl

      trip : Tm × Tm × Tm
      trip = c⁻θ , Hθ , c⁺θ

    trips : List (Gen Γ a b) → List (Tm × Tm × Tm)
    trips []       = []
    trips (g ∷ gs) = G.trip g ∷ trips gs

    -- The chain of the 2-path of a generated spine.
    chainOf : ∀ {p q} (S : Spine {Γ} {var a} {var b} p q) (gs : Gens S) → Chain (path p) (wgs (gensOf S gs)) (path q)
    chainOf (end L dL lL) _ = subst (λ X → Chain _ [] X) (low-path dL lL) nil
    chainOf (step L dL lL h dh S) ((g , e₁ , e₂ , e₃) , gs) =
      cons (G.Gx g) (sym (trans (low-path dL lL) (trans (cong path e₁) (G.bd⁻-path g))))
           (subst (λ X → Chain X (wgs (gensOf S gs)) _) (trans (cong path e₃) (G.bd⁺-path g)) (chainOf S gs))

    marks-gens : ∀ {p q} (S : Spine {Γ} {var a} {var b} p q) (gs : Gens S) → marks S ≡ trips (gensOf S gs)
    marks-gens (end _ _ _) _ = refl
    marks-gens (step L dL lL h dh S) ((g , e₁ , e₂ , e₃) , gs) =
      cong₂ _∷_ (cong₂ _,_ (trans e₁ (cong (cmC (Gen.m g) (Gen.n g) [_]tm) (sym (G.e′ g))))
                           (cong₂ _,_ (trans e₂ (cong (W.Col.H (Gen.m g) (Gen.n g)) (sym (G.e′ g))))
                                      (trans e₃ (cong (cpC (Gen.m g) (Gen.n g) [_]tm) (sym (G.e′ g))))))
                (marks-gens S gs)

    ------------------------------------------------------------------
    -- The spine of a nonempty 2-path of generators, and its term.

    private
      A₂ : Ty
      A₂ = arr ⋆ (var a) (var b)

    spOf : ∀ {S T} g L → Chain S (wgs (g ∷ L)) T → Spine {Γ} {var a} {var b} (B Γ a S) (B Γ a T)
    spOf g []       (cons _ refl nil) = G.egSp g
    spOf g (g′ ∷ L) (cons _ refl ch)  = app (G.egSp g) (spOf g′ L ch)

    marks-spOf : ∀ {S T} g L (ch : Chain S (wgs (g ∷ L)) T) → marks (spOf g L ch) ≡ trips (g ∷ L)
    marks-spOf g []       (cons _ refl nil) = refl
    marks-spOf g (g′ ∷ L) (cons _ refl ch)  =
      trans (app-marks (G.egSp g) (spOf g′ L ch)) (cong (G.trip g ∷_) (marks-spOf g′ L ch))

    module _ (da : Γ ⊢tm var a ∶ ⋆) where
      open Term Γ key p⁻ p⁺ using (tgtL-ok)

      nf-term : ∀ {S T} g L (ch : Chain S (wgs (g ∷ L)) T) →
                Eqv Γ (arr A₂ (B Γ a S) (B Γ a T)) (term a b (wgs (g ∷ L))) (nf (spOf g L ch))
      nf-term g [] (cons _ refl nil) =
        subst (λ X → Eqv Γ (arr A₂ (G.Bs g) (G.Bt g)) X (nf (G.egSp g))) (sym (G.egW-eq g)) (reflE (nf-wf (G.egSp g)))
      nf-term {S} {T} g (g′ ∷ L) (cons _ refl ch) =
        subst (λ X → Eqv Γ (arr A₂ (B Γ a S) (B Γ a T))
                         (vcomp A₂ (B Γ a S) (B Γ a (tgt1 (wgOf g))) (B Γ a X) (egW a b (wgOf g)) (term a b (wgs (g′ ∷ L))))
                         (nf (spOf g (g′ ∷ L) (cons (G.Gx g) refl ch))))
              (sym (tgtL-ok ok {a} {b} da ch))
              (subst (λ X → Eqv Γ (arr A₂ (B Γ a S) (B Γ a T))
                               (vcomp A₂ (B Γ a S) (B Γ a (tgt1 (wgOf g))) (B Γ a T) X (term a b (wgs (g′ ∷ L))))
                               (nf (app (G.egSp g) (spOf g′ L ch))))
                     (sym (G.egW-eq g))
                     (congRE (nf-wf (G.egSp g)) (nf-term g′ L ch) ⊙ app-nf (G.egSp g) (spOf g′ L ch)))

      ----------------------------------------------------------------
      -- Wrapped by chain fillers, against a generated spine.

      module Wrap {p q} (dp : Γ ⊢tm p ∶ A₂) (dq : Γ ⊢tm q ∶ A₂) where
        κp κq : Tm
        κp = fill₁ Γ p (B Γ a (path p)) A₂
        κq = fill₁ Γ (B Γ a (path q)) q A₂

        dκp : Γ ⊢tm κp ∶ arr A₂ p (B Γ a (path p))
        dκp = total dp (B-wf da (walk p dp refl)) (sym (path-B Γ a (path p)))
        dκq : Γ ⊢tm κq ∶ arr A₂ (B Γ a (path q)) q
        dκq = total (B-wf da (walk q dq refl)) dq (path-B Γ a (path q))

        Sκq : Spine {Γ} {var a} {var b} (B Γ a (path q)) q
        Sκq = end κq dκq (low-coh dκq (graph-chain ∣ path (B Γ a (path q)) ∣))

        wrap : Tm → Tm
        wrap X = vcomp A₂ p (B Γ a (path p)) q κp (vcomp A₂ (B Γ a (path p)) (B Γ a (path q)) q X κq)

        full : ∀ g L → Chain (path p) (wgs (g ∷ L)) (path q) → Spine {Γ} {var a} {var b} p q
        full g L ch = app (end κp dκp (low-coh dκp (graph-chain ∣ path p ∣))) (app (spOf g L ch) Sκq)

        -- A spine with the marks of g ∷ L is Eqv to the wrapped term.
        wrapE : ∀ (S : Spine {Γ} {var a} {var b} p q) g L (ch : Chain (path p) (wgs (g ∷ L)) (path q)) →
                marks S ≡ trips (g ∷ L) → Eqv Γ (arr A₂ p q) (nf S) (wrap (term a b (wgs (g ∷ L))))
        wrapE S g L ch mS =
          same S (full g L ch)
            (trans mS (sym (trans (app-marks (end κp dκp _) (app (spOf g L ch) Sκq))
                                  (trans (app-marks (spOf g L ch) Sκq) (trans (++-[]L _) (marks-spOf g L ch)))))) ⊙
          (symE (app-nf (end κp dκp (low-coh dκp (graph-chain ∣ path p ∣))) (app (spOf g L ch) Sκq)) ⊙
          (congRE dκp (symE (app-nf (spOf g L ch) Sκq)) ⊙
           congRE dκp (congLE dκq (symE (nf-term g L ch)))))

        wrap-cong : ∀ {X Y} → Eqv Γ (arr A₂ (B Γ a (path p)) (B Γ a (path q))) X Y → Eqv Γ (arr A₂ p q) (wrap X) (wrap Y)
        wrap-cong E = congRE dκp (congLE dκq E)

  ----------------------------------------------------------------------
  -- Theorem A.

  private
    cnt-hd : ∀ x L → cnt x (x ∷ L) ≡ suc (cnt x L)
    cnt-hd x L rewrite ==-refl≡ x = refl

    no-bag : ∀ x L → [] ≋ (x ∷ L) → ⊥
    no-bag x L e with trans (at≋ e x) (cnt-hd x L)
    ... | ()

    obj : ∀ {a b p q t} → Γ ⊢tm t ∶ arr (arr ⋆ (var a) (var b)) p q →
          (Γ ⊢tm var a ∶ ⋆) × (Γ ⊢tm p ∶ arr ⋆ (var a) (var b)) × (Γ ⊢tm q ∶ arr ⋆ (var a) (var b))
    obj d with tm-ty d
    ... | arr-wf dp dq with tm-ty dp
    ...   | arr-wf da _ = da , dp , dq

  thmA : ∀ {a b p q u v} → Γ ⊢tm u ∶ arr (arr ⋆ (var a) (var b)) p q → Γ ⊢tm v ∶ arr (arr ⋆ (var a) (var b)) p q →
         top (⟦ u ⟧ (η Γ)) ≈ top (⟦ v ⟧ (η Γ)) → Eqv Γ (arr (arr ⋆ (var a) (var b)) p q) u v
  thmA {a} {b} {p} {q} {u} {v} du dv e
    with sequentialize (size u) ≤-refl du refl refl refl | sequentialize (size v) ≤-refl dv refl refl refl
  ... | Su , gu , Eu | Sv , gv , Ev =
    Eu ⊙
    (core Su Sv (gensOf Su gu) (gensOf Sv gv) (chainOf Su gu) (chainOf Sv gv) (marks-gens Su gu) (marks-gens Sv gv)
          (≈-trans (≈-sym (seq-top wΓ no Su gu Eu)) (≈-trans e (seq-top wΓ no Sv gv Ev))) ⊙
     symE Ev)
    where
    da = fst (obj du)
    dp = fst (snd (obj du))
    dq = snd (snd (obj du))
    open Wrap da dp dq

    core : ∀ (Su Sv : Spine {Γ} {var a} {var b} p q) Lu Lv →
           Chain (path p) (wgs Lu) (path q) → Chain (path p) (wgs Lv) (path q) →
           marks Su ≡ trips Lu → marks Sv ≡ trips Lv → tups (xsOf Lu) ≈ tups (xsOf Lv) →
           Eqv Γ (arr (arr ⋆ (var a) (var b)) p q) (nf Su) (nf Sv)
    core (end L dL lL) (end L′ dL′ lL′) [] [] _ _ _ _ _ = cancelE dL dL′ lL lL′
    core (step _ _ _ _ _ _) _ [] _ _ _ () _ _
    core _ (step _ _ _ _ _ _) _ [] _ _ _ () _
    core _ _ [] (g ∷ L) _ _ _ _ bg = ⊥-elim (no-bag (Gen.x g) (xsOf L) (tups-≋ [] (xsOf (g ∷ L)) bg))
    core _ _ (g ∷ L) [] _ _ _ _ bg = ⊥-elim (no-bag (Gen.x g) (xsOf L) (≋-sym (tups-≋ (xsOf (g ∷ L)) [] bg)))
    core Su Sv (g ∷ L) (g′ ∷ L′) chu chv mu mv bg =
      wrapE Su g L chu mu ⊙
      (wrap-cong (Seq.seqE Γ key p⁻ p⁺ ok da xc chu (walk p dp refl)) ⊙
       symE (wrapE Sv g′ L′ chv mv))
      where
      bagE : bagG (wgs (g ∷ L)) ≋ bagG (wgs (g′ ∷ L′))
      bagE = subst₂ _≋_ (sym (bag-wgs (g ∷ L))) (sym (bag-wgs (g′ ∷ L′))) (tups-≋ _ _ bg)
      xc : wgs (g ∷ L) ~ wgs (g′ ∷ L′)
      xc = exchange-complete (wgs (g ∷ L)) (wgs (g′ ∷ L′)) (toPath1 (walk p dp refl)) chu chv bagE
