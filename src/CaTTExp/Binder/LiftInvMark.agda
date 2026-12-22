------------------------------------------------------------------------
-- (LIFT-inv) (spec §3.3, adopted 2026-12-22; notes/marks-soundness.md
-- §11): the lifting head of an inv cell is inv. This is
-- CaTTExp.Binder.LamInvMark with the body selector generalised from
-- "the last n tag entries" to "the n tag entries before the last s
-- entries", so that one judgment covers BREP's Λ on cells ((LAM-inv),
-- s = 0) and FULL's ⟨α⟩ ((FULL-inv), whose cell body α is followed in
-- the telescope by the generic point and the premise entries):
--
--   (MARK)     a variable has the marks of its entry;
--   (HEAD-inv) an occurrence bnd b y Δ ts is inv when inv? b y;
--   (LIFT-inv) an occurrence whose selector liftSel? b y Tel = (s , n),
--              n ≥ 1, is inv when the n tag entries before the last s
--              entries have inv terms, judged over Γ and the bound
--              telescope.
--
-- Proved here, for every signature, side condition, inv? and every
-- selector invariant under substitution of the telescope (`liftSel-sub`):
--   * the judgment contains HeadMark's                (head⊆lift)
--   * it is HeadMark's when no selector has n ≥ 1     (lift-free)
--   * MarkVar, MarkRen, MarkSub                       (markVar, markRen, markSub)
-- with the proofs of LamInvMark, extended by the skip.
-- The FULL and BREP instance with examples is
-- CaTTExp.Binder.LiftInvMarkExamples.
--
-- Not covered, as for LamInvMark: ps; the Gray mark rules (COH-inv,
-- OP-inv, …) and (FULL-mark) are not part of this binder-level
-- judgment, so a body inv only by those rules is not marked here.
-- SUB's ⟨β⟩ and DESC's fillers are not instantiated here.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Binder.Signature

module CaTTExp.Binder.LiftInvMark
  (𝕊 : Signature)
  (side : Signature.Ctx 𝕊 → Signature.Ty 𝕊 → Signature.Tm 𝕊 → Signature.Tm 𝕊 → Bool)
  (inv? : Signature.B 𝕊 → Nat → Bool)
  (liftSel? : Signature.B 𝕊 → Nat → Signature.Ctx 𝕊 → Nat × Nat)
  (liftSel-sub : ∀ b y Tel σ →
     liftSel? b y (Signature._[_]tel 𝕊 Tel σ) ≡ liftSel? b y Tel)
  where

open Signature 𝕊
open import CaTTExp.Binder.SyntaxLemmas K B using (T∧; ∧T; LC; lc-lookup)

open import CaTTExp.Binder.HeadMark 𝕊 side inv? using (headMark; isInv)

------------------------------------------------------------------------
-- Binder environments: for each enclosing telescope (innermost first),
-- the marks of its entries in order.

Env : Set
Env = List (List (List Mark))

nthMs : List (List Mark) → Nat → List Mark
nthMs []        _       = []
nthMs (ms ∷ _)  zero    = ms
nthMs (_ ∷ mss) (suc j) = nthMs mss j

bmarks : Env → Nat → Nat → List Mark
bmarks []        _       _ = []
bmarks (M ∷ _)   zero    j = nthMs M j
bmarks (_ ∷ E)   (suc d) j = bmarks E d j

telMarks : Ctx → List (List Mark)
telMarks ε             = []
telMarks (Δ ▸[ ms ] _) = telMarks Δ ++ (ms ∷ [])

telMarks-sub : ∀ Δ σ → telMarks (Δ [ σ ]tel) ≡ telMarks Δ
telMarks-sub ε             σ = refl
telMarks-sub (Δ ▸[ ms ] A) σ = cong (λ M → M ++ (ms ∷ [])) (telMarks-sub Δ σ)

------------------------------------------------------------------------
-- The judgment.

mutual
  markE : Env → Ctx → Mark → Tm → Bool
  markE E Γ m (var i)          = m ∈M marksAt Γ i
  markE E Γ m (bvar d j)       = m ∈M bmarks E d j
  markE E Γ m (coh _ _ _)      = false
  markE E Γ m (cst _)          = false
  markE E Γ m (bnd b y Tel ts) =
    (isInv m ∧ inv? b y) ∨ (isInv m ∧ lamOK (telMarks Tel ∷ E) Γ (liftSel? b y Tel) Tel)

  -- (LIFT-inv)'s premise: the occurrence is a lifting head (n ≥ 1
  -- bodies) and every body cell is inv.
  lamOK : Env → Ctx → Nat × Nat → Ctx → Bool
  lamOK E Γ (s , zero)    Tel = false
  lamOK E Γ (s , suc n)   Tel = skipInv E Γ s (suc n) Tel

  -- skip the last s entries, then the n bodies
  skipInv : Env → Ctx → Nat → Nat → Ctx → Bool
  skipInv E Γ zero    n Tel            = bodiesInv E Γ n Tel
  skipInv E Γ (suc s) n ε              = false
  skipInv E Γ (suc s) n (Tel ▸[ _ ] A) = skipInv E Γ s n Tel

  -- The last n entries are tag entries whose terms are inv.
  bodiesInv : Env → Ctx → Nat → Ctx → Bool
  bodiesInv E Γ zero    _               = true
  bodiesInv E Γ (suc n) ε               = false
  bodiesInv E Γ (suc n) (Tel ▸[ _ ] A)  = tagInv E Γ A ∧ bodiesInv E Γ n Tel

  tagInv : Env → Ctx → Ty → Bool
  tagInv E Γ ⋆           = false
  tagInv E Γ (arr _ t _) = markE E Γ minv t

-- The kernel's mark parameter.
liftMark : Ctx → Mark → Tm → Bool
liftMark Γ m t = markE [] Γ m t

------------------------------------------------------------------------
-- Relation to HeadMark.

-- headMark is CaTTExp.Binder.HeadMark's, imported above.

private
  T∨ʳ : ∀ a {b} → T b → T (a ∨ b)
  T∨ʳ true  _ = tt
  T∨ʳ false p = p

  T∨ˡ : ∀ {a} b → T a → T (a ∨ b)
  T∨ˡ {true} b _ = tt

  ∨f : ∀ {a} → T (a ∨ false) → T a
  ∨f {true}  _ = tt
  ∨f {false} ()

  ∨-elim : ∀ {a b} {C : Set} → T (a ∨ b) → (T a → C) → (T b → C) → C
  ∨-elim {true}  _ f _ = f tt
  ∨-elim {false} p _ g = g p

  ∧-false : ∀ a → (a ∧ false) ≡ false
  ∧-false true  = refl
  ∧-false false = refl

  ∨-false : ∀ a → (a ∨ false) ≡ a
  ∨-false true  = refl
  ∨-false false = refl

head⊆lift : ∀ Γ m t → T (headMark Γ m t) → T (liftMark Γ m t)
head⊆lift Γ m (var i)          p = ∨f p
head⊆lift Γ m (bnd b y Tel ts) p = T∨ˡ _ p
head⊆lift Γ m (bvar _ _)       ()
head⊆lift Γ m (coh _ _ _)      ()
head⊆lift Γ m (cst _)          ()

lift-free : (∀ b y Tel → snd (liftSel? b y Tel) ≡ 0) →
           ∀ Γ m t → liftMark Γ m t ≡ headMark Γ m t
lift-free none Γ m (var i)          = sym (∨-false (m ∈M marksAt Γ i))
lift-free none Γ m (bvar _ _)       = refl
lift-free none Γ m (coh _ _ _)      = refl
lift-free none Γ m (cst _)          = refl
lift-free none Γ m (bnd b y Tel ts) with liftSel? b y Tel | none b y Tel
... | (s , zero) | refl rewrite ∧-false (isInv m) = ∨-false (isInv m ∧ inv? b y)

------------------------------------------------------------------------
-- Stability. The kernel modules are instantiated at liftMark.

open import CaTTExp.Binder.TypingWith 𝕊 side liftMark
open import CaTTExp.Binder.Rename 𝕊 side liftMark
open import CaTTExp.Binder.Subst 𝕊 side liftMark
open import CaTTExp.Binder.Scoping 𝕊 side liftMark using (sub-lc)

private
  ∈-weak : ∀ n ns ms → T (all (λ m → m ∈M ns) ms) → T (all (λ m → m ∈M (n ∷ ns)) ms)
  ∈-weak n ns []       _ = tt
  ∈-weak n ns (m ∷ ms) p =
    let (a , b) = T∧ {m ∈M ns} p in ∧T (T∨ʳ (m ==M n) a) (∈-weak n ns ms b)

  ∈-self : ∀ ms → T (all (λ m → m ∈M ms) ms)
  ∈-self []       = tt
  ∈-self (m ∷ ms) with m ==M m | ==M-refl m
  ... | true | _ = ∈-weak m ms ms (∈-self ms)

  all-∈ : ∀ (p : Mark → Bool) ms m → T (all p ms) → T (m ∈M ms) → T (p m)
  all-∈ p (n ∷ ns) m q r with m ==M n in e
  ... | true  rewrite ==M-sound m n (subst T (sym e) tt) = fst (T∧ {p n} q)
  ... | false = all-∈ p ns m (snd (T∧ {p n} q)) r

  sub-len : ∀ {Δ σ Γ} → Δ ⊢sub σ ∶ Γ → lenₛ σ ≡ len Γ
  sub-len (⟨⟩-wf _)    = refl
  sub-len (,-wf s _ _) = cong suc (sub-len s)

  sub-marks : ∀ {Δ σ Γ i A} → Δ ⊢sub σ ∶ Γ → lookup Γ i ≡ just A →
              T (marksOK Δ (marksAt Γ i) (lookupₛ σ i))
  sub-marks {Γ = Γ ▸[ ms ] B} {i} (,-wf {σ} s _ o) eq with i ==ℕ len Γ in e
  ... | true  rewrite trans (==-transport i (sub-len s)) e = o
  ... | false rewrite trans (==-transport i (sub-len s)) e = sub-marks s eq

  -- A variable with a mark is in range.
  marked-lookup : ∀ Γ i m → T (m ∈M marksAt Γ i) → Σ Ty λ A → lookup Γ i ≡ just A
  marked-lookup ε             i m ()
  marked-lookup (Γ ▸[ ms ] A) i m p with i ==ℕ len Γ
  ... | true  = A , refl
  ... | false = marked-lookup Γ i m p

markVar : MarkVar
markVar {Γ} {i} _ _ = ∈-self (marksAt Γ i)

------------------------------------------------------------------------
-- Renaming.

module _ {Γ Γ′ ρ} (r : Γ′ ⊢ren ρ ∶ Γ) where
  mutual
    ren-markE : ∀ E m t → T (markE E Γ m t) → T (markE E Γ′ m (t [ ρ ]tm))
    ren-markE E m (var i) p with marked-lookup Γ i m p
    ... | A , eq with _⊢ren_∶_.look r i eq
    ... | j , ej , _ , mj rewrite ej | mj = p
    ren-markE E m (bvar d j)       p = p
    ren-markE E m (coh _ _ _)      ()
    ren-markE E m (cst _)          ()
    ren-markE E m (bnd b y Tel ts) p
      rewrite telMarks-sub Tel ρ | liftSel-sub b y Tel ρ =
      ∨-elim {isInv m ∧ inv? b y} p (T∨ˡ _)
        (λ q → let (a , c) = T∧ {isInv m} q in
               T∨ʳ (isInv m ∧ inv? b y)
                 (∧T a (ren-lamOK (telMarks Tel ∷ E) (liftSel? b y Tel) Tel c)))

    ren-lamOK : ∀ E n Tel → T (lamOK E Γ n Tel) → T (lamOK E Γ′ n (Tel [ ρ ]tel))
    ren-lamOK E (s , zero)  Tel ()
    ren-lamOK E (s , suc n) Tel p = ren-skip E s (suc n) Tel p

    ren-skip : ∀ E s n Tel → T (skipInv E Γ s n Tel) → T (skipInv E Γ′ s n (Tel [ ρ ]tel))
    ren-skip E zero    n Tel            p = ren-bodies E n Tel p
    ren-skip E (suc s) n ε              ()
    ren-skip E (suc s) n (Tel ▸[ _ ] A) p = ren-skip E s n Tel p

    ren-bodies : ∀ E n Tel → T (bodiesInv E Γ n Tel) → T (bodiesInv E Γ′ n (Tel [ ρ ]tel))
    ren-bodies E zero    Tel            _ = tt
    ren-bodies E (suc n) ε              ()
    ren-bodies E (suc n) (Tel ▸[ _ ] A) p =
      let (a , c) = T∧ {tagInv E Γ A} p in ∧T (ren-tag E A a) (ren-bodies E n Tel c)

    ren-tag : ∀ E A → T (tagInv E Γ A) → T (tagInv E Γ′ (A [ ρ ]ty))
    ren-tag E ⋆           ()
    ren-tag E (arr _ t _) p = ren-markE E minv t p

markRen : MarkRen
markRen {t = t} {m = m} r _ p = ren-markE r [] m t p

------------------------------------------------------------------------
-- Environment irrelevance for locally closed syntax: a term locally
-- closed at depth k reads only the first k telescopes of the
-- environment.

Agree : Nat → Env → Env → Set
Agree k E E′ = ∀ d j → T (d <ℕ k) → bmarks E d j ≡ bmarks E′ d j

agree-suc : ∀ {k E E′} M → Agree k E E′ → Agree (suc k) (M ∷ E) (M ∷ E′)
agree-suc M ag zero    j _ = refl
agree-suc M ag (suc d) j p = ag d j p

module _ {Γ : Ctx} where
  mutual
    irr : ∀ k E E′ → Agree k E E′ → ∀ m t → T (lcTm? k t) →
          markE E Γ m t ≡ markE E′ Γ m t
    irr k E E′ ag m (var i)          _ = refl
    irr k E E′ ag m (bvar d j)       p = cong (m ∈M_) (ag d j p)
    irr k E E′ ag m (coh _ _ _)      _ = refl
    irr k E E′ ag m (cst _)          _ = refl
    irr k E E′ ag m (bnd b y Tel ts) p =
      cong (λ x → (isInv m ∧ inv? b y) ∨ (isInv m ∧ x))
        (irr-lamOK (suc k) (telMarks Tel ∷ E) (telMarks Tel ∷ E′)
           (agree-suc (telMarks Tel) ag) (liftSel? b y Tel) Tel
           (fst (T∧ {lcTel? (suc k) Tel} p)))

    irr-lamOK : ∀ k E E′ → Agree k E E′ → ∀ n Tel → T (lcTel? k Tel) →
                lamOK E Γ n Tel ≡ lamOK E′ Γ n Tel
    irr-lamOK k E E′ ag (s , zero)  Tel _ = refl
    irr-lamOK k E E′ ag (s , suc n) Tel p = irr-skip k E E′ ag s (suc n) Tel p

    irr-skip : ∀ k E E′ → Agree k E E′ → ∀ s n Tel → T (lcTel? k Tel) →
               skipInv E Γ s n Tel ≡ skipInv E′ Γ s n Tel
    irr-skip k E E′ ag zero    n Tel            p = irr-bodies k E E′ ag n Tel p
    irr-skip k E E′ ag (suc s) n ε              _ = refl
    irr-skip k E E′ ag (suc s) n (Tel ▸[ _ ] A) p =
      irr-skip k E E′ ag s n Tel (fst (T∧ {lcTel? k Tel} p))

    irr-bodies : ∀ k E E′ → Agree k E E′ → ∀ n Tel → T (lcTel? k Tel) →
                 bodiesInv E Γ n Tel ≡ bodiesInv E′ Γ n Tel
    irr-bodies k E E′ ag zero    Tel            _ = refl
    irr-bodies k E E′ ag (suc n) ε              _ = refl
    irr-bodies k E E′ ag (suc n) (Tel ▸[ _ ] A) p =
      let (a , c) = T∧ {lcTel? k Tel} p in
      cong₂ _∧_ (irr-tag k E E′ ag A c) (irr-bodies k E E′ ag n Tel a)

    irr-tag : ∀ k E E′ → Agree k E E′ → ∀ A → T (lcTy? k A) →
              tagInv E Γ A ≡ tagInv E′ Γ A
    irr-tag k E E′ ag ⋆           _ = refl
    irr-tag k E E′ ag (arr A t u) p =
      irr k E E′ ag minv t (fst (T∧ {lcTm? k t} (snd (T∧ {lcTy? k A} p))))

agree-0 : ∀ E E′ → Agree 0 E E′
agree-0 E E′ d j ()

------------------------------------------------------------------------
-- Substitution.

module _ {Γ Δ σ} (s : Δ ⊢sub σ ∶ Γ) where
  private
    lc : LC σ
    lc = sub-lc s

  mutual
    sub-markE : ∀ E m t → T (markE E Γ m t) → T (markE E Δ m (t [ σ ]tm))
    sub-markE E m (var i) p with marked-lookup Γ i m p
    ... | A , eq =
      subst T (irr 0 [] E (agree-0 [] E) m (lookupₛ σ i) (lc-lookup σ i lc))
        (all-∈ (λ n → liftMark Δ n (lookupₛ σ i)) (marksAt Γ i) m (sub-marks s eq) p)
    sub-markE E m (bvar d j)       p = p
    sub-markE E m (coh _ _ _)      ()
    sub-markE E m (cst _)          ()
    sub-markE E m (bnd b y Tel ts) p
      rewrite telMarks-sub Tel σ | liftSel-sub b y Tel σ =
      ∨-elim {isInv m ∧ inv? b y} p (T∨ˡ _)
        (λ q → let (a , c) = T∧ {isInv m} q in
               T∨ʳ (isInv m ∧ inv? b y)
                 (∧T a (sub-lamOK (telMarks Tel ∷ E) (liftSel? b y Tel) Tel c)))

    sub-lamOK : ∀ E n Tel → T (lamOK E Γ n Tel) → T (lamOK E Δ n (Tel [ σ ]tel))
    sub-lamOK E (s , zero)  Tel ()
    sub-lamOK E (s , suc n) Tel p = sub-skip E s (suc n) Tel p

    sub-skip : ∀ E s n Tel → T (skipInv E Γ s n Tel) → T (skipInv E Δ s n (Tel [ σ ]tel))
    sub-skip E zero    n Tel            p = sub-bodies E n Tel p
    sub-skip E (suc s) n ε              ()
    sub-skip E (suc s) n (Tel ▸[ _ ] A) p = sub-skip E s n Tel p

    sub-bodies : ∀ E n Tel → T (bodiesInv E Γ n Tel) → T (bodiesInv E Δ n (Tel [ σ ]tel))
    sub-bodies E zero    Tel            _ = tt
    sub-bodies E (suc n) ε              ()
    sub-bodies E (suc n) (Tel ▸[ _ ] A) p =
      let (a , c) = T∧ {tagInv E Γ A} p in ∧T (sub-tag E A a) (sub-bodies E n Tel c)

    sub-tag : ∀ E A → T (tagInv E Γ A) → T (tagInv E Δ (A [ σ ]ty))
    sub-tag E ⋆           ()
    sub-tag E (arr _ t _) p = sub-markE E minv t p

markSub : MarkSub
markSub {t = t} {m = m} s _ p = sub-markE s [] m t p
