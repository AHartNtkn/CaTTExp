------------------------------------------------------------------------
-- Strict unitality of whiskering in the free algebra of any
-- presentation containing SigP's sesquicategory structure in every
-- degree (CaTTExp.Uniform.FreeAll, `HasSesqui`), on any generators.
--
-- For a (k+1)-cell Q whose value is an identity, Q ≐ id_k c, with c
-- the k-dimensional target face of an n-cell X (resp. source face of
-- an n-cell C), n = j + k + 1:
--
--   unitR : wR k j X Q ≐ X        (X ▹ₖ Q: comp_{k+1} if j = 0, else
--                                   the right action right_{k+1,n})
--   unitL : wL k j Q C ≐ C        (Q ◃ₖ C: comp_{k+1} if j = 0, else
--                                   the left action left_{k+1,n})
--
-- Each is one congruence step for the operation (moving Q to the
-- identity on the face) followed by one schema of `sesqui n`: "right
-- unit"/"left unit" (j = 0) or "right/left identity acts trivially"
-- (j ≥ 1). The membership of these operations and schemas in
-- `sesquiOps n` / `sesqui n` is proved for symbolic n, k, j, so the
-- statements hold in every degree.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Join.Finite using (_∈L_; here; there)
open import Agda.Builtin.String using (String; primStringEquality)
import CaTTExp.Uniform.SigP as S
open import CaTTExp.Uniform.FreeAll

module CaTTExp.Uniform.FreeUnit (P : Pres) (hs : HasSesqui P) (GS : GenSet) where

open Free P GS

------------------------------------------------------------------------
-- Iterated faces of raw cells.

fs-cong : ∀ b e m {Y Y′} → Y ≐ Y′ → fs b e m Y ≐ fs b e m Y′
fs-cong true  zero    m p = p
fs-cong false zero    m p = p
fs-cong true  (suc e) m p = fs-cong true e (m ∸ 1) (≐-t p)
fs-cong false (suc e) m p = fs-cong false e (m ∸ 1) (≐-s p)

fs-typed : ∀ b e k {Y} → Typed Y → dimF Y ≡ e + k → Typed (fs b e (e + k) Y) × (dimF (fs b e (e + k) Y) ≡ k)
fs-typed b zero    k d e = d , e
fs-typed true  (suc e) k d p = fs-typed true e k (t-t d p) refl
fs-typed false (suc e) k d p = fs-typed false e k (t-s d p) refl

------------------------------------------------------------------------
-- Arithmetic.

private
  ==-refl : ∀ n → (n ==ℕ n) ≡ true
  ==-refl zero    = refl
  ==-refl (suc n) = ==-refl n

  +-suc : ∀ a b → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  -- (e + k) ∸ k = e
  +∸ : ∀ e k → (e + k) ∸ k ≡ e
  +∸ e zero    = +0 e
    where +0 : ∀ e → e + 0 ≡ e
          +0 zero    = refl
          +0 (suc e) = cong suc (+0 e)
  +∸ e (suc k) rewrite +-suc e k = +∸ e k

  -- (e + k) ∸ e = k
  +∸ˡ : ∀ e k → (e + k) ∸ e ≡ k
  +∸ˡ zero    k = refl
  +∸ˡ (suc e) k = +∸ˡ e k

  ∸1∸ : ∀ a e → (a ∸ 1) ∸ e ≡ a ∸ suc e
  ∸1∸ zero    e = zero∸ e
    where zero∸ : ∀ e → 0 ∸ e ≡ 0
          zero∸ zero    = refl
          zero∸ (suc e) = refl
  ∸1∸ (suc a) e = refl

  -- suc k is neither n nor above n when n = suc (suc j + k)
  ne-sk : ∀ j k → (suc (suc j + k) ==ℕ suc k) ≡ false
  ne-sk j zero    = refl
  ne-sk j (suc k) rewrite +-suc j k = ne-sk j k

  lt-sk : ∀ j k → (suc (suc j + k) <ℕ suc k) ≡ false
  lt-sk j zero    = refl
  lt-sk j (suc k) rewrite +-suc j k = lt-sk j k

  ne-sk′ : ∀ j k → (suc k ==ℕ suc (suc j + k)) ≡ false
  ne-sk′ j zero    = refl
  ne-sk′ j (suc k) rewrite +-suc j k = ne-sk′ j k

  lt-sk′ : ∀ j k → (suc k <ℕ suc (suc j + k)) ≡ true
  lt-sk′ j zero    = refl
  lt-sk′ j (suc k) rewrite +-suc j k = lt-sk′ j k

  k<sj+k : ∀ j k → T (k <ℕ suc j + k)
  k<sj+k j zero    = tt
  k<sj+k j (suc k) rewrite +-suc j k = k<sj+k j k

  k+1 : ∀ k → k + 1 ≡ suc k
  k+1 zero    = refl
  k+1 (suc k) = cong suc (k+1 k)

------------------------------------------------------------------------
-- SigP's faces, units and pastes on a schema variable.

dim-face : ∀ e b t → S.dim (S.iterS e (S.faceStep b) t) ≡ S.dim t ∸ e
dim-face zero    b t = refl
dim-face (suc e) true  t = trans (dim-face e true  (S.faceStep true t))  (∸1∸ (S.dim t) e)
dim-face (suc e) false t = trans (dim-face e false (S.faceStep false t)) (∸1∸ (S.dim t) e)

face-sub : ∀ σ e b t m → S.dim t ≡ m → sub σ (S.iterS e (S.faceStep b) t) ≡ fs b e m (sub σ t)
face-sub σ zero    b     t m e = refl
face-sub σ (suc e) true  t m p rewrite face-sub σ e true  (S.faceStep true t)  (m ∸ 1) (cong (_∸ 1) p) | p = refl
face-sub σ (suc e) false t m p rewrite face-sub σ e false (S.faceStep false t) (m ∸ 1) (cong (_∸ 1) p) | p = refl

-- the k-face of a variable of dimension e + k
face-v : ∀ e k b s → S.face k b (S.v (e + k) s) ≡ S.iterS e (S.faceStep b) (S.v (e + k) s)
face-v e k b s rewrite +∸ e k = refl

face-v-sub : ∀ σ e k b s → sub σ (S.face k b (S.v (e + k) s)) ≡ fs b e (e + k) (σ s)
face-v-sub σ e k b s rewrite face-v e k b s = face-sub σ e b (S.v (e + k) s) (e + k) refl

dim-face-v : ∀ e k b s → S.dim (S.face k b (S.v (e + k) s)) ≡ k
dim-face-v e k b s rewrite face-v e k b s = trans (dim-face e b (S.v (e + k) s)) (+∸ˡ e k)

paste-eq : ∀ x y n → S.dim x ≡ n → S.dim y ≡ n → S.paste x y ≡ S.comp n x y
paste-eq x y n ex ey rewrite ex | ey | ==-refl n = refl

paste-gt : ∀ x y p q → S.dim x ≡ p → S.dim y ≡ q → (p ==ℕ q) ≡ false → (p <ℕ q) ≡ false →
           S.paste x y ≡ S.rgt q p x y
paste-gt x y p q ex ey e1 e2 rewrite ex | ey | e1 | e2 = refl

paste-lt : ∀ x y p q → S.dim x ≡ p → S.dim y ≡ q → (p ==ℕ q) ≡ false → (p <ℕ q) ≡ true →
           S.paste x y ≡ S.lft p q x y
paste-lt x y p q ex ey e1 e2 rewrite ex | ey | e1 | e2 = refl

------------------------------------------------------------------------
-- Instantiations.

-- one schema variable, or two (named "x0" and "x1")
c1 : FTm → Sub
c1 X _ = X

c2 : FTm → FTm → Sub
c2 X Y s = if primStringEquality s "x0" then X else Y

------------------------------------------------------------------------
-- Memberships, in every degree.

private
  ops∈ : ∀ n {o} → o ∈L S.sesquiOps (suc n) → Pres.Op P o
  ops∈ = fst hs
  eqs∈ : ∀ n {e} → e ∈L S.sesqui (suc n) → Pres.Eq P e
  eqs∈ = snd hs

  sk∈ : ∀ j k → suc k ∈L S.upFrom (suc j + k) 1
  sk∈ j k = subst (_∈L S.upFrom (suc j + k) 1) (k+1 k) (∈-upFrom (suc j + k) 1 k (k<sj+k j k))

------------------------------------------------------------------------
-- Identities.

id-typed : ∀ {k c} → Typed c → dimF c ≡ k → Typed (idT k c)
id-typed {k} {c} d e = t-op {σ = c1 c} (ops∈ k (there (there here))) refl (λ { here → d , e }) (λ ())

id-src : ∀ {k c} → Typed c → dimF c ≡ k → sF (suc k) (idT k c) ≐ c
id-src {k} {c} d e = ≐-src {σ = c1 c} (ops∈ k (there (there here))) refl (λ { here → d , e }) (λ ())

id-tgt : ∀ {k c} → Typed c → dimF c ≡ k → tF (suc k) (idT k c) ≐ c
id-tgt {k} {c} d e = ≐-tgt {σ = c1 c} (ops∈ k (there (there here))) refl (λ { here → d , e }) (λ ())

id-cong : ∀ {k c c′} → Typed c → dimF c ≡ k → Typed c′ → dimF c′ ≡ k → c ≐ c′ → idT k c ≐ idT k c′
id-cong {k} {c} {c′} d e d′ e′ p =
  ≐-op {σ = c1 c} {τ = c1 c′} (ops∈ k (there (there here))) refl
       (λ { here → d , e }) (λ ()) (λ { here → d′ , e′ }) (λ ()) (λ { here → p })

------------------------------------------------------------------------
-- Right whiskering and its unit law.

private
  -- moving Q to id_k F inside wR, F the target face of X
  wR-cong : ∀ k j {X Q F} → Typed X → dimF X ≡ suc j + k → Typed Q → dimF Q ≡ suc k →
            F ≡ tface k j X → Q ≐ idT k F → wR k j X Q ≐ wR k j X (idT k F)
  wR-cong k zero {X} {Q} {F} dX eX dQ eQ refl p =
    ≐-op {σ = c2 X Q} {τ = c2 X (idT k F)} (ops∈ k (there (there (there here)))) refl
      (λ { here → dX , eX ; (there here) → dQ , eQ }) gσ
      (λ { here → dX , eX ; (there here) → dI , refl }) gτ
      (λ { here → ≐-refl dX ; (there here) → p })
    where
    dF = fs-typed true 1 k dX eX
    dI = id-typed (fst dF) (snd dF)
    gσ : GuardsOK (c2 X Q) (S.adjacent (S.v (suc k) "x0") (S.v (suc k) "x1") k ∷ [])
    gσ here rewrite face-v-sub (c2 X Q) 1 k true "x0" | face-v-sub (c2 X Q) 1 k false "x1" =
      ≐-trans (≐-sym (id-src (fst dF) (snd dF))) (≐-sym (≐-s p))
    gτ : GuardsOK (c2 X (idT k F)) (S.adjacent (S.v (suc k) "x0") (S.v (suc k) "x1") k ∷ [])
    gτ here rewrite face-v-sub (c2 X (idT k F)) 1 k true "x0" | face-v-sub (c2 X (idT k F)) 1 k false "x1" =
      ≐-sym (id-src (fst dF) (snd dF))
  wR-cong k (suc j) {X} {Q} {F} dX eX dQ eQ refl p =
    ≐-op {σ = c2 X Q} {τ = c2 X (idT k F)} op refl
      (λ { here → dX , eX ; (there here) → dQ , eQ }) gσ
      (λ { here → dX , eX ; (there here) → dI , refl }) gτ
      (λ { here → ≐-refl dX ; (there here) → p })
    where
    n = suc (suc j + k)
    op = ops∈ (suc j + k) (there (there (there (there
           (∈-concatMap⁺ (S.sesquiActOps n) (sk∈ j k) (there here))))))
    dF = fs-typed true (suc (suc j)) k dX eX
    dI = id-typed (fst dF) (snd dF)
    gσ : GuardsOK (c2 X Q) (S.adjacent (S.v n "x0") (S.v (suc k) "x1") k ∷ [])
    gσ here rewrite face-v-sub (c2 X Q) (suc (suc j)) k true "x0" | face-v-sub (c2 X Q) 1 k false "x1" =
      ≐-trans (≐-sym (id-src (fst dF) (snd dF))) (≐-sym (≐-s p))
    gτ : GuardsOK (c2 X (idT k F)) (S.adjacent (S.v n "x0") (S.v (suc k) "x1") k ∷ [])
    gτ here rewrite face-v-sub (c2 X (idT k F)) (suc (suc j)) k true "x0"
                  | face-v-sub (c2 X (idT k F)) 1 k false "x1" =
      ≐-sym (id-src (fst dF) (snd dF))

  -- the schema: X ▹ id on its target face is X
  wR-id : ∀ k j {X} → Typed X → dimF X ≡ suc j + k → wR k j X (idT k (tface k j X)) ≐ X
  wR-id k zero {X} dX eX =
    subst (_≐ X) lhs (≐-eq {σ = c1 X} (eqs∈ k (there (there here))) (λ { here → dX , eX }) (λ ()))
    where
    x = S.v (suc k) "x0"
    lhs : sub (c1 X) (S.paste x (S.unit (S.tgt x))) ≡ comp (suc k) X (idT k (tF (suc k) X))
    lhs rewrite face-v 1 k true "x0"
              | paste-eq x (S.unit (S.tF (suc k) x)) (suc k) refl refl = refl
  wR-id k (suc j) {X} dX eX =
    subst (_≐ X) lhs (≐-eq {σ = c1 X} sch (λ { here → dX , eX }) (λ ()))
    where
    n = suc (suc j + k)
    f = S.v n "f"
    sch = eqs∈ (suc j + k)
            (there (there (there (there (there
              (∈-concatMap⁺ (S.sesquiPerK n) (sk∈ j k)
                 (∈-++ʳ (S.sesquiSide n (suc k) true) (there (there here)))))))))
    F = S.face k true f
    lhs : sub (c1 X) (S.paste f (S.unit F)) ≡ rgt (suc k) n X (idT k (tface k (suc j) X))
    lhs rewrite paste-gt f (S.unit F) n (suc k) refl (cong suc (dim-face-v (suc (suc j)) k true "f"))
                          (ne-sk j k) (lt-sk j k)
              | dim-face-v (suc (suc j)) k true "f"
              | face-v-sub (c1 X) (suc (suc j)) k true "f" = refl

unitR : ∀ k j {X Q c} → Typed X → dimF X ≡ suc j + k → Typed Q → dimF Q ≡ suc k →
        Typed c → dimF c ≡ k → Q ≐ idT k c → c ≐ tface k j X → wR k j X Q ≐ X
unitR k j {X} {Q} {c} dX eX dQ eQ dc ec pQ pc =
  ≐-trans (wR-cong k j dX eX dQ eQ refl
             (≐-trans pQ (id-cong dc ec (fst dF) (snd dF) pc)))
          (wR-id k j dX eX)
  where dF = fs-typed true (suc j) k dX eX

------------------------------------------------------------------------
-- Left whiskering and its unit law.

private
  wL-cong : ∀ k j {C Q F} → Typed C → dimF C ≡ suc j + k → Typed Q → dimF Q ≡ suc k →
            F ≡ sface k j C → Q ≐ idT k F → wL k j Q C ≐ wL k j (idT k F) C
  wL-cong k zero {C} {Q} {F} dC eC dQ eQ refl p =
    ≐-op {σ = c2 Q C} {τ = c2 (idT k F) C} (ops∈ k (there (there (there here)))) refl
      (λ { here → dQ , eQ ; (there here) → dC , eC }) gσ
      (λ { here → dI , refl ; (there here) → dC , eC }) gτ
      (λ { here → p ; (there here) → ≐-refl dC })
    where
    dF = fs-typed false 1 k dC eC
    dI = id-typed (fst dF) (snd dF)
    gσ : GuardsOK (c2 Q C) (S.adjacent (S.v (suc k) "x0") (S.v (suc k) "x1") k ∷ [])
    gσ here rewrite face-v-sub (c2 Q C) 1 k true "x0" | face-v-sub (c2 Q C) 1 k false "x1" =
      ≐-trans (≐-t p) (id-tgt (fst dF) (snd dF))
    gτ : GuardsOK (c2 (idT k F) C) (S.adjacent (S.v (suc k) "x0") (S.v (suc k) "x1") k ∷ [])
    gτ here rewrite face-v-sub (c2 (idT k F) C) 1 k true "x0" | face-v-sub (c2 (idT k F) C) 1 k false "x1" =
      id-tgt (fst dF) (snd dF)
  wL-cong k (suc j) {C} {Q} {F} dC eC dQ eQ refl p =
    ≐-op {σ = c2 Q C} {τ = c2 (idT k F) C} op refl
      (λ { here → dQ , eQ ; (there here) → dC , eC }) gσ
      (λ { here → dI , refl ; (there here) → dC , eC }) gτ
      (λ { here → p ; (there here) → ≐-refl dC })
    where
    n = suc (suc j + k)
    op = ops∈ (suc j + k) (there (there (there (there
           (∈-concatMap⁺ (S.sesquiActOps n) (sk∈ j k) here)))))
    dF = fs-typed false (suc (suc j)) k dC eC
    dI = id-typed (fst dF) (snd dF)
    gσ : GuardsOK (c2 Q C) (S.adjacent (S.v (suc k) "x0") (S.v n "x1") k ∷ [])
    gσ here rewrite face-v-sub (c2 Q C) 1 k true "x0" | face-v-sub (c2 Q C) (suc (suc j)) k false "x1" =
      ≐-trans (≐-t p) (id-tgt (fst dF) (snd dF))
    gτ : GuardsOK (c2 (idT k F) C) (S.adjacent (S.v (suc k) "x0") (S.v n "x1") k ∷ [])
    gτ here rewrite face-v-sub (c2 (idT k F) C) 1 k true "x0"
                  | face-v-sub (c2 (idT k F) C) (suc (suc j)) k false "x1" =
      id-tgt (fst dF) (snd dF)

  wL-id : ∀ k j {C} → Typed C → dimF C ≡ suc j + k → wL k j (idT k (sface k j C)) C ≐ C
  wL-id k zero {C} dC eC =
    subst (_≐ C) lhs (≐-eq {σ = c1 C} (eqs∈ k (there here)) (λ { here → dC , eC }) (λ ()))
    where
    x = S.v (suc k) "x0"
    lhs : sub (c1 C) (S.paste (S.unit (S.src x)) x) ≡ comp (suc k) (idT k (sF (suc k) C)) C
    lhs rewrite face-v 1 k false "x0"
              | paste-eq (S.unit (S.sF (suc k) x)) x (suc k) refl refl = refl
  wL-id k (suc j) {C} dC eC =
    subst (_≐ C) lhs (≐-eq {σ = c1 C} sch (λ { here → dC , eC }) (λ ()))
    where
    n = suc (suc j + k)
    f = S.v n "f"
    sch = eqs∈ (suc j + k)
            (there (there (there (there (there
              (∈-concatMap⁺ (S.sesquiPerK n) (sk∈ j k) (there (there here))))))))
    F = S.face k false f
    lhs : sub (c1 C) (S.paste (S.unit F) f) ≡ lft (suc k) n (idT k (sface k (suc j) C)) C
    lhs rewrite paste-lt (S.unit F) f (suc k) n (cong suc (dim-face-v (suc (suc j)) k false "f")) refl
                          (ne-sk′ j k) (lt-sk′ j k)
              | dim-face-v (suc (suc j)) k false "f"
              | face-v-sub (c1 C) (suc (suc j)) k false "f" = refl

unitL : ∀ k j {C Q c} → Typed C → dimF C ≡ suc j + k → Typed Q → dimF Q ≡ suc k →
        Typed c → dimF c ≡ k → Q ≐ idT k c → c ≐ sface k j C → wL k j Q C ≐ C
unitL k j {C} {Q} {c} dC eC dQ eQ dc ec pQ pc =
  ≐-trans (wL-cong k j dC eC dQ eQ refl
             (≐-trans pQ (id-cong dc ec (fst dF) (snd dF) pc)))
          (wL-id k j dC eC)
  where dF = fs-typed false (suc j) k dC eC

------------------------------------------------------------------------
-- Typing, boundaries and congruence of the whiskers (used to check that
-- the whiskered composite has the boundary of a whisker head,
-- Surface.WhiskerFreeVals).

private
  compOp∈ : ∀ k → _
  compOp∈ k = ops∈ k {o = _} (there (there (there here)))

wR-typed : ∀ k j {X Q} → Typed X → dimF X ≡ suc j + k → Typed Q → dimF Q ≡ suc k →
           tface k j X ≐ sF (suc k) Q → Typed (wR k j X Q)
wR-typed k zero {X} {Q} dX eX dQ eQ g =
  t-op {σ = c2 X Q} (ops∈ k (there (there (there here)))) refl
    (λ { here → dX , eX ; (there here) → dQ , eQ }) gs′
  where
  gs′ : GuardsOK (c2 X Q) (S.adjacent (S.v (suc k) "x0") (S.v (suc k) "x1") k ∷ [])
  gs′ here rewrite face-v-sub (c2 X Q) 1 k true "x0" | face-v-sub (c2 X Q) 1 k false "x1" = g
wR-typed k (suc j) {X} {Q} dX eX dQ eQ g =
  t-op {σ = c2 X Q} (ops∈ (suc j + k) (there (there (there (there
         (∈-concatMap⁺ (S.sesquiActOps (suc (suc j + k))) (sk∈ j k) (there here))))))) refl
    (λ { here → dX , eX ; (there here) → dQ , eQ }) gs′
  where
  gs′ : GuardsOK (c2 X Q) (S.adjacent (S.v (suc (suc j + k)) "x0") (S.v (suc k) "x1") k ∷ [])
  gs′ here rewrite face-v-sub (c2 X Q) (suc (suc j)) k true "x0" | face-v-sub (c2 X Q) 1 k false "x1" = g

wL-typed : ∀ k j {Q C} → Typed C → dimF C ≡ suc j + k → Typed Q → dimF Q ≡ suc k →
           tF (suc k) Q ≐ sface k j C → Typed (wL k j Q C)
wL-typed k zero {Q} {C} dC eC dQ eQ g =
  t-op {σ = c2 Q C} (ops∈ k (there (there (there here)))) refl
    (λ { here → dQ , eQ ; (there here) → dC , eC }) gs′
  where
  gs′ : GuardsOK (c2 Q C) (S.adjacent (S.v (suc k) "x0") (S.v (suc k) "x1") k ∷ [])
  gs′ here rewrite face-v-sub (c2 Q C) 1 k true "x0" | face-v-sub (c2 Q C) 1 k false "x1" = g
wL-typed k (suc j) {Q} {C} dC eC dQ eQ g =
  t-op {σ = c2 Q C} (ops∈ (suc j + k) (there (there (there (there
         (∈-concatMap⁺ (S.sesquiActOps (suc (suc j + k))) (sk∈ j k) here)))))) refl
    (λ { here → dQ , eQ ; (there here) → dC , eC }) gs′
  where
  gs′ : GuardsOK (c2 Q C) (S.adjacent (S.v (suc k) "x0") (S.v (suc (suc j + k)) "x1") k ∷ [])
  gs′ here rewrite face-v-sub (c2 Q C) 1 k true "x0" | face-v-sub (c2 Q C) (suc (suc j)) k false "x1" = g

private
  bndR : ∀ X Q k j′ b →
         sub (c2 X Q) (S.paste (S.face (suc j′ + k) b (S.v (suc (suc j′ + k)) "x0")) (S.v (suc k) "x1"))
         ≡ wR k j′ (fstep b (suc (suc j′ + k)) X) Q
  bndR X Q k zero true
    rewrite face-v 1 (suc k) true "x0"
          | paste-eq (S.faceStep true (S.v (suc (suc k)) "x0")) (S.v (suc k) "x1") (suc k) refl refl = refl
  bndR X Q k zero false
    rewrite face-v 1 (suc k) false "x0"
          | paste-eq (S.faceStep false (S.v (suc (suc k)) "x0")) (S.v (suc k) "x1") (suc k) refl refl = refl
  bndR X Q k (suc j) true
    rewrite face-v 1 (suc (suc j) + k) true "x0"
          | paste-gt (S.faceStep true (S.v (suc (suc (suc j) + k)) "x0")) (S.v (suc k) "x1")
                     (suc (suc j + k)) (suc k) refl refl (ne-sk j k) (lt-sk j k) = refl
  bndR X Q k (suc j) false
    rewrite face-v 1 (suc (suc j) + k) false "x0"
          | paste-gt (S.faceStep false (S.v (suc (suc (suc j) + k)) "x0")) (S.v (suc k) "x1")
                     (suc (suc j + k)) (suc k) refl refl (ne-sk j k) (lt-sk j k) = refl

-- Boundaries: the faces of X ▹ Q are the whiskers of the faces of X
-- (j ≥ 1), resp. the outer faces (j = 0).
module _ (k j : Nat) {X Q : FTm} (dX : Typed X) (eX : dimF X ≡ suc j + k)
         (dQ : Typed Q) (eQ : dimF Q ≡ suc k) (g : tface k j X ≐ sF (suc k) Q) where
  private
    args : ArgsOK (c2 X Q) (S.v (suc j + k) "x0" ∷ S.v (suc k) "x1" ∷ [])
    args here         = dX , eX
    args (there here) = dQ , eQ

  wR-bd : (j ≡ 0 → (sF (suc k) (wR k j X Q) ≐ sF (suc k) X) × (tF (suc k) (wR k j X Q) ≐ tF (suc k) Q))
        × (∀ {j′} → j ≡ suc j′ →
             (sF (suc j + k) (wR k j X Q) ≐ wR k j′ (sF (suc j + k) X) Q) ×
             (tF (suc j + k) (wR k j X Q) ≐ wR k j′ (tF (suc j + k) X) Q))
  wR-bd = r0 j refl dX eX args g , rS j refl dX eX args g
    where
    r0 : ∀ j′ → j′ ≡ j → Typed X → dimF X ≡ suc j′ + k →
         ArgsOK (c2 X Q) (S.v (suc j′ + k) "x0" ∷ S.v (suc k) "x1" ∷ []) → tface k j′ X ≐ sF (suc k) Q →
         j′ ≡ 0 → (sF (suc k) (wR k j′ X Q) ≐ sF (suc k) X) × (tF (suc k) (wR k j′ X Q) ≐ tF (suc k) Q)
    r0 .zero _ dX eX ar g refl = src′ , tgt′
      where
      gs′ : GuardsOK (c2 X Q) (S.adjacent (S.v (suc k) "x0") (S.v (suc k) "x1") k ∷ [])
      gs′ here rewrite face-v-sub (c2 X Q) 1 k true "x0" | face-v-sub (c2 X Q) 1 k false "x1" = g
      o∈ = ops∈ k (there (there (there here)))
      src′ : sF (suc k) (comp (suc k) X Q) ≐ sF (suc k) X
      src′ = subst (sF (suc k) (comp (suc k) X Q) ≐_) (face-v-sub (c2 X Q) 1 k false "x0")
               (≐-src {σ = c2 X Q} o∈ refl ar gs′)
      tgt′ : tF (suc k) (comp (suc k) X Q) ≐ tF (suc k) Q
      tgt′ = subst (tF (suc k) (comp (suc k) X Q) ≐_) (face-v-sub (c2 X Q) 1 k true "x1")
               (≐-tgt {σ = c2 X Q} o∈ refl ar gs′)
    rS : ∀ j₀ → j₀ ≡ j → Typed X → dimF X ≡ suc j₀ + k →
         ArgsOK (c2 X Q) (S.v (suc j₀ + k) "x0" ∷ S.v (suc k) "x1" ∷ []) → tface k j₀ X ≐ sF (suc k) Q →
         ∀ {j′} → j₀ ≡ suc j′ →
         (sF (suc j₀ + k) (wR k j₀ X Q) ≐ wR k j′ (sF (suc j₀ + k) X) Q) ×
         (tF (suc j₀ + k) (wR k j₀ X Q) ≐ wR k j′ (tF (suc j₀ + k) X) Q)
    rS .(suc j′) _ dX eX ar g {j′} refl = src′ , tgt′
      where
      n = suc (suc j′ + k)
      o∈ = ops∈ (suc j′ + k) (there (there (there (there
             (∈-concatMap⁺ (S.sesquiActOps n) (sk∈ j′ k) (there here))))))
      gs′ : GuardsOK (c2 X Q) (S.adjacent (S.v n "x0") (S.v (suc k) "x1") k ∷ [])
      gs′ here rewrite face-v-sub (c2 X Q) (suc (suc j′)) k true "x0" | face-v-sub (c2 X Q) 1 k false "x1" = g
      bnd : ∀ b → sub (c2 X Q) (S.paste (S.face (suc j′ + k) b (S.v n "x0")) (S.v (suc k) "x1"))
                  ≡ wR k j′ (fstep b n X) Q
      bnd b = bndR X Q k j′ b
      src′ : sF n (rgt (suc k) n X Q) ≐ wR k j′ (sF n X) Q
      src′ = subst (sF n (rgt (suc k) n X Q) ≐_) (bnd false) (≐-src {σ = c2 X Q} o∈ refl ar gs′)
      tgt′ : tF n (rgt (suc k) n X Q) ≐ wR k j′ (tF n X) Q
      tgt′ = subst (tF n (rgt (suc k) n X Q) ≐_) (bnd true) (≐-tgt {σ = c2 X Q} o∈ refl ar gs′)

private
  bndL : ∀ Q C k j′ b →
         sub (c2 Q C) (S.paste (S.v (suc k) "x0") (S.face (suc j′ + k) b (S.v (suc (suc j′ + k)) "x1")))
         ≡ wL k j′ Q (fstep b (suc (suc j′ + k)) C)
  bndL Q C k zero true
    rewrite face-v 1 (suc k) true "x1"
          | paste-eq (S.v (suc k) "x0") (S.faceStep true (S.v (suc (suc k)) "x1")) (suc k) refl refl = refl
  bndL Q C k zero false
    rewrite face-v 1 (suc k) false "x1"
          | paste-eq (S.v (suc k) "x0") (S.faceStep false (S.v (suc (suc k)) "x1")) (suc k) refl refl = refl
  bndL Q C k (suc j) true
    rewrite face-v 1 (suc (suc j) + k) true "x1"
          | paste-lt (S.v (suc k) "x0") (S.faceStep true (S.v (suc (suc (suc j) + k)) "x1"))
                     (suc k) (suc (suc j + k)) refl refl (ne-sk′ j k) (lt-sk′ j k) = refl
  bndL Q C k (suc j) false
    rewrite face-v 1 (suc (suc j) + k) false "x1"
          | paste-lt (S.v (suc k) "x0") (S.faceStep false (S.v (suc (suc (suc j) + k)) "x1"))
                     (suc k) (suc (suc j + k)) refl refl (ne-sk′ j k) (lt-sk′ j k) = refl

module _ (k : Nat) {Q C : FTm} (dQ : Typed Q) (eQ : dimF Q ≡ suc k) where
  wL-bd0 : Typed C → dimF C ≡ suc k → tF (suc k) Q ≐ sF (suc k) C →
           (sF (suc k) (wL k 0 Q C) ≐ sF (suc k) Q) × (tF (suc k) (wL k 0 Q C) ≐ tF (suc k) C)
  wL-bd0 dC eC g = src′ , tgt′
    where
    ar : ArgsOK (c2 Q C) (S.v (suc k) "x0" ∷ S.v (suc k) "x1" ∷ [])
    ar here = dQ , eQ
    ar (there here) = dC , eC
    gs′ : GuardsOK (c2 Q C) (S.adjacent (S.v (suc k) "x0") (S.v (suc k) "x1") k ∷ [])
    gs′ here rewrite face-v-sub (c2 Q C) 1 k true "x0" | face-v-sub (c2 Q C) 1 k false "x1" = g
    o∈ = ops∈ k (there (there (there here)))
    src′ : sF (suc k) (comp (suc k) Q C) ≐ sF (suc k) Q
    src′ = subst (sF (suc k) (comp (suc k) Q C) ≐_) (face-v-sub (c2 Q C) 1 k false "x0")
             (≐-src {σ = c2 Q C} o∈ refl ar gs′)
    tgt′ : tF (suc k) (comp (suc k) Q C) ≐ tF (suc k) C
    tgt′ = subst (tF (suc k) (comp (suc k) Q C) ≐_) (face-v-sub (c2 Q C) 1 k true "x1")
             (≐-tgt {σ = c2 Q C} o∈ refl ar gs′)

  wL-bdS : ∀ j′ → let n = suc (suc j′ + k) in
           Typed C → dimF C ≡ n → tF (suc k) Q ≐ sface k (suc j′) C →
           (sF n (wL k (suc j′) Q C) ≐ wL k j′ Q (sF n C)) × (tF n (wL k (suc j′) Q C) ≐ wL k j′ Q (tF n C))
  wL-bdS j′ dC eC g = src′ , tgt′
    where
    n = suc (suc j′ + k)
    ar : ArgsOK (c2 Q C) (S.v (suc k) "x0" ∷ S.v n "x1" ∷ [])
    ar here = dQ , eQ
    ar (there here) = dC , eC
    o∈ = ops∈ (suc j′ + k) (there (there (there (there
           (∈-concatMap⁺ (S.sesquiActOps n) (sk∈ j′ k) here)))))
    gs′ : GuardsOK (c2 Q C) (S.adjacent (S.v (suc k) "x0") (S.v n "x1") k ∷ [])
    gs′ here rewrite face-v-sub (c2 Q C) 1 k true "x0" | face-v-sub (c2 Q C) (suc (suc j′)) k false "x1" = g
    src′ : sF n (lft (suc k) n Q C) ≐ wL k j′ Q (sF n C)
    src′ = subst (sF n (lft (suc k) n Q C) ≐_) (bndL Q C k j′ false) (≐-src {σ = c2 Q C} o∈ refl ar gs′)
    tgt′ : tF n (lft (suc k) n Q C) ≐ wL k j′ Q (tF n C)
    tgt′ = subst (tF n (lft (suc k) n Q C) ≐_) (bndL Q C k j′ true) (≐-tgt {σ = c2 Q C} o∈ refl ar gs′)

-- Congruence in the whiskered argument.
wR-congX : ∀ k j {X X′ Q} → Typed X → dimF X ≡ suc j + k → Typed X′ → dimF X′ ≡ suc j + k →
           Typed Q → dimF Q ≡ suc k →
           tface k j X ≐ sF (suc k) Q → tface k j X′ ≐ sF (suc k) Q → X ≐ X′ → wR k j X Q ≐ wR k j X′ Q
wR-congX k zero {X} {X′} {Q} dX eX dX′ eX′ dQ eQ g g′ p =
  ≐-op {σ = c2 X Q} {τ = c2 X′ Q} (ops∈ k (there (there (there here)))) refl
    (λ { here → dX , eX ; (there here) → dQ , eQ }) (gs X g)
    (λ { here → dX′ , eX′ ; (there here) → dQ , eQ }) (gs X′ g′)
    (λ { here → p ; (there here) → ≐-refl dQ })
  where
  gs : ∀ Y → tface k 0 Y ≐ sF (suc k) Q → GuardsOK (c2 Y Q) (S.adjacent (S.v (suc k) "x0") (S.v (suc k) "x1") k ∷ [])
  gs Y h here rewrite face-v-sub (c2 Y Q) 1 k true "x0" | face-v-sub (c2 Y Q) 1 k false "x1" = h
wR-congX k (suc j) {X} {X′} {Q} dX eX dX′ eX′ dQ eQ g g′ p =
  ≐-op {σ = c2 X Q} {τ = c2 X′ Q} o∈ refl
    (λ { here → dX , eX ; (there here) → dQ , eQ }) (gs X g)
    (λ { here → dX′ , eX′ ; (there here) → dQ , eQ }) (gs X′ g′)
    (λ { here → p ; (there here) → ≐-refl dQ })
  where
  n = suc (suc j + k)
  o∈ = ops∈ (suc j + k) (there (there (there (there
         (∈-concatMap⁺ (S.sesquiActOps n) (sk∈ j k) (there here))))))
  gs : ∀ Y → tface k (suc j) Y ≐ sF (suc k) Q → GuardsOK (c2 Y Q) (S.adjacent (S.v n "x0") (S.v (suc k) "x1") k ∷ [])
  gs Y h here rewrite face-v-sub (c2 Y Q) (suc (suc j)) k true "x0" | face-v-sub (c2 Y Q) 1 k false "x1" = h

wL-congC : ∀ k j {Q C C′} → Typed C → dimF C ≡ suc j + k → Typed C′ → dimF C′ ≡ suc j + k →
           Typed Q → dimF Q ≡ suc k →
           tF (suc k) Q ≐ sface k j C → tF (suc k) Q ≐ sface k j C′ → C ≐ C′ → wL k j Q C ≐ wL k j Q C′
wL-congC k zero {Q} {C} {C′} dC eC dC′ eC′ dQ eQ g g′ p =
  ≐-op {σ = c2 Q C} {τ = c2 Q C′} (ops∈ k (there (there (there here)))) refl
    (λ { here → dQ , eQ ; (there here) → dC , eC }) (gs C g)
    (λ { here → dQ , eQ ; (there here) → dC′ , eC′ }) (gs C′ g′)
    (λ { here → ≐-refl dQ ; (there here) → p })
  where
  gs : ∀ Y → tF (suc k) Q ≐ sface k 0 Y → GuardsOK (c2 Q Y) (S.adjacent (S.v (suc k) "x0") (S.v (suc k) "x1") k ∷ [])
  gs Y h here rewrite face-v-sub (c2 Q Y) 1 k true "x0" | face-v-sub (c2 Q Y) 1 k false "x1" = h
wL-congC k (suc j) {Q} {C} {C′} dC eC dC′ eC′ dQ eQ g g′ p =
  ≐-op {σ = c2 Q C} {τ = c2 Q C′} o∈ refl
    (λ { here → dQ , eQ ; (there here) → dC , eC }) (gs C g)
    (λ { here → dQ , eQ ; (there here) → dC′ , eC′ }) (gs C′ g′)
    (λ { here → ≐-refl dQ ; (there here) → p })
  where
  n = suc (suc j + k)
  o∈ = ops∈ (suc j + k) (there (there (there (there
         (∈-concatMap⁺ (S.sesquiActOps n) (sk∈ j k) here)))))
  gs : ∀ Y → tF (suc k) Q ≐ sface k (suc j) Y → GuardsOK (c2 Q Y) (S.adjacent (S.v (suc k) "x0") (S.v n "x1") k ∷ [])
  gs Y h here rewrite face-v-sub (c2 Q Y) 1 k true "x0" | face-v-sub (c2 Q Y) (suc (suc j)) k false "x1" = h
