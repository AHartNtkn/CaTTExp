------------------------------------------------------------------------
-- The strict algebra A of the semistrict-surface counterexample
-- (notes/conjectures/answered/semistrict-surface-conservativity-r4-2026-12-14.md,
--  Response 1, §§1–3; notes/surface-conservativity.md §5).
--
-- The answer proves that strict associators and unitors (the surface
-- equality ≈_{A,U}) are not conservative over the uniform kernel CaTT_V
-- (and CaTT_{V+R}).  This module checks the A/B-side computations of
-- that proof listed below; the theorem itself is the answer's.
-- The certificate is a raw model B built from a strict algebra A with
-- objects 0 < 1 < 2.  On the 1-cell 0 → 2:
--
--   2-cells  : triples (p, q₀, q₁) of naturals, vertical composite = sum;
--   3-cells  : u → v exists iff q₀+q₁ is preserved and q₁ does not
--              decrease, and is then unique (thin); write
--              d(F) = p(v) − p(u) ∈ ℤ and z(F) = q₁(v) − q₁(u) ∈ ℕ;
--   4-cells  : endomorphisms of a 3-cell F labelled by n ∈ ℕ,
--              with n = 0 when z(F) = 0;
--   5-cells  : identities only.
--
-- The inner degree-four square on 3-cells F, G composable along the
-- 1-cell gets the label  n(ι(F, G)) = |d(F)| · z(G).
--
-- What this module checks (all by proof, no postulates, --safe):
--
--   * the hom(0, 2) data of A: the record encoding of 3-cells is
--     equivalent to the answer's existence condition (`exists⇒`,
--     `exists⇐`) and 3-cells are thin (`thin`); identities, temporal and
--     spatial composites of 3-cells, and temporal composites and
--     temporal whiskerings of 4-cells are well defined (they respect
--     the existence condition and the guard n = 0 when z = 0).  The
--     sesquicategory laws and lower (cut-1) whiskering of 4-cells are
--     not stated;
--   * the inner square is a well-defined 4-cell: its two 3-faces
--     (F ▷ sG) ; (tF ◁ G) and (sF ◁ G) ; (F ▷ tG) are the same 3-cell
--     and the label vanishes when the common z does (`faces-agree`, `ι`);
--   * padding either input of the square by a 2-cell leaves the label
--     unchanged (`ι-pad-left`, `ι-pad-right`, `ι-pad-left′`,
--     `ι-pad-right′`);
--   * the right split law holds for all inputs as a label equation,
--     given that a paste adds labels and pads keep them (`right-split`),
--     and the unrestricted left split law fails (`left-split-fails`,
--     the answer's instance d = −1, +1, z = 1: label 0 against 1 + 1);
--   * the arithmetic of §1.2's degree-five equal-face table: taking the
--     face labels listed there as given, the two faces agree
--     (`deg5-positional`, `deg5-left-variation`, `deg5-right-variation`,
--     `deg5-shifted-join`, all six histories);
--   * the combinatorial step of Case 2 of the pasting-arity dichotomy
--     (§2.1): a nondecreasing object list in {0, 1, 2} that contains 1
--     has no adjacent pair 0 → 2 (`no-long-step`);
--   * the counterexample's values (§3.1): given the modelling inputs
--     below, |d(ε)| = |d(ε̄)| = 1, z(Z) = 1, n(X) = n(K) = 1, steps 2
--     and 7 of the mate have label 0 for every choice of their 4-cells
--     (their bases have z = 0), n(M) = 1, n(X ; M) = n(M ; X) = 2,
--     n(1_Q) = n(1_P) = 0, so none of the four degree-five types (2)
--     has a 5-cell in B (module `Mate`; `no-XM→1`, `no-1→XM`,
--     `no-MX→1`, `no-1→MX`);
--   * ε is strictly invertible in A while its inner square with Z has no
--     inverse (`ε-invertible`, `X-not-invertible`): an inner square with
--     an invertible input need not be invertible.
--
-- What it does NOT check (taken from the verified answer):
--
--   * that A satisfies every constructor, relation and guard of the full
--     V + R table in every degree.  In particular the restricted
--     common-base left split (eq. (20), with a literal outer crossing,
--     §1.1), the outer squares and naturalities at unit values, that the
--     faces of each degree-five constructor have the labels used in the
--     §1.2 arithmetic, and that the table is exhaustive, are the
--     answer's;
--   * that B interprets every raw head (§2, the extension argument).
--     Case 1 of the dichotomy and the induction on raw terms are not
--     formalized; `no-long-step` is the combinatorial step of Case 2;
--   * the modelling inputs of the counterexample: B's value
--     c = (1, 0, 0) of the endo-coherence; B's degree-four rule (§2:
--     the selected kernel witness evaluated in A, label reattached to
--     the B-boundary); that the selected witness of χ₁ is the
--     elementary inner square, so X and K get the label of ι at their
--     B-valued inputs (§3.1); and that the five associator and unitor
--     steps 1, 3, 4, 6, 8 of M have identity witnesses, hence label 0
--     (a kernel fact: strict associativity and units), encoded as
--     `Wit` / `⟦_⟧w`;
--   * the surface side (that the four types become inhabited after unit
--     conversion, §3.2), which is checked by the answer's program
--     (tools/researcher-checks/semistrict-surface-conservativity-r4-evidence.zip).
------------------------------------------------------------------------
module CaTTExp.Surface.SemistrictCounterexampleA where

open import CaTTExp.Prelude
open import Agda.Builtin.Nat using (_*_)

------------------------------------------------------------------------
-- Arithmetic

private
  +-zero : ∀ n → n + 0 ≡ n
  +-zero zero    = refl
  +-zero (suc n) = cong suc (+-zero n)

  +-suc : ∀ m n → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  +-comm : ∀ m n → m + n ≡ n + m
  +-comm zero    n = sym (+-zero n)
  +-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

  +-assoc : ∀ m n k → (m + n) + k ≡ m + (n + k)
  +-assoc zero    n k = refl
  +-assoc (suc m) n k = cong suc (+-assoc m n k)

  -- (a + b) + (c + d) ≡ (a + c) + (b + d)
  +-swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  +-swap a b c d =
    trans (+-assoc a b (c + d))
   (trans (cong (a +_) (trans (sym (+-assoc b c d))
                        (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d))))
          (sym (+-assoc a c (b + d))))

  +-cancelˡ : ∀ k m n → k + m ≡ k + n → m ≡ n
  +-cancelˡ zero    m n e = e
  +-cancelˡ (suc k) m n e = +-cancelˡ k m n (suc-inj e)
    where
    suc-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
    suc-inj refl = refl

  +-cancelʳ : ∀ k m n → m + k ≡ n + k → m ≡ n
  +-cancelʳ k m n e =
    +-cancelˡ k m n (trans (+-comm k m) (trans e (+-comm n k)))

  +-zeroʳ-inv : ∀ m n → m + n ≡ 0 → n ≡ 0
  +-zeroʳ-inv zero    n e = e
  +-zeroʳ-inv (suc m) n ()

  *-zero : ∀ n → n * 0 ≡ 0
  *-zero zero    = refl
  *-zero (suc n) = *-zero n

  *-distribˡ : ∀ k m n → k * (m + n) ≡ k * m + k * n
  *-distribˡ zero    m n = refl
  *-distribˡ (suc k) m n =
    trans (cong (λ x → (m + n) + x) (*-distribˡ k m n))
          (+-swap m n (k * m) (k * n))

  uip : ∀ {a} {A : Set a} {x y : A} (p q : x ≡ y) → p ≡ q
  uip refl refl = refl

-- |a − b| on naturals.
dist : Nat → Nat → Nat
dist zero    n       = n
dist (suc m) zero    = suc m
dist (suc m) (suc n) = dist m n

private
  dist-+ʳ : ∀ a b k → dist (a + k) (b + k) ≡ dist a b
  dist-+ʳ a b zero    = cong₂ dist (+-zero a) (+-zero b)
  dist-+ʳ a b (suc k) =
    trans (cong₂ dist (+-suc a k) (+-suc b k)) (dist-+ʳ a b k)

  dist-+ˡ : ∀ k a b → dist (k + a) (k + b) ≡ dist a b
  dist-+ˡ zero    a b = refl
  dist-+ˡ (suc k) a b = dist-+ˡ k a b

------------------------------------------------------------------------
-- 2-cells of the hom 0 → 2

record Tri : Set where
  constructor tri
  field
    p q₀ q₁ : Nat
open Tri public

infixl 6 _+ᵗ_
_+ᵗ_ : Tri → Tri → Tri
tri p q r +ᵗ tri p′ q′ r′ = tri (p + p′) (q + q′) (r + r′)

0ᵗ : Tri
0ᵗ = tri 0 0 0

------------------------------------------------------------------------
-- 3-cells: u → v exists iff q₀ + q₁ is preserved and q₁ does not
-- decrease.  We record the increase z of q₁ (equivalently the decrease
-- of q₀); it is determined by the endpoints, so 3-cells are thin.

record Cell3 : Set where
  constructor cell3
  field
    src tgt : Tri
    z       : Nat
    q₁-up   : q₁ tgt ≡ q₁ src + z
    q₀-down : q₀ src ≡ q₀ tgt + z
open Cell3 public

-- Every Cell3 satisfies the answer's existence condition (q₀ + q₁
-- preserved; q₁ nondecreasing by q₁-up; p unconstrained), and
-- conversely (`exists⇐`).
exists⇒ : (F : Cell3) →
          (q₀ (src F) + q₁ (src F) ≡ q₀ (tgt F) + q₁ (tgt F))
exists⇒ (cell3 (tri _ a b) (tri _ c d) z e₁ e₀) =
  trans (cong (_+ b) e₀)
 (trans (+-assoc c z b)
 (trans (cong (c +_) (+-comm z b)) (cong (c +_) (sym e₁))))

exists⇐ : (u v : Tri) (k : Nat) → q₁ v ≡ q₁ u + k →
          q₀ u + q₁ u ≡ q₀ v + q₁ v → Cell3
exists⇐ u v k e₁ es = cell3 u v k e₁ down
  where
  down : q₀ u ≡ q₀ v + k
  down = +-cancelʳ (q₁ u) (q₀ u) (q₀ v + k)
           (trans es (trans (cong (q₀ v +_) e₁)
             (trans (sym (+-assoc (q₀ v) (q₁ u) k))
             (trans (cong (_+ k) (+-comm (q₀ v) (q₁ u)))
             (trans (+-assoc (q₁ u) (q₀ v) k) (+-comm (q₁ u) (q₀ v + k)))))))

-- |d(F)| = |p(tgt) − p(src)|
∣d∣ : Cell3 → Nat
∣d∣ F = dist (p (tgt F)) (p (src F))

-- Thinness: a 3-cell is determined by its endpoints.
thin : (F G : Cell3) → src F ≡ src G → tgt F ≡ tgt G → F ≡ G
thin (cell3 s t z e₁ e₀) (cell3 .s .t z′ e₁′ e₀′) refl refl
  with +-cancelˡ (q₁ s) z z′ (trans (sym e₁) e₁′)
... | refl with uip e₁ e₁′ | uip e₀ e₀′
...   | refl | refl = refl

id₃ : Tri → Cell3
id₃ u = cell3 u u 0 (sym (+-zero (q₁ u))) (sym (+-zero (q₀ u)))

-- Temporal (cut-2) composite of 3-cells.
infixl 5 _∘₃_
_∘₃_ : (F G : Cell3) → {tgt F ≡ src G} → Cell3
(_∘₃_ F G {e}) = cell3 (src F) (tgt G) (z F + z G) up down
  where
  up : q₁ (tgt G) ≡ q₁ (src F) + (z F + z G)
  up = trans (q₁-up G)
      (trans (cong (λ u → q₁ u + z G) (sym e))
      (trans (cong (_+ z G) (q₁-up F)) (+-assoc (q₁ (src F)) (z F) (z G))))
  down : q₀ (src F) ≡ q₀ (tgt G) + (z F + z G)
  down = trans (q₀-down F)
        (trans (cong (λ u → q₀ u + z F) e)
        (trans (cong (_+ z F) (q₀-down G))
        (trans (+-assoc (q₀ (tgt G)) (z G) (z F))
               (cong (q₀ (tgt G) +_) (+-comm (z G) (z F))))))

-- Spatial (cut-1) composite along the 1-cell 0 → 2: endpoints add.
infixl 6 _⊕₃_
_⊕₃_ : Cell3 → Cell3 → Cell3
F ⊕₃ G = cell3 (src F +ᵗ src G) (tgt F +ᵗ tgt G) (z F + z G) up down
  where
  up : q₁ (tgt F) + q₁ (tgt G) ≡ (q₁ (src F) + q₁ (src G)) + (z F + z G)
  up = trans (cong₂+ (q₁-up F) (q₁-up G))
             (+-swap (q₁ (src F)) (z F) (q₁ (src G)) (z G))
    where
    cong₂+ : ∀ {a a′ b b′} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
    cong₂+ refl refl = refl
  down : q₀ (src F) + q₀ (src G) ≡ (q₀ (tgt F) + q₀ (tgt G)) + (z F + z G)
  down = trans (cong₂+ (q₀-down F) (q₀-down G))
               (+-swap (q₀ (tgt F)) (z F) (q₀ (tgt G)) (z G))
    where
    cong₂+ : ∀ {a a′ b b′} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
    cong₂+ refl refl = refl

-- Fixed 2-cell whiskers (pads).
_▷₃_ : Cell3 → Tri → Cell3
F ▷₃ w = F ⊕₃ id₃ w

_◁₃_ : Tri → Cell3 → Cell3
w ◁₃ G = id₃ w ⊕₃ G

-- Labels are additive / preserved as the answer says.
z-∘ : ∀ F G {e} → z (_∘₃_ F G {e}) ≡ z F + z G
z-∘ F G = refl

z-⊕ : ∀ F G → z (F ⊕₃ G) ≡ z F + z G
z-⊕ F G = refl

∣d∣-▷ : ∀ F w → ∣d∣ (F ▷₃ w) ≡ ∣d∣ F
∣d∣-▷ F w = dist-+ʳ (p (tgt F)) (p (src F)) (p w)

∣d∣-◁ : ∀ w F → ∣d∣ (w ◁₃ F) ≡ ∣d∣ F
∣d∣-◁ w F = dist-+ˡ (p w) (p (tgt F)) (p (src F))

------------------------------------------------------------------------
-- 4-cells: endomorphisms of a 3-cell, labelled, label 0 when z = 0.

record Cell4 : Set where
  constructor cell4
  field
    base : Cell3
    n    : Nat
    ok   : z base ≡ 0 → n ≡ 0
open Cell4 public

id₄ : Cell3 → Cell4
id₄ F = cell4 F 0 (λ _ → refl)

-- Temporal (cut-3) composite of two endomorphisms of the same 3-cell.
infixl 5 _∘₄_
_∘₄_ : (a b : Cell4) → {base a ≡ base b} → Cell4
(_∘₄_ a b {refl}) = cell4 (base a) (n a + n b) (λ e → cong₂+ (ok a e) (ok b e))
  where
  cong₂+ : ∀ {x x′ y y′} → x ≡ x′ → y ≡ y′ → x + y ≡ x′ + y′
  cong₂+ refl refl = refl

-- Fixed lower whiskers retain the label; any 4-cell may be moved to an
-- equal (by thinness: parallel) 3-cell.
move : (a : Cell4) (F : Cell3) → base a ≡ F → Cell4
move a F e = cell4 F (n a) (λ zz → ok a (subst (λ G → z G ≡ 0) (sym e) zz))

-- Temporal whiskering of a 4-cell by 3-cells on either side.
whisk₄ : (E : Cell3) (a : Cell4) (E′ : Cell3) →
         {e : tgt E ≡ src (base a)} {e′ : tgt (base a) ≡ src E′} → Cell4
whisk₄ E a E′ {e} {e′} =
  cell4 ((_∘₃_ (_∘₃_ E (base a) {e}) E′ {e′})) (n a)
        (λ zz → ok a (+-zeroʳ-inv (z E) (z (base a))
                        (sym-swap (z E) (z (base a)) (z E′) zz)))
  where
  sym-swap : ∀ x y w → (x + y) + w ≡ 0 → x + y ≡ 0
  sym-swap x y w e₀ =
    trans (sym (+-zero (x + y)))
          (trans (cong ((x + y) +_) (sym (+-zeroʳ-inv (x + y) w e₀))) e₀)

------------------------------------------------------------------------
-- The inner square ι(F, G) : (sF ◁ G) ; (F ▷ tG) ⇛ (F ▷ sG) ; (tF ◁ G),
-- an endomorphism of the common 3-cell, with label |d(F)| · z(G).

faceL faceR : Cell3 → Cell3 → Cell3
faceL F G = _∘₃_ (F ▷₃ src G) (tgt F ◁₃ G) {refl}
faceR F G = _∘₃_ (src F ◁₃ G) (F ▷₃ tgt G) {refl}

faces-agree : ∀ F G → faceL F G ≡ faceR F G
faces-agree F G = thin (faceL F G) (faceR F G) refl refl

ι : Cell3 → Cell3 → Cell4
ι F G = cell4 (faceL F G) (∣d∣ F * z G) okι
  where
  okι : z (faceL F G) ≡ 0 → ∣d∣ F * z G ≡ 0
  okι e = trans (cong (∣d∣ F *_) (+-zeroʳ-inv (z F + 0) (0 + z G) e))
                (*-zero (∣d∣ F))

-- Its two 3-faces are one 3-cell, so ι(F, G) is a 4-cell between them
-- in either reading.
ι-base : ∀ F G → base (ι F G) ≡ faceR F G
ι-base F G = faces-agree F G

------------------------------------------------------------------------
-- Spatial balancing: a 2-cell pad on either input does not change the
-- label (§1.1).

ι-pad-left : ∀ F w G → n (ι (F ▷₃ w) G) ≡ n (ι F G)
ι-pad-left F w G = cong (_* z G) (∣d∣-▷ F w)

ι-pad-left′ : ∀ w F G → n (ι (w ◁₃ F) G) ≡ n (ι F G)
ι-pad-left′ w F G = cong (_* z G) (∣d∣-◁ w F)

ι-pad-right : ∀ F G w → n (ι F (G ▷₃ w)) ≡ n (ι F G)
ι-pad-right F G w = cong (∣d∣ F *_) (+-zero (z G))

ι-pad-right′ : ∀ F w G → n (ι F (w ◁₃ G)) ≡ n (ι F G)
ι-pad-right′ F w G = refl

------------------------------------------------------------------------
-- Split laws.  In A a paste of 4-cells has the sum of the labels and
-- fixed pads retain labels, so the right split law
--   ι(F, G₁ ; G₂) = paste of ι(F, G₁) and ι(F, G₂)
-- and the left split law
--   ι(F₁ ; F₂, G) = paste of ι(F₁, G) and ι(F₂, G)
-- are the following label equations.

right-split : ∀ F G₁ G₂ {e} →
  n (ι F (_∘₃_ G₁ G₂ {e})) ≡ n (ι F G₁) + n (ι F G₂)
right-split F G₁ G₂ = *-distribˡ (∣d∣ F) (z G₁) (z G₂)

------------------------------------------------------------------------
-- The counterexample's cells (§3.1, values in B)

c r θ₀ θ₁ : Tri
c  = tri 1 0 0      -- B's value of the endo-coherence coh_Δ(L → L)
r  = 0ᵗ             -- 1_L
θ₀ = tri 0 1 0
θ₁ = tri 0 0 1

ε ε̄ Z : Cell3
ε  = cell3 c r 0 refl refl          -- ε  : c → r
ε̄  = cell3 r c 0 refl refl          -- ε̄ : r → c
Z  = cell3 θ₀ θ₁ 1 refl refl         -- Z  : θ₀ → θ₁

∣d∣-ε : ∣d∣ ε ≡ 1
∣d∣-ε = refl

∣d∣-ε̄ : ∣d∣ ε̄ ≡ 1
∣d∣-ε̄ = refl

z-Z : z Z ≡ 1
z-Z = refl

left-split-fails :
  ¬ (n (ι (_∘₃_ ε ε̄ {refl}) Z) ≡ n (ι ε Z) + n (ι ε̄ Z))
left-split-fails ()

-- ε is strictly invertible in A (3-cells are thin) …
ε-invertible : (_∘₃_ ε ε̄ {refl} ≡ id₃ c) × (_∘₃_ ε̄ ε {refl} ≡ id₃ r)
ε-invertible = thin _ _ refl refl , thin _ _ refl refl

------------------------------------------------------------------------
-- The squares and the mate.

-- The 3-cell P (≡ Q, by thinness): c + θ₀ → r + θ₁.
PQ : Cell3
PQ = cell3 (c +ᵗ θ₀) (r +ᵗ θ₁) 1 refl refl

-- X = χ₁(ε, Z) : Q ⇛ P, read at its base.
X : Cell4
X = ι ε Z

X-base : base X ≡ PQ
X-base = thin _ _ refl refl

n-X : n X ≡ 1
n-X = refl

-- K = χ₁(ε̄, Z), whiskered by E₀ = ε ▷ θ₀ and E₁ = ε ▷ θ₁ (step 5).
E₀ E₁ : Cell3
E₀ = ε ▷₃ θ₀
E₁ = ε ▷₃ θ₁

K : Cell4
K = ι ε̄ Z

step5 : Cell4
step5 = whisk₄ E₀ K E₁ {refl} {refl}

step5-base : base step5 ≡ PQ
step5-base = thin _ _ refl refl

-- Modelling input (an encoding of B's degree-four rule, §2, restricted
-- to the witness shapes occurring in M): a degree-four head gets the
-- label of its selected kernel witness evaluated in A at its B-valued
-- inputs.  The temporal associators and unitors of steps 1, 3, 4, 6, 8
-- have identity witnesses (label 0), and the square of step 5 has the
-- elementary inner square as witness (label ι(ε̄, Z)), as does X.
-- Steps 2 and 7 are NOT inputs: they are arbitrary 4-cells on bases
-- with z = 0, whose labels vanish by the guard (below).
data Wit : Set where
  idWit : Wit
  sqWit : Cell3 → Cell3 → Wit

⟦_⟧w : Wit → Nat
⟦ idWit ⟧w     = 0
⟦ sqWit F G ⟧w = n (ι F G)

-- Bases of U₁ (endomorphism of r + θ₁, through F₁ ∘ E₁) and of C₀
-- (endomorphism of c + θ₀, through E₀ ∘ F₀): both have z = 0.
R₁ C₀base : Cell3
R₁     = id₃ (r +ᵗ θ₁)
C₀base = id₃ (c +ᵗ θ₀)

F₁∘E₁-thin : _∘₃_ (ε̄ ▷₃ θ₁) E₁ {refl} ≡ R₁
F₁∘E₁-thin = thin _ _ refl refl

E₀∘F₀-thin : _∘₃_ E₀ (ε̄ ▷₃ θ₀) {refl} ≡ C₀base
E₀∘F₀-thin = thin _ _ refl refl

-- Any 4-cell on a base with z = 0 has label 0.
zero-label : (a : Cell4) (F : Cell3) → base a ≡ F → z F ≡ 0 → n a ≡ 0
zero-label a F refl zF = ok a zF

-- The 3-cells P = E₀ ∘ B₁ and B₀ ∘ E₁ used as whiskers.
P₃ B₀E₁ : Cell3
P₃   = _∘₃_ E₀ (r ◁₃ Z) {refl}
B₀E₁ = _∘₃_ (c ◁₃ Z) E₁ {refl}

module Mate (U₁ C₀ : Cell4) (eU : base U₁ ≡ R₁) (eC : base C₀ ≡ C₀base) where

  -- Step 2: P ∘ U₁;  step 7: C₀ whiskered by B₀ ∘ E₁.
  step2 step7 : Cell4
  step2 = whisk₄ P₃ (move U₁ R₁ eU) (id₃ (r +ᵗ θ₁)) {refl} {refl}
  step7 = whisk₄ (id₃ (c +ᵗ θ₀)) (move C₀ C₀base eC) B₀E₁ {refl} {refl}

  n-step2 : n step2 ≡ 0
  n-step2 = zero-label U₁ R₁ eU refl

  n-step7 : n step7 ≡ 0
  n-step7 = zero-label C₀ C₀base eC refl

  idStep sqStep st2 st7 : Cell4
  idStep = id₄ PQ                                   -- label ⟦ idWit ⟧w
  sqStep = move step5 PQ step5-base                 -- label ⟦ sqWit ε̄ Z ⟧w
  st2    = move step2 PQ (thin _ _ refl refl)
  st7    = move step7 PQ (thin _ _ refl refl)

  -- All eight steps are endomorphisms of PQ (3-cells are thin, and each
  -- step's 3-boundary runs from c + θ₀ to r + θ₁); M is their temporal
  -- composite.
  M : Cell4
  M = _∘₄_ (_∘₄_ (_∘₄_ (_∘₄_ (_∘₄_ (_∘₄_ (_∘₄_
        idStep st2 {refl}) idStep {refl}) idStep {refl})
        sqStep {refl}) idStep {refl}) st7 {refl}) idStep {refl}

  n-M : n M ≡ 1
  n-M = cong₂ (λ x y → (((((0 + x) + 0) + 0) + 1) + 0 + y) + 0) n-step2 n-step7

  XM MX 1Q 1P : Cell4
  XM = _∘₄_ (move X PQ X-base) M {refl}
  MX = _∘₄_ M (move X PQ X-base) {refl}
  1Q = id₄ PQ
  1P = id₄ PQ

  n-XM : n XM ≡ 2
  n-XM = cong (1 +_) n-M

  n-MX : n MX ≡ 2
  n-MX = cong (_+ 1) n-M

-- 5-cells of A are identities: a 5-cell a ⇛ b exists iff a ≡ b.
Cell5 : Cell4 → Cell4 → Set
Cell5 a b = a ≡ b

-- None of the four old degree-five types (2) is inhabited in B, for
-- every choice of the 4-cells U₁ and C₀ on their bases.
module _ (U₁ C₀ : Cell4) (eU : base U₁ ≡ R₁) (eC : base C₀ ≡ C₀base) where
  open Mate U₁ C₀ eU eC

  private
    2≢0 : ∀ {a b : Cell4} → n a ≡ 2 → n b ≡ 0 → ¬ Cell5 a b
    2≢0 ea eb refl with trans (sym ea) eb
    ... | ()

  no-XM→1 : ¬ Cell5 XM 1Q
  no-XM→1 = 2≢0 n-XM refl

  no-1→XM : ¬ Cell5 1Q XM
  no-1→XM e = no-XM→1 (sym e)

  no-MX→1 : ¬ Cell5 MX 1P
  no-MX→1 = 2≢0 n-MX refl

  no-1→MX : ¬ Cell5 1P MX
  no-1→MX e = no-MX→1 (sym e)

-- … and X has no inverse 4-cell, although ε is invertible.
X-not-invertible : ¬ (Σ Cell4 λ Y → (n X + n Y ≡ 0))
X-not-invertible (Y , ())

------------------------------------------------------------------------
-- Degree five (§1.2): every degree-five constructor has equal faces.
-- With m, k the labels of 4-cell inputs and C = |d(F)|·z(G) the label
-- of the inner square being varied, the two faces of each constructor
-- have these labels.  (Exhaustiveness of the table is the answer's.)

deg5-positional : ∀ m k → m + k ≡ k + m
deg5-positional = +-comm

deg5-left-variation : ∀ F G (k : Nat) → n (ι F G) + k ≡ k + n (ι F G)
deg5-left-variation F G k = +-comm (n (ι F G)) k

deg5-right-variation : ∀ F G (k : Nat) → k + n (ι F G) ≡ n (ι F G) + k
deg5-right-variation F G k = +-comm k (n (ι F G))

-- Shifted join: each route has the labels n(U), n(V) and C in some
-- order; all six histories BCA, CBA, CAB, ACB, ABC, BAC give one sum.
deg5-shifted-join : ∀ u v C →
  (u + v + C ≡ u + C + v) × (u + v + C ≡ v + u + C) ×
  (u + v + C ≡ v + C + u) × (u + v + C ≡ C + u + v) ×
  (u + v + C ≡ C + v + u)
deg5-shifted-join u v C =
    (trans (+-assoc u v C) (trans (cong (u +_) (+-comm v C)) (sym (+-assoc u C v))))
  , cong (_+ C) (+-comm u v)
  , trans (cong (_+ C) (+-comm u v))
     (trans (+-assoc v u C) (trans (cong (v +_) (+-comm u C)) (sym (+-assoc v C u))))
  , +-comm (u + v) C ∙ sym (+-assoc C u v)
  , trans (+-comm (u + v) C) (trans (cong (C +_) (+-comm u v)) (sym (+-assoc C v u)))
  where
  _∙_ : ∀ {x y w : Nat} → x ≡ y → y ≡ w → x ≡ w
  _∙_ = trans

------------------------------------------------------------------------
-- The pasting-arity dichotomy (§2.1).  A pasting arity's objects form
-- a line, and a globular assignment to A sends it to a nondecreasing
-- list in {0, 1, 2}.  If the label 1 occurs, no adjacent outer interval
-- is 0 → 2, so every generating position of degree ≥ 2 is assigned a
-- cell on a short interval (the answer then concludes that all such
-- cells are identities; not formalized).

data Ob : Set where
  o₀ o₁ o₂ : Ob

data _≤o_ : Ob → Ob → Set where
  ≤-refl : ∀ {x} → x ≤o x
  0≤1 : o₀ ≤o o₁
  0≤2 : o₀ ≤o o₂
  1≤2 : o₁ ≤o o₂

data Sorted : List Ob → Set where
  []  : Sorted []
  [_] : ∀ x → Sorted (x ∷ [])
  _∷_ : ∀ {x y ys} → x ≤o y → Sorted (y ∷ ys) → Sorted (x ∷ y ∷ ys)

data _∈_ (x : Ob) : List Ob → Set where
  here  : ∀ {ys} → x ∈ (x ∷ ys)
  there : ∀ {y ys} → x ∈ ys → x ∈ (y ∷ ys)

-- An adjacent pair labelled 0 → 2 (a "long" outer interval).
data LongStep : List Ob → Set where
  here  : ∀ {ys} → LongStep (o₀ ∷ o₂ ∷ ys)
  there : ∀ {y ys} → LongStep ys → LongStep (y ∷ ys)

private
  -- Every element of a sorted list is ≥ its head.
  head≤ : ∀ {x y ys} → Sorted (x ∷ ys) → y ∈ (x ∷ ys) → x ≤o y
  head≤ s here = ≤-refl
  head≤ [ x ] (there ())
  head≤ (h ∷ s) (there m) = ≤-trans h (head≤ s m)
    where
    ≤-trans : ∀ {a b d} → a ≤o b → b ≤o d → a ≤o d
    ≤-trans ≤-refl q = q
    ≤-trans 0≤1 ≤-refl = 0≤1
    ≤-trans 0≤1 1≤2 = 0≤2
    ≤-trans 0≤2 ≤-refl = 0≤2
    ≤-trans 1≤2 ≤-refl = 1≤2

  tail-sorted : ∀ {x ys} → Sorted (x ∷ ys) → Sorted ys
  tail-sorted [ x ] = []
  tail-sorted (_ ∷ s) = s

  long⇒o₀∈ : ∀ {ys} → LongStep ys → o₀ ∈ ys
  long⇒o₀∈ here      = here
  long⇒o₀∈ (there l) = there (long⇒o₀∈ l)

  not-2≤1 : ¬ (o₂ ≤o o₁)
  not-2≤1 ()

  not-1≤0 : ¬ (o₁ ≤o o₀)
  not-1≤0 ()

no-long-step : ∀ {xs} → Sorted xs → o₁ ∈ xs → ¬ LongStep xs
no-long-step s m here =
  -- xs = o₀ ∷ o₂ ∷ ys: o₁ lies at or after o₂.
  go s m
  where
  go : ∀ {ys} → Sorted (o₀ ∷ o₂ ∷ ys) → o₁ ∈ (o₀ ∷ o₂ ∷ ys) → ⊥
  go (_ ∷ s′) (there m′) = not-2≤1 (head≤ s′ m′)
no-long-step s here (there l) =
  -- the head is o₁, and a long step needs an o₀ after it.
  not-1≤0 (head≤ s (there (long⇒o₀∈ l)))
no-long-step s (there m) (there l) = no-long-step (tail-sorted s) m l
