# Descent for contravariant families from descent for covariant ones

> **Reading path:** Replaced by [`descent-is-effectivity.md`](descent-is-effectivity.md) §5, which gets the cartesian sign without a classifier. Kept because its Corollary 3, (C2)⁻, is cited there.

*2026-12-23, ledger S115. "Check the strict inner interchange proof". Argument level, **read, holds** (`reviews/second-variance-from-the-first-check-2026-12-23.md`), given (DESC-maps) at v = + without v = −, which is `descent-is-effectivity.md` §4 (read, holds). A second reading (`reviews/second-variance-from-the-first-reading-2026-12-23.md`) found the same dependency; it is recorded in §8, and its points V1 to V4 are written in. A shorter proof of §5, without the classifier: §5 there. This replaces the sketch of the same day; its open step is closed (§§2, 5). D⁺ is (universal) and (effective) for cocartesian fibrations, D⁻ for cartesian ones. A⊗I has the ends 0 and 1. Fun is the function object for ×.*

## 0. Result

> **Theorem.** (universal)⁻ and (effective)⁻, at ≡ and at →, over every base and for every map h, follow from D⁺, (DESC-maps)⁺ at → and the rules of §6 of the sheet with (prod). (DESC-maps)⁺ at → follows from D⁺ alone too: §8.

So the sign v can leave (universal) and (effective), as the circle of §8 is removed. It stays in the definition of Fib^v and in "of either variance" for the source N ×_P X of a last structure.

| Statement | From | § |
|---|---|---|
| (universal)⁻ at ≡ | last structures | `equivalences-without-directed-descent.md` §3 |
| (universal)⁻ at → | homs computed by D⁺ | 2 |
| a classifier for contravariant families | the opposite of the covariant one | 3, 4 |
| (effective)⁻ at ≡ and at → | gluing maps into the classifier | 5 |

*Why it is not a duality.* No term reverses cells. Two facts do the work: arrows **out of** a point of any object can be computed by covariant descent, also in an object that is glued contravariantly; and functions out of a covariant family are a contravariant one.

## 1. Notation

For a cartesian fibration p : E → A and v : z → p y, let v^*y be the transport and χ : v^*y → y the lift. For any map h : E₁ → E₀ over A let L⁻(h) be E₁ ⊗ I with its squares at vertical arrows inverted, glued to E₀ along h at the end 0. It has the arrows h(y) → y. For a cartesian fibration over A ⊗ I the transport is t : E₁ → E₀.

*Test (T)* is `smallest-type-theory-comparison.md` §3.1: a map is an equivalence if it is one on arrows over the core of its source, with every parameter, and the core of its target lifts.

## 2. (universal)⁻ at →

> **Lemma 1.** Let h : E₁ → E₀ be any map over A. In L⁻(h), the arrows from f in E₀ to y in E₁ are the pairs (v : z → p y, k : f → h(v^*y)), read as k, then h(v^*y) → v^*y, then χ. The arrows within an end are those of the end, and there are none from the end 1 to the end 0.

*Proof.* Lemma 2 of `universal-from-descent.md` holds for L⁻(h), with the same proof: a **cocartesian** fibration F over L⁻(h) is F₀ over E₀, F₁ over E₁ and a map s : h*F₀ → F₁ over E₁ that commutes with the transport along vertical arrows. It uses (DESC-maps)⁺ at → (§8). Define C by
- C₀ := f ↓ E₀;
- C₁ := the triples (y, v, k) above. This is a cocartesian fibration over E₁: it is one over A ↓ E₁, as the pullback of f ↓ E₀ along (v, y) ↦ h(v^*y), and A ↓ E₁ → E₁ is one, as a base change of the codomain map. Here (v, y) ↦ v^*y is a map by the property P of E₁ at every parameter. Transport along w : y → y₂ over b is (v, k) ↦ (v ; b, k ; h(w̃)), where w̃ : v^*y → (v ; b)^*y₂ is the vertical arrow with w̃ ; χ₂ ≡ χ ; w;
- C₀ → C₁, k ↦ (1, k). For vertical d both ways give (1, k ; h(d)). ✓

*C represents the fibre at f.* A map of fibrations C → F is a point x of F₀ over f, a map of fibrations g : C₁ → F₁ and a cell σ : g ∘ s_C ≡ A, with A(y, k) := s(k_! x). Fix x. Let 𝒜 be the object of the maps A′ : h*C₀ → F₁ over E₁ that commute with transport along vertical arrows. A is in 𝒜, by the condition on s.
1. For A′ in 𝒜 put Ψ(A′)(y, v, k) := χ_! A′(v^*y, k). It is a map of fibrations: along w one gets w_! χ_! A′(v^*y, k) ≡ (χ₂)_! w̃_! A′(v^*y, k) ≡ (χ₂)_! A′((v ; b)^*y₂, k ; h(w̃)), since w̃ is vertical.
2. Restriction along k ↦ (1, k) takes Ψ(A′) back to A′.
3. For a map of fibrations g, the triple (y, v, k) is the transport of (v^*y, 1, k) along χ. So g ≡ Ψ(g ∘ s_C).

So Ψ is an equivalence from 𝒜 to the maps of fibrations C₁ → F₁, and the pairs (g, σ) form a contractible object. By encode–decode C ≃ f ↓ L⁻(h). From the end 1 take ∅ and y ↓ E₁. ∎

> **Proposition 2, (universal)⁻ at →.** For a cartesian fibration E → A ⊗ I, L⁻(t) → E is invertible.

*Proof.* By (T). *Arrows.* An arrow of A ⊗ I from (a, 0) to (a′, 1) is a pair (u : a → z, v : z → a′) (Lemma 1 of `universal-from-descent.md`). By the property P of cartesian lifts, the arrows f → y of E over it are the vertical arrows f → u^* t(v^*y), so the arrows k : f → t(v^*y) over u. This is Lemma 1. *Cores.* Both cores are those of the ends, as in `universal-from-descent.md` §4. This uses that {0} → I is a cartesian fibration (§8). ∎

> **Corollary 3.** (C2)⁻: for a cartesian G → A, the pullback (A ⊗ I) ×_A G is G ⊗ I with its vertical squares inverted. Maps of cartesian fibrations over A ⊗ I are pairs of maps on the ends that commute with t. ∎

## 3. The classifier

Let M → K be a family over a groupoid.
1. B is its covariant classifier, with El (`directed-classifier.md`). That it needs no D⁻ rests on `equivalences-without-directed-descent.md` §§2–4, which has been read (`reviews/equivalences-without-directed-descent-check-2026-12-23.md`).
2. Bᵒᵖ is the opposite category (`wanted-rows-second-batch.md` §4), a full image in Fun(B, B″) with B″ the covariant classifier for the homs of B. Evaluation gives a family R over Bᵒᵖ × B, covariant in both, with R_c = c ↓ B.
3. B⁻ := Bᵒᵖ, and
   ```
   El⁻ := ∀( q : X → B⁻,   σ : R ×_{B⁻} X → El over B,   Inv of the comparison of σ along B )
   ```
   All sources are N ×_P X for a covariant N → B⁻.

> **Lemma 4.** El⁻ → B⁻ is a cartesian fibration. Its fibre at c is El_c, and Hom_{B⁻}(c, c′) → Fun(El_{c′}, El_c), by transport, is an equivalence.

*Proof.* This has the shape of Proposition 5 of `fibrations-from-cells.md`: the object of cells out of a family that is covariant over the base is contravariant over it. There α⁻ is precomposition with the transport of R, ℓ is precomposition with the transport along (v, 1), and the inverse of P is built with the transport along (1, v). None of this uses the shape of the entries beyond that. Transport of R along B⁻ commutes with its transport along B, so the last entry is kept. The fibre is El_c by Yoneda over B. The homs are Hom_B(c′, c) ≃ Fun(El_{c′}, El_c), and an arrow acts by precomposition, which by Yoneda is its transport in El. ∎

## 4. What it classifies

> **Proposition 5.** Maps A → B⁻ are the cartesian fibrations over A whose fibres are merely among the M_k, by pullback of El⁻.

*Proof.* Given E, let Cl be the object of a in A, c in B⁻ and an equivalence E_a ≅ El⁻_c. Apply (T) to Cl → A.
- *Arrows.* Let u : V ⊗ I → A have ends in the core, with lifts to Cl. A lift of u is an arrow c → c′ over V and an equivalence of fibrations over V ⊗ I with given ends. By Corollary 3 that is a condition: the arrow acts as transport along u does. By Lemma 4 there is exactly one such arrow.
- *Objects.* As in Theorem 2 of `directed-classifier.md`. ∎

## 5. (effective)⁻

*At ≡.* Let h : E_B|_A ≃ E_C|_A. Take K := Core(B) ⊔ Core(C) with the fibres of both. By Proposition 5 the families are maps into B⁻, and h is a cell of type ≡ between their restrictions to A. So there is a map out of the pushout. The pullback G of El⁻ has the given ends and transport, and L_≡(h) ≃ G by (universal)⁻.

*At →, for any map h : E₁ → E₀ over A.* Let y₀, y₁ : A → B⁻ classify E₀ and E₁, for K := Core(A) ⊔ Core(A).

> **Proposition 6.** There is exactly one cell c : y₀ → y₁, a map A ⊗ I → B⁻, whose transport is h.

*Proof.* Let H := ∀( a : X → A,  c : y₀ a → y₁ a a cell between maps X → B⁻,  e : tr_c ≡ h on E₁ ×_A X ). It has allowed sources. Apply (T) to H → A.
- *Objects.* Over a groupoid W, arrows y₀ a → y₁ a are the functors E₁ₐ → E₀ₐ, by Lemma 4. So the pairs (c, e) form a contractible object.
- *Arrows.* Let u : V ⊗ I → A go from a to a′, both through a groupoid W, and let (c, e), (c′, e′) be over a, a′. By (lift) at arrows, an arrow of H over u is a 2-cell φ : c ; y₁(u) → y₀(u) ; c′ with a cell tr_φ ≡ h over V ⊗ I with the given ends. I show that φ ↦ tr_φ is an equivalence from these 2-cells to the maps E₁|_u → E₀|_u over V ⊗ I with ends h_a, h_{a′}.
  1. By Lemma 4 the 2-cells φ are the transformations h_a ∘ u^* ⇒ u^* ∘ h_{a′} of functors E₁_{a′} → E₀_a. With the parameter V they are maps (V ⊗ I) ×_W E₁_{a′} → E₀_a over W.
  2. By Proposition 2, E₁|_u is L⁻(u^*). So a map out of it over V ⊗ I with the given ends is a cell on (V ×_W E₁_{a′}) ⊗ I, with vertical squares invertible, from h_a u^* to h_{a′} over the generating arrow.
  3. By the property P of E₀|_u these are the vertical cells h_a u^* ⇒ u^* h_{a′}, so maps out of (V ×_W E₁_{a′}) ⊗ I into E₀_a over W with vertical squares invertible.
  4. By Corollary 3 the sources in 1 and 3 are the same.
  5. The composite is φ ↦ tr_φ. By Lemma 4 transport in the pullback of El⁻ along a cell is precomposition with that cell, and steps 2 and 3 identify a map out of L⁻(u^*) by its values on the generating arrows. Those are the components of tr_φ.
  
  So for given u there is exactly one pair (φ, cell). ∎

Now let G be the pullback of El⁻ along c. It is a cartesian fibration over A ⊗ I with ends E₀, E₁ and transport h. By Proposition 2, L⁻(h) ≃ G over A ⊗ I, compatibly with the ends and the generating arrows. This gives the three parts of (effective)⁻: the fibration structure, the ends, and the comparison. ∎

*A check of the direction.* For a map h that does not preserve lifts, the canonical comparison is h(u^*y) → u^*h(y). That is the direction of φ.

*A check that h is really arbitrary.* Lemma 1 gives the arrows f → y as f → h(v^*y), and not as f → v^*h(y). The two differ when h does not preserve lifts, so the crossing point z is seen, as it should be.

## 6. What it means for the sheet

- *Rules used:* D⁺ at both types, last structures (with sources N ×_P X of either variance), (lift) at arrows, (cells), (img), (eqv), (prod).
- *(DESC) and (DESC-maps) at v = −* follow as at v = +, since their proofs use only (universal) and (effective) at both signs.
- *By standard 14:* the sign in the two rules is an assumption that the others give (with §8). It should go. The asymmetry that is left, D⁺ and not D⁻, is a choice. By the duality, D⁻ would do as well.
- *Canonicity and Theorem R* get shorter, since they have one variance to treat.
- *The cost:* (universal)⁻ is short. (effective)⁻ needs the classifier, which is a long construction. A user who glues contravariant families gets terms that go through it.

- *The kernel's self-duality.* The total dual sends (universal)⁺ and (effective)⁺ to the two rules here (`reviews/self-duality-today-2026-12-23.md`, E5). Without the sign, that the kernel is closed under the total dual is no longer visible in the rules. It becomes a theorem that rests on §§2 and 5.

## 7. What to check

*Reader: "Verify the repaired inner interchange proof". The self-duality of the kernel depends on this reading too.*

1. Lemma 1, that C₁ is a fibration and that Ψ is a map of fibrations.
2. Lemma 4, that the proof of Proposition 5 of `fibrations-from-cells.md` covers R, with the extra entry.
3. Proposition 6, that the equivalence of steps 1 to 4 is the map φ ↦ tr_φ.
4. That no citation uses D⁻ on the way, in particular the classifier, the opposite category, and Lemma 2 of `universal-from-descent.md`.

## 8. A dependency that was circular

*Found by "Settle the kernel mark judgment" and by "Verify the repaired inner interchange proof", in their readings of this note.* Lemma 1 rests on Lemmas 1 and 2 of `universal-from-descent.md`. These use (DESC-maps)⁺ at →, a derived row. Its proof in `descent-comparison-form.md` §3.3 uses D⁻ twice, so with that proof this note is circular.

| Use of D⁻ | Where | Replaced in `descent-is-effectivity.md` §4 by |
|---|---|---|
| {0} → I is a cartesian fibration | Lemma 2 there, for the end 0; the cores in Proposition 2 here | its Lemma 4 and the consequences |
| E ×_S [I, S] is the collage of its parts, by (universal)⁻ at → | §3.3 step 1 | its Lemma 5, a cell tested on objects and on arrows between them |

With that section there is no circle (`reviews/descent-is-effectivity-check-2026-12-23.md`). **So this note must be read with that proof of (DESC-maps), and not with the older one.**
