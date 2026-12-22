# Second reading: the repaired proof of raw-parallel inner interchange over two-tier L

*Thread "Verify the repaired inner interchange proof" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbVC5f8PbiKzyUuRn1XpDF9A`), 2026-12-22, ledger S65. Subject: §§2–3 of `raw-inner-interchange-gray-2026-12-22.md` (cited RV), with the steps they reuse from `../raw-inner-interchange-gray.md`. R2.n, R3.n and AU are cited as in RV.*

"Argument level" means each step was re-derived on paper. "Construction level" means the constructions were rebuilt and their compatibilities checked one by one, but not written out in full. Nothing here is formalized.

## 1. Verdict

**The repairs pass.** Over CaTT_G in the variable form, ≈ʳ_S is conservative in every finite context and every dimension, for every S ⊆ {A, U} ∪ {I_j : j ≥ 1}. This is the whole classification asked for in Q1 of `../conjectures/outbox/semistrict-surface-gray-kernel-r2.md`, so Q1 can be removed from the prompt.

| Part | Verdict |
|---|---|
| Lemma 2.1 (free algebra, hom by hom) | holds, argument level; agrees with a complete computed table in 15 contexts (§3) |
| Proposition 2.2′ (D̃^G suffices) | holds, argument level (§2) |
| Any further missing equation in step (a) | **none** (§2, §3) |
| Changed templates for the rank step | hold, construction level (§4) |
| Inputs reused from R2.227, R2.230, R3.4, R3.5 and AU §2, §7 | used within their hypotheses (§5) |

**One reading has to be fixed.** The result needs the words in clause (i) to be well typed in CaTT_G itself, so that every seam matches literally. This is what the notes and the prompt mean by a word, but the prompt does not say it. If words typed only by conversion were allowed, the raw-parallel relation would already contain the wide unit law, and conservativity would fail (§6).

**Not covered.** The full-support form, a formalization, and Q2 and Q3 of the prompt.

## 2. Step (a)

**Why nothing else is missing.** Fix a literal source word s of rank r − 1. The argument was redone from scratch:
1. Collapse all columns of the pasting context but one. This is a map of {A, U, I⁺}-algebras to a strict tree, so every r-variable occurs at most once in a rank-r word, and it moves one determined leaf of s. A whisker atom W_{f,g}(c) with c not an identity contains at least one r-variable.
2. Every later literal intermediate word has the bracketing of s, with some (r−1)-variables replaced by parallel ones. So a word with source s has a *history* along the tree of s: a path at a leaf, a pair at a product of cut ≥ 1, a list of blocks at a whisker by an arrow that is not an identity, one history at a whisker by an identity arrow. For r = 2, a composite u ; v of two arrows carries one list of blocks, each on one side; if u or v is an identity arrow only the other side can move.
3. The equations of D̃^G rewrite a word to the expression of its history. The new equation is used exactly at whiskers by identity arrows.
4. The value in the free algebra determines the history. The r-variables in an atom say which node it belongs to. The atoms under one node form a chain whose end points are distinct, so their order is forced. Cancelling f and g in the free category on arrows recovers the block. Induct on the block.

Step 4 is a statement about end points only. It therefore covers equalities whose chain of laws passes through words of other types, which is how the first missing equation was overlooked.

**Cases looked at because they could have failed.** None gives a new raw-parallel equation.
- *An identity whisker over a lower product.* 1ₓ ▷ (A ∗₁ B) and (1ₓ ▷ A) ∗₁ (1ₓ ▷ B) are equal in the free algebra. Their sources 1ₓ ▷ (a ∗₁ b) and (1ₓ ▷ a) ∗₁ (1ₓ ▷ b) differ literally, and step 2 shows that no longer word leads from one shape to the other. So this is not a clause (i) instance. D̃^G does not relate L₁ to F₁, and the rank step does not need it to.
- *Whiskers by words such as 1ₓ ; 1ₓ.* These equal 1ₓ by the rank-1 laws, so congruence reduces them to the new equation.
- *Nested and two-sided whiskers*, (f ▷ c) ◁ g against f ▷ (c ◁ g), (f ; 1) ▷ c, f ▷ (1 ▷ c): the literal source fixes the bracketing.
- *Operands of unequal dimension at cuts ≥ 1.* They are padded as in R2.230. A whisker at cut 0 is never padded, and its stationary value is an identity by f ▷ 1_u = 1_{f;u}.

**Clause (ii).** The two generic words of an accepted head agree in D̃^G by the word calculation, so the identity prescription applies. An identity on w uses every variable that the head did, so later variable checks are unaffected.

## 3. Finite tests

New code, in `tools/researcher-checks/raw-inner-interchange-second-2026-12-22/`. It shares nothing with the tests of RV.

- **`free_table.py`** builds the free {A, U, I⁺}-algebra on a pasting context as a complete finite table. It adds all composites and imposes the laws by congruence closure until nothing changes, so it does not assume Lemma 2.1 or any normal form. It then compares literal words by their class in the table and by their history.
  - 15 contexts of dimension ≤ 4, including several arrows, rows and pairs of 3-discs behind an arrow, and a 4-disc behind an arrow. 166,254 words of at most 7 operations.
  - Histories of D̃^G: **0 equalities missed, 0 false identifications**, in every context.
  - D^G as first written misses equalities in 11 of the 15.
  - Controls: letting every whisker distribute gives false identifications in the contexts with an arrow in front of a composable pair.
- **`rank_step.py`** tests the rank-r free algebra with F, L₁ and W_f, over object sets with identified poles and products.
  - Cuts of an arrow are in bijection with the order ideals of its events, on 17,461 arrows.
  - A composite that is a single box splits only as two boxes of the same kind with composable components.
  - Normalization commutes with substitution on 2,534,322 composites, including f := 1ₓ, variables sent to identities, and identified poles.

Run `python3 -B free_table.py 7` (about 10 s) and `python3 -B rank_step.py` (about a minute, in parallel).

## 4. The rank step

Notation of RV §3. Each point was checked for existence of the map, agreement on overlaps, and naturality in the cosimplicial degree.

- **The free algebra.** L₁(a) has the events of a, and L₁(a) ; L₁(b) merges exactly when the seam of a and b matches. A simplex whose total is one L₁-box determines the flag of its argument, so the prescriptions in R3.4's filtration agree. W_f(a) is one event for a ≠ 1. At r = 2 the functor L₁ is the identity on objects, because 1ₓ ; u = u holds at rank 1. It is not the identity on arrows, which is right, since 1ₓ ▷ c ≈ c is not raw-parallel.
- **δ.** It lies over the whiskering map of exterior spheres, not over the identity. The lift exists because U^• is Reedy cofibrant under the sphere and U^• → A^• is a Reedy trivial fibration over the strict identity.
- **R^•.** The map V^• → F_{D_r} ×_{F_{D_d}} H_{D_d} is a weak equivalence, since both sides are weakly equivalent to F_{D_r}. So the factorization exists as claimed.
- **M^• → F_{D₁∨D_r}.** It is a composite of three pullbacks of trivial fibrations: R^• over F_{D_r} ×_{F_{D_d}} H_{D_d}, then H_{D₁∨D_d} over F_{D₁∨D_d}, then the base change to F_{D₁∨D_r}. The constant factors do not disturb Reedy fibrancy.
- **The output lift.** Its three components agree on every overlap: at f := 1 and a := 1 both give 1ₓ ▷ x, because δ⁰ is that raw term; strictly, 1 ▷ a = a. The end points are the raw terms f ▷ s and f ▷ t.
- **Why this is enough.** Evaluations must be stable under substitutions that send a to an identity or f to 1ₓ.
  - For a := 1 this needs the operation on arrow spaces to send constants to constants. The factor H_{D₁∨D_d} of M^• forces it, once the sections are chosen relative to the constant vertex. That vertex is a subobject, so such sections exist.
  - For f := 1ₓ it needs the label to come from R^•. The factor R^• of M^• provides it, and the output is then L₁ of the input on the nose.
  - An arrow can be formally different from 1ₓ and become equal to it under the labelling b. The target chooses by the value of b(f), and the restriction maps of B_Z use the same two projections, so the comparison E → P stays natural.
- **The relative latching test.** New opaque instances extend along K^• → K̂^•. Instances with f = 1ₓ extend along V^• → R^•, for every arrow and not only for generators. Values on images of L₁ are forced and need no extension.
- **Vertex values.** The value of W_f at a vertex is parallel to the raw application, not equal to it. R3.5 uses only its strict tag and the strict operations of the rectified algebra, as it already does for F_j.

The same check explains why the argument does not prove too much. I₀ would force W_f to preserve composition and to commute with whiskers on the other side. A wide unit law at a cut j ≥ 1 would give F_j a unit.

## 5. Reused steps

- *R2.230 and R2.227 (padding, reading of heads, mixed cylinder).* The cylinder needs strict soundness of D̃^G and lifting on trees at converted faces. Soundness holds in 𝔉 for every listed equation. Lifting is AU §2, whose only conditions on the equations are strict soundness and equal labelled positions on both sides. 1ₓ ▷ (a ; b) and (1ₓ ▷ a) ; (1ₓ ▷ b) have the positions of a ; b.
- *R3.5, all dimensions and return.* As in AU §7. Equations stop at rank r, and the high heads see only the Segal equivalences and the matching fibrations.
- *Rank 1.* D̃^G₁ consists of the temporal laws, with no whiskers.
- *Subsets S.* ≈ʳ_S ⊆ ≈ʳ_{A,U,I⁺}, for both readings of clause (ii) and of unequal-dimension exchange. So conservativity passes to every S.
- *Not re-derived:* the raw model structure, left properness, and FULL and ELid on pasting contexts. They were checked elsewhere (RV §4; `semistrict-conservativity-older-proofs-2026-12-22.md` §2).

## 6. The reading of clause (i)

Suppose clause (i) also admitted words over a pasting context that are typed only by conversion. Let c : s → t be a 3-cell between 2-cells u → v, and c ∗₁ 1_v its whiskering by an identity. The rank-2 law s ; 1_v ≈ s is raw-parallel. So both words
  (c ∗₁ 1_v) ; 1_t  and  1_{s;1_v} ; c
would be admitted. They have literally the same type (s ; 1_v) → t and are equal in the free algebra. The temporal unit laws remove 1_t and 1_{s;1_v}, which leaves c ∗₁ 1_v ≈ c. This is the wide unit law, and with I₁ it fails (item 2 of the prompt).

With clause (i) restricted to words of CaTT_G this does not happen. The substitution instances of clause (i) may still be typed by conversion, because the pair is compared before substitution. D̃^G is a model in which c ∗₁ 1_v and c stay different.

So a statement of the theorem should say: *w and w′ are words that are well typed in CaTT_G, with syntactically equal types.*

## 7. Open items

| Item | Owner |
|---|---|
| Remove Q1 from the r2 prompt, add the theorem to its §2 with the wording of §6, and release Q2 and Q3 | "Settle what the surface may identify" (S65) |
| Mark `raw-inner-interchange-gray.md` §0 and §4 as checked twice | same thread |
| Agda: the new equation and the equations of D̃^G at their raw types | same thread (already owned) |
