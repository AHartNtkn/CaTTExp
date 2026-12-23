# Check of `collage-equivalence-new-kernel.md` §6: (Ends), Core(I) ≃ ⊤ ⊔ ⊤

*2026-12-23, thread "Get the groupoid core by comprehension", at the coordinator's request. Argument level.*

## Verdict

**Correct, and not circular with `groupoid-on-the-right.md`.** Steps 1–3 hold. Two inputs that are used but not named should be added to the list of inputs (E1, E2). With this, "the ends of I are monic" has a full proof. It replaces the meet sketch of `truncation-of-initial-models.md` §5.2 in its two citations: `collage-rule.md` §4.1, Lemma 4, step 2, and its "What it rests on" line. Both are changed in the same PR.

## Steps

- **Step 1.**
  - The kernel pair K lies over the groupoid (⊤ ⊔ ⊤)², so universality, input (ii), splits it into the four K_{ij} = ⊤ ×_{d_i, I, d_j} ⊤, the objects of cells d_i ≡ d_j.
  - *E1:* "K_{jj} is a sub-object of Hom_I(j, j)" needs the map |–| from cells of type ≡ to arrows to be monic. That is Lemma E⁺ (`invertible-cells-by-coherence.md` §4), so step 1 uses (eqv). Name it.
  - K_{jj} contains refl and sits monically in ⊤, so it is ⊤.
  - *E2:* "K_{01} has a map to ∅, so K_{01} ≃ ∅" needs ∅ to be strict. That follows from (C1′): X → ∅ makes X a retract of X × ∅, and X × ∅ ≃ ∅ because X × – preserves the initial object. Name it.
  - K_{10} is the same.
  - So the diagonal is an equivalence. ✓
- **Step 2.** g lands in Core(I) and is monic there. m : Img(g) → I is fully faithful, so it is monic by (v). The generating arrow lifts to Img(g), so σ : I → Img(g) exists by (iv). Both m σ and 1_I correspond under (iv) to the generating arrow, so m σ ≡ 1. A monic map with a section is invertible. ✓
- **Step 3.** (img) gives ⊤ ⊔ ⊤ ≃ Core(Img(g)) ≃ Core(I). ✓
- *For one end.* d_j = g ∘ inj_j. inj_j is monic because coproducts are disjoint, which is universality again. So each end ⊤ → I is monic, which is the form used in `groupoid-on-the-right.md`, Lemma 1, step 3, and in `collage-rule.md` §4.1.

## No circle

`groupoid-on-the-right.md` uses (COLL′). (COLL′) uses (Ends) and (gen), by `collage-equivalence-new-kernel.md`. (Ends) uses the inputs (i)–(v). I followed each of them for a use of Lemma A1, the source clause on the right, or (cen):

| Input | What it uses | Lemma A1 or the right-hand side? |
|---|---|---|
| (i) Theorem 2 of `descent-and-what-it-gives.md` | (DESC) at → for P ⊗ I, with P on the left, and at ≡; Lemma 1, the free fibration W ↓ C of `descent-from-algebras.md` §§2.1, 2.5; "a map into a groupoid is a fibration", which uses [I, G] ≃ G only | no |
| (ii) universality over a groupoid | the same last-slot fact | no |
| (iii) (img) | an operation | no |
| (iv) the universal property of I | a rule | no |
| (v) fully faithful implies monic | `eq-pt-derivation.md` §3, in family form | no |
| E1, E2 | (eqv), (C1′) | no |

A text search of the three notes for A1, I\, "on the right", (cen) and "source clause" finds nothing. So the order (DESC) → Theorem 2 → (Ends) → (COLL′) → `groupoid-on-the-right.md` has no loop.
