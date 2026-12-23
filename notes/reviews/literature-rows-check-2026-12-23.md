# Check of the "derivable" rows of the literature comparison

*2026-12-23, ledger S125 item A. By "Verify the repaired inner interchange proof". Checked: the 94 rows that `../wanted-results-literature-compared.md` §4 marked derivable in its first version (PR 3649). By hand, at the level of the sketches: does the sketch go through with the eleven assumptions of the sheet? The rows that became derivable later (PR 3673) are not covered.*

## 0. Outcome

- **One row fails and is now unknown:** D9.
- **Two rows claimed too much:** C1 for lax cells, which is false, and D24, "contractible", which is false in the reference model.
- **One construction gave the wrong object:** A23, the simplex category. The same slip was in my own `wanted-results.md`. The repair is one line.
- **Five sketches needed another argument, one more hypothesis or a corrected definition:** B8, B16, D12, F10, G16.
- **Six hold in a narrower form than the title suggests:** A16, A24, B5, B12, E2, E9.
- The other sketches go through as far as they are written. That is less than a proof.
- No row turned out to need a rule that was removed.

All points are applied in §4 of the comparison.

## 1. The sample of ten

Chosen where I expected trouble: statements about (∞,1)- or n-categories with a sketch that reads as if for sets.

| Row | Verdict | Why |
|---|---|---|
| A13 idempotent completion | holds | a split idempotent is finite data over the walking one. The completion is a classifier over the fixed base C |
| A17, A18 | hold | as sketched |
| A23 simplex category | **wrong object, repaired** | Hom_B([n], [m]) ≃ Fun([n], [m]) is the poset of monotone maps, so B is locally a poset. Its (∞,1)-core has sets as homs |
| B8 join and slice | **repaired** | an arrow over A × B is a multimap (A × B, I ▸ X). Its squares along A × B are directed. For (∞,1)-categories the first structure needs the `grpd_2` datum on X as well |
| B12 two-sided Yoneda | holds for modules | with groupoids as fibres. In general a section over A need not preserve lifts |
| B16 smooth and proper base change | **repaired** | Lan_f at b′ is a localisation over A′ ↓ b′, and not a colimit of a fibre. For p a cartesian fibration, A′ ↓ b′ → A ↓ p b′ has an adjoint. For f cocartesian the fibres are enough |
| C1 mates | **false for lax cells** | §2 |
| D9 lax transformations of right adjoints | **now unknown** | §2 |
| D22 | holds | §3.1 of the comparison was read by someone else |
| F10 Eilenberg–Mac Lane spaces | **a step was missing** | π₂(ΣK(G,1)) = G is outside the range of Freudenthal. It uses the multiplication of K(G,1), G abelian |

As more than two needed a change, I went on through the rest.

## 2. Mates of lax cells

The sketch of C1 said that units and counits are pseudo, so they pass a lax cell and no directed cell is left over. But the round trip also uses the square of the lax cell λ at the arrows η_x, and for a lax λ that square is directed.

**Counterexample.** Let l : I → ⊤, with right adjoint r = the point 1 of I. So η₀ : 0 → 1 is the arrow i. Let l′ and r′ be identities of Z, a : I → Z and b : ⊤ → Z.
- A lax cell λ : a ⇒ l ; b is: arrows λ₀ : a0 → b and λ₁ : a1 → b, and a directed 2-cell between λ₀ and a(i) ; λ₁.
- Its mate is a cell between r ; a and b, so only the arrow λ₁.
- Going back from λ₁ gives λ₀ := a(i) ; λ₁ with an identity as the 2-cell.

So for Z a 2-category with a 2-cell that is not invertible, mates are not a bijection. For pseudo λ the 2-cell is invertible, and the two agree. For 2-cells inside one given 2-category, as in the usual statement, interchange is invertible too, and C1 holds.

**D9** used C1 for lax cells. In a 2-category as target one can take mates square by square. What is not proved is a map between the object of lax squares of right adjoints and the object of oplax squares of left adjoints. So D9 is unknown. The proof of D8 in `../filtered-colimits-finality-lax-adjoints.md` §3, written at the same time, does not need this map and does not give it.

## 3. The other rows with a change

| Row | Change |
|---|---|
| A16 small object argument | the sketch is about objects of the kernel. Inside a category C it needs colimits of sequences in C and sources that are small for them |
| A24 Dold–Kan; E9 Int construction | functors out of a category given by its sets of arrows are needed. `../literature-rows-written-out.md` §4 has them only for one object, and names the general case as not written. Its owner is "List wanted results from the literature" |
| B5 homotopy coherent adjunction | extension from the free object on the data. The comparison with the usual free adjunction is unknown, as the row says |
| D12 join of ω-categories | the arrow has to stand between the two: a multimap (A, I, B ▸ X), as in the usual definition by A ⊗ I ⊗ B. With (A, B, I ▸ X) the triangles over the arrows of B point the other way, so this is another object. For (∞,1)-categories there is no difference |
| D24 | only the object is derivable. "Contractible" has to fail |
| E2 doctrinal adjunction | for monoidal 1-categories, and for n-categories with n fixed. For (∞,1)-categories the structure cells are no finite list |
| G16 coinductive structures | a globular type is a family over ℕ and not a last structure, and the object of all of them needs a universe |

## 4. Proposition D (gap D-1)

Row D18 rests on Proposition D of `../groupoid-on-the-right.md` §9, whose proof had a gap. The repair by induction on k (`../proposition-d-by-induction.md`) leaves one lemma open. While reading I found a proof by induction on cubes that does not need the lemma. It is now in §9 of that note, unread.

*The point.* (cells) needs the statement for all disks at once. The disk Dⁱ⁺¹ is made from Dⁱ ⊗ I, with the new direction on the wrong side for an induction. For the cubes Q_{i+1} ≃ Q_i ⊗ I ≃ I ⊗ Q_i, so C/Q_{i+1} ≃ (C/Q_i)/I, and the datum passes from T to T/I. The disks follow, because Q_i → D_i is an epimorphism.

## 5. How the two lists become one

`../wanted-results.md` §3.4 has the rule. That note is the list. A row from the literature enters it when it has a written proof that someone else read in full. Until then it stays in the comparison with its verdict.

## 6. Open items

| Item | Owner |
|---|---|
| D9: lax squares of adjoints, as one map | "Check the strict inner interchange proof" (item H of the comparison) |
| Functors out of a category given by its sets of arrows, for A24 and E9 | **written**: Theorem 6a of `../literature-rows-written-out.md`, unread. "List wanted results from the literature" |
| A reader for the new proof of Proposition D | the coordinator is asked to name one |
