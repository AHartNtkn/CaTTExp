# Round six, density revision

**Partial answer.** I get (COLL) in the coinductive ambient, for the mapping spaces specified in the question and the preservation test at every level. In arbitrary structures I get a pushout theorem for the crossing objects and their preserving maps. I do not get density at level three, a derivation of (COLL) from the eight items alone, or a countermodel.

## What is proved

1. **Ambient (COLL).** *Collages over the interval in the coinductive ambient* compares the two-colour enriched mapping space with the space of maps preserving both projection structures. For a free bimodule the crossing object is a double comma. The two free extensions recover exactly the map on generators. Realizing the free resolution works on both types of preserving maps separately, then on their intersection. This last step is needed to pass from a statement about bimodules to the particular arrow-object formula in the request.
2. **Abstract pushouts.** *Finite pushouts and what they detect at a crossing* proves that with fixed endpoints a pseudo pushout over the interval gives a pushout on crossing objects in each of the two categories of fibrations. The key is (A), which represents maps out of a crossing by extensions of a free fibration. Those extensions glue by descent. In particular, (COLL) for a given target is stable under these pushouts of sources.
3. **The two-point obstruction.** For two point fibres and crossing $Q$, changing $Q$ by $u:Q\to Q'$ using a pushout gives exactly $Q'$ as crossing. This gives a family of mapping tests that do hold without exponentiability. At $Q=I$ it recovers the maps with prescribed invertible comparison. It does not construct the map with the non-invertible generating comparison. At the walking retraction it likewise handles comparisons factoring through groupoids. In both cases the free fibration already realizes the identity of $Q$ as extension data. This alone cannot be used as an argument that the identity lifts to a map into $\Sigma Q$.

The finite checks in the accompanying Python file enumerate 91,025 candidate functions between crossings for commuting idempotent actions, finding 8,741 bimodule maps. They also check 33,023 interval retractions in 5,225 non-discrete finite posets with a fixed linear extension through size six. They are checks of special cases. They do not test the abstract eight axioms.

## Relation to the preceding request

The preceding request at <https://github.com/AHartNtkn/CaTTExp/blob/aef2586efec796d6db2eda1120f9610b9ee823b4/notes/conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md> asked about low cores. I have kept the three calculations for that version separately. They use that version's assumptions, in particular its globe family for the lifting argument.

* *Homs of an internal telescope, with both poles varying* verifies the varying-pole calculation by testing on preserving maps and first contracting finite rows.
* *Boundary comparisons by taking the principal cell of a prism* proves the boundary comparison with a separate coefficient for the test, and the unrestricted connected-boundary comparison. The separate coefficient keeps the two ends of the prism in a stage. The proof uses only the cocartesian half of descent.
* *From the top comparison to the lifting rule* proves the remaining kernel comparisons and the lifting rule for the term of that version. It corrects paths on the entire boundary before passing the constructor to a coequaliser. This gives an alternative argument to the independent low-core calculation now reported in the question.

These proofs use passing of cells **below** a cut. The new problem about density and the high cores asks for more. The implication to the lifting rules for all $T_k$ in the new request still requires the missing density theorem or another argument.
