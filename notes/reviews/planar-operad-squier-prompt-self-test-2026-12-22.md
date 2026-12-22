# Self-test of the outbox prompt planar-operad-squier (2026-12-22)

By the prompt's author, the thread "Settle chapter 8's multimap judgment". This is the first of the tests in `conjectures/README.md`. The two independent full tests are still owed, and the coordinator will assign them.

**Literature search** (arXiv API; web searches on Squier, operads, polygraphs and ∞-categories):
- *Closest result:* arXiv:2608.02529, *Rewriting and presentations of quasicategories*. It proves the ∞-categorical Anick–Groves–Squier theorem for categories presented by convergent rewrite systems, via K. Brown's simplicial proof in the Joyal model structure. With no critical branchings it gives Claim D for categories, not for planar operads. It is now cited in the prompt.
- *Strict and cartesian versions:* Guiraud–Malbos (2012, strict (ω,1)-polygraphs) and Malbos–Mimram (2016, cartesian term rewriting).
- *Coherence for categorified non-symmetric operads:* arXiv:2302.07391 (*Topological proofs of categorical coherence*) proves it by simply connected CW complexes. That is 1-truncated, which is not our case.
- *Result:* no planar-operad ∞-version was found, so the question is open as posed.

**Test 1: break the stated rules.** The prompt states no rule system, only definitions (free planar ∞-operad, cell attachment, presentation) and a theorem to prove. Nothing in them gives a point of 0, a filler between arbitrary parallel cells, or an `inv` mark.
- One risk is Q1's "iff". The direction from discrete operation spaces to acyclicity could fail if the strict free (ω,1)-operad has non-joined parallel cells that become joined homotopically. The prompt allows a counterexample, so the question stays well posed either way.

**Test 2: compare with the spec.**
- Claim D is what `slot-coherence.md` §2.6 (T2) needs. The prompt's presentations, with formal composites as boundaries, match §2.6's planar inv-computads with bare-head boundaries.
- The prompt's orthogonal case (Q2's special case, Q3) is exactly §2.5's conditions (R1)–(R3), with leaves matched by position.
- No side condition was dropped.

**Test 3: two presentations.** One context with a square written twice, joined by a filler, against one square: the prompt's Q2 covers both, since the filler kills the critical "pair" at the root. Two orientations of one inv rule give the same presentation. No disagreement.

**Test 4: chosen comparisons.** The prompt chooses no cells. Fillers are generators of the presentation, not choices made by a rule.

**Path grep:** clean, no repository paths.

**Relevance** (Anthony's rule, 2026-12-22):
- Q1 and Q2 decide whether §2.5's rewriting test, which is in spec §8.1 and in Agda, is sound.
- After §2.7, the gluing (C5⁺) no longer needs the rewriting form. So the question bears on the soundness of an adopted completeness clause, not on C5⁺.
- If the project drops the rewriting form, the prompt should be withdrawn.

**Verdict of the self-test:** ready for the independent tests, with the literature update applied.
