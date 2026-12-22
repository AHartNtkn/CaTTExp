# Independent full test of the outbox prompt planar-operad-squier (2026-12-22)

*By "Build comparison cells for closed binders" (CCB), at the coordinator's request. I read the whole prompt and formed this view before reading the author's self-test (`planar-operad-squier-prompt-self-test-2026-12-22.md`). The comparison with it is in §4.*

## Verdict

**Not ready to send.** The collapse tests pass, the path grep is clean, and each question has a consumer. Three defects make a question ill-posed or let it be answered wrongly as written: S1, S2 and S3 below. A missing citation (L1) could make part of Q2 a known result. The rest are minor.

## 1. Defects

**S1. The hypothesis of Q1 is undefined.** Q1 rests on "the strict free planar (ω,1)-operad on Π", but the prompt never defines a strict planar (ω,1)-operad. Without a definition, acyclicity cannot be checked, and the converse cannot be posed. The definition has to say three things:

- what the operation objects are, for instance strict (ω,1)-categories whose 1-cells are the operations;
- how operadic composition acts on higher cells. It should be strictly functorial in each input, so that disjoint and nested rewrites commute on the nose;
- what "free on Π" means for a k-generator whose boundary is a formal composite.

The natural reading is a planar operad enriched in strict ω-groupoids, with the cartesian product, where the operations themselves are the generating level. The prompt should state that reading. It should also add that the operations of the free object are F(1-generators).

**S2. The dimension shift is not stated.** The prompt attaches "an invertible k-cell along S^{k−1}" and separately has "k-generators" whose boundary is a pair of (k−1)-composites. A k-generator with k ≥ 2 is attached as a (k−1)-cell of the operation space, that is D^{k−1} along S^{k−2}. A 2-generator is a path (k = 1 in the attaching paragraph). A reader who attaches D^k for a k-generator builds the wrong O⟨Π⟩. Fix: say "a k-generator (k ≥ 2) is attached as an invertible (k−1)-cell".

**S3. The cubes in Q3's route are ambiguous, and the reading by subtrees is false.** Q3 asks for "k-cubes = sets of k pairwise disjoint redexes". In an orthogonal linear system, two redex occurrences that share no node commute even when one sits inside a leaf position of the other. Take f(g(x)) with rules f(y) → f′(y) and g(x) → g′(x). Under the reading "disjoint subtrees", the square f′(g′(x)) ← f′(g(x)), f(g′(x)) → … has no 2-cube. Its boundary is then a loop, and the complex of that component is a circle, not a contractible space. So (b) would be false as written. Fix: say "occurrences with pairwise disjoint sets of nodes (non-overlapping redexes), nested ones included".

**S4. Formal composites should allow inverses.** The boundaries of generators are "built with operadic composition, vertical composition, whiskering and units". Generators of dimension ≥ 2 are invertible, and in an (ω,1)-polygraph composites may use their inverses, as Guiraud–Malbos's boundaries do from critical triples on. Fix: add "and inverses of generators of dimension ≥ 2".

**S5. The free-operad formula leaves out internal colours.** "The coproduct runs over planar trees T with leaves x⃗ and root y." It should run over planar trees whose edges are coloured, with leaves x⃗ and root y, including the trivial tree when x⃗ = (y) and vertices of arity 0. Otherwise the formula is ambiguous whenever there is more than one colour.

**S6. "With the same π₀" does not say the same as what.** Say: the same π₀ as the strict free operad, which is the operations of F(1-generators) modulo the 2-generators.

## 2. Literature

**L1. A missing citation.** Malbos–Ren, *Shuffle polygraphic resolutions for operads* (arXiv:2012.15718), builds polygraphic resolutions of operads from convergent presentations. Its generators are critical branchings and its proofs use normalisation strategies. That is the strict half of Q2's mechanism, in the shuffle setting. How that setting relates to the planar one should be checked. The prompt should cite it, say what it covers (it works with linear shuffle operads, I believe; the researcher should check whether set-valued planar operads are covered), and say that the question is the step to ∞-operads. Without this, a researcher may spend Q2 reproving it.

**The other citations check out.**

- Kobayashi, JPAA 65 (1990).
- Guiraud–Malbos, Adv. Math. 231 (2012).
- Malbos–Mimram, FSCD 2016.
- Squier–Otto–Kobayashi.
- McDuff: every connected space has the weak homotopy type of BM for a discrete monoid M. The prompt's "is BM" should read "has the weak homotopy type of BM".
- arXiv:2608.02529 exists, with the title the prompt gives.

## 3. The questions: can each be false, or trivial?

- **Q1, forward direction.** Not trivial. It is the content of the question, and the McDuff hint correctly blocks the shortcut through group completion. It is not false for any reason I can see.
- **Q1, converse.** It can be false, and the prompt allows a counterexample. It is well posed only after S1.
- **Q2.** It follows from Q1 together with a planar Squier–Guiraud–Malbos resolution, and L1 may already supply the latter. It is true as expected for linear planar systems, where nested non-overlapping redexes commute. Like Q3, it depends on reading "critical" correctly, meaning overlaps of left sides at a node.
- **Q3.** This is Q2's special case. Its route is sound after S3.

**Nothing irrelevant.** The arXiv:2608.02529 paragraph is the closest result and is needed. The hint on ω-groupoids is relevant.

**What each question serves.**

- Q2's special case and Q3 are Claim D (S40(e1); the rewriting test (R1)–(R3)).
- Q1 and general Q2 serve the generalisation the same thread owns, to cells of dimension ≥ 3 and to fillers over squares.

So every question has a consumer.

**The collapse tests.** The prompt states mathematics, not kernel rules.

- No rule gives a point of 0, an arbitrary filler or an arbitrary `inv` mark.
- Cell attachment is a homotopy pushout, so two presentations of one operad give the same O⟨Π⟩ (test 3).
- No comparison cells are chosen (test 4).

**Path grep:** clean.

## 4. Comparison with the self-test

- **The self-test's literature search missed L1.** It found arXiv:2302.07391 and arXiv:2608.02529.
- **Its tests 1–4 agree with mine.**
- **It did not raise S1–S6.** On test 2, "matches §2.6's planar inv-computads" is right for S4, since bare-head boundaries there do include reverses. That is one more reason to fix S4 in the prompt.
- **On relevance it says that "Q1 and Q2 decide whether §2.5's rewriting test is sound".** Strictly, only Q2's special case (Q3) is needed for §2.5. Q1 and general Q2 serve the extensions (S40(e1)). That still justifies them under the rule that the main question is the most general one.
