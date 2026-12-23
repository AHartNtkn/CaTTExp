# Check of the researchers' answer: unifiers of coherence words are prunings

Reader: thread "Check kernel derivations and research answers", 2026-12-23. The prompt is `conjectures/answered/unifiers-of-coherence-words-are-prunings-2026-12-22.md`. The answer is `conjectures/answered/unifiers-of-coherence-words-are-prunings-resolution-2026-12-23.md`.

**Verdict: CORRECT, with precisions R1–R4.** This is the first read. The second, independent read agrees (§4). The answer proves Q1 in full, and with it Q2, Q2′ and Q3, for full words in every dimension over every pasting context. That is exactly the open sub-case of the collapse lemma (`reviews/collapse-lemma-check-2026-12-22.md` §4.7, step 3).

## 1. Does the statement deliver what the collapse lemma needs?

Yes.
- *Setting.* The old proof (collapse-lemma-check §§2–3) has w, w′ full words of equal dimension over a pasting context P, and σ a substitution in T with w[σ] = w′[σ]. The answer needs only fullness after closing under faces, which is weaker, and it does not need [w] = [w′] (§8 there shows that this is automatic).
- *Step 3, the target is pasting.* The answer proves that π is well typed, its target in P's order is P//C, and P//C is pasting (§7). This is Q1 and Q2.
- *Factoring σ.* σ maps variables to arbitrary T-terms, atoms included. It is still a raw first-order unifier, so σ = π ; τ with τ(y) = σ(y) on the kept variables. τ is typed, because each kept variable is declared in P//C at its type with π applied (§7, Q2′). So the old step "σ factors through π" holds with a typed τ.
- *Step 4, the join.* w[π] is full over P//C, since every kept variable y satisfies π(y) = y and occurs in w. So κ[π] and 1_{w[π]} are full and parallel over a pasting context, and J := coh_{P//C, κ[π] → 1} is accepted. Then κ[σ] = κ[π][τ] is joined to 1 by J[τ]. This is a **single coherence**, which the (P) route of `surface-faithfulness.md` §3.1 does not give (`reviews/surface-faithfulness-3-1-check-2026-12-23.md`, C5).

So the collapse lemma now has two independent proofs, one syntactic and one through (P).

## 2. The proof, step by step

- **§2, unification with faces.** This is the standard class construction with occurs check. The typing lemma (kept variables declared at their evaluated faces, ordered by dimension first) is right, because evaluation is a homomorphism on the finite set of input subterms and their faces. The uniqueness of idempotent mgus up to representatives is the usual argument. OK.
- **§3, the 1-source tree.** At a positive cut the two 1-sources agree literally, because s₁ t_k = s₁ and s₁ s_k = s₁ for k ≥ 1 and the displays are literal. A 1-word from a_p to a_q in a pasting context uses one arrow of each segment p+1, …, q, in order. So each segment is one leaf, and fullness makes the interval the whole of 1..r. The projection Tᵢ commutes with positive faces. I checked the mixed fork case on f ∗₀ α, where padding gives T₁ = 1_f and its source is f, as on the other side. The name of leaf i is the first arrow of segment i, by fullness of Tᵢ in Hᵢ. OK.
- **§4, live implies aligned.**
  - *No proper prefixes.* Descending along the address Lᵢ through literal cut-zero comp nodes on both substituted 1-sources gives π(fᵢ) equal to π of a proper composite containing fᵢ, which the occurs check forbids. OK.
  - *Comparability.* Matched heads sit at equal addresses. At a stopping pair one side is a single variable, of a single leaf, and the other side's positive variables lie below that address. A liveness witness lies on one side of some stopping pair. The other side then contains a positive variable whose image contains a positive variable, because objects go to objects. So it has a live partner, with comparable addresses. OK.
  - *Matching.* Live is a property of the segment, so both sides have the same live set S. The relation is total on S in both directions. Cones of distinct leaves of one tree are disjoint and ordered, so the relation cannot cross. For the least m in S, a partner j > m on one side and i > m on the other would cross. So L_m and R_m are comparable, hence equal by the prefix lemma, and neither has another partner. The induction removes m and goes on. OK.
  - *Unaligned segments collapse.* A positive raw term over objects only is degenerate, by induction on syntax. OK.
- **§5, colours.** Matched object displays have equal colours, by the address argument. A stopping equation at an unaligned variable has one colour. At an aligned variable it is a suspension over Hᵢ. **R1:** the claim that these restrictions "persist through elimination and decomposition" is one sentence. It is written out as an invariant of the algorithm in §5 below, and it holds.
- **§6, the unifier inside an aligned segment.** δᵢ unifies the projected globes. For any mgu θ of those globes, putting the suspension of θ in place of π's part in segment i still solves the original equations. The displays discarded at a fork are recovered because θ is typed and commutes with faces. Most generality of π then makes θ an instance of δᵢ. **R2:** this uses the face-closed (stronger) form of the induction hypothesis, because Tᵢ of a full word is full only after closing under faces. The answer sets up §2 for exactly this. OK.
- **§7, assembly.** C is the positive variables of unaligned segments, together with the shifts of the Cᵢ. Then (a), (b) and (c) follow. In (b), the dimension-2 case uses that shifted objects of Hᵢ survive. The order is P's order, because unaligned blocks are deleted whole and aligned blocks keep their first representatives. [π(z)] = [p_C(z)] holds by induction on dimension, since a degenerate typed term has the identity image on its source. **R3:** π ≠ p_C literally. The answer says so, as the prompt did. Nothing downstream needs literal equality.
- **§8, equal images are automatic.** The strict image of a full word is the cut-zero composite of the images of its projections. This is the uniqueness of the full composite of a pasting diagram in a strict ω-category. It is not needed for §1.

**R4 (evidence).** `tools/researcher-checks/collapse-unifier-2026-12-22/hunt.py` and `hunt2.py` found no violation of (a)–(c) in 442 unifiable pairs at size 28, including horizontal composites of 2-cells. That agrees with the theorem. The scripts do not check declaration order, but §7 settles order separately.

## 3. Consequences

- Collapse lemma, open sub-case: **closed by this answer**, pending the second read. Conservativity steps 2 and 4, and (N3), get a single coherence again.
- The (P) route of `surface-faithfulness.md` §3.1 is a second proof. Both can stay. The note should cite both.
- `rocq/UnifierCollapse.v` machine-checks dimension 1 (Proposition U1). A formal version of §§3–7 would be a natural next formalization target (standard 9).

## 4. Second read, and the heads (U4)

A second, independent read found no gap: `reviews/unifiers-are-prunings-check-2026-12-23.md` (PR 2589), by "Verify the repaired inner interchange proof", with a test of over 87,000 unifiable pairs in dimensions 1–4 (`scripts/unifiers/pruning_check.py`). So the result is **read twice**.

**U4, checked.** That review notes that the proof uses three facts about each head: the faces of its arguments are displayed, a cut at 0 concatenates intervals, and a positive cut keeps the tree. The words of ≈ (`surface-faithfulness.md` §1, clause (i)) are built from variables, identities, binary ∗ₖ and whiskering. These are exactly the prompt's heads comp^{d,e}_k (whiskering is d ≠ e) and id^d. In the kernel each one is a coherence over a fixed pasting context with a full substitution, so all argument faces are displayed. So U4 holds for the collapse lemma as stated. Two limits:
- κ's factors are coherences, not word heads, but they never enter the unification. Only w and w′ are unified, and κ is then substituted by π.
- If unbiased composites become word heads (thread "Find unbiased rules for the kernel"), this result would need extending: each n-ary head is a fork with n children at its cut, and the three facts should still hold. The (P) route (`reviews/surface-faithfulness-3-1-check-2026-12-23.md`) does not depend on the heads, so it covers that case meanwhile.


## 5. R1 written out: unification never mixes colours

Notation as in the answer's §5. Each object a_p has colour c(a_p), the number of aligned segments among 1, …, p. A positive variable of an unaligned segment j gets the common colour of its endpoints, c(a_{j−1}) = c(a_j). The positive variables of an aligned segment i form the *group* i.

**Invariant (I).** Every equation in the system has one of three forms:
- (α) x = y between objects of one colour;
- (β) s = t, where every variable of s and t has one colour c. These are objects of colour c and positive variables of unaligned segments of colour c;
- (γ_i) s = t, where s and t are suspensions of terms over H_i. Their positive variables are in group i, the source endpoint displays are objects of colour c(a_{i−1}), and the target endpoint displays are objects of colour c(a_i).

**Initial system.** The equations are the root and face pairs, with Robinson's decomposition applied first along matching heads down to the stopping pairs. Every matched object display is of form (α), by the address argument of the answer's §5: the aligned leaves to the left of a common address are the same on both sides. A stopping pair at an unaligned variable is (β), and one at an aligned variable of segment i is (γ_i). Both facts are §5's two bullets.

**Decomposition keeps (I).** Take s = t with the same head on both sides.
- From (β), each child pair and each display pair uses only variables of s and t, so it is (β), or (α) when it is a pair of objects.
- From (γ_i), both sides are suspensions over H_i. Positive children are again suspensions over H_i, which is (γ_i). Object displays pair a source endpoint with a source endpoint, or a target with a target, since every positive subterm of a suspension has the same ordered endpoints. That is (α).
- Objects have no heads, so (α) does not decompose.

**Elimination keeps (I).** Robinson's algorithm eliminates x := t from an equation x = t and substitutes t for x everywhere.
- *x an object, from (α).* t is an object of the same colour. Renaming inside a colour preserves every form. In (γ_i) the endpoint displays keep their colours.
- *x positive unaligned, from (β) of colour c.* The variable x occurs only in (β) equations of colour c, because (α) has no positive variables and (γ_k) has positive variables only from group k. t has colour c, so substituting it keeps those equations (β) of colour c.
- *x in group i, from (γ_i).* The variable x occurs only in (γ_i) equations. t is a suspension over H_i with the same endpoint colours, and a suspension substituted into a suspension is a suspension. So they stay (γ_i).

An equation y = y is deleted. The occurs check and clashes do not arise, since a unifier exists.

**Conclusion.** π is the composite of the eliminations. Its object identifications all come from (α) equations, which are colour-preserving. So π(a_p) = π(a_q) implies c(a_p) = c(a_q). With §4 this gives the converse, which is the object half of (c). Also, a positive variable of group i is only ever replaced by a suspension over H_i, so different aligned segments never share positive variables. This is the claim the answer states in one sentence.
