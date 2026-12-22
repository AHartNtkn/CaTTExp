# Fresh reading of `conservativity-reduction.md` §5″ and §5‴ (with §5′ as amended)

*Thread "Mechanize the naturality filler in Agda", 2026-12-22, at the coordinator's request, as a reader with no part in this line. The subject is the note at main 98b8d6be (PRs 1793, 1796, 1799, 1805, 1807), plus the closing of (R₂) in PR 1829 (§5 here). At the coordinator's request this reading stays on the combinatorial lemmas and the brute-force tests; "Check the strict inner interchange proof" reads the whole argument separately. The earlier checks are `reviews/conservativity-reduction-check-2026-12-22.md` (the first check) and `reviews/conservativity-reduction-rewrite-and-5prime-check-2026-12-22.md` (the second check). The finite claims were tested by brute force with `tools/researcher-checks/conservativity-prefixes-2026-12-22/`; everything else is argued by hand.*

## 0. Verdict

| Item | Verdict |
|---|---|
| Lemma T, both directions (§5″, converse PR 1799) | **Holds.** Brute force: the criterion and the ground truth agree on all 8490 prefixes of 1811 words (§1) |
| Lemma U, including locality | **Holds.** Brute force: no failure; locality has a one-line reason (§1) |
| Lemma CR (positional) | **Holds** given T and U (§1) |
| Items 1–4 (paths over one context) | **Hold** for (P)-steps |
| Item 5 (loops return occurrences) | **Holds for (P)-steps, top-dimensional occurrences.** Brute force: no path dependence. The order argument needs one sentence more (§2) |
| (S) and the claim that the excluded case "stays excluded" (§5′, §5‴) | **False as written.** (α ▹ 1_f) ; (1_f ◃ β) ≈ᵣ α ; β is a single (S)-instance (§3, **F1**) |
| Lemma N | **Holds**, and it is trivial |
| Corollary of Lemma N, moving boundaries | **Gap.** It needs the two arguments' comparisons to agree on the shared k-disk. In the scalar case they do not, and making them agree is the W2 gluing (§3, **F2**) |
| §5″ "several cylinders" (one map Cyl(Δ) → Γ⁺) | Does not cover the (S)-instances that F1 admits (§3, **F2**) |
| §5‴ (R₂) route, "each step relates parallel words" | **False for the relation as defined.** 22 to 36 of the (P)-steps per test context move the boundary, all of them unit steps that remove a whiskered identity (§4, **F3**) |
| (R₂) closed (PR 1829), Step 1 | Uses "a step relates parallel words" again (F3). Its join "needs Lemma U for the step's prefix inside τ(v)", but Lemma U does not give it: grafting a typable prefix of τ(v) into a presentation of w fails 29 times (§5, **F4**) |
| (R₂) closed, Steps 2–3 | **Step 2 is false when an atom has a written composite in its boundary.** The finest prefix of h ∗₁ (β ∗₀ γ), with h : k ⇒ f ; g, is the root alone, so β and γ are never variables of any presentation. That breaks the upward closure of S in Step 3 exactly in the case the note flags (§5, **F5**) |
| Application to C (§5‴) | Inherits F2 where a face change moves a boundary |

**What decides F1–F3** is whether (P) may relate words that are not parallel. Read literally, it may, and the second check says so ("A ≈ᵣ α holds alone"). Then F1 holds, and F2 and F3 are gaps. If (P) is restricted to parallel pairs, F1 goes away and F3's claim becomes true for (P)-steps. But whiskering units such as α ∗₀ 1_y ≈ᵣ α are then lost as term equalities, and the list of what the user keeps shrinks to match. §6 gives the repair I recommend.

**Conservativity is not refuted.** Lemmas T, U and CR, and the order argument, are sound. The gap is in how (S) and Lemma N's Corollary handle boundaries that move.

## 1. Lemmas T, U and CR

**The model tested.** A term is a globular CaTT word: atoms, identities 1_t, and composites a ∗ₖ b, where whiskering is the case of different dimensions. Boundaries follow the usual rules. A prefix P is an ancestor-closed set of internal nodes.
- *Ground truth for "P underlies a presentation".* Put a fresh disk at each leaf. Impose the typing equations of P's composition nodes and unify them. Fail if a variable must equal a written word. Then check that the quotient is a Batanin tree, by the recursive test on the 0-cell path and the hom-sets.
- *Lemma T's criterion.* At each composition node, compare the exposed k-boundary shapes of the two children. A cut leaf exposes a variable; an identity exposes its argument.

**Contexts tested.** Each runs up to word size 7:
- a loop (x, f : x → x, a : f ⇒ f);
- 2-dimensional scalars (x, a, b : 1_x ⇒ 1_x);
- whiskers (f, g : x → y, h : y → z, α : f ⇒ g);
- the first check's 3-dimensional scalar context (X, C, f : X → C, a, b : 1_f ⇛ 1_f).

Identities as factors and as values of top variables are included.

**Results** (`prefixes.py 7`):
- 1811 words and 8490 prefixes, of which 8272 are typable.
- Lemma T: criterion and ground truth agree on every prefix. This covers the converse: every prefix that passes the criterion gives a Batanin tree.
- Lemma U: every union of two typable prefixes is typable.
- `specific.py` reproduces the excluded word (α ▹ 1_f) ; (1_f ◃ β). Its typable prefixes are ∅, {root}, and {root, both whisker nodes} with the identities cut as variables. Refining either written 1_f is rejected by both tests.

**Locality, by hand.** Each node m of the boundary term T exposed by a child has a unique *producer*, a node of the child's subtree:
- for c = a ∗ₖ b with k < n − 1, the root of t(c) is produced by c;
- for a vertical composite, t(c) is t(b), so its nodes are produced inside b;
- for an identity, t(1_t) is t;
- for a whiskering, the lower factor is copied, so its nodes are produced by its own nodes.

The exposed prefix is then {m : producer(m) ∈ P}, and producers of ancestors are ancestors. So the map from prefixes to exposures preserves unions, which is what U's sketch says.

**Lemma CR** follows: the union of the prefixes is typable, and ρᵢ is read off from it. So do items 1–4. A word substitution between pasting presentations is typed, because boundary variables go to the refined boundary words.

**Minor point on the converse's proof.** The step "for j > k, s_j(a ∗ₖ b) = s_j(a) ∗ₖ s_j(b)" should read s′_j for whiskering, with the lower factor kept as itself, as in the boundary rule. The conclusion is unchanged.

## 2. Item 5

**Brute force** (`loops.py 5 8`):
- Each atom occurrence of a start word gets a token.
- A, U and D₀ steps are taken in both directions, only when the redex lies in the finest typable prefix, which is the test for being a (P)-instance.
- Tokens are carried along: D₀ duplicates the whiskered factor's tokens and its reverse merges them.
- Over 293 start words and 5610 words visited, no word is reached by two paths with different tokens on its top-dimensional occurrences.

**The argument needs one sentence more.** "An order-preserving bijection is the identity" needs a *total* order, since a poset can have automorphisms. Take the left-to-right order of leaves in the tree, which is total.
- On top-dimensional occurrences every step is a bijection: U deletes or inserts identities, whose atoms have dimension at most k < n, and D₀ duplicates only a factor of dimension at most j < n.
- A and D₀ keep the left-to-right order.

So the argument works with that order.

**Lower-dimensional variables.** The conclusion "the two ends are the same word over Δ" also covers lower-dimensional locally maximal variables, such as h in α ∗₀ h, which D₀ duplicates. For them the reason is different: two occurrences that D₀ can merge are glued by typing in every presentation (§1). So the variable at a lower position is fixed by the top ones. Please state this.

## 3. F1 and F2: (S) readmits the excluded case, and the comparison it needs is the W2 gluing

**F1.** Work in the first check's context Θ = (X, C, f : X → C, α, β : 1_f ⇛ 1_f). Put A := α ∗₁ 1_f = α ▹ 1_f and B := 1_f ∗₁ β = 1_f ◃ β. Then:
- A ≈ᵣ α, B ≈ᵣ β and 1_f ∗₁ 1_f ≈ᵣ 1_f are each (P)-instances. Their finest presentations type (`specific.py`), and the second check states the first.
- Take w̄ = x ;₂ y over D(3, 3; 2) = D³ ∨₂ D³, the pasting context of Lemma N. Let c be the shared 2-disk variable, and d₀, d₁ the outer 2-boundary variables.
- Put τ = (x ↦ A, y ↦ B, c, d₀, d₁ ↦ 1_f ∗₁ 1_f) and τ′ = (x ↦ α, y ↦ β, c, d₀, d₁ ↦ 1_f), with the same lower boundaries.
- Both are substitutions, since t(A) = s(B) = 1_f ∗₁ 1_f and t(α) = s(β) = 1_f. They agree up to ≈ᵣ pointwise, including at c, d₀ and d₁.
- So (S) gives A ; B ≈ᵣ α ; β.

The note's reasons for exclusion do not stop this:
- §5′ says that the case "would need one boundary variable of Δ with two values". (S) relates two substitutions, and c has the value 1_f ∗₁ 1_f in τ and 1_f in τ′. That is exactly what "agree up to ≈ᵣ pointwise, including at the boundary variables" allows.
- §5‴ says that the case is "a step whose pattern does not type over a pasting context, not a congruence". But Lemma N's Corollary, at the node ;₂ with both arguments moved, produces it as a congruence. The Corollary's own text says, "When Ξ moves u's boundary, the node's other argument must move too", and here it does: B moves to β.

The second check's argument against readmission changed one argument only, and that is not a substitution. Changing both at once is.

**F2: the comparison of this (S)-instance.** §5″ makes an (S) step "a map Cyl(Δ) → Γ⁺ … agreeing on shared boundaries".
- The pointwise comparisons are u_A : A ⇝ α and u_B : B ⇝ β.
- In A's pasting presentation, ā : p ⇛ q and the removed identity is 1 on t₁(ā). So u_A restricts at its target to the right unitor q ∗₁ 1 ⇝ q at q ↦ 1_f.
- In B's presentation, u_B restricts at its source to the left unitor 1 ∗₁ p ⇝ p at p ↦ 1_f.
- At c they give ρ_{1_f} and λ_{1_f}. Over the pasting presentations of A and B, these are instances of different coherences over D², so they are different terms. Any other step-generated choices agree with these up to higher cells, by contractibility over D².

So there is no map Cyl(D(3, 3; 2)) → Θ with these components. To get one, u_B has to be corrected by a cell λ_{1_f} ⇛ ρ_{1_f}. That cell exists only as a coherence over D¹ on f, after τ has identified p with 1_f. It is a gluing along a boundary that is a term, not a variable: the first check's W2. It is also the ingredient of Eckmann–Hilton.

Neither §5″'s contraction nor its Corollary covers this:
- the contraction attaches one Cyl(Δ) at free variables;
- the Corollary assumes the k-disk carries one cylinder.

I have not shown that the family becomes non-contractible. The natural test is a loop among A ; B, α ; α, B ; A, A ; A and B ; B (take β = α), whose comparisons each choose such a correction. I have not settled it. The first check's remark "the comparison still exists and is unique enough" was about one such instance, not about loops among them.

**Lemma N itself** holds. Every composite a ∗ₖ b is (x₁ ∗ₖ x₂)[τ] over D(m, n; k), and that is a Batanin tree; the brute force confirms that {node} with both children cut is always typable. The gap is in the Corollary's moving-boundary sentence. It should read: "the node's other argument must move by a comparison that restricts, on the shared k-disk, to the *same* cylinder as Ξ". Then it must be said when such a comparison exists. In the scalar case it does not, strictly.

## 4. F3: steps that move boundaries (§5‴, (R₂) route)

The route says that a step inside τ(v) lifts through the nodes above it "with the other argument and the shared k-disk unchanged. The cylinder there is reflexive, because the step is between parallel cells."

For the relation as defined, this is false. A unit step that removes a whiskered identity changes the boundary. For example, α ∗₀ 1_y : f ; 1_y ⇒ g ; 1_y is not parallel to α : f ⇒ g. `parallel.py 5` counts the (P)-steps up to size 5 whose two sides have different boundaries:

| Context | (P)-steps | Steps that move the boundary |
|---|---|---|
| loop | 40 | 22 |
| 2-dimensional scalars | 42 | 24 |
| whiskers | 46 | 16 |
| 3-dimensional scalars | 62 | 36 |

All of them are unit steps on whiskered identities. A, D₀, identity distribution, and units at the top composition level k = n − 1 do keep boundaries.

So the route works for those steps, but not for whiskered units. Lifting a whiskered unit step through a node moves the shared k-disk and needs the sibling to move: the F2 situation again. The level induction of (R₂) therefore inherits F2.

## 5. Application to C (§5‴)

The argument for P(u), Tr_n and Desc^μ is "a change of a face is a composite of (S)-comparisons, one at each node above that face". It is fine when the face's comparison keeps its boundary. When it moves the boundary, each node above needs a matching sibling comparison (F2). In leg types the sibling is a leg, and the note says its cylinder is the transport cylinder of §3.5. That cylinder has to agree on the shared k-disk with the face's comparison. This is the same condition as F2, so it should be stated as a hypothesis or proved there.

## 5′. (R₂) as closed in PR 1829

**F4: Step 1's join is not given by Lemma U.** Step 1 joins "the naturality cell along a lifted step" to the lifted step. It uses a coherence over Δ "with one step context attached at v", which "needs Lemma U for the step's prefix inside τ(v)". Lemma U is about prefixes of one word. Here the claim is a *graft*: for a typable P of w with leaf v, and a typable prefix Q of τ(v) that contains the step's redex, P ∪ v·Q should be typable.

`atoms.py` tests every such pair up to size 6:

| Context | Grafts | Untypable |
|---|---|---|
| loop | 734 | 0 |
| whiskers | 616 | 0 |
| 2-dimensional scalars | 487 | 8 |
| 3-dimensional scalars | 1005 | 8 |
| composite boundary (below) | 1203 | 13 |

The failures are all of one kind: Q exposes a written word in v's boundary while v's neighbour is cut there. For example, in a ∗₁ 1_{1_x}, refining the identity exposes 1_x against a's target variable. Attaching the step context at v then glues along a term, not a variable. That is the first check's W2, and the case of F2.

Lemma U does give the graft when the step keeps v's boundary *as exposed*: Q exposes nothing new on v's boundary. Lemma T is then satisfied at the node above v. So Step 1 needs that hypothesis, and F3 shows that it fails for unit steps on whiskered identities.

Step 1 also restates "the other argument and the shared k-disk stay fixed, because a step relates parallel words", which F3 refutes.

**F5: atoms below unrefinable leaves (Steps 2 and 3).** Step 2 says: "Prefixes never enter atoms. An atom leaf contributes its boundary as variables, so by Lemma T's agreement condition every neighbour is cut there too. So the moving variables S … are variables of every presentation along the path."

The second sentence is right, and it has a consequence the note does not draw. A neighbour that is *cut* there may be a word leaf that can never be refined, and the atoms inside that leaf are then variables of no presentation. Take the context
- f, f₂ : x → y and g, g₂ : y → z, with k : x → z;
- h : k ⇒ f ; g, a 2-cell whose target is a written composite;
- β : f ⇒ f₂ and γ : g ⇒ g₂.

Put w = h ∗₁ (β ∗₀ γ).
- h's target is exposed as a variable.
- Refining β ∗₀ γ exposes f ; g there.
- So the finest typable prefix of w is the root alone (`atoms.py`), and β and γ sit inside the word leaf β ∗₀ γ in every presentation.
- Over the composite-boundary context, 8 words up to size 6 have such a composite leaf in their finest prefix. The other four contexts have none, because there all atom boundaries are variables or identities.

Now let γ be a head atom whose type moves, so g moves, and with it h's target. After abstracting heads (step (A)), h's boundary is the written word f ; g. That is exactly the case the note flags: "a moving boundary … shared by a head atom and a word leaf".
- Step 1 pushes the cylinder of β ∗₀ γ down to γ.
- But γ is not a variable of Δ*, and Step 2's claim fails.
- The upward closure in Step 3 then needs the word leaf β ∗₀ γ itself in S, with a word-level cylinder. That is what Step 1 removed.

The construction of J has to allow cylinders at unrefinable word leaves, glued to atoms' cylinders along written boundaries, which is the W2 gluing again. Alternatively, it needs an argument that such leaves never carry moving types.

**Upward closure with variable boundaries.** In the four contexts whose atom boundaries are variables or identities, no finest prefix has a composite leaf. There Step 2 holds in the tests, and S is upward closed for the reason given.

## 6. Recommended repair

Define (S) on comparisons, not on values: w̄[τ] ≈ᵣ w̄[τ′] when there is one map Cyl(Δ) → Γ⁺ whose components are step-generated comparisons, from τ at end 0 to τ′ at end 1. Then:
- F1 is excluded. The only candidates at c are ρ_{1_f} and λ_{1_f}, up to higher cells over D², and they differ, as computed in §3.
- §5″'s contraction applies as written, since its input is exactly such a map.
- Lemma N's Corollary holds with the hypothesis added in §3.
- (R₂)'s lifting of a boundary-moving step needs a sibling comparison with the same restriction. Where none exists, the step does not lift, and the relation simply does not contain the lifted pair. This is consistent, and it is the intended exclusion.

Two costs follow:
- ≈ᵣ is no longer defined by values alone, so deciding it involves the comparisons. That is still finite for words: the candidates on a boundary word over a pasting context are unique up to higher cells, so agreement on shared k-disks can be checked by comparing which coherence each one is an instance of.
- §5′'s list of what the user keeps should say that whiskered units hold as term equalities only where no neighbour's composability uses the deleted identity. That is already its intent.

The alternative is to restrict (P) to parallel pairs. It is simpler, but it loses α ∗₀ 1_y ≈ᵣ α and every whiskered unit inside a word.

## 7. Owners

F1–F5, the sentence for item 5 (§2) and the minor fix to the converse's proof (§1) go to the note's author, "Settle what the surface may identify".
