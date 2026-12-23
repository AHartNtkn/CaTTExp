# Check of `reviews/g-loops-structure-2026-12-22.md`, its smallest instance, and (G-U) (ledger S66(c))

*Thread "Build comparison cells for closed binders", 2026-12-22. Version checked: PR 2373. Argument level, by hand.*

## Verdict

1. **Lemma W holds.** It is follow-up §3.1 read on the fibre over a fixed point.
2. **Lemma S holds at sketch level, with two fixes** (S-1, S-2 below). Its consequence for the scalar counterexample is right. It is better than PR 2368's argument: at γ(w) = a ∗ a it gives a **kernel** null-homotopy, the γ-instance of G1 at the generic diagram, not only one in the models.
3. **The claim about the mgu step is right.** Shape(R)[π] keeps the legs of collapsed variables as free cells, so HSS over Shape(R/π) is cited for the wrong context.
   - The same remark applies to `hss-quotient-cylinders` §0 item 2 ("a collapse of index cells collapses the whole prism"). A substitution does not collapse the prism.
   - It does no harm to Theorem P there. Theorem P covers any Γ, and the free Φ_k are inverted cells of S(Γ).
4. **The smallest instance does not fail** (§2). Its loop lives over the generic Cone(f, α) and is null by G1.
5. **(G-U) is closed for every index whose endpoint graph is acyclic** (§3). Each separator shift is localised, and its collapsed variables are not coned in the local scheme. That leaves one case open, a collapsed variable that occurs both in the emptied block and as the leg of the separator. That case needs a variable to occur twice in one index word, so it arises only for cyclic indices. For those I give the reduction but not the proof.

## 1. The note's lemmas

**Lemma W.** Each elaborated step is c[σ], with c ≈ 1 at its scheme by clause (ii), so the chain comes with a path to the identity in V_∞. Two chains with the same ends are vertices of the same contractible homotopy fibre (follow-up §3.1), so they are joined. The remark that ℓ has no path to the identity is the right reason why ℓ is not a counterexample. **Holds.**

**Lemma O.** This is F-a of `hss-cylinders-and-cocone-gap-check-2026-12-22.md` §1, the invariance of the list of top factors in D₀-normal form, applied to P-values. I agree that it needs a full proof for every admissible Π (convention (C)). The mechanical test the note proposes is the right next step.

**Lemma S.** The proof is right in outline. Two fixes:
- **S-1.** "Unit word" must mean *a word ≈ 1*, not only an iterated identity. γ may send a variable to a coherence, and that empties a block just as well. Then γ = γ̄ ∘ π_γ holds only up to ≈ at those variables. Lemma W absorbs this, but say so.
- **S-2.** "The separators' arguments change only by ≈" is used after γ, but the lifted chain q′ needs it at π_γ. That is Lemma S again, at the arguments, which have lower dimension. So the proof is an induction on dimension. Say so.

**The scalar consequence.** At γ(w) = a ∗ a, π_γ is the identity. So q is joined (Lemma W) to Φ_γ of a generic chain, and λ ≃ Φ_γ(λ^gen), which is null by G1 at the generic diagram. This holds in the kernel.

**Lemma E.** It holds. A leg-cell has a source and target that contain a leg, out of the apex, so it is never an endo-cell of an identity. The braiding needs two endo-cells of an identity. One might expect a mixed case, a leg endo-cell e : p_z → p_z against a scalar θ̃ of 1_{p_z}. But ≈ has no move relating e ◃ θ̃ to θ̃ ▹ e, so no ≈-loop arises from it.

## 2. The smallest instance

The setup:
- Index Γ = (f : x → y, α : g ⇒ h : y → z, k : z → t), with the step κ : f ◃ (α ▹ k) → (f ◃ α) ▹ k and π : k ↦ 1_z, t ↦ z.
- Shape: Cone(Γ; c).
- The values differ by the position of the separator relative to the block {k}: I(p_f, α ▹ k) on one side and I(p_f, α) ▹ k on the other.
- The rest of P(w) and P(w′) (the legs p_x, p_y, p_z, p_t, p_g, p_h, p_α, p_k and their whiskers) is the same list on both sides, by Lemma O.

**Localising.** By G1 at the generic diagram, p_κ is joined to C whiskered by the common part. Here C is the comparison between I(p_f, α ▹ k) and I(p_f, α) ▹ k, taken in the subshape Σ := Cone((f, α); c) ∨_z k. In Σ, k is attached at z and is *not coned*. Σ has an acyclic endpoint graph, so HSS gives C there. By Lemma W, q is joined to the local U-chain U, from I(p_f, α ▹ 1) through I(p_f, α) to I(p_f, α) ▹ 1, whiskered by the same common part. Whiskering preserves joins, so λ ≃ (C[π] ; U⁻¹) whiskered.

**The local loop.** Σ[π] = Cone((f, α); c), the **generic** cone over (f, α), because k carries no leg in Σ. C[π] ; U⁻¹ is a loop at a value of the cone action, P((f ◃ α) ▹ 1) over (f, α), with fixed type. G1 at the generic diagram (f, α) makes it null.

p_k does not occur in the local scheme. It occurs only in the common whisker, so its freeness after π (the note's §3 observation) does not matter here. **The smallest instance holds.** No pair of terms identified by the surface and distinguished by the kernel comes from it.

## 3. (G-U) for every shape

The argument of §2 works in general, as follows.
1. **Decompose q.** By Lemma S, q′ at π_γ is a chain of ≈-moves at the generic diagram and of shifts. A shift moves a separator S_i = I(p_{a_i}, θ_i) past a block B_i whose index variables π sends to units, and whose legs are none, since otherwise π(B_i) would not be empty. By Lemma W, q is joined to q′[γ̄] in this form.
2. **Decompose p_κ.** The intermediate terms of q′ are π-images of generic terms. Between consecutive ones there is a generic comparison: either the generic ≈-move, or C_i, the coherence between S_i B_i and B_i S_i in the local subshape Σ_i. Σ_i consists of the legs of the variables of S_i, the index variables of θ_i and B_i, and nothing else coned. By G1 at the generic diagram, p_κ is joined to the composite of these. So λ ≃ ∏ᵢ (C_i[π] ; U_i⁻¹), whiskered, with U_i the local ≈-chain of the shift.
3. **Each local loop is null when B_i contains no variable whose leg is in Σ_i.** Then π acts on Σ_i only on variables that are not coned in Σ_i. So Σ_i[π] is the generic cone over what remains, and G1 nulls the local loop, exactly as in §2.
4. **When can B_i contain such a variable?** Only if some variable b occurs in the block B_i and also among the legs of S_i: b = a_i, or b is a boundary variable of a_i. Then b occurs twice in the index word w, once where its leg is used and once in B_i. In a composable index word that needs a cycle in the endpoint graph of the index. **So for indices with acyclic endpoint graphs, (G-U) holds.** That covers every pasting index and every index of the existing (G) checks.
5. **The cyclic case.** If b occurs in both places, Σ_i[π] contains the free endo-cell p_b. The local loop then lives in Cone(Σ_i-index)[b ↦ 1]. This is the only place where the combination with PR 2368 is needed.
   - *A plan:* do the same localisation in the cylinder shape. There p_b is not inverted, but Φ_b is. Read the loop under r. By Lemma F its word part becomes word conversions of γ(w), and its p_κ part becomes κ conjugated by u's (§4 step 3 of `hss-quotient-cylinders`).
   - That needs a cone form of Theorem P, (G1_γ), at a unit collapse of a cyclic index. I have not proved it.
   - By Lemma E the free p_b is not a scalar, so the mechanism of ℓ is not available. This supports the expectation but is not a proof.

## 4. What changes

- (G) for Cone, Tr_n and Cocone holds at every γ for indices with acyclic endpoint graphs. The argument is a kernel argument given Lemma O, by Lemmas W, S and the localisation of §3. Desc^μ follows through the R_μ route.
- The open residue is the cyclic case of §3 item 5. It is a statement about one local scheme with a variable used twice.
- Row 7 of §11 and the mgu text should cite Shape(R)[π] with free legs, not Shape(R/π).

## 5. Addendum: after `g-loops-lemma-o-2026-12-22.md` (PR 2384)

The author's follow-up corrects Lemma O. (D₀) changes the number of interchanger heads of P-values. Lemma T and Corollary T replace it, and Lemma S reduces to (AA) on aligned whiskers. This changes §§1 and 3 above as follows.
- **S-1 and S-2 are subsumed.** Corollary T aligns the positions, and (AA) is the induction on dimension that S-2 asked for. The PR 2368 check's F-a is not affected. It is about the factor list of the ≈-chain q between P-values, and two ≈ values have the same heads by Corollary T.
- **§3 depends on Lemma S.** So it holds wherever (AA) does, which by the author's Proposition C means at Π-choices that follow one whiskering convention.

**Test 1: can Example X be realised?** Not with Π that depends only on its head (Q, B) and P defined by structural recursion on (NF). The argument:
1. By Corollary T, aligned top atoms of P(w)[γ] and P(w′)[γ] have the same heads. So aligned coherence atoms come from the same Π(Q, B), with ≈-related substitutions, and their internal whiskers are the same term substituted.
2. Aligned leg atoms take their whiskers from P's recursion on subwords. Along (A) and (D₀) those whiskers change by (A) and (D₀) at lower dimension, as in §1 F-a of the PR 2368 check. That never introduces an interchange of two index cells. Clause (ii) removes only trivial coherence atoms, and those do not occur aligned with non-trivial ones.
3. So whiskers h and h′ can face each other only if P's rule for some *derived* constructor disagrees with the ≈-definition of that constructor. An example would be P(α ∗₀ β) built in the h′ order, while the sesquicategorical normal form *defines* α ∗₀ β as h = (α ▹ g) ∗₁ (f′ ◃ β). That is a mismatch in how P is defined, not a freedom of an admissible Π.

So Proposition C's condition is met automatically when P is defined by recursion on (NF) and respects the definitions of derived composites. I recommend stating it that way in spec §5.4.2, rather than as an extra admissibility condition on Π.

This is an argument, not the finite search the author asked for. Test 2, an enumeration at the spec §5.4.2 choices up to dimension 3, is still worth running mechanically. It belongs with (NF), whose owner is "Settle what the surface may identify".

**Status of (G) at non-generic γ after both notes.**
- For indices with acyclic endpoint graphs and P by recursion on (NF), (G) holds by kernel arguments: Lemmas W, T, (AA) via Proposition C, and §3's localisation. The inputs are (NF) and G1 at the generic diagram.
- Cyclic indices are the open residue, as in §3 item 5.
- **No counterexample to the surface is known.**

## 6. Addendum: (LF) (spec §5.4.2, PR 2392) and (NF′) (PR 2386)

**The smallest instance under (LF).** The local scheme of §2, (p_f, α, k), has no side-by-side pair of top cells. So (LF) does not change the chosen cells there, and §2's conclusion stands: the loop is null.

**Does (LF) survive substitution?** Yes, in the sense that Proposition C needs.
- (LF) is a property of a chosen cell *over its scheme Q*. A substitution σ acts only on the arguments and leaves Q alone. So the substituted cell is the image of the left-first form, as the spec says.
- **Identity substitution.** If σ sends a top cell to an identity, (U) deletes its node. Left-first traversal of a tree with a node removed is a subsequence of the old order, so no reordering occurs.
- **Sending a 1-cell to an identity.** This can turn the pasting into a non-pasting context, for instance making α a scalar beside δ. Then "the left-first linearization of the collapsed pasting" is no longer defined. What remains is the image of the left-first form, and that is all Proposition C uses.
  - Aligned positions of P(w) and P(w′), for w ≈ w′, whisker by ≈-related index subterms. Those have the same 𝔉-class *before* γ, so their (LF) whiskers are equal before γ, and hence after.
  - Example X needed subterms whose 𝔉-classes differ before γ and agree after. Aligned subterms are never of that kind.
- **Two things to say in §5.4.2.**
  - The syntactic check of a cell supplied from outside must be made at Q, before substitution, because after a collapse there may be no left-first form to compare with.
  - Substituting a composite for a top cell keeps (LF). The left-first form of a nested pasting is left-first, after (D₀) flattening. Arguments that are user terms in another order are arguments, not whiskers of Q, so (LF) does not constrain them.

**(NF′) and its critical pairs.** The dimension-3 counterexample to (NF) is right: θ ∗₁ (α ∗₂ β) against (θ ∗₁ α) ∗₂ (θ ∗₁ β). So is the block form, given that (D₀) covers 1-cell whiskers over vertical ∗ₖ only. Three points:
1. **The scope of (D₀) on higher whiskers.** Does (D₀) rewrite f ∗₀ (θ ∗ⱼ N) to (f ∗₀ θ) ∗ⱼ (f ∗₀ N)? The answer decides between two block forms. Read "whiskering is a separate operation from ∗ₖ", it does not, and blocks u ∗₀ (θ ∗ⱼ N) ∗₀ v are normal, as (NF′) says. But conservativity-reduction §11 describes (D₀) as "lower-dimensional whiskers only … inside whiskers at every dimension", which could be read to include it. If it does, the critical pair (D₀) against a higher whisker is missing from the list, and the normal form pushes u and v inside. Either is confluent. The statement of (D₀) has to fix which one holds.
2. **Two critical pairs to add:** (ii) against (D₀), at f ∗₀ (coh ∗ₖ b); and (U) for whiskers of identities, f ∗₀ 1 = 1, against (D₀), at f ∗₀ (1 ∗ₖ b). Both join in two steps. The first joins because triviality by (ii) depends only on (Q, B), not on σ.
3. **Lemma T on (NF′) trees.** Substitution changes more than a unit collapse does. A whisker argument θ ↦ θ₁ ∗ⱼ θ₂ splits one node into two same-side nodes. A θ ↦ 1 deletes a node. Neither touches top leaves, because γ does not substitute top atoms. So Lemma T should align **top leaves together with the composite of the whiskers on their path from the root**, compared modulo (A), not node by node. With that reading it holds.

## 7. Addendum: (Red), `desc-cocone-route-check` §§4.3–4.4 (PR 2395), first reading

**Proposition S and S′.** Both hold.
- S: G1 is applied to s and p_κ *before* γ, and follow-up §3.1 is applied after.
- S′: in the script's example, q matches two different unit-interchangers, I(p_{f₂}, 1) and I(p_{f₁}, f₂ ◃ β). Their γ-images are the same instance I(p, 1) up to (U). So the scheme-level trivialisation of (p, θ) at θ = 1, instanced there, serves both, and u_w and u_{w′} agree on them. This is Lemma F's "depends only on head and arguments", read after γ.

**(Red), step 3, at index dimension 2.** It holds.
- Each move — (a) a whisker in or out of an interchanger, (b) a split of I(p_f, X ∗ Y), (c) a unit interchanger past another factor — is a coherence over its own scheme. That scheme has one variable per occurrence, and the legs are disk variables with variable boundary.
- Putting units in only for the emptied occurrence keeps the scheme pasting:
  - a 2-cell θ ↦ 1 removes a top disk;
  - a whiskering 1-cell k ↦ 1 sits at a free end.
- So the move is joined there to the comparison made of u's. Everything else (the legs, the other occurrences of a looped variable, the remaining γ) is substituted afterwards, and joins survive substitution.
- The disk-variable device for passing a collapsed leg p_a is sound for the same reason.

**Consequences for §§2–3 above.**
- The identity-valued instance of §2 is an instance of (Red) step 3. Its scheme (p_f, α, k) becomes (p_f, α). The device agrees with the direct computation.
- **The cyclic-index residue of §3 item 5 is closed by the same device.** Separate the occurrences in the move's scheme, collapse only the block occurrence, and substitute the separator's variable afterwards. I had compared at Σ_i[π], where the free leg is present. The right comparison is at the scheme before identification. So (G-U) holds for every finite index in index dimension 2, and the "acyclic" restriction of §4 can be dropped there.
- **Correction to §1 (Lemma E).** The author is right that Lemma E is too strong. Take a : 1_x → 1_x in a looped index with γ(a) a unit. Then p_a becomes an endo-cell of 1_{p_x}, a scalar made of a leg. What keeps legs from braiding in a (G)-loop is the order of the legs (§4.3 step 1), not Lemma E.

**§4.4, Lemma B.** Given (N), it holds.
- Steps 3–4 work because (A), (U) and (D₀) keep the inside-out order of a cell's partners at a cut.
- (N) itself (at most one extra factor per whiskering, directly after its block) is assumed, not derived. With (LF) it is the remaining input in dimension ≥ 3. So is step 3 for the moves with E(A, p_β), whose schemes must stay pasting when units are put in. A 3-cell A ↦ 1 removes a top disk, as above, so I expect it to hold. It is not checked.

**Status.**
- (G) for cones holds over every diagram and every finite index in index dimension 2, given (LF), HSS on pasting schemes, follow-up §3.1 and G1 at the generic diagram.
- In dimension ≥ 3 it rests on (N) and on step 3 for E-moves.
- Tr_n and Cocone transfer as stated there.
- No pair of terms the surface identifies is known to differ.

## 8. Addendum: revised §§4.4–4.5 of `desc-cocone-route-check` (dimension ≥ 3), first reading

**Verdict.** Correct, with three points to write in. (N′) can always be met, and it is enough for Lemma B once condition B-3 below is part of it. What remains is the author's list: (Unit) at cuts j ≥ 2 and the induction on faces.

**What holds.**
- *P(h[b, X]) is Π(h) with P(X) put in for p_X.* This is the recursion on (NF), so the list is the prefix of h, then the whiskered list of P(X), then the suffix of h.
- *Nodes at cuts j ≥ 1.* (D₀) distributes only 1-cell whiskers, so a whisker at a cut j ≥ 1 stays a node b ∗ⱼ –. The matching then runs inside each node, and Lemma B's count is needed only for 1-cell whiskers.
- *Units at b.* When b is a collapsed variable, p_b is a free leg of the cone and not ≈ 1 (§7, the correction to Lemma E). So the prefix and suffix of the node stay, and they are placed by the order of the legs. This is right.
- *Why (N′) holds, steps 1–4.* They are right.
  - Step 1: the top words come from `looped-index-gluing-k-mark` §1, with coefficient 1.
  - Step 2: the HSS representative has one layer per top word and is joined to any other choice of Π(h).
  - Step 3: composites along an (n − 1)-cell need only rebracketing.
- *(Unit) at cut 1, n = 3.* Written out: E(1_α, p_β) has both ends equal to the whiskered p_β up to (U). This agrees with the author.
- *(N′) and (LF) are compatible.* (LF) fixes a linear extension of the pasting order of the layers. The HSS representative of step 2 exists for every linear extension, since any linear extension of a Steiner pasting scheme composes. So the left-first one can be taken.

**Points to write in.**
- **B-1. (A) regroups nodes.** "No rule splits or merges such nodes" is false as written. (A) takes b ∗ⱼ (b′ ∗ⱼ X) to (b ∗ⱼ b′) ∗ⱼ X, and (D₀) takes f ∗₀ (b ∗ⱼ X) to (f ∗₀ b) ∗ⱼ (f ∗₀ X). Both keep the node, but they change its whisker to a composite or whiskered cell. The proof already covers this through the remark on consecutive partners after Lemma B. The sentence should say "nodes correspond up to the whisker, which may become a composite".
- **B-2. The prefix and suffix of Π(h) can hold several factors for one partner.** The count in step 4 of Lemma B assumes one factor per partner. Under (N′) it is replaced by the heads, as the author notes: each factor of Π(h) is told apart by its place. This is fine, but it is what makes (N′) enough, so it belongs in the statement of (N′) and not in a remark.
- **B-3. The factors of Π(h) other than p_X may become ≈ 1 under γ while X survives.** Take a face-matching coherence of step 2 whose arguments all become units. It disappears from the reduced list, and the place-based matching of B-2 can then pair the wrong factors. For the usual choices this does not happen: the non-leg factors are exchanges of a leg of b with X, and they survive as long as the block of X does. So (N′) should require this: each factor of Π(h) other than p_X has the leg of its partner among its arguments. With that, a factor is ≈ 1 only when its whole node goes away.

**Status.**
- (Red) in dimension ≥ 3 holds given (N′) with B-3, (LF), (Unit) at cuts j ≥ 2, and the induction on faces.
- Proposition C of `g-loops-lemma-o-2026-12-22.md` is the right first try for the induction on faces, as the author says. With (LF), matched factors whisker by the same left-first pasting of face values. So their whiskers agree as terms, not just up to (Red) on faces.
- No pair of terms the surface identifies is known to differ.

## 9. Addendum: B-3′ (`g-loops-all-shapes-2026-12-22.md` §5.2, spec §5.4.2, PR 2455)

**The objection is right.** B-3 as I worded it is not met by (LF). Take an index variable a with β and δ side by side in its boundary, written right-first. The boundary coherence ι_S interchanges them and has no leg among its arguments.

**One correction to the example.** At β ↦ 1, ι_S does not become ≈ 1. Clause (ii) never applies to an interchanger (`shape-unifier-reduction-check` §2). ι_S stays in the reduced list and is only *joined* to 1, by a removal u. Lemma U makes that removal available over the head's scheme (`lemma-u-check-2026-12-23.md`). This makes the matching easier, not harder.

**B-3′ is enough for Lemma B, with two points made explicit.**
1. *The two classes stay apart after γ.* A partner factor has a leg among its arguments, and legs are variables of the cone that never collapse (§7, the correction to Lemma E). An h-local factor has only index cells as arguments. So after any γ, each surviving factor is recognised as h-local or as a partner factor. Steps 2–4 of Lemma B count only partner factors. The h-local factors are placed by their position in Π(h) relative to the anchor p_X of their own node, which never collapses.
2. *Different instances at matched nodes.* The claim "the reduced lists drop the same h-local factors at nodes with the same occurrence" holds when w and w′ have the same instance of h at the node. When they do not, for example after (A) or (D₀) changes the whisker (B-1), the h-local factors of the two instances are not matched factor by factor. They are compared inside the node by the generic comparison of the two heads' values over one scheme. That is point 3 of §4.5, by HSS over S_h, or by Lemma U where an argument is a unit. Lemma B is only asked for partners and blocks, so this does not affect it.

With these two points, (LF) with (N′) and B-3′ gives Lemma B.
