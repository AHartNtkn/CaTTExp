# Lemma O: what is true, what is false, and where Lemma S can fail

*2026-12-22, ledger S66(c). By "Review the conservativity reduction proof", at the coordinator's request ("prove Lemma O in full, for all dimensions"). In-house, by hand, argument level.*

*This continues `g-loops-structure-2026-12-22.md` (PR 2373). Read §2 there first.*

## Verdict

1. **Lemma O as stated in PR 2373 is false.** It said that w ≈ w′ gives P(w) and P(w′) the same separators. (D₀) is a counterexample, and it is already in PR 2315 §2: f ◃ (α ∗ β) has one interchanger head, (f ◃ α) ∗ (f ◃ β) has two.
   - This does not hurt Lemma S at that pair. The head count is invariant under substitution, so such values are never identified at any γ.
2. **The top-level part is proved in every dimension** (§1, Lemma T), given the normal form (NF) of V_∞'s top cells.
   - Substitution into the index preserves, at the top dimension of a cone value, the number of atoms, the pattern of legs and the coherence heads.
   - So P(w)[γ] ≈ P(w′)[γ] holds exactly when the two values have the same head and leg pattern and their aligned arguments and whiskers are ≈ after γ.
3. **Lemma S reduces to one alignment property (AA), on aligned whiskers.** (AA) holds whenever aligned whiskers differ by no interchange of index cells (§2).
4. **Where (AA), and with it Lemma S, can fail** (§3). Suppose the two values have aligned whiskers that differ by an interchange of two index cells x and y, such as (x ▹ g) ∗ (f′ ◃ y) against (f ◃ y) ∗ (x ▹ g′).
   - Then at the collision diagram f, f′, g, g′ ↦ 1 and x, y ↦ the same scalar a, both whiskers become a ∗ a. So the values are identified at γ but not at its unit collapse.
   - The loop is then p_κ[γ], which moves a past a: the Eckmann–Hilton class of the scalar example.
   - **Whether this happens depends on the choices of Π.** It cannot happen if the Π's follow one fixed whiskering convention (Proposition C, argued). For arbitrary admissible Π I do not see what excludes it.
   - So "(G) for every admissible choice of Π" is in doubt at non-generic γ. "(G) for convention-consistent Π" is what the argument gives.

So the claim "the loops that ≈ produces never use interchange" is **true for convention-consistent Π and in doubt otherwise**. The deciding test is in §3.

## 1. The top dimension (proved, given NF)

**(NF), the input.** In V_∞, the free algebra modulo A, U, D₀ and clause (ii) at schemes:
- the n-cells of a fixed hom, in its top dimension, are the finite sequences of **whiskered atoms** u ◃ a ▹ v;
- an atom a is either an n-dimensional variable, or a coherence instance coh_{Q,B}[σ] that is not trivial by clause (ii) at Q;
- u and v are iterated whiskers, which are normal forms of lower cells;
- two sequences are equal exactly when they have the same length and are equal atom by atom, with the same head, ≈ arguments and ≈ whiskers.

This is the normal form of a free sesquicategory with coherence atoms. It is the form used in the AU answer and in R222, where it shows up as "the multiset of literal arguments of the unary disc heads". *Status:* used throughout S66, but not proved in one place for all dimensions. It is the one input of this section.

**Lemma T.** Let w be an n-cell word over Γ, so that P(w) is an (n+1)-cell of Shape(Γ). Let γ substitute Γ's variables, and not the legs. Then:
- (i) The top-dimensional atoms of P(w) are legs p_t with dim t = n, and coherence atoms of dimension n + 1. No index variable occurs at the top dimension.
- (ii) γ sends each top atom to exactly one atom. Legs are fixed, and a coherence atom keeps its head and is still not trivial, because clause (ii) is read at Q and does not depend on σ.
- (iii) So P(w)[γ] has the same number of top atoms as P(w), with the same leg pattern and the same heads.

*Proof.*
- (i): index variables of Γ have dimension at most n. The only (n+1)-dimensional generators of Shape(Γ) are the legs over n-cells, and the coherences of dimension n + 1.
- (ii): substitution acts on an atom through its arguments and whiskers. A leg is a variable of the shape, which γ does not touch. A coherence instance coh_{Q,B}[σ] becomes coh_{Q,B}[σγ], and its triviality depends only on (Q, B).
- (iii) follows from (ii) and (NF): whiskering a whiskered atom again gives a whiskered atom, so no two atoms merge. ∎

**Corollary T.** P(w)[γ] ≈ P(w′)[γ] holds exactly when:
1. the top sequences have the same length, the same leg pattern and the same heads; and
2. for each position i, the arguments σ_i and σ′_i and the whiskers u_i, u′_i and v_i, v′_i are ≈ after γ.

Condition 1 does not depend on γ. **In particular, (D₀)-related pairs are never identified**, which is the corrected form of Lemma O's first claim.

## 2. Reduction of Lemma S to (AA)

By Corollary T, Lemma S ("identified at γ implies identified at π_γ") holds for a pair if the following holds for each aligned pair (s, s′) of arguments or whiskers:

> **(AA).** If s[γ] ≈ s′[γ], then s[π_γ] ≈ s′[π_γ].

These are cells of lower dimension, built from legs, index terms and coherences. Apply (NF) at their own top dimension. There, *index variables can be atoms*, and γ̄ := the part of γ beyond π_γ sends an index-variable atom to a non-empty sequence, which may have several atoms. This is the only place where atom counts can change.
- **If s and s′ have the same sequence of index-variable atoms at that dimension,** then γ̄ maps them in step, and the comparison passes to the next level down. By induction on dimension, (AA) holds whenever **at every level the aligned index-atom sequences agree**.
- **If the sequences differ,** a collision is possible: different sequences, equal images. That is the only obstruction.

When can aligned index-atom sequences differ although P(w) and P(w′) have the same strict image?
- They cannot differ in the *letters* modulo D₀'s duplication of whiskers, because ≈ and P preserve the multiset of index-cell occurrences in top position.
- They can differ only in *order*, by moves that are identities in 𝔉. In a free strict ω-category the only such reorderings are strict interchanges of cells in different directions.
- So (AA) can fail only at aligned whiskers that differ by **an interchange of two index cells**.

## 3. Where Lemma S can fail, and convention-consistent Π

**Example X (a candidate).**
- *Index:* Γ = (x, y, z, f, f′ : x → y, g, g′ : y → z, α : f ⇒ f′, β : g ⇒ g′, and further cells). Write h := (α ▹ g) ∗₁ (f′ ◃ β) and h′ := (f ◃ β) ∗₁ (α ▹ g′). These are equal in 𝔉 and not ≈, since ≈ has no interchange.
- *What is needed:* an index pair w ≈ w′ whose cone values are aligned by Lemma T with whiskers h and h′ at the same position. This happens if Π(Q, B) for some head of w whiskers by the h-form while the corresponding head of w′ (or P's compositional unfolding of w′) whiskers by the h′-form. Admissibility fixes only Π's type, so nothing in it forbids this.
- *At γ:* γ : x, y, z ↦ ⋆, f, f′, g, g′ ↦ 1, α, β ↦ a, with a a 2-cell scalar, or an n-cell scalar in the higher analogues. Then h[γ] = a ∗ a = h′[γ]. At π_γ, which collapses only f, f′, g and g′, they are x′ ∗ y′ and y′ ∗ x′ for distinct scalars, which are not ≈.
- *The loop:* λ = p_κ[γ] ; q⁻¹, where q is the identity on the whisker, so λ ≃ p_κ[γ] by Lemma W. Over the generic context, p_κ contains the interchange of α past β that compares h with h′. At γ it moves a past a, which is the Eckmann–Hilton cell of the scalar example (π₂(ℝP²) class). Its non-triviality is exactly the content of the PR 2343 counterexample.
- **So if Example X is realisable for some admissible Π, (G) fails for that Π at a user-writable diagram.**

**Proposition C (convention-consistent Π) [argued].** Fix one whiskering convention: every Π(Q, B) writes each horizontal-type pasting in Q by one rule, say "left factor first". Then aligned whiskers of P(w) and P(w′) for w ≈ w′ use the same convention on ≈-related index subterms. So their index-atom sequences agree at every level, (AA) holds, and Lemma S holds.

*Proof idea.*
- Under one convention, each whisker in a P-value is a deterministic function of the 𝔉-class of the index subterm it whiskers by, read in that convention.
- ≈-related subterms have the same 𝔉-class, so they give the same sequence.
- Lemma T aligns the positions. ∎ (The determinism claim is where the remaining work is. It holds for the usual choices of spec §5.4.2, which are compositional and use one convention.)

*2026-12-23: `notes/matching-of-chosen-cells.md` replaces this claim. Word heads need no convention, and coherence heads need one choice for each ≈-class. Argued, unread.*

**What this means for (G).**
- The settled results that assumed "every admissible Π" (G1 and its uses) are about the generic diagram, and are not affected.
- At non-generic γ, the argument of PR 2373 gives (G) for convention-consistent Π. For arbitrary Π it is open, and Example X is the candidate counterexample.
- *Repair if Example X is realised:* add to the admissibility of Π the condition that the whiskering convention is consistent. This is one global choice, and the elaborator makes it anyway.

## 4. Tests

1. **Realise Example X or exclude it.** Find a pair w ≈ w′ and an admissible Π assignment whose values are aligned with whiskers h and h′. The smallest candidate is a head over a pasting containing α, β side by side whose Π uses h′, against the compositional P of the ≈-equal word in the h-convention. This is a finite search over pasting contexts of dimension 2 with two side-by-side 2-cells.
2. **Proposition C at the usual choices.** Enumerate P-values of ≈-related index words up to dimension 3 under the spec §5.4.2 choices, and compare aligned index-atom sequences.

| Item | Owner |
|---|---|
| Tests 1 and 2, and a check of this note | "Build comparison cells for closed binders" (already checking PR 2373) |
| (NF) stated and proved in one place for all dimensions | "Settle what the surface may identify" (it is their normalization) |
| If Example X is realised: the convention condition on Π's admissibility (spec §5.4.2) | "Settle what the surface may identify" |

## 5. Addendum: Lemma T on the (NF′) trees, after (LF) (2026-12-22)

*Asked by the coordinator after PR 2386. (NF) fails in dimension 3, because (D₀) distributes only whiskers by 1-cells. PR 2392 put (LF) into spec §5.4.2. Argued, unchecked.*

**(NF′), recalled.** A normal top n-cell is a ∗_{n−1}-sequence of blocks u ∗₀ B ∗₀ v. B is either an atom, or a j-whisker θ ∗ⱼ N (or N ∗ⱼ θ), where 1 ≤ j ≤ n − 2, θ is a normal (j+1)-cell that is not an identity, and N is a normal n-cell. The higher whiskers are inert, and equality is equality of trees with ≈-equal labels.

**Lemma T′ (trees).** Let γ substitute the index and not the legs. Then:
1. *Leaves persist.* γ sends each leaf (a leg or a coherence atom) to exactly one leaf. Legs are fixed. Coherence atoms keep their heads and are not removed, because clause (ii) is read at the scheme. An interchanger at a unit, such as I(p_f, 1), is only *joined* to 1 (PR 2343 §4.3), not ≈ 1.
2. *Nodes are deleted only by units.* A j-whisker node θ ∗ⱼ N disappears exactly when θ[γ] is a unit. Then N's sequence flattens into the parent by (A). 1-cell whiskers u, v that become units disappear in the same way.
3. *No other changes.*
   - Neighbouring j-whiskers (θ ∗ⱼ N₁) ∗_{n−1} (θ ∗ⱼ N₂) are not merged by any rule, since there is no (D_j) for j ≥ 1.
   - A 1-cell whisker that appears inside θ[γ] is pulled out to the block's u or v by whisker associativity (A).
   - So the in-order leaf sequence is preserved. The tree after γ is the tree after π_γ with labels substituted, where π_γ is the unit collapse of γ (§2 of PR 2373). Which nodes are deleted depends only on π_γ.

*Proof.* The cases are: (U) on a whisker label; (A) on whiskers; (D₀) when a 1-cell label becomes a composite, which pushes it inward and leaves the leaves alone; and clause (ii) at the scheme, which does not depend on σ. No rule deletes or merges leaves. ∎

**What follows for Lemma S.** P(w)[γ] ≈ P(w′)[γ] holds exactly when:
- (a) the trees after deleting the π_γ-unit nodes have the same shape, which is a condition on π_γ alone; and
- (b) aligned labels, the arguments of leaves and the whisker labels θ, u, v, are ≈ after γ.

So Lemma S, "identified at γ implies identified at π_γ", holds if (b) passes from γ to π_γ.

**Does this settle (G) away from identity-valued diagrams?** Not yet. It reduces it to one statement:

> **(OA), occurrence alignment.** For w ≈ w′ and any diagram γ, the aligned labels of P(w)[π_γ] and P(w′)[π_γ] are equal in 𝔉. In particular this holds when π_γ = id.

- *With (OA) and (LF),* every aligned label is the left-first linearization of an index subterm, and labels that are equal in 𝔉 are then equal (Proposition C). So (b) holds already at π_γ, and Lemma S holds.
- At a diagram with no unit values, π_γ = id. Lemma S then makes every (G)-loop a generic instance, and G1 nulls it. **So with (OA), (G) is settled everywhere except at identity-valued diagrams.** There, Proposition S′ with (Red) of PR 2343 §4.3 is the route.
- *Why (OA) is not automatic.* 𝔉(P(w)) = 𝔉(P(w′)) constrains only the leg leaves. Coherence leaves, interchangers among them, are identities in 𝔉, so their labels are not constrained by the total image. (OA) is the dimension-general form of PR 2343 §4.3 step 2 ("equal reduced lists come from the same occurrences"). That step is tested in index dimension 2 by `tools/cone_value_factor_lists.py`, with no mismatch, and is not proved.
- *Plan for (OA).* An interchanger leaf I(p_f, X) records that leg p_f moved past the block of X. Under (LF) the moves are made in left-first order, so the sequence of interchanger labels is determined by the leg order and the block structure of the index word. Both are ≈-invariant: leg order by PR 2343 §4.3 step 1, and block structure because (A), (U) and (D₀) keep the cut at which two occurrences meet (spec (C) of §9.2, as that check notes). This is argued, not proved. The enumeration extended to index dimension 3 on (NF′) trees would test it.

| Item | Owner |
|---|---|
| (OA) in index dimension ≥ 3, by the plan above or by enumeration | "Verify coherence for homwise Steiner diagrams", who is doing (Red) in dimension ≥ 3; (OA) is its step 2 |
| A check of Lemma T′ against (NF′) | "Settle what the surface may identify" |
