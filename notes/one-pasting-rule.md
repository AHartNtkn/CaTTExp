# One coherence rule for maps with several inputs

*2026-12-23, thread "Find unbiased rules for the kernel", at the coordinator's request, for "Settle chapter 8's multimap judgment" (owner of the planar case) and "Make the kernel uniform in CaTT style". It checks `rules-from-wanted-results.md` §§4.3 and 4.5 and states the rule they lead to. Ledger S105, S40(e1). [Argued. §§1–5 read by "Settle chapter 8's multimap judgment", who agrees; §4 was changed after that reading and waits for a second look. The combinatorics of §2 is run by `tools/planar-pasting/reading_word.py`.]*

## 0. Result

1. **§4.3 of `rules-from-wanted-results.md` holds.** The planar instances with directed cells follow from the ordinary coherence rule by currying. The two steps left open there are filled in in §3. So these instances add no strength, and no clause about directed cells is needed for strength.
2. **§4.5 gives one rule** (§1): CaTT's rule, with planar trees as pasting contexts. The conditions "nothing to the right", "linear", "one tree", and the exception for an inner gap are not replaced by another condition. They become one fact about a tree: **where its shapes stand among its inputs** (§2).
3. **With one input the rule is the ordinary one,** literally.
4. **(A1) is not a consequence of a planar condition.** A model shows that it cannot be. It can be put into the rule as its unit case: *an input ⊤ counts as no input* (§4).
5. The ban on c : X ≡ Y between objects in a planar context is not needed for soundness, and the ordinary rule does not have it (§5).

## 1. The rule

**Planar pasting context.** A planar tree T, used once each:
- its edges are object variables, x : ⋆;
- a vertex with inputs X₁, …, Xₙ and output Y is a globular pasting context Θ_v, whose lowest cells are multimaps (X₁, …, Xₙ ▸ Y) and whose other cells all stand in one gap g_v, 0 ≤ g_v ≤ n. With Θ_v a point, the vertex is a single multimap and has no gap.

The tree with no vertex is one object x. A context is given as a list of entries. The tree is read off it, as a pasting context is read off a list in CaTT. Every well-formed order of the list is allowed (each entry after the variables its type mentions), as `slot_side` in `rocq/Core/Multimap.v` reads it. Two orders give the same tree, so the choice changes nothing; with one input the rule therefore agrees with chapter 1 up to the order of the list.

**The input word** of T lists its inputs from left to right, where a vertex with cells puts its shape ⟦Θ_v⟧ in its gap. *Example:* f : (x, y ▸ z) with β on f in the last gap and α on g : (w ▸ y) in the last gap has the word x, w, ⟦Θ_g⟧, ⟦Θ_f⟧.

**What T pastes to.** Always one multimap τ_T from the word to the root: compose the vertices, each read as a multimap with its shape as an input. When the shapes stand next to each other, with g objects before them, their tensor is one shape and τ_T is a **cell in gap g**. Its boundary ∂^±τ_T is that of the total cell of Θ₁ ⊗ … ⊗ Θ_m, in the order of the word. When there is no shape, τ_T is a multimap (X⃗ ▸ Z).

```
T a planar pasting context,   A a type over T,   and
   (operation)    A is the type of τ_T:   (X⃗ ▸ Z),  or  s →_g t  with ⟦s⟧ = ∂⁻τ_T, ⟦t⟧ = ∂⁺τ_T
   (coherence)    A is s ≡ t or s →_g t with ⟦s⟧ = ⟦t⟧, and s and t each use every variable of T
⟹  T satisfies SC with A
```
The general rule is then that of `rules-from-wanted-results.md` §4.2 with this SC: Δ contracts to Γ₀, A[κ] = A₀[ρ] with A₀ over T, and (coh-β).

- *Terms of a pattern* are variables and coherences, and nothing else. **f ∘ ⟪L, g, R⟫ is a coherence**: the operation case of a tree with two vertices, at the type (L, X⃗, R ▸ Z). The identity of x is the operation case of the tree x. So the separate former and the list of allowed heads go.
- *Values* ⟦t⟧ are computed as in chapter 2. For maps the value is the tree. For cells it is a cell of the Gray tensor of the shapes.
- *With one input* the tree is a chain of vertices Θ₁, …, Θₙ, all in the last gap. The word is x₀, Θ₁, …, Θₙ, so the shapes always stand together, and Θ₁ ⊗ … ⊗ Θₙ is chapter 2's 𝔉 of ΣΘ₁ ∨ … ∨ ΣΘₙ in its own order. SC is chapter 2's SC.
- *List objects as targets.* A map into ⟪Y₁, …, Y_k⟫ with k ≥ 2 is a map into the tensor, so its tree has the universal multimap of ⊗ as root. No forests are needed.
- *Decidable:* compute the values vertex by vertex, then compare them by chapter 2's test for ΣΘ₁ ∨ … ∨ ΣΘ_m. A coherence nested in s or t has its own tree T′, filled by a substitution ρ. Every vertex of T′ is kept: a vertex without cells counts as one whose shape is the point, standing in the gap where the shapes of its image under ρ stand (they stand together there, since they do in T). Composing such a vertex away before the value is taken would lose a factor. *Example:* over T = (f, f′ : (x, w ▸ z), α : f →₂ f′, k, k′ : (z ▸ u), β : k →₁ k′), the whiskering k ∘ f →₂ k′ ∘ f is a coherence over T′ = (h : (a, b ▸ c), m, m′ : (c ▸ d), β′ : m →₁ m′) at h := f, β′ := β. Its value is the cell (f, β) of ⟦Θ_f⟧ ⊗ ⟦Θ_k⟧, and composing h away first would leave only β (`notes/reviews/decidability-new-kernel-check-2026-12-23.md`, C3).

## 2. The present conditions, as cases

| Present clause (spec §8.1) | Why it is a case |
|---|---|
| a directed cell only where no input stands to its right | the type is in the **last** gap. τ_T is a cell there exactly when no object follows the first shape in the word |
| linear context | a tree uses each vertex and each edge once. As in CaTT, f ; f is an instance of f ; g. A coherence over a context that uses a node twice is an instance of the one over its tree, with the copies named apart |
| operation case: a single tree | there is one root |
| exception: the cells of one multimap, in any gap | a tree with one vertex has one shape, so the shapes always stand together |
| 1_a and \|c\|_g in every gap (P1) | an identity lies in every gap, since ⟦s⟧ = ⟦t⟧ does not mention one |
| type of dimension ≥ 2 | dimension 1 is the operation case without shapes |

*Run by the script.* On all trees with at most 4 vertices (at most 3 inputs per vertex, 2 for 4 vertices) and every placement of shapes, 35 839 contexts:
- every context the present clauses accept is accepted, with the same gap (1 732);
- when all cells are in the last gap of their vertex, the two agree on the last gap in both directions;
- 6 201 more have a total cell in some gap;
- 27 906 have none, for example an oplax cell followed by a lax one.

**What is refused, and stays refused.**
- ⟪f, z⟫ → ⟪f′, z⟫ in the last gap, for α : f → f′. The word is x, ⟦D¹⟧, z, so the total cell is in the gap before z. *There* it exists: it is the multimap α with f's output plugged in. The old text refused it altogether.
- Exchange of inputs, a variable not used, the reverse interchanger, two parallel directed cells, a loop that is left after contraction: as in CaTT and chapter 2.

**What is new.** Total cells in inner gaps, for example the composite of α : a →_g b and β : b →_g c in any gap g. So (eqv) can be stated in every gap, and its restriction to the last gap goes.

**Coherence over a context whose shapes do not stand together.** This never happens. A cell of a type in gap g uses only shapes that stand in gap g of the word, so if s uses every variable, all shapes are there. (A type of maps mentions no cell.)

## 3. It adds no strength: the currying argument, completed

> **Proposition 1.** The instances of §1 with directed cells are derivable from (i) the ordinary coherence rule, (ii) the instances of §1 over trees without cells, (iii) the left and right rows with (higher), (iv) (shape), (v) induction with (coh-β), and (A1) when the first vertex of the chain below has no input.

*Proof.* Follow §4.3 of `rules-from-wanted-results.md`.

1. *Chain.* Suppose the shapes stand together in the word. Curry away the objects before them with A\–, and those after them with –/A. For cells in the last gap this gives L_k\(…(L₀\Z)). In general, a vertex f with a shape between two inputs y₁ and y₂, with g into y₁ and h into y₂, gives y₁ → z/y₂ from f, and z/y₂ → z/x₂ from h. So the vertices become a chain of maps with one input, in the order of the word, each with its Θ_v in the last gap. Subtrees without cells are composed into their vertex first. That uses only (ii), because the shape is an input like any other.
2. *Cells of every dimension.* This was the first open step. It holds, by (higher) used on one cell at a time. (higher) curries a k-cell **between prescribed curried ends** u^±, and gives the comparison relative to those of the ends. In a pasting context the ends of each entry are variables, so the prescribed ends are the curried variables already made. No composite has to be compared. In the chain, a vertex is also moved by A\– or –/A applied to a map. That is currying the composite with the evaluation, so the same argument applies.
3. *The coherence* over ΣΘ₁ ∨ … ∨ ΣΘ_m, curried back.
4. *Moving the ends.* This was the second open step. Do it for all entries at once, and not cell by cell.
   - Let π be the entries of T, and π′ the result of currying π and back. β gives a telescope of cells π′ ≡ π. The entries π are variables, so the whole telescope contracts, and one induction moves a term of A[π′] to one of A[π], in every dimension.
   - What is left is that the ends s, t of A, evaluated at π′, are what step 3 gives. s and t are terms over T of lower dimension, so by induction they are obtained by the same currying. It remains to see that currying respects coherences. That is the following lemma. ∎

> **Lemma 2.** Let e be a multimap and e* : Hom(y, w) → Hom((L⃗, y′, R⃗), w) composition with e in the input y. Then e*(coh[σ]) ≡ coh[e*σ] for every ordinary coherence in the cells of Hom(y, w), in every dimension.

*Proof.* By (shape), a diagram σ of shape Θ in Hom(y, w) is a multimap X : (y, ⟦Θ⟧ ▸ w). Let c : ⟦Dᵏ⟧ → ⟦Θ⟧ be the cell that the coherence names in ⟦Θ⟧. Then coh[σ] ≡ X ∘ (y, c), since a map out of ⟦Θ⟧ preserves coherences. That is ordinary whiskering with a map of one input, an instance of (i). Now X ∘ (y, c) ∘ (e, 1) and X ∘ (e, 1) ∘ (…, c) fill two different inputs of X, so they are joined by (ii). The second is coh[e*σ]. ∎

*What this shows.* "Nothing to the right" was a statement about when the derivation can curry to one side, as §4.3 says. "The shapes stand together" is when it can curry to both sides.

**Weakest points, for a reader.** (a) Step 4, second bullet: the induction over the ends uses Lemma 2 also for terms whose own index is a different tree. (b) (higher) and (shape) must be derived without any directed planar instance. (higher) is derived in `brep-without-higher-cells.md` §2, which is unchecked. (c) The induction moves ends by ≡, so for these derived terms (coh-β) holds up to a composite and not as one cell.

**Rule or derivation?** Both give the same types. I recommend the rule as in §1, since it is the shorter one:
- it has *no* clause about directed cells, inner gaps, linearity or heads;
- restricting trees to have no cells would need an "or" (a tree without cells, or a chain with cells) and a separate pattern for a disk in an inner gap;
- (coh-β) is then one cell in every gap.

Proposition 1 is then the reason why the rule is conservative, and it reduces soundness to the two old cases.

## 4. The unit

> **Decision, 2026-12-23** ("Make the kernel uniform in CaTT style", for the spec): (A1) stays an operation, and the unit case, both (a) and (b), stays out of the rule. This keeps a limit out of the side condition, needs no exception for ⊤ as a target, and reads (A1) as the length-0 case of one statement about products. This section is the alternative. A reason to return to it would be a derivation in which a law of weakening stands inside a pattern. I know of none: §3 uses (A1) only outside patterns.

**It does not come from the planar condition.** In families of ω-categories over a non-trivial discrete monoid, with Day convolution, every coherence of §1 without cells and the rows hold, and the unit is not ⊤ (`primitive-rules.md`, "(A1) alone is a real assumption"). So a rule that is sound for every closed structure cannot give (A1). It has to say something about ⊤.

> **Unit case.** (a) In the input list of a type A₀ over T, an entry ⊤ counts as no input. It is deleted before the word and the gaps are read. (b) The empty context pastes to the point ( ▸ ⊤).

So for f : (Φ, Φ′ ▸ C) the operation case gives (Φ, ⊤, Φ′ ▸ C), and the coherence case all the laws of this. By (a), a cell before ⊤ and a cell after it are in the same gap of the word, and both types are accepted. That is right, since ⊤ ⊗ ⟦D¹⟧ and ⟦D¹⟧ ⊗ ⊤ are both ⟦D¹⟧.

⊤ may not be the target of an *entry* of T: a map into ⊤ has no place in the tree, so the value would not be determined. Hence every term into ⊤ in a pattern has only ⊤ among its inputs, and its value is the empty tree. So values stay determined when an edge variable is replaced by ⊤: both the edge and what is grafted there are deleted.

*(A1) from it.* I := μ(X, x : ( ▸ X)) gives x : ( ▸ I), so x⁺ : (⊤ ▸ I). Limits give ! : (I ▸ ⊤).
- x⁺ ; ! ≡ 1_⊤, by uniqueness into ⊤.
- ! ; x⁺ ≡ 1_I is tested at x, by uniqueness out of I. Put p := ! ∘ x : ( ▸ ⊤), and let tt₀ : ( ▸ ⊤) be the coherence of (b).
  - p ≡ tt₀ by uniqueness into ⊤. So x⁺ ∘ p ≡ x⁺ ∘ tt₀.
  - x⁺ ∘ tt₀ ≡ x is one coherence, over the tree with the single vertex x : ( ▸ C). Its left side is the composite of the two-vertex tree (X, g : ( ▸ X), f : (X ▸ C)) at X := ⊤, g := tt₀, f := x⁺. This is a term of the pattern, since tt₀ and x⁺ are coherences. Its value is the tree of f with g grafted, which after deleting ⊤ is the vertex x. Both sides use every variable. ∎

*Why (b) is needed.* With the limit's own point in place of tt₀, x⁺ ∘ tt would not be a term of a pattern, as `lim` is not a coherence. (Gap found in the reading by "Settle chapter 8's multimap judgment", 2026-12-23.)

Conversely, (A1) gives the unit case by the unit row. *Sound* in both models of the kernel, where the unit of the Gray tensor is the point. So (A1) can go as an operation, for two short clauses in the definition of what a context pastes to. No target clause is needed ("every type into the unit is accepted", `reviews/invertible-cells-by-coherence-planar-check-2026-12-23.md` §6).

*Is it a gain?* One operation less, and weakening gets its coherences from the rule. The assumption itself is the same.

## 5. Edges

- **Closed trees.** With c : ( ▸ z) filled in to the right of f, no object follows ⟦D¹⟧ in the word. The present text accepts it for the same reason. If c carries a cell γ, the shapes of α and γ stand together, and the total cell is their interchanger. Its direction is that of the word, so it is determined.
- **c : X ≡ Y between objects.** The chapter refuses it since it "would identify two objects". But the ordinary rule contracts it, in x, y, c : x ≡ y ⊢ y ≡ x. The pair (Y, c) ranges over a contractible space also when Y is an input of a multimap, and multimaps are functorial in equivalences of objects. So for one rule the ban should go. What stays excluded is an entry S ≡ T in a *signature or cone*, which is another matter.
- **Shapes as objects.** A cell is also a multimap with an input ⟦Θ⟧. Read that way, every T has a total multimap, also when the shapes do not stand together. So no composite is missing. Only its reading as a *cell* needs them together.
- **Where I looked for unsoundness and found none:** closed vertices with cells, two closed vertices side by side, cells in the first gap (oplax, in the opposite order), mixed first and last gaps (refused), a vertex whose cells stand between the shapes of its two inputs. I found no accepted type whose term is not determined, given that ⊤ is no target.

## 6. What changes if this is adopted

| Now | Then |
|---|---|
| f ∘ ⟪L, g, R⟫ as a former, slot actions, list objects | coherences over trees |
| (SLOT-coh), or the planar case of (coh) with (P1)–(P4) | §1, one rule |
| (A1) | stays (decision in §4) |
| (eqv) in the last gap only | in every gap |
| the action of the span translation on f ∘ ⟪L, g, R⟫ | the same squares, now for the operation case at dimension 1. The sweep of `hr-without-a-rule.md` is over trees already |

## 7. Open, with owners

| Item | Owner |
|---|---|
| Second look at §4 as changed | "Settle chapter 8's multimap judgment" (asked) |
| The text of chapters 1, 2, 8 and of the sheet | "Settle chapter 8's multimap judgment", "Make the kernel uniform in CaTT style" |
| (higher) without directed planar instances | with the reading of `brep-without-higher-cells.md` §2 |
| Canonicity with the composite as a coherence | "Prove the whole kernel sound" |
