# The rules, chosen from the wanted results

*2026-12-23, by "Find what was smuggled into the kernel", at the coordinator's request, after Anthony's remark that the rules may have accumulated the way the constructors did. Argument level, unchecked.*

*Order of work. §1 was written and committed from `wanted-results.md` alone, before the current sheet was opened. I had read the sheet of the day before, so this is not a blind design, only one that does not go through the sheet item by item. The comparison starts at §2.*

## 1. The set I would choose today

**Judgments.** Contexts, types, terms, substitutions. The only definitional equality is the computation of substitution.

**Types.** Three.

| Type | Meaning |
|---|---|
| ⋆ | objects |
| Φ ▸ C, for a list Φ of objects | multimaps. A → C is the case of one input, a point of C the case of none |
| t → u and t ≡ u, for t, u of the same type | cells, and invertible cells, in every dimension |

**Rule 1, coherence.** A *pasting context* is a tree of multimaps with a pasting diagram in each input. Each of its cells is a variable of type → or ≡. Fullness of a type over it is computed after the ≡-variables are contracted. For every full type A there is one term coh_{Γ,A}[σ]. The type A may end in ≡ when each side is full by itself.
- This gives composites, units, inverses, |c|, interchange (lax between inputs) and all their laws.
- There is one rule and one notion of fullness. If ≡ needs a second rule, that is a sign that the contexts were chosen too narrowly.

**Rule 2, invertibility from data.** From f, g and cells gf ≡ 1, fg ≡ 1, a term c : a ≡ b with |c| ≡ f. This is how a user's equivalence enters ≡. Nothing else concludes ≡ from →.

**Rule 3, one universal property.** A *shape* Θ is a finite list of typed entries over an apex variable. An object U with a generic Θ-structure represents Θ when the evaluation e from cells at U to Θ-structures lifts: for parallel u, u′ and a cell α : e(u) → e(u′) there is ᾱ with e(ᾱ) ≡ α. At the bottom level the lift takes a structure and returns a map. There are two sides, the apex as source (limits, cotensors, function objects) and the apex as target (initial models, colimits, tensors, ℕ). I want **one** lifting statement, with U, Θ and the side as parameters, and with α in → or in ≡.
- Entries of a shape are ordinary types of the kernel, so they may be →, ≡ or multimaps. No other information on an entry.
- The source of an entry may be a construction on the apex that preserves colimits: W, A ⊗ W, A × W, W ×_G A, |W|. This gives both function objects, the core and functions between members of a family.
- Cells of structures are not a new notion: a cell between two structures over W is a structure over the cylinder on W, read by Rule 1.

**Rule 4, gluing.** Let X be a finite colimit, and let a family be given over each piece, with ≡-squares over the arrows of the diagram. Let E be the colimit of the total objects. Then each comparison E_i → X_i ×_X E is ≡. One operation with one conclusion. If it holds for lax arrows as well, with fibrations as families, it should be stated in that form only.

**Perhaps Rule 5, (gen).** W is the full image of its objects. Wanted for "fully faithful and essentially surjective". Not a rule if Rule 4 in its lax form gives it.

**Definitions.** Named, closed up to their parameters, unfolding by a cell of type ≡.

**What I would not expect to see:** a rule with a generic point as a premise, a side condition that is not typing or fullness, a label on an entry, a table of prescribed choices, a list of cases, a truncation level that is anything other than a definition, and two rules with the same conclusion.

**Which result needs which rule.**

| Wanted result | Rules |
|---|---|
| Composition, naturality, Eckmann–Hilton | 1 |
| Uniqueness of inverses, two out of three, moving a structure along an equivalence | 1, 2 |
| Limits, function objects, ℕ, free objects, localisations, truncations, Core | 3 |
| Disjoint coproducts, ΩS¹ ≃ ℤ, effective quotients, ℕ is a set, Yoneda, classifying objects | 4 with 3 |
| Fully faithful and essentially surjective | 4 in the lax form, or 5 |
