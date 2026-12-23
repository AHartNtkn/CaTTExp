# Cold reading of the cores prompt r6, density version (2026-12-22)

*Text read: `conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md` as of PR 2198, read alone. The reader had read an earlier version (PR 2076), so this is a fresh read of the text and not a first contact with the topic. The mathematics of the sketches was not checked.*

**Verdict.** A researcher could start from the file. Findings 1–4 should be settled before it is sent.

## Substantive

1. **"Equivalent target" is claimed for more than the list proves.** The question says that (EF), (CONE′) or (CYL), for all objects, is equivalent to (D) for every W. The reduction in the (D)^2 item goes "by induction through homs". That induction ends only when the cells of W are invertible from some level on, so it gives (D)^k for every finite k. For a W with non-invertible cells at every level it needs a coinductive argument, and none is given. Either supply one, or say "equivalent to (D)^k for every finite k".
2. **What to do with (D)^k for all finite k.** This gives every k-core, which is the use, but the question says that only (D) for every W is asked for. State whether it counts as a solution. If the two are not known to be equivalent, say so.
3. **"Structure interpreting items 1–8" is not defined.** Say what kind of object it is (for example an (∞,1)-category with a second monoidal structure ⊗, an interval I and the constructions listed), in which sense constructions hold in slices, and whether ⊗ and Dⁿ are data or are determined. A countermodel cannot be checked without this.
4. **Cheap answers.**
   - The part "If density fails" asks for a term that has the lifting rule *in the countermodel*. A term that works only in that one structure would answer it and would be of no use. Ask for the lifting rule in every interpretation.
   - "What would count" does not mention the fallback or its smallest case. A solution of the case Hom_A(x, a) ≃ I alone would leave (D)^3 open. Say that it is partial.
5. **The range of A in (CONE′) and (CYL).** "With X, C, P as in step 4" points to a step where A is an (∞,1)-object. State the A meant here: A → I with A₀ groupoidal, and cells at levels ≥ k + 1 invertible. In (CYL), say which map X → J is used to attach J.
6. **The last parenthesis of the fallback.** When Hom_A(x, a) is groupoidal, the evident map is Σ Hom_A(x, a) → A, not ΣI → A. The sentence reads as if it were the same question.
7. **Step 2 of (D)^2** uses a map E_W → W^◁ that is not given.

## Relevance

The low-core item is needed only for N, graded sequences and Q(X, i). It could be cut to those definitions. The decorated-structure bullets are long for something that "settles nothing", but they rule out an obvious family of countermodels, so I would keep them in shorter form.

## Fixed in place

- Defined: groupoid point, fully faithful, (∞,1)-object. (D)^1 is stated and shown trivial, since the induction starts there.
- Added that (D) holds in the ambient, so that nobody answers with that.
- Removed the p-low core and "the low test of cut d", which are not used, and the remarks "checked by a second reader".
- No file paths, ledger ids, links into the repo or history remain.

## Second pass (after PR 2210)

All seven findings are settled in the text. One wording fix: the first form of solution now says what is to be derived. Nothing substantive is left.

## Third pass (the parts added in PR 2235)

The new parts are relevant, contain no project context, and can be used by an outsider after these edits, made in place:
- (COLL) said "and likewise for cells between maps", but cells between triples were not defined, and with ⊗ they would be lax. The implication to (D)^k uses only spaces of maps, so the clause is removed.
- (COLL) now says which cells φ preserves: cocartesian over Z₁, cartesian over Z₀, at every level.
- The implication (COLL) ⟹ (SEG) needs the composite A → M → A to be the identity. The argument is now given: both have the triple (1, 1, 1).
- The exponentiability assumption names the functor and says that it is not part of items 1–8.
- The Collage question says which answers are partial. Otherwise a check in the ambient alone would answer half of it.

The mathematics of the exponentiability item is being checked separately and was not checked here.
