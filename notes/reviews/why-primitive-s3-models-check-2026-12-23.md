# Check of the models in `why-primitive.md` §3

*2026-12-23, thread "Check kernel derivations and research answers". This is an independent reading by hand, at argument level. I did not write the note. It covers §3.1 ((fib) is independent) and §3.2 (`lift` and (higher) at limits). Each model is checked against every rule of `spec/kernel-summary.md` that it is meant to satisfy.*

## Verdict

- **§3.1 holds**, once three precisions are made (M1–M3). The model shows that (fib), in particular its recursion through templates, cannot be derived from the other rules. M1 narrows the claim from "any model" to models such as C.
- **§3.2 holds only in the scope it states itself**: the schema (LIFT) at one limit. It is not a model of the kernel, because other rules read the replaced limit. So the rows "witness `lift`: model" (§1) and "(higher): model" (§2) should say "model of the schema (LIFT) at one limit, not of the kernel". As the table stands, they read as independence results for the kernel (M4).

## §3.1: (fib)

The rules that produce elements of fibration types are a variable, ind, gp(e), (tr-mark), the fillers of (DESC_{k+1}), and (fib) (sheet §7, "How an element arises"). With Cocart_T(p) inhabited exactly when E ≃ ∅, each rule other than (fib) is checked below.

- **(proj), (inst).** Correct. ∅ must be *strict*: a map into ∅ is invertible. Then (p ↓ X)^♮, [⟦D¹⟧, E]^♮ and Hom_E(x, y) are all ∅, and every cell of (CF-1) is a cell between maps out of ∅. Strictness is derived (`u-coprod-and-set-grpd-terms.md`, D1), but the note should name it as an input.
- **(ind) with a fibration type as motive, and with Q(b).** Correct. E ≃ ∅ is invariant under equivalence, so moving along any cell of type ≡, objects included, preserves it.
- **(FIB-tr), (tr-mark), (tr-lift).** Correct. c₀*∅ ≃ ∅, every family in ∅ is indexed by ∅, and Dist holds vacuously.
- **(DESC₀). M2.** The reason given, "the glued object is a colimit of the total objects", is (DESC-univ), and that holds only at μ = all. At a partial μ, argue as follows. ∅ → S, with its unique element, restricts to the same descent data, because each E_x is ∅. (DESC₁) applied to the identity of the data gives a map glue(e) → ∅ over S. So glue(e) ≃ ∅ by strictness, and gp°(e) has its element.
- **(DESC_{k+1}), (DESC-univ).** Correct. DistPres and CC between empty fibrations hold vacuously.
- **FULL. M1.** FULL accepts fibration marks in ms (sheet §6). In the model, Full(L; x. c : A cocart) is then the full sub-object on the points x with E(x) ≃ ∅, and (FULL-uni) has to hold for that test.
  - In C, the inductive (∞,ω)-categories, this holds. Objects form a space, and the locus is closed under equivalence.
  - In "any model of the kernel", for example sheaf models read at global points, the points with empty fibre need not cut out a sub-object.
  - So the model should be built over C, or over a model in which this locus is a full sub-object. The phrase "the types are properties" covers (ind) but not FULL's existence clause.
- **(fib) fails.** Correct: the certificate for Cocart(1_⊤) has no value, since ⊤ ≄ ∅.
- **Certificates without recursion. M3.** Correct.
  - A (CF-hom) member that is complete at stage 0 contains no fib, so in the model it gives Hom_E(x, y) ≃ ∅ at the generic pair.
  - Substituting x = y puts the identity in ∅. So E has a map to ∅, and E ≃ ∅ by strictness, not only "E is empty".
  - Templates for Dist, DistPres and CC concern fibrations that are already empty, so they hold trivially.

No rule other than these produces a fibration element, and the rules that consume one only have fewer instances in the model. So the model holds against the whole sheet except (fib).

## §3.2: `lift` and (higher)

**At the one limit.** Correct, with two remarks.

- *ℰ.* The coinductive walking equivalence has all parallel pairs filled. In the inductive model C its two points are not joined by a path: its arrow is invertible only coinductively. The note should give a source or a proof for "in C nothing makes it contractible". This is the known difference between the inductive and the coinductive (∞,ω)-categories, where the coinductive ones are the localization at ℰ → ⊤.
- *Cells of cones with prescribed ends.* These need fillers in 𝒦(W, ℰ) for every W, not only in ℰ. That follows if ℰ is coinductively contractible, because the homs [W, ℰ] inherit it. One sentence should say so.

Then β, Λ on cells, and `cmp`, with comparisons in P alone, hold, and `lift` fails at (p, 0) and (p, 1). (higher) fails with P × K.

**M4. Against the kernel.** Other rules read the replaced object, so the model is not a model of the kernel.

- If P is a product, (A1) and (C1′) say that certain maps into it are invertible, by `const`, and P × ℰ breaks them.
- If P is a pullback that defines Core, a cotensor, or (p ↓ X)^♮, it breaks the rules that use that object.
- DESC speaks about chosen pullbacks.

The note says this in its last paragraph. So the result is that `lift` and (higher) do not follow from the rest of the row BREP at one limit. The tables in §§1–2 should carry that scope.
