# Check of the researcher note "First and last structures by one comparison" (commit 81cb1010), and a comparison with S122

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. I read [the note](../conjectures/answered/first-and-last-2026-12-23.md) and [its proofs](../conjectures/answered/first-and-last-proofs-2026-12-23.md) at 81cb1010. I read them against `spec/kernel-summary.md` §6, against `signature-places.md` (S122) and against my check of it, `reviews/signature-places-check-2026-12-23.md`. Argument level.*

## Verdict

**The note is sound.** The comparison test is a correct *soundness theorem* for first and last structures. Both passes hold. The four conditions are read off the table correctly. The pasting lemma holds, and it is the known fact that (∞,d)-categories form a sub-category of the (∞,ω)-categories closed under limits and colimits. X ⊔ X and X ⊔ Y as last inputs are sound. `trunc n` on a last carrier, B\A as a motive of (nat) and an input A ⊔ X are all refused.

**Which proposal is sounder and simpler.** Both are sound on their stated scope. **S122's table is the simpler condition, and the safer one to put on the sheet.** Every signature it admits is already covered by the soundness, Theorem R, T5 and canonicity rows. The comparison test admits more, and its own Scope paragraph says those rows are not established for the enlarged instances. What the comparison test adds is the reason S122's table is sound: S122's places are its simplest certificates, as the note itself says. The extra signatures it admits (X ⊔ X, X ⊔ Y, sources such as |X|) are, as far as I found, expressible in S122's form after splitting or transposition. So the extra generality buys notation, not results. On the core, S122 at k = 1 has **one assumption fewer**, because it derives "groupoids are closed under colimits" from (effective) at →. In the kernel, X[q] is the present `grpd_{d+1}` clause in a uniform dress (§3). It is the better *statement* of the clause that remains at k ≥ 2.

**Recommendation.** Put S122's table on the sheet. Cite the comparison theorem as its soundness proof in `kernel-soundness.md`. Write X ⊔ X and X ⊔ Y only as notation for two entries. Keep S122 §3 for k = 1. For k ≥ 2, state the clause in the note's form, `X[q]` read by depth, with the pasting lemma as its justification, until `k-core-theorem.md` is read against the present rules.

| Point pressed | Verdict |
|---|---|
| The extension calculation (outgoing, incoming, one leg, boundaries) | **holds.** It is the lemma of `reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md` §2 and its dual, for strong morphisms |
| The two passes: act (back/forth), then joint preservation | **hold** (§1). The adjunction argument for nested binders is right, and the composite with the carrier projection is needed, as the note says |
| "All four conditions are read off the table" | **yes** (§1.3). The grammar is act, `lim` is the limit row, "linear" is the colimit row, and (nat) is forth on C |
| Pasting lemma: X[q] has limits and colimits computed on underlying objects, for every q between globular pasting diagrams | **holds** (§2), as the (∞,d)-categories for the depth d of q. One step needs a sentence: the condition "in families" |
| X ⊔ X and X ⊔ Y as a last input | **sound** (§4). They are equivalent to two entries. Nothing new is expressible |
| `trunc n`, B\A, A ⊔ X | **all refused** (§5) |
| Rows for enlarged instances (Theorem R §5.0, T5, canonicity) | **not established**, as the note says. Not needed if the sheet takes S122's table |

## 1. The comparison test

### 1.1 The extension calculation

Let E be the category of structures on a prefix, and e : S → T the next entry. Then the new category is the pullback of the arrow category along (S, T).

- **Outgoing.** For a colimit x = colim xᵢ, the space Map(Sx, Tx) → limᵢ Map(Sxᵢ, Tx) is an equivalence as soon as colim Sxᵢ → Sx is invertible. The target only acts on maps. This is exactly the lemma I used for S122.
- **Incoming.** The dual statement holds over t, with t in the diagram. The examples are right:
  - K ×_K K ≃ K for a fixed output;
  - K → K × K fails without the base vertex.
- **One leg.** At a single map f, the conditions "S(f) invertible" and "T(f) invertible" give transport and restriction. That is the content of the morphism telescope and of (nat). ✓
- **Boundaries.** A cell entry is an extension from its boundary. With the shape inserted at its gap, the same calculation applies to the fibre. ✓

### 1.2 Binders

For ∀Y.A with parameters M:
- act(M, ∀Y.A) := forth(M, A) transports a competitor along a change of parameters;
- the terminal section R is then right adjoint to p : E → B, so it preserves limits;
- the joint test makes the carrier projection preserve limits;
- the composite preserves limits.

The dual holds for μ, with "unbased". I checked the claim of point 3 ("the adjunction of the section alone proves nothing about the carrier projection") on S(X) := μ(Y; z : ⊤ → Y; a : X → Y) = ⊤ ⊔ X. The section is a left adjoint, but the entry z has a fixed source ⊤, which fails the empty colimit. So S is refused, correctly.

### 1.3 The four conditions

- The covariant grammar is act at every depth: back for μ, forth for ∀, with a fixed base.
- `lim` is the limit row.
- "Exactly one linear source, the rest fixed" is the colimit row, in its simplest certificate: projection, then tensoring by fixed inputs, then base change along a displayed fibration.
- (nat) is forth on C with its sources over Γ.

These are the four places of S122's table. ✓

## 2. The pasting lemma

**Statement.** For q : P → Q in Θ between nonempty globular pasting diagrams, [⟦Q⟧, X] → [⟦P⟧, X] is invertible iff X has `grpd_{d+1}`, where d is the first depth at which the vertex map is not bijective.

**The steps.**
- Steps 1 and 2 hold. A collapsed interval, or a missed vertex, forces every arrow of each H = 𝒦(W, X) to be invertible.
- Step 3 holds. It is the Segal decomposition with retractions in the arrow category.
- The converse holds. At depth d one maps into groupoids, and pasting diagrams have contractible groupoid completion.
- The indexing is right: collapse Dᵏ → Dᵏ⁻¹ has d = k − 1, and the long edge has d = 0. The script checks this at points.

**Limits and colimits on underlying objects.** The class is the (∞,d)-categories. The inclusion has both adjoints: the localisation that inverts cells above d, and the homwise core. So the class is closed under limits and colimits computed in C, for every q. ✓ This is an ambient theorem, as the note says. In the kernel it is the present clause "objects with it are closed under colimits".

**One sentence to add: the condition is "in families".** The proof tests all H = 𝒦(W, X). That X is (∞,d) gives that 𝒦(W, X) is (∞,d) for every W. The reason: an n-cell of 𝒦(W, X) is a map W ⊗ Dⁿ → X, and for n > d it factors through the (∞,d)-localisation of W ⊗ Dⁿ, where the generic n-cell and all its naturality cells are invertible. The note uses this ("using only W = ⊤ would miss the requirement on families"), but it does not prove it.

**What it is in the kernel.** By "two presentations", the kernel exports X[q] as Inv(ev_{d+1}), that is `grpd_{d+1}`. So Core(Y) = ∀(X[q], e : X → Y) is the present clause, indexed by q instead of k. The arbitrary q add nothing syntactic. They only explain why no other q could be wanted. It also explains why the free loop and the parallel pairs (truncation) are outside: they are not maps in Θ.

## 3. The core: one assumption fewer, or one uniform clause

| | S122 §3 | X[q] |
|---|---|---|
| k = 1 | Core is an ordinary last structure. "Groupoids are closed under colimits" is Theorem 1, from (effective) at → | the clause at q = (D¹ → D⁰) |
| k ≥ 2 | open (S122 §4) | the clause at Dᵏ → Dᵏ⁻¹, justified by the pasting lemma |
| Assumptions | none beyond the sheet, at k = 1 | the ambient closure theorem, at every k |

Neither derives the k-cores for k ≥ 2 from the other rules. The two fit together: S122 for k = 1, and X[q] by depth as the statement of the clause that remains at k ≥ 2.

## 4. The new admissions

- **X ⊔ Y as a last input.** X ⊔ Y = μ(Z; a : X → Z; b : Y → Z) passes the joint colimit test. The structures are closed under colimits computed on carriers, so the last structure exists. ✓ An entry X ⊔ Y → F is (lift) of the coproduct applied to two entries X → F and Y → F.
- **X ⊔ X** is the same, with X at both injections. ✓
- **In general,** a source that preserves colimits jointly in several carriers is a coproduct of sources in one carrier each, since C × C is also the coproduct C ⊔ C in Pr^L. So it splits into several entries. Example: X × X fails and X ⊗ Y fails (the mixed terms), as the note says.
- **A single-carrier source that preserves colimits but is no tensor,** such as |X| = μ(Z[q]; η : X → Z), is also sound. An entry |X| → F(X) transposes to X → Core(F(X)), which is an open target, so it is already in S122's form.

I did not prove that every certified source transposes in this way. I found no counterexample among the formers on the sheet.

So the admissions are sound. I found none that gives a result S122's table cannot state. They are worth having as notation only.

## 5. What is refused

- **`trunc n` on a last carrier.**
  - As an entry, its source [∂Dⁿ⁺², X] or P_{n+2}(X) is a cotensor. That fails the colimit row.
  - As a carrier condition X[q], the pasting lemma gives only `grpd_{d+1}`, which every groupoid passes. The parallel-pair shapes are outside Θ.
  - The S¹ argument in the note shows that no last "set over Y" exists at all. That matches §2.2 of my S122 check: any admitted last property is closed under colimits, and no `trunc n` is.

  ✓
- **B\A as a motive of (nat).** B\A = ∀(Z; (B, Z ▸ A)) fails forth, because the source (B, Z) has B varying. Under another binder it still fails: (B\A)\A has the source B\A, which has support in B. ✓ This is the sheet's present rule.
- **An input A ⊔ X** fails the empty colimit at the entry with fixed source A. ✓
- **The false case (X, z : ⊤ → X, p : X → A).** The note keeps the base, so it is refused by the limit row over t: a constant preserves limits only over its value at t. ✓

## Items

| Item | Owner |
|---|---|
| Choose S122's table for the sheet, cite this theorem as its proof, and write X ⊔ X / X ⊔ Y as notation | "Make the kernel uniform in CaTT style", which owns the sheet |
| State the k ≥ 2 clause as X[q] by depth, with the pasting lemma and its "in families" sentence (§2) | the same thread |
| Cite the comparison theorem in the (form)/(lift) rows of kernel-soundness S.2 when the sheet changes | this thread |
| Rows for signatures beyond S122's table (Theorem R §5.0, T5, canonicity) | needed only if the sheet admits them. Then it is this thread, with "Review the conservativity reduction proof" |
