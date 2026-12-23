# Why each rule of the kernel is primitive

*2026-12-23, ledger E34. By "Rewrite the kernel summary sheet". It goes through `spec/kernel-summary.md` §§1–9, rule by rule and clause by clause. It continues the list in `primitive-rules.md` §1. Argument level. The results marked **new** are unchecked, except those of `signatures-reduced.md` §§1–2 and §3.1 here, which are checked with repairs made. The models of §3 are checked in `reviews/why-primitive-s3-models-check-2026-12-23.md`.*

**A model in which a rule fails is not a reason to keep the rule.** It only shows that the rule adds strength. The reason to keep a rule is a result that is wanted and needs it. §0 lists those results, and the rules for which I found none.

How to read the second column of §§1–3:
- **model:** there is an interpretation in which this rule fails and the others that are named hold, so it cannot be derived from them;
- **open attempt:** a named thread is working on it, or a derivation is waiting for a check;
- **untried:** no model and no attempt is known;
- **leaving the kernel, being replaced:** another thread is removing or redesigning it. **Open question**, then, how much of its behaviour the new rules give;
- **not an assumption:** a definition, a condition or a program, which adds no strength.

## 0. What each rule is wanted for

*Wanted* means: in the table of constructions at the head of spec chapter 9, or one of the aims of chapter 0. A use by another derived rule counts only if that rule leads to one of these. The uses are read from the spec and the notes. "I found none" is a statement about that search.

| Rule or clause | Wanted result that needs it |
|---|---|
| (coh) | the theory itself |
| t ≡ u and its rules | every universal property, since it is stated with ≡. Function sets, quotients and ℤ mention invertible cells in their definition |
| inverse data give ≡ (witness `data`, or group (B)) | every equivalence shown by two maps that are inverse, such as encode–decode for Hom_{⟦Γ⟧}(a, b) |
| limits | homs, commas, pullbacks, h-levels |
| initial models | ℕ, ℤ, lists, truncations, colimits, free objects |
| BREP with Δ and Φ both present | none, and none is needed: it is one rule in place of the last two |
| (uniq) for maps | induction on ℕ and shapes (chapter 9 §9.4) |
| (higher) for directed cells | that a lax limit classifies lax cones with their directed cells, an aim of chapters 0 and 6. Derivable, unchecked (`brep-without-higher-cells.md`) |
| sorts over a base | families over a set and their total objects (§9.4), R-U, images. The base model is needed for soundness (`brep-without-higher-cells.md` §5) |
| nested signatures | rose trees and R-U. Derivable for these (§4 there) |
| `acc`: P × (U ⊗ V) with sorts, and nested signatures with other boundaries | **I found none** |
| **`linv_p` on a sort, p ≥ 2, with V_d(F)** | **I found none.** It feeds contraction (A, A ▸ B) → B at targets B with a `grpd_{p+q}` datum. For function sets and for contraction at (∞,1)-categories p = q = 1 is enough, and `linv_1` is empty |
| **`grpd_k` on a unary operation p : S → T** | **I found none.** The spec offers it for "a family of groupoids over a directed X" and names no instance. The relative datum as a *definition*, and (GRPD-intro-rel), are not affected |
| `grpd_k`, `⋆^{≤n}` on a sort | truncations, quotient sets |
| `inv` on an operation or a cell | ℤ, localisations, pseudo colimits |
| FULL with entries Inv | homs of free objects on graphs (T-graph), where it extends a statement from the vertices to a generic target |
| **FULL with fibration types** | **I found none** outside statements about those types |
| (G-abs) | homs of free objects on graphs, through (T-hom-pt). There one operation of fixed arity, (wh), is enough (`g-abs-uses.md` §9) |
| fibrations with transport along lax cells, and its universal property | directed path induction (DJ), encode–decode, the Grothendieck construction |
| (DESC₀) | disjoint coproducts, effective quotients, encode–decode |
| (DESC₀) at a diagram with arrows that are not invertible | the Grothendieck construction over an arrow (G₁), and so encode–decode for graphs |
| (DESC₁), for maps | the map `dec` of encode–decode, assembled from its pieces |
| **(DESC_{k+1}), k ≥ 1, at directed θ** | **I found none.** At θ of type ≡ it is uniqueness of glued maps, which is wanted |
| (DESC-univ) | universal coproducts, total objects as colimits |
| the rules at v = − | (T-hom-pt), and so T-graph; fibrewise localisation |
| multimaps, planar composites, (SLOT-coh) at invertible cells | ⊗, the closed structure, function sets |
| (SLOT-coh) at directed cells | A\C on directed cells: naturality of evaluation and the cuts of cells (chapter 8 §8.3) |
| (A1) | projections out of ⊗, so weakening |
| (C1′) | function sets as they are derived now. If a cone may have an entry e : A × W → C, they need no comparison of ⊗ with ×, and the remaining uses are in Core and (EQ-pt). "Rebuild invertible cells in CaTT style" is going through them |
| (CONN) | tests at points, (EQ-pt) and (GLB), and through them (T-hom-pt) |
| filler tables, (FIL) | for limits none (`brep-without-higher-cells.md` §1). For descent data, while these are computed from an index |

The rows in bold are on the removal list in `ad-hoc-primitives.md`. The models in §§1–3 below stay as information about what a removal would lose.

## 1. Core and invertible cells

| Rule or clause | Status | Reason |
|---|---|---|
| structural rules, (op) | not an assumption | |
| (coh), both cases of the side condition | the theory | |
| t ≡ u with (refl), (ind), comp | being replaced | "Make the kernel uniform in CaTT style". The earlier reason, that no finite context of arrows says that a cell is invertible, says something about contexts of arrows. It is not a reason to add a type with an induction rule |
| (ind): the list Q(b), and a fibration type as the motive | leaving the kernel | with the fibration types |
| witness `data` | model, for the core rules only | read ≡ as paths in ω-categories that are not complete. An equivalence is then not always a path. Not checked against (C1′) and DESC |
| witness `coh` | untried, given the rest | strict equality for ≡ in weak ω-categories refutes it for the core rules only |
| witness `lift` | untried for the whole kernel | §3.2 is a model of the schema (LIFT) at one limit only |
| witness `cmp` | untried for the whole kernel | the same, with cmp replaced by a cell that is invertible only by an infinite tower |
| witness `const` | see (A1), (C1′), (CONN) | |
| opaque definitions | not an assumption | unfolding removes them |

## 2. The formers

| Rule or clause | Status | Reason |
|---|---|---|
| (LIFT) | a schema | its strength is in its rows |
| BREP with Δ empty: limits | model | CaTT alone has models without limits |
| BREP with Φ a sort: initial models | model | the same |
| BREP at other Φ | **derivable**, checked | `signatures-reduced.md` §1. Its cone cells have left the kernel. The rule itself is kept, since the restriction to pure cases would be an extra condition |
| (BREP-cone), first line | model | terms of System F (`binder-representability.md` Proposition B.2), for the fragment there |
| (higher) | **derivable, new**, from (uniq) for maps and one statement about shapes | `brep-without-higher-cells.md` §2. §3.2 is a model of a schema without (uniq), at one limit only |
| (SORT), bases and base parts | not an assumption | conditions on a signature |
| labels `ps`, `mix` and `inv` on operations | **derivable, new** | `signatures-reduced.md` §2 |
| label `inv` on a (CELL) | follows the choice for invertible cells | an entry that is an invertible cell |
| (PAR), nested signatures | **derivable, new**, for boundaries that use the nested object through its recursor | `signatures-reduced.md` §3.2. Other boundaries: open attempt, this thread |
| `acc`: colimits and ⊗ | **derivable, new** | they unfold into entries out of `lim` objects (`signatures-reduced.md` §3.1) |
| `acc`: × | **derivable, new**, but for P × (U ⊗ V) | the same. No use of that case was found (§0) |
| `acc`: homs and cotensors of the above | **derivable, new**, with the condition of (PAR) | `signatures-reduced.md` §3.2 |
| `lim`: V_d(F) | needed for `linv_p` on sorts only | no wanted use (§0) |
| labels of indexes | **derivable**, checked | entries of type ≡ in a cone (`brep-without-higher-cells.md` §1) |
| filler tables, (FIL) | not an assumption | conditions |
| (FULL-form), (FULL-pr), (FULL-uni), (FULL-lift) | open attempt | "Review the conservativity reduction proof", "Check the strict inner interchange proof" (`primitive-rules.md` §5) |
| (G-abs) | model, and an open attempt at a weaker rule | parametrized spectra (`g-abs-uses.md` §6). "Check the strict inner interchange proof" |

## 3. Fibrations, descent, multimaps

| Rule or clause | Status | Reason |
|---|---|---|
| fibration types, (proj), (inst), (fib), certificates | leaving the kernel | "Settle the kernel mark judgment". §3.1 is about the old rules. It shows that they needed (fib), and is not a reason to keep them |
| (DESC₀) | model | `descent-vs-init.md` §3 |
| (DESC_{k+1}) | open attempt | "Extend classifiers and fibration colimits" (S59) |
| (DESC-univ) | open attempt | the same |
| (FIB-tr) with (tr-mark) | model | modules over (ℤ, ≤) (`detection-rules.md` §3), against the clauses of Cocart, limits and colimits |
| (tr-lift) | model | against the clauses and transport over ⊤ (`kernel-shortcuts.md` §4) |
| the rules at v = − | untried | D is a symmetry of the rules (`kernel-duality.md`). Whether v = − follows from v = + is not known. See §4 |
| multimaps, planar composites | model | no unary statement gives A\C (`chapter8-brep.md` Theorem N) |
| (SLOT-coh), each kind of cell | open attempt | "Settle chapter 8's multimap judgment" |
| (A1) | model | Day convolution over a discrete monoid (`primitive-rules.md` §3) |
| (C1′) | open attempt | "Check the strict inner interchange proof", at W = ⟦D¹⟧ first |
| (CONN) | open attempt | the derivation in `derive-connections.md` has a failed step (`reviews/derive-connections-check-2026-12-23.md`) |
| `trunc n`, `grpd_k`, `linv_p` | not an assumption | telescopes |

### 3.1 (fib) is independent [new]

*The model.* Take C, the inductive (∞,ω)-categories. (Another model will do if in it the points with empty fibre form a full sub-object, which FULL needs, M1 of the check.) Its initial object ∅ is strict: a map into ∅ is invertible. Keep everything except the fibration types, and read them as follows. Cocart_T(p) and Cart_T(p), for p : E → X, have an element iff E is the empty object ∅, and then exactly one. Dist, DistPres and CC keep their meaning, over such e.

- *(proj), (inst).* Let E ≃ ∅. Every clause has a value. The cells and the elements of Inv are between maps out of, or into, objects with a map to ∅, and such objects are ≃ ∅. The hom map of (CF-hom) has the total object Hom_E(x, y) over E × E ≃ ∅, so it is empty and has Cart. DistPres of a map out of ∅ holds, since a family in ∅ is indexed by ∅.
- *(ind), FULL.* The types are properties and are invariant under ≡.
- *(FIB-tr), (tr-mark), (tr-lift).* They hold for E ≃ ∅ in the given model.
- *(DESC₀).* A datum has E_x ≃ ∅ at every object variable. The map ∅ → S restricts to the same datum. So the identity of the datum gives, by (DESC₁), a map from the glued object to ∅, and the glued object is ≃ ∅. This holds at every μ. *(DESC_{k+1}), (DESC-univ)* hold as before, at fewer data.
- *Both variances.* D(∅) ≃ ∅.
- *(fib) fails.* The kernel has a certificate for the identity of ⊤, and ⊤ is not empty.

A certificate without recursion adds nothing: it gives each clause by terms that are complete, so it gives an element of Cart(Hom_E(x, y) → Hom_X(px, py)). Then Hom_E(x, y) is empty at the generic pair. But over the diagonal it contains the identities, so E is empty. So in this model all certificates without recursion are valid, and it is the recursion that fails.

*What it shows.* (fib) is the only source of fibrations that are not empty. All of §7 of the sheet says nothing without it.

### 3.2 `lift` and (higher) do not follow from the rest of the schema at one limit

Let the given model be C, the inductive (∞,ω)-categories, and let ℰ be an object with two points 0 and 1 in which every parallel pair of cells is filled, and in which 0 and 1 are not joined by a path. The coinductive walking equivalence is such an object: in C nothing makes it contractible.

- *`lift`.* Replace one limit object P := lim_Θ[θ] by P × ℰ, with legs through P, and Λc := (⟨c⟩, 0). β holds. For k ≥ 1, cells of cones lift with any prescribed ends, since ℰ has the fillers, and their comparisons are paths. So (LIFT) holds at this limit with `cmp`. But (p, 0) and (p, 1) have the same image, the lift of the identity cell between their images joins them, and it is not a path. So `lift` fails.
- *(higher).* Replace P by P × K with K any object with a point. Then the case k = 0 holds, and (higher) fails.

These are models of the schema at one limit. They do not show that one clause can be dropped everywhere while (C1′) and DESC are kept, since those speak about the chosen limits.

## 4. The ones nobody has tried

In the order in which I take them, narrowest first.

| Item | First step |
|---|---|
| v = − from v = + | a cartesian fibration q over X should be the hom of a cocartesian fibration over ΣX, whose fibre over 1 is the collage of q. If the collage can be built without descent at v = −, then (DESC₀)^− would follow from v = + |
| `coh`, given the rest | ask whether the rows of BREP at free objects ⟦Δ⟧ already join two coherences |
| `data`, given DESC and chapter 8 | a model in ω-categories that are not complete |
