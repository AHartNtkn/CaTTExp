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
| (coh) | the theory itself. Its equations t ≡ u follow from the composites, identities and unit laws with the other rules (`associativity-from-connection.md` §0); they stay for uniformity |
| t ≡ u and its rules | every universal property, since it is stated with ≡. Function sets, quotients and ℤ mention invertible cells in their definition |
| inverse data give ≡ (witness `data`, or group (B)) | every equivalence shown by two maps that are inverse, such as encode–decode for Hom_{⟦Γ⟧}(a, b) |
| limits | homs, commas, pullbacks, h-levels |
| initial models | ℕ, ℤ, lists, truncations, colimits, free objects |
| last structures with the carrier in a target | streams and other coinductive objects, by the default to the most general version. No result on the list of `wanted-results.md` needs them. They cost no rule: excluding them would be an extra condition |
| (nat), (nat-β) | uniqueness of maps out of an initial model and into a limit, in every dimension; naturality of opaque definitions (`ad-hoc-primitives.md` §2.3) |
| (uniq) for maps, derived from (nat) and (unit) | induction on ℕ and shapes (chapter 9 §9.4) |
| (lift) and (unit) with inputs beside the carrier, so (shape) | that a k-cell between multimaps is a multimap with an input ⟦Dᵏ⟧. With it a lax limit classifies lax cones with their directed cells, an aim of chapters 0 and 6 (`brep-without-higher-cells.md` §2) |
| sorts over a base | families over a set and their total objects (§9.4), R-U, images. The base model is needed for soundness (`brep-without-higher-cells.md` §5) |
| nested signatures | rose trees and R-U. Derivable for these (§4 there) |
| `grpd_k`, `⋆^{≤n}` on a sort | truncations, quotient sets |
| entries of type ≡ in signatures and cones | ℤ, localisations, pseudo colimits, pullbacks |
| inversions as sources of a cone entry | the core: ℕ is a groupoid, the objects of Y as a groupoid. Linear entries alone do not give it (`core-and-points-operations.md` §2C) |
| the linear sources A × W and N ×_P W, for a fibration N → P | function sets; functions between the members of a family; equivalences of fibrations and full faithfulness tested on objects; adjoints from universal arrows (`wanted-rows-derivations.md` §§2, 3) |
| (img) | an object of a full sub-object has the property that defines it (chapter 6 §6.8) |
| (gen) | (E′), and so (FULL-uni), and (CORE-uni) for a general W (chapter 6 §6.8) |
| multimaps, planar composites, (SLOT-coh) at invertible cells | ⊗, the closed structure, function sets |
| (SLOT-coh) at directed cells | A\C on directed cells: naturality of evaluation and the cuts of cells (chapter 8 §8.3) |
| (prod) at n = 0, (A1) | projections out of ⊗, so weakening |
| (prod) at n = 2, (C1′) | function sets as they are derived now. If a cone may have an entry e : A × W → C, they need no comparison of ⊗ with ×, and the remaining uses are in Core and (EQ-pt). "Rebuild invertible cells in CaTT style" is going through them |

**Out of the kernel since 2026-12-23**, and no longer in these tables: the fibration types with transport and descent, at both variances (what is wanted back is listed under S108 in `open-issues.md`), FULL and (G-abs), (CONN), `linv_p` on sorts with V_d(F), `grpd_k` on operations, the class `acc`, the labels, and the filler tables with (FIL). The models of §3 stay as information.

## 1. Core and invertible cells

| Rule or clause | Status | Reason |
|---|---|---|
| structural rules, (op) | not an assumption | |
| (coh), the operation case, identities and unit laws | the theory | |
| (coh), the other equations t ≡ u | derived (2026-12-29, by hand, read), kept in the text of the rule | `which-rule-carries-associativity.md` |
| t ≡ u with (refl), (ind), comp | being replaced | "Make the kernel uniform in CaTT style". The earlier reason, that no finite context of arrows says that a cell is invertible, says something about contexts of arrows. It is not a reason to add a type with an induction rule |
| witness `data` | model, for the core rules only | read ≡ as paths in ω-categories that are not complete. An equivalence is then not always a path. Not checked against (C1′) and DESC |
| witness `coh` | untried, given the rest | strict equality for ≡ in weak ω-categories refutes it for the core rules only |
| witness `lift` | untried for the whole kernel | §3.2 is a model of the schema (LIFT) at one limit only |
| witness `cmp` | untried for the whole kernel | the same, with cmp replaced by a cell that is invertible only by an infinite tower |
| witness `const` | see (A1), (C1′), (CONN) | |
| opaque definitions | not an assumption | unfolding removes them |

## 2. The formers

| Rule or clause | Status | Reason |
|---|---|---|
| (form), (lift) for limits | model | CaTT alone has models without limits |
| (form), (lift) for initial models | model | the same |
| (form), (lift) for other last structures | untried | streams are derivable from ℕ and chapter 8 (chapter 9 §9.3, "Semantics") |
| (unit) | model | an object with a non-trivial idempotent, as in a weakly first structure, has the other clauses (`reviews/sheet-section-6-draft-check-2026-12-23.md` §3) |
| (nat) | model for uniqueness: a weakly first structure | without it morphisms out of the first structure are not joined |
| (nat-β) | model | the circle with its rotation has a second reading of (nat) (`ad-hoc-primitives.md` §2.3) |
| the binder ∀Δ.Φ of older notes | **derived**, checked; no longer a rule | `reviews/binder-and-one-rule-check-2026-12-23.md` §§3, 6 |
| (higher) | **derived**, checked; no longer a rule | from (uniq) for maps and (shape), `brep-without-higher-cells.md` §2. §3.2 is a model of a schema without (uniq), at one limit only |
| (shape) | an instance of (lift) and (unit) with inputs beside the carrier. Whether this form follows from (lift) without them is not known. Without side inputs and for maps it is the initial model ⟦Θ⟧. For directed cells and side inputs no derivation is known | whether it follows when arrows between multimaps are defined as multimaps with an input ⟦D¹⟧: `brep-without-higher-cells.md` §7, item 4 |
| the forms of an entry, and the base | not an assumption | conditions on a signature |
| (PAR), nested signatures | **derivable, new**, for boundaries that use the nested object through its recursor | `signatures-reduced.md` §3.2. Other boundaries: open attempt, this thread |
| `acc`: colimits and ⊗ | **derivable, new** | they unfold into entries out of `lim` objects (`signatures-reduced.md` §3.1) |
| `acc`: × | **derivable, new**, but for P × (U ⊗ V) | the same. No use of that case was found (§0) |
| `acc`: homs and cotensors of the above | **derivable, new**, with the condition of (PAR) | `signatures-reduced.md` §3.2 |

## 3. Multimaps and full images

| Rule or clause | Status | Reason |
|---|---|---|
| multimaps, planar composites | model | no unary statement gives A\C (`chapter8-brep.md` Theorem N) |
| (SLOT-coh), each kind of cell | open attempt | "Settle chapter 8's multimap judgment" |
| (A1) | model | Day convolution over a discrete monoid (`primitive-rules.md` §3) |
| (C1′) | open attempt | "Check the strict inner interchange proof", at W = ⟦D¹⟧ first |
| (img), (gen) | independent of each other | `reviews/full-by-image-check-2026-12-23.md` §5 |
| `trunc n`, `grpd_k`, `linv_p` | not an assumption | telescopes |

### 3.1 (fib) is independent [new]

*The fibration types have left the kernel. This model is kept as information about the old rules.*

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
| `coh`, given the rest | ask whether the rules of §9.3 at free objects ⟦Δ⟧ already join two coherences |
| `data`, given DESC and chapter 8 | a model in ω-categories that are not complete |
