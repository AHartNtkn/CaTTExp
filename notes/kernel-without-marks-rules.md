# A kernel without marks: the rules, the surface, conservativity

*2026-12-23, ledger S101. By "Decide whether the kernel needs marks". Continues `kernel-without-marks.md` (called **N** here). This is the draft of the spec change. **Checks, 2026-12-23, all with their repairs written in here and in N:** the basic rules (`reviews/kernel-without-marks-revised-check-2026-12-23.md`), strength (`…-second-check-…`), conservativity (`…-conservativity-check-…`), soundness in the two models (`…-soundness-check-…`), canonicity (`reviews/canonicity-without-marks-check-2026-12-23.md`), and the translation from marks (`reviews/marks-to-equiv-check-2026-12-23.md`). It is argument level throughout, except the lemmas in `rocq/Design/InvertibleCells.v`. The spec is changed since 2026-12-23. Where this note and the spec differ, the spec holds. In particular (GLB) became a lemma and (a′) left both kernels after this note was written. (P) is the proposed kernel, (M) the present one.*

> **§5 checked 2026-12-23** (`reviews/kernel-without-marks-conservativity-check-2026-12-23.md`). Theorem 5.1 holds under two more assumptions: no label `mix` that depends on b or c in the motive of (ind) (C1), and fibration types in contexts only about variables (C2). The direction open in §5.3 is in `marks-to-equiv.md`: argued except for nested binders whose reasons disagree.

## 0. Result

- **Every current rule has a counterpart** (§2). About twenty rules and most of the evidence grammar go. What is new: the types ≡, refl, one rule (path), and five types for the fibration structures.
- **Fibration structures** become types with elements, and (FIB-coind) becomes the introduction rule of those types (§3). It keeps its guard. No projection has to compute.
- **(SLOT-coh) with `inv` cells** follows from (SLOT-coh) without them, by (ind), when the type contains no earlier instance of the `inv` form (§4). For all types it follows if the side condition may read `ind`, which extends the coherence rule. Until that is settled the `inv` form stays. (SLOT-coh⊗) has left the kernel (S96, 2026-12-23).
- **Conservativity** holds in both directions between (P) and the form of (M) in which terms display their evidence, for statements whose types contain no marks, inverses, `ind` or FULL, on the part of each kernel that §5.2 names. For (M) exactly as it stands, one direction holds, and the other holds except at nested binders whose reasons disagree (§5.3).
- **The surface** can stay as it is: `f : a → b` with the attribute `inv` on declarations, and `f⁻¹` (§6).
- **What stays** that the first version of N had as gone, or did not mention (§§2, 7): the labels on signature entries, a label for the gap mark on the diagram of A\ᵐC, and (CONN).
- **The soundness argument for ≡** (`kernel-soundness.md` §55.3) fits these rules, with one step to correct (§8).

## 1. Syntax

```
A, B ::= ⋆ | t →_A u | t ≡_A u
       | Cocart_T(p) | Cart_T(p) | Dist_{p,e}(χ) | DistPres_{e,e′}(h) | CC_{e,e′}(θ)    fibration types (§3); B is not one
t, u ::= … as now, without πᵢ(t; e) …
       | refl_a | ind(A; d; b, c) | comp(A; d)
       | path(t; w) | path°(t; w)                                           w a witness: coh, cmp, lift, data, const (N §1.1)
       | Full(L; x. Π) | pr(q) | …
       | πᵢ(e) | inst(e; δ) | fib_j(𝒞; σ)                                    projections, instances, certificates (§3)
Γ    ::= ε | Γ, x : A                                                        no marks
```
Notation. **Inv(t) := (c : a ≡ b, d : |c| ≡ t)** for t : a → b, and □_t is the square of N §4 (for `ps`) or of Lemma M (for a gap mark). Judgments: contexts, types, terms, substitutions, pasting contexts, and multimaps. There is no judgment for a mark. |c| is defined from ind. Two terms are equal only if they are syntactically identical, **with no exception**: the β-rule for projections of evidence goes.

**A marked hypothesis is three entries.** (x : a → b)^{inv} becomes x : a → b, c : a ≡ b, d : |c| ≡ x. One entry c : a ≡ b, with |c| for x, is equivalent, since (x, d) is a based path. The three entries are better as the translation of a mark: substituting a term t for x gives statements about t itself, and not about |path(t; w)|. §§5 and 6 use this.

## 2. What each current rule becomes

*Kinds:* **same** (restated with ≡), **derived**, **gone** (nothing is left to state), **type** (now a type or a term), **stays**.

### Core and cell marks (sheet §§1–5)

| Current rule | Becomes | Kind |
|---|---|---|
| (ε), (ext), (⋆), (→), (var), (⟨⟩), (ext-sub), (op) | the same, without "a substitution preserves marks" | same |
| (coh), both cases | the same | same |
| (COH-inv) | the witness `coh` | same |
| exception for t⁻ˡ, t⁻ʳ, λ, ρ in the type of a coherence | none is needed for the types that the spec uses. See §4 | gone |
| (S-mark) | (var) at the entries of Inv(x) | gone |
| (S-proj) at `inv`; (DES), (DES-inv) | inverses by ind (N 3.4, 3.5) | derived |
| (S-intro) at `inv`; evidence inv(t; …) | the witness `data` | same, finite data only |
| (OP-inv), (INV-fac), (INV-obj) | N §3 | derived |
| `ps`, (INV⇒PS), (OP-ps), (PS-fac), (S-∀) at `ps` | Inv(□_t), N §4 | derived |
| (LIFT-inv) | the witness `lift(i)`, i : Inv(θ) | same |
| evidence `!`, `can`, `dinv`, `πᵢ(e)`, `inv(e)`, `conj` | terms of type Inv(t). The elaborator writes them | gone |
| evidence `ind`, and (CYL-ind) | (ind), with refl as a rule. A is a cell type, a multimap type or a fibration type. No condition on gap marks | same |
| `grpd_k`, `linv_p`, `trunc n` | the same data. (ε)^{inv} becomes ε : d ∘ s ≡ 1 | same |
| F(Δ, μ_γ) | not needed. Only 𝔉(Δ) is left | gone |
| (opq-mark), M_o, the bit for (CYL-ind) | an opaque definition exports terms, some of type Inv(o[…]) | gone |

(ind) binds b and c in A. As now, it may occur in the substitution of a coherence and not in its type (§4).

### Binding formers (sheet §6)

| Current rule | Becomes | Kind |
|---|---|---|
| (LIFT), rows BREP, FULL, G-abs, tr, DESC | the same. Its cmp has the witness `cmp` | same |
| (SORT), (OP), (CELL) | the same. No entry of a signature has type ≡ | same |
| `inv` or `ps` on a (CELL) | stays as a **label** on the entry, with the present table of allowed labels. The context Γ, Δ is computed to contain the entries of Inv(r) or Inv(□_r), so a model supplies an element, and the legs give one | stays, as a label |
| `inv` on a unary (OP), S `lim` | the same, a label | stays, as a label |
| `mix(P\|Q)` on a multimap (OP) | the same, a label that computes Inv(□_m) | stays, as a label |
| (PAR): "entries not marked `inv`" | "entries without the label `inv`" | same |
| (BREP-form, -leg, -cone, -intro, -β), (higher) | the same. β, cone_h, u, w are arrows with the witness `cmp` | same |
| (BREP-mark) | derived: the elements at the operations of the generic model come from `lift` and `data` (`generic-model-labels.md`) | same |
| μ in lim^μ, colim^μ | stays: it says at which variables, of positive dimension, the cone has the entries of Inv. Cells of cones θ : R u → R u′ too, in (LIFT) and (higher): the component of θ at a labelled variable comes with its element of Inv, also when θ is directed, since Φ(W ⊗ Dᵏ) is computed with its labels. A variable declared `inv` in an index today counts as marked. It becomes a labelled arrow variable, with the same cones and the same descent data. The premise that γ(v) is `inv` is dropped, and F and G keep the label | stays |
| `mix` on the diagram of A\ᵐC | stays as a label (§7) | stays |
| (FULL-form), (FULL-mark), (FULL-uni), (FULL-lift) | N §1.2, for Π a list of Inv(cᵢ(x)) and fibration types | same |
| (G-abs) | the same. Its standing constraint (spec §6.10) is restated, since it speaks of marks: a rule may read a term at a point variable of a groupoid point by point **only if the type of the term is a property**. Inv(t) for a given t is one, and a bare a ≡ b is not (R8 of the second check has a counterexample) | same, restated |
| (FIL) | the same | same |

### Descent, multimaps, h-levels (sheet §§7–9)

| Current rule | Becomes | Kind |
|---|---|---|
| `cocart`, `cart`, `dist`, `dist-pres`, `cc` | types (§3) | type |
| (S-mark), (S-proj), (S-∀), (S-intro) at these | variables, πᵢ(e), inst(e; δ); (S-intro) is a certificate with one template | type |
| (FIB-coind) | the introduction rule fib_j(𝒞; σ) | same |
| (FIB-tr), (tr-mark), (tr-lift) | the same. (tr-mark) gives a term of Dist(λ_c). (tr-lift) takes a term e : Dist(χ) | same |
| (DESC₀), (DESC_{k+1}), (DESC-univ), (LOC-fib) | the same. κ_v and boundary cells come with elements of Inv. gp(e) comes with a term of Cocart(gp(e)) | same |
| (DESC-cc) | gives elements of Inv for the components | same |
| the duality D | the same. **D(t ≡ u) := (Dt ≡ Du)** in this note; the spec reverses ≡ with the arrows (ch. 3 §3.2), which is equivalent. Then refl, (ind), comp go to themselves, and \|c\| to ind(b → a; 1_a; b, c). Only (path) needs a definition, since Dt runs from b to a at dimension ≥ 2: D(path(t; w)) is the inverse of path(Dt; Dw), and D(path°) is derived from path° of Dt. It has no marks to preserve, so that open assumption goes | same |
| (SLOT-coh), `inv` cells in any slot | the same. `inv` is a label on an arrow variable x of the planar context, and σ comes with an element of Inv(x[σ]) for each. Derivable in part (§4) | stays for now |
| (SLOT-coh), directed cells in last slots | the same | stays |
| (SLOT-coh⊗) | no longer a rule (S96, 2026-12-23) | gone, in both kernels |
| (A1), (C1′), (CONN) | the witness `const` | same |
| `mix`: declared, (closure), (cells), `intro`, `conj`, `cut` | Inv(□_t), Lemma M | derived |
| (MIX-intro) | the premise at the evaluations | derived |
| (GLB) | a lemma (spec §3.9) | derived, in both kernels |
| the graded target clause | derived, as in spec §8.1 | derived |
| fill_C, ctr_C of `trunc n` | the same data | same |

**Count.** Gone or derived: ten closure rules for `inv` and `ps`, the clauses for gap marks except (CONN), the evidence forms for closure, substitution and projections, (opq-mark), the exception to syntactic equality and the exception in (coh). New: the type ≡, refl, and (path). Labels stay at three kinds of place, where they compute a context and are read by no rule about a term: the entries of a signature, the index of a limit or colimit, and the cone target of A\ᵐC. **One marked context form remains:** `inv` on a cell variable of a planar pasting context, which the side condition of (SLOT-coh) does read (§4). One clause of (ind) is primitive and is not a consequence of the rest: that elements of the five fibration types move with an entry (§3.1). The witnesses of (path) are the present primitive sources of `inv`, collected in one list. (ind) was there before as (CYL-ind).

## 3. Fibration structures

### 3.1 The types

Each is a record of clauses, read in the present stages. For p : E → X over a base T, with r^♮ : [⟦D¹⟧, E]^♮ → (p ↓ X)^♮:

```
Cocart_T(p):   ℓ : (p ↓ X)^♮ → [⟦D¹⟧, E]^♮
               η : 1 ≡ r^♮ ∘ ℓ
               ε : ℓ ∘ r^♮ → 1,       n : Inv(□_ε)
               τ : εℓ ∘ ℓ|η| ≡ 1
               h : Cart_{E×E}(Hom_E(x, y) → Hom_X(px, py))              at the generic pair
               w : DistPres(whiskering)                                 at the generic triple
Dist_p(χ):     Inv(χ's comparison with the lift), and, for every cell of the base, Dist of the naturality cell in the hom fibration
DistPres(h):   for every χ with Dist(χ):  Dist(h ∘ χ)
CC(θ):         for every cell e with Dist(e), of every level:  Inv(the mixed cell of θ at e)
```
*Displayed evidence.* The lift that Dist compares with is π_ℓ(e), for an element e of Cocart_T(p) (or of the hom clause at that level). So e is part of the raw type: Dist_{p,e}(χ), DistPres_{e,e′}(h) for h between the total spaces of e and e′, and CC_{e,e′}(θ). Below, e is omitted where the context fixes it. Types at two choices of e are related by (ind) at an entry with structure (below).

Cart is the D-image. In η : 1 ≡ r^♮ ∘ ℓ and in τ the type ≡ is between maps and between cells. The unit is a cell of type ≡, and the naturality of ε is Inv(□_ε), which is `ps`. So the only cell that stays directed is the counit, as now.

These types have elements but no ≡ between elements. Two elements are compared through their projections, which are cells. *Why not ≡:* it would need rules that say what a cell between two elements is. Nothing uses it, because each type is a property (`property-certificates.md` §§4.1–4.2). So the B of t ≡_B u, of refl and of (ind) is never a fibration type, and comp does not exist when the motive is one, since its type cannot be written.

*In contexts.* An entry of a fibration type, bound contexts included, is about a **variable** declared before it: e : Cocart(p) with p a variable. The templates of `former-certificates.md` §9.3 did not have this form, and are restated there. An entry at a composite term would not be the image of a marked variable, and Theorem 5.1 would fail to commute with substitution (C2 of `reviews/kernel-without-marks-conservativity-check-2026-12-23.md`). Terms of type Cocart(t) at any t are allowed, as before.

*Where these types may not occur.* A fibration type is not the type of an entry of a signature, of an index, or of a pasting context, planar ones included. An entry e : Cocart(p) over a sort would ask for an initial object among fibrations, and no soundness row has that. The present table of marks on entries excludes it, and the condition has to be stated since the table goes.

*(ind) at these types.* A may be a fibration type, so evidence moves along ≡. An entry may be a map p together with an element of Cocart(p). Then (ind) needs the clause of N §1.1: d is given at one element over the base, and the conclusion holds at any element over the end. Moving p alone does not give this, since there is no ≡ between the element that was carried and the given one. This clause says, as a rule, that the five types are properties. It is primitive: it is not derivable from the others, because formers take elements as arguments. It is the present clause of (CYL-ind), and it rests on the certificates cited above.

### 3.2 (FIB-coind)

> **(fib)** A certificate 𝒞 is a finite set of templates j, each with a context Θ_j, a fibration type Q_j over it, and a recipe. Call a term **free of 𝒞** if no fib_i(𝒞; –) occurs in it, for any i. The recipe gives, for each cell clause, a term over Θ_j that is free of 𝒞; for each fibration clause, a **member**; and for each clause "for every δ : Π", the same over Θ_j, δ. A member is a term of the fibration type that is free of 𝒞, or fib_i(𝒞; σ) with σ free of 𝒞, or such a member moved along a displayed cell of type ≡ that is free of 𝒞. The clauses are read in the present stages, and instances of an earlier stage count as free of 𝒞 in a later one. Then σ : Θ_j gives fib_j(𝒞; σ) : Q_j[σ].

- *What gets simpler.* `inv` and `ps` clauses are now cell clauses: terms of type ≡. So "complete evidence for each `inv` or `ps`" is one more case of "a term in which 𝒞 does not occur". `plain e` is any such term.
- *What must not get simpler.* The guard, **for cell clauses too**. Without it there, a template for a generic map p could take ℓ := π_ℓ(fib(𝒞; id)), η := π_η(fib(𝒞; id)) and so on, and every map would be `cocart` (R1 of `reviews/kernel-without-marks-second-check-2026-12-23.md`). The counterexample to the first version (a template that concludes DistPres(u) and applies inst to its own instance) can be written here in the same way. Terms free of 𝒞 exclude it, and stages work as now.
- *Moving a member.* The present rule moves members along limit comparisons only, and this one along any ≡-cell free of 𝒞. That is sound: the instances closed under such moves satisfy all clauses (R5 there). The motive of the move is the fibration type of the moved map, with no structure on the entry. For Theorem 5.1, (M_e) is taken with the same width.
- *Other elements.* (fib) is the only introduction by certificate. (DESC₀), (tr-mark) and (LOC-fib) also give elements, such as the one for gp(e), as now.
- *`inv` is never a conclusion.* This holds by syntax, since ≡ is not a fibration type. (No Inv templates) is not a condition any more.

### 3.3 Projections do not compute

In (M), πᵢ of supplied evidence is the supplied cell, by definition. This was needed because nothing else related them. Here:

> **Claim 3.1.** Let e be a certificate instance whose recipe gives (ℓ, η, ε, n, τ, h, w) for p. Then the projections of e are joined to the recipe's data by cells of type ≡, by terms that use only the present rules.

*Argument.* Both (ℓ, η, ε, n, τ) and (π_ℓ(e), …) are left adjoint data for the one map r^♮, with a unit of type ≡ and a pseudo counit. The construction ζ_ℓ, ζ_ε, (ζ_η, ζ_τ) of `property-certificates.md` §4.1 joins any two such data. It uses the two families only, and nothing about where they came from. For h, both h and π_h(e) are elements of one fibration type, and the claim applies to them one level up. So every projection, at any depth, is joined to the supplied cell after finitely many steps. The clause w and the types Dist, DistPres and CC have no cell clauses other than elements of Inv, and two of those are joined by N 3.2. ∎

The same argument gives what replaces "at `ind` evidence the projection is ind at the clause, with base πᵢ(d)": by (ind) it is enough to compare at refl, where ind(Q; d; a, refl) and d are two elements of Q for one map.

*Checked 2026-12-23* (`reviews/kernel-without-marks-second-check-2026-12-23.md` §3.1). The argument reads only the first five entries, which are free of 𝒞. One step to add at w: π_w(e) and the recipe's w speak about Dist at different elements for the hom maps, so they are compared after moving along the comparison of the stage before. "Joined" means joined by a cylinder, because from η on the two cells have different types.

### 3.4 The uses in descent

- κ_v for d = 1 is an element of Inv for a map of objects. For d ≥ 2 it is an element of Inv of a cell. So a marked entry of Desc^μ is a pair of entries, and μ says at which v they are present.
- The marked cotensor [⟦D¹⟧, E]^♮ is ⟦D¹⟧\ᵐE. See §7 for its label.
- (tr-cc) concludes an element of T ≡ T′ whose coercion is ≡ to the filler. It comes from inverse data at the two fillers v, v′, with (tr-lift) at k = 1 and the witness `lift`.
- Fib(X) := (E : ⋆, p : E → X, e : Cocart(p)). It was the only context with a mark on a map, and it is now an ordinary telescope.

## 4. `inv` cells in (SLOT-coh)

*How the rule reads.* A planar pasting context Π keeps its label `inv` on some cell variables, as an index keeps μ. The variables are arrows, and A mentions them as arrows. An instance is coh_{Π,A}[σ; i], where i gives an element of Inv(x[σ]) for each labelled x. The witness for the instance is `coh`. The alternative, a variable c : x ≡ y read through |c|, would need an exception for |c| in the type, since |c| is an ind-term.

Let Π be a planar pasting context with labelled cells, and Π₀ the context without them: from each hom, the first node of its pasting context of labelled cells. The *generic instance* over Π is over Π with the entries of Inv(z) added for each labelled z.

> **Claim 4.1.** Let A be a type over Π whose heads are the present bare ones. Then the instance of (SLOT-coh) over Π at A is given by the bare rule over Π₀ and (ind). If the side condition may read `ind`, `comp`, `refl`, `path` and `path°`, by the rules below, this holds for every type A that the `inv` form accepts.

*Proof.* The labelled cells over the nodes of one hom form a pasting context. So they come in groups (y : B, z : x → y, c : x ≡ y, d : |c| ≡ z), each depending on earlier entries only. No node of another hom depends on them. A group is contractible, with centre (x, 1_x, refl, comp). Contract the groups with (ind), the last one first. What is left to give is an element of A₀ := A[y ↦ x, z ↦ 1_x, …], over Π₀. This is an instance of the bare rule:
- *The type.* A₀ is a cell type of dimension ≥ 2. Substitution puts variables for variables and 1_x, a coherence, for z. So its heads are bare, or allowed by the wider reading.
- *Forests.* The condition over Π asks for equal forests after each class is collapsed to one node. Substituting x for every node of its class does that.
- *Occurrence.* Every class and object occurs on both sides of A. So every node of Π₀ and every object occurs on both sides of A₀. ∎

**The reading.** ⟦ind(A; d; b, c)⟧ := ⟦d⟧, ⟦path(t; w)⟧ := ⟦t⟧, and comp, path° and refl are read as identities, if every part of the term is built from allowed heads. In the binder of A, b and c are read as variables. So ⟦|c|⟧ is an identity.

**Why something is needed for all types.** An instance over a context with ≡-cells is an `ind`-term, and it may occur in the type of a later one. The pentagon is a case: it contains an associator in a slot that is not the last, f ∘ ⟪L, α, R⟫, and the action of a slot on a cell is itself an instance with one ≡-cell. Call it W(α). The bare rule also gives a coherence κ′ with the same ends as W(α). Nothing in the bare rule joins κ′ to W(α), so a pentagon with κ′ in it is not the pentagon with W(α). Proposition 3 of `ind-without-marks.md` suggests a countermodel, in which κ′ absorbs a failure of the pentagon for W. I have not worked it out. The choices are:
1. keep the `inv` form of (SLOT-coh) as a rule. This is the safe one, and the draft takes it;
2. admit the reading;
3. admit one more head, the slot action on a cell. I do not know whether that is enough.

**Is the reading sound?** The argument: the witness `coh` is sound over a context Δ because in the free model on Δ the spaces of cells are sets, and two parallel cells with the same value in the device are equal. ind, path and |·| have a value in every model. In a model whose spaces of cells are sets, every path is constant. So the value of ind(A; d; b, c) is that of d there, and the value of path(t; …) is that of t, which is an identity. Values are preserved along the map from the free model to any other. For pasting contexts of the core and for bare planar contexts, that the spaces are sets is what the present soundness proof of the rules already uses (`slot-coherence.md` §4). The argument needs ind to be preserved by maps of models, which is naturality of transport. It excludes binding formers and operation symbols, as now, because a free model on Δ has no values for them.

*Same reading for (coh).* It then gives coherence over core pasting contexts with some ≡-variables, by the same contraction. For types whose heads are bare, the reading is not needed there either (`ind-without-marks.md` §4).

*What it costs.* The gluing has a clause for the side condition, and the decision procedure has five more cases. Whether canonicity is affected is for `kernel-soundness.md`. Nothing else in this note depends on the reading.

**Comparison with `hr-without-a-rule.md` §§2.4, 2.8** (2026-12-23). Those sections derive the clause by the same contraction. With §2.8 this covers every type in which each `inv`-form head sits at cell *variables*, nested heads included, which is more than bare types. It does not cover such a head at a composite or a coherence, such as W(α) with α an associator, because there is nothing to contract. That is the case above, and it is the only thing left before the clause can go. Linearity (W-3 of `reviews/hr-without-a-rule-check-2026-12-23.md`) is settled there.

(SLOT-coh⊗) was discussed here. It has left the kernel (S96), and no argument of these notes uses it.

## 5. Conservativity

### 5.1 What it should mean

(P) and (M) have different types, so "the same theorems" needs a common language.

> **Definition.** A judgment type Γ ⊢ A is **plain** if Γ and A are built from core types (⋆, →), variables, coherences, and the formers other than FULL, with no entry marked `inv` in Γ or in an index, no inverse or other projection, no `ind` and no evidence in them. Labels on signature entries and on indices may occur. Comparison cells of formers, such as β, may occur. They are the same arrow terms in both kernels. Γ ⊢ A is plain **over marks** if Γ may also have entries marked `inv`, and A and the other types are as before.

A plain statement reads the same in (P) and in (M). **Conservative** means: a plain A over Γ has a term in one kernel iff it has a term in the other. The term may use everything.

Let **(M_e)** be (M) with evidence displayed in every term that depends on it (t⁻ˡ(e) and not t⁻ˡ), one evidence form per clause, and projections that do not compute. This is the merged judgment of `archive/gap-marks-and-one-judgment.md` §2 with the separate projections of S92. (M_e) and (M) differ in the terms and prove the same marks.

### 5.2 Between (P) and (M_e)

> **Theorem 5.1 [argued; checked, `reviews/kernel-without-marks-conservativity-check-2026-12-23.md`].** Assume:
> - (P) has the `inv` form of (SLOT-coh) as a rule, with labels, and not the wider reading of §4;
> - no coherence of (M_e) has a destructor t⁻ˡ, t⁻ʳ, λ, ρ in its **type**.
> - the motive of (ind) and that of (CYL-ind) have the same condition on the label mix. Both have none now;
> - entries of fibration types are about variables (§3).
>
> Here *plain* allows formers whose signatures and indices have labels, such as pseudo colimits. FULL at a list with an entry Inv is excluded.
>
> Then (P) and (M_e) are conservative over each other for statements that are plain, and for statements that are plain over marks.

*Proof.* There are two translations. Both are defined by recursion on raw syntax and commute with substitution **on the nose**. Both leave every arrow term former that the two kernels share as it is.

**F : (P) → (M_e).** A term c : a ≡ b goes to a cell F₀(c) with evidence F₁(c) for it.
- A variable c : a ≡ b goes to (c : a → b)^{inv} and its evidence. refl_a goes to 1_a.
- path(t; w) goes to t, with the evidence that w names: (COH-inv), the mark of a comparison cell, (LIFT-inv), inv(t; s, s′, l, r; F₁(l), F₁(r)), and so on. path°(t; w) : |path(t; w)| ≡ t goes to the comparison below, at the cell t.
- (ind) goes to ind, with ind at the mark for F₁, and comp to comp. The clause for entries with fibration structures is the present one.
- So |c| goes to ind(a → b; 1_a; b, F₀(c)). It is not F₀(c), but ind gives an `inv` cell between them, a uniform term in c. That is the comparison.
- c ≡ c′, for c, c′ : a ≡ b, goes to F₀(c) → F₀(c′) with `inv`. This loses nothing, by N 3.3.
- Inv(t) goes to a cell c^{inv} with an `inv` cell from the image of |c| to t. This gives evidence for t by ind, and conversely. FULL at Inv(t) goes to FULL at `inv`, with pr given by this correspondence. Fibration types go to the marks.

**G : (M_e) → (P).** (x : A)^{inv} goes to the three entries of §1, and evidence for t goes to an element of Inv(t).
- An instance of (SLOT-coh) goes to itself, with G of the evidence for its labelled cells.
- The primitive evidence for t goes to (path(t; w), path°(t; w)). Each other form goes to the derivation of N §3 or §4 for its clause, which is one term with parameters. So it commutes with substitution. t⁻ˡ(e) goes to the inverse built from G(e).
- An entry (b^m, c) of an `inv` cylinder in (CYL-ind) goes to (b, Inv-data, c, Inv-data for c). This telescope contracts by (ind) and N 3.2.
- FULL and (FULL-mark) at p go to N §1.2, with pr of the point that p ends in. The other marks go as in §2.

*Labels.* A former whose signature has labelled entries is the same raw term in both kernels, since the labels stay (§2). Under the binder, F sends the computed variables c and d to r with its mark and to the comparison at r, and G sends the mark of r to (c, d). This is the step "over marks" below, made inside the binder. *(R4 of `reviews/kernel-without-marks-second-check-2026-12-23.md`. The first version replaced a marked entry by three entries. Then the round trip changed the object, and the theorem failed for every pseudo colimit.)*

*On plain statements both are the identity.* So a term of A in (P) gives a term F(t) of A in (M_e), and conversely with G.

*Over marks.* Let Γ have entries x^{inv}. A term of A over Γ in (M_e) gives a term of A over G(Γ). Conversely, let t be a term of A over G(Γ) in (P). Then F(t) is a term of A over FG(Γ), whose entries are x, c^{inv}, and d^{inv} from the image of |c| to x. Substitute x for c, and for d the comparison cell above at x. Both need evidence for x, which Γ gives. A mentions neither c nor d, so the result is a term of A over Γ. ∎

*On the assumptions.* The second is needed because G sends a destructor to an `ind`-term, which the side condition of (P) does not read. The type of an instance of (SLOT-coh) over labelled cells may contain destructors of those cells in (M), and these are excluded too. The check of N found no use of such a coherence in the spec. With the reading of §4 the second assumption can go, but then F has to send a coherence with `ind` in its type to (M_e), which has none. So each reading gives one direction without a restriction, and I have both only on the common part.

**What makes it work** is that no two routes have to be compared. The translations are strict, and the round trip is only taken on statements that it fixes.

**What it does not say.** For a type A that contains t⁻ˡ(e), an `ind` or a FULL, A and FG(A) are different types. They should be equivalent. To prove it one compares FG(u) with u for all subterms u, and the comparison of a substituted type is reached in two ways. That is the problem which `conservativity-reduction.md` reduces to (GC\*), and it is open. It is not specific to (P): the same question arises for any two presentations of the kernel.

### 5.3 Between (P) and (M) as it stands

- **From (P) to (M):** F followed by the map from (M_e) to (M) that forgets displayed evidence where the judgment gives it, and computes projections. Forgetting and computing only identify terms, so typing is preserved. A plain statement proved in (P) is proved in (M).
- **From (M) to (P):** `marks-to-equiv.md`, checked with repairs K1–K5 in `reviews/marks-to-equiv-check-2026-12-23.md`. The difficulty is that t⁻ˡ depends on t only: G has to choose a reason why t is invertible, and the choice can change under a substitution. The idea there is to take a *variable* for the reason of each term used as marked, and to fill in the reasons at the end. This proves the direction for derivations without binders, for reasons under binders that agree, and for one layer of binders. A body that contains an output of a binder at which the reasons disagree is **open**, and is stated there as (H). (H) compares (M) with displayed evidence, and is not specific to ≡.

  I know no plain statement that (M) proves and (P) does not.

**Does this matter for adopting (P)?** Not for soundness, which needs the first direction or a direct argument (N §6). The second direction says that no theorem of (M) is lost. For the invertibility of a given cell nothing is lost: each clause of the judgment has its lemma.

## 6. The surface, for a user who never writes ≡

The user writes what they write now. The kernel context has no marks, and the elaborator turns each mark into entries and each use into a term.

| The user writes | The kernel gets |
|---|---|
| `f : a → b` | f : a → b |
| `f : a ≅ b`, or `f : a → b [inv]` | f : a → b with the entries of Inv(f) |
| `f⁻¹`, and the steps `f⁻¹ ; f = 1` | the inverse built from Inv(f), and its cancellation cell |
| `α : F ⇒ G [pseudo]` | α with the entries of Inv(□_α) |
| `R : Ring [groupoid]` | the datum (s, ε) as now |
| `lemma foo : … = …` with a proof by steps `_ = _` | a composite of cells of type ≡ |
| `by coherence` | a coherence κ, or path(κ; coh) where ≡ is wanted |
| `have : f is invertible := ⟨g, h, l, r⟩` | path at the data g, h, l, r |
| applying a lemma about an invertible x to t | t for x, and an element of Inv(t) that the elaborator finds |

- **Finding the element.** The elaborator runs the present decision procedure for `inv` and `ps`. It writes the matching lemma of N §3 at each step. If it fails, the error is the present one, "cannot show that t is invertible", and the user gives inverse data.
- **What the user sees.** `x ≅ y` and `x = y` in goals, and never |c|, Inv or path. Statements about an invertible x stay about x, because of the three entries of §1.
- **Directed goals.** A cell of type ≡ can be used where → is asked for, by inserting |·|. The converse is an error, as now for an unmarked cell. The insertion is decided by the two types, so there is no search.

**Worked example.** *Conjugation.* The user writes
```
def conj (f : a ≅ b) (u : a → a) : b → b := f⁻¹ ; u ; f
lemma conj_comp : conj f u ; conj f v = conj f (u ; v)  by cancel
```
The kernel gets f : a → b, c : a ≡ b, d : |c| ≡ f. `conj` is a composite of three arrows, the first of which is the coercion of an inverse. `cancel` finds the pair f ; f⁻¹ and writes one whiskered cancellation cell between two coherences, a composite of type ≡. If `conj_comp` is applied to a map t with an inverse that the user proved, the statement is about t.

**What changes for the user.**
1. *The inverse that a proof supplied.* If f is made invertible by data (g, …), then `f⁻¹` is not g. It is joined to g by a cell (N 3.9). In (M) it is g by computation. The surface can hide the difference where it already inserts comparison cells. Otherwise the user writes g, or one step `f⁻¹ = g`.
2. *Two reasons for one fact.* If two uses of `f⁻¹` were elaborated for different reasons, they are joined by a cell and are not identical. The remedy is to record the first reason per context and cell. What the surface may identify silently is a question for its conversion (S66), and it now includes `f⁻¹` at two elements of Inv(f). They are joined by a contractible choice, which makes this case easier than those already there.
3. *Size.* Kernel terms contain what the mark judgment used to recompute. With sharing, each subterm needs one element of Inv.

## 7. What stays, against the first version of N

1. **A label for the gap mark stays on one diagram.** A\ᵐC := ∀().(e : (A, Φ ▸ C) mix(A|Φ)). The apex W of a cone is generic, and □_e : (A/⟦D¹⟧, ⟦D²⟧, ⟦D¹⟧\W ▸ C) has the apex inside a cotensor. That is not a cone entry, since the apex must be one block of inputs. So the diagram Φ keeps the label, and the context of cones Φ(W) is **computed** to contain the entries of Inv(□_e). This is a label on an index, as μ is. No judgment reads it. The same goes for [⟦D¹⟧, E]^♮. It also applies to E32 (5) in the present kernel, whose §1.2 says that this entry becomes (D-conj) at □.
2. **(CONN) stays,** as a witness for □_t. The first version of N did not say so. (GLB) is a lemma. The graded target clause, which was primitive until today, is derived from them (spec §8.1).
3. **"Nothing in strength" is Theorem 5.1,** with its assumptions. The first version of N claimed it without an argument.

## 8. The soundness and canonicity argument, read against these rules

`kernel-soundness.md` §55.3 argues that ≡ is sound in both models and gives its gluing row. I compared it with §1 and N §1.1.

- **The introduction rule.** §55.3 states it with one inverse s. Here there are a left inverse s and a right inverse s′. This is the bi-inverse lemma that §55.3 cites for C, and saturation follows from it by taking s = s′. So nothing changes. The other witnesses of (path) are the present `inv` conclusions, each with its present soundness row.
- **≡ between two ≡-cells.** §55.3 recommends that c ≡ c′ be *defined* as |c| ≡ |c′|. I keep it as a type of its own. The two are equivalent by N 3.3. If it were a definition, (ind) at a base point c : a ≡ b would have to say how a family over c′ moves along a cell between coercions, which is a second induction rule. In the models both readings are the invertible 2-cells, so the soundness row is the same.
- **One step to correct.** §55.3 says that c, c′ : a ≡ b with the same |c| are joined because Σ_b (a ≡ b) is contractible. That contractibility joins (b, c) and (b, c′) for **all** c, c′, by a cell that may move b along a loop. It does not join c and c′ over a fixed b. The right reason is N 3.3 (`co_lift_full`), which uses (inv).
- **Lifts.** §55.3 asks that |lift θ| ≡ lift |θ|. In the revised rules this is path°.
- **Canonicity at a closed c : a ≡ b.** §55.3 joins c to path(|c|; …) by ind. It is also N 3.2, since (c, refl) and (path(|c|; w), path°) are two elements of Inv(|c|).
- **Not covered there:** the fibration types of §3, and the reading of ind in side conditions (§4).

## 9. Order of the spec change, once the checks have passed

1. Chapter 1: the type ≡, refl, (ind), (path), no marks in contexts, no exception to syntactic equality. Chapter 2: only the exception in (coh) goes.
2. Chapter 3 becomes a chapter on ≡: the lemmas of N §3, □_t and pseudo, object data, the fibration types with (fib).
3. Chapter 6 §6.8 (FULL), chapter 7 (INIT entries), chapter 8 §8.1 (gap marks as Inv(□), labels in (SLOT-coh)), chapter 9 §§9.1–9.3.
4. The sheet, from §2 above.

## 10. Open items

| Item | Owner |
|---|---|
| Second check of N and of this note (strength): done 2026-12-23, holds with R1–R8, which are all written in | "Find what was smuggled into the kernel" |
| Encode N §1.1 in the syntax of the Rocq kernel, in `rocq/Equiv/` | "Settle the kernel mark judgment", started |
| N Prop. 4.1 step 3 without (SLOT-coh⊗): written 2026-12-23 | to be read with N §§1.1–1.2 by "Settle the kernel mark judgment" |
| The step of §55.3 named in §8 | "Prove the whole kernel sound" |
| the reading of `ind` in the side condition (§4): soundness and canonicity | "Prove the whole kernel sound", with "Settle chapter 8's multimap judgment" |
| (M) as it stands to (P) (§5.3): checked, repairs K1–K5 to apply; then (H), which the spec change does not wait for | "Verify the repaired inner interchange proof" |
| (Core) at A\ᵐC: checked, and the condition on the label mix in motives is gone (C1) | done |
| The revised basic rules of N §1.1: checked, hold (`reviews/kernel-without-marks-revised-check-2026-12-23.md`) | done |
| (ind) with motive ⋆: definable, so no rule and no row (`canonicity-without-marks.md` Prop. 4), to be read | the reader of that note |
| conversion at two elements of Inv(f) (§6) | "Settle what the surface may identify" |
| the label of §7.1 in E32 (5) | "Settle the kernel mark judgment" |
