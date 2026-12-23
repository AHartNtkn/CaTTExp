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

## 2. Outcome of the comparison

*Compared with `spec/kernel-summary.md` on main at 74df37ce8, and with the planned §6 in `archive/sheet-section-6-draft.md`. "Planned" means that another thread already has the change in hand. "New" means that I did not find it proposed in the notes.*

**Anthony's suspicion is right.** Most of what my set does not have was added so that some other rule could be stated or proved. About half of it is already planned to go. The comparison adds these, all unchecked:

1. **Limits and initial models can be one rule that names the first or the last structure of a signature** (§6). With one more clause, naturality of every open term (§6.2), it is as strong as BREP, and it gives coinductive objects too (§6.3). *An earlier version recommended dropping the naturality, because it is hard to prove and no listed result uses it. Neither is a reason (Anthony, 2026-12-23). That recommendation is withdrawn.*
2. **(coh′) and (coh) are one rule** (§4.2, corrected).
3. **The conditions on directed cells in (SLOT-coh) are no extra clause** (§4.3). Those instances come from the ordinary coherence rule by currying, and the condition is part of one definition of pasting context.
4. **`trunc n` is one statement for all n**: a diagonal is invertible (§4.4).
5. **Planar substitution is an instance of coherence** and needs no term former of its own (§4.5).
6. **Bases are needed only where a source or a boundary uses the map to the base** (§4.6), and an apex that is a list is derivable (§4.7).

**What my set lacked and the kernel needs:** the rule for free objects standing beside other inputs, called (shape) in the draft, (A1), (C1′), (img), and bases for images. §3 names the result that fails without each.

## 3. Every item that my set does not have

| On the sheet | Verdict | Reason, or how it is derived |
|---|---|---|
| **§2, §4** | | |
| (coh) beside (coh′) | one rule | §4.2. **New** |
| (coh-β) | needed | the comparison cell of that rule. Without it a term moved along refl need not be the term one started from: a closed loop in the circle is then joined to no power of the generator (`canonicity-one-coherence-rule.md` Prop. 1). Wanted: moving a structure along an equivalence and computing with the result |
| types with other formers in (coh′) | needed | moving a structure along an equivalence, when its type mentions an opaque definition o. Nothing else gives o[a] ≡ o[b] from a ≡ b. For BREP's formers it could be derived from their universal properties |
| (eqv) with two inverses | needed, my Rule 2 | with one inverse the data are not a property |
| contraction list displayed in the term | needed | without it the comparison cell is ambiguous |
| "a, b objects, arrows, or parallel multimaps, with t in the last gap" | unneeded clause | other gaps follow by currying (`gaps-and-invertible-cells.md`, Lemma (inner gaps)). It is a matter of typing: s ; t has to be a term |
| pseudo, mix, gap squares, object data | definitions | no rule |
| labels μ, `inv`, `ps`, `mix` | unneeded, planned | entries of type ≡ |
| **§5** | | |
| opaque definitions | no strength | unfolding removes them. Wanted for replacing a body without rechecking its uses |
| **§6** | | |
| (LIFT) as a schema with rows | unneeded | since the full image came in, one row is left. The draft drops the schema |
| `lim` as a list of clauses | one clause, planned | a fixed object, a sort, or a limit whose targets are `lim` |
| base models, d♭, d°, β♭, r° | needed in fewer cases | §4.6. Wanted: the full image, images, truncation of a family |
| the free choice of s in d° | unneeded, planned | S(!) ; t_d |
| table of extra conditions on labels | unneeded, planned | the value t_r has the type of r |
| `grpd_k` and `⋆^{≤n}` on a sort, relative datum | unneeded as a clause | entries. With §4.4 they are the entries that say one map is invertible |
| "X and μΔ carry a datum only when X is unbased …" | unneeded | a remark about which datum was declared |
| filler tables, (FIL) | unneeded, planned | a cone is written as a context. Descent will have fixed arities (`descent-from-algebras.md` §3.2a), so it needs none either |
| the program that computes shapes, in the trusted base | shrinks | what is left to compute is the type of a cell of model morphisms, "moved along the earlier cells". That is one instance of (coh) per entry, as the draft says. The exact term is open there |
| the binder: Λ_Δ, π_σ, (BREP-cone), β over Γ, Δ | can be restated, with its strength kept | the clauses (lift) and (nat) of §6.2. **New** |
| "Φ = X_i" in (BREP-cone) | unneeded | goes with the rule |
| (higher) | derivable, planned | `brep-without-higher-cells.md` §2, unchecked |
| (shape), (shape-η), in the draft only | needed | it relates a directed cell between multimaps to a multimap with an input ⟦D¹⟧. Without it a limit says nothing about directed cells, so a comma object does not classify lax squares |
| apex a list of objects | derivable | §4.7. **New** |
| Img | an initial model | no rule |
| (img) | needed | an object of a full subcategory has the property that defines it |
| (gen) | needed, my Rule 5 | fully faithful and essentially surjective implies equivalence |
| the condition on (img) that G → Core(L) is monic | needed | otherwise the core of the image is the image of G, not G |
| **§7** | | |
| transport and descent, absent now | needed, my Rule 4 | ΩS¹ ≃ ℤ and the other rows marked T in `wanted-results.md`. "Settle the kernel mark judgment" |
| **§8** | | |
| f ∘ ⟪L, g, R⟫ as a former | an instance of coherence | §4.5. **New** |
| (SLOT-coh) as a rule | the same rule as (coh), over planar contexts | already said in chapter 8. The sheet still displays two |
| directed cells only at a vertex with nothing to its right; linearity for them | part of one definition of pasting context | §4.3. **New** |
| "all arrows in the last gap", with the exception for one multimap | needed only for identities | §4.3 |
| no entry ≡ between objects in a planar context | needed | contracting it would identify two objects |
| (A1) | needed | projections out of A ⊗ W, so ignoring an argument. In a closed monoidal theory whose unit is not terminal this fails |
| (C1′) | needed | a natural transformation given by components and invertible squares is an arrow of A\ᵐB. Its label is written out as two entries |
| **§9** | | |
| P_m, fill, ctr, three cases | one definition | §4.4 |
| **§10** | | |
| the fixed bracketing of a leg's type | unneeded, planned | goes with the filler tables |

### 3.1 The loose operations (A1) and (C1′)

Both compare an object with a universal property on one side with one that has it on the other: the unit I with ⊤, and the pseudo quotient of ⊗ with ×. A universal property cannot give this, since it speaks about one side only.
- *(A1) as a rule about lists.* It is equivalent to weakening, "from f : (Φ ▸ C) get (Φ, A ▸ C)", with its naturality. From I → ⊤ invertible, weakening is composition with A → ⊤ ≃ I. Conversely, weakening of x : ( ▸ I) gives a constant map κ_A : A → I, natural in A. κ_I and 1_I agree at x, so κ_I ≡ 1_I by uniqueness out of I. Then every g : A → I is ≡ g ; κ_I ≡ κ_A, and I is terminal. *Neither form is shorter.* The operation has no premise and no new term former, so I would keep it.
- *(C1′)* is the only other statement of this kind. Descent and (gen) do not give it, by a model, but its use for natural transformations is derived (`product-comparison.md`, unchecked).

So these two are not a list that will grow by itself. They are the cases n = 0 and n = 2 of one statement (§7.1).

## 4. The proposals

### 4.1 Limits and initial models, without a binder

> **Superseded by §6.2.** This section drops the naturality of open terms. That loses something true, so it is not recommended as it stands. It is kept for the comparison of the rules.

```
limits           ∀Φ : ⋆,  π : Φ(∀Φ)
                 c : Φ(W)                              ⟹  Λc : W → ∀Φ,      π ∘ Λc ≡ c
                 f, g : W → ∀Φ,  θ : π ∘ f ≡ π ∘ g     ⟹  u(θ) : f ≡ g,     π ∘ u(θ) ≡ θ
initial models   μΔ : ⋆,  η : Δ[μΔ]
                 σ : Δ[A]                              ⟹  rec_σ : μΔ → A,   rec_σ ∘ η ≡ σ, a cell of model morphisms
                 h, h′ : η → σ model morphisms         ⟹  h ≡ h′, as model morphisms
```
The two have the same form: a universal structure, existence, uniqueness. Nothing is bound: every premise is over Γ. A cone Φ has its targets over Γ.

- *Weaker than BREP, and derivable from it.* Limits are BREP with Δ empty. The second block is Proposition B.1 of `binder-representability.md`, derived there from BREP in ten lines.
- *What is lost.* Put Λ_Δ c := c[μΔ, η] for c over Γ, Δ. Then β, that is rec_σ ∘ c[μΔ, η] ≡ c[σ], says that c is natural in models. For each particular term c the span translation gives a proof (Proposition B.3 there). As a rule for all c at once it is lost.
- *(BREP-cone) is not lost:* h ∘ rec_σ is a model morphism, so uniqueness gives h ∘ rec_σ ≡ rec_τ.
- *Uses.* I searched the spec and the notes on truncation, the cores and `grpd_k` for Λ over a signature. It occurs only where the operations of μΔ and their data are built, which η now gives. ℕ, lists, trees, colimits, free objects, truncations, localisations, ⊗, I and Img are used through η, rec and uniqueness in the spec. BREP with both Δ and Φ present has no wanted use (`why-primitive.md` §0). The constructions of `signatures-reduced.md` §1 and `generic-model-labels.md` are about the binder itself: the operations of μΔ come with η, and an entry of type ≡ gives its cell directly.
- *Addition,* the example given for the binder: add is rec at the model (ℕ, n, suc) over ℕ, curried. This is the usual definition.
- *Why it was decided the other way.* On 2026-12-15 the comparison counted schemata and the work needed for the limit form. It did not ask which result needs the limit form. By the standard set on 2026-12-23 that is the question.
- *What it should make easier.* Soundness no longer needs that open terms are parametric. The open attempt on canonicity may still use the span translation, as a method of proof.

### 4.2 One coherence rule

```
Δ contracts to Γ₀ by κ,   Δ ⊢ A a type of cells,
(Θ, A₀) a pattern,   Γ₀ ⊢ ρ : Θ,   A[κ] = A₀[ρ]           ⟹   coh_{Δ,A;Θ,A₀,ρ}[σ] : A[σ],   and (coh-β)
```
This is the present (coh′). The present (coh) is the case Δ = Θ, A = A₀, with ρ the contraction. So there is one term former, one rule and one comparison cell. CaTT's rule is the case where nothing is contracted. For planar contexts the same holds.

> **Correction (2026-12-23).** The first version said that Θ can always be a plain pasting context. That is false. "Make the kernel uniform in CaTT style" gave the counterexample: move a cell d : P ≡ Q along c, where P and Q are terms with other formers. Only c is contracted, so A[κ] is P ≡ Q over a context that contains d. The pattern is "p, q, d : p ≡ q, with the type p ≡ q". Over a plain pasting context p ≡ q is accepted only if p and q have the same value, and here they are two variables. My argument covered only an arrow d. So Θ is a pattern: a context that *contracts* to a pasting context.

### 4.3 Directed cells among multimaps

Suppose (SLOT-coh) is kept only for equal forests, so for cells of type ≡ and their arrows, with no directed cell in the context. I claim that the instances with directed cells are derivable.

*Argument.* Let Θ₀ be a linear forest with one tree and directed cells only at vertices with nothing to their right.
1. These vertices lie on the path from the root that always takes the last input. Write it v₀ : (L₀, y₁ ▸ Z), v₁ : (L₁, y₂ ▸ y₁), …, v_k. Each vᵢ carries a pasting diagram Θᵢ of cells.
2. Curry the Lᵢ away. vᵢ becomes a map yᵢ₊₁ → Lᵢ\yᵢ, with y₀ := Z, and its cells become cells of maps. Apply L_k\…\Lᵢ₊₁\(–) to it. The results are k + 1 composable maps with the diagrams Θ_k, …, Θ₀.
3. That is a pasting diagram over ΣΘ_k ∨ … ∨ ΣΘ₀, the ordinary contexts of (coh). Its device has the homs λΘ_k ⊗ … ⊗ λΘ₀, which is what the planar device gives for the same vertices. So the instance is one of (coh), curried back.
4. The ends agree up to associativity and the β cells of the residuals, which are of type ≡. Move along them. ∎

*This explains the condition.* "Nothing to the right" says that the Lᵢ can be curried away on one side, so that the vertices form one composable chain. It is a condition on when the derivation works, and it had been written into the rule.

*What stays.* The identity 1_a and |c| at an inner gap are coherences over the multimap a alone, with no directed cell in the context. The exception for a disk in an inner gap also lets induction move a directed cell there. By §4.2 that needs the pattern "a disk in gap g". It follows by currying to the last gap, moving there, and currying back, but (coh-β) for it would then hold only up to a composite.

*How to state it (2026-12-23).* "Make the kernel uniform in CaTT style" proposes to keep the directed cells and to use one notion of pasting context: a linear tree with a pasting diagram at each vertex that has nothing to its right. A tree that is a chain is then CaTT's context, and the argument above becomes the proof of soundness. I agree. It gives one kind of context, as in §1, where dropping the cells would leave two. The condition is then the definition of a pasting context, not an extra clause of a rule.

*Not checked:* that currying acts on diagrams of every dimension by cells with the expected ends (it uses the derived (higher) for A\C), and step 4 in dimensions above 2.

### 4.4 `trunc n` as one statement

Let C_mC := [⟦Dᵐ⟧, C], and let P_{n+2}(C) be the object of parallel pairs of (n+1)-cells, with P₀ = ⊤ and P₁ = C × C.

> **`trunc n`, n ≥ −2:** the map δ_n : C_mC → P_{n+2}(C), m := max(n, 0), that sends an m-cell x to the pair (1_x, 1_x), or to (x, x) at n = −1 and to the point at n = −2, is invertible.

So the three cases become one Inv. For n ≥ 0 this map is in `archive/truncation-descent-derivation.md`. That it can be the definition for all n is new.

*Equivalent to the telescope of §9 for n ≥ −1.*
- *From left to right.* Let u be an (m+1)-cell. For n ≥ 0 the pair (u, u) is ≡ to some (1_x, 1_x), so u is degenerate. This is the `grpd_{m+1}` datum. For n = −1 any two maps into C are joined, so [⟦D¹⟧, C] ≃ C. For a parallel pair (u, v), the cell (u, v) ≡ δ_n(x) contracts, and gives u ≡ v with the boundary fixed. This is the filler.
- *From right to left.* The filler is invertible by `grpd_{m+1}`, so (u, v) ≡ (u, u). And u is degenerate for the same reason (n ≥ 0), or u is a point (n = −1).

At n = −2 both sides say that C is contractible.

*As entries of a signature:* s : P_{n+2}(X) → C_mX and ε : s ; δ_n ≡ 1. For n ≥ −1 this is enough, because δ_n has a retraction r, the source face, and so s ≡ s ; δ_n ; r ≡ r. At n = −2 the other side is needed: s : ⊤ → X and 1_X ≡ ! ; s.
`grpd_k` is the same with d_X : C_{k−1}X → C_kX.

### 4.5 Substitution of multimaps

The composite of two maps f : A → B, g : B → C is written in two ways on the sheet: as the coherence of the pasting context (A, B, f, C, g), and as g ∘ ⟪f⟫. CaTT has only the first. Let a planar pasting context be allowed with the *operation* case at a type (X₁, …, Xₙ ▸ Z), for a linear tree with those inputs and that output in order. Then f ∘ ⟪L, g, R⟫ is the coherence of a tree with two vertices, a unary tree gives CaTT's composite, and the tree with no vertex gives the identity. No strength is added or lost. The two rules of §8 and the rule of §2 then differ only in which contexts count as pasting contexts. *To check:* that the heads allowed in patterns stay decidable in this form. They are now only variables and coherences, so the separate list of heads goes.

### 4.6 When a signature needs a base

Let Δ have a base model t, and suppose that no source and no boundary of an entry uses a map p : X → B to a base. Let Δ⁻ be Δ without the maps p, and without the components of entries whose target is an object over Γ. Those components are determined by the condition d°. The base model gives a model t⁻ of Δ⁻ on the carriers B. Then μΔ is μΔ⁻ with p := rec_{t⁻}, since an initial object of a category, with its map to t⁻, is initial over t⁻.

So a base is needed only when an entry uses p. That happens for Img(g), whose operation d has the source (X × X) ×_{L×L} [⟦D¹⟧, L], for the image of a map, and for truncation of a family. A family by recursion, such as vectors over ℕ, needs none. *So bases stay, for the full subcategory.* This only shows where they are used, and I propose no change of rule beyond the planned one.

### 4.7 The apex as one object

Let c be a cone with the apex list (A, V). By (rec) out of A ⊗ V := μ(X, m : (A, V ▸ X)), its multimap entries become maps out of A ⊗ V, and its cells become cells between those, directed ones through (shape). This is a cone with apex A ⊗ V. Its Λ after m is the map wanted, and uniqueness follows from uniqueness on both sides. For the empty list use I. So "the apex may be a list" is a convenience. (higher) at the apex (W, ⟦Dᵏ⟧) is a case.

*Order.* (shape) has to come first. It is stated with inputs A and B beside ⟦Θ⟧, so there is no circle.

## 5. The set after the comparison

| Kind | Rules |
|---|---|
| structure | contexts, substitution, definitions |
| coherence | one rule with its comparison cell, over globular and planar pasting contexts |
| equivalences | (eqv) |
| universal objects | limits; initial models; (shape) |
| comparisons | (A1), (C1′), (img), (gen) |
| gluing | descent, in the form being worked out |

This has the kinds of §1, with two corrections. One lifting statement became two of the same form. §6 states them as one rule with a sign, without the binder. And there are four comparisons where I expected at most one, each with its wanted result in §3. §7 reduces them to two.

| To do | Owner |
|---|---|
| §4.1: decide between the binder and the two pure forms; go through the derived rules that use Λ over a signature | "Make the kernel uniform in CaTT style", with "Rewrite the kernel summary sheet" for the text |
| §4.2, §4.5: the one rule | "Make the kernel uniform in CaTT style" |
| §4.3: a check of the argument, above all currying in every dimension | "Settle chapter 8's multimap judgment" |
| §4.4: chapter 9 §9.1 and the signature of ‖A‖ₙ | "Rewrite the kernel summary sheet" |
| §3.1: (C1′) from (gen) or descent | proposed to "Verify the repaired inner interchange proof", which has (cen) |
| An independent reading of §4 | requested from the coordinator |

## 6. Limits and initial models as one rule, without a binder

*Added 2026-12-23, after a question of the coordinator. Argument level, unchecked.*

**Yes.** A cone and a model are the same kind of thing: structure on a carrier. The limit is the last such structure and the initial model is the first.

**One notion of signature.** Σ has a carrier X (or several) and entries
```
d : (S(X) ▸ T(X))        r : u → v        r : u ≡ v
```
with u, v built from the earlier entries. A *structure* σ on A is an instance of Σ at X := A. A *morphism* h : σ → τ is a map of carriers with a cell for each entry:
```
σ_d ; T(h)  ≡  S(h) ; τ_d,        and one level up for each r
```
- *Model of ℕ:* z : ⊤ → X, s : X → X. The formula says that h preserves z and s.
- *Cone over A, B:* a : X → A, b : X → B. Here T is constant, so the formula says σ_a ≡ h ; τ_a. That is a map of cones.

**The rule.** Σ has a sign.

| Sign | Condition on the entries | Universal structure |
|---|---|---|
| + | X occurs in each source and each target only through limits (`lim`) | the first one |
| − | each source S contains X linearly, where the free groupoid \|X\| counts as linear, and each target is over Γ (wider in §6.3) | the last one |

```
(form)     U_Σ : ⋆,   υ : Σ[U_Σ]
(lift)     σ : Σ[A]                              ⟹   [σ] : υ → σ  (sign +)      [σ] : σ → υ  (sign −),   a morphism
(uniq)     h, h′ two morphisms as in (lift)      ⟹   h ≡ h′, as morphisms
```
At sign − these are Λ, π ∘ Λc ≡ c and (uniq) of §4.1: that [σ] is a morphism is the β cell. At sign + they are rec, its β cells and uniqueness. Nothing is bound.

*Why the two conditions match.* Limits of structures are computed on the carrier when every T preserves limits, and then a first structure exists. Colimits of structures are computed on the carrier when every S preserves colimits, and then a last structure exists. "Linear" is the syntactic form of the second (`reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md` §2). The spec's warning that final models are unsound (§9.3) concerns a source that does not preserve colimits, a base change along a functor that is not exponentiable. The condition excludes it.

*What is not symmetric.*
- The kernel has no duality that turns one sign into the other. Function objects exist for ⊗ on one side only. So neither half gives the other, and the sign is part of the rule.
- Sign + may need a base (§4.6). The mirror image would be a cone with an entry whose source is over Γ, such as a point of the apex. No use of it is known, so it is left out.
- At sign − a target may also contain X. That gives coinductive objects such as streams: §6.3.

*What it saves.* One notion of signature, structure and morphism in place of two, and three rules in place of six. The type of a morphism is computed by one program for both signs.

### 6.1 Initial objects are limits, and still are

*Added 2026-12-23. Anthony: "Are initial objects not limits?" Argument level, unchecked.*

They are. The initial object of a category is the limit of its identity functor, that is, of the diagram of **all** its objects. It is also the colimit of the empty diagram. So μΔ is the limit of the carriers of all models of Δ. In the same way a limit is the colimit of the apexes of all its cones, and it is the last cone.

| In the category of structures of Σ | first structure | last structure |
|---|---|---|
| as a limit | of all structures | of the empty diagram |
| as a colimit | of the empty diagram | of all structures |

An ordinary limit of the kernel has a finite diagram. "All models" is not finite, and the binder is what lets a rule speak about it: a family over all models is a term over a variable model. The rule of §6 uses the other corner of the table.

**Nothing is lost except naturality for free.** That μΔ is the limit over all models is a theorem of the rule of §6:

> **Proposition.** Let c : W → X be a term over Γ, Δ, with W over Γ, and let it be *natural*: over a generic model morphism h : σ → τ there is a cell c[σ] ; h ≡ c[τ]. Then there is Λc : W → μΔ over Γ with Λc ; rec_σ ≡ c[σ] for every model σ. If f, g : W → μΔ have f ; rec ≡ g ; rec at the variable model, then f ≡ g.

*Proof.*
- Put Λc := c[η]. The naturality cell at the morphism rec_σ : η → σ is c[η] ; rec_σ ≡ c[σ].
- For the second part take the generic model for the variable one. This gives f ; rec_η ≡ g ; rec_η, and rec_η ≡ 1 by uniqueness. ∎

So the legs, the factorisation, β and uniqueness are all there. (BREP-cone) is uniqueness of rec. The difference is the premise: BREP does not ask for the naturality cell, and its β gives it for every open term.

**What the rule of §6 loses, exactly.** Let c be a term over Γ, Δ. BREP gives, for every morphism of models h : σ → τ, a cell c[σ] ; h ≡ c[τ]. The rule of §6 gives it only when it can be constructed from c.
- *When it can:* c is built from the entries of Δ through `lim` expressions (`ad-hoc-primitives.md` §2.2).
- *When it cannot be, in general:* c contains an opaque definition applied to the model, or passes through an object on which h does not act, such as X\X. In the second case a user can often prove it for the c at hand.

*Example.* Let Δ be the signature of a monoid X. A user defines sq : X → X by x ↦ x · x and makes it opaque. With BREP every homomorphism h satisfies sq_X ; h ≡ h ; sq_Y at once. Without it this cannot be proved, since the body is hidden. The author of sq has to state and export the lemma, and so for every operation that is defined for all monoids.

*Is it true?* Yes, at argument level: Theorem R (`theorem-r-proof.md`) proves it for sign +. An opaque definition is read through its body. A user cannot add an assumption about all objects, which is what could make it false. So it belongs in the kernel by the usual test: true, useful, and not available otherwise.

### 6.2 The same rule, with naturality

An open term is one more entry of the signature, and a morphism of structures respects it. This uses the formula for morphisms that is already there.

```
(form)     U_Σ : ⋆,   υ : Σ[U_Σ]
(lift)     σ : Σ[A]                                   ⟹   [σ] : υ → σ  (first)     [σ] : σ → υ  (last)
(unit)     [υ] ≡ 1,  as morphisms
(nat)      Γ, Σ ⊢ c : (S ▸ T), or a cell between such terms,
           h : σ → τ a morphism of structures         ⟹   nat_c(h) : c[σ] ; T(h)  ≡  S(h) ; c[τ],   and one level up for a cell
(nat-β)    σ a structure                              ⟹   nat_c(1_σ)  ≡  the coherence cell  c[σ] ; T(1) ≡ S(1) ; c[σ]
```
The context of c is exactly Γ, Σ. With a further variable such as p : ⊤ → X the conclusion could not be stated. S and T are expressions on which a map acts. c may contain anything, opaque definitions included.

**Uniqueness is derived.** [–] is itself an open term: over the variable structure it is a map U_Σ → X. For any morphism h : υ → σ, (nat) gives [υ] ; h ≡ [σ], and [υ] ≡ 1, so h ≡ [σ]. At the last structure it is the same with the arrows reversed. That this is a cell of morphisms is (nat) for the cells that make up [–].

**Why (nat-β), and why at every structure.** The need for such a clause was found by "Make the kernel uniform in CaTT style" (`ad-hoc-primitives.md` §2.3). That version asks for it only at h = [υ], and this is not enough.
- *Counterexample.* Let Σ = (X, E : 1_X ≡ 1_X). Its first structure is ∅, because no entry gives a point, so a clause at [υ] says nothing about terms with a source S(X).
- Give (nat) a second reading: nat′_c(h) is nat_c(h) moved along S(E_τ) ; c[τ]. It is natural in h, because h respects E, and in c, by interchange. The other clauses hold. When S is over Γ it is the old reading.
- For the circle with its rotation, σ = (S¹, E), the closed cell nat′_{1_X}(1_σ) at the base point is the loop of S¹, where the first reading gives the trivial one. So no rule decides which it is, and canonicity fails.
- With the clause at every 1_σ the second reading is excluded.

> **Lemma [argued, checked by its two authors only].** (nat-β) determines nat_c(h) for every h, c, S and T.

*The proof is by "Make the kernel uniform in CaTT style".* It replaces a longer one of mine, which needed `lim` targets. (nat) and (nat-β) are taken for every signature whose entries are covariant, whether or not it has a first or a last structure, and for cells as well as for maps.
- Two candidates differ by a loop δ(h) at S(h) ; c[τ], with h : (A, σ) → (B, τ).
- Put (A, σ) into the context. Over it let Σ_σ have the carrier B and the entries τ, h : A → B and h_d. It is covariant in B, since S(A) is now over the context. δ(h) is a cell over Σ_σ.
- (A, σ, 1_σ) is a structure of Σ_σ, and h is a morphism from it to (B, τ, h). So (nat) for the cell δ says that δ(1_σ) ; T(h) and δ(h) agree, after conjugation with the naturality of their common end. It does not matter which cell that is.
- δ(1_σ) is trivial by (nat-β), so δ(h) is trivial. ∎

*Why h is a morphism of Σ_σ.*
- At τ_d it is h_d. At h it is 1 ; h ≡ h.
- At h_d, d an operation, both sides are h_d once, pasted with T(1) ; T(h) ≡ T(h) and S(1) ; S(h) ≡ S(h). So a coherence and the functoriality of S and T fill it. At a limit S, functoriality is the statement that naturality cells compose, for the terms inside S. Those are over Σ′, the earlier entries. So the induction below proves two statements together, entry by entry: that the cells are determined, and that they compose.
- At h_r, r : u → v a cell, both sides are h_r once. Its ends contain the naturality cells of u and v, over Σ on one side and over Σ_σ on the other, and these have to be compared. Go by induction on the entries. Let Σ′ be the part of Σ before r. By induction there is a morphism m from 1_σ to h over Σ′_σ.
  - *Two parallel cells P(h), Q(h) over Σ′_σ that agree at 1_σ agree at h.* Their difference is a loop over Σ′_σ. (nat) for it along m carries it to its value at 1_σ. This is the argument of the lemma again, but only for Σ′, so nothing is circular.
  - The naturality cells to be compared are such pairs, one dimension after the other. At 1_σ they agree by (nat-β). For this m has to be the identity morphism at h = 1_σ. If the chosen filler F(h) at an entry is not, correct it by the loop F(1_σ)⁻¹ ; I, where I is the filler of the identity. Whiskered with T(h), this is a loop at Y(1_σ) ; T(h), with Y(h) the target side of the condition. It is moved to Y(h) along the naturality cell of the terms in Y, which are over Σ′_σ. Here the structure (A, σ, 1_σ) has the cells of the identity morphism as its entries h_d and h_r, and they are coherences by (nat-β).
- So the terms inside a signature need no condition. They may contain opaque definitions, or pass through X\X.

*Status.* The induction for h_r was read by "Prove SUB's binder laws" and holds. Three points of theirs are included above. The earlier version of the lemma, for `lim` targets, was read and holds (`reviews/binder-and-one-rule-check-2026-12-23.md` §6.1).

In particular nat at an entry d is h_d, since h_d is a candidate and is trivial at 1_σ. And nat_c([υ]) is the cell that (unit) gives, by moving (nat-β) at υ along [υ] ≡ 1. So the version at [υ] follows from this one.

> **Proposition.** For the first structure, this rule and BREP at Φ = X with limits give the same.

*From this rule to BREP.*
- Λc := c[υ], and π_σ := [σ]. β is (nat) for c at the morphism [σ].
- (BREP-cone) is uniqueness.
- For uniqueness of Λ, let θ : f ; [X] ≡ g ; [X] over Γ, Σ. Then θ[υ] with (unit) gives f ≡ g, and (nat) for the cell θ says that this lies over θ.

*From BREP to this rule.* (unit) and uniqueness are Proposition B.1 of `binder-representability.md`. For (nat):
- Suppose first that S is over Γ and T = X. Then c[σ] ; h ≡ Λc ; π_σ ; h ≡ Λc ; π_τ ≡ c[τ], by β, (BREP-cone) and β.
- For T a `lim` expression, split T into its legs. A leg into a sort is the case before, with cotensors moved to the source. A leg into an object K over Γ says c[σ] ≡ c[τ]: add a sort Z with an entry j : K → Z, and take Z := K, j := 1 in both models. (Correction from the check, §3.2. The cone rule for a general target is not on the sheet.)
- For S over the sorts, work over a context with an object V, and add an entry w : V → S to Σ. It is allowed, since S is `lim`. The case before applies to w ; c, which has its source V over the context. Take V := S(σ) and the models (σ, 1) and (τ, S(h)). The result is c[σ] ; T(h) ≡ S(h) ; c[τ].
- (nat-β) is clause (C3) of `binder-representability.md` §2: the cone cell along an identity is the identity. BREP needs that clause too, and there it is stated as a coherence condition of the cone. ∎

So the rule keeps all the strength of the binder, and says apart what BREP says in one breath: the universal structure exists, and every term is natural. One premise is still over a variable structure, that of (nat). That is unavoidable, since the statement is about open terms.

*For the last structure* (nat) is new. For c : W → T over a variable cone on W it says that c[σ] ≡ [σ] ; c[υ]: every term about a variable cone comes from the universal one. The argument for its truth is the same. A morphism h : σ → τ is read as the graph of h, a span from σ to τ with apex σ, which is again a structure. The relational reading of c on this span gives the cell. Theorem R is written for sign +, so sign − needs to be read.

### 6.3 Coinductive objects

**Yes, from the same rule.** Let the last structure be formed when every source is linear in X, with targets that may contain X. *Correction 2026-12-23: in each entry exactly one source is linear in X and the others are over Γ. (X, X ▸ A) has no last structure (`reviews/sheet-section-6-draft-check-2026-12-23.md` §1).*

| | Sources | Targets |
|---|---|---|
| first structure | X occurs covariantly, `lim` | X occurs through limits, `lim` |
| last structure | X occurs linearly | X occurs covariantly, `lim` |

- *Limits:* the targets are over Γ.
- *Streams:* X with hd : X → A and tl : X → X. The last structure is the object of streams, (lift) is corecursion, and uniqueness is coinduction.
- *Automata:* X with out : X → A and step : E × X → X.
- *Infinite trees whose branching depends on the label:* X with a : X → A and b : X ×_A E → X, for E → A with A a groupoid. These are not derivable now without descent (`coinductive.md` §4).

*Why it is sound [argued, unchecked].* Let σ_i be a diagram of structures on X_i, and X the colimit of the carriers. Since S is linear, S(X) is the colimit of the S(X_i). The maps S(X_i) → T(X_i) → T(X) then give exactly one structure on X, and it is the colimit. So structures have colimits, computed on the carrier. The category of structures is accessible, because S and T are. A category that is accessible and has colimits is presentable, and has a last object. For the entries that are cells use S(X) ⊗ ⟦D¹⟧, which is linear too.
- The spec's counterexample to final models (§9.3) has a source X ×_A E over a base that is not a groupoid. It is not linear, so it is excluded.
- A constant source such as p : ⊤ → X is excluded too. That is right: a last pointed structure would be a different universal property.
- *Conatural numbers,* X → ⊤ ⊔ X, have a target that is not `lim`. The argument only needs that T is covariant and accessible, so the condition could be wider. The same holds for sources on the other side, where the class `acc` was removed.

**A signature may satisfy both conditions,** for example (X, s : X → X). Then it has a first structure, ∅, and a last one, ⊤. So the direction is chosen, and is not read off the signature.

### 6.4 The designs, compared again

| | Binder (BREP) | Two rules without naturality (§4.1) | First or last structure, with (nat) (§6.2) |
|---|---|---|---|
| Limits and initial models in one rule | yes | no | yes |
| Naturality of every open term | yes | no | yes |
| Coinductive objects | no | no | yes |
| Clauses | form, leg, cone, intro, β, uniqueness | six | form, lift, unit, (nat), (nat-β) |

**I recommend the last one.** Three readings support it, all at argument level:
- (nat) holds at the last structure, by the argument of Theorem R (`reviews/first-or-last-structure-check-2026-12-23.md` §1). Theorem R still needs its cases for the new descent operations.
- Last structures exist for `lim` targets, streams included (§§2, 4 there).
- The proposition of §6.2 holds in both directions, and every use of the binder is covered (`reviews/binder-and-one-rule-check-2026-12-23.md` §§3.2, 6.1).

Still open: canonicity with (nat) and last structures.

*The condition on terms inside a signature.* The type of a morphism has to say how a boundary u moves along h. With (nat) this is nat_u(h), over the entries before. So only the types of these terms are restricted, to `lim` expressions, and the terms are free (the check, §3.4). Without (nat) the terms too may pass only through `lim` expressions, and an opaque definition is not allowed.

## 7. The four comparisons

**Four become two.** Each of the two is a general statement. I do not think that one statement covers both, for the reasons in §7.3.

### 7.1 (A1) and (C1′): products are tensors with the mixed cells inverted

For a list A₁, …, Aₙ of objects, n ≥ 0, let
```
P(A₁, …, Aₙ) := μ( X;  m : (A₁, …, Aₙ ▸ X),  Inv(□^{i}_m) for each cut A₁ … Aᵢ | Aᵢ₊₁ … Aₙ )
(prod)    A₁, …, Aₙ : ⋆        ⟹   Inv( P(A₁, …, Aₙ) → A₁ × … × Aₙ )
```
- *n = 0:* there is no cut, and P() is I. This is (A1).
- *n = 1:* derivable, both sides are A₁.
- *n = 2:* one cut. This is (C1′).
- *n ≥ 3:* derivable from n = 2. The last cut makes m factor through A₁ × … on the left block and Aₙ, and the earlier cuts split the left block.

*One reservation.* The map in (prod) uses the projections (A₁, …, Aₙ ▸ Aᵢ), which discard inputs. Those come from the case n = 0. So the family has to be read in order of n. It is one statement, but its cases are not independent of each other as expressions.

*Neither case gives the other.* The model 𝒬 of `ordinary-math.md` Theorem 6.4 has unit ⊤ and refutes the comparison at n = 2. In the other direction the case n = 2 cannot be stated without n = 0.

### 7.2 (img) and (gen): a map out of an image is invertible when it is so on objects

Let p : X → L be fully faithful, g : G → L a monic family of objects, and k : G → Core(X) a map over L. By initiality k corresponds to one map h : Img(g) → X over L.
```
(full)    k is invertible   if and only if   h is invertible
```
- *From right to left* gives (img): take X := Img(g) and h the identity. Then k is G → Core(Img(g)). Conversely (img) gives this direction, since k is that map followed by Core(h).
- *From left to right* gives (gen): take X := L := B, G := Core(B), and k the identity. Then h is Img(ι_B) → B. Conversely, for k invertible h is, up to k, the map Img(Core(X) → L) → X. As p is fully faithful, that image is the same as the image over X, and (gen) at X applies.

So the two are one statement, that Core and Img are inverse to each other. As operations they remain two, one for each direction. They are independent in at least one direction: the model over D¹ satisfies (gen) and refutes (img) (`reviews/full-by-image-check-2026-12-23.md` §5).

### 7.3 Why not one

**They have a common form, but it is not a rule.** Each of the four says: *this object, with this structure, is the first structure of that signature.*

| | Object | Signature |
|---|---|---|
| (A1) | ⊤ | a point |
| (C1′) | A × W | a multimap out of (A, W) with mixed cells inverted |
| (gen) | B | the image of its core |
| (img) | Core(Img(g)) | a map from G |

As a general rule this would need a condition that says for which objects and signatures it holds. It is false for most, for example for ⊤ and the signature of ℕ. There is no decidable condition that is both correct and complete:

> For a finitely presented group Γ, let Σ_Γ be a point with a loop of type ≡ for each generator and a cell for each relation. ⊤ is a structure of Σ_Γ. It is the first one only if Γ is trivial, and that is undecidable (Adian–Rabin).

For groups that are not trivial, the first structure of Σ_Γ has Γ as the loops at its point, so it is not ⊤. For Γ trivial it may still have higher cells. Adding a filler for them, X `trunc 1`, makes "only if" into "if and only if". So any general rule has to list the cases that it accepts, and (prod) and (full) are such a list.

**A common reason exists, but it is not finite.** In ω-categories all four hold because a map is invertible if it is so on cells of every shape Dⁿ. That principle has a premise for each n. (*Later:* with the disks as one family over ℕ it is one premise, `one-comparison-principle.md`.) Its finite part for objects and arrows is (gen).

**The two are about different things.** (prod) compares two ways to combine objects. (full) compares an object with its objects and arrows. The models 𝒢 and 𝒬 of Theorem 6.4 change only the tensor, and limits, colimits, Core and Img are computed in each degree. So (img) and (gen) hold there [argued], while (prod) fails at n = 0 in 𝒢 and at n = 2 in 𝒬. So (full) does not give (prod). That (prod) does not give (full) I have not shown. (C1′) does not follow from (gen) together with descent either (`product-comparison.md` §1, checked). Splitting (full) into (img) and (cells), "an object is its cells", would be stronger than (full): `reviews/one-comparison-principle-check-2026-12-23.md` §3.

## 8. The set after this

| Kind | Rules |
|---|---|
| structure | contexts, substitution, definitions |
| coherence | one rule with its comparison cell |
| equivalences | (eqv) |
| universal objects | the first or last structure of a signature, with (nat); (shape) |
| comparisons | (prod), (full) |
| gluing | descent |

*To check:* §6, that the formula for morphisms is right for cones with entries S(W) and natural maps on the side of the apex; §7.1 at n ≥ 3; §7.2, that the image over L and over X agree.
