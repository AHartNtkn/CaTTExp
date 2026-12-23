# A kernel without marks: the rules, the surface, conservativity

*2026-12-23, ledger S101. By "Decide whether the kernel needs marks". Continues `kernel-without-marks.md` (called **N** here). This is the draft of the spec change. **The spec is not changed until the independent checks have passed.** N has had one check, which found gaps that N now repairs. This note is argument level and **unchecked** throughout. (P) is the proposed kernel, (M) the present one.*

## 0. Result

- **Every current rule has a counterpart** (§2). About twenty rules and the evidence grammar go. What is new: ≡, |·|, (inv), and five types for the fibration structures.
- **Fibration structures** become types with elements, and (FIB-coind) becomes the introduction rule of those types (§3). It keeps its guard. No projection has to compute.
- **(SLOT-coh) with `inv` cells follows from (SLOT-coh) without them,** by (ind), if the side condition may read `ind` (§4). That reading is an extension of the coherence rule, and it is the point to check first. (SLOT-coh⊗) does not follow.
- **Conservativity** holds in both directions between (P) and the form of (M) in which terms display their evidence, for statements whose types contain no marks, inverses, `ind` or FULL, on the part of each kernel that §5.2 names. For (M) exactly as it stands, one direction holds and the other is open at one named point.
- **The surface** can stay as it is: `f : a → b` with the attribute `inv` on declarations, and `f⁻¹` (§6).
- **What stays** that the first version of N had as gone, or did not mention (§7): a label for the gap mark on the diagram of A\ᵐC, the graded target rule, and (GLB). FULL at an arbitrary property may add strength.
- **The soundness argument for ≡** (`kernel-soundness.md` §55.3) fits these rules, with one step to correct (§8).

## 1. Syntax

```
A, B ::= ⋆ | t →_A u | t ≡_A u
       | Cocart_T(p) | Cart_T(p) | Dist_p(χ) | DistPres(h) | CC(θ)          fibration types (§3)
t, u ::= … as now, without πᵢ(t; e) …
       | |c| | path(t; s, s′, l, r) | un(t; s, s′, l, r)                     coercion, (inv) and its comparison |path(…)| ≡ t
       | ind(A; d; b, c) | comp(A; d)
       | Full(L; x. Π; z) | pr(q) | …
       | πᵢ(e) | inst(e; δ) | fib_j(𝒞; σ)                                    projections, instances, certificates (§3)
Γ    ::= ε | Γ, x : A                                                        no marks
```
Notation. **Inv(t) := (c : a ≡ b, d : |c| ≡ t)** for t : a → b, and □_t is the square of N §4 (for `ps`) or of Lemma M (for a gap mark). Judgments: contexts, types, terms, substitutions, pasting contexts, and multimaps. There is no judgment for a mark. Two terms are equal only if they are syntactically identical, **with no exception**: the β-rule for projections of evidence goes.

**A marked hypothesis is three entries.** (x : a → b)^{inv} becomes x : a → b, c : a ≡ b, d : |c| ≡ x. One entry c : a ≡ b, with |c| for x, is equivalent, since (x, d) is a based path. The three entries are better as the translation of a mark: substituting a term t for x gives statements about t itself, and not about |path(t; …)|. §§5 and 6 use this.

## 2. What each current rule becomes

*Kinds:* **same** (restated with ≡), **derived**, **gone** (nothing is left to state), **type** (now a type or a term), **stays**.

### Core and cell marks (sheet §§1–5)

| Current rule | Becomes | Kind |
|---|---|---|
| (ε), (ext), (⋆), (→), (var), (⟨⟩), (ext-sub), (op) | the same, without "a substitution preserves marks" | same |
| (coh), operation case | (coh→) | same |
| (coh), coherence case; (COH-inv) | (coh≡): coh_{Δ, t≡u}[σ] : t ≡ u | same |
| exception for t⁻ˡ, t⁻ʳ, λ, ρ in the type of a coherence | exception for \|·\| and, if §4 is accepted, for path, un, ind and comp | same |
| (S-mark) | (var) at the entries of Inv(x) | gone |
| (S-proj) at `inv`; (DES), (DES-inv) | inverses by ind (N 3.4, 3.5) | derived |
| (S-intro) at `inv`; evidence inv(t; …) | (inv) | same, finite data only |
| (OP-inv), (INV-fac), (INV-obj) | N §3 | derived |
| `ps`, (INV⇒PS), (OP-ps), (PS-fac), (S-∀) at `ps` | Inv(□_t), N §4 | derived |
| (LIFT-inv) | (LIFT) at ≡: θ : R u ≡ R u′ gives lift θ : u ≡ u′, with cmp : R(lift θ) ≡ θ up to the boundary | same |
| evidence `!`, `can`, `dinv`, `πᵢ(e)`, `inv(e)`, `conj` | terms of type Inv(t). The elaborator writes them | gone |
| evidence `ind`, and (CYL-ind) | (ind). A is any type. No condition on gap marks | same |
| `grpd_k`, `linv_p`, `trunc n` | the same data. (ε)^{inv} becomes ε : d ∘ s ≡ 1 | same |
| F(Δ, μ_γ) | not needed. Only 𝔉(Δ) is left | gone |
| (opq-mark), M_o, the bit for (CYL-ind) | an opaque definition exports terms, some of type Inv(o[…]) | gone |

(ind) binds b and c in A. As now, it may occur in the substitution of a coherence. Whether it may occur in the type is §4.

### Binding formers (sheet §6)

| Current rule | Becomes | Kind |
|---|---|---|
| (LIFT), rows BREP, FULL, G-abs, tr, DESC | the same, at → and at ≡. cmp has type ≡ | same |
| (SORT), (OP), (CELL) | the same, and (CELL≡) for r : u ≡ v, with β♭ : u[t] ≡ v[t] and r° : r ▹ T(!) ≡ β | same |
| `inv` or `ps` on a (CELL) | the entries of Inv(r) or Inv(□_r). □_r has source [⟦D¹⟧, S], which is `acc` when S is | derived notation |
| `inv` on a unary (OP), S `lim` | (CELL≡) needs parallel cells, so this is s, s′ : T → S with l, r as (CELL≡). T is `lim`, so it may be a source, and S is `lim`, so it may be a target | derived notation |
| `mix(P\|Q)` on a multimap (OP) | the entries of Inv(□_m). The cotensors in □_m are of the inputs, which are `acc` | derived notation |
| (PAR): "entries not marked `inv`" | "entries not of type ≡, and not among the inverse data of a unary (OP)" | same |
| (BREP-form, -leg, -cone, -intro, -β), (higher) | the same. β, cone_h, u, w have type ≡ | same |
| (BREP-mark) | the legs at the entries of type ≡ | gone |
| μ in lim^μ, colim^μ | stays: it says which entries of the cone have type ≡ | stays |
| `mix` on the diagram of A\ᵐC | stays as a label (§7) | stays |
| (FULL-form), (FULL-mark), (FULL-uni), (FULL-lift) | N §1.2, for Π a list of Inv-data and fibration types. For other properties see §5.2 | same |
| (G-abs) | the same | same |
| (FIL) | the same. Fillers have type ≡ where they are coherences | same |

### Descent, multimaps, h-levels (sheet §§7–9)

| Current rule | Becomes | Kind |
|---|---|---|
| `cocart`, `cart`, `dist`, `dist-pres`, `cc` | types (§3) | type |
| (S-mark), (S-proj), (S-∀), (S-intro) at these | variables, πᵢ(e), inst(e; δ); (S-intro) is a certificate with one template | type |
| (FIB-coind) | the introduction rule fib_j(𝒞; σ) | same |
| (FIB-tr), (tr-mark), (tr-lift) | the same. (tr-mark) gives a term of Dist(λ_c). (tr-lift) takes a term e : Dist(χ) | same |
| (DESC₀), (DESC_{k+1}), (DESC-univ), (LOC-fib) | the same. κ_v and boundary cells have type ≡ or Inv. gp(e) comes with a term of Cocart(gp(e)) | same |
| (DESC-cc) | gives elements of Inv for the components | same |
| the duality D | the same. t ≡ u goes to t ≡ u or u ≡ t. It has no marks to preserve, so that open assumption goes | same |
| (SLOT-coh), `inv` cells in any slot | derived from the bare rule (§4) | derived |
| (SLOT-coh), directed cells in last slots | the same | stays |
| (SLOT-coh⊗) | the same. "`inv` generators" are ≡-entries | stays, as in S96 |
| (A1), (C1′), (a′) | constants of type Inv(I → ⊤) and so on | same |
| `mix`: declared, (closure), (cells), `intro`, `conj`, `cut` | Inv(□_t), Lemma M | derived |
| (MIX-intro) without (GLB) | the premise at the evaluations | derived |
| (GLB) | the premise, for X = U ⊗ 𝔻_n and so on, gives Inv(□_t) | stays |
| `tgt` at p = q = 1 | from the above | derived |
| `tgt` at higher (p, q) | a rule from the data to Inv(□_t) | stays (§7) |
| fill_C, ctr_C of `trunc n` | the same data | same |

**Count.** Gone or derived: thirteen clauses for `inv` and `ps`, the six clauses for gap marks except the graded target, all evidence forms, (opq-mark), (BREP-mark), one exception to syntactic equality, and one case of (SLOT-coh). New: the type ≡, |·|, (inv) with its comparison. (ind) and (LIFT) at ≡ were there before as (CYL-ind) and (LIFT-inv).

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
Cart is the D-image. The unit is a cell of type ≡, and the naturality of ε is Inv(□_ε), which is `ps`. So the only cell that stays directed is the counit, as now.

These types have elements but no ≡ between elements. Two elements are compared through their projections, which are cells. *Why not ≡:* `(ind)` for these types would need them to have spaces of elements in the syntax. Nothing uses it, because each is a property (`property-certificates.md` §§4.1–4.2).

### 3.2 (FIB-coind)

> **(fib)** A certificate 𝒞 is a finite set of templates j, each with a context Θ_j, a fibration type Q_j over it, and a recipe. The recipe gives a term over Θ_j for each cell clause, a **member** for each fibration clause, and for each clause "for every δ : Π" the same over Θ_j, δ. A member is a term of the fibration type in which no fib_j(𝒞; –) occurs, or fib_i(𝒞; σ) with σ free of 𝒞, or such a member moved along a displayed cell of type ≡ that is free of 𝒞. Then σ : Θ_j gives fib_j(𝒞; σ) : Q_j[σ].

- *What gets simpler.* `inv` and `ps` clauses are now cell clauses: terms of type ≡. So "complete evidence for each `inv` or `ps`" is one more case of "a term in which 𝒞 does not occur". `plain e` is any such term.
- *What must not get simpler.* The guard. The counterexample to the first version (a template that concludes DistPres(u) and applies inst to its own instance) can be written here in the same way. Terms free of 𝒞 exclude it, and stages work as now.
- *`inv` is never a conclusion.* This holds by syntax, since ≡ is not a fibration type. (No Inv templates) is not a condition any more.

### 3.3 Projections do not compute

In (M), πᵢ of supplied evidence is the supplied cell, by definition. This was needed because nothing else related them. Here:

> **Claim 3.1.** Let e be a certificate instance whose recipe gives (ℓ, η, ε, n, τ, h, w) for p. Then the projections of e are joined to the recipe's data by cells of type ≡, by terms that use only the present rules.

*Argument.* Both (ℓ, η, ε, n, τ) and (π_ℓ(e), …) are left adjoint data for the one map r^♮, with a unit of type ≡ and a pseudo counit. The construction ζ_ℓ, ζ_ε, (ζ_η, ζ_τ) of `property-certificates.md` §4.1 joins any two such data. It uses the two families only, and nothing about where they came from. For h, both h and π_h(e) are elements of one fibration type, and the claim applies to them one level up. So every projection, at any depth, is joined to the supplied cell after finitely many steps. The clause w and the types Dist, DistPres and CC have no cell clauses other than elements of Inv, and two of those are joined by N 3.2. ∎

The same argument gives what replaces "at `ind` evidence the projection is ind at the clause, with base πᵢ(d)": by (ind) it is enough to compare at refl, where ind(Q; d; a, refl) and d are two elements of Q for one map.

*What to check here.* §4.1 of `property-certificates.md` is checked, but with both families as evidence for `cocart`. The use for data that is only a recipe (its h and w may contain instances) is new. The argument reads only the first five entries, which are free of 𝒞.

### 3.4 The uses in descent

- κ_v for d = 1 is an element of Inv for a map of objects. For d ≥ 2 it is an element of Inv of a cell. So a marked entry of Desc^μ is a pair of entries, and μ says at which v they are present.
- The marked cotensor [⟦D¹⟧, E]^♮ is ⟦D¹⟧\ᵐE. See §7 for its label.
- (tr-cc) concludes an element of T ≡ T′ whose coercion is ≡ to the filler. It comes from (inv) at the two fillers v, v′ and (tr-lift) at k = 1 for ≡.
- Fib(X) := (E : ⋆, p : E → X, e : Cocart(p)). It was the only context with a mark on a map, and it is now an ordinary telescope.

## 4. ≡-variables in (SLOT-coh)

Let Π be a planar pasting context with ≡-cells, and Π₀ the context without them: from each hom, the first node of its pasting context of ≡-cells.

> **Claim 4.1.** Suppose the side condition of (SLOT-coh) may read `ind`, `comp`, `path`, `un` and |·|, by the rules below. Then each instance of (SLOT-coh) over Π at a type A is given by the bare rule over Π₀ and (ind).

*Proof.* The ≡-cells over the nodes of one hom form a pasting context, so they come in pairs (y : B, c : x ≡ y), each depending on earlier entries only. No node of another hom depends on them. Contract the pairs with (ind), the last one first. What is left to give is an element of A₀ := A[y ↦ x, c ↦ refl, …], over Π₀. This is an instance of the bare rule:
- *The type.* A₀ is a cell type of dimension ≥ 2, and substitution puts variables for variables and refl, a coherence, for c. So its heads are allowed.
- *Forests.* The condition over Π asks for equal forests after each class is collapsed to one node. Substituting x for every node of its class does that.
- *Occurrence.* Every class and object occurs on both sides of A. So every node of Π₀ and every object occurs on both sides of A₀. ∎

**The reading.** ⟦ind(A; d; b, c)⟧ := ⟦d⟧, ⟦path(t; …)⟧ := ⟦t⟧, ⟦|c|⟧ := ⟦c⟧, and comp, un and refl are read as identities, if every part of the term is built from allowed heads. In the binder of A, b and c are read as variables.

**Why the reading is needed.** Without it the claim holds only for types A that contain no earlier instance over a context with ≡-cells. Those instances are now `ind`-terms. The pentagon is a case: it contains an associator in a slot, f ∘ ⟪L, |α|, R⟫, and the slot action on a cell is itself such an instance. One could keep that one head and forbid the rest. I did not find a proof that this is enough.

**Is the reading sound?** The argument: (coh≡) is sound over a context Δ because in the free model on Δ the spaces of cells are sets, and two parallel cells with the same value in the device are equal. ind, path and |·| have a value in every model. In a model whose spaces of cells are sets, every path is constant. So the value of ind(A; d; b, c) is that of d there, and the value of path(t; …) is that of t, which is an identity. Values are preserved along the map from the free model to any other. For pasting contexts of the core and for bare planar contexts, that the spaces are sets is what the present soundness proof of the rules already uses (`slot-coherence.md` §4). The argument needs ind to be preserved by maps of models, which is naturality of transport. It excludes binding formers and operation symbols, as now, because a free model on Δ has no values for them.

*Same reading for (coh).* It then gives coherence over core pasting contexts with some ≡-variables, by the same contraction. (M) has that only through (COH) and `inv` marks.

*What it costs.* The gluing has a clause for the side condition, and the decision procedure has five more cases. Whether canonicity is affected is for `kernel-soundness.md`. If the reading is refused, the `inv` form of (SLOT-coh) stays as a rule, with ≡-variables, and nothing else in this note changes.

**(SLOT-coh⊗) does not follow.** Its generators (f, [1]) are cells f₁ ∘ ⟪e⟫ ≡ e ∘ f₀, with e : X₀ → X₁ an arbitrary map. Neither side is a variable, so (ind) does not contract them. N §7 suggested that part of this rule might be derivable. This route does not give it. The rule leaves only by Claim H (S96).

## 5. Conservativity

### 5.1 What it should mean

(P) and (M) have different types, so "the same theorems" needs a common language.

> **Definition.** A judgment type Γ ⊢ A is **plain** if Γ and A are built from core types (⋆, →), variables, coherences, and the formers other than FULL, with no marked entry, no inverse or other projection, no `ind` and no evidence in them. Comparison cells of formers may occur: β in (M), |β| in (P). Γ ⊢ A is plain **over marks** if Γ may also have entries marked `inv`, and A and the other types are as before.

A plain statement reads the same in (P) and in (M). **Conservative** means: a plain A over Γ has a term in one kernel iff it has a term in the other. The term may use everything.

Let **(M_e)** be (M) with evidence displayed in every term that depends on it (t⁻ˡ(e) and not t⁻ˡ), one evidence form per clause, and projections that do not compute. This is the merged judgment of `gap-marks-and-one-judgment.md` §2 with the separate projections of S92. (M_e) and (M) differ in the terms and prove the same marks.

### 5.2 Between (P) and (M_e)

> **Theorem 5.1 [argued].** Assume:
> - FULL in (P) is used at lists Π of Inv-data and fibration types, which is what (M) has;
> - (P) has the `inv` form of (SLOT-coh) with ≡-variables as a rule, and not the wider reading of §4;
> - no coherence of (M_e) has a destructor t⁻ˡ, t⁻ʳ, λ, ρ in its **type**.
>
> Then (P) and (M_e) are conservative over each other for statements that are plain, and for statements that are plain over marks.

*Proof.* There are two translations. Both are defined by recursion on raw syntax and commute with substitution **on the nose**.

**F : (P) → (M_e).** A term c : a ≡ b goes to a cell F₀(c) with evidence F₁(c) for it.
- A variable c : a ≡ b goes to (c : a → b)^{inv} and its evidence. |c| goes to F₀(c).
- path(t; s, s′, l, r) goes to t with inv(t; s, s′, l, r; F₁(l), F₁(r)). un(…) goes to 1_t.
- (coh≡) goes to the coherence with (COH-inv). (ind) goes to ind, and to ind at the mark for F₁. comp goes to comp. (LIFT) at ≡ goes to the lift with (LIFT-inv).
- c ≡ c′, for c, c′ : a ≡ b, goes to F₀(c) → F₀(c′) with `inv`. This loses nothing, by N 3.3.
- Inv(t) goes to a cell with an `inv` cell from it to t, which gives evidence for t by ind. So FULL at Inv(t) goes to FULL at `inv`. Fibration types go to the marks.

**G : (M_e) → (P).** (x : A)^{inv} goes to the three entries of §1, and evidence for t goes to an element of Inv(t).
- Each evidence form goes to the derivation of N §3 or §4 for its clause, which is one term with parameters. So it commutes with substitution. t⁻ˡ(e) goes to the inverse built from G(e).
- An entry (b^m, c) of an `inv` cylinder in (CYL-ind) goes to (b, Inv-data, c, Inv-data for c). This telescope contracts by (ind) and N 3.2.
- A comparison cell β of a former goes to |β|, with (β, refl) as evidence.
- FULL and (FULL-mark) at p go to N §1.2, with pr of the point that p ends in. The other marks go as in §2.

*On plain statements both are the identity,* up to β against |β|. So a term of A in (P) gives a term F(t) of A in (M_e), and conversely with G.

*Over marks.* Let Γ have entries x^{inv}. A term of A over Γ in (M_e) gives a term of A over G(Γ). Conversely, let t be a term of A over G(Γ) in (P). Then F(t) is a term of A over FG(Γ), whose entries are x, c^{inv}, (d : c → x)^{inv}. Substitute x for c and 1_x for d. The first needs evidence for x, which Γ gives. A mentions neither c nor d, so the result is a term of A over Γ. ∎

*On the assumptions.* The third is needed because G sends a destructor to an `ind`-term, which the side condition of (P) does not read. The check of N found no use of such a coherence in the spec. With the reading of §4 the third assumption can go, but then F has to send a coherence with `ind` in its type to (M_e), which has none. So each reading gives one direction without a restriction, and I have both only on the common part.

**What makes it work** is that no two routes have to be compared. The translations are strict, and the round trip is only taken on statements that it fixes.

**What it does not say.** For a type A that contains t⁻ˡ(e), an `ind` or a FULL, A and FG(A) are different types. They should be equivalent. To prove it one compares FG(u) with u for all subterms u, and the comparison of a substituted type is reached in two ways. That is the problem which `conservativity-reduction.md` reduces to (GC\*), and it is open. It is not specific to (P): the same question arises for any two presentations of the kernel.

**FULL at any property.** (P) allows any Π with a proof z that it is a property. For Π with cell entries this should be no gain: let F_x be the groupoid core of the limit whose points are Π(x). By z and (G-abs), any two points of F_x agree uniformly, so Π(x) has an element iff F_x → ⊤ is `inv`, and FULL at that mark is the same object. The gap in this argument is that Π(x) must be given as a cone context with apex ⊤, up to ≡, and I have not proved that every such Π can be. Until then the rule should be stated for the list that (M) has, or its strength is an open item.

### 5.3 Between (P) and (M) as it stands

- **From (P) to (M):** F followed by the map from (M_e) to (M) that forgets displayed evidence where the judgment gives it, and computes projections. Forgetting and computing only identify terms, so typing is preserved. A plain statement proved in (P) is proved in (M).
- **From (M) to (P):** *open*, for two reasons.
  1. *Projections compute in (M).* A derivation may use that linv(inv(t; s, …)) **is** s. This can be handled. Translate x^{inv} to bi-inverse data (x, s, s′, l, r), where l and r carry the same data, down to depth N, and have type ≡ at the bottom. Then the projection of supplied evidence is the supplied cell, strictly. A derivation is finite, so it uses projections to a bounded depth, and N can be chosen for it. [sketch]
  2. *t⁻ˡ depends on t only.* If t is `inv` by the judgment, t⁻ˡ does not record why. G has to choose a reason. The choice can change under a substitution: in g = x₁ ⊗ x₂ with x₂ marked, the reason is x₂. If a marked cell is substituted for x₁ there are two. Then G(t⁻ˡ[σ]) and G(t⁻ˡ)[σ] are joined by a cell (N 3.2) and are not equal. **This is the one point that I cannot do.** It is the same question as whether the merged judgment (E32 (7)) is conservative over the present one.

  A derivation in which each such term keeps its reason under the substitutions that occur does translate. I know no plain statement that (M) proves and (P) does not.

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
| `by coherence` | (coh≡) |
| `have : f is invertible := ⟨g, h, l, r⟩` | (inv) at g, h, l, r |
| applying a lemma about an invertible x to t | t for x, and an element of Inv(t) that the elaborator finds |

- **Finding the element.** The elaborator runs the present decision procedure for `inv` and `ps`. It writes the matching lemma of N §3 at each step. If it fails, the error is the present one, "cannot show that t is invertible", and the user gives inverse data.
- **What the user sees.** `x ≅ y` and `x = y` in goals, and never |c|, Inv or path. |κ| is printed as κ. Statements about an invertible x stay about x, because of the three entries of §1.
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
2. **The graded target rule stays.** `tgt` at p, q not both 1 has no derivation. It becomes a rule from the `linv_p`, `linv_q` and `grpd_{p+q}` data to Inv(□_t). The first version of N did not say so. (GLB) also stays.
3. **"Nothing in strength" is a claim about ≡, |·|, (inv) and (ind).** Theorem 5.1 argues it for them. It does not cover FULL at an arbitrary property (§5.2).

## 8. The soundness and canonicity argument, read against these rules

`kernel-soundness.md` §55.3 argues that ≡ is sound in both models and gives its gluing row. I compared it with §1 and N §1.1.

- **The introduction rule.** §55.3 states it with one inverse s. Here there are a left inverse s and a right inverse s′. This is the bi-inverse lemma that §55.3 cites for C, and saturation follows from it by taking s = s′. So nothing changes. Two inverses are needed for N 3.1: with one inverse on both sides the data is not a property.
- **≡ between two ≡-cells.** §55.3 recommends that c ≡ c′ be *defined* as |c| ≡ |c′|. I keep it as a type of its own. The two are equivalent by N 3.3. If it were a definition, (ind) at a base point c : a ≡ b would have to say how a family over c′ moves along a cell between coercions, which is a second induction rule. In the models both readings are the invertible 2-cells, so the soundness row is the same.
- **One step to correct.** §55.3 says that c, c′ : a ≡ b with the same |c| are joined because Σ_b (a ≡ b) is contractible. That contractibility joins (b, c) and (b, c′) for **all** c, c′, by a cell that may move b along a loop. It does not join c and c′ over a fixed b. The right reason is N 3.3 (`co_lift_full`), which uses (inv).
- **Lifts.** §55.3 asks that |lift θ| ≡ lift |θ|. This is derivable: both have R-image ≡ |θ|, so (LIFT) at ≡, one level up, joins them.
- **Canonicity at a closed c : a ≡ b.** §55.3 joins c to path(|c|; …) by ind. It is also N 3.2, since (c, refl) and (path(|c|; …), un) are two elements of Inv(|c|).
- **Not covered there:** the fibration types of §3, the reading of ind in side conditions (§4), and FULL at an arbitrary property.

## 9. Order of the spec change, once the checks have passed

1. Chapter 1: types, |·|, (inv), (ind), no marks in contexts, no exception to syntactic equality. Chapter 2: the two forms of (coh).
2. Chapter 3 becomes a chapter on ≡: the lemmas of N §3, □_t and pseudo, object data, the fibration types with (fib).
3. Chapter 6 §6.8 (FULL), chapter 7 (INIT entries), chapter 8 §8.1 (gap marks as Inv(□), the bare (SLOT-coh)), chapter 9 §§9.1–9.3.
4. The sheet, from §2 above.

## 10. Open items

| Item | Owner |
|---|---|
| Independent check of this note, first Theorem 5.1 and §3; and of the repairs in N | to be assigned by the coordinator |
| Second check of N (strength) | "Find what was smuggled into the kernel" |
| The exact form of (ind), and whether the primitives can be reduced | "Find unbiased rules for the kernel" |
| Encode N §1.1 in the syntax of the Rocq kernel | "Settle the kernel mark judgment", after the checks |
| N Prop. 4.1 step 3 without (SLOT-coh⊗) | this thread, if S96 removes the rule |
| The step of §55.3 named in §8 | "Prove the whole kernel sound" |
| the reading of `ind` in the side condition (§4): soundness and canonicity | "Prove the whole kernel sound", with "Settle chapter 8's multimap judgment" |
| Claim 3.1: check, with `property-certificates.md` §4.1 | "Find what was smuggled into the kernel" |
| (M) to (P) at "t⁻ˡ depends on t only" (§5.3) | this thread, with E32 (7) of "Settle the kernel mark judgment" |
| FULL at an arbitrary property (§5.2) | "Get the groupoid core by comprehension" |
| conversion at two elements of Inv(f) (§6) | "Settle what the surface may identify" |
| the label of §7.1 in E32 (5) | "Settle the kernel mark judgment" |
