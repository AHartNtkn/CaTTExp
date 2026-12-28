# Three simplifications: one cell, one coherence; one contraction rule; two products

*2026-12-28, "Consider three simplifications to the checker's rules". Anthony passed on an outside report on the sheet at commit 0fd2f0d with three proposals. This note tests each one. Argument level. The first version was checked by "Check kernel derivations and decidability" (`reviews/three-simplifications-check-2026-12-28.md`): no counterexample, and a better form of proposal 1, which is now §1. Its points W-1 to W-6 are worked in. The same thread then read §§1 to 5, and they hold with G-1 and G-2, which are worked into §5.1. **(prod) of §3 is on the sheet** (2026-12-28). So are (coh) of §1 and (con) of §2, since 2026-12-28, as the current choice. This is not a standing decision: alternatives and later changes stay open. Rocq and the native checker still have the earlier form. In this note, "today" and "the sheet" mean the state before the change.*

## 0. Answer

| Proposal | Is it right? | Is the sheet better with it? | Is the checker simpler? |
|---|---|---|---|
| **1.** A coherence carries a chain w | Yes, but a better rule does without w: **a type has a coherence if the free structure has exactly one cell of it** (§1). Nothing false gets in, and no new type is inhabited, also with cells of type ≡ and several inputs (§§1.3, 1.4) | **Yes, in that form.** One sentence replaces two cases and the variable condition. A coherence is still determined by its type | Mostly. The closures under faces go. A search comes in for types that are refused today (§1.5) |
| **2.** One induction rule | **Yes, in a form that the report does not have** (§2.2): keep (coh) over a whole contractible context, and let (con) replace the general form of (coh′), (nat) and (unit) | **Yes, in that form.** The earlier refusal compared it with the wrong thing (§2.1). As the report states it, no: everyday coherences become nested inductions | Yes: one rule and one β in place of three of each, and no set C |
| **3.** (prod) at no factors and at two | **Yes**, already proved and read | **Yes**, slightly. The sheet kept all n only "because it is one statement" | Yes: two fixed declarations. No list of cuts |

## 1. A coherence for every type with exactly one cell

### 1.0 The rule

Let Δ be a pasting context and t, u parallel operation-free terms over it. **SC** is replaced by one sentence.
```
(coh!)     SC(Δ, t →_A u)    :⟺    𝔉(Δ) has exactly one cell from ⟦t⟧ to ⟦u⟧        and the value of coh_{Δ, t →_A u} is this cell
           SC(Δ, t ≡_A u)    :⟺    ⟦t⟧ = ⟦u⟧
```
The rest of (coh) stays, and so does its term coh_{Δ,A}[σ]. In words: *a type over a diagram has a coherence when the free structure on the diagram has exactly one cell of that type.* This is the principle behind CaTT's rule. The spaces of cells of 𝔉(Δ) are discrete, so "contractible" means "exactly one".

*The cell as a set.* ⟦t⟧ and ⟦u⟧ agree below their top dimension n, because t and u have literally the same type. So a cell between them is only its top chain w, a set of generators of dimension n + 1 with ∂w = ⟦u⟧ₙ − ⟦t⟧ₙ. It is called a **witness** below. It is a set because coefficients in a cell of a loop-free unital basis are 0 or 1 (Steiner 2004; the probe allowed 2 and found none). If t and u are objects, w is one generator of dimension 0, a path of arrows.

**Where it comes from.** The report asked for w to be displayed in the term. The first version of this note agreed. The check (`reviews/three-simplifications-check-2026-12-28.md` W-3) proposed (coh!) instead, and it is better:
- *Displayed w:* completeness is true by definition. But every coherence term gets a new part, and a coherence is no longer determined by its type.
- *(coh!):* no new part, and Δ and A determine the coherence, as in CaTT. Where a type has two cells, one writes a composite, as today.

Both drop today's two cases and the variable condition. By standard 14 the version without a new datum wins. That the checker is saved a search is a fact about the checker.

### 1.1 Both of today's cases are instances

- *Coherence case.* ⟦t⟧ = ⟦u⟧, so w = ∅ is a witness. Another one would be a nonempty w′ with ∂w′ = 0, and a loop-free basis has none.
- *Operation case.* τ_Δ is a witness, of the top dimension of its hom. So any witness w consists of top generators, and τ_Δ contains them all. Then τ_Δ ∖ w has boundary 0, so it is empty.

*What is accepted beyond today:* coherences that do not use every variable, and types whose only cell is not total.

*Examples of what is new.* These are single coherences now, and each is meant:
- over α : f → f′ and β : g → g′ across an object, the type f ; g′ → f′ ; g′, with the value α ▹ g′. The cell β is not used;
- over Γ : α → β, the type α → α, with the identity as its cell;
- x ≡ x over any pasting context with an object x.

No condition that every variable is used is kept anywhere. By Proposition 1 it would add nothing: each of these types has a term under the old rule too.

*What is refused because there are two cells.* Over the 2-disk (x, y, f, g, α : f → g) the type x → y has the cells f and g. Over α and β composable across an object, f ; g → f′ ; g′ has two, the two orders of composing. Over three composable 2-cells there are two cells from the first path around the cube to the last one, the front three faces and the back three.

### 1.2 It accepts nothing false

- *In the strict model* the coherence is the cell w.
- *In 𝒦.* The free oriented (∞,ω)-category on a pasting context is 𝔉(Δ), with discrete spaces of cells (`lax-sc-completeness.md` §1). So w names one cell there, up to a contractible choice, and σ carries it to 𝒦. This is the argument for today's rule (`pseudo-vs-gray.md`, Theorem 2), and it never used that w is total.
- *Direction.* The reverse interchanger would need w = −(α ⊗ β), which is not a set of generators.
- *Unused variables.* CaTT's condition on variables fixes the direction and excludes types without a cell. The cell does both.

### 1.3 It inhabits no new type

Today's system is called T here, and **operation-free** terms are those built from variables and coherences.

> **Lemma 1 (sub-contexts).** Let Θ ⊢ct Θ₀ by κ, and let S be a sub-context of Θ₀ that is a pasting context. Let Θ_S be the entries v of Θ for which κ(v) and its type mention only variables of S. Then Θ_S is a sub-context of Θ, and Θ_S ⊢ct S by the restriction of κ. If t is a term over Θ and κ(t) mentions only S, then t mentions only Θ_S.

*Proof.* If z occurs in a term t, then κ(z) occurs in κ(t). This gives the last sentence, and with t the type of an entry it gives that Θ_S is a context. Now run the contraction of Θ and leave out the steps y ← c with c not in Θ_S. Let s be a state of the full run.
- *States stay inside.* If v is in Θ_S and z occurs in s(v), then κ(z) occurs in κ(s(v)) = κ(v), so z is in Θ_S.
- *A step inside Θ_S* removes y in favour of u, and both are ends of c in the state. They mention only Θ_S by the first point, so the step can be made there.
- *A step outside.* If c is not in Θ_S, then y is not either: κ(c) = refl_{κ(y)} and κ(y) mention the same variables. So replacing y does not change s(v) for v in Θ_S.

At the end every entry of type ≡ has become a refl, and the variables left are those of S. The result of a contraction does not depend on the steps (`contraction-without-display.md` §§2, 3). ∎

> **Lemma 2 (variables are the support).** Lemma 4.2 of `lax-sc-completeness.md` holds for operation-free terms of T over a pasting context that contain coherences over contexts Ψ ⊢ct Ψ₀.

*Proof.* Its induction needs one more case, coh_{Ψ,A}[τ] with Ψ ⊢ct Ψ₀. The value is that over Ψ₀, whose variables all occur in it. A contracted pair (y, c : u ≡ y) goes to τ(y) and τ(c) : τ(u) ≡ τ(y). It is enough that these mention only what the support of ⟦τ(u)⟧ contains. For τ(y) this is the induction hypothesis, since ⟦τ(y)⟧ = ⟦τ(u)⟧. The term τ(c) is itself a coherence coh_{Φ, a ≡ b}[ρ] of the coherence case, because the pasting context around it has no entry of type ≡, so no variable has such a type. So its ends use every variable of Φ₀. The value of a uses all of Φ₀, so by the same argument for Φ, all of ρ is in the support of ⟦a[ρ]⟧ = ⟦τ(u)⟧. ∎

> **Proposition 1.** Over a context Θ ⊢ct Θ₀, every type of operation-free terms of T that (coh!) accepts is inhabited by an operation-free term of T with the same value. So there is a translation t ↦ t\* from the new system to T that keeps values, commutes with substitution, and is the identity on terms of T.

*Proof.*
1. *EL over Θ.* Let t, u be parallel with ⟦t⟧ = ⟦u⟧. By Lemma 2, κ(t) and κ(u), with their types, use the same variables, and these form a pasting context S. By Lemma 1 both live over Θ_S ⊢ct S. There today's coherence case accepts t → u, u → t and t ≡ u. Two objects with the same value are the case where S is a point.
2. *KC over Θ.* A term s : B can be moved to any type B′ with the same value, and keeps its value. This is Theorem B of `surface-conservativity.md` §3.2, with "equal values over Θ₀" for ≈. It is stated for any context, and it needs EL and whiskering by coherences over linear trees. At level 0 the whiskering is by arrows such as \|c\|.
3. *A substitution Θ ⊢ ε : Θ₀ with ⟦ε(x)⟧ = x.* Go through the entries x : D of Θ₀. The variable x has over Θ a type with the same value as D[ε]. Move it there by step 2, and call the result ε(x). For example g : y → z becomes \|c\| ; g if c : x ≡ y is contracted.
4. *The term.* Let w be the cell of t → u. By Lemma S of `lax-sc-completeness.md` some operation-free s over Θ₀ has the value w. Then s[ε] has the value w too, and step 2 moves it to t → u.
5. *The translation* is by recursion on the head: coh_{Θ,A}[σ] goes to v[σ\*] for the term v of step 4 at A\*, or to the head itself if T accepts it. Heads are closed, so this commutes with substitution, and literal equalities of types are kept. ∎

*Used from elsewhere:* Lemma S and Lemma 4.2 (read), Theorem B (proved on paper and in Agda over an interface for whiskering).

**t ≡ t\* is one coherence** of the new system when the types agree, since the values are equal. Otherwise it is one after a move of the ends.

### 1.4 Several inputs

**The gap clause.** Let T be a planar tree and g a gap. Fix a 0-cell of Θ_v at each vertex v whose shape does not stand in gap g. The generators with these entries there, and any entry at the other vertices, span a sub-complex that is closed under ∂, and it is ⊗ λΘ_v over the vertices v of gap g, in the order of the word. 𝔉(T)_g is the sum of these over all choices of the fixed 0-cells. A type in gap g is read there. Two parallel terms have the same fixed 0-cells, so "exactly one cell" is a question about one summand. For maps, a cell is a subtree with a 0-cell at each vertex, and the inputs and the output determine the subtree.

> **Proposition 2.** Proposition 1 holds over planar trees.

*Proof.* No currying is needed, since each step goes through in one summand K = ⊗ λΘ_v.
- *Lemma S.* K is a tensor of the same complexes as before, so its cells are composites of atoms. An atom is a tuple (θ_v). Take the tree T with a disk of dimension dim θ_v for each Θ_v. Its total cell is accepted by today's operation case, and the substitution that sends each disk to θ_v gives the atom. Composites inside K are coherences over a tree with one vertex X⃗ → Z that carries a globular pasting context, in gap g. For maps, the tuple of 0-cells is the composite along the tree.
- *Lemmas 1 and 2, EL.* The projections of K to its factors are the ones used before. The support is a subtree of T with a pasting sub-context at each vertex, so it is a planar tree. The coherence case over it accepts the type. The uniqueness of the contraction holds with any condition on Γ₀ (`contraction-without-display.md` §6).
- *KC.* Whiskering at levels ≥ 1 is over a tree with one vertex. At level 0 the ends are objects. To move s from X to X′ along c : X ≡ X′, put \|c\| : X → X′ after s if X is the output. If X is an input, plug \|c⁻¹\| : X′ → X into it, where c⁻¹ is the coherence X′ ≡ X over (X, X′, c). ∎

### 1.5 Deciding it

For a type t → u let d := ⟦u⟧ₙ − ⟦t⟧ₙ.
1. If d = 0, accept: w = ∅ is the only witness.
2. If the hom has no generator of dimension n + 2, there is at most one witness. *Reason:* two witnesses differ by a cycle, the complex has the homology of a point, so the cycle is the boundary of a chain of dimension n + 2, which is 0. So w is the solution of a linear system, if it has one. For a total type it is all the top generators.
3. Otherwise search the sets w with ∂w = d. The search is finite. The elaborator may give w as a hint outside the term.

**Measured** on the 3,743 questions that the vignettes ask (`tools/gray/chain_side.patch`):

| Step | Questions | Accepted | Accepted today |
|---|---|---|---|
| 1, d = 0 | 2,529 | 2,529 | 2,519. In the other 10 a variable is unused |
| 2, nothing above | 1,164 | 1,096 | 1,096 |
| 3, search | 50 | 18. Of the rest, 29 have no witness and 3 have two | 0 |

So the quick steps settle 98.7 %, and everything that is accepted today. The patch computes these numbers beside today's test and does not implement the rule.

**A faster step 3, not proved.** If a generator g of dimension n + 2 has its source or its target inside w, then exchanging the two gives a second witness. Is the converse true, that w is alone if no such g exists? It holds for all witnesses in 14 homs, cubes and tensors with disks and whiskers up to dimension 4 (`tools/gray/unique_witness.py`; in the 4-cube only for paths). With it, step 3 would need no search once w is known. The rule does not depend on it.

*Tests of the rest.* `tools/gray/chain_witness.py`: in 12 homs up to dimension 4 the sets w with the right boundary are exactly the composites of generators. `unique_witness.py`, second part: Lemma 1 on 60,000 random contexts that contract, 38,222 of them with a proper sub-context, with composite ends and nested cells. No failure.

### 1.6 What it costs

- The decision needs the search of step 3 for types that are refused today. Its complexity is not known.
- Theorem R and canonicity have rows for the coherence rule that speak of the total cell or of equal values. For them a coherence can be replaced by its translation, a composite of coherences of today's rule, by the cell t ≡ t\*. The rows are in §5.
- (OP-inv) of sheet §11 extends in the same way: a coherence is invertible if every generator in its cell is sent to an invertible cell.
- The total cell stays on the sheet, for (arrow), (tensor) and pseudo cells. Only its part in SC goes.

## 2. One contraction rule

### 2.1 Why the earlier refusal does not settle it

`one-contraction-rule.md` refused (con) for two reasons.
1. *It gives up coherences over whole contexts.* Associativity becomes three nested inductions (§7 there, examples 1 to 3). This is right, and it is an objection to the report's version, which has the same form.
2. *Keeping both* "would have one rule more than it needs" (§7, end). **This compares the mixed system with the pure (con) system, and not with the sheet.** Against the sheet the mixed system has fewer rules: three in place of six.

Also, "path induction would be primitive; now it is derived" is weaker than it sounds. The general form of (coh′) with one cell in C is path induction, with p required to be written as an instance of a pattern. A longer C adds no strength (`contraction-without-display.md` §7, read). So the sheet has path induction as a primitive already, in its longest form.

### 2.2 The mixed system

```
(coh)      Θ ⊢ct Θ₀,   A a type of cells of variables and coherences,   A[κ] satisfies the side condition over Θ₀,   Γ ⊢ σ : Θ
                                                                         ⟹    coh_{Θ,A}[σ] : A[σ]
(con)      Γ ⊢ E ▷ δ,    C a type of cells over Γ, E,    p : C[δ],    e : E        ⟹    con_{E,C}(p)[e] : C[e]
(con-β)    the same C and p                                                        ⟹    con_{E,C}(p)[δ] ≡ p

Γ ⊢ E ▷ δ :
(≡)        (y : B,  c : u ≡ y)   or   (y : B,  c : y ≡ u)                    ▷  (u, refl_u)
(lift)     (h : υ → τ)   or   (h : τ → υ),   and the forms for (arrow) and residuals     ▷  [τ]
(mor)      (B : ⋆ …,  τ : Δ[B],  h : σ → τ)                                  ▷  (A, σ, 1_σ)       here the sources of C are over Γ, and its target is covariant in B
```
- **Examples 1 to 3 of the old note stay one coherence each,** since (coh) is over ⊢ct.
- **Example 4 is one step:** a given d : P(u) ≡ Q(u) is moved along c by con_{(y,c), P(y) ≡ Q(y)}(d). Today it needs Θ, A₀, ρ and C.
- **What goes:** the set C with its orders, ρ, the comparison A[κ] = A₀[ρ], and the formers coh_{Δ,A;C;Θ,A₀,ρ}, cohβ, unitβ and natβ in favour of con and conβ.
- **What stays:** ⊢ct, which is computed from Θ, and the condition of (nat), now at the one case that has free carriers.

### 2.3 It has the same strength as the sheet

- (nat), (unit) and their β are (con) at (mor) and (lift), literally (`reviews/one-contraction-rule-check-2026-12-23.md`, read).
- The general (coh′) is an iterated (con) that starts from coh_{Θ,A₀}[ρ], and (coh-β) is the composite of the (con-β) (§1 of that review, read).
- (con) at (≡) follows from today's (coh′) and (coh-β) (§2 of that review, read).
- **The open point K-1 of the review does not arise.** It is about a (coh) whose type may contain con(p). Here the type of a (coh) contains variables and coherences only, as today. K-1 itself names this as the exact alternative.
- *Later entries.* The old rule had entries Φ after E. They are left out here, and the statement with later entries follows from (con) (check, W-5). *Corrected 2026-12-28, from the Rocq proof (`rocq/Core/LaterEntries.v`, `ContractLater.v`):* step 2 of §4 of the old note uses entries that are moved back and forth, and its step 1 took them from the old (coh′). They come from (con) alone. Move φ along the pair (q : y ≡ u, with a cell that joins q to refl), and show by (con) that moving along the inverse pair undoes it. So E is always last when (con) is used.
  - *The value* is not (con-β) itself. Moving an entry at the point gives back the entry only up to ≡. So one gets a cell p[κ] ≡ d, built by moving the later entries.
  - *Scope in Rocq:* the pair is c : a ≡ y with y the variable, and the types of the later entries are in the last gap. Whether the argument goes through for later entries in other gaps, which the old (coh′) allowed, is not checked (row S149).
- *Why (con) should be a rule.* Its first case is the sheet's own derived (ind). The set C, ρ and the comparison with a pattern are there only so that (ind) can be derived (check, W-6).

The two false closures of `one-contraction-rule.md` §3 are excluded: E is one step, and nothing stands after it.

### 2.4 Against the report's version

The report also wants coherences over several cells to be sequences of inductions, and (coh) to accept any operation-free induction term. The first is reason 1 of §2.1. The second is K-1: sound and decidable, but canonicity and Theorem R would have to be redone, and nothing we want needs it. The mixed system has the savings that count without either.

## 3. (prod) at no factors and at two

```
(prod)     Inv( μ(X, x : ( ▸ X)) → ⊤ )                  A, B : ⋆   ⟹   Inv( μ(X, m : (A, B ▸ X), m has mix(A|B)) → A × B )
```
- *One factor* is formal, and *three or more* follow from two (`what-could-still-go.md` §3a, proof 1; read, holds).
- *Neither of the two* follows from the other rules: the models 𝒢 and 𝒬 there.
- *Nothing uses a longer list as a primitive.* A search of `notes/` and `spec/` finds P(A₁, …, Aₙ) only in the statement of the rule and in proofs that cover it. No program or Rocq table has it yet beyond no factors, so nothing has to be rewritten.
- *Why the sheet still has every n:* "because it is one statement". The audit asked for the change, and `reviews/kernel-summary-whole-reading-2026-12-23.md` R-2 left the choice open. By standard 14 a rule should not contain instances that are derived. The two lines are also shorter: the cuts, the order in which the cases are read, and two sentences on which n are assumed all go.

## 4. Together, and the text for the sheet

(coh) over ⊢ct with (coh!) as its condition, and (con), do not disturb each other. Counted as the sheet counts, ten assumptions become nine: (coh-β), (nat) and (nat-β) go, and (con) and (con-β) come. Also (unit) and (unit-β) leave the assumptions about first and last structures.

**§2, in place of the two cases of SC and of τ_Δ in the decision device:**

> **SC**(Δ, t →_A u) holds if 𝔉(Δ) has exactly one cell from ⟦t⟧ to ⟦u⟧, and SC(Δ, t ≡_A u) if ⟦t⟧ = ⟦u⟧. This cell is the value of the coherence. A cell from ⟦t⟧ to ⟦u⟧ is a set of generators of the next dimension whose boundary is ⟦u⟧ − ⟦t⟧ in the top dimension. For example, there is exactly one if ⟦t⟧ = ⟦u⟧, and exactly one from the source to the target of the total cell τ_Δ. *In words:* a type has a coherence if the free structure has one cell of it.

**§4, in place of the paragraphs "Contraction", "Pattern", (coh′), (coh-β) and their bullet:**

> **Θ ⊢ct Θ₀**, by κ : Θ₀ → Θ. For an entry c : u ≡_B y or c : y ≡_B u, with y a variable that u does not mention, remove y and c, and put u for y and refl_u for c. If both ends are variables, the one declared later is removed. Do this with a cell of the highest dimension that is left, until no entry of type ≡ is left. If this ends in a pasting context Θ₀, in some order, then Θ ⊢ct Θ₀. The choices do not change Θ₀ or κ.
> ```
> (coh)     Θ ⊢ct Θ₀ by κ,   Θ and A operation-free,   A a type of cells,   SC(Θ₀, A[κ]),   Γ ⊢ σ : Θ     ⟹   coh_{Θ,A}[σ] : A[σ]
> (con)     Γ ⊢ E ▷ δ,   C a type of cells over Γ, E,   p : C[δ],   e : E                                  ⟹   con_{E,C}(p)[e] : C[e]
> (con-β)   the same C and p                                                                              ⟹   con_{E,C}(p)[δ] ≡ p
>
> Γ ⊢ E ▷ δ:    (y : B, c : u ≡ y)  or  (y : B, c : y ≡ u)   ▷   (u, refl_u)          and the cases (lift) and (mor) of §6
> ```
> (con) says: *to give a cell over something contractible, give it at the point.*

**§6, in place of (unit), (unit-β), (nat), (nat-β):**

> ```
> (lift)    (h : υ → τ) if Δ is first,   (h : τ → υ) if Δ is last      ▷   [τ]           τ : Δ[B] over Γ
> (mor)     (B : ⋆ for each carrier,  τ : Δ[B],  h : σ → τ)            ▷   (A, σ, 1_σ)    σ : Δ[A] over Γ.  Condition on C: its sources are over Γ and its target is covariant in B
> ```
> con at (lift) is written p⦃h⦄, and at (mor) p⟨h⟩.

The paragraphs of §6 that explain the two rules, the condition on C and the cases for (arrow) and residuals stay, with (con) for the names.

**Length.** The texts that go have 660 words and the new ones 382, symbols counted as words.

**Places on the sheet that name the term of (coh′)**, reread for the check's W-6:
- *§4, last bullets: (coh′) may stand in a signature and mention a sort, and (nat) carries it along a morphism.* With (con) it is one more former that binds E, like p⟨h⟩ now. Its naturality is (con) itself: at e = δ the type of the naturality cell is that of p, moved along (con-β).
- *§6, types of morphisms:* they use p⟨h⟩ and (nat-β). Both keep their notation.
- *§11, (ind) and comp:* these are now (con) and (con-β) at the first case, with later entries by §2.3.
- *§1, the syntax; the list of assumptions; the table of what is implemented:* names only.
- Nothing states a rule that depends on what C, ρ or A₀ were.

## 5. Theorem R and canonicity

*Added 2026-12-28, read (same review, Update 2). Theorem R needs no new package, and Lemma P_𝒞 needs one new step.*

**(con) at (lift) and (mor)** is (unit) and (nat), so the rows of `contraction-unit-metatheory.md` and `contraction-nat-metatheory.md` (both read) apply as they stand.

**(con) at (≡).** The rows are those of the general (coh′), with the given p in place of the value of the pattern. By Proposition 3 of `canonicity-one-coherence-rule.md` the general (coh′) with (coh-β) is the plain form with ind and comp, and these two are (con) and (con-β) here.
- *Soundness.* The space of pairs (y, c : u ≡ y) is a based path space, so it is contractible. A family over it has a section with the value p at (u, refl_u).
- *Theorem R.* The package is P10 (`theorem-r-proof.md` §4.1, "the general form"), with one based path space in place of an iterated one. *Data:* u, p, (y, c) and the ends of C. *Solutions:* a path from (u, refl_u) to (y, c), and an element of C with an identification with the transport of p along it. This space is contractible at every shape. For (con-β), take the constant path and p.
- *Canonicity.* Steps 1 to 3 of the row of (coh) in `canonicity-one-coherence-rule.md` §3. Step 2, "the pattern has a value", becomes "p has a value", which is the hypothesis of the induction. (con-β) is used where (coh-β) was.

**(coh) with (coh!).**
- *Theorem R.* The package is P1 with the complex of Δ (§4.1 there). It adds h to E_A ≃ Δ₀, with an identification with the cell that the side condition gives. The proof that E_A → R_A is a trivial cofibration uses that this is a cell of the free object on Δ₀. It does not use that the cell is total or that it uses every variable. (coh!) gives such a cell.
- *Canonicity.* Step 4 of the row uses Lemma 4 there: t is joined to a term t̂ of the plain rule with the same value and support.
  - The term t̂ is t\* of Proposition 1, with its ends moved along the joins of the boundary.
  - The join t ≡ t̂ is one coherence, since the values are equal. The support is no longer needed for it. This is as well, because a term of the new system may mention variables that its value does not use.
  - The value of t is then that of t̂, moved along the join.
- *The algorithm* (`canonicity-algorithm.md` §2.3) evaluates a coherence as its total composite. For a coherence whose cell is not total, evaluate t\* and compose with the join.

### 5.1 Lemma P_𝒞

The lemma joins every term T of the fragment 𝒞 to a normal cell, by a square ⟦T⟧ that is defined by recursion on T (`syn-pair-algebraic-gluing.md` §§10.2, 10.13 and 10.14; for the present rules `canonicity-new-kernel-assembled.md` §§4 and 14). These are the clauses and arguments that mention a coherence.

**(coh) with (coh!).** Let T = coh_{Δ,A}[σ] be a coherence that is not literally a term of today's system. There are two kinds (G-1 of the review):
  - *(a)* today's rule refuses (Δ, A\*). Then v : A\* is the term of Proposition 1, step 4.
  - *(b)* today's rule accepts (Δ, A\*), but A ≠ A\*, because the ends of A contain such coherences themselves. Then v := coh_{Δ,A\*}.

  In both kinds v is a term over Δ built with today's rule only. The new clause applies to exactly these coherences, and the present clause to the others. So the two never apply to the same term.
- *Clause 2 (a coherence).* Add one step in front of it, of the kind of clause 4: e : T ≡ v[σ], where the ends of v are moved to those of A by cells that are defined already (G-2 of the review): the squares ⟦t⟧ and ⟦t\*⟧ of an end t of A and its translation, joined at their normal cells by (NF-coh). No new coherence t ≡ t\* is used for this, because it would be of kind (b) and would need the clause again. With the ends in place, e is one coherence, since the values are equal. Then ⟦T⟧ is e followed by the square of v in the environment ⟦σ⟧.
- *Termination.* v is not a subterm of T, so this needs a word. v has no refused coherence in it, and the recursion for such terms is the present one, which is complete. So first define the square for terms of today's rule. Then define it for all terms by recursion on T, which calls the first one at v and at the translations t\* of the ends of A, and itself only at σ and at the ends. The measure is (stage, size of T).
- *Boundary and substitution (L1).* The ends of e are chosen at the given squares of the ends, so ∂⟦T⟧ = ⟦∂T⟧ literally. v depends only on the head (Δ, A), which is closed, so the clause commutes with substitution literally.
- *Clause 5 (a map applied to a coherence).* The order of evaluation normalizes arguments first. So a map meets v[σ] and not T, and its present clause applies.
- *Critical pairs.* e fires only at the new heads, and no other clause fires there. The one overlap is a map applied to T, with e inside. Its filler is the action of the map on e, the first kind of the list. The run of the clash script stands, since the heads that it knows are unchanged.
- *Clause 6 (a step cell as an atom of another term).* e has equal values at its ends, and ⟦T⟧ contains it by definition. This is case (i).
- *Equal values are joined (NF-coh).* This is relative coherence (RC) over strong Steiner contexts. It is about normal cells, and N(T) = N(v[σ]) is a composite built with today's rule. So RC is used as it stands.

**(con) at (≡).** Let T = con_{E,C}(p)[e] with e = (t, d) and d : u ≡ t.
- *The square* is that of §4 there, in two pieces. The leg is a cell T ≡ p, moved along d at the ends. It is itself an instance of (con), with (con-β) as its value at the point. The second piece is ⟦p⟧. It was the square of the pattern, and that piece needed Θ, A₀ and ρ.
- *Termination.* The calls are on p, on t, d and u, and on the ends of C. All are displayed. The leg is a step and is not evaluated.
- *Boundary.* The leg is chosen relative to the legs of the ends of C. The type of p is C[u, refl_u] literally. This is what A[κ] = A₀[ρ] was used for.
- *Substitution.* p lives over Γ and is not closed. So (con)[γ] is con(p[γ]), and ⟦p[γ]⟧ = ⟦p⟧(⟦γ⟧) is L1 at the subterm p. The same was needed for ρ.

**(con) at (lift) and (mor)** has the clauses of (nat) and (unit) in §14 there, under new names.

*Result:* one new step, e, and no new kind of filler. [argued, read]

## 6. What a change costs in Rocq and in the native checker

*Counted 2026-12-28 on main, from the files and not by trying the change. The work has begun since then. Its state is on ledger rows S149, S86 and S94.*

*The two changes are independent, and (con) is much the cheaper one.*

### 6.1 (con)

**(lift) and (mor) cost names only.** The rows `s_unit`, `s_nat` and their β in `Core/Structures.v`, and `infer_sg` with `nat_condition` in `checker/src/sig.rs`, have the form of (con) already.

**(≡) in Rocq.** The general (coh′) is `via_name` in `Core/Contract.v`. It is named in 21 files, and 14 build its index.
- *p is an argument.* The row is over Γ, p : C[δ], y, c, with the index (Γ, y, c; C). Every p over Γ is an instance by substitution, so no law about p is needed. (nat) and (unit) are encoded in the same way.
- *No condition on the gaps of C* is left, since it came from the pattern.
- *Induction hides it.* 88 files mention the induction files, `ContractInduction.v`, `ContractLater.v` and `ContractPair.v`. If their theorems keep their statements, with (con) in the proofs, the users of these theorems do not change.
- *What goes:* the computation of the contraction and of the pattern for induction (`contraction_ind` in `ContractInduction.v`, `pattern_good`, a part of `ContractShapes.v`).
- *What has to be redone:* the new row's laws, that is, naturality under definitions (`ContractNatural.v`), renaming (`RenameCoherenceRows.v`), decidability (`RuleDecidable.v` and the files `*Decidable.v` that build on it) and the duality (`ContractDualImages.v`); the clause for `via` in `SurfaceClauses.v` and `SurfaceFaithful.v`; and the instances that contract in one step what (con) does in several (`FormerAlongEqv.v`, `ExchangedEnds.v`, `MiddleGapsDual.v`).

**(≡) in the native checker.** The form `via [c, …] p(ρ)` with its `_beta`, in `parse.rs`, `elab.rs`, `syntax.rs` and `cohinv.rs`. 3 of the 81 vignettes use it, on 14 lines.

### 6.2 (coh!)

**What does not depend on the two cases in Rocq.** `coh_rows_with` takes the test on (Γ₀, A₀) as a parameter. So these hold for any test: substitution, types of types and uniqueness of types; that a contraction is typed and does not depend on the order (`ContractTyped.v`, `ContractOrderFree.v`, `ContractComplete.v`, `KernelContraction.v`); naturality under definitions; and decidability.

**What does.**

| Proof | Files | Why |
|---|---|---|
| the value of a term | `GraySupport.v`, `StrictInterpret.v`, `StrictSoundness.v` | the value of a coherence is ∅ or the total chain. It becomes the one cell, which has to be found |
| duality D | `ContractDualSide.v`, `ContractDualRow.v`, `ContractDualPlanarCases.v`, `ContractDualWord.v` (1,454 lines), `DualCoh.v`, `GrayDual*.v` | they go through the cases |
| renaming of names | `RenamePlanar.v`, `RenameGlobular.v` (1,159 lines) | the same |
| order of Γ₀ | `PlanarOrderFree.v` (527 lines) | the same |
| that a given shape is accepted: units, composites, refl, whiskerings (S141) | `ContractShapes.v`, `SortedComposites.v`, `Side.v`, `Whisker*.v` and the examples | they only show that a case holds |

The last row moves with one lemma, *what a case accepts, the new test accepts* (§1.1). It needs that the empty chain and the total chain are alone, that is, that a chain without boundary is empty. "Move the formalization to Rocq" reports it proved for the tensor of the homs of a pasting context (`OneCell.v`, not on main yet), and with it that the new test accepts what the old cases accept, with the same values.

**S141** (does the planar rule accept every whiskering by planar substitution?) becomes neither easier nor pointless. The coherences there are of the operation case, and to show that the total cell is the value is still the way to show that there is exactly one cell. What is proved there stays in use through the lemma.

**In the native checker** the value of a coherence and the test are in `gray.rs`. About 175 of its 478 lines go. In their place come the chains, the linear system and the search of §1.5.

### 6.3 Order

1. (con) in the native checker, with the 3 vignettes.
2. (con) in Rocq as a new row beside `via_name`; then the proofs of the induction theorems; then the direct uses; then `via_name` goes. The table is sound at every step.
3. (coh!) in the native checker, with the old test run beside it on all vignettes.
4. In Rocq, the lemma of §6.2 first, on its own. Then the value of a term, then renaming and order, then the duality.

Steps 1 and 2 make sense without 3 and 4. For (coh!) the sheet gets shorter and the Rocq side gets longer.

## 7. What is left

1. The checker (S94) and Rocq (S86), in the order of §6.3. (con) comes first.
2. The converse of §1.5, for speed only.

The owner of each is on ledger row S149.
