# Three simplifications: a coherence that names its cell, one contraction rule, two products

*2026-12-28, "Consider three simplifications to the checker's rules". Anthony passed on an outside report on the sheet at commit 0fd2f0d with three proposals. This note tests each one. Argument level, **unread**. Nothing here is on the sheet: an independent attack comes first (§5).*

## 0. Answer

| Proposal | Is it right? | Is the sheet better with it? | Is the checker simpler? |
|---|---|---|---|
| **1.** A coherence carries a chain w | **Yes**, for contexts with one input (§1.2, §1.3). It accepts nothing false and inhabits no new type. w must be displayed, since it is not determined by the type (§1.1) | **Yes.** The two cases, the variable condition and τ_Δ become one sentence: *w is a cell of 𝔉(Δ) from ⟦t⟧ to ⟦u⟧*. Completeness becomes true by definition | Yes. About 175 of the 478 lines of `gray.rs` give way to about 50 |
| **2.** One induction rule | **Yes, in a form that the report does not have** (§2.2): keep (coh) over a whole contractible context, and let (con) replace the general form of (coh′), (nat) and (unit) | **Yes, in that form.** The earlier refusal compared it with the wrong thing (§2.1). As the report states it, no: everyday coherences become nested inductions | Yes: one rule and one β in place of three of each, and no set C |
| **3.** (prod) at no factors and at two | **Yes**, already proved and read | **Yes**, slightly. The sheet kept all n only "because it is one statement" | Yes: two fixed declarations. No list of cuts |

## 1. A coherence that names its cell

### 1.0 The rule

Let Δ be a pasting context and t, u parallel operation-free terms over it, with values in a hom ν(K) of 𝔉(Δ). Write ⟦t⟧ₙ for the top chain of ⟦t⟧.
```
Δ ⊢ps     Δ ⊢ t →_A u     Δ, t →_A u operation-free     w : ⟦t⟧ → ⟦u⟧ a cell of 𝔉(Δ)     Γ ⊢ σ : Δ
───────────────────────────────────────────────────────────────────────────────────────────────────────── (coh_w)
                      Γ ⊢ coh_{Δ, t →_A u, w}[σ] : (t →_A u)[σ]                         ⟦coh_{Δ,A,w}[σ]⟧ = 𝔉(σ)(w)
```
w is given by a finite set of generators of dimension n + 1 with ∂w = ⟦u⟧ₙ − ⟦t⟧ₙ. The empty set is the identity, and it needs ⟦t⟧ₙ = ⟦u⟧ₙ. For t ≡ u, w has to be empty. If t and u are objects, w is one generator of dimension 0 in the hom from t to u, that is a path of arrows.

*Why the boundary equation is enough.* A cell of ν(K) is a table of positive chains x₀^±, …, xₙ₊₁ with ∂xᵢ₊₁^± = xᵢ⁺ − xᵢ⁻. The lower rows of ⟦t⟧ and ⟦u⟧ agree because t and u have literally the same type. So the only thing left to give is the last row.

*Why a set and not a chain with coefficients.* Coefficients of a cell of a strong Steiner complex are 0 or 1 (known for supports, `lax-sc-completeness.md` (B); every witness in the probe of §1.5, which allowed 2, has them). So "nonnegative" needs no check: a set cannot be negative.

Today's rule is the case w = τ_Δ, and the case w = ∅ with every variable used.

### 1.1 w cannot be left out, and the kernel cannot compute it

**It is not unique.**
- *In plain CaTT.* Over the 2-disk (x, y, f, g : x → y, α : f → g), the type x → y has w = f and w = g.
- *Between cells.* Over three composable 2-cells α, β, γ, 𝔉 is the cube ⟦D¹⟧ ⊗ ⟦D¹⟧ ⊗ ⟦D¹⟧. From "first path" to "last path" there are two cells, the front three faces and the back three faces. They are different: the inside of the cube is a directed cell from one to the other.

So a rule that says "accepted if some w exists" would give one term two meanings. The alternative *the kernel computes w* fails at these types, unless it refuses them, and then it needs a condition that says when w is unique. Today's condition is one such: w has to use every generator.

*What this changes.* In CaTT a coherence is determined by Δ and A. Here it is determined by Δ, A and w. It differs from CaTT only where the free model really has two cells of one type.

### 1.2 It accepts nothing false

- *In the strict model* there is nothing to prove: w is a cell of 𝔉(Δ) from ⟦t⟧ to ⟦u⟧.
- *In 𝒦.* The free oriented (∞,ω)-category on a pasting context is 𝔉(Δ), with discrete spaces of cells (`lax-sc-completeness.md` §1). So each w names one cell there, up to a contractible choice, and σ carries it to 𝒦. This is the argument for today's rule (`pseudo-vs-gray.md`, Theorem 2). It never used that w is total.
- *Direction.* The reverse interchanger would need w = −(α ⊗ β), which is not a set of generators. The type f ; g → f′ ; g′, refused today, is accepted with two witnesses, the two orders of composing α and β. So there is still no composite that leaves the order open.
- *Loops.* A nonempty w with ∂w = 0 would be a cell t → t that is not the identity. There is none, since the complexes are loop-free.
- *Unused variables.* CaTT's variable condition does two jobs. It fixes the direction and excludes types without a cell. Here w does both. A coherence that does not use an entry of Δ is the one over the smaller context, applied to a part of σ.

### 1.3 It inhabits no new type

> **Proposition 1.** For contexts Δ with one input there is a translation t ↦ t\* from terms with (coh_w) to terms of today's rule. It keeps values, commutes with substitution, and is the identity on today's terms.

*Proof.* Recursion on the head. For (Δ, s → t, w) the terms s\* and t\* are parallel, and w is a cell from ⟦s\*⟧ = ⟦s⟧ to ⟦t\*⟧ = ⟦t⟧. Theorem 1 of `lax-sc-completeness.md` (fullness, read) gives a term v : s\* → t\* over Δ of today's system with ⟦v⟧ = w. If today's rule accepts the head, take v to be the head itself. Put (coh_{Δ,A,w}[σ])\* := v[σ\*]. A head is closed, so this commutes with substitution, and literal equalities of types are kept. For s ≡ t take the coherence over the variables that s\* uses; these are those that t\* uses, by Lemma 4.2 there. ∎

*Consequences.* Today's terms are literally among the new ones, and every type that the new rule inhabits is, after \*, inhabited today. So the system is consistent if today's is.

**Contexts with cells of type ≡.** w lives over the contracted context Δ₀ (sheet §4). Δ₀ and κ depend on Δ only, and the theorem that finds them does not look at the side condition (`contraction-without-display.md` §§2, 3). *Sketch, to be attacked:* for the translation one needs v over Δ and not over Δ₀. Take v₀ over Δ₀, substitute the variables that are left, and correct the boundary by coherences over Δ whose sides have equal value, one dimension after the other (KC, `lax-sc-completeness.md` §3.1, over ⊢ct in place of ⊢ps).

**Completeness is now immediate.** For a cell c : ⟦t⟧ → ⟦u⟧ of 𝔉(Δ) the term is coh_{Δ, t → u, c}. Today this is Theorem 1, with projections, sub-contexts and KC behind it. That is the main reason to prefer the rule: it says what coherences are for, *every cell of the free structure has a name*, and today's text says it by two special cases that turn out to be enough.

### 1.4 The rest of the sheet

- **Gaps and planar trees (§5).** For a type in gap g, w may use only generators whose entries of positive dimension belong to vertices with their shape in gap g. At the other vertices the entry is a 0-cell. Without this clause a product of a cell in one gap and a cell in another would be a generator, and such a pair has no composite. ∂ stays inside this part, so the equation makes sense there. For maps, (X⃗ ▸ Z), w is the subtree with these inputs and this output, with a 0-cell at each vertex. *Not covered by Proposition 1:* its use of Theorem 1 and Lemma 4.2 is for one input. Currying (`one-pasting-rule.md` §3) should carry it over.
- **(arrow) (§6).** "c[i] : ∂ᵢ(…) is an operation, which SC checks" becomes "c[i] is the coherence with w = {c ⊗ i}". This needs no total cell, so the special treatment that the report expects is one phrase.
- **(OP-inv) (§11)** becomes: coh_w is invertible if every generator in w is sent to an invertible cell. It then covers all coherences and not only the total ones.
- **Decidability.** Substitution of chains, one boundary, one comparison. No closure under faces is computed.

### 1.5 Tests

- **Is every w a composite of generators?** `tools/gray/chain_witness.py` builds 12 homs of 𝔉 up to dimension 4: disks, composable and whiskered cells, and tensors of two and three of them, the cube included. It finds all cells by the rule, with coefficients up to 2, and all composites of generators. The two sets are equal in all 12. No coefficient is 2, no nonempty w is closed, and the counts of §1.1 come out (the cube has one pair of parallel 1-cells with two witnesses, and its two end points have six).
- **Does it agree with today's checker?** `tools/gray/chain_side.patch` runs both conditions on every coherence that the vignettes ask about, 3,743 questions.

| Today | Number | With a witness |
|---|---|---|
| accepted as a coherence | 2,519 | all, w = ∅ |
| accepted as an operation | 1,096 | all, w = the total chain |
| refused | 10 | accepted with w = ∅: a variable is unused |
| refused | 21 | accepted with another w; for 3 of them there are two choices |
| refused | 92 | refused, by a search through all sets of generators |
| refused, a type of maps between objects | 5 | not searched |

- **Size of w.** In these files w has at most 3 generators. In general it can be large: with n homs that each have two composable 2-cells, the total chain has 2ⁿ generators and Δ has O(n) entries. For a fixed number n of homs it is polynomial, at most |Δ|ⁿ. Today's checker computes the same set, so time is no worse, but a term now stores it. A checker can share it, since it belongs to the head and substitution does not touch it.

### 1.6 What it costs

- A term displays one more thing, and a user who writes a type with two witnesses has to choose. The elaborator can try ∅ and the total chain first, which is today's behaviour.
- Theorem R and canonicity have rows for the coherence rule that speak of the total cell or of equal values. They have to be read again for a general w. Proposition 1 does not give canonicity by itself, because one also needs t ≡ t\*.
- In Rocq the side condition is a parameter of the table, but the index of a coherence gets the entry w, and "Δ and A determine the index" becomes "Δ, A and w".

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
- *Later entries.* The old rule had entries Φ after E. They are left out here. A cell of Φ is moved by the maps and cells that (con) gives over E alone, as in step 2 of §4 of the old note. **This direction is new and unread.**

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

## 4. Together

Proposals 1 and 2 meet in one place, (coh), and do not disturb each other: over Θ ⊢ct Θ₀ the coherence carries a cell w of 𝔉(Θ₀). The assumptions about cells would then read:
1. *every cell of a free diagram has a name* (coh);
2. *to give a cell over something contractible, give it at the point* (con), and there it is what was given (con-β);
3. (eqv).

Counted as the sheet counts, ten assumptions become nine: (coh-β), (nat) and (nat-β) go, and (con) and (con-β) come. Also (unit) and (unit-β) leave the assumptions about first and last structures. The replacement text for the sheet is not drafted yet, so its length is not measured.

## 5. What has to be attacked before anything goes on the sheet

1. Proposition 1, and above all its extension to contexts with cells of type ≡ and to planar trees (§§1.3, 1.4).
2. The gap clause of §1.4.
3. Canonicity and Theorem R for a general w (§1.6).
4. (con) without later entries (§2.3).
5. The mixed system as a whole: is there something that the general (coh′) gives and an iterated (con) does not?

The owner is on ledger row S147.
