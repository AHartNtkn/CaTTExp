# Check of `what-could-still-go.md` §3a against the present rules

*2026-12-23, "Verify the repaired inner interchange proof", at the coordinator's request. Object: §3a as changed in PR 3637, against the eleven assumptions of the sheet, with (arrow), (unit) by contraction and the core written with X ⊗ I → X × I. By hand, argument level. I := ⟦D¹⟧. New here and unread: V-1 to V-4.*

## Verdict

**Nine of the eleven assumptions stand. For (nat) the evidence is gone: model M1 does not separate it any more, and I have no other model. (coh′) is what the other rules are written with, so no model is asked for.** The replacement of M4 by M5 is right. The model for (eqv) needs a more careful description than §3 gives (V-3).

| Assumption | Does it follow from the others? | By |
|---|---|---|
| (coh′) | not asked: identities and composites occur in the statement of every other rule | – |
| (coh-β) | no | V-2 |
| (eqv) | no | flagged ω-categories, **not complete in any dimension** (V-3) |
| first structures: (unit) | no | V-1, a corrected M1 |
| … (unit-β) | no, as the pair is stated | V-2 |
| … (arrow) at each j ≥ 1 | no | 𝒦ⱼ (`free-arrow-check-2026-12-23.md` §4). No model for j = 0 alone |
| last structures: (unit) | no | V-1 |
| **(nat)** | **not known** | M1 fails (V-1) |
| (nat-β) | no, at types C that are not the type of an entry of a morphism. At the others it is part of the definition of 1_σ | V-2 |
| (prod), n = 0 | no, from the rules that can be stated before it | 𝒢 |
| (prod), n = 2 | no | 𝒬 |
| (img) | no | ω-categories in which idempotents split |
| (cells) | no | 𝒩 |
| (effective) at ≡ | no | M3 |
| (effective) at → | no | M5 |

(form) and (lift) have no model here. No other rule produces an object with a given operation, as §3 says.

## V-1. M1 refutes (unit), and says nothing about (nat)

M1 reads the first structure of (X, z, s) as U = ℕ ⊔ ℕ, and [σ] as the fold, except that [υ] is the identity. That exception was there for the old (unit), [υ] ≡ 1. The present (unit) speaks of every morphism υ → τ, and gives [τ]_X ≡ h_X. In M1 a morphism υ → τ is free on the second copy: it is given by any point of the target. So for a τ with two points (unit) fails. **M1 violates both (unit) and (nat), so it separates neither.**

*A better model for (unit).* Drop the exception: [σ] is the fold for every σ, also for υ.
- (nat) and (nat-β) hold: [σ] ; h ≡ [τ] for every morphism h : σ → τ, since both copies go to the iterates of z. So every term made with this reading is natural.
- (unit) fails at h := 1_υ, which is not the fold.
- Every other former is read as usual. The rules that mention ℕ are (cells) and its disks D. Over the second copy there is no generator over 0, and D has the boundaries ∂Dⁿ there. So [D, X] also contains the boundaries of cells, and Cell(f) invertible says more than before. (cells) holds.

*For a last structure:* take Δ := (W, a : W → A, l : a ≡ a) with its usual last structure L, and read it as L × A with [σ] := ([σ] as usual, a). It is natural in σ, and [υ] is not the identity if A has two points. No rule on the sheet mentions this signature.

So **uniqueness of maps out of a first structure comes from (unit)** now, and no longer from (nat).

**What is left for (nat).** The researcher's note `conjectures/answered/kernel-assumptions-2026-12-23.md` §5 says the same of M1, and claims no independence either.
- *It cannot be deleted from the present sheet,* because the type of a morphism at an entry uses p⟨h⟩, and (unit) speaks of morphisms. Without (nat) that type needs the old recursion on terms.
- *Where it might follow:* with that recursion, a lift is natural by (unit), and an opaque term is natural if its body is. What has to be written is the case of coherences, and that of terms through an object on which h does not act, such as X\X (`rules-from-wanted-results.md` §6.1). I expect that each single instance of (nat) can be derived, by recursion on the term, and that there is then no countermodel. **This is a guess, not a proof.** *Answered since in `naturality-independence.md` (unread):* yes for visible terms (a sketch), but with an unknown term there is a countermodel.
- *Why it stays in either case:* one rule replaces a recursion on terms, and it covers opaque terms, which have no visible body. That is the reason given in `wanted-results.md` §3.2. It is a reason of form and not of strength, and the text should say so.

## V-2. The three β rules, by one argument on terms

The proof of `canonicity-one-coherence-rule.md` §1 needs no model of its own. Change the reading of one former, at one index and its substitution instances, so that its type stays right. If no other rule mentions that former, derivations go to derivations, and a derivable β would give l ≡ refl for a variable loop l. That is false for the circle.

| Rule | The former whose reading is changed | New reading |
|---|---|---|
| (coh-β) | coh′ at (x, l : x ≡ x, y, c : x ≡ y), of type x ≡ y | l · c |
| (unit-β) | p⦃h⦄ at the closed type C := (x ≡ x), with x and ℓ : x ≡ x the point and the loop of the circle. C does not mention h | ℓ · p |
| (nat-β) | p⟨h⟩ at Δ := (X, x : ⊤ → X, l : x ≡ x) and C := (σ_x ; h_X ≡ τ_x) | p⟨h⟩ · l_τ |

The only thing to check is that no other rule mentions the former.
- (coh′) in its general case does not occur in a pattern, and (unit) occurs in no other rule.
- In the row (unit-β) the loop is the closed ℓ of the circle and not a variable of the context (U-1 of `independence-models-v1-v3-check-2026-12-23.md`): p⦃h⦄ displays C, τ, h and p, and with a loop from the context the new reading would not be determined. A derivable (unit-β) would give ℓ ≡ refl.
- ⟨h⟩ occurs in the types of morphisms, and (nat-β) in 1_σ. There C is (S⃗ ▸ T) at an operation, and S⃗(h) ; u[τ] → S⃗(h) ; v[τ], or the same with ≡, at a cell. At a source over Γ nothing is written for S⃗(h). So the C in the last row, whose left end is σ_x ; h_X, is never the type of an entry.

This is model M2 in its present form. *The objection* of the researcher's note, that M2 supplies no 1_σ, holds if every instance is changed. It does not hold for this one.

*Compare:* (unit) with (unit-β) follow from one path k(h) : [τ] ≡ h with no β (`kernel-assumptions-sections-1-2-check-2026-12-23.md` §1). There is no conflict. That is another former in place of p⦃h⦄, and the row above is about the pair as it is on the sheet.

## V-3. (eqv): the model has to be incomplete in every dimension

§3 names "ω-categories in which the space of objects is given separately". If this is done for objects only, **(img) fails with the new core**, as in M4:
- Let E have two objects in different components of the space of objects, joined by an arrow with an inverse, with complete homs. The squares of E ⊗ I are invertible 2-cells, so they are cells of type ≡, and E ⊗ I → E × I is invertible. So Core(E) = E.
- The two points G := {0, 1} are monic in E, and Img(G → E) = E. Its core is E and not G.

*In every dimension it works.* Let 𝒮 be the ω-categories with a given space of cells in each dimension, and no completeness (Segal objects over Θ; "flagged"). Cells of type ≡ are paths. *Inv(t) means "t is |c| for a cell c of type ≡",* as on the sheet (§4), so here: t is an identity up to a path. It doesn't mean that t has inverse data, and in 𝒮 the two differ. The argument for (prod) below uses this: with inverse data the mixed cells of P would give walking isomorphisms in place of points, and (prod) would fail.
- *The core is the space of objects.* The arrows of X ⊗ I from (x, 0) to (y, 1) are the pairs x → m → y, up to paths in m, and those of X × I are the arrows x → y. If the two agree, then for t : x → y the pairs (1, t) and (t, 1) are joined. So a path from x to y takes t to an identity. The same argument in the homs shows that every cell of X is an identity up to a path. Conversely, a space satisfies the condition.
- *(img) and (cells) hold:* a full image has the given components of the space of objects, and a map that is an equivalence on every space of cells is one.
- *(eqv) fails* at the arrow of E.
- *The rest in outline.* First and last structures exist as in any presentable biclosed setting. The Gray tensor exists without completeness: Campion, arXiv:2311.00205, Theorem 3.4 and Corollary 3.5, are about flagged (∞,ω)-categories, which have the Segal conditions and no completeness (Definition 1.10, Remark 1.11). It is the unique biclosed structure that agrees with the Gray tensor of the shapes in his site. Completeness is imposed afterwards (Corollary 3.15). And (arrow) says how ⟦D¹⟧ and ⊗ fit. For (effective), a family over a Segal object is given by its values on cells, so families glue over a pushout. The two steps that need an argument of their own are these.

*Pullback along a family N → P preserves colimits in 𝒮* (for the sources X.N, and × is the case P = ⊤). It is enough that N over a pasting shape θ → P is glued from N over the spine of θ.
- *Composition of arrows.* Over ⟦[2]⟧ the claim is that arrows n₀ → n₂ are the pairs n₀ → n₁ → n₂, modulo the arrows of the middle member N₁. Let N be cocartesian, with n₀ → t(n₀) the lift to the middle. Then the arrows from n₀ to N₁ are the arrows out of t(n₀) in N₁, so the pairs modulo N₁ are the arrows t(n₀) → n₂, and these are the arrows n₀ → n₂. The cartesian case is the mirror image.
- *Composition of higher cells.* For θ = Σθ′ the homs from N₀ to N₁ are a family over θ′, of the other variance. By induction on dimension it is glued from its parts over the spine of θ′. Homs of the glued object are computed from these, as a colimit of families with an action of N₀ and N₁, which is a colimit of the homs.

Completeness is not used: "modulo N₁" is a quotient by the arrows of N₁, and no arrow has to be a path.

*(prod) at n = 2.* P(A, B) and A × B preserve colimits in each variable, so take disks A = ΣA′, B = ΣB′ (a point is trivial). The homs of P and of the product agree except perhaps from (0, 0) to (1, 1). In ΣA′ ⊗ ΣB′ that hom is A′ × B′ and B′ × A′ (the two orders), joined by a cylinder A′ ⊗ I ⊗ B′ of mixed cells. In P all mixed cells are paths. So I is contracted, and the cylinder becomes P(A′, B′), which is A′ × B′ by induction. What is left is A′ × B′, the hom of the product. *This uses the known form of the hom of ΣA′ ⊗ ΣB′ for disks,* which are free on their cells, so completion plays no part.

So (eqv) is independent, argument level, and it does not rest on the sentence in §3.

## V-4. The other models, rule by rule in the new form

*(unit), (unit-β).* In each model below the morphisms between υ and τ form a contractible space, since first and last structures have their universal property there. So both hold for every C. *(nat)* is the action of a functor on 1_σ → h. *Fib by a cocartesian arrow* is written with two last structures and Inv. It is equivalent to the form by lifts (`fib-by-a-cocartesian-arrow-check-2026-12-23.md`, no use of (img), (cells) or descent), so nothing that was checked for fibrations changes.

| Model | (arrow) | The core, and (img), (cells) | (effective), with G_∼(h) a plain pushout |
|---|---|---|---|
| **M3**, gaunt | cylinders of gaunt objects | the set of objects, by (core-grpd), whose proof uses (eqv), (arrow) and (effective) at →. All hold here. (img), (cells) hold | at →, G_→(h) is gaunt, so it is the one of Cat_ω. At ≡ the clause on the ends fails |
| **M5**, spaces | ⟦D¹⟧ = ⊤, so c[0], c[1] are both c and c[i] is an identity. The triples (p, q, r) with r a path are the same as p. In the same way for j ≥ 1 | Core(Y) = Y. A monic G → L is a union of components, and so is its full image. Over 0 in ℕ, Cell(f) is f | at ≡ by descent for spaces. At →, D = E₀ and s₁ is the identity, so G_→(h) = E₁, and the first end map is h. Only that clause fails |
| **idempotents split** | the reflection is strong monoidal, and the cylinders are those of Cat_ω | the core of Cat_ω, by (core-grpd). (img) fails, (cells) holds | holds, as before |
| **𝒩**, marked cells | ⟦D¹⟧ has least marks, and a cell between maps is by definition a map out of B ⊗ ⟦D¹⟧ | the space of objects. Both K ⊗ I and K × I have least marks for a space K. (img) holds. (cells) fails at I → Iᵗ | holds. The marks of G are generated by the pieces, which is what the plain pushout has |
| **𝒬** | I is constant, so all is done in each degree | in each degree | in each degree. (prod) at n = 2 fails |
| **𝒢** | I sits in degree 0, so X ⊗ I is X_m ⊗ I in degree m | cannot be written before (prod) at n = 0 | in each degree. The projection A ⊗ I → A in it is [1, 1, 1] by (arrow), so it does not need (prod) at n = 0 |
| **𝒦ₙ** | fails at j = n only | I, ⊗, × and maps are those of Cat_ω for n ≥ 1, so the core is too | that of Cat_ω |

*𝒢.* The text of §3a is right. More can be said: with the core read as the last object all of whose arrows are cells of type ≡, (img) and (cells) hold in 𝒢 in each degree. So (prod) at n = 0 does not follow from them either, in the only form in which they can be said there.

*M4.* The correction is right. Core(Y) = Y in it, the two points in I are monic, and their full image is I. (cells) still holds, since Cell(f) over 0 in ℕ is f.

## Items

| Item | Owner |
|---|---|
| Rows and models in §3a, and the row (nat) in `wanted-results.md` §3.2 | done with this review |
| Whether each instance of (nat) is derivable when the types of morphisms are given by recursion. No rule waits on it | "Find what was smuggled into the kernel" |
| V-3: the two steps for 𝒮 | written there |
| A reading of V-1 to V-3 by another thread | to be named by the coordinator |
