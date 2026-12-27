# The researchers' smallest type theory, compared with our kernel

*2026-12-23, ledger S112. By "Ask researchers for the smallest kernel". The answer is `conjectures/answered/smallest-uniform-type-theory-answer-2026-12-23.md`, the question is `…-prompt-2026-12-23.md` beside it. Its mathematics is checked in `reviews/smallest-type-theory-answer-math-check-2026-12-23.md` ("the check" below). Our side is `spec/kernel-summary.md`. **Updated the same day** to the sheet after PR 3488, with one descent rule, (tensor), and (nat) by contraction. Argument level. §§3.1 and 3.2 contain new mathematics that nobody has read.*

## 0. Outcome

1. **It is not a smaller kernel.** By the count of §1 it makes about 37 separate assumptions and ours makes 12. It says itself that it doesn't claim minimality.
2. **⋆ is a universe in it** (§2). The type of all small spaces can be written down, with a univalence rule. So the design as a whole is excluded by "no universes", the rule at the time (a universe has been a research goal since 2026-12-23 (S139)), although it meets the wording of the prompt.
3. **Canonicity is false for its rules as written.** I found this independently of the check, by the same example. The repair is our (nat-β).
4. **One proof step shortens our own proofs now.** Full faithfulness tested on objects follows from (cells) and gluing over groupoids. Our proof used directed gluing, both variances and, for commas, the lax square (§3.1).
5. **One idea looked as if it could replace both gluing rules, and it can't** (§3.2): take the object of the fibres of given families as the rule. It needs no universe, but it does not determine families over a directed cell without a further assumption, and (img) would stay as well. Working on it gave something else: **(universal) at ≡ follows from the rule for last structures** (`universality-from-last-structures.md`, read). Another thread then showed the same at → (`descent-is-effectivity.md`, read), so (universal) is no assumption at all, and neither is the sign of (effective).
6. The other two candidates give nothing smaller (§§3.3, 3.4). Several of our rules turn up again in the answer, found independently (§4).

**The first reading of the answer** (dependent types of small spaces beside rules for Cat_ω, no claim of minimality, canonicity resting on two unproved hypotheses) **is right, with one correction.** The two hypotheses are not just unproved: they can't both hold. Of the 24 rows in its table of deletion arguments, 13 are marked "estimate".

## 1. Role by role

*How I count.* One assumption is one thing that could be dropped or fail by itself. Several universal properties in one table count separately. A rule with two cases for one reason counts once, and I say so. The counts are a judgment. The gap between 37 and 12 does not depend on the borderline cases. The assumptions of our kernel are listed at the top of `spec/kernel-summary.md`. There are eleven now: (tensor), counted in this table, has since become a theorem.

| Role | The answer | n | Our kernel | n |
|---|---|---|---|---|
| Hypotheses at arbitrary points | small and large types; Id with J; Σ; Π with function extensionality | 3 | contexts and substitution only. "For every object" is a family over a core | 0 |
| ℕ and other inductive data | recursion for 0, 1, + and ℕ (one scheme); its use with values in large types, so in ⋆ | 2 | in the rule for first structures | – |
| Composition and coherence | planar string diagrams; shapes given by matrices, with [P ⊗ Q] ≃ [P] ⊗ [Q]; attaching a cell to a shape | 3 | (coh′) and (coh-β); (tensor), which is [P ⊗ Q] ≃ [P] ⊗ [Q] for pasting contexts | 3 |
| Invertibility | univalence for ⋆; completeness in an object | 2 | (eqv), at objects and at cells | 1 |
| Universal properties | ⊤, pullback, pushout, three function objects, sums over a space | 7 | first structures; last structures | 2 |
| Families over a space | the fibre of a sum; the sum of the fibres | 2 | in descent at ≡ | – |
| Truncations and k-cores | Tⁿ; Kᵏ; and that the right globe cotensor of an n-category is an n-category | 3 | instances of first and last structures; the third is derived | 0 |
| ⊗ against × | inverting the mixed cells, with the family b_rs of maps D(r+s) → D(r) ⊗ D(s); the converse | 2 | (prod) | 1 |
| Cells detect equivalences | constant probes S ≃ M(D(r), iS); detection | 2 | (cells) | 1 |
| Directed families and gluing | Fam with restriction and evaluation; Fam over a space; Edge; the action on homs with its laws; full image in C; full image of a list of fibres | 6 | (effective), read at → and ≡; (img) | 2 |
| Kan extension of families | existence; the value on a representable | 2 | derived | 0 |
| Homs of an arrow object | the square rule R, with its pasting laws | 1 | not on the sheet as a rule. Its derivation is being looked at (the check, §8) | 0 |
| Reversal | Aᵒ on objects, maps and globes | 1 | none: descent for the other variance is derived, and so are opposites of categories | 0 |
| Naturality of open terms | N | 1 | (nat); (nat-β), in the form of (coh′) and (coh-β) | 2 |
| **Sum** | | **37** | | **12** |

**What our own table hides**, by the same standard:
- A signature has two classes of expressions, covariant and linear, and `grpd_k` is allowed on the carrier of a last structure as an exception. These are conditions of one rule, but they are clauses.
- (effective) is two statements, one for each type of gluing cell. Neither follows from the other.
- (lift) and (unit) have two extra cases for multimaps: a disk ⟦Dᵏ⟧ beside other inputs, and the residuals A\C and C/A on a list. The first gives the inputs ⟦Dᵏ⟧ their meaning, and one could count it as an assumption of its own. Then we have 13.
- (prod) assumes the cases n = 0 and n = 2, and (tensor) the cases (D¹, Dʲ).
- Every use of a directed family rests on the telescope Fib(X), seven entries with a law. The answer has no such telescope. Its families are a judgment, and it never needs a comma to be a fibration.
- (unit) contracts a generic morphism between a structure and the universal one to the lift (`morphisms-by-contraction.md` §9). Before, it promised a cell between two morphisms, whose type was not written (S117).

**What changed on our side since the first count** (13, the same day).
- (universal) left: it is a theorem at both types. Descent at the second variance left too, so the eight statements of descent are now two.
- The clause for arrows into a limit was replaced by (tensor). That is one assumption for another, but the new one has the form of (prod), (img) and (cells): *a map that one can write down is invertible.* The answer's row [P ⊗ Q] ≃ [P] ⊗ [Q] has the same form.
- (nat) no longer needs a program that computes the type of a morphism. The count stays at two. The two rules now read like (coh′) and (coh-β): *give the term at an identity.* The answer treats J and N as unrelated rules, so here we are the more uniform side.

**Where the answer breaks the conditions of the question.**
- It keeps auxiliary rows. The row on globe cotensors is there for the lemma on n-categories only ("Keep just this row for finite globes").
- Universal properties, truncations and small types are lists of cases. It says that arbitrary user signatures are not covered. So a monoid freely generated with laws, or a localisation, is built by hand each time.
- W28 and W40, and most of W27, are assumed (rows K and F).
- N speaks only of points of X. Ours covers maps S(X) → T(X) and cells.

**Canonicity.** Let S be a point x and a path 1_X = 1_X. On the circle, with f = 1, N gives a loop at the base point. No rule says which loop, and two readings differ by the generator. So a closed term of ⊤ ⊔ ⊤ is undecided (the check, §5). This is the counterexample that led us to (nat-β). It supports having (nat-β) on our sheet, for which `wanted-results.md` §3.2 found no row.

## 2. Is ⋆ as a large type a universe in disguise?

**Yes.** Put

    𝒰 := Σ(C : ⋆) K₀(C),        El(C, k) := O(C).

- *It is a type of the theory.* Σ is allowed over any type, and K₀(C) is a small type.
- *Every small type has a code:* iS is in ⋆, has K₀, and O(iS) ≃ S.
- *A family of small types over S is a term* S → 𝒰, since Π(s : S) ⋆ is a type.
- *It is univalent,* by the first row of E.

So 𝒰 is a univalent universe of all small spaces, closed under the formers for small types. It is not an object of ⋆. But in type theory the first universe isn't an element of itself either. The sentence in the answer that it is "never a term denoting the collection of such types" is true only because the theory calls 𝒰 a large type.

In the same way F : Fam(A) is a term that ranges over functors A → Cat_ω. Our §0.2 excludes a rule that "reflects a class of judgments into a term ranging over them, including ⋆ itself".

**Which part makes it one?** Not paths between objects: our kernel has A ≡ B for objects too, with induction and (eqv). It is that ⋆ is a *type*, so there are terms S → ⋆ and sums over ⋆.

**Recursion into ⋆ is a second question.** As a rule "from A : ⋆ and X : ⋆ ⊢ G(X) : ⋆ get E → ℕ with its fibres" it needs no type ⋆. That is (REC-core) of `universe-cost.md` §2.2, and it is not a universe. But the answer allows any G, also G(X) = the functions X → Bool. That gives ℶ_ω and fails in a model of our kernel (`full-subobjects.md` §6). W26 asks for covariant steps only, and we derive those. So by standard 14 the recursion is a stronger assumption with no wanted result behind it.

## 3. What could make our kernel smaller

| Idea | Universe-free? | No list of cases? | No definitional equality? | Verdict |
|---|---|---|---|---|
| An equivalence tested on objects and on homs between objects, from (cells) (§3.1) | yes | yes | yes | **use it now:** a shorter proof, no new rule |
| The object of the fibres as the rule, gluing derived (§3.2) | **yes,** stated for given families over groupoids. In the answer it goes through Fam and S → ⋆ | yes | yes | **no** (the directed case, §3.2). It led to a proof of (universal) at ≡ |
| Descent for maps by putting both diagrams in one image (§3.2) | yes, once the image exists | yes | yes | right, for pseudo maps. Part of the previous row |
| First and last structures from sequences (§3.3) | **no** as written: it iterates objects and arrows in ⋆ | no | yes | not a replacement |
| Naturality read off spans (§3.4) | yes | yes | yes | it is our proof of soundness, not a smaller rule |
| Adjoints from universal arrows without fibrations (W8) | yes: a full image over Core(B) and the square rule R | yes | yes | may give a shorter proof of that row. With "Check the strict inner interchange proof" |
| Reversal as an operation on objects | yes | yes | yes | larger: six clauses in place of a sign |
| Truncations and k-cores as rows | yes | no | yes | larger: ours are instances |

### 3.1 Full faithfulness tested on objects, without directed gluing [read]

*Read (`reviews/full-faithfulness-on-objects-check-2026-12-23.md`): it holds. The argument for step 2 is written out there. It uses (prod). The same method gives Theorem 1 of `wanted-rows-derivations.md` too, `equivalences-without-directed-descent.md` §2.*

The answer derives W5 by applying detection to homs over pairs of *objects*. The same argument works for us.

> **Proposition.** Let f : P → B be such that [I, P] → P² ×_{B²} [I, B] is an equivalence over Core(P)². Let s : Core(B) → P with f s ≡ ι. Then f is an equivalence. The proof uses (cells) and descent at ≡ over groupoids. It uses no descent at →, no second variance, no fibration over a directed base and no lax square.

*Proof.*
1. *Objects.* The hypothesis gives Hom_P(x, y) ≃ Hom_B(f x, f y) over Core(P)², compatibly with composition. So f reflects invertible arrows, and by (eqv) Core(f) is monic. It has the section s, so it is an equivalence.
2. *Cells of positive dimension.* Let W be a groupoid with q : W → ℕ. The disks over successors are cylinders with collapsed ends. So a cell of X over W of dimension q + 1 is a map (D ×_ℕ W) ⊗ I → X that is constant at each end over W. The ends are maps W → X, so they factor through Core(X). By currying it is a map D ×_ℕ W → [I, X] over (x, y) : W → Core(X)².
3. By hypothesis, such maps for P over (x, y) are the same as those for B over (f x, f y). By step 1 pairs (x, y) for P are the same as pairs for B. So f is an equivalence on cells of positive dimension.
4. ℕ ≃ ⊤ ⊔ ℕ, and W splits accordingly. This is descent at ≡ over groupoids. So Cell(f) is an equivalence, and (cells) applies. ∎

> **Corollary.** If the first hypothesis holds alone, f is fully faithful.

*Proof.* By step 1 Core(P) → Core(B) is monic. Let M → B be its full image. By (FULL-uni) f factors through P → M. By (img) this map hits every object. Homs of M are those of B, so the Proposition applies to it, and P ≃ M. ∎

**What it changes.** This is Corollary 2 of `wanted-rows-derivations.md` §2, whose proof went through its Theorem 1: descent at →, and both variances. `wanted-results.md` §3.2 names "everything that tests full faithfulness on objects" as a reason for the second variance. That reason falls if the proof here holds. Which rows become free has to be gone through one by one, since some use directed descent elsewhere. *To check first:* step 2, that the disks over successors, pulled back to W, are the collapsed cylinder on D ×_ℕ W.

### 3.2 The object of the fibres as a rule

In the answer one row does the work of descent: for a small list of fibres there is an object B that contains them, with all functors between them as arrows. A family over a colimit then is a map into B, and gluing it is the universal property of the colimit. We go the other way. `directed-classifier.md` derives B from descent.

**The rule without ⋆.** Take the point as one more fibre. Then the family over B is the comma from that point, and Fib is not needed to state the rule:

```
(fibres)   K, K′ groupoids,   p : E → K,   p′ : E′ → K′   any maps
           ⟹   B : ⋆,   ∗ : ⊤ → B,   j : K → B,   j′ : K′ → B,
               e : (∗ ↓ j) ≅ E over K,    e′ : (∗ ↓ j′) ≅ E′ over K′,
               Inv of the action by composition
                    Hom_B(j̄ k, j̄ l)  →  Fun( Hom_B(∗, j̄ k), Hom_B(∗, j̄ l) )      for j̄ each of j, j′
```
In words: *given objects can be made the objects of one ω-category, with functors as arrows.*

- *Sound.* B is the full subcategory of Cat_ω on ⊤ and the fibres. In our kernel it is a theorem (`directed-classifier.md`, applied with ⊤ added to the family).
- *Not a universe.* K and E are given first. The rule quantifies over no objects and mentions no type of objects.
- *Two families and not one,* since E ⊔ E′ → K ⊔ K′ has the right fibres only if coproducts are disjoint, which is one of the results wanted. Two are enough for any finite number: repeat the rule with Core(B).
- *Fun over a groupoid* is a last structure that we have.

**What I can get from it** [sketches]:
1. *0 ≠ 1, coproducts of two points are disjoint.* Take the fibres ∅ and ⊤. The map ⊤ ⊔ ⊤ → B that takes the points to them separates them.
2. *ΩS¹ ≃ ℤ.* Take the fibre ℤ. The shift is an invertible arrow of B, so by (eqv) a cell of type ≡. Recursion gives S¹ → B, and the comma from ∗ is the cover. The inverse map is a section, over the groupoid S¹, of the family of functions from the cover to the paths, given by recursion on S¹.
3. *Gluing of families that are given as maps into B,* and of the pseudo maps between them: Hom in [S, B] is the pullback of the homs in [B₁, B] and [B₂, B] over [A, B], since – × I preserves the pushout S. This is "both diagrams in one image".

**The directed case decides it, against the rule.** The question is whether a fibration E → X over a directed X, with fibres among the given ones, comes from a map X → B.
1. *What works.* Let Cl be the universal object of triples (x in X, y in B, E_x ≃ the fibre at y). By §3.1 it is enough that Cl → X is fully faithful on objects. For *arrows* of X this asks that a fibration over W ⊗ I, W a groupoid, is determined by its ends E₀, E₁ and its transport t. That can be shown without descent. The fibration is the last X over W × I with a map a : X₀ → E₀, a map b : X → E₁ over W and t ∘ a ≡ b on X₀, where X₀ is the part of X over 0. This is a limit and not a gluing, and it can be compared with E by §3.1 [sketch].
2. *Where it stops.* For the *2-cells* of X the base is a suspension ΣY with Y directed. One needs

   > **(susp)** a fibration over ΣY with fibres F and F′ is a map Y → Fun(F, F′).

   The limit of step 1 is wrong here. Along an arrow u of Y the transport of the ends commutes with t only up to a directed cell, and that limit has the arrows u_!(t e) → y where E has t(u_! e) → y. The colimit form, with E₀ ⊗ I, is right, and that it is E is (universal) at →.
3. So (fibres) would need (susp) beside it, which is a case of (universal) at →. I have no derivation of (susp) from (fibres), and no model that separates them. In the answer this never shows, since there a family *is* a map into B by the rule: row F assumes the classification for every base, and row K assumes it for representables.

**Verdict.** The rule is worth having only if both descent rules and (img) go. (img) stays, since (fibres) says nothing about the objects of a full image in a given L. And of descent, (universal) at → would stay at least in the case (susp). So I recommend against it. It remains a theorem of our kernel (`directed-classifier.md`), where it is useful.

**What came out of it.** Descent was at that time stated as (universal) and (effective). The answer computes maps out of a glued family by putting functions into one object over the base. Done with our last structures, this proves (universal) at ≡: `universality-from-last-structures.md`. So the sheet can drop that case.

**"One operation for a list of objects of C and for a list of fibres."** In the answer this is one name for two rules. Membership is tested differently, and full faithfulness is a separate clause for each target. For us the first is Img, which exists already as a first structure, with (img). The second is (fibres). They have the same sentence, "the full image has the given objects and all arrows", but one speaks of arrows of C and the other of functors, which are not the arrows of any object. So they stay two.

### 3.3 First and last structures from sequences

The answer has no rule for signatures. It builds ℕ-like objects as colimits of a sequence X₀ → X₁ → …, and streams as limits.
- *It does not remove a rule.* It replaces first and last structures by seven universal properties, two truncation rows and recursion into ⋆.
- *It covers polynomial functors only.* Signatures with laws are not reached: truncations and full images are primitive there for this reason.
- *It uses recursion into ⋆,* on pairs of stages with an arrow between them. In our kernel the stages are a sort over ℕ, in Lemma S of `descent-and-what-it-gives.md` §3.1, which needs no such recursion.

So it does not survive without recursion into ⋆ in the form given. The part that survives we have.

### 3.4 Naturality read off spans

The answer proves N sound by reading a term at the span X ← X → Y of a morphism. That is the idea of our Theorem R. N itself is still a rule. A rule "every term has a value at every span" would say the same as (nat) with more syntax. I see no saving. What the answer adds is confirmation, for a theory with function types over spaces and full images of families: the check went through its proof and it holds.

## 4. What was found twice

The question described none of our rules beyond coherence. These came back anyway:

| Ours | In the answer |
|---|---|
| (cells), with all disks as one family over ℕ | the same detection rule, with the disks by recursion |
| (prod): × is ⊗ with its mixed cells inverted | its marked comparison |
| two one-sided inverses, so that inverse data are a property | its bi(f) |
| naturality of open terms as a rule of its own | N |
| ⟦Δ ⊗ Θ⟧ ≃ ⟦Δ⟧ ⊗ ⟦Θ⟧ has to be assumed: now our rule (tensor), in the same form | it assumes this too, for all its finite shapes |

The last row bears on S113. The answer had a free choice of rules and still needed this as an input. That is no proof that it can't be derived from descent at →, which the answer doesn't have. It speaks for having the statement about shapes as the rule, which is what the sheet does now.

## 5. Follow-ups (ledger S115)

| | Item | Owner |
|---|---|---|
| (a) | A reading of §3.1, step 2 first. Then go through the rows of `wanted-results.md` that cite Corollary 2 and update what they need | reading: "Check the strict inner interchange proof", which has W8 and the square rule in hand; rows: "Verify the repaired inner interchange proof" |
| (b) | *Closed.* `universality-from-last-structures.md` is read, and (universal) has left the sheet | – |

*Closed:* (fibres) as a rule (§3.2, against). With it goes the question whether a wanted result uses (DESC-maps) at lax cells, which mattered only for that rule.

No follow-up goes to the researchers. The two defects of the answer, the missing law at the identity and the missing laws of b_rs, belong to rules that we would not take over.
