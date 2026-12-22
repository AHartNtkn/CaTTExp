# Check of the conservativity proof for the restricted relation ≈ᵣ (`conservativity-reduction.md` §§5′–5‴, PR 1829)

*Thread "Check the strict inner interchange proof", 2026-12-22, at the coordinator's request. Read as one proof from Theorem R to the conclusion of §5‴. By hand, argument level. Nothing was run. Lemmas T, U and CR are taken as given, since "Review the conservativity reduction proof" tests them by brute force. The findings below do not depend on them. That review (`conservativity-reduction-5second-5third-fresh-reading-2026-12-22.md`) was merged while this one was being written. It confirms the lemmas and found V1, V2 and the comonad case of V3 independently (its F1, F2 and F5).*

## 0. Verdict

**The proof does not go through, and (GC\*) is still needed.** Conservativity of ≈ᵣ is **not refuted**: I found no bad identification.

| | Finding | Weight |
|---|---|---|
| **V1** | With (S), ≈ᵣ contains the case it was built to exclude: α ; β ≈ᵣ (α ▹ 1_f) ; (1_f ◃ β). On words, ≈ᵣ is the same relation as ≈ | **breaks the route**: Rice's open question on scalars is inside ≈ᵣ |
| **V2** | §5‴ Steps 2–3: a moving boundary variable can return to a value it had. Then "each x′ is new when it is added" fails, and J does not contract | the place where the proof uses (GC\*) without saying so |
| **V3** | There is in general no single pasting context Δ\* for a path with lifted steps. A comonad's δ ; (δ ▹ T) already has none | gap, with a likely repair (§4) |
| **V4** | With (ii-P), coherence atoms appear and disappear. So "atoms are never refined" and "a loop induces a bijection of occurrences" are false as stated | gap, probably repairable |

What can be saved: a smaller class of contexts, with 1-dimensional loops allowed, where the route has no scalar in it (§4). Monoids and monads with their unit cells are not in that class.

## 1. V1: the excluded case is in ≈ᵣ

Take f a 1-cell and α, β : 1_f → 1_f, as in §5′. Let Δ be the context of two 3-disks glued along a 2-disk, with word ᾱ ; β̄ and middle boundary z. Consider two substitutions into the ambient context:

| | ᾱ | β̄ | outer boundaries | z |
|---|---|---|---|---|
| τ | α | β | 1_f | 1_f |
| τ′ | α ▹ 1_f | 1_f ◃ β | 1_f ; 1_f | 1_f ; 1_f |

- Both are well typed, with literal equality of boundaries. The middle boundary of τ′ is t(α ▹ 1_f) = 1_f ; 1_f = s(1_f ◃ β).
- They agree pointwise up to ≈ᵣ. The step ā ▹ 1 ≈ ā is a (P)-instance over the context of one disk ā : g → h, with τ(g) = τ(h) = 1_f. The step for β is the mirror image. And 1_f ; 1_f ≈ᵣ 1_f is a (P)-instance over one disk.

So (S), as stated, gives **α ; β ≈ᵣ (α ▹ 1_f) ; (1_f ◃ β)**. §5′ says that this "would need one boundary variable of Δ with two values". It does not. z has the *same* two values from both sides. What differs is the *reason*: α moves z by the right unitor and β moves it by the left unitor. (S) asks only for the relation, so it does not see this.

**It is general.** Let u be a word and let u → u′ be any A, U or D₀ step at any position. The redex itself is a (P)-instance: three glued disks for A, a disk and an identity for U, a disk and two glued disks for D₀. Its boundary moves by ≈. Lemma N's Corollary then carries the step to the root through (S). In a system with conversion along ≈ᵣ, which is the purpose of the surface, all the terms on the way are typed. So on words, ≈ᵣ = ≈. What the restriction removes is only congruence inside the arguments of a coherence and the instances of (ii) that are not over a pasting context.

**Consequences.**
- §5′'s list of what the user loses is wrong in item 2. The scalar steps are not lost.
- The claim of §5′ and §5″, "without the general (GC\*)", is not supported. For words over a context with scalars, the comparisons of ≈ᵣ are those of ≈, and their contractibility is the open question.

**Can the definition be repaired so that the case is excluded?** One can ask in (S) for a *cylinder on Δ*, with one comparison for each variable, the same on shared boundaries. Then the case is excluded for the moment. But conversion brings it back. With 1_f ; 1_f ≈ᵣ 1_f, the term x := 1_f ◃ β has type 1_f → 1_f, and x ≈ᵣ β. So α ; β and α ; x are both typed, with z fixed. Either congruence relates them, and the case is back, or α ; x is not convertible to α ; β although x is convertible to β. The second is not a relation a user can work with, and it is not closed under substitution for a variable x. In detail: surface terms carry no conversion annotations. So the raw term A ; B, with A := α ▹ 1_f and B := 1_f ◃ β, has two typings. One has z ↦ 1_f ; 1_f. The other has z ↦ 1_f, with A converted along ρ and B along λ. In the second typing A and α are parallel, B and β are parallel, z does not move, and one cylinder map on Δ relates them. This applies also to the repair that the fresh reading proposes in its §6, (S) on comparisons. That repair is right for the relation on terms typed literally, and it makes §5″'s contraction apply there. It has to be checked against the conversion rule before it is adopted. So I do not see a restriction of the *relation* that avoids scalars. The restriction has to be on the contexts.

## 2. V2: where (GC\*) enters

In the example, the translation has to compose the comparison of α, whose end at z is the right unitor ρ_{1_f}, with that of β, whose end at z is the left unitor λ_{1_f}. A filler ρ_{1_f} ≅ λ_{1_f} is needed. It exists, over the context of f alone. But it is not a cell over Δ, over Cyl(Δ) or over J.

§5‴ misses it as follows. Step 2 says that atoms and their boundary variables are never refined. Take z as a moving boundary variable, with α and β atoms on the two sides. Its value goes 1_f → 1_f ; 1_f → 1_f, by ρ⁻¹ and then λ. Step 3 adds a new variable z′ with an `inv` cylinder for each move. The third value of z is the first one, not a new variable. So the two cylinders form a loop at z, and nothing in J joins that loop to the identity. J has the homotopy type of a pasting context with a circle attached, and "each x′ is new when it is added" is false.

To close the loop one must know that comparisons between values *of boundary variables* are contractible, and then that the choice of filler does not matter for α and β, in every dimension. That is contractibility of comparisons glued along boundaries that are terms, i.e. (GC\*) at contexts with scalars. For a boundary value that is a word over a pasting context, the first level is fine: two comparisons 1_f ; 1_f → 1_f are joined. It is the assembly over α and β in all dimensions that is not proved.

**Other places where the same input is used:**
- *Head atoms.* A head h[σ] whose arguments go around a loop is the same situation. There the note does have the needed step: C is joined to the identity in 𝒮, and (C4) carries it to h̃[C]. But this uses contractibility of 𝒮 for the arguments, so V1 applies to them.
- *Conversion (U3).* A type containing 1_f ; 1_f can be converted by ρ or by λ. Every later term of that type carries the difference.
- *Computed shapes (C).* Lemma N and the Corollary show that the comparisons *exist*. The joins are referred back to §5″, so they need the same input.

## 3. V3 and V4

**V3.** §5‴ Step 3 puts all (P)-steps on one refinement Δ\*. A step that was lifted by Lemma N is not a presentation of the whole word, so Lemma U does not apply to it. Example: δ : T → T ; T for an endo-1-cell T, and the word δ ; (δ ▹ T). The leaf δ exposes its target as one variable. The source of δ ▹ T, cut at its leaves, is a composite of two variables. So by Lemma T there is no presentation in which δ ▹ T is cut, and no pasting context sees a step inside it together with δ. Lifted steps inside the second factor are legitimate and common: coassociativity is a statement about such words. In general the leaves carry their own presentations, one inside the other, and the glued context is a computad with composite boundaries. It is not a Batanin tree. So the coherence rule does not apply to it, and one needs ELid there.

**V4.** (ii-P) replaces coh[τ] by an identity.
- Then a coherence atom becomes an identity node, which later U steps read and delete. So Step 2's "prefixes never enter atoms" does not say that an atom stays an atom along the path.
- §5″ item 5 says that a loop induces an order-preserving bijection of the top-dimensional occurrences. Let c : w → w be an endo-coherence, w̄[τ] → w̄[τ], for example the unary composite of an identity. The loop c ; c → 1 ; c → c → c ; 1 → c ; c deletes the first occurrence and creates a new one at the end. It does not induce a bijection.

For variables and heads of other formers, item 5 is right: A, U and D₀ keep their order. So ℓ is still not produced (§5).

## 4. What can be proved, and by which route

**A class without scalars.** Call a context *non-degenerate* if, after step (A), no variable of dimension ≥ 2 has a source or target, in any dimension ≥ 1, that is ≈ to an identity. Loops in dimension 1 are allowed. In such a context the only identities in a word are written ones, and no boundary of an atom moves to an identity.

*Route.* Replace Δ\* by the **positional context** Ω(w): one variable for each occurrence of an atom in w, with the boundaries that the word gives them, composite if necessary. In place of "Δ\* is a Batanin tree" use "Ω(w) is homwise strong Steiner", and Theorem HSS in place of the coherence rule. In a 2-dimensional word, Ω(w) is an unfolded planar string diagram. Its regions are distinct objects, ordered from left to right, because every atom has a non-empty source and target. So its endpoint graph is acyclic even when the ambient context has loops. With an identity as a boundary, the regions on the two sides of the atom become one, and the acyclicity is lost. This is where scalars come in.

This is a plan and not a proof. To do: the strong Steiner property in dimension ≥ 3, coherence atoms (V4), and moving boundaries inside Ω(w).

*What it covers.* Associativity-type algebra with endo-1-cells: semigroups, multiplications μ : T ; T → T, comultiplications, and distributive laws without units. *What it does not cover.* Anything with a cell to or from an identity: units η : 1 → T of monads, counits, adjunctions, and the unit laws of a monoid object, whose target is 1_M.

**The full surface** needs (GC\*) for words with scalars. That is condition 3 of `r222-full-kernel.md` §4.5 on pure terms, and Rice's question for a Gray kernel with D₀. r6 asks it.

## 5. Attempts to break conservativity

- *The self-braiding.* ℓ needs an exchange of two occurrences of α. A, U, D₀ and (S) keep their order, and (ii-P) applies only to coherences between words related by A, U and D₀. The interchange coherence is not one of them. So I could not produce ℓ, also with the scalar steps of V1.
- *Unit steps next to identities.* V1 gives α ; β ≈ᵣ (α ▹ 1) ; (1 ◃ β), and also ≈ᵣ (1 ◃ α) ; (β ▹ 1). An Eckmann–Hilton braiding would need the interchange (α ▹ 1) ; (1 ◃ β) ≈ᵣ (1 ◃ β) ; (α ▹ 1), which is not in the relation. Going around by the available steps gives loops made of ρ and λ at 1_f only, and all of them are cells over the context of f.
- *Moving types.* Let k have a type that contains 1_f ; 1_f, and convert it by ρ on one route and by λ on the other. The two transports of k differ by the filler ρ ≅ λ, so they are joined. The next level asks whether two such fillers agree. Over the context of f they do. I found no context where a variable detects a difference.
- *Models.* In a Gray groupoid all comparisons of ≈ are identities, so 3-types detect nothing. This is the same evidence as for (GC\*).

So the result is that conservativity is open, with the evidence as before. It is not that it fails.

## 6. The formers

Apart from the inputs above, I went through Theorem R's cases again with ≈ᵣ. The actions used by each former are the ones listed in §1 of the note, and the four additions of the first check (A–D) are now in its table. I found no further missing former. Every case ends at "the comparisons of the arguments are joined", so V1 and V2 apply to each of them as soon as an argument, a body or a type contains a scalar.

## 7. Owners

All with SID, ledger S66:
- correct §5′ (the excluded case, item 2 of the losses) and the conclusions of §5″ and §5‴;
- decide between the class of §4 as a provable floor and the full surface under (GC\*);
- V3 and V4 for the class of §4.

r6 stays the right question for the outside researchers. This check makes it more important, since no restriction of the relation avoids it.
