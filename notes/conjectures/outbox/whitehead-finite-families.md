# Finite families and the two implications

*Proof companion to Whitehead by coinduction on maps. Design analysis at the level of the mathematical rules.*

## 1. Claim and conventions

Let K be the rules of the kernel summary at revision `73cf93a121ca1c960794939881c92aab37a982d0` with assumption 10 left as the variable in this comparison. Use the following notation.

- `A p = p/I` for the right residual by the free arrow I, so a W-point of Z/I is a map W ⊗ I → Z.
- `D p : E → E ×_B E` for the diagonal of p : E → B. Pullbacks use invertible comparison cells. In particular D does not use a lax comma.
- `q ≼ p` for a square from q to p with a cell of type ≡ and Inv of the comparison to the pullback. This is data. We never require the object of possible squares to be a proposition.
- `Cover(g)` for a groupoid map g if its relative (−1)-truncation projects invertibly to its target. Write η for a truncation unit. A cover is surjective on components internally.
- `C_k(Z)` for the groupoid of maps Q_k → Z, with Q₀ = 1 and Qₖ₊₁ = Qₖ ⊗ I. Cube(Z) is the total groupoid over ℕ. Its construction uses the first family Q with a point in degree zero and a multimap (Q,I) → Q over successor, then the core of the last structure of q : W → ℕ and Q ×_ℕ W → Z.

The following are equivalent over K as derivation principles.

1. **Detection.** From Cover(Core(p)), A p ≼ p and D p ≼ p infer Inv(p).
2. **Cube detection and Whitehead.** From Inv(Cube(f)) infer Inv(f). For a map h of groupoids, from isomorphisms on π₀ and on all positive πₙ at every basepoint infer Inv(h).

The quantifiers in (2) are internal. In positive degrees the comparison of families is over X × ℕ for h : X → Y, using degree n+1 at (x,n) and basepoint h(x) on the target. All isomorphisms refer to the actual induced maps. An inverse of a bijective induced homomorphism preserves multiplication by cancellation. We can therefore work with the underlying sets. All maps of groupoids and every argument about their points below are in arbitrary groupoid parameters. A local choice means elimination of a relative propositional truncation into a proposition.

**Inputs from K.** We use first and last structures, their uniqueness up to ≡, finite limits, the residual, Core, and the groupoid fragment of descent. In particular coproducts over sets split by disjoint cases, ℕ and finite words are sets, and images and set truncations of groupoids are stable under change of groupoid parameter. For the latter, the right adjoint to pullback preserves limits and hence truncated maps by their finite diagonal tests. Apply the adjunction to the universal property of truncation. For groupoids one can take the core of the dependent product. We use
```text
    (ηx ≡ ηx′) in π₀ X   ≃   ‖x ≡ x′‖₋₁ .
```
This is effectiveness of the quotient by mere identification, from descent at ≡. It needs no classifier of directed families. These are the finite results on images, effective quotients and families of the ordinary mathematics chapter. In particular the proof does not start by using full faithfulness plus essential surjectivity for directed objects, which itself depends on cube detection.

## 2. The diagonal calculation

Call the homotopy group hypothesis in (2) H(h). For a pointed groupoid Z write Ω⁰ Z = Z and Ωⁿ⁺¹ Z = Ω(Ωⁿ Z), based at the constant loop after the first step.

**Lemma.** H(h) implies Cover(h) and H(D h).

The cover follows from surjectivity of π₀ h. To spell out the passage to fibres, at y take a preimage class of ηy. The claim that there merely exists a pair (x, h(x) ≡ y) is a proposition. Thus we may represent the class locally and use the displayed path formula.

For any g : U → V injective on components and surjective on π₁ at each point, π₀(D g) is an isomorphism. Projection to the first factor is a left inverse. For surjectivity take (u,v,t) with t : g(u) ≡ g(v). Injectivity gives a path r : u ≡ v locally. The loop t followed by the inverse of g(r) at g(u) has a preimage class. Locally choose a representing loop l and a path from g(l) to that loop, using the path formula again. Then l followed by r maps to t up to identification. This is precisely a path in the pullback from D g(u) to (u,v,t). All choices were inside a mere existence proof. In particular equality of the two endpoints alone would have missed the prescribed t.

Apply the calculation first to h, then to g = Ωⁿ(h,x) in every positive degree. Pointed loops preserve pullbacks, with the target of D h pointed at (x,x,refl). Thus
```text
    Ωⁿ(D h,x)  ≃  D(Ωⁿ(h,x)).
```
The hypotheses used on the right are injectivity in degree n and surjectivity in degree n+1. Every basepoint of the source of D h is an x of X. This proves the lemma.

**Uniformity in n.** Here is one finite construction to justify the use of a variable n. Use pointed spheres S over ℕ, with basepoint b at every grade, a second point at 0, a loop at b of the next grade for each element of S, and a cell making the loop indexed by b the identity. More precisely, for r : S → ℕ the last two entries are a cell from b ∘ suc ∘ r to itself of type ≡ over reflexivity, and a cell of type ≡ from its restriction along b to reflexivity, over the base. These are first entries. In pointed objects the step is reduced suspension, the pushout collapsing the basepoint arc of the suspension. Equivalently the step has one point, loops indexed by the preceding object, and a contraction of the distinguished loop. The initial algebra argument of §3 gives S₀ = the pointed two-element set and this step over successor. One may take the free groupoid fibrewise throughout, or simply use pointed maps to groupoids.

Pointed maps from Sₙ into (Z,z) form a groupoid by taking the core of the function object with the basepoint comparison. Its defining last entries have the extended source W ×_ℕ S and the basepoint restriction. Mapping out of the step gives pointed maps from Sₙ into ΩZ. This is also Ω of the pointed mapping groupoid, because pointed mapping out preserves limits. This last assertion follows directly by specifying a map into a pullback and its basepoint comparison on both legs with their compatibility. It holds over the whole index object. Thus the formula with D above is one comparison of families. Only π₀, a fixed truncation, is ever applied to them.

## 3. How to package the closure evidence

Given f : X → Y let L be finite words with empty word e and constructors a,d. There is one map p : E → B over L, with equivalences of arrows
```text
    p_e ≃ f           p_{a w} ≃ A(p_w)           p_{d w} ≃ D(p_w).
```
The equations include the maps, not just their source and target objects. The following construction explains why the assertion is legal without a universe.

Take two carriers E,B over L and an entry p : E → B over the grade. After this prefix give the three squares below. The bottom arrow of each square is p. The left and right columns are its two structure maps into E and B.

| Upper arrow | Into E | Into B | Grade |
|---|---|---|---|
| f | X → E | Y → B | e |
| p/I | E/I → E | B/I → B | a applied to the input grade |
| D p | E → E | E ×_B E → B | d applied to the input grade |

Each row has one commutation cell of type ≡ over the specified grade comparison. For example the last row has maps i,j and a cell p ∘ i ≡ j ∘ D p. Every operation ends in a carrier. The sources are fixed objects, carriers, residuals by the fixed I, and a pullback using the earlier p. The pullback is a last structure with the two legs to E and a cell between their composites to B. The carriers occur only in open target places of that inner signature. L/I ≃ L since L is a groupoid, so the grade of an arrow is its source grade. The grade cell of the pullback is supplied by p and the pullback cell. This verifies the first signature restriction, including its dependency on p.

For detail on unfolding, on arrows over L form F(u) as the coproduct of f at e, A u regraded along a, and D u regraded along d. A square with invertible comparison acts on the diagonal by applying its source map to both legs and conjugating the path by the comparison. It acts on A by the residual. Identities and composition follow from the pullback and residual universal properties. Maps F(u) → u in the arrow category over L consist exactly of the three rows. Morphisms of these algebras are the squares on the prefix preserving the rows and their comparison cells. Indeed, expanding a square on each summand gives the two map comparisons and the compatibility at the commutation cell, precisely the entries of a structure morphism. This uses only maps and ≡ between them.

Let t : F(p) → p be the resulting initial algebra. The morphism s : p → F(p) into (F(p),F(t)) has t ∘ s ≡ 1 by uniqueness. Its structure cell gives s ∘ t ≡ F(t) ∘ F(s) ≡ 1. Thus both carrier maps of t are equivalences over L. Splitting L ≃ 1 ⊔ L ⊔ L gives the displayed equations over the entire three summands. The diagonal uses an ordinary pullback of total objects because p is over L. For A, preservation of pullbacks and L/I ≃ L identify restriction to a grade with taking the residual there. More generally this holds over any groupoid of parameters mapping to L.

In particular the square from A p to p in the table is cartesian. Its comparison identifies A p with the restriction of p over the a summand, pulled back along the equivalence of its base with B/I. The same proof gives D p ≼ p and f ≼ p. An arbitrary square with no unfolding theorem would not suffice here.

**Induction convention.** A property of a family at a grade is used by forming its locus over the index set. For invertibility this is the last structure of two inverses with their respective cells after restriction to the grade. For a cover use the same construction on the image projection. For a groupoid use invertibility of the constant-arrow comparison. For H use the two set comparisons of §§1–2, taking dependent products for the parameters. All are properties. Given an initial case and constructor steps on the locus, recursion into it gives a section by uniqueness. This gives one proof over the entire set, including at a variable grade. In particular, a separate derivation at each numeral would not suffice.

## 4. From detection to the two theorems

**Whitehead.** Apply §3 to h satisfying H. The property at a grade is that the source and target are groupoids and H holds. It holds at e. At a it is unchanged, since constant arrows give Z ≃ Z/I for a groupoid Z, naturally. At d use closure of groupoids under pullbacks and §2. Thus at all grades Core(p_w) is a cover. Core commutes with restriction to a grade since it preserves pullbacks and fixes the groupoid L. The cover datum combines over L by stability of relative image. Explicitly the image projection over Core(B) has an inverse on the whole family by the section of the locus in §3. Detection gives Inv(p), hence Inv(h) by the empty-word square.

There is a shorter witness in this case. Use the same table with just e and d, indexed by ℕ. Its total objects are groupoids. Indeed an arrow of a total object projects to an identity up to identification in the set of grades, and the fibrewise groupoid data give the inverse there, uniformly. Hence A p ≼ p by the constant-arrow equivalences. The d row still gives D p ≼ p. This is also the witness on which detection fails in the parametrised spectra model.

**Cube detection.** Write C(g) for Inv(Cube(g)). The following identities concern whole families.
```text
    C_k(A g)  ≃  C_{k+1}(g)
    C_k(D g)  ≃  D(C_k(g))
    C₀(g)     ≃  Core(g)
```
For the first, curry the final input I of Qₖ ⊗ I. For the second, maps out of a fixed object preserve pullbacks and Core preserves them by its universal property on groupoids. Thus C(g) implies both C(A g) and C(D g). In the second case the diagonal of an equivalence is an equivalence.

Here is more detail on the parameters in this calculation. For a family Z → L use the core of the last structure with l : W → L, k : W → ℕ and a map W ×_ℕ Q → Z over l. This uses a fixed extension of W. It represents the desired families tested on groupoids W. Projection to L of a map to Z/I uses L/I ≃ L. For the shift calculation
```text
    (W ×_ℕ Q) ⊗ I  ≃  W ×_ℕ (suc* Q).
```
One way to check it is to split Q at the selected k in the groupoid parameters. Equality of natural numbers is decidable, so the equal and unequal parts are complementary summands. Tensoring on the right by I preserves the splitting. More explicitly start with (W × Q) ⊗ I ≃ W × (Q ⊗ I), by associativity and the groupoid factor on the left. Restrict both sides to the equal summand of the two grades, using ℕ/I ≃ ℕ. The step Q ⊗ I ≃ suc* Q is the initial algebra unfolding. This proves the identity for variable k without any density argument.

Take the word family for f. Use C(p_w) as the induction property, starting with C(f). At grade zero of the cubes this gives Inv(Core(p_w)) uniformly in w, hence Cover(Core(p)). Apply detection and restrict to e. This argument does not use Whitehead.

## 5. The reverse implication and soundness

Suppose now that cube detection and Whitehead hold, and p satisfies the three premises.

**Step 1.** Put g = Cube(p). It is a cover. At cube dimension zero this is the given cover. Applying Cₖ to the cartesian square A p ≼ p exhibits Cₖ₊₁(p) as a pullback of Cₖ(p). Covers of groupoids pull back, so induction on the cover locus gives the result over ℕ. Also D g ≼ g, by applying Cube to the second square. Indeed Cube takes pullbacks to pullbacks over ℕ, whose underlying squares are pullbacks, and the relative diagonal in the slice has the same underlying map.

**Step 2.** Any groupoid cover u with D u ≼ u induces an isomorphism on components. Surjectivity follows from the cover. For injectivity, a mere path between images can be lifted locally because D u is a cover. The goal is equality in a set, so local lifting suffices by the path formula of §1.

For a pointed u, the loop map Ωu is a base change of D u. The map from ΩV into U ×_V U sends t to (x,x,t) for u : U → V based at x. Its pullback of D u is exactly ΩU, by path induction. Consequently Ωu ≼ u. More generally if v ≼ u then D v ≼ D u by pullback pasting, and Ωv ≼ u at any chosen basepoint of v.

Apply this with u = g. Starting with the identity square, recursively build Ωⁿ(g,x) ≼ g. The recursion acts on actual squares, with the step just described. For clarity, over (x,n) the data of a square are maps of the two loop groupoids into the fixed source and target of g, a comparison and inverse data on the pullback comparison. These form a family by dependent function objects over groupoids and limits. The recursion starts at n = 0 and uses the loop family of §2. No existential assertion that a square can be found is iterated. Each such loop map and its diagonal are covers by base change. The component calculation therefore gives H(g), with a single datum over the degrees and the basepoints.

**Step 3.** Whitehead yields Inv(g), cube detection yields Inv(p). This proves the reverse implication.

**Reference model check.** There is also a direct semantic check. In categories with inductive equivalences, iterating the two cartesian squares makes every finite iterated diagonal of every space of cube maps surjective on components, including the zeroth diagonal. In each homotopy fibre this gives a point, paths between any two points, paths between paths, and so on. Thus every boundary of a finite ball in the fibre extends up to homotopy. In spaces this implies contractibility, for example by the cellular lifting criterion after fibrant replacement. The cube spaces therefore agree. Globes are retracts of Gray cubes and the Segal presentation detects equivalences on globes. This use of the properties of spaces justifies a rule in the model. It is separate from the internal proof in §4.

## 6. Checks at the kernel boundary

**Arity and substitution.** For each q : U → V in the two squares include entries a : U → E, b : V → B, θ : p ∘ a ≡ b ∘ q, and the two entries of Inv of the induced comparison. Use the given θ, including when its endpoints happen to agree. Independently include the two entries of Inv of the image projection defining the cover. All dependencies are on earlier entries. Substitution acts on the diagrams and comparison terms as written. Neither pullback recognition nor surjectivity is a new checker judgment. There are two operation symbols for the output, with the second mentioning the first. Uniqueness of Inv for a fixed p follows from the existing equivalence between identifications and invertible arrows. It is unnecessary to identify the input squares.

**Gluing.** In the usual comma gluing of semantic objects over closed syntax, use the componentwise core comparison for the inductive model, preservation of pullbacks and preservation of the lax cotensor by the free arrow by the closed-term functor G. These are precisely the comparisons needed for the two squares. For the cover there is a useful one-way argument. Let M be the glued relative image. To obtain a map from its semantic component to the semantic image J, form a glued competitor over the same base with syntactic part M_syn and semantic part J. The required structure map from J into G(M_syn) over the base exists because G preserves monomorphisms by the diagonal test. Pull that monomorphism back to the semantic base. It contains the semantic source by the glued unit, hence contains J by the image property. The comparison respects the unit and contraction by monicity. Initiality gives the desired map out of M. An inverse to the glued projection thus gives a section of J over the semantic base. This suffices for the semantic cover, without assuming G preserves images. Semantic detection and syntactic detection give the glued Inv by componentwise invertibility. This is a relative argument, conditional on the stated gluing comparisons.

**Evaluation.** A naive evaluator would use a section of Core(p) at a point of B. That operation is absent. Instead evaluate the supplied inverse of the image projection there. The image presentation has one point constructor from Core(E), and its other constructor is an identification over Core(B). For a closed value represented by that point constructor, its label gives a lift with an identification in the base. The resulting point agrees with the inverse value by cancellation with p. For a diagram one can first lift its cube using the iterated A squares and restrict to a globe by the retraction. The remaining evaluator obligation is to give a terminating clause on arbitrary closed cell values, with the comparison to prescribed faces and the decrease for calls into the evidence. The semantic proof alone does not establish this algorithmic claim.

**Failure tests.** A cover alone accepts two points over one. A and the cover still accept that example, while D would require a lift of the unequal pair. The inclusion of the discrete endpoints into I passes the cover and D, but the nonidentity arrow prevents the A square. Finally, using a chosen section in place of a cover would already fail the proposed proof at the passage from π₀ to local representatives. For instance the point over the connected circle is a cover and has no section. These tests distinguish the roles of the premises without treating finite tests as a proof at unbounded dimension.
