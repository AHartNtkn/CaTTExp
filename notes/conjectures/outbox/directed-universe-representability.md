# Keeping the universal multimap through substitution

S139. Can [the Gray coefficient of §4](directed-universe-oriented.md#4-how-much-of-the-coefficient-object-has-to-be-given) come directly from [chapter 8](../../../spec/08-closed-structure.md)? There are two different coherence statements here.

* For any fixed finite diagram of formal substitutions we can construct the canonical comparison cells, with their higher compatibilities, **natural on the directed inputs**. This includes the pentagon and the triangle. The proof below needs neither density nor rigidity.
* A single internal functor on Δᵒᵖ requires a uniform construction with the dimension of the diagram variable. The fixed-diagram argument alone does not establish that. In particular, forgetting the universal maps before applying the chosen-arrows theorem loses exactly the information doing the work.

[Section 5](#5-a-weaker-sufficient-test-for-one-internal-diagram) reduces the internal problem to set-valued automorphism spaces, allowing nonidentity automorphisms. [Section 6](#6-the-direct-theorem-for-an-internal-multicategory) gives the direct proof from an internal multicategory and pinpoints the missing construction in that approach.

This note gives the argument at paper level. Use V and the completed size assumptions of the linked construction. The first calculation does not require a universe.

## 1. Where contractibility lives

Fix the ordered inputs A and write Multi(A,Z) for the space of multimaps with invertible comparisons. A representative is a pair (P,p) with p in Multi(A,P) such that

    Map(P,Z) → Multi(A,Z),    f ↦ f p

is invertible, also in an enclosing word. For binary nodes and empty nodes use the pair and unit rows of §8.3. For a leaf use the identity. Grafting representatives gives a representative by successively applying those rows in their actual slots, including the slots with nonempty words on both sides. This also proves the result for a subtree with no leaves. The order is never permuted.

For representatives (P,p) and (Q,q) the space

    C(p,q) = Σ(f : Map(P,Q)) Path(f p,q)

is contractible, being a fibre of that equivalence. Every f here is an equivalence by the same calculation in reverse and the unit comparisons. The path belongs to the datum. In particular, if two composites have paths to q, their comparison **with the prescribed boundary on p** is contractible. One can repeat the argument on paths of comparisons in C(p,q).

There is an important proviso about the notation f p. Given a formal composite of comparison maps, first supply its path on the universal generator. For two steps use

    (g f) p ≃ g (f p) ≃ g q ≃ r.

The first path is the planar composition comparison. For three steps one also needs the comparison between the two expansions of this expression. It is supplied by the corresponding planar coherence on the maps and their specified paths. Contractibility of C(p,r) applies *after* that expansion. It does not fill an arbitrarily specified sphere in Multi(A,R).

For a fixed pasted expression this is a use of [sheet §§2, 4–5](../../../spec/kernel-summary.md) as follows. Name each generating multimap by a variable at its node, with different input and output variables before substitution. For an input path with one end a fresh variable, use the path induction of §11, substituting its actual second end only afterwards. If both ends are already composites, do the whiskering in the mapping space with both ends initially free. This does not contract an equation between two fixed terms. Use planar coherence only for the remaining changes of grouping of the same tree. The two readings have the same grafted tree with all its variables. Substitute the actual representatives last. No coherence on a pattern containing a tensor former, and no contraction of a noninvertible comparison, is required. In particular a proof of compatibility of two *chosen* paths cannot simply declare those paths formal coherences.

## 2. Natural comparisons

The first calculation over the core does not yet prove a pentagon in a category of functors. Use independent directed bases S_i with groupoid homs and families E_i on them. Put S = ∏ S_i. For a fixed word let J_A be [the simultaneous free-family pushout](directed-universe-blocks.md#1-a-useful-presentation-of-theorem-t), with universal multimap h_A on the **totals**. Its fixed-arity formula makes sense for every finite list. At no inputs take the point family on the point. For one input use the given family and its identity, by the fibre comparison.

For a family W on S let R_A(W) be the space of multimaps from the E_i to W over the base tuple. Impose the transport tests of the pushout in each slot. Denote this subspace by R⁺_A(W). The tests are properties, including at inner gaps. The pushout calculation gives

    Map_pres/S(J_A,W) ≃ R⁺_A(W) ↪ R_A(W).

In particular restriction to h_A is monic. This is a statement about the entire space of preserving maps, so applies also to paths with edges prescribed. For naturality in the output, composition with a preserving map sends the tests to tests by its lift comparison. Equivalently use precomposition with h_A on maps of totals. In a finite diagram of such maps all its postcomposition comparisons are the ordinary ones for composition of maps over S.

For a tree t let P_t be the iterated family and p_t the grafted multimap of its total generators. Interpret all the maps over the base product by its projections. Comparisons lie over the corresponding product comparisons. One can compute these projections by deleting the other inputs with their unique maps to the point. Thus the underlying planar comparisons project to the specified base comparisons by substitution and the unit rows. In particular no arbitrary choice of a path in the base is part of a comparison.

**Claim.** The pair (P_t,p_t) represents R⁺_A. To see this first show p_t passes the tests. At a binary root with subtrees d,e the free extension on a marked slot in d is, by equation (1) of [the block calculation](directed-universe-blocks.md#2-comparing-a-block-with-a-single-input), equivalent on its marked cylinder to

    h_root ( (a_D T(p_d) r_i^d) , p_e ),

with D the family of d, a_D its transport, T free extension on its base and r_i^d the marked relation of the left word. The inner expression factors through deletion of the marked I by induction. For a slot in e use equation (2). A leaf uses transport composition and a nullary node contributes no test. The induced preserving map J_A → P_t is invertible on fibres by §1 applied to the fibre generators, hence invertible. This proves the claim. In particular each space

    C_S(t,u) = Σ(f : Map_pres/S(P_t,P_u)) Path_over_S(f p_t,p_u)

is contractible. Take S_i = V and the universal inputs. Classification, with the pullback comparison of [§3](directed-universe-blocks.md#3-passing-to-code-functors), now reads the underlying f as a natural equivalence of functors Vʳ → V. This is why the total generators are useful.

**Substitution check.** A comparison made on a shorter word and then applied to blocks carries its generator path with it. Pull the comparison back along the classifiers of the block families. The base-change maps of J carry the new generator to the old one applied to the maps of totals, by their defining extensions. Precompose the pulled-back generator path with the generators of the blocks. The result is the required path on the expanded word. For whiskering a comparison inside a larger tree apply the outer binary construction to its preserving map. Its comparison on the outer generator is the one obtained by applying that map in the corresponding slot, by the same extension calculation. Graft the inner path there. Iterating handles all contexts. These comparisons also work for inverses, since the equivalences with the generator paths have inverses with the reversed transported paths.

## 3. What this proves about coherence

For the pentagon write juxtaposition for a binary node. The two routes are

    ((AB)C)D → (AB)(CD) → A(B(CD)),
    ((AB)C)D → (A(BC))D → A((BC)D) → A(B(CD)).

At each edge take the representing comparison for the three indicated inputs, pulled back and whiskered as in §2. The two composites now have specified paths carrying the four-input generator to the same target generator. They are two points of C_S(((AB)C)D,A(B(CD))). Its contraction gives the pentagon between those actual composites over V⁴. Forgetting the generator paths gives the required cell of natural equivalences. For the triangle use the routes (A1)B → AB and (A1)B → A(1B) → AB with the nullary generator in the middle slot. The space used this time is over V². In particular deleting a unit does not use a permutation.

Here is the finite higher version. For any externally fixed system of bracketed words and substitutions, prescribe a boundary made of the preceding **marked** comparisons and their planar pastings. Expand the whiskerings on the total generators as in §2. The images of faces meeting on a lower face agree with its marked comparison, with the pasting identifications of §1. Thus at the next step one has a sphere in C_S(t,u). Fill there and project. For clarity, in dimension two in this mapping space the three edges must be paths of pairs (f,θ), so include the homotopies on θ. Pasting just the three paths of f's would not be this boundary. The same distinction holds at each further step. This construction is induction in the metatheory on a finite pasting, using one planar instance at a time. For several outputs do it on each consecutive block and take products after projection to those inputs. An empty output has terminal choice.

The proof establishes a scheme of comparisons with their specified markings. In particular it proves uniqueness relative to those markings. It makes no claim about the space of all monoidal structures with a given binary functor.

## 4. The obstruction to simply forgetting the markings

The tempting last step is to keep over an ordinal map only block functors equipped with their universal generators and use [Theorem A′](../../objects-from-homs.md#12-the-stages) in Δᵒᵖ × Cat. This does not fit its hypotheses.

Fix the source word and a representative (P,p). Even with P held fixed, the space of universal generators on P is equivalent to Aut(P), by f ↦ f p. The same argument for §2 identifies the space of possible generators on the fixed output family with its space of preserving self-equivalences. Indeed the restriction equivalence identifies them with precisely the maps exhibiting another representative, which are the equivalences by the two inverse comparisons. For the universal families this is the space of natural self-equivalences of the block functor. So the map forgetting the generator is monic there **exactly when** the old rigidity test holds. Taking the image removes the marking and leaves the whole component, with its loops.

Already for a single input over a point take the discrete two-point category as P. Both its identity and its transposition are universal unary generators. The space of representatives with variable output is contractible, and the fibre over this output has two points. This illustrates the failed inference. It is not a counterexample to rigidity on V.

A second tempting step is to take a functor of strings of formal terms for granted. A context in sheet §5 has an external finite input word. Recursion in the hierarchy supplies the folded tensor and hence spaces Map(T_r A,Z) for internal r. It does not turn the rule assigning a coherence to each external planar context into one term on the internal family of all simplices. Arity and simplex dimension are separate issues, since arbitrarily long chains can occur even among small ordinals.

## 5. A weaker sufficient test for one internal diagram

The monicity problem of §4 can be avoided. Here is an intermediate result that still applies when there are nonidentity automorphisms.

> **Proposition.** Suppose the space Aut(T_r) of natural self-equivalences is a **set**, uniformly over r. Then the representative comparisons of §§1–3 give the internal monoidal coefficient of V. There is no assumption on the number of elements of these sets.

The set condition is strictly weaker as a general criterion. For example consider the ordinary category of sets with an action of the group of order two and equivariant maps, with cartesian multimaps. Equivariant maps form sets, and the nonidentity group element acts as a natural self-equivalence of the identity functor, detected on the regular action. Thus already in arity one there is no rigidity. This example concerns the criterion, with no claim that V is such a category.

The proof has two parts. First produce comparison paths on the ordinary indexing category satisfying the two pseudofunctor laws. Then realize that data by an actual functor. The second part is needed because the target can have nontrivial spaces of arrows.

### Comparison paths at variable arity

Use the chosen binary functor and point of [the block construction](directed-universe-blocks.md). Use the ordinary natural associator and unitors with their generator paths from §2. Normalize a binary expression by the following reductions, where e is the nullary tensor.

    ((x y) z) → (x (y z)),       (e x) → x,       (x e) → x.

The weight is the lexicographic pair consisting of the total number of nodes and the sum over binary nodes of the number of leaves of the left subtree, counting e as one leaf. A rotation decreases the second number by the number of leaves of x. Unit reduction decreases the first number. Normal forms are the right comb on the surviving letters, or e on the empty word.

The comparison to normal form is independent up to a path of the reduction route. Here are the local checks for induction on the weight.

* Disjoint reductions commute by functoriality. A reduction in one of the variable subtrees of a rule commutes by naturality of the rule.
* An overlap of two rotations gives the pentagon. Overlaps with deletion at the inner pair of a rotation give ((e x) y) and ((x e) y). At the outside pair the overlap is ((x y) e). There is also the overlap at (e e). For each take both routes to the normal form of this fixed pattern, treating x,y as letters. The paths agree by §3, with the nullary generators inserted. The middle case is the triangle.

For two routes apply the indicated comparison to their first steps, reduce from the common result, and use induction at both smaller successors to compare the tails. One can choose a deterministic first step for the comparison itself. These are recursions on finite binary trees and natural numbers. The local cells are a fixed finite list of terms. Substitution of a variable-length subtree into a local cell means whiskering with its folded functor. Thus this use of induction does not index the planar coherence rule itself by the length. Reverse a reduction by inverting its comparison. The path to normal form then compares arbitrary zigzags with the same endpoints by cancellation.

For α : [m] → [n] take the m block functors b_α on n inputs in normal form. For consecutive arrows f,g of D = Δᵒᵖ compare b_g b_f to b_{gf} by normalizing the expressions for the retained intervals. Repetitions insert e, and unused portions are discarded before normalization. The identity comparison is the singleton case. For three arrows the two comparisons are routes on the same nested interval expressions, hence agree. This gives the two unit laws and the associative law, including the ordinary associator of functor composition. Products and reindexing of the lists here are operations on functors. The comparison can be tested on each output projection since the target is a product.

### An internal realization lemma

Let D be an ordinary category with a discrete object set and no nonidentity isomorphisms, here Δᵒᵖ. Let p : L → D be an (∞,1)-category over it, with **1-truncated mapping spaces**. Suppose given labels l_d over d, maps b_f : l_c → l_d over each f : c → d, and paths

    μ_{f,h} : b_f b_h ≃ b_{fh},           b_id ≃ id

satisfying the associative and unit equations with the ambient comparisons of L. The data are families over sets. Then p has a section up to equivalence realizing those data.

**Construction.** Over d take x in L over d and the following data on incoming arrows and pairs.

    u_a : l_c → x over a                      (a : c → d)
    θ_{a,h} : u_a b_h ≃ u_{ah}                (h : c′ → c)

Require u_id invertible. Impose the unit equation and the equality of the two pastings from u_a b_h b_k to u_{ahk}, using μ on one side. These are properties since paths in a mapping space of L are sets.

Form the category P of these data as follows. For j = 1,2 use the covariant family R_j → D of j composable incoming arrows. Transport by f postcomposes the last arrow a with f. The sources of the arrows in the string stay fixed. These are categories of elements of ordinary set-valued diagrams. For a test W → D with x : W → L over D, take u to be a natural transformation on W ×_D R₁ from the label of the initial source to the pullback of x, projecting to the tautological arrow. On W ×_D R₂ take a path θ between its two indicated composites. The factor b_h is a diagram there since h is unchanged on transport. Use cartesian function objects, their arrow objects and pullbacks for these data. The extensions by R_j are allowed by [extension along a family](../../extension-by-comma.md#2-it-gives-the-present-clause). Finally take the full locus on points for the invertibility and equations above. This specifies P with a functor to L. It uses no prior functoriality of f ↦ b_f on D.

**Arrow calculation.** For two such points (x,u,θ) over d and (y,v,φ) over e, an arrow over f : d → e consists of

    g : x → y over f,             γ_a : g u_a ≃ v_{fa},

with the equations comparing γ_{ah} after g θ_{a,h} to φ_{fa,h} after γ_a whiskered by b_h. In this formula and below insert the ambient associators. Indeed over a walking arrow the category of elements of R_j consists of its two discrete fibres and a single crossing from each source member to its transport. The natural transformation on R₁ supplies the indicated squares. A path of such transformations on R₂ with fixed ends supplies equality of the two square pastings. The latter is a proposition by 1-truncation. This computes the space with its paths by the same test with a groupoid parameter.

At a = id the space of (g,γ_id) is contractible by precomposition with the equivalence u_id. With these fixed, the equation for (id,a) forces γ_a to be the composite

    g u_a ≃ g u_id b_a ≃ v_f b_a ≃ v_{fa}.

The first step reverses θ_{id,a}, the second uses γ_id, and the last uses φ_{f,a}. At the identity it gives back γ_id by the unit equations. To check the other equations, expand γ_{ah} by this formula. Replace θ_{id,ah} using the triple equation at (id,a,h), and φ_{f,ah} by that at (f,a,h). The two occurrences of μ_{a,h} cancel by naturality of whiskering with γ_id. What remains is exactly γ_a whiskered by b_h followed by φ_{fa,h}. This calculation proves existence. Uniqueness follows because the γ_a range over sets and all their equations are properties. Thus the space over f is contractible.

The label (l_d,b,μ) gives a point over each d. Therefore P → D is an equivalence. Invert it and use P → L. At the displayed points the formula at id identifies the resulting arrow with b_f. For a composite the comparison is μ_{f,h}, since the comparison at h is γ_h from the same formula at these points. This proves the lemma. In particular the construction does not take a quotient of the possible paths to enforce the equations.

### Application and limit of this argument

Use [Theorem A](../../objects-from-homs.md) in D × Cat as in [§4 of the oriented note](directed-universe-oriented.md#4-how-much-of-the-coefficient-object-has-to-be-given). Take l_n = ([n],Vⁿ) and over f keep the entire component of b_f. Call the result L. Closure under composition uses only the comparison paths. For one output, the unused inputs do not change the space of automorphisms. Insert terminal objects in the unused slots and use the natural map to this replacement, which is identity on the retained slots. Products over the outputs now give the set condition for Aut(b_f) from that for Aut(T_r). Hence each component of the indicated hom is a 1-type, since its based loops are a set. Apply the lemma to L → D and project to Cat. The inert maps are products of projections, giving the Segal equivalences. This proves the proposition.

As an unconditional instance take a tensor-closed full locus of V with set-valued mapping spaces, containing the point. All transformation spaces into this locus are sets by the component and naturality-square description, so the proposition applies there. For instance one may take the full locus on the finite Gray cubes up to equivalence. Concatenation of cubes is the fold comparison, and the [relative cylinder and crossing calculations](directed-universe-rigidity.md#2-a-cube-passes-its-own-test) show that maps into each cube form sets. No claim about fixing faces of cubes or recovering general categories from cubes is needed for this instance.

For the whole V the point still requiring proof in this route is precisely 0-truncation of Aut(T_r). Equivalently one needs the loop space at its identity to be contractible, since translation carries that test to every point. This conclusion follows from the previous density argument. I have no derivation of it from the fixed-word rows alone. Without the truncation, the equations attached to the γ_a above can carry new higher choices. Taking only the property that those equations hold also fails to justify the arrow calculation, since θ was a *path of transformations* on the relative diagram. Thus §5 does not by itself remove the dependence on the earlier proof for V.

**Finite test of the realization lemma.** The [incoming-arrow check](directed-universe-incoming-check.py) uses the ordinal [3] and a single lift of each arrow with automorphism group ℤ/2. Vertical and horizontal compositions of 2-cells add. Of the 16 normalized comparison tables on the four strict triples, eight satisfy the associative law. The script enumerates all 120 marked objects across those cases. In all 1,240 arrow tests it finds exactly the solution of the displayed formula after normalizing γ_id. Before normalization there are two solutions related by the nonidentity automorphism of g. This checks the calculation in a strict example. It does not test the formation of the relative objects in the theory.

## 6. The direct theorem for an internal multicategory

There is a different, unconditional implication **from representability in the usual multicategorical sense**. It has no truncation hypothesis. Its starting object matters. Here is the exact input and proof, so that one can tell whether a suggested internalization of multimaps suffices.

Suppose given the category of operators O of a planar multicategory, in the following form.

1. A map of (∞,1)-categories O → Δᵒᵖ with cocartesian restriction to consecutive intervals, including vertices. The fibre at [1] is V, and restriction to the single edges identifies the fibre at [n] with Vⁿ.
2. Write P(A,Z) for the mapping space in O over the contraction of the word A to one output. For α : [m] → [n], projecting to the m single outputs and restricting to their input intervals identifies the mapping space over α from A to B with

       ∏_{j=1}^m P(A_{α(j−1)+1}, …, A_{α(j)} ; B_j).

   These comparisons use composition in O. For a repeated vertex the list in that factor is empty. In particular postcomposition may test a given input block in any surrounding word.
3. The empty and binary operations have universal points tt and p, in the strong sense of the unit and pair rows. Substitution of one such point into a single slot induces an equivalence on P with any ordered lists on its left and right, uniformly in the two lengths. To identify the specific binary functor on V, use the identification of binary P with the represented multimap presheaf, natural for unary maps on both sides. Thus its representing action is identified with the binary family of §2. The empty comparison works the same way.

For example, if P is identified with maps out of the folded tensor, the check on elementary substitution asks for the *actual precomposition map in O* to agree with precomposition by the fold comparison which opens that slot. This suffices by the variable-length concatenation calculation of [the block note](directed-universe-blocks.md#3-passing-to-code-functors). A bare equivalence of the two spaces says nothing about which map acts on them.

No comparison paths between bracketings are part of these hypotheses. In particular O is not assumed cocartesian on general maps. The only coherent composition used below is composition of **operations**, already present in O.

**Proof.** Lift the elementary contraction of two adjacent letters by p on those letters and identities elsewhere, using 2. For an arbitrary further base arrow and fixed target, precomposition with this lift is an equivalence on the corresponding mapping spaces. Indeed an output interval either misses the resulting letter or contains it. In the first case its factor is unchanged. In the second case its factor is exactly the pair row with the other letters of the interval on the appropriate sides. This identification follows by projecting the composite to that output and factoring at its input interval using the cocartesian inert lift. There is at most one affected interval. The whole argument works for an inserted unit by the empty row, even when a following block contains only that unit. This is the mapping-space criterion for each elementary lift to be cocartesian.

Every base arrow admits a finite decomposition of this kind inside the theory. First restrict to the interval from α(0) to α(m). Process its blocks from left to right. At step j the first j outputs have been produced and the rest is the unprocessed suffix beginning at α(j). For a block of length k > 0 use k−1 adjacent contractions at its start. For k = 0 insert a unit. This invariant proves the ordinal composite is α, including m = 0. Induct on the number of blocks and the lengths, composing cocartesian lifts. One may induct on existence since lifts with fixed source and base arrow, allowing the target to vary, form a proposition when required to be cocartesian. For the contractibility when inhabited, factor either lift through the other over the target identity. The mapping-space comparison makes the factorization space contractible, and applying it twice shows the factors are inverse.

Consequently O → Δᵒᵖ is a cocartesian fibration. Its Segal maps were supplied by 1, so **O itself is the monoidal coefficient**. If an action and its lift comparison are wanted as maps, take the full locus of cocartesian arrows in the arrow category of O. Projection to a source and a base arrow is an equivalence. Essential surjectivity was just proved. For a square on those data, the remaining target map with its commuting triangle is a factorization through the source lift, hence a contractible choice. This gives full faithfulness, also with parameters. Inverting the projection gives the lift operation. This proof has no step selecting associators and then extending a pentagon. ∎

**Application.** [The new operator construction](directed-universe-operators.md) supplies this input by relative function objects and a reconstruction argument. It avoids a rigidity assumption on V. Its identification of unary operations uses density, so the question of a derivation from fixed-word rows alone remains.

**Scope.** For an external planar ∞-multicategory the same argument with external finite lists gives the familiar direct theorem. For the proposed internal universe, a family of spaces obtained by folding a binary tensor does give candidate spaces P. Defining the edges by 2 and composing two such edges by a pointwise formula does not construct O as an object of the theory. In particular using the Grothendieck construction of the sought monoidal functor to produce O would be circular. The extra step on this route is assembling substitution into an internal category of operators before invoking representability. This is distinct from proving the pair and unit equivalences in each fixed context. I do not know that an additional rule is necessary.
