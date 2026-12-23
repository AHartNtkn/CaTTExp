# Keeping the universal multimap through substitution

S139. Can [the Gray coefficient of §4](directed-universe-oriented.md#4-how-much-of-the-coefficient-object-has-to-be-given) come directly from [chapter 8](../../../spec/08-closed-structure.md)? There are two different coherence statements here.

* For any fixed finite diagram of formal substitutions we can construct the canonical comparison cells, with their higher compatibilities, **natural on the directed inputs**. This includes the pentagon and the triangle. The proof below needs neither density nor rigidity.
* A single internal functor on Δᵒᵖ requires a uniform construction with the dimension of the diagram variable. The fixed-diagram argument alone does not establish that. In particular, forgetting the universal maps before applying the chosen-arrows theorem loses exactly the information doing the work.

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

For a fixed pasted expression this is a use of [sheet §§2, 4–5](../../../spec/kernel-summary.md) as follows. Name each generating multimap by a variable at its node, with different input and output variables before substitution. For each comparison use an invertible entry identifying its composite on a generator with the prescribed expression, contracting the fresh composite name. Equivalently first whisker the given paths by composition and paste them in the mapping spaces. Use planar coherence only for the remaining changes of grouping of the same tree. The two readings have the same grafted tree with all its variables. Substitute the actual representatives last. No coherence on a pattern containing a tensor former, and no contraction of a noninvertible comparison, is required. In particular a proof of compatibility of two *chosen* paths cannot simply declare those paths formal coherences.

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
