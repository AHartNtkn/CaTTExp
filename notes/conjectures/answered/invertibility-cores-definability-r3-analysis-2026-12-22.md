# Round three on invertibility cores

## Results and remaining question

The argument splits according to which maps must satisfy the descent axiom. The notes are self-contained apart from the ambient inputs stated in the question and the cited multi-degree descent argument.

* In *The two auxiliary invertibility assertions*, the fixed-boundary calculation gives (A2) by a pushout identity under the boundary. The endpoint calculation gives (A1) by applying (A2) in dimension one and the groupoid lifting rule.
* Under the recursive base-and-fibre-part interpretation of item 7 allowed for decorated structures in the question, **$\mathrm{DET}_d$ fails for every $d$**, even where both core families are definable with their lifting rules. One example exchanges the roles of the two tensor orders. A symmetric example defeats any bounded list of nested suspension comparisons in both orders. See §§4–7 of *A one-sided tensor separates detection from definability*. Under a requirement of descent for *every* map passing the bare internal comma tests, the examples prove independence from 1–6 only. The distinction is exhibited by an explicit base-change failure.
* For the bare comma reading, *What bare comma descent forces on individual cell decorations* proves detection and both lifting rules for the lattice models specified there. The proof works by ruling out a missing weight, using only a pseudo pushout along a point.
* *Detecting monic fibrations by collapsing the internal globe family* proves an abstract detection lemma for monic cocartesian fibrations. Under the indexed-edge and bare comma assumptions stated there it gives the introduction half of the low-core rule for a new initial algebra. Showing that the initial algebra sends its low cells to invertibles remains necessary.
* Question 3 with an unrestricted finite list has a vacuous affirmative answer. Below is an exact version with a compatibility requirement, and a limitation on rules of this kind.
* **Question 1 remains open for both families.** The examples separate a derivation route from definability. Each admits other terms. A uniform derivation still needs an argument applicable beyond these examples, and a negative answer needs an obstruction for every term. A bound on suspension depth does not follow from finite syntax when internal initial algebras are available.

Throughout, the lifting rule concerns spaces of factorisations. A mono has empty or contractible space of lifts over a specified map. Thus a construction of an inhabitant proves all the uniqueness claims below.

## 1. What necessity of a finite list can mean

Let $t_i(W):V_i(W)\to W$ be finitely many test maps. The assertion that a mono receiving them is an equivalence is exactly
$$
 \operatorname{Im}_W\left(\coprod_i V_i(W)\to W\right)\simeq W
$$
by its structure map. Apply detection to the image itself in one direction and apply image initiality in the other. This observation does not need any preservation of images by base change.

With no restriction on the list, take $1_W$. Even requiring that a test need not be an equivalence does not help, since $W\times I\to W$ has a section. Either list works in every structure without using the existence of any core. By contrast, requiring each test to land entirely in **one** of the two desired cores of $W$ is too restrictive even in the ordinary ambient. Take $W=D^{d+1}$. Its top cell fails the high test and its principal $d$-faces fail the low test. Both cores lie in the proper boundary mono. In detail, the high core is the boundary with invertible higher cells, and the low core has only the vertices and identities, up to equivalence. Hence any such list, even infinite, is received by the boundary.

A useful restriction concerns what a test does **after postcomposition by a passing map**.

## 2. An exact condition for a pair of candidate formulas

Fix the two profiles $S_+,S_-$ at a cut. Take two finite candidate monos $i^\pm_Y:D^\pm(Y)\to Y$. Assume globe soundness, meaning that each $i^\pm_Y$ passes its profile. Assume also functoriality over all maps of targets with the indicated comparison over the base. For image candidates it suffices to have the comparison maps by image recursion. Let $\ell^\pm_W:W\to L^\pm W$ be the simultaneous localisations at the respective cells. These can be presented by the family of positive globes over the chosen subobject of the dimension object, pushing out their top collapses. Only their universal extension property for passing maps is used.

Call $t:V\to W$ compatible with the candidates if for each sign and every passing $h:W\to Y$ the composite $ht$ lifts through $i^\pm_Y$. Define the following **one** mono:
$$
 M(W)=
 \left(W\times_{L^+ W}D^+(L^+ W)\right)
 \times_W
 \left(W\times_{L^- W}D^-(L^- W)\right)
 \xrightarrow{\,m_W\,} W .
$$

**Maximality.** A test is compatible if and only if it factors through $m_W$. Indeed, necessity uses $h=\ell_W^\pm$. For sufficiency write $h\simeq\bar h\ell^\pm_W$ and postcompose the lift into $D^\pm(L^\pm W)$ with the comparison induced by $\bar h$. This also proves compatibility of $m_W$ itself. In particular there are no large intersections implicit in the formula.

**Equivalence.** The following are equivalent under the soundness and functoriality assumptions above, given the simultaneous localisations.

1. Both candidates have their lifting rules.
2. There is a finite jointly detecting list of compatible tests.
3. The single compatible test $m_W$ detects monos for every $W$.
4. The projection $m_W$ is an equivalence for every $W$.

For $1\Rightarrow 2$ even the identity is now compatible. For $2\Rightarrow 3$ all the listed tests factor through $m_W$, so any mono receiving $m_W$ receives them all. For $3\Rightarrow4$ take the mono to be $m_W$ itself. For $4\Rightarrow1$ use maximality with a section, then soundness for the converse. Alternatively, for $2\Rightarrow1$ apply detection directly to the pullback of the relevant candidate along $h$.

Consequently, if a proposed finite test list already has proved compatibility, detection for it is **sufficient**. It is necessary for that proof strategy only to the extent that the tests cover $M(W)$ when $M(W)\simeq W$. For the largest compatible test the equivalence above is exact. Among hypotheses on a fixed sound functorial pair that imply both rules, $m_W$ being an equivalence is weakest up to logical equivalence, because it follows from the rules themselves. This is a relative criterion, explicitly dependent on the pair. It does not give a formula-independent least addition. The one-term image criterion of round one is its single-profile special case.

When starting from actual lifting rules, functoriality of the monos used in the proof can itself be recovered. For $a:Y\to Z$, the composite $a i_Y$ passes since maps preserve equivalences. Its lift gives the comparison to $D(Z)$ and contractibility gives the coherence. Thus the necessity statement does not depend on having postulated a separate action on target maps.

## 3. Scope of the negative result for prescribed lists

For any fixed finite list of cuts and any finite list of balanced suspension and hom operations of bounded nesting depth, choose $r$ greater than every cut and $R-r$ at least that depth in §7 of the detection note. All the ordinary and boundary probes at all those cuts, and all the suspended evaluation pullbacks in the list, factor through the **same** proper mono. Yet the formulas using $R-r+1$ nested suspensions work for both families. This rules out necessity for any finite enlargement obtained in that way. Repeated ordinary composition of suspension-hom endofunctors has depth one, no matter how many times they are composed.

There is a further distinction between a common term and a common model. The finite-depth examples do not even show that an unbounded collection of such models has no common term. One could try to internalise an iteration over the natural-number object or use a different test altogether. In particular, exchanging “for each bounded list there is a structure” with “there is a structure in which no term works” would leave the main quantifier unjustified.

## 4. A restriction on counterexamples imposed by pseudo gluing

There is also an abstract consequence of item 7, independent of how marks are presented. If a mono $i:M\to W$ is a cocartesian fibration and an epimorphism (in the sense that the codiagonal $W\amalg_M W\to W$ is an equivalence), then it is an equivalence.

Indeed put the identity fibration over the first $W$ and $i$ over the second. Over $M$ the two restrictions agree by monicity. Glue using the pseudo pushout. Its two legs are equivalent, since composing with the codiagonal gives the identity on both and the codiagonal is an equivalence. Hence the two pullbacks of the glued fibration are equivalent over $W$. This gives the conclusion. This argument only needs existence of the gluing with its restriction comparisons.

In particular, in concrete structures whose underlying equivalences are epis, a proper mono receiving all globes must fail some fibration test if underlying globe detection holds. For the bare comma reading a way to force a contradiction is to prove that the first pseudo comma comparison is an equivalence and the induced hom comparisons are equivalences. The companion note *What bare comma descent forces on individual cell decorations* does this for a specially chosen mono. It obtains **both lifting rules in every model of the weight form specified there satisfying bare comma descent**, even with infinitely many independent weights. The same argument does not show that an arbitrary mono receiving the four tests is epi or has those comma comparisons.

For a model covered by that note the epimorphism condition for the specially chosen mono is immediate. Mapping spaces of preserving maps are unions of components of the underlying mapping spaces. Restriction along an underlying equivalence therefore has empty or contractible fibres, which is exactly the mapping-out test for the codiagonal. This gives an independent gluing proof of the surjectivity obstruction, in addition to the base-change proof.

## 5. Verification scope

The accompanying Python check enumerates 87,904 generator triples for associativity and the unit, 33,750 cases of matched suspensions and homs, and all 689 relations between colour sets of sizes zero through three. Of the induced direct-image maps, 41 are onto and 648 miss weights. In the latter cases it checks the adjoint calculation and the two-axis weight change with bounded coordinate inputs and ordinary addition. These are checks of the finite algebra. The higher-category arguments are by hand and have not been independently reviewed.
