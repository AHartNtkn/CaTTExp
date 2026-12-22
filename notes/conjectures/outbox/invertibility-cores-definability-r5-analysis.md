# Round five. What descent over graphs detects

**Partial answer.** The graph rule gives a detection principle for arbitrary maps between fibrations, stronger than the monic fibration lemma. It also gives a way to test low invertibility conditions by gluing full restrictions of a fibration. The low-cut note uses that method to prove soundness of the proposed initial algebra for every low cut under extra hypotheses. The 2-core note gives a sufficient witness for passing and a conditional converse via pseudo triangles. I do not have a proof in all interpretations or a countermodel to the term question.

## 1. The change in descent

Write $I$ for the interval. The graph calculation of families over the walking 2-cell with specified pole fibres $A,Z$ uses
$$
 D^2=(I\otimes I)\amalg_{I\amalg I}(\top\amalg\top).
$$
The two pieces of the lax arrow presentation of the square are the products $I\times A$ and $I\times Z$ over $I$. Its transition is any map between these products over $I$, equivalently a map $A\times I\to Z$. There is no independent permission to use $A\otimes I\to Z$ here. Thus this computation gives no comparison forcing $I\otimes I\simeq I\times I$. The distinction between a family transition and a map between two families will also matter below.

## 2. Testing maps between fibrations

Call $v:V\to W$ a map admitting the cell tests if every groupoid-parametrised globe of $W$, including every point, lifts through it. The lifts may be unrelated. The internal evaluation is an example. Write $E|_V=V\times_W E$.

**Proposition.** Let $E,F$ be cocartesian fibrations over $W$. For **any** map $a:E\to F$ over $W$,
$$
  a|_V\text{ an equivalence}\quad\Longrightarrow\quad
  a\text{ an equivalence}
$$
if $v$ admits the cell tests. Neither $v$ nor $a$ needs to be monic, a fibration or a preserving map.

Form the pseudo pushout
$$
 P=(W\otimes I)\amalg_{V\otimes I} V
$$
using $v\otimes I$ and projection. Its projection $P\to W$ is an equivalence. Indeed a map $b:W\otimes I\to Z$ in the pushout mapping problem restricts to a constant cylinder on $V$, up to the given path. Every mixed generator with the interval is therefore sent to an invertible cell, by lifting its $W$-globe to $V$. Item 3 extends $b$ uniquely up to contractible choice to $W\times I$. Its interval arrows at every groupoidal point are invertible by the point tests. Item 6 now extends it along the projection to $W$. For the compatibility on $V$ note that
$$
 \operatorname{Map}(V,Z)\longrightarrow\operatorname{Map}(V\otimes I,Z)
$$
is monic, by the same two localisations, first to the product and then to $V$. Thus the given path lifts uniquely as well. Equivalently the space of maps out of $P$ is the union of the components of cylinders that become constant on $V$, and these are precisely the constant ones.

Regard $W\otimes I$ as a single lax arrow with both pieces $W$ and diagram map the identity. Use $E,F$ and transition $a$. This is allowed even for a nonpreserving $a$. Glue to a fibration $G$ on the cylinder. Its pullback over $V\otimes I$ is equivalent to the pullback of $E|_V$ along projection. Indeed the transition there is $a|_V$ and the comparison with the constant family uses $1,a|_V$ on the pieces and the identity comparison. These are equivalences, hence preserve lifts at every level. Restriction of the transition along $v$ here is ordinary change of base of transport. One pairs the lifts with the new base cells in the comma comparison and recursively in the fibred homs. Uniqueness identifies the choices.

Use that equivalence to glue $G$ and $E|_V$ over the pseudo pushout $P$. Because $P\to W$ is an equivalence, the glued fibration is pulled back from $W$ up to equivalence. Its restriction to the cylinder has identity transition up to equivalence of families. An equivalence of families compares the transitions by an invertible cell with equivalences on both sides. Hence $a$ is an equivalence.

In particular, taking $F=1_W$ gives the monic fibration lemma when evaluation lifts through $E\to W$, since pulling a mono back along a map that lifts through it gives an equivalence. The general proposition does not require base change to preserve colimits or any truncation rule. It does need the unrestricted **object** transition of the graph rule.

## 3. Extending a cylinder to the product

There is also a useful intermediate pushout
$$
 R=(W\otimes I)\amalg_{V\otimes I}(V\times I).
$$
Its comparison to $W\times I$ is an equivalence when all positive globes lift through $v$. In fact mapping out gives the condition that the restriction inverts mixed generators. This is exactly the global mixed condition by the assumed lifts. Both restrictions along product localisation are monic on mapping spaces.

Consequently a transition $a:E\to F$ of the lax cylinder comes from a fibration over the product with the same ends if its restriction over $V$ does. Here “comes from” includes an identification over the **whole** smaller Gray cylinder with the given family. Glue over $R$. The converse is restriction. More generally one can compare two such extensions by the map clause at the pseudo pushout, retaining the specified comparison on the overlap. No assertion that an arbitrary map over $W$ is a cocartesian transition on the product is needed.

## 4. Why the proposition does not immediately detect arbitrary monos

For $M\hookrightarrow W$ receiving evaluation, the pullback over $V$ is an equivalence, but $M$ need not be a fibration over $W$. One can instead use **any** fibration $D\to W$ and map $b:D\to W$ (possibly different from its projection). If
$$
 M\times_{W,b} D\longrightarrow W
$$
via the projection of $D$ is a fibration, $b$ has a section, and $b$ on $D|_V$ factors through $M$, the proposition gives $M\simeq W$. Apply it to the map of total spaces into $D$, then use the section. The section of $b$ need not be a map over the projection of $D$.

For example one might try the target projection from a lax arrow category with $b$ the source. This replaces an arbitrary $W$-parameter by lax slices over globe parameters. It still requires lifting the source on those entire slices. Even for a single fixed target in an ordinary category, the source of a slice can have a section if the target is terminal. Receiving the individual globes of $W$ alone does not give that lifting assertion.

## 5. The term question

For the empty profile the identity works. For the profile of all positive levels the groupoid core formula of the question works. The preceding detection result alone does not establish the four-test criterion, which concerns a mono without any fibration assumption. The remaining issue for the indicated low-cut algebra is control of what initiality can add beyond the individual operations. The separate note isolates a sufficient external closure condition, including the relevant use of graph descent. Neither a universal term for the two cut families nor a model defeating every such term follows here.
