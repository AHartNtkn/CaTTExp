# Recovering marked intervals from pseudo factorisations

The multi-degree example in the second-round question admits a term for **every high core**. Together with the low-core formula of *What the decorated examples decide*, this rules out using that example alone to prove nondefinability. In fact one can make the same formulas work simultaneously for the multi-degree and all the proposed single-degree models.

## 1. The endpoint calculation

Fix an arrow $f:x\to y$ in $A$. Use the **cartesian** exponential and take the fibre
$$
 D_f=\{f\}\times_{A^I} A^{[2]}
$$
using restriction to the long edge. A point is a factorisation $x\xrightarrow{u}z\xrightarrow{v}y$ with an invertible comparison $vu\simeq f$. Write $l=(1_x,f)$ and $r=(f,1_y)$. Let $J_f$ be the full restriction to the replete union of these two points. Evaluation at the middle gives $q_f:J_f\to A$.

In the ordinary ambient, $l$ is initial and $r$ is terminal **with contractible hom categories**. Indeed a map from $l$ to $(u,v)$ over the long edge chooses $a:x\to z$ with an equivalence $a\simeq u$ and an equivalence $va\simeq f$ compatible with that choice and the displayed triangle. The last equivalence and its compatibility are a based path with free end. The first choice is likewise a based path with free end. For the hom category the same contraction works with an arbitrary diagram of candidates $a$ and equivalences of diagrams. The side comparisons are invertible by the cartesian exponential, so this computes the whole hom. Equivalently the two successive choices are fibres of identities on the relevant functor categories. The calculation into $r$ reverses the sides. Thus both endomorphism categories and the forward hom are terminal. A reverse arrow would give $b:y\to x$ with $bf\simeq 1_x$ and $fb\simeq 1_y$.

Consequently, if $f$ is noninvertible the ordinary $J_f$ is $I$ with edge sent to $f$. The edge diagram is the square of factorisations whose middle component is $f$ and outer components are identities. If $f$ is invertible the edge is an equivalence and $J_f$ is equivalent to a point. The construction does not need a complement of the invertibility predicate.

In $M$ the same calculation gives **the interval with distinguished edge exactly when $f$ is distinguished**, in the noninvertible case. Indeed the cartesian functor object tests the three vertex components and the fibre over $f$ contributes only identities. Full restriction keeps this marking. There are no other positive noninvertible cells to test. This argument would not work with a lax diagram of factorisations.

## 2. Writing the endpoint selection using the allowed point predicates

Here are details to avoid assuming either an arbitrary union operation on full subobjects or a family of exponentials in an arbitrary slice. Let a space $G$ index the arrows by $f:G\to A^I$. Form
$$
 D=G\times_{A^I} A^{[2]},\qquad
 K=\operatorname{Im}_{\operatorname{Core}(D)}
       (G\amalg G\xrightarrow{l,r}\operatorname{Core}(D)).
$$
The two maps use the degeneracies of the composable pair. The image here is the ordinary union of components in a space. This follows directly by its image property or by taking the full subgroupoid on those components. There are no extra marks in spaces.

For a generic $z:*\to D$ take the fibre $K_z$ in the core. It is a space and a proposition. Use item 4 on a single arrow as follows. Localise the forward arrow of $I$ with index $K_z$, i.e. form
$$
 I\amalg_{K_z\times I}(K_z\times I^{\rm inv})
$$
where $I\to I^{\rm inv}$ inverts the arrow. Test the displayed forward arrow for invertibility. If $K_z$ is empty this is $I$ and if contractible it is $I^{\rm inv}$. All these calculations of the predicate are in the models under consideration.

Call the resulting full restriction $J\to G$. Over $g$ it has the $J_{f(g)}$ of §1. Indeed transporting either degeneracy over a path in the index gives the corresponding degeneracy at the other endpoint. There is no spurious endpoint from a different fibre. The total object is the family of these fibres over the space. Concretely a pullback of a cartesian diagram object along a space of prescribed long edges transports by conjugating the two outer vertices by equivalences and pasting the long-edge comparison. The middle vertex stays fixed. This gives equivalences of the fibres with their marks and identifies cells over paths with fibre cells after transport. The same description applies to the replete full restriction. In particular it is legitimate to compute the marks of the total object fibre by fibre, up to equivalences.

## 3. Returning a marked globe to $Y$

Fix $1\le n<k$. Use $G=\operatorname{Core}(Y^{D^n})$ and put $d=n-1$. In the following formulas $D^0=*$ and $\partial D^0=\varnothing$. Form
$$
 A=G\times_{[\partial D^d,Y]}[D^d,Y]
$$
where the map from $G$ fixes the common proper boundary of the two $d$-faces. The brackets here are **lax**. The fibre is the iterated fixed hom in which an $n$-cell is an arrow. In particular the universal $n$-globe gives a family $f:G\to A^I$. To see the map explicitly, use $I\otimes D^d\to D^{d+1}$ that collapses the first variable on $I\otimes\partial D^d$. This is iterated suspension of $I$, keeping the interval of each suspension last. Its transpose with the boundary data gives the desired family since the parameter $G$ is groupoidal. At $d=0$ the map to $A=G\times Y$ includes the index.

Apply §2 to these arrows **in the total object $A$**. The endpoints of each $f(g)$ have the same index, and $f(g)$ lies over its identity. By the residual test an arrow $f(g)$ is marked in $A$ precisely when the original top $n$-cell is marked in $Y$. Products with the proper faces collapse, and the component in $G$ is invertible. The same test, or the iterated fixed hom, detects invertibility of $f(g)$ on the original top cell. For instance an inverse in the total category transports to the identity fibre, by the inverse comparison on its projection. The fixed-boundary family transports along paths by the boundary equivalences.

There is now an actual evaluation map
$$
 e_n:J\otimes D^d\xrightarrow{q\otimes1} A\otimes D^d\longrightarrow Y .
$$
Here $q$ is middle evaluation, followed implicitly by the projection to the residual. On the forward arrow of each endpoint interval tensored with the top of $D^d$ this gives exactly the original $n$-cell. In particular **every marked $n$-cell has a marked preimage**. One can see this directly from the square of degeneracies even if $f(g)$ is invertible.

Every cell of degree at least $k$ in this domain evaluates to an equivalence. One way to check it is to work fibrewise over the space $G$ indexing $J$. The total is a colimit over the space of its fibres by transport, and tensor preserves that colimit. Each fibre of $J$ is an interval or a point up to equivalence, and the corresponding tensors with $D^d$ are generated in degrees at most $d+1=n$. The ambient high core is closed under these colimits, by its ambient right adjoint property, or use generation by the legs. Alternatively check the evaluation itself on each piece and factor the cocone through the ambient core mono. This step uses the ambient calculation and is not a deduction from abstract image initiality.

Define
$$
 B_k(Y)=\operatorname{Im}_Y\left(
 \operatorname{Core}(Y)\amalg\coprod_{1\le n<k}(J_n\otimes D^{n-1})
 \xrightarrow{\,\mathrm{ev}\,}Y\right).
$$
This is a finite term for each cut, with the same prescription for every cut. It maps into the ambient high core with restricted marks by the preceding paragraph. The underlying mono contains all globes below $k$, and therefore all the globes of the core by collapse of invertible top cells, repeated as needed. Ambient detection gives the underlying equivalence. The marked preimages just exhibited and automatic marking of invertibles make the inverse mark-preserving. The restricted marking gives exactly the required lifting spaces.

## 4. Simultaneous coverage of the proposed structures

Let $D_S$ be $B_k$ above for a high cut and $T_p$ from the companion analysis for a low cut. Take the single expression
$$
 \operatorname{Im}_Y\big(D_S(Y)\amalg Q_S(Y)\longrightarrow Y\big).
$$
In $M$ the first summand suffices. In a single-degree model the second suffices, since the fixed-endpoint hom of a suspension makes the decoration maximal and its evaluation gives every marked preimage before pullback. In both cases the other summand lands in the restricted core, by its underlying evaluation calculation and the fact that its map to $Y$ preserves marks. Image initiality in both directions proves the assertion. In particular **no selection of these models, even one varying with the candidate term, suffices for a negative answer**. This concerns the marking and lifting calculations whether or not one adopts a particular fibration definition in the single-degree examples.

## 5. Why an adjunction invariant breaks

An attractive invariant for the high cuts would require marked cells to have adjoints with marked units and counits, recursively. The endpoint calculation shows the difficulty. For any input with a marked noninvertible arrow, the operations above isolate a marked interval over its two factorisations. A reverse arrow there would make the original arrow invertible. Even without the full restriction the forward square in the factorisation category cannot have an adjoint. Pointwise adjoints of its sides do not make the mate square commute invertibly. Thus closure under cartesian exponentials and fibres is a real obstruction to such an argument.

The construction proves a lifting rule in the listed structures. A general proof would still have to account for a map from an arbitrary object whose individual globes lift. The proof here uses a special feature of the models, that the extra condition for a functor into a mono over an underlying equivalence is exhausted by preservation of individual cell marks. It gives no such assertion for an arbitrary interpretation of the seven items.
