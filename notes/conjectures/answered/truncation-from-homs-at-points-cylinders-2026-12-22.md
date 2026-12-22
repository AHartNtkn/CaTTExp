# Cylinders over suspensions and transport on the dual

I get a positive answer to the **smallest case of question 2** of the fourth revision, using only items 1–7. In particular the proposed $T$ must be terminal. The cylinder epimorphism holds for every pullback of **any** cocartesian fibration on a suspension. The base of the pullback can be entirely arbitrary.

There is also a simplification for question 1. The change of variance can be done directly by transport, without resolving the input fibration. The companion note on the finite question gives a separate sufficient rule. I still use existence of a representing object in presentable models. I do not have the full point test or a finite construction of that object.

## 1. The free adjunctions and split diagrams

Use $I=D^1$ and $B_S=\mathcal K_{/S}$. Write $H=[I,S]$, with source and target $s,t$. Use the two comma monads of item 3 on $B_S$,
$$
            L(Q)=Q\times_{S,s}H,\qquad R(Q)=H\times_{t,S}Q,
$$
with outputs at $t$ and $s$ respectively. The unit inserts identities and the product composes arrows. The first uses postcomposition in the free outgoing slice and the second uses precomposition in the free incoming slice. These are the monads of the two free adjunctions, by the free properties. We use the all-dimensional reversal in the request, so there is just one $H$.

I give details of the monadicity input because using unrestricted cartesian descent here would reverse the logic of the proof.

**Lemma 1.** With the lift and hom definition of item 3, the forgetful functors for both variances, with preserving maps, are monadic. For this lemma no ordinary colimit preservation by the forgetful functor is required.

Here is the split realization argument. A split augmented simplicial diagram in an $\infty$-category has an absolute colimit. This applies to the underlying diagram over $S$, including after any functor made out of that diagram. In particular it applies to constructions using limits, to both arrow objects and to families formed over the generic endpoints. No commutation of general realizations with pullback or cotensor is being assumed.

Consider a simplicial diagram of fibrations with preserving maps whose underlying diagram admits such a splitting. Denote its underlying augmentation by $P\to S$. The splitting is only in the slice. The following describes the lifts on $P$.

* In the cocartesian case use the pseudo arrow comparison
$$
          P^I\longrightarrow P\times_{S,s}S^I
$$
with cartesian powers. The comparison for the augmentation is the realization of the comparisons, on both objects, by absoluteness. The chosen lift maps in the reverse direction form a map of the unaugmented diagrams, by preservation. Realize it. The unit, comparison with an arbitrary arrow and triangle realize as well. For example the domain for the pseudo counit is the pseudo arrow object times $I$, another functor of the underlying object. Its two ends are the composite of the realized maps and the identity. Invertible comparisons stay invertible. This gives the pseudo lift criterion on $P$, with the cocone maps preserving the lifts.
* For the hom clause take the **generic pair** in each degree. The relative hom, its base and the parameter of the pair are functorial in the underlying arrow $P\to S$. For instance the domain at the first step is the pullback of $[I,P]$ at the two projections of $P\times P$, and the codomain uses $[I,S]$ at their images. Pseudo arrows vertical over the pair are formed by a further pullback along constants. Thus the comparisons for the next lift problem again realize to the required comparisons, now with the opposite variance. Apply the preceding construction in that direction. The same argument applies at every finite depth, using the generic boundary at that depth. Substitution afterwards gives the lifting data with arbitrary parameters. Whiskering compatibility passes by the same argument on the objects of composable diagrams. Those are formed before taking lifts, so are again functors of the underlying arrow. In particular preservation by whiskering can be read as the invertible comparison between whiskering a chosen lift and lifting the whiskered input.
* The naturality used here is the usual uniqueness of universal lifts with their specified input. A preserving square gives the canonical equivalence between the two choices, compatible with the comparison to any other lift. Equivalently use the mate of the square of pseudo arrow comparisons under their lift adjunctions. Mates respect pasting. Thus the constructions use coherent maps of diagrams, and do not require the extra degeneracies to preserve any lifts. For the universal property, a cone into a fibration by preserving maps induces a map from $P$ in the slice. Applying the construction to the map of diagrams into the constant diagram shows this map preserves the lifts too. Preservation cuts out unions of components of the mapping spaces, so the underlying mapping-space universal property restricts to the required one.

This proves creation of the needed split realizations. The forgetful functors are conservative, since an equivalence over the base transports the universal properties of the lifts. They have left adjoints by item 3. Apply the $\infty$-categorical Barr–Beck theorem (Lurie, *Higher Algebra*, Theorem 4.7.3.5). The proof works with the variances interchanged throughout. In particular an $R$-algebra in the coherent sense is a cartesian fibration, and algebra maps preserve the cells at **all** levels.

## 2. Two operations on families

Here are useful details on coherence of actions. The strings of $m$ composable arrows in $S$ are the iterated pullbacks of $H$ over $S$. Equivalently use $[[m],S]$ by the spine pushout. The structure maps forget end arrows, compose adjacent arrows and insert identities. The free action along strings is composition. For an algebra the iterated action has all the corresponding unit and composition coherences. We use these string diagrams, including degeneracies, when giving actions below.

Let $p:E\to S$ be cocartesian. For $Z\in\mathcal K$ let $D_Z(E)$ represent
$$
       L'\longmapsto\operatorname{Map}(L'\times_S E,Z)
                     \quad (L'\in B_S).
$$
It exists by presentability and item 3, since pullback followed by total space preserves colimits. It commutes with base change by its representing property. The letter $L'$ here denotes a test object, not the monad.

**Lemma 2.** $D_Z(E)$ is cartesian. A preserving map of inputs gives a preserving map in the reverse direction. The same assertions with the variances exchanged hold whenever the corresponding representing objects exist.

Indeed if $D=D_Z(E)$, the action $R(D)\to D$ is adjoint to
$$
  D\times_{S,t}H\times_{s,S}E\longrightarrow D\times_S E
         \xrightarrow{\rm ev} Z,\qquad
  (d,f,v)\longmapsto (d,f_!v)\longmapsto d(f_!v).
$$
All arrows in this display are maps on the whole objects. To verify coherence, at string length $m$ the adjunction identifies the mapping space for $R^m(D)\to D$ with the space of maps to $Z$ from strings carrying $v$ at the start and $d$ at the end. Transport $v$ along the string and evaluate. Multiplying neighbouring factors uses exactly the multiplication comparison for the $L$-action on $E$. Deleting an identity uses its unit comparison. Splitting a string into two substrings, the adjunction for the second substring turns the evaluation into precomposition with its transport, which is exactly composition of the two proposed actions. Thus the coherent diagrams for all subdivisions and insertions are the images of the algebra diagrams for $E$ under evaluation and adjunction. This also applies with a map of algebras on the input. Use Lemma 1. The proof in the reverse direction acts on $d$ by precomposing with $f^*$.

For $B\to S$ write $V B=S\times_{[I,S]}[I,B]$, the vertical lax arrow object. It represents maps over $S$ from $L'\otimes I$, with base pulled back from $L'$.

**Lemma 3.** $V$ lifts to both categories of fibrations and preserving maps. For $E$ cocartesian, the canonical restriction
$$
              c_Z: V D_Z(E)\longrightarrow D_{[I,Z]}(E)       \tag{1}
$$
is cartesian-preserving.

For a cartesian $B$, an arrow $f:x\Rightarrow y$ with parameter $L'$ and a diagram $L'\otimes I\to B$ over $y$ give an output diagram over $x$ by acting on that diagram with $f$ pulled back along $L'\otimes I\to L'$. This is the $R$-action on $V B$. Pullback of a whole string along the projection commutes with subdivision, composition and insertion of identities. Hence this is an algebra construction on objects and maps. The $L$ case uses forward transport. The construction works for any fixed cotensor shape in place of $I$, and restriction of shapes preserves the actions.

On a test object $l:L'\to S$, (1) is restriction of maps into $Z$ along
$$
 q_l:(L'\times_S E)\otimes I\longrightarrow
                         (L'\otimes I)\times_S E .              \tag{2}
$$
The map uses the projections to $L'\otimes I$ and to $E$ by forgetting time. In particular it is defined even when the time is lax. Here is the compatibility that is important for (1). For $f:x\Rightarrow y$ on $L'$ set $E_x=x^*E$, $E_y=y^*E$. The square
$$
\begin{array}{ccc}
 E_x\otimes I &\xrightarrow{q_x}& (L'\otimes I)\times_{L'}E_x\\
 \downarrow {f_!\otimes I} && \downarrow {1\times f_!}\\
 E_y\otimes I &\xrightarrow{q_y}& (L'\otimes I)\times_{L'}E_y
\end{array}
$$
commutes by naturality in objects over $L'$. The right vertical is transport for the pulled-back arrow. After mapping into $Z$, the right side acts on the source of (1) by Lemmas 2 and 3's construction, and the left side acts on its target. This square is natural on strings and the comparisons of their transports by exactly the same projection formula. Thus (1) is an algebra map. This argument does not try to lift a general lax square by the pseudo lift criterion.

## 3. The cylinder test over a suspension

Say a base $S$ has a family of tests $S_i\to S$ detecting equivalences of preserving maps of cocartesian fibrations. The two poles of a suspension $\Sigma Y$ are such tests. Indeed on $Y\otimes I$ use the graph clause of item 3 for the identity of $Y$. A map of the two transition diagrams with invertible comparisons is invertible if its two end maps are. Then use descent on the pushout collapsing the two ends. This uses no generation assertion about $Y$.

The same tests detect equivalences of preserving maps of **cartesian** fibrations. For this use the [preceding answer, §3](https://github.com/AHartNtkn/CaTTExp/blob/73fa6729b0fef933b56fdd6818f72a6014ffa8e7/notes/conjectures/outbox/truncation-from-homs-at-points-source-variable.md) on universal colimits, where item 7 is used. In detail, for $b:Q\to S$ the pullback of the free cartesian fibration $S\downarrow b$ along $l:L'\to S$ has total space
$$
                     (l\downarrow S)\times_S Q.
$$
The free cocartesian functor is a left adjoint, and taking total space after pulling a cocartesian fibration back to $Q$ preserves colimits of preserving maps by that answer. This proves colimit preservation for pullback along the free cartesian fibration. A cartesian fibration is a retract of a free one in the slice, so the same holds for it. Hence the representing objects of Lemma 2 exist also in this variance. For a cartesian-preserving map which is an equivalence on the tests, apply $D_Z$ for every $Z$. Base change of the representing property gives an equivalence on the tests and Lemma 2 makes it cocartesian-preserving. Thus it is an equivalence over $S$. Taking sections and varying $Z$ proves the assertion by Yoneda.

**Proposition.** For $S=\Sigma Y$, $E\to S$ any cocartesian fibration and $l:L'\to S$ arbitrary, (2) is epic. Thus (Cyl) holds for all the pullbacks asked for in question 2.

It suffices that (1) be monic for all $Z$, by the formula for its maps from $l$. This is equivalent to invertibility of its diagonal. That diagonal is a preserving map of cartesian fibrations, by Lemma 3 and the limit lift calculus. At each pole the restriction is the diagonal for an ordinary object $B$ over the terminal base. There (2) is epic for every $L'$ because the product localization
$$
        B\otimes (L'\otimes I)\longrightarrow B\times (L'\otimes I)
$$
factors through $(B\times L')\otimes I$. Hence at each pole (1) is monic and its diagonal is invertible. Apply the cartesian detection just proved. Notice that it is the **diagonal** which is being tested. Neither surjectivity of (1) nor extension of an arbitrary lax arrow family is needed.

## 4. The smallest case of (P)

I include the localization argument to clarify a closure issue. During the localization new maps of parameter objects into the base can appear. It would not suffice to check the cylinder condition only for the individual maps present before the first attachment.

Suppose $Y$ is 2-groupoidal with invertible ordinary arrows. Put $S=\Sigma Y$ and $E=s_0\downarrow S$, with $s_0$ the initial pole. The fibres are $\top$ and $Y$, and the transition on $Y\otimes I$ is $1_Y$, by the free fibration and graph descent. We will maintain the following two properties of a cocartesian fibration $F$ on a varying base $B$.

* Every vertical cell of dimension $\ge2$ with arbitrary parameter collapses.
* (Cyl) holds for all base changes of $F$.

The first property is invertibility of the comparisons on vertical globe cotensors induced by the corresponding collapses. The second is invertibility of the diagonals of (1) for all $Z$. These comparisons are preserving by Lemma 3. Both properties are therefore local for a colimit of bases, by item 3 and the cartesian detection argument of §3 applied to the colimit pieces. Both are also stable under arbitrary base change, immediately from the definitions. The first holds for $E$ by testing at the poles and the second by §3.

Consider attaching a collapse $A\otimes D^j\to A\otimes D^{j-1}$, $j\ge3$, along a map to $B$. In the suspension presentation of $D^j$, put $i=j-1$ and let $F_0,F_1$ over $A$ be the end families. The transition is a map over $A$
$$
     \tau:C_{D^i}(F_0)\to F_1,\qquad C_K(F_0)=(A\otimes K)\times_A F_0 .
$$
This follows by graph descent on $(A\otimes D^i)\otimes I$ with ends pulled back from $A$. For descent through the collapse we must factor the transition through $C_{\sigma_i}$, where $\sigma_i:D^i\to D^{i-1}$ is top-cell collapse.

The comparison $q_K:F_0\otimes K\to C_K(F_0)$ is epic for $K=D^i$. Indeed for a cube append one interval at a time. The comparison for $K\otimes I$ is $q_K\otimes I$ followed by (Cyl) for the pullback to $A\otimes K$. Left adjoints preserve epimorphisms by the mapping-space definition. Use the globe retract of a cube. Now $\tau q_{D^i}$ collapses by the first property. For a face $\delta$ splitting $\sigma_i$, naturality gives
$$
          \tau q_{D^i}\simeq \tau C_{\delta\sigma_i} q_{D^i}.
$$
Cancel the epimorphism in the slice over $A$. Thus $\tau C_\delta$ is the desired transition downstairs. The resulting fibration on $A\otimes D^{j-1}$ is the restriction to a face of the old one, so has both properties. Glue by item 3. By locality the new family again has both properties, **including for the new parameters**. The same proof applies to simultaneous attachments, and at limit stages use colimit descent and locality.

For clarity, in a presentable model take $A$ in a small generating set. The maps being inverted are epimorphisms on which locality is exactly the asserted collapse condition. This follows by the right adjoint to $A\otimes\iota(-)$ and the ordinary globe localization. It suffices to use these generators since the tensors preserve colimits. Attach the collapses for representatives of all maps from their domains at each stage. At a regular limit large enough for compactness of the domains every map from one of them has appeared at an earlier stage. Existence of a factorization gives locality because its space is empty or contractible. This produces a 3-groupoidal $Z$ and a map $S\to Z$ from which $E$ pulls back.

By item 6 with $(p,q)=(2,1)$, the map $Y\otimes I\to S\to Z$ inverts the mixed cell of every $a:X\otimes I\to Y$ and $1_I$. The resulting square has fixed poles. Hence the associated $X\otimes D^2$ diagram in $Z$ collapses. Pull back the descended family along this diagram. Its transition over $X\otimes I$ must be constant in the interval because the diagram factors through $X\otimes I$ by the top-cell collapse of the globe. On the other hand this transition is $a$, by restriction of the identity transition of $E$. Thus every such $a$ collapses. The interval condition propagates to all higher globes by suspension.

**Conclusion.** $Y$ is a groupoid. In particular the $T$ in the request is a groupoid with an initial point, hence terminal. This removes the suggested source of counterexamples in dimensions one and two. The argument also shows that a bounded object with all ordinary positive cells invertible is a groupoid, by the earlier reduction to the 2-groupoidal case.

In particular there is an expression for the groupoid core under 1–7 using $\operatorname{Sub}(W;\{1\},2)$. The mono reflects collapse by restricting to a face, so its domain has the required bound and all ordinary arrows invertible. By the result just proved it is groupoidal. Every map from a groupoid factors by item 5. This proof of the expression's correctness is infinitary.

## 5. An arbitrary-base consequence without (P)

**Monic cocartesian fibrations are detected on points.** In particular a monic cocartesian fibration $M\to W$ through which every ordinary point factors is an equivalence. Here $W$ has no bound or restriction on its arrows.

To see this, classify just the monic cocartesian fibrations. Their space over each object is small and discrete by well-poweredness of a presentable category and monicity. Pullback defines a presheaf taking small colimits to limits, by item 3. Indeed being monic is detected by the diagonal between fibrations and is therefore local on the colimit pieces. This presheaf is representable by an object $\Omega$. For example use a presentation of $\mathcal K$ as a reflective localization of a small presheaf category. Precompose with the reflector. The resulting presheaf taking colimits to limits is represented by its values on representables, by density, and its representing object is local since it inverts the maps inverted by the reflector. Let $\mathsf{true}:\top\to\Omega$ classify the identity.

The classifier is 2-groupoidal. A family on $A\otimes D^j$, $j\ge2$, is described as in §4 by the two end families and a transition into the terminal-end family over $A$. All the families in this description are monic on restriction. In particular the transition into the terminal-end family is unique if it exists. Restrict to a face of the collapse and pull back again. The end families are unchanged and the transition agrees by monicity. This proves collapse by descent. Also every ordinary arrow between true points is invertible, since the transition between two terminal objects is unique.

Now let $h:W\to\Omega$ classify $M$. It sends every ordinary arrow to an invertible one. Thus it factors through $J=\operatorname{Sub}(\Omega;\{1\})$. This object inherits the bound by monicity (restrict a prospective collapse to a face and lift the comparison), and its arrows are invertible at ordinary points. Section 4 makes $J$ a groupoid. The canonical arrow from $J$'s classifying map to the constant true map comes by graph descent from the map of its universal subobject to the terminal family over $J$. This is a diagram $J\otimes I\to\Omega$. Indeed the glued fibration is monic by testing its diagonal on the two ends. Its arrow at each point of $J$ hit by $W$ is invertible. Pull the constant-arrow mono $\Omega\to[I,\Omega]$ back along the transpose on $J$ and take the full subobject of $J$ on the points where that arrow is invertible, by item 4. The map from $W$ factors through this full subobject. It is a groupoid by monicity into $J$, so the groupoid mono test applies to the pulled-back constant-arrow mono there. Consequently the arrow collapses on that subobject and hence over $W$. Thus $h$ is true and $M\simeq W$. This uses item 4 only at ordinary points.

For two such subobjects, inclusion can therefore be checked on points by pulling one back to the other. This also gives (P) with target $\Omega$. The two ends of a cylinder with the prescribed point condition classify the same subobject. Compare the cylinder with the constant cylinder by testing inclusion in both directions over $W\times I$. At an ordinary point of $W\times I$ the comparison holds by the assumed collapse over its $W$ coordinate. Hence the classified subobjects agree.

This last argument cannot simply be applied to the locus in $W$ where an arbitrary pseudo transformation is invertible. That locus is monic, but one has no cocartesian transport into it along a general arrow of $W$.

## 6. The finite question

The action formula of §2 is also a way of shortening the previous proof with (P). Given a cartesian $X\to S$, the proposed transport on $D_Z(X)$ is defined by evaluating after the action of $S\downarrow X\to X$. A preserving endomorphism $e$ of $X$ commutes with this action, so precomposition by $e$ preserves the resulting lifts. Lemmas 1–2 justify these assertions in presentable models. There is no need here for the simplicial resolution of the particular input $X$, nor for a right adjoint on the entire category of fibrations.

There is a finite pullback calculation independent of the monadicity proof. For **one** pushout in the slice over $S$, apply the free cocartesian functor. This gives a pushout of preserving maps by freeness. The span construction of §3 of the preceding answer uses two product cylinders, descent on their common vertex, and one application of item 7. It computes this pushout on total spaces even after arbitrary base change. Taking that base change along $Q\to S$ gives preservation of the original pushout by pullback along $S\downarrow Q$, by the comma identity in §3 above. Taking a retract gives the same for $X$. This uses no general adjoint functor theorem. Also the point coproduct in the previous detection proof can be replaced by the allowed core, since every groupoidal parameter then factors through it.

These simplifications do **not** supply a finite filler. In particular the pullback calculation tells how to map out of a pushout after base change. It does not construct the object representing maps out of those base changes. I used presentability to construct $D_Z(X)$ and the split-realization theorem to recognize its action. I do not know how to replace both steps by finite constructions even with item 8. Nor does the suspension argument for question 2 detect arbitrary cylinders over an arbitrary base.
