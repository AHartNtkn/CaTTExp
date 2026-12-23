# Revised round six. The comparison with the source held in a stage

**Partial answer.** At cut one I obtain two of the four base changes from the stated rules. A third follows from the fourth. The remaining comparison advances the **source** of an equivalence-arrow diagram with its target held in a stage. I have neither derived that comparison from the stated variance of descent nor refuted it in a model of all seven items.

Write $a=tq:X\to Y$ for the total of the stages and $q:X\to T$ for the cocone. The argument uses the cut-one fact $L_1(t)$ from the question. It does not require exactness of general passing sequences.

| Cut-one comparison | Result |
|---|---|
| $c_X$ | Equivalence by one-step absorption and outgoing commas |
| $c_{T\times_{Y_0}V}$ | Equivalence by the target projection and item 7 |
| $c_T$ | Follows from the next row, even from a section condition |
| $c_{V\times_{Y_1}X}$ | Open. This is (4) of the remaining-comparison note |

## 1. What absorption gives

For a source $P\to T$ put
$$
 H_P:P\times_{T,0}[I,T]\longrightarrow
 (P\times T)\times_{Y\times Y}V .
$$
The source of $H_P$ remembers the target as well, and the comparison is over $P\times T$. The main intermediate result is **$H_X$ is an equivalence**. Thus a lax arrow diagram of $Y$ with pointwise invertible crossing and endpoints in the stated objects lifts essentially uniquely whenever the source is given in $X$. Its target can be an arbitrary diagram in $T$. This is a statement about all parameters. The squares in it are allowed to be noninvertible.

The argument is in three notes.

1. *Outgoing lax commas with a variable source* checks the fibration on the target side, and proves radial uniqueness for a preserving endomorphism of the free comma over both endpoints. The radial family is lax. Its comparison is shown invertible by testing the double mixed atoms.
2. *One-step absorption at cut one* constructs the inverse on stage pairs, advances the independently varying grades to their sum, and glues in the target. Comparing two outputs after another shift does not automatically give a comparison relative to their ends. A further shift kills the two path discrepancies. The note then passes from lax diagrams to the actual pullback, using reflection of invertibility in every dimension.
3. *Cut one reduces to a single source comparison* gives the implication from the last row to the entire table. For the lifting rule alone it suffices that $H_T$ have a section. The stage construction already gives the section once restricted to the source telescope. A detection statement for preserving maps of **cartesian** fibrations would suffice for the lifting rule. The question gives the corresponding statement for cocartesian fibrations.

## 2. A consequence for the globe tests

At cut one $t$ compares $T$ with the desired low core correctly on all ordinary globes, with their groupoid parameters and mapping spaces. Also every such globe of $T$ lifts through **grade zero**.

Here are details. For a groupoid $G$ and $y:G\to Y$ use the zero-globe evaluation to obtain $x:G\to X$ and $ax\simeq y$. The comparison
$$
                     X\longrightarrow X\times_Y T
$$
is an equivalence over $X$ by (2) of the absorption note. Pull back along $x$. The space of lifts of $y$ is contractible. Thus $t$ induces an equivalence on groupoid-parametrised points. For a positive globe with specified poles, choose lifts of the poles in $T$ and represent the first by $qx$ as above. Taking the fibre of $H_X$ at these data gives the whole fixed hom in $T$ as the fixed hom in $Y$ restricted to equivalence arrows. For a $j$-globe this tests the remaining $D^{j-1}$ in the fixed hom, by the suspension quotient. The restriction holds for any passing globe since evaluation at each groupoidal point of the smaller globe gives an arrow of the original parameterised globe. Conversely a lift passes by $L_1(t)$. This gives the mapping-space comparison on globes by taking fibres over the poles.

For a globe of $T$, evaluate its image in $Y$ using $A_0$. This makes a lift of that same image in $T$ through $A_0$. The comparison just proved identifies the two lifts. Here the globe-family assumption of the question supplies the corresponding evaluation at each ordinary grade. No coherent choice of lift across all maps of globe diagrams is asserted.

In particular even the diagonal $T\to T\times_Y T$ is already an equivalence when tested by groupoid-parametrised globes. This is not a proof that it is an equivalence of objects. It has not been established that the diagonal is monic or a map between suitable cocartesian fibrations over a common base. The same caveat applies to using only agreement of diagrams on globes.

## 3. Scope

The calculation of the source of $c_X$ in §6 of the absorption note works at every cut. The argument that $1_T$ passes at cut $d$ works given the earlier lifting rules. The inverse of $H_X$ above uses a constructor on a **single arrow** with two given endpoints. The higher constructor instead asks for an entire $d$-boundary. I do not get the higher comparisons or a general term for the high cores by that argument.

The accompanying Python script checks independent grade changes, path discrepancies in one-object groupoids and variance in finite monoids. The results are 2,304 grade cases, 5,832 pairs of end-path choices including 5,184 needing correction, and 8,771 instances of the two dual factorisation tests. These are finite checks of auxiliary calculations. The universal arguments are by hand.

## 4. Connection with the new source-variable argument

*A finite use of the source-variable result* gives an alternative reduction by retracting (4) from one comparison of outgoing commas. In the stronger setting of *The source variable by fibrewise localisation*, §§1 and 3, that comparison holds. This settles all four rows **under those additional hypotheses**. The note specifies the two inputs used and the difference between the two sets of assumptions.
