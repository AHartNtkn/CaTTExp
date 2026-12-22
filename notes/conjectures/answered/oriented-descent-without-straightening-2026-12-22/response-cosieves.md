# Cosieve pushouts and exponentiability over the walking arrow

This proves both statements in the presentation of coinductive higher
categories as categories enriched in higher categories for the cartesian
product. It uses the cartesian-closed enriching category and the enriched
two-sided bar construction. The proof uses neither straightening nor an
object that classifies fibrations. The needed enrichment is part of the
model here. The argument does not derive that model structure from the
finite axioms in the question.

Write \(V=\mathrm{Cat}_\omega\), regarded as the enriching
\(\infty\)-category. Write \(\operatorname{Map}\) for spaces of maps and
\(H(x,y)\) for a \(V\)-valued hom. Use completed enriched categories
throughout. One can construct the categories below on their prescribed
object spaces before completion. Equivalences cannot cross the two
fibres over the arrow, so if the endpoint categories are already
complete, the assembled category is complete too. For the fixed-point
presentation and cartesian closure, see §§3–4 of
[The Oriented Freudenthal Suspension Theorem](https://arxiv.org/html/2610.38949v1).
For the coherent enrichment and relative tensor product of bimodules,
see [Gepner–Haugseng](https://arxiv.org/abs/1312.3178) and
[Haugseng, Bimodules and natural transformations](https://arxiv.org/abs/1506.07341).

## 1. Categories over the walking arrow

Let \(I=(0\to1)\). The data for an enriched category over \(I\) are
its two fibres \(A,C\) and the bimodule \(M(a,c)=H(a,c)\). Its actions
are induced by precomposition in \(A\) and postcomposition in \(C\).
The reverse homs are initial. In a composable string, the object
colours are weakly increasing. There is either no change of colour or
exactly one. In the first case the composition operations are the
category operations of a fibre. In the second case they are the
bimodule operations, with any number of inputs on each side of its
single mixed factor. The coherent associativities and units in the
enriched nerve are precisely the associativities and units for those
operations. This gives the inverse construction of the category over
\(I\) from the bimodule data.

The same description applies to maps and their mapping spaces. Over
fixed endpoint maps they are maps of bimodules into the restriction of
the target bimodule. One can also map into a category without a given
map to \(I\). For fixed endpoint maps \(a:A\to R\) and \(c:C\to R\)
the same description uses \(R(a-,c-)\). Only strings in the **source**
need the two-colour constraint. In particular the mapping-space
description includes coherences for the actions, even when the
endpoint maps are allowed to vary.

## 2. Pushout

Let \(Z\to I\) have lower fibre \(A\) and upper fibre \(X\). This is the
cosieve convention in the question. Let \(f:X\to Y\). Give \(Y\) the
constant colour \(1\) and form the pushout over \(I\). Put
\(M(a,x)=Z(a,x)\). Define

\[
        P(a,y)=\int^{x\in X} M(a,x)\times Y(fx,y)
\]

with the cartesian-enriched interpretation of the coend. More explicitly,
this is the realization of the two-sided bar. Its \(n\)-th term runs
over strings \(x_0,\ldots,x_n\) of objects of \(X\) and has integrand

\[
 M(a,x_0)\times X(x_0,x_1)\times\cdots\times
 X(x_{n-1},x_n)\times Y(fx_n,y).
\]

The indexing here uses the object space of \(X\), with transport along
equivalences of objects. Inner faces compose \(X\)-homs and the outer
faces use the two actions. Units give the degeneracies. Product
preserves the realizations in either variable, so the \(A,Y\) actions
descend to \(P\).

For every \((A,Y)\)-bimodule \(L\), restriction along
\(m\mapsto[m,1_{fx}]\) identifies maps \(P\to L\) with maps
\(M\to L(-,f-)\) of \((A,X)\)-bimodules. In the other direction, a
map \(M\to L(-,f-)\) sends \((m,g)\) to the action of \(g\) on the
image of \(m\). For the higher terms of the bar, act using the images
of the entire \(X\)-string followed by \(g\). This respects faces and
degeneracies. The unital free right \(Y\)-action has the unit insertion
as the extra degeneracy of its augmented bar, so this is an equivalence
of mapping spaces of modules, including the action coherences.

Give \(T\) endpoint fibres \(A,Y\) and mixed module \(P\). For a test
category \(R\), fix \(a:A\to R\) and \(b:Y\to R\). A map from \(T\)
with these endpoints is a module map \(P\to R(a-,b-)\). The equivalence
above identifies it with a map from \(Z\) with endpoints \(a,bf\).
Taking the space of choices of \(a,b\) gives the pushout mapping space
into \(R\). This proves \(T\simeq Z\amalg_X Y\) over \(I\) and in the
ambient category. Its homs are the given homs within \(A\) and within
\(Y\), the initial homs from \(Y\) to \(A\), and \(P(a,y)\) from \(A\)
to \(Y\). The construction works for an arbitrary \(f\).

The local ingredient used here is extension of a mixed bimodule along
one endpoint by the two-sided bar. Exponentiability of maps to \(I\) is
a broader colimit-preservation property.

## 3. Every map to the walking arrow is exponentiable

Let \(Z=(U,V_1,N)\to I\) be arbitrary, where \(U,V_1\) are the fibres
and \(N\) is the mixed module. For \(W\to Z\), write \(W_0,W_1\) for
the two fibres of \(W\to I\). Construct \(D\to I\) as follows.

* Its endpoint categories \(D_0,D_1\) are the categories of sections
  of \(W_0\to U\) and \(W_1\to V_1\). These exist by cartesian
  currying and a fibre over the identity in the functor category.
* For endpoints \(\alpha,\beta\), its mixed hom represents the
  \(V\)-object of \((U,V_1)\)-bimodule sections of
  \[
       W(\alpha-,\beta-)\longrightarrow N
  \]
  given by \(W\to Z\). To see representability inside \(V\), test with
  \(L\in V\). Such a test consists of module maps
  \(L\times N\to W(\alpha-,\beta-)\) over the projection to \(N\).
  The module-map conditions are the limit of the internal-hom
  objects for the operations on strings in \(U,V_1\). A typical term
  is the internal hom from a product of homs of \(U\), one \(N\)
  factor, and homs of \(V_1\), into the corresponding \(W\)-hom.
  Currying takes the \(L\) product out of each condition. The fibre
  over the specified projection is another limit in \(V\).
* The actions on the mixed homs are precomposition and postcomposition
  using the evaluation maps of the endpoint section categories.
  Naturality in the endpoint categories ensures these actions respect
  the \(U,V_1\) actions and the projection to \(N\).

For \(K=(A,C,M)\to I\), the pullback \(K\times_I Z\) has endpoints
\(A\times U,C\times V_1\) and mixed module
\((a,u;c,v)\mapsto M(a,c)\times N(u,v)\). To map it to \(W\)
over \(Z\), curry the endpoint maps into \(D_0,D_1\). Then curry the
mixed-module map to the mixed hom of \(D\), using \(L=M(a,c)\).
Compatibility in \(a,c\) is exactly compatibility with the actions
of \(D_0,D_1\), and compatibility in \(u,v\) is imposed by the
section condition defining that mixed hom. Evaluation gives the
inverse. This is natural in \(K,W\) and gives

\[
        \operatorname{Map}_{/Z}(K\times_I Z,W)
        \simeq
        \operatorname{Map}_{/I}(K,D).
\]

Thus pullback along \(Z\to I\) has a right adjoint. In particular it
preserves the pushouts used in the walking-arrow calculation. The
construction uses section categories of specified maps and internal
homs with specified targets throughout.
