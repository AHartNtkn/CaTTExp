# Homs of an internal telescope, with both poles varying

I use the eight items of the second revision of round six. Two facts used below are the total-space colimit lemma stated under cut one in the question and the internal arithmetic of its grid lemma. For the former see *The source variable by fibrewise localisation*, §§2–3, <https://github.com/AHartNtkn/CaTTExp/blob/73fa6729b0fef933b56fdd6818f72a6014ffa8e7/notes/conjectures/outbox/truncation-from-homs-at-points-source-variable.md>. Only its finite graph case as supplied in the question is used. For the latter see *Synchronising two internal sequences*, §§1–3, <https://github.com/AHartNtkn/CaTTExp/blob/6c327faffc4dc558b8ecd959e4db2d6c02e214bb/notes/conjectures/answered/invertibility-cores-definability-r5-grid-2026-12-22.md>.

Write $q:X\to T=Q(X,i)$ for an arbitrary graded telescope. Here $Q$ is the pseudo coequaliser of the identity and the shift. All comparisons below use its specified path. There is no passing hypothesis in this note.

## 1. Two rules for computing colimits

For maps $u:U\to C$ and $v:V\to C$ write $u\downarrow v$ for the lax comma, with arrows from $u$ to $v$. It preserves finite pseudo graph colimits separately in its two inputs in the slice. In $v$ this is item 7 for the projection of $u\downarrow C$. In $u$ use item 8. The free cocartesian fibration $u\downarrow C$ preserves these colimits into fibrations with preserving maps, and taking the total after pullback along $v$ preserves them by the total-space lemma. In particular one can impose an arbitrary coefficient on the **target** in the latter calculation.

We use the following triangle calculation repeatedly. All indices are internal. Suppose $P_{n,m}$ is given on $n\le m$, with a vertical transition increasing $m$ and a horizontal transition increasing $n$ when $n<m$, and invertible squares. Take the colimit with both transitions and their squares. It is
$$
                  Q(P_{m,m},\ \text{vertical then horizontal}).       \tag{1}
$$
For fixed $m$ the row coequaliser is its last vertex. To see this internally, truncate the row at a free cutoff $c\le m$, retaining $m$ and any other coefficients. The test that the last inclusion is an equivalence on the total for all $m\ge c$ is a relative map test at $c$ by item 4. At zero it holds. For $c+1$, restrict the old test to $m\ge c+1$ and paste the last edge by a pseudo pushout along the old last vertex. This gives the induction by the full restriction of $N$ and initiality. Specialise to $c=m$. All changes of grade here use groupoidal base change. The vertical edge on the row colimit is the path in (1) because the old last vertex in the next row has one edge left.

Alternatively first take the vertical telescopes on $m\ge n$. The horizontal edge domains have telescopes on $m\ge n+1$, with one fewer vertex. Their map to the first telescopes by inclusion is an equivalence, by pasting a single initial edge. These two descriptions agree by mapping out. One specifies vertex maps, the two sets of paths and one homotopy around each square. This explains the comparison on the diagonal even for nontrivial square data. Notation with differences $m-n$ uses the splitting $m=n+k$, by induction on $n$ from $N=1+N$.

## 2. A fibration over the whole target

We prove the following stronger version of the computation on points. Over pairs of stage objects $x,y$ of grades $r,n$, the object of arrows $qx\to qy$ is computed by advancing both to $m\ge r,n$ and taking the telescope of arrows there. For the use below we need the formula as an object over both variables, with restriction to **equal grades**. We will not pull a telescope back along an arbitrary map of the pair of variables.

Here is the construction. With $n\le m$ take the object $P_{n,m}$ of
$$
 x\in X_r,\quad r\le m,\qquad y\in X_n,\qquad
                 f:i^{m-r}x\longrightarrow i^{m-n}y\quad\text{in }X_m .
$$
The variable $r$ is summed inside this formula. All variable-arrow expressions are lax cotensors with the indicated pullbacks. In particular this is the restriction of the free outgoing comma on the sources advanced to $m$, along $i^{m-n}$ on the targets. It is cocartesian over $y$. The statement with a varying grade is obtained by taking the total with the discrete grade labels. Equivalently take the free comma into $X$ on the map $(x,m)\mapsto i^{m-r}x$, and pull back along $(y,m)\mapsto i^{m-n}y$. Forgetting the extra discrete index over $y$ is cocartesian too. Its lifts keep that index fixed, and the hom calculation has only the matching-index summand.

Vertically apply $i$ to $f$. Horizontally replace $y$ by $iy$ and leave $f$ unchanged by the iterate comparison. Both maps preserve universal cells over the corresponding target maps. They are the maps of outgoing commas induced by a functor on the crossing object and the indicated source and target maps. In the vertical map the inclusion on the source index keeps $x$ fixed. The off-base side and the mixed filler of a universal cell stay invertible. This also follows from the comma calculation in *Outgoing lax commas with a variable source*, §1, <https://github.com/AHartNtkn/CaTTExp/blob/6f45371bc1e04f69c0a88eeaf56f0877993ba75c/notes/conjectures/outbox/invertibility-cores-exactness-r6-outgoing.md>.

The iterates here and below are internal. Recurse in the groupoid of endomorphisms of $X$ over $T$, with their grade maps, by left multiplication by $i$. The unit and the successor path give $qi^k\simeq q$. Right multiplication by $i$ and precomposition by successor solve the same recursion starting from $i$, giving the commutation path over $T$. Its successor compatibility is the square for the horizontal and vertical transitions. For a further base use the path of $q$ in that slice. These are recursions into cores of cartesian exponentials and pullbacks. The same construction for addition gives the grade maps.

Take the vertical colimit $E$ over $X$ in cocartesian fibrations. The total-space lemma computes the underlying telescope, also after any target base change. For the horizontal edge we have
$$
 E\ \xleftarrow{\sim}\ Q_{m\ge n+1}P_{n,m}
           \ \xrightarrow{\sim}\ i^*E .
$$
The first map deletes an initial vertex in the sense of §1. The second identifies the diagrams term by term, since advancing $iy$ to $m$ is advancing $y$ to $m$. These statements include $r\le m$ throughout. Descent gives a cocartesian fibration $\bar E$ on $T$. There is a preserving comparison
$$
                    \bar E\longrightarrow q\downarrow T              \tag{2}
$$
by applying $q$ to $f$ and using the two iterate paths. It remembers $x$. The paths for this last assertion glue on the totals by pseudo base change.

## 3. Verification by the free property

For any cocartesian $F\to T$, compute the space of preserving maps $\bar E\to F$. By descent and the vertical colimit it consists of preserving maps on the $P_{n,m}$ over $qy$ with vertical and horizontal paths and their square homotopies. For the horizontal path use the common tail in §2. This description is on the total index objects, so it includes the compatibilities for variable indices.

In each row restriction to the final vertex is an equivalence on these data before imposing the vertical comparisons. Indeed the underlying maps are recovered by (1)'s row calculation in the slice over $T$. A preserving last map restricts to preserving maps throughout the row. The composite to the last vertex is induced by $y\mapsto i^{m-n}y$ and keeps the crossing and source. It is a preserving map into the pullback of that last comma. Conversely preservation includes the last vertex, and is a property of maps. The identical row calculation on the domain of the vertical edges leaves the comparison along the diagonal route of (1). Thus we need just the preserving maps on
$$
       P_{m,m}=\big((x,m),\ r\le m\mapsto i^{m-r}x\big)\downarrow X
$$
with the target grade $m$ understood, and the diagonal compatibility. In this formula summed over $m$ the target grade is forced by the arrow. By item 8 these maps into $q^*F$ are maps from $(x,m)$ to $F$ over $qi^{m-r}x$. The diagonal comparison restricts on identities to the successive comparison of those maps, since $i$ sends an identity to an identity. Using the iterate paths the base is $qx$. Write $m=r+k$. The resulting mapping problem is just a map from $X$ over $q$ into $F$, because $Q(X\times N,1\times s)\simeq X$. This last equivalence follows by recursion with prescribed zero and identity endomap, and cartesian closedness.

The composite of precomposition by (2) and this calculation is restriction to identities, as is seen at $m=r$. The free property proves (2) is an equivalence. In particular the equivalence is the specified comparison over the source $X$ as well.

## 4. The form used in the induction

Put $S=X\times_N X$, and use $k$ as an independent grade. Then
$$
 H_k=\{(x,y)\in S,\ i^kx\longrightarrow i^ky\text{ in } X\},
 \qquad H=S\times_{T\times T}[I,T].
$$
We have proved
$$
                         Q_k H_k \simeq H .                           \tag{3}
$$
Indeed restrict (2) over the target $X$ by descent and select $r=n$ in the vertical colimit. This selects a coproduct summand on the two grades, a groupoidal change of index. Now $m=n+k$. The comparison commutes with advancing $x,y$ once and dropping the first term of the tail, by its formula on arrows. No assertion about general exactness of pullback has entered (3).
