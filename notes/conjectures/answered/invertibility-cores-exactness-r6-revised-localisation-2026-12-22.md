# A finite use of the source-variable result

The new argument in *The source variable by fibrewise localisation*, in particular §3, <https://github.com/AHartNtkn/CaTTExp/blob/73fa6729b0fef933b56fdd6818f72a6014ffa8e7/notes/conjectures/outbox/truncation-from-homs-at-points-source-variable.md>, has a direct application here. **With the free fibration property and the total-space colimit lemma of that note, all four cut-one comparisons hold.** Only one graph colimit and one choice of coefficient are needed. There is no need to change variance on maps by a bar resolution or to assume a small collection of points. The hypotheses of the cited note differ from those of revised round six.

## 1. A sufficient comparison internal to round six

Use the notation of *Cut one reduces to a single source comparison*. Put $P=B_{TX}$ and let $p:P\to T$ be the source projection. In particular a diagram in $P$ specifies $z$ in $T$, $x$ in $X$ and a lax crossing $f:tz\to ax$ which is an equivalence at points. Write $L(u)=D(u,1_T)$ for the outgoing comma over its target in $T$. A sufficient comparison is
$$
 Q\big(L(q)\times_T P,\,L(i)\times 1\big)
       \longrightarrow L(1_T)\times_T P .                            \tag{6}
$$
The notation $L(i)$ includes the cocone path in $T$. In (6) the fibre product is over the **target** of the new arrow and the **source** of the old crossing.

To see this, for any $u:U\to T$ the map
$$
 U\times_T P\longrightarrow L(u)\times_T P
$$
inserts the identity at $u$. There is a retraction. Given $w$ in $U$, $g:uw\to z$ and $(z,x,f)$, return $(w,x,f\,t(g))$ with first endpoint $uw$. This is defined on arbitrary parameters by composition of lax arrows. It lands in the restriction by $L_1(t)$ and has the right composite with insertion by the unitor. The two maps are natural in $u$ in the slice, including the identifications for $i$ and the cocone. In particular the retraction on a diagram with transported source uses precisely precomposition by the image of the transport. Thus the comparison (4) is a retract of (6) in the arrow category. This argument works already under the revised round-six assumptions. It does not require that $P\to T$ admit cocartesian lifts.

## 2. Exactly where a stronger axiom can be used

Let $F_T$ be the category of cocartesian fibrations over $T$ with maps preserving all universal cells. Write $U_T$ for its forgetful functor to the slice. Suppose the following two facts hold.

* The outgoing comma is left adjoint to $U_T$ on the objects used here. More precisely, mapping from $L(q)$ and $L(1_T)$ by preserving maps into any $E$ of $F_T$ computes mapping from $q$ and $1_T$ into $U_T E$ in the slice by restriction at identities, naturally for the two legs and their cocone.
* On the diagram $L(q)\rightrightarrows L(q)$ with legs identity and $L(i)$, the functor $E\mapsto U_T E\times_T P$ to total objects preserves the pseudo coequaliser.

Then (6) is an equivalence. Indeed $1_T$ is the pseudo coequaliser of $1,i$ on $q$ in the slice over $T$ by the defining cocone. Mapping out and using the first fact identifies $L(1_T)$ with the coequaliser in $F_T$. The second fact gives (6), with the correct comparison. The retract gives (4), so §§1–2 of the remaining-comparison note give the rest. In particular this argument avoids commuting a colimit with a full restriction on equivalence arrows.

In the setting of the cited note, the first fact is the free property in its §1 and the second follows from its §3, formula (2), with $S=T$ and coefficient $p$. The parallel pair can equally be written as the pushout of the pair map out of two copies of the common domain against the fold. Thus only coproducts and a pushout are involved in this application.

The cited §3 uses **fibrewise localisation** of a cocartesian fibration at a family of vertical arrows stable under transport. In particular the localisation remains a fibration and its underlying pushout pulls back along arbitrary maps to the base. Round six grants localisation of arrows in item 6. Its item 7 grants pseudo base change along a cocartesian fibration. Neither statement directly supplies that pullback of the localisation along $p$. Also the calculation of preserving endomorphisms in the outgoing note only gives a uniqueness result into the same comma. The full free property needs existence for other fibrations. I have not deduced these extra inputs from round six. Hence the result in §2 here is conditional for that question.
