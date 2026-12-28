# Descent by lifts, derivation and checks

[Proposed §7](descent-by-lifting-2026-12-23.md) for the [kernel summary](../../../spec/kernel-summary.md) at `6cf4a3d1`. This is a paper derivation. I would change how the rule is stated and keep the existing operation symbols as its expansion.

The two uses of pullbacks answer different questions. The one on **arrows** makes transport universal. The ones on **families** ensure that gluing leaves each piece intact. The lift at the gluing cell identifies the transport with the map we put in. No classifier of families or quantification over all parameters is needed.

## 1. A smaller context for the checker

Use $g\circ f$ for $f$ followed by $g$. Write $pa$ for applying $p$ to a cell $a$, and $a_t$ for restriction along $t$. Every displayed identification uses $\equiv$, with the usual moves at its boundary.

Let $I$ be the walking arrow. The arrow object $[I,E]$ has universal arrow $\mathrm{ev}$. The comma $T=p\downarrow X$ has projections $g:T\to E$, $x:T\to X$ and universal cell $f:pg\to x$. The map $d_p$ has cone $(\mathrm{src},p\,\mathrm{tgt},p\,\mathrm{ev})$. For fixed $E,p$ the proposed context is

```text
s : T → Arr(E)       β : d_p ∘ s ≡ 1_T       Inv(χ_p(s*ev))
```

Here $s^*\mathrm{ev}$ denotes whiskering. For **any** $a:u\to v$ between maps $T\to E$, the comparison of the first square is

$$
\chi_p(a): (v\downarrow E)\longrightarrow
(u\downarrow E)\times_{pu\downarrow X}(pv\downarrow X),
\qquad w\longmapsto (w\circ a_t,\; pw).
$$

The matching cell is the composition coherence $p(w\circ a_t)\equiv pw\circ (pa)_t$. So the type of the last entry **does not use $\beta$**. It tests an arrow for universality independently of which base arrow it was meant to lift. This removes the boundary correction from the comparison itself.

These are ordinary cone terms. In particular $u\downarrow E$ is the last structure on
```text
W,  t : W → T,  z : W → E,  m : u ∘ t → z.
```
The lower corners use $X$ in place of $E$. All four corners project to $T$. The square uses their canonical commutativity cell, with the projection cells of the cones understood. There is no freely chosen witness of commutativity. One can take the pullback already expanded as in §2 below.

Counting as on the sheet gives five blocks including $E,p$, down from seven. Since Inv itself expands to two entries, the literal counts are six and eight. The main saving is that a reader can reconstruct the comparison from the square.

## 2. Equivalence with the current Fib context

**The section.** Giving $s$ is giving two maps $u,v:T\to E$ and an arrow $a:u\to v$. Projecting $\beta$ to the comma cone gives

$$
i:u\equiv g,\qquad o:pv\equiv x,\qquad
|o|\circ pa\equiv f\circ p|i|.
$$

The last component is invertible because $\beta$ has type $\equiv$. Conversely these components give $\beta$ by the universal property of the comma. Concretely, move the projected cone of $d_p s$ along the list of comparisons to the identity cone. Both maps are now morphisms from the same cone to the last structure, so (unit) joins them. The comparisons at the entries recover the supplied list. The two directions are inverse up to $\equiv$ by (unit) and (unit-β), also for the arrow object. This is the cone case of [§11, Uniqueness and Cells of cones](../../../spec/kernel-summary.md).

Eliminate the pair $(u,i)$ by path induction, moving $a$ too. What remains is precisely
```text
α := v,    o : pα ≡ x,    ℓ : g → α,    c : |o| ∘ pℓ ≡ f.
```
In the other direction name $\ell$ in the arrow object and use $(\mathrm{refl}_g,o,c)$ with the cone comparison cells. This explains how one section accounts for all four entries. The section law fixes the source up to $\equiv$.

**The pullback.** First expand the right side of $\chi_p(a)$. At $W$ the two factors give
```text
(t, z, m : u t → z)       (t′, y, k : pv t′ → y).
```
Matching in $pu\downarrow X$ identifies $t'$ with $t$, $y$ with $pz$, and the two resulting arrows by an invertible cell. Contract the first two pairs. Thus the pullback has the following single cone, which can serve as its literal definition.
```text
R(a) = (t, z, m : u t → z, k : pv t → pz, r : pm ≡ k ∘ (pa)ₜ).
```
The inverse expansion inserts $t,pz$ and the identity comparisons. The composites contract by induction on the two identifications, including the move of $r$. This works with the projections of the two cones as inputs, hence gives inverse maps of objects. The left side of $\chi_p(\ell)$ is already the sheet's $L$.

With the source normalized, the only difference between $R(\ell)$ and the sheet's $Q$ is the starting point of $k$. Move it from $p\alpha t$ to $xt$ by sending $k$ to $k'=k\circ |o_t|^{-1}$. Move $r$ by the chain

$$
pm\equiv k\circ (p\ell)_t
\equiv k'\circ |o_t|\circ(p\ell)_t
\equiv k'\circ f_t.
$$

The inverse precomposes with $|o_t|$ and reverses that change of boundary. For the round trips, generalize $x,f$ as variables, then contract $c$ and $o$ in that order. The remaining move takes $k$ round the unit comparisons. At $r$ it changes the endpoint of an invertible cell along a path and back. This is the identity up to $\equiv$ by path induction on that path, with $r$ as a dependent parameter. Specialize back to the comma projections. In particular the equivalence $R(\ell)\simeq Q$ carries $\chi_p(\ell)$ to the **specified** map $P$ with its cell from $c$. This is the calculation of [the component of P](../../fibrations-by-lifts.md#1-the-form), with the move done after the comparison. Invertibility of either map gives invertibility of the other.

**Consequences.** The new context inherits [uniqueness in every dimension](../../fibrations-by-lifts.md#2-it-is-a-property-of-e-p-in-every-dimension). Restricting along $b:U\to T$ pulls the comparison back over $T$, since each comma just replaces $t:W\to T$ by $bt$ for $t:W\to U$. This gives the lift at any input $(e,f)$, with all further parameters still free. A map $H:E\to E'$ over a base map preserves lifts exactly when $\chi_{p'}(H\ell)$ is invertible. Apply the same calculation to the image arrow, with its base comparison induced by the square for $H$. There is no need to choose a second section or to compare two sections strictly. Reversing arrows and using arrows **into** an object gives the cartesian version for linear sources in §6.

## 3. What the rule returns

Let $D=j^*E_B$, $F=k^*E_C$ and $h:D\to F$ over $A$, including its invertible comparison over $A$. Let $r:D\to A$ and $e_B:D\to E_B$, $e_C:F\to E_C$ be the projections. The two squares in the proposal include their comparisons over $S$ and give equivalences

$$
B': E_B\to i_B^*G,\qquad C': E_C\to i_C^*G.
$$

The phrase “lifts $c$” means a cocartesian arrow $b e_B\to d e_C h$ over $c_r$ after moving its ends by those comparisons and the cell of $h$. Equivalently, the output comparison over $A$ is

$$
c_!\circ j^*B'\ \equiv\ k^*C'\circ h .
$$

Indeed, the pullback test factors either lift through the other over the identity. The two composites are identities by the same test. Conversely an invertible comparison over $A$ moves the chosen lift to the required target. This concerns the entire parameter $D$. It ties the output to the input $h$ even when many maps have the same domain and codomain.

When $c$ is invertible, lifting its inverse gives inverse transport, which explains the premise on $h$. For a directed cell we have no such requirement. For example, over $A=(0\to1)$ take $E_0=A$, $E_1=A\times(0\to1)$ with their evident projections. The diagonal $h(a)=(a,a)$ takes the generating lift to an arrow with noninvertible second coordinate. It is valid gluing data. Requiring a map of families here would lose this example.

## 4. One construction of the total object

Here is how to expand the proposed rule with the present (effective). Write $J=A$ with both ends the identity for $\equiv$, and $J=A\otimes I$ with its two ends for $\to$. Write $\pi:J\to A$ for the identity or the projection. Form the pseudo colimits of the two rows
```text
 E_B ◀── D ──▶ J ×_A D ◀── D ──▶ E_C
  │      │        │        │       │
  ▼      ▼        ▼        ▼       ▼
  B  ◀── A ──▶    J    ◀── A ──▶   C .
```
The inner maps upstairs insert the indicated end and keep the element of $D$. The outer maps are $e_B$ and $e_C h$. The map between colimits is $q:G\to S$. Maps from the bottom colimit are precisely maps from $B,C$ with the indicated gluing cell. In the directed case the cylinder has $A$ on the left, as required for a lax cell.

* **Invertible cell.** Identify $A\times_A D$ with $D$ and contract the identity legs in the middle. This gives $E_B\sqcup_D E_C\to B\sqcup_A C$. Apply (effective) at $\equiv$. The pushout comparison is the required lift, since an invertible arrow passes the pullback test by invertibility of both horizontal maps.
* **Directed cell.** First glue $D$ to $F$ over the cylinder using (effective) at $\to$. This gives $K=(J\times_A D)\sqcup_D F$, attached at end 1 by $h$. Its end comparisons $D\to 0^*K$ and $F\to 1^*K$ are equivalences. The crossing arrows are lifts by [the derived (glue-tr)](../../descent-one-rule.md#2-the-arrows-e--he-are-lifts).

  Now apply (effective) at $\equiv$ twice, attaching $B$ at end 0 and $C$ at end 1 by these equivalences, using inverses where necessary. Pullback squares paste, so the restrictions to $B,J,C$ are the specified ones. The identification over $J$ preserves lifts by [Lemma E](../../descent-finite-colimits.md#1-notation-and-three-small-lemmas). A lift in the restriction projects to a lift in $G$ by base change. Its two end identifications are the attaching maps, so its target is the prescribed $h$.

  The total is $E_B\sqcup_D K\sqcup_F E_C$. Pasting the pushouts absorbs the intermediate $F$ by composing $h$ with $e_C$, giving the top row.

In particular there is a way to read the rule purely as a comparison about this diagram. For the fixed $q$ it suffices to give the family structure and the two outer pullback squares. These clauses for all spans include the original two instances, so the lift assertion follows by the same derivation. Keep the lift assertion if $G$ is left unspecified.

## 5. Recovering the old rule from the proposed one

Assume only the family, restrictions and prescribed transport of §3. The following uses [universality without descent](../../descent-is-effectivity.md#2-universal-at--without-descent), so there is no appeal to (effective) in this direction.

* At $\equiv$, pull back the pushout along $q$. This preserves the pushout by [last structures with linear sources](../../universality-from-last-structures.md#1-proof). Substitute $B',C'$ and the transport comparison. The resulting equivalence $E_B\sqcup_D E_C\to G$ over $S$ has legs $b,d$.
* At $\to$, take $j=k=1_A$. The base is $J=A\otimes I$. Write $G_0,G_1$ for the restrictions and $t$ for transport. [Proposition 2](../../descent-is-effectivity.md) identifies $(J\times_A G_0)\sqcup_{G_0}G_1\to G$ over $J$ as an equivalence. Its initial leg transports along the identity and its final leg is the inclusion. The comparison $t B'\equiv C'h$ induces an equivalence from the same pushout formed with $E_0,E_1,h$ by applying $B'$ on the cylinder and $C'$ at end 1. The composite has the required legs up to the displayed comparisons.

In both cases move the family structure back along this equivalence over the base. The leg calculation makes the **canonical** restriction maps of the old rule invertible. Merely knowing that the fibres have the right equivalence types would leave this step unjustified. This is the construction in [Proposition E](../../descent-single-rule-soundness.md#1-soundness).

## 6. Checks on the change

* **Over the point.** Both lower corners identify with $T$. The test says that prepending $a$ is invertible. Factoring the identity gives a left inverse of $a$, and uniqueness applied to $a$ gives the other inverse law. Conversely any invertible $a$ passes. Thus the identity section works for every $E$, and the choice in the opening example fails.
* **Finite posets.** For $u\le v$ over $p(u)\le x$ with $p(v)=x$, the pullback says $\uparrow v=\uparrow u\cap p^{-1}(\uparrow x)$. Thus $v$ must be the least object above $u$ whose image lies above $x$, and it must lie over $x$ itself. As a finite check I enumerated all orders contained in the usual orders on $1$ to $4$ elements upstairs and $1$ to $3$ downstairs, and all monotone maps between them. For each candidate I compared the pairs $(z,y)$ with $z\ge u$, $y\ge p(v)$, $p(z)=y$ against the old factorization test on $z$. The tests agreed on all 43,298 candidates across 7,435 maps. This checks the orientation in ordinary posets only.
* **Directed cells remain directed.** For $p=1_X$ choose the universal arrow. Both vertical maps of the test are identities up to the cone identifications. No naturality square is required to be invertible. A purported second lift with a merely directed comparison to the base arrow fails the section law already.
* **Varying parameters matter.** In [test (b)](../../fibrations-by-lifts.md#3-the-three-tests) over the point, the candidate has identity components and a noninvertible idempotent naturality cell $z$ at an arrow $x$. Prepending it sends the distinct fillers $1_x$ and $z$ to $z$ at $W=I$. The test on whole comma objects rejects it. Throughout, $W$ stands on the left in $W\otimes I$.
* **Both cases still carry content.** In spaces the interval collapses, forcing transport to be invertible. In the gaunt model the circle collapses, losing gluing by a nontrivial permutation. See [the independence arguments](../../descent-is-effectivity.md#8-neither-case-contains-the-other). The common statement does not derive one case from the other.

The translations give the same operations up to the indicated cells. They do not give new definitional equalities. Keeping the current expansion preserves the existing downstream terms and avoids any change to the checker. The shorter context in §1 is an alternative if the raw syntax is revised later. [FibData.v](https://github.com/AHartNtkn/CaTTExp/blob/ead440351/rocq/Core/FibData.v) records the existing context. It does not certify this translation.
