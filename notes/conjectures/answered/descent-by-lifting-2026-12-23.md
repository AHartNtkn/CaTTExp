# Descent by lifting the gluing cell

**To glue two families, say how to transport from one to the other across the overlap.** If the gluing can be reversed, the transport must be reversible too.

## Proposed text for §7

### Families

Let $p:E\to X$. Given $e$ in $E$ and $f:p(e)\to x$ in $X$, we want to transport $e$ to an object over $x$. The first step is to choose an arrow out of $e$ over $f$. A uniform choice amounts to a section of

$$
d_p:\operatorname{Arr}(E)\longrightarrow (p\downarrow X),
\qquad (a:e\to e')\longmapsto(e,\,p(a):p(e)\to p(e')).
$$

Here $p\downarrow X$ is the object of pairs $(e,f)$ and $\operatorname{Arr}(E)$ is the object of arrows of $E$.

Why ask for more than a section? Over a point a section could choose the arrow to $1$ for each object of $0\to1$. Transport along the identity should leave each object where it is.

Write $u\downarrow E$ for the comma object of arrows out of $u$. An arrow $a:u\to v$ is **cocartesian** for $p$ if the following square is a pullback.

```text
             prepend a
  v ↓ E  ────────────────▶  u ↓ E
    │                         │
  p │                         │ p
    ▼                         ▼
 pv ↓ X  ────────────────▶ pu ↓ X
             prepend pa
```

Given $m:u\to z$ and a factorization $p(m)\equiv k\circ p(a)$, the pullback supplies the missing $w:v\to z$ over $k$ with $w\circ a\equiv m$, uniquely up to coherent equivalence. This rules out the choice above, since the identity of $0$ cannot factor through $0\to1$.

> A **family over $X$** is a map $p:E\to X$ with a section of $d_p$ whose selected arrow is cocartesian.

Take the **one generic arrow** selected by the section, with parameter $T=p\downarrow X$. For $u:T\to E$, an entry of $u\downarrow E$ at $W$ is $t:W\to T$ and an arrow $u(t)\to z$ with $z:W\to E$. Thus the square is a pullback of whole objects, including varying arrows and their cells. The section law and the commutativity of the square use $\equiv$.

A **lift** of $f$ is a cocartesian arrow over $f$. The target of the chosen lift gives transport $f_!$. A map of families is a map over the base that takes lifts to lifts. These families are the cocartesian fibrations. Lifting at the target instead gives the cartesian convention.

### Descent

Glue $B$ and $C$ along $j:A\to B$ and $k:A\to C$. Write $i_B,i_C$ for the legs of the pushout $S$ and $c:i_B j\Rightarrow i_C k$ for its gluing cell. Use the lax pushout for a directed cell and the pseudo pushout for an invertible cell.

Give families $E_B\to B$ and $E_C\to C$ and a map $h:j^*E_B\to k^*E_C$ over $A$. For a directed $c$ any such map will do, even one that fails to preserve lifts. For the pseudo pushout give $\mathrm{Inv}(h)$, since transport back along $c^{-1}$ must undo $h$.

> **(effective)** There is a family $G\to S$ restricting to the given families, with transport along $c$ given by $h$.

In other words, the rule supplies the two pullback squares below and lifts $c$ from $b(e)$ to $d(h(e))$ for the generic $e$ of $j^*E_B$. Here we suppress the projections from the restrictions.

```text
          b             d
   E_B ───────▶ G ◀─────── E_C
    │           │           │
    │    □      │     □     │
    ▼           ▼           ▼
    B ────────▶ S ◀──────── C
          i_B         i_C
```

For example, glue two points by an arrow. The input is just a map $h:U\to V$. The lift from $u$ ends at $h(u)$, so an arrow over the generating arrow from $u$ to $v$ amounts to an arrow $h(u)\to v$ in $V$.

---

[Derivation and implementation notes](descent-by-lifting-notes-2026-12-23.md) give the exact section and pullback tests, the construction of $G$ and the translation back to the current rule.
