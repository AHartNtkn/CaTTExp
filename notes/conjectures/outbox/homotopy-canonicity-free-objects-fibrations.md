# Why global sections preserve the base changes needed for descent

Companion to *Homotopy canonicity for free objects*. The issue here concerns **finite** marks. In a category with the semantic universal properties, preservation of limits by a representable already takes care of the pullbacks in this argument.

Write $G$ for the presented hom out of the terminal object, and $V$ for coinductively complete higher categories. Write $D$ for comparisons allowed at a marked input, and $\simeq$ for equivalence in a presented hom. In particular a $D$ comparison comes with terms for the inverse and the laws. We use pasting, whiskering and reversing such comparisons. We never infer membership in $D$ from existence of a reversal tower. We write composites in function order.

## 1. The claim and the data used

For a cocartesian or cartesian fibration $p:E\to B$ and any $F:A\to B$, the canonical map

$$
 G(A\times^D_B E)\longrightarrow GA\times_{GB}GE                         \tag{1}
$$

is an equivalence. Moreover $Gp$ is a fibration of the same variance, the specified lifts give distinguished lifts, and strong maps induce strong maps. The superscript on the left specifies the **rule** for making a pullback. The right hand side is computed in $V$.

Here is the lifting formulation of fibration used in the proof. It spells out which universal properties have to hold with finite inputs. At each stage use the analogous formulation with the prescribed variance in the homs. For a cocartesian stage use the following data.

* Given $a$ over $x$ and $u:x\to y$, take a distinguished $f_u:a\to b_u$ over $u$. All identifications with specified projections are in $D$. The identity is distinguished and composites of distinguished arrows are distinguished.
* For $z$ over $w$ write $H_t(a,z)$ for the **represented marked fibre** of the hom map at $t:x\to w$. Its objects are $k:a\to z$ with a $D$ comparison $pk\cong t$. Use its own vertical cells, including their comparison with the fixed base. For $v:y\to w$ the factorization equivalence is
  $$
     (-)f_u:H_v(b_u,z)\simeq H_{vu}(a,z).                              \tag{2}
  $$
  Equivalently, before fixing $v$, the universal square for $f_u$ represents triples $(k,v,pk\cong vu)$ with the comparison in $D$. Use the equivalence at all cell levels, with specified boundary. In particular two factorizations of the same input are compared **in the fibre**.
* The hom map $q:E(a,z)\to B(x,w)$ is cartesian, with the hom clauses repeated, and whiskering preserves distinguished lifts in the homs. At a cartesian stage reverse arrows and use the dual factorization.

These are the usual hom pullback and whiskering clauses for a fibration, with each universal construction read in the given theory. For the adjunction formulation, take the hom from $(a,u)$ to the image of $1_z$ under restriction from the pseudo arrow object to the pseudo comma. On the comma side this is $(k,v,pk\cong vu)$. On the arrow side it is $(k,l,k\cong l f_u)$. The latter forgets to $l$ by inserting the composite and its identity comparison as inverse. Fixing $v$ gives (2). Only the unit, the factorization comparisons, the laws and the indicated squares need marks. Composition of lifts follows by iterating factorization, and the identity case is the identity factorization. This argument takes place **before** applying $G$. It does not identify the global sections of a marked arrow object with all pseudo squares.

We use two elementary consequences of the cell rules.

1. The global sections of a fixed-end hom object give the hom in global sections. One can use the universal cell with both ends prescribed. In a presentation with auxiliary ends and marked identifications, paste those identifications and their inverses onto the middle cell. Inserting the fixed ends with identity comparisons is inverse by cancellation. For a higher cell the ends are fixed on its boundary, and the same operation pastes the supplied comparison on its two sides. This gives the inverse at every relative boundary. The argument uses that the middle cell is **unrestricted**.
2. Between two represented objects $(a,e,\epsilon)$ and $(a',e',\epsilon')$ of the left side of (1), the hom has the marked pullback presentation on the two homs. In the convention $\epsilon:pe\cong Fa$ its entries are $i:a\to a'$, $j:e\to e'$ and
   $$
       pj\cong (\epsilon')^{-1}(Fi)\epsilon.
   $$
   Indeed the square in the pullback rule has the comparison $\epsilon' (pj)\cong (Fi)\epsilon$. Paste the specified inverse on the left. Pasting back and using the two laws in $D$ undoes this at every relative boundary. For a higher transfor the new top entry is again a marked comparison between the pasted boundaries. This is also a proof by the representing property, with the endpoints fixed throughout. It leaves the hom map of $p$ unchanged.

In particular (2) gives an equivalence on applying $G$ to the two **fibre objects**. Nothing here says that either is the semantic fibre. In what follows suppressed unitors and identifications of lift boundaries are the ones just described. With non-strict projections one works with objects equipped with the indicated $D$ identifications, conjugating the base input by them. For instance the input for a lift starting at $b_u$ is $v$ precomposed with $pb_u\cong y$. No equality of raw composites is used.

## 2. An elementary coinduction principle

In a collection of objects of $V$, a family of arrows is made of equivalences if each has left and right inverses with cancellation cells in the family. Include homs in the collection. The cancellation cells may also be obtained from family members by functors, whiskering, composition and insertion of known equivalences, up to equivalence. Indeed close the family under these operations and known equivalences. For a composite paste the two cancellations in reverse order of the factors being undone. For a functor apply it to the inverse data and paste its composition and identity comparisons. For replacement along an equivalence paste that equivalence or its inverse onto the corresponding side. By induction on the finite construction the enlarged family satisfies the ordinary postfixed-point test. Coinductive completeness proves the assertion. This test works with separate left and right inverses.

Representatives of the input arrows, their inverses and their higher cancellation cells can be taken with the indicated syntactic boundaries by the presentation hypothesis in the question. At each step one uses essential surjectivity at that boundary. Replacing a witness by an equivalent one preserves the property of being an equivalence. These choices do **not** turn witnesses into $D$ comparisons.

## 3. Equivalences between base arrows act by equivalences in the represented fibres

This step avoids a circular appeal to preservation of fibrations. For $u,v:x\to y$ and $\alpha:u\to v$, use the **cartesian** hom map $q:E(a,b_v)\to B(x,y)$ to take a lift

$$
              t_\alpha\longrightarrow f_v
                    \quad\text{over }\alpha.
$$

Factor $t_\alpha$ by (2) to get $c_\alpha:b_u\to b_v$ over $1_y$, with $c_\alpha f_u\cong t_\alpha$ over $u$. Thus $c_\alpha$ is an arrow of the represented fibre $E_y$. The factorization only reads the comparison of $qt_\alpha$ with $u$, supplied by the lift. It does not read a mark on $\alpha$. Allow every choice of the two distinguished arrows. At cartesian stages use the dual construction with common target.

Here are three calculations in global sections of the represented fibres.

* Using the same lift at both ends, $c_1\simeq 1$ by identity factorization.
* For $\beta:v\to w$ use $c_\beta$ to postcompose the lift over $\alpha$. It stays cartesian by the whiskering clause. Its target identifies with $t_\beta$ by factorization. Composing with the lift over $\beta$ gives a cartesian lift over $\beta\alpha$ with source identified with $c_\beta c_\alpha f_u$. Uniqueness over $u$ and (2) give $c_{\beta\alpha}\simeq c_\beta c_\alpha$ in the fibre. The comparison used to identify the middle ends is the factorization comparison with its specified base law.
* For $\delta:\alpha\to\beta$ between parallel cells, apply **the same construction one hom deeper**, at the cartesian stage $q$ and common target $f_v$. Its two lifts are precisely the arrows from $t_\alpha,t_\beta$ to $f_v$. Its vertical comparison is an arrow between $t_\alpha$ and $t_\beta$ in $H_u(a,b_v)$. Applying the inverse of $G$ of (2) gives the corresponding cell between $c_\alpha$ and $c_\beta$ in the fibre over $y$. Explicitly, the next hom lift changes the base of the arrow from $t_\alpha$ to $f_v$ along $\delta$, and cartesian factorization through the lift over $\beta$ leaves the vertical arrow $t_\alpha\to t_\beta$. The dual computation reverses the indicated variance. Both orientations of an invertible input are available.

Apply §2 simultaneously to all $c_\alpha$ for which $\alpha$ is an equivalence in the presented base, at every depth and in both variances. Use $c_{\alpha^{-1}}$ for the inverse. The first two calculations reduce the cancellations to comparisons between $c_{\alpha^{-1}\alpha},c_1$ and between $c_{\alpha\alpha^{-1}},c_1$. The third calculation gives them as functor images of family members for the cancellations of $\alpha$. Hence every such $c_\alpha$ is an equivalence **in the represented fibre**. In particular its image in the total object is an equivalence.

## 4. Distinguished lifts over equivalences

Now apply §2 a second time, to all distinguished lifts over equivalences. First take a distinguished $r:a\to a'$ over an endomorphism $w$ equivalent to $1_x$. Compare $r$ with $1_a$ using $w\to 1_x$ and $1_x\to w$ from the equivalence. The construction of §3 gives

$$
                  k r\longrightarrow 1_a,\qquad l\longrightarrow r
$$

up to the factorization comparisons, where $k:a'\to a$ and $l:a\to a'$ are vertical equivalences by §3. The displayed cells are hom lifts over equivalences, hence members of the **second** family up to known equivalences. The composition calculation in §3 and the cancellations of the base equivalence give $kl\simeq 1$ and $lk\simeq 1$. Thus there are cells **both ways** between $kr$ and $1$, and between $rk$ and $1$, in the closure of §2. For $rk$ one may whisker by $k$ and its known inverse. This does not assume that the hom lifts in the display have already been inverted.

For a general distinguished $f:a\to b$ over an equivalence $u$, lift an inverse starting at $b$ to $g:b\to a'$ and lift $u$ again starting at $a'$ to $h:a'\to b'$. Apply the preceding paragraph to $gf$ and $hg$. Write $k:a'\to a$ and $m:b'\to b$ for the resulting vertical equivalences. We have $kgf\to 1_a$, $gfk\to 1_{a'}$ and comparisons both ways between $mhg$ and $1_b$. The other cancellation for $kg$ is the paste

$$
        fkg\longrightarrow mhg fkg\longrightarrow mhg\longrightarrow 1_b.
$$

The middle step uses $gfk\to 1_{a'}$. All three steps lie in the permitted closure. Reverse arrows for a cartesian stage. Section 2 proves that the distinguished lifts in question are equivalences. In particular we did not have to assume that $a'=a$ or that a tower over the base can be substituted into a marked slot.

## 5. Base change, then the hom formula

For essential surjectivity in (1), take $(a,e,\xi:pe\simeq Fa)$ on the right, using representatives at the two ends. Choose a representative of $\xi$ at those ends. Lift it from $e$, or lift its inverse into $e$ in the cartesian case. Section 4 makes the total arrow an equivalence. The new endpoint comes with the **lift's own** comparison in $D$ to $Fa$. Together with $a$ it gives a legal input to the marked pullback rule. The resulting point maps to the original triple up to equivalence, with the required path of comparisons supplied by the projection law of the lift.

For a prescribed pair of representatives the hom comparison is (1) for the next hom map by §1, with the other map conjugated by the supplied boundary comparisons. It has the same essential surjectivity. Iterating proves essential surjectivity at each finite globular boundary, which detects equivalences in $V$. This proves (1).

Apply (1) to the hom map $q$ in the universal square for $f_u$. Using §1 gives

$$
 GE(b_u,z)\simeq GE(a,z)\times_{GB(x,pz)}GB(y,pz).
$$

Consequently the chosen arrow really is cocartesian in $GE$. There are lifts for all inputs up to equivalence by representation with fixed ends. Repeat at every hom and use whiskering of the chosen lifts. Any other distinguished lift is equivalent to a chosen one over its input by the universal hom square. This also proves preservation by strong maps. For a strong higher cell the mixed comparisons at the chosen lifts have the required invertibility by its clauses at the corresponding hom depths. Transport gives the test at every distinguished cell.

All comparisons in (1) are the canonical ones induced by the projections. Pasting two base changes therefore gives the comparison for their composite. Inverting these equivalences coherently requires no functorial choice of representatives in §§2–4. Those choices were used only to prove that the canonical maps are equivalences.
