# Block comparisons by a common family over the product

S139, first check of [the oriented construction, §4](directed-universe-oriented.md#4-how-much-of-the-coefficient-object-has-to-be-given). This gives a paper derivation of the natural block comparisons using the existing family rules. It does not presuppose a coherent monoidal diagram on Δ. See also [the rigidity argument](directed-universe-rigidity.md).

The issue is naturality **on V**, the underlying (∞,1)-category of small ω-categories. It would be insufficient to exhibit equivalent fibres over Core(V)³. We will compare three families over the whole of V³ by lift-preserving maps.

## 1. A useful presentation of Theorem T

Use [the fibrewise tensor lemma](../../fibrewise-tensor.md) and its [reading, in particular T-1](../../reviews/fibrewise-tensor-check-2026-12-23.md). All the bases S_i below have groupoid homs. Write T_S Y for the free covariant family on Y → S. Its point (y,u) consists of y and an arrow u from its base point. Its projection is the other endpoint. Write η for insertion at the identity, and a_E : T_S E → E for transport in a family E. A preserving map T_S Y → E extending g is a_E after T_S g, uniquely with its restriction. See [the free-family calculation](../../yoneda-kan-and-quotients.md#2-the-yoneda-lemma).

We need just the fixed arities one, two and three. For objects Y_i over S_i there is a map

    c : ⊗ᵢ T_{S_i} Y_i → T_S(⊗ᵢ Y_i),       S = ∏ᵢ S_i.

Its legs are the tensor of the forgetful maps and the tuple of universal base arrows pulled back by the projections. The comma comparison is the one for the product of the base arrows. Equivalently form the comma by pulling back the family of arrows of the (∞,1)-base at their source. This only uses the ordinary product for the base. In particular it does **not** require an interchange inverse between two input categories. The two ways to group c agree after the representing associator: both have exactly those legs in the comma. The same leg calculation gives compatibility with maps over the bases and with η. We use only these individual comparisons.

For a family E_i there is a vertical comparison in its free family

    w_i : T_{S_i}E_i ⊗ I → T_{S_i}E_i,
    (e,u) ↦ ((e,u) → (u_!e,1)).

This is [the w₀ of the Kan pushout](../../reviews/kan-families-without-descent-check-2026-12-23.md#1-the-corners-are-free-fibrations) with the identity base map. In particular it is a whole cylinder over the target of u. Set Y = ⊗ᵢ E_i. Insert w_i in slot i, η in the other slots, and apply c. Call the result r_i : Q_i → T_S Y. The input Q_i is the ordered word of E's with E_i replaced by T_{S_i}E_i ⊗ I. Let Q_i⁰ delete the I and let δ_i : Q_i → Q_i⁰ collapse it. The base map of Q_i factors through δ_i.

Define J(E₁,…,E_n) as the simultaneous pushout of families

    T_S Y  ←  ∐ᵢ T_S Q_i  →  ∐ᵢ T_S Q_i⁰.

Use the free extensions of the r_i on the left and T_S δ_i on the right. Write b : T_S Y → J and h = b η : Y → J. This is a pushout on total objects, is a family and is preserved by change of base, by [Proposition B](../../lost-results-still-wanted.md#22-colimits). In the binary case this writes the localizations in Theorem T with all further transports included: extending r_i freely appends exactly the further base arrows in that formula.

**Mapping test.** A map g : Y → W over S into a family gives a preserving map J → W extending g precisely with factorizations of

    a_W (T_S g) r_i   through   δ_i.

Indeed this is the pushout test after free adjunction on all corners. Throughout this note juxtaposition of maps in formulas means rightmost first. Factorization includes the invertible comparison. Each test is a property: curry on both sides of I, where it asks that an arrow be equivalent to a constant arrow, with the constant value allowed to vary. This uses the full directed index, including inputs on the right of I. In particular no test here asks only that the arrow at each vertex be invertible.

**Fibre calculation.** At s = (s_i) put P_i = E_i ×_{S_i} (S_i ↓ s_i). The fibre of T_S Y is ⊗ᵢ P_i by repeated use of Lemma 1 of the fibrewise tensor note. The comma projections used in taking this pullback are contravariant families with groupoid fibres. The same calculation on the two free corners leaves the I in its original position. In the marked slot the index now consists of (e,u,v) with v ending at s_i. The arrow runs from (e,vu) to (u_!e,v). In each other slot the parameter is the entire P_j. This is exactly the middle-gap computation of T-1, repeated once if necessary.

The map a_i : P_i → (E_i)_{s_i} is transport, with section d_i at the identity. It sends those comparisons to constant cylinders up to equivalence, including their indexed naturality cells, by the lift composition law. Conversely taking v = 1 gives the unit from the identity of P_i to d_i a_i. Thus a test map out of ⊗ᵢ P_i satisfying the i-th relation is equivalent to its composite with d_i a_i in slot i. Apply these comparisons successively in the input order. The full quotient map is consequently equivalent to its composite with ⊗ᵢ(d_i a_i). Since ⊗ᵢ a_i kills the relations and ⊗ᵢ d_i is a section, these maps exhibit inverse equivalences between the pushout fibre and ⊗ᵢ (E_i)_{s_i}. To check the inverse on the quotient precompose with its generating map: the additional factorization data are properties by the mapping test applied to the fibre pushout. This argument also works over the groupoid of tuples s, using the universal commas. In particular the inverse from the tensor of fibres is induced by h on the fibre inclusions. It is not necessary to identify the strict fibre of the bare tensor of totals.

## 2. Comparing a block with a single input

We need one consequence of the binary relations. Write D,G for two families over R,S, W = J(D,G), and b′,h′ for the maps just constructed. Then

    b′ c (id_{T_R D} ⊗ η_G)  ≃  h′ (a_D ⊗ id_G)                (1)

as maps T_R D ⊗ G → W over R × S. The first map is the initial endpoint of b′ r₁. The second is the final endpoint by the unit comparison for c. That entire cylinder factors through deletion of I by the pushout, giving the stated invertible comparison. In the second slot the same argument gives

    b′ c (η_D ⊗ id_{T_S G})  ≃  h′ (id_D ⊗ a_G).              (2)

These are equations of maps with the other directed input still present. They are the reason we can substitute a block.

Take D = J(E,F) over R, the product of the first two bases. Write b_D,h_D for its structure maps. The three-input generator into W is

    g = h′ (h_D ⊗ id_G).

Its free extension is b′ T(h_D ⊗ id_G), by uniqueness with the given restriction. For either of the first two relations r_i of the triple, expand c by grouping the first two inputs. With r_i^D the corresponding two-input relation, the composite with the free extension becomes

    b′ c ((T_R h_D) r_i^D ⊗ η_G)
      ≃ h′ ((a_D T_R h_D) r_i^D ⊗ id_G)
      ≃ h′ (b_D r_i^D ⊗ id_G).

The first comparison is (1), the second is free adjunction. The last expression factors through deletion of the marked I by the inner pushout, tensored with G. For i = 3 the composite is the second relation for W precomposed in its first input by h_D, by the η comparison. It too factors. All equalities here use the associator for the **fixed word of total objects**, available by representation of multimaps in [chapter 8](../../../spec/08-closed-structure.md). No natural associator on the code category has been used.

By the mapping test this gives a preserving map

    J(E,F,G) → J(J(E,F),G).

For the other bracketing use (2) on the last two slots, and the first outer relation on the first slot. Both maps are equivalences. On the tensors of the fibres their restrictions carry the three universal inputs to the same three inputs by the formula for g. More precisely, precompose with the equivalence induced by the three fibre inclusions in §1. The resulting map is the composite of the inner and outer fibre equivalences of §1 and a representing associator. This gives the fibrewise comparison over the core. Apply the fibrewise equivalence test for preserving maps. Thus the span is over the **directed product of bases**.

For the unit take the terminal family over the point in one slot and use the unitor Y → E on total objects. Its free extension is transport in E. The E-relation is killed by the lift composition law, the other by the identity law. The fibre calculation gives the unit equivalence in either position.

## 3. Passing to code functors

Here is the change-of-base detail needed when the inner product itself classifies a composite. For maps of bases S_i′ → S_i and pulled back families E_i′, compose the tensor of the maps E_i′ → E_i with h. This gives a map to the pullback of J over the new base. The universal comma maps send η to η and w_i to the corresponding w_i up to the comparison of the pulled back lifts. Under free extension each new relation therefore factors through the old one, with the new base arrows mapped forward. This is also seen by evaluating free extension on (y,u): first apply h to the image of y and then transport along the image of u. These are comparisons of the universal cylinders, by the pullback lift diagrams. The mapping test gives a preserving map from J of the pulled back families. It is an equivalence by the generator calculation on fibres. The identical argument applies to equivalences of input families over fixed bases.

Write τ : V² → V for the classifier of the binary construction on the universal families, using the factorization through the 2-core. Over V³ the pullback of that binary family by (τ,id) is consequently J(J(E,F),G), with E,F,G the three universal inputs. The analogous statement holds for (id,τ). The span in §2 classifies to a natural equivalence of these functors. The two unit maps classify in the same way. These comparisons lift to V: the parameter bases have groupoid homs, so factorization through the 2-core is an equivalence on the spaces of maps, including their paths.

For the passage to variable lengths, left fold from the unit. Over the discrete pair (r,s) construct the comparison between the fold of a concatenation and the product of the two folds by induction on s. At zero use the right unitor. At the successor whisker the preceding comparison with the last input and apply the associator once. This is recursion in the family of spaces of natural equivalences of the indicated functors, formed by the relative functor object and Core. A one-letter fold identifies with its letter by the left unitor. Fold again over the list of blocks, starting with the empty list. An interval of length zero contributes the zero-letter fold. For successive ordinal maps the blocks in a retained output interval concatenate to exactly the interval for the composite. Apply the comparison to that list and take the product over the output edges. This gives the two block comparisons of §4, with all discrete parameters, including empty output. No higher compatibility of these choices is claimed at this step.
