# The row guard over a groupoid

For [the last structure](directed-universe-coinduction.md), §6, check 1.
This is a paper expansion in the [old rules](../../../spec/kernel-summary.md).
There are two different results.

* Given a family over a groupoid, the Boolean version of the test
  makes an old subobject of that groupoid. It commutes with change of
  base. In the full classical model it is the test of §3 there.
* There is even an old subobject testing the **whole size condition**
  on an already given family, with the same extension in that model
  as the finite-path test. A variant admits the seed by an old term.

Neither result provides a family ranging over all successes. In
particular the second does not turn an arbitrary object into a state
of an old last structure.

## 1. The slice calculations

Use groupoids throughout this section. A set over C means a map to C
with monic diagonal, a proposition over C a monic map to C. The total
of a set over C need not be a set. All limits below use identifications.

For u : D → C and V → D form Π_u V by taking the core of the last
structure

    W → C,    W ×_C D → V,    a law over D for the second map.

The law identifies the composite to D with the projection. The source
of the second entry and its law is exactly the fixed extension of §6
of the sheet. In particular D is fixed **before** forming this last
structure. For a groupoid T over C its maps over C into this core are
maps over D from T ×_C D into V, with the same comparisons, by the
last property and the core property. This proves the adjunction on
groupoids. It also proves base change by testing against T over the
new base and composing its structure map to the old base. Write Σ_u
for composition and use pullback for substitution.

Π_u preserves relative propositions and sets. Indeed it preserves
terminal objects and pullbacks by the adjunction, hence the diagonal
tests, including the test of the diagonal of a diagonal. Pullback
preserves these tests as well. Composites of set families are set
families, since an identification of two pairs consists of a base
identification and an identification above it, both propositions.
Thus ordinary dependent function sets, sums over sets and equality
predicates of sets are available. An equality predicate is a pullback
of the relative diagonal. Conjunction is a fibre product, implication
from P to Q is Π along P of the restriction of Q. Use C × ∅ for false
and implication to false for negation. Here ∅ is the empty groupoid
(the empty coproduct), and C × ∅ is initial by cartesian closure.
It is monic over C since ∅ × ∅ is initial by the same calculation.

For a groupoid Y over C use

    τ_C Y = μ(M over C, grpd_1, set over C, Y → M over C).

The set datum is the relative iterated diagonal datum of sheet §9.
Its source is a limit of M and the target unfolds into legs as in
§6. This is a **first** signature. Its maps into any set over C are
precisely maps of Y into that set over C, since the truncation data
are properties preserved by maps between such objects. Similarly use
the relative image Im_C Y of §8 for reflection into propositions
(or take the groupoid first signature with monicity in place of
sethood). Both reflections commute with base change. For instance
for a set V over D the successive map spaces are

    Map_D(u* τ_C Y, V) ≃ Map_C(τ_C Y, Π_u V)
                        ≃ Map_C(Y, Π_u V)
                        ≃ Map_D(u* Y, V).

This identifies the pulled-back unit as a reflection, since its
target is a set over D. The identical proof works for propositions.
All these comparisons are characterized over the displayed units or
evaluations, so iterated changes of base agree by uniqueness. No
strict substitution equation is needed.

For an arbitrary object E over C take Core(E) with its composite to C.
This commutes with groupoid base change by testing with groupoids.
Consequently B_C(E) = τ_C Core(E) computes components of the core
**in the fibres**. Absolute components of the total would already
give the wrong answer for a two-element set with transposition
monodromy over the classifying space of the two-element group.

## 2. An old family of tests

The following applies to any E → C as above. Form Z over C as the
core of the last structure

    W → C × ℕ,    W ×_ℕ D → E,    a law over C.

D is the old family of disks of sheet §11. This is the relative
Cell construction, with the ℕ-coordinate retained in the construction
and then forgotten in Z → C. In particular all disks in a test map
lie over the indicated parameter, with an identification supplied.
Taking Cell of the total and recording only the image of a vertex
would require a separate comparison.

Use the following list of set families U → J over C. A finite list
means separate clauses conjoined, so no distribution of a truncation
over coproducts is assumed.

1. The constant ℕ over C.
2. τ_C Z over C.
3. Over J = ℕ × Z, take the pullback of the sphere family S of
   sheet §8 along (n,z) ↦ suc(suc n). Use its north pole, supplied
   by the constructor over successor. Take the space of maps of
   this sphere into Z over C, carrying the pole to z by a specified
   identification over C, then apply τ_J.

For precision, in (3) the map object is a last structure with
W → J, an evaluation from the extension of W by the pulled-back
sphere into Z, and the law over C. Take its core. Evaluation at the
pole maps it over J to J ×_C Z. Pull back along the section given
by z before applying τ_J. This uses only the extension rule, even
without a separate proof that the total of S is a groupoid.
The indexing starts at S₂, the circle. In the intended model
the resulting sets are the underlying sets of π_{n+1}(Z_c,z).
Forgetting the pole condition would give free homotopy classes,
which in dimension one can identify conjugate loops.

Write Tests(E) for the list. Every step commutes with groupoid
base change, by §1 and the same testing argument for the two last
structures. In the presentation and size range of
[§2 of the proposal](directed-universe-coinduction.md#2-the-observation-and-the-seed),
all tests at c have size below an inaccessible λ iff E_c has
size below λ. This last sentence uses the external space and nerve
arguments there. It is not an internal theorem about cardinals.

## 3. Expansion of the formula

Fix any finite list of seed families T → I over C, including ℕ.
For the proposal take Tests(A) at the point and pull back to C.
Let B be any set over C. In the formulas below every free variable
extends the current groupoid by the total of its family. All previous
families are pulled back. Read ∏ as Π and read ∥–∥ as the image
over the **current** base. Use 2 = ⊤ ⊔ ⊤ with its two points,
a set by [chapter 9](../../../spec/09-ordinary-math.md).

    Rel(B)     = (B × B → 2)
    R_i        = Σ(b : B) (R(i,b) = true)
    Inj(U,V)   = Σ(h : U → V) ∏(a,b : U) (h a = h b → a = b)
    Fit_R(U)   = ∥ Σ(i : B) Inj(U,R_i) ∥

All arrows in these formulas are functions in the current slice.
For instance the row is first formed over the total of (R,i).
Over the further total of f : R_i → B, pull the row family back
along (R,i,f,a) ↦ (R,f a) and compose its projection with the
projection forgetting a. This gives the sum in the last clause of

    Bad_T(B,R) =
        (for each seed family, ∏(j : I) Fit_R(T_j))
      × (∏(i : B) Fit_R(R_i → 2))
      × (∏(i : B) ∏(f : R_i → B) Fit_R(Σ(a : R_i) R_{f a})).

    Guard_T(B) = ¬ ∥ Σ(R : Rel(B)) Bad_T(B,R) ∥.

The first line means a finite product. In particular I can have
higher paths. The image is taken before quantifying over I, i or
f. For example a two-element family with transposition monodromy
fits fibrewise into a constant two-element row in spaces, but no
injection of families into that row exists. Taking the image of
the space of global injections would fail this test.

The result and all three clauses are propositions. A guard assertion
on a whole family is a section over C, expressed by a map and its
law. Equivalently one can map the total of bad witnesses over C
to false, by reflection and adjunction. This gives old entries for
a telescope **after** the parameters have been supplied. It gives
no claim that these entries are covariant in a fresh carrier of
the surrounding signature. In particular Rel uses B in the domain
of a function object.

In full classical spaces at a point all relations have Boolean
characteristic functions, and functions range over the full sets
of functions. The displayed guard at B_C(E) is therefore precisely
the proposed root test. In a general interpretation the formula
only ranges over Boolean relations. Nor does a negative assertion
give a decision procedure for its truth.

## 4. Testing an entire given family

Define the proposition over C

    Pass_T(E) = ∏ over the finite list Tests(E) of
                    ∏(j : J) Guard_T(U_j).

Here Guard is formed over J, pulling the seed along J → C. With
T = Tests(A), in the full model with an adequate inaccessible κ
chosen least, the row lemma converts each conjunct into
|U_j| < κ. Section 2 converts their conjunction into smallness
of E_c at κ. Thus this old predicate agrees there with the last
support. The quantifier over j does not require J itself to fit
into a row. No object of all possible E was used.

One can secure a useful internal law at no cost to that model.
Replace Bad by

    Bad⁺_T(B,R) = Bad_T(B,R) × ¬Fit_R(B).

Write Guard⁺ and Pass⁺ for the corresponding formulas. Classically
if B fits into a row R_i, power closure embeds the Boolean functions
on R_i into another row, hence into B and back into R_i, contrary
to Cantor. Thus this extra clause does not change the full-model
answer. Internally, constructing an enumeration from such an
injection by extending its inverse by a default value would need
a justification for deciding membership in its range. The variant
avoids using that argument.

Now **Pass⁺_Tests(A)(A) has a section**. At the generic j of
each test family of A take B = U_j. The seed clause of a putative
witness evaluated at that very j gives Fit_R(B), contradicting
its last conjunct. Eliminate the image into false and abstract
over j. This works over an arbitrary groupoid of parameters.
More generally if each old seed test merely embeds into some
new seed test, every bad witness for the new list gives one for
the old list, for either version. Compose injections and eliminate
both images into Fit. Hence passing for the old list implies
passing for the new one. These are implications of propositions
and do not choose a row, an injection or a code.

The reflexivity law concerns the test on all disk spaces taken
together. To use it for the recursive signature one still needs
an internal comparison with the tests down every hom, or a separate
construction of the seed coalgebra. Likewise the old predicate
does not establish closure under ordinary signatures or lift the
universal quantifier over functions through gluing. Its base-change
calculation is for substitution along maps of groupoids inside
one theory. Projection out of a comma model is a different operation.
