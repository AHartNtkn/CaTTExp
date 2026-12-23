# Two constructions for nested identities

Use a locally cartesian closed pretopos with natural numbers and the
initial algebras in the question. A truth algebra interprets the
logical symbols on an object, computes their meanings under a given
predicate on it, and satisfies the requested equations as equalities
of elements. The following results address Question 1 for two classes
of nested identities. Both allow the presence of existential and universal quantifiers
with different restrictions on the identities. Neither construction assumes a classifier or choice.

## 1. Equations valid on finite samples

Consider finitely many objects B, each with a specified element b₀,
and the logical operations ⊤, ⊥, ∧, ∨ and existential quantification
over each B. Let S be the product of the objects of finite lists of
the respective B's. At s in S use the entries of the corresponding
list with b₀ adjoined. Write s ≤ t when every entry used at s is used
at t, for every B. Concatenation gives a common upper bound. This is
a preorder, and comparisons need not be decidable.

Take V to be the object of monotone maps S → 2, where 2 is the
decidable chain with two elements. Use pointwise constants, conjunction
and disjunction. For a B-tuple f of such maps put

    (J_B f)(s) = max { f_b(s) | b occurs in the sample of B at s }.
    T(v)       ⇔ ∃s, v(s) = 1.

This is a finite fold over positions. It needs no equality test on B.
The result is monotone by sample inclusion and monotonicity of the
f_b. The two constants have the right meanings since S is inhabited.
Two witnesses of truth can be combined by concatenation, giving the
conjunction law. Disjunction is immediate. A witness for T(J_B f)
contains a finite maximum equal to 1, so some entry gives T(f_b).
Conversely if f_b(s) = 1, append b to the sample of B. At the resulting
t the maximum is 1. Thus

    T(J_B f) ⇔ ∃b, T(f_b).

Here and below a witness argument for an image is elimination into
a proposition.

**Identity test.** An identity holds in this particular algebra iff
for every s it holds in 2 when every quantified operation is restricted
to its sample at s and the variables are arbitrary bits or bit tuples.
For sufficiency evaluate terms pointwise by structural induction, using
the *same* s at all depths. For necessity assign constant maps to the
variables and evaluate at s. The test uses generalized parameters,
including for the bit assignments.

For example, all of the following hold simultaneously. All displayed
quantifier indices range over their entire objects in V.

    J_B(b ↦ x) = x
    J_B(b ↦ x ∧ f_b) = x ∧ J_B(f)
    J_B(b ↦ f_b ∨ g_b) = J_B(f) ∨ J_B(g)
    J_B(b ↦ J_C(c ↦ h_bc)) = J_C(c ↦ J_B(b ↦ h_bc)).

For the last identity each evaluation is the maximum over the same
finite rectangle. The proof allows B = C. The laws remain valid with
arbitrary terms substituted for x, f, g and h. The first law can
therefore be used at x = J_B(f) without assuming the truth computation
for any quotient.

The dual construction uses antitone maps, finite minima and
T(v) iff ∀s, v(s) = 1. For the universal clause, to test f_b(s)
enlarge s to contain b and use antitonicity. For the disjunction
clause there is a constructive proviso. From
∀s, v(s) = 1 or w(s) = 1 one cannot in general infer a disjunction
of the two universal assertions. Thus the dual argument directly
gives the vocabulary with ∧, universal symbols and the two constants,
without a disjunction clause.

**Boundary.** For B = ℕ, at an empty list and b₀ = 0, put f₁ constantly
1 and all other entries constantly 0. Then J(f) evaluates to 0 at
that sample. In particular f₁ ∨ J(f) = J(f) fails. This is a specific
upper bound equation needed for the countable-join poset. Every
extensional quotient of these codes by truth identifies the code
J(f) with top, but a sequence in that quotient does not come equipped
with the maps S → 2 used in the formula.

In fact this **truth quotient** for B = ℕ is exactly the quotient
of binary sequences by equivalence of having a 1. Restrict a monotone
map to the cofinal lists 0,…,n. Conversely take finite maxima of the
entries of a binary sequence on each sample. Both transformations
preserve truth, and their composites induce the identity on the two
quotients by effectiveness.

### Keeping all the other symbols

The finite sample construction for ∃ can coexist with **all** remaining
operations of the vocabulary, provided the equations involving the
sampled symbols are valid by the finite lattice calculations and the
other operations need only compute truth. In particular one need not
assume the ∀ symbols absent when asking for the displayed identities.

Apply §2 below to an auxiliary vocabulary with the bounded distributive
lattice laws and otherwise unconstrained quantifiers. Include an
auxiliary existential over S. Obtain a bounded distributive lattice
A with a predicate U computing all these operations. It is upward
closed since a ≤ b means a ∨ b = b. In the construction use monotone
maps S → A and T(v) iff ∃s U(v(s)). Finite maxima become finite
lattice joins over the sampled positions. The original proof works
verbatim for the four displayed laws, using finite distributivity.
For any remaining quantifier H over D, define its operation on a
tuple v by the **constant** function with value

    Hᴬ(d ↦ ∃ᴬ_{s:S} v_d(s)).

Since S is inhabited, its truth is exactly H applied to the predicates
T(v_d), even for H universal. The inner existential is a genuine
operation in A. In particular this step does not replace ∀d ∃s by
∃s ∀d. No bound on nesting of terms substituted in the displayed laws
is needed. But, for example, a constant output cannot give an
idempotence law for H on nonconstant inputs.

## 2. Allowing arbitrary finitary contexts around infinitary operations

Here is a different result for the **full** vocabulary, with arbitrary
maps B → I, including empty fibres, and both polarities. It applies
also to ordinary polynomial signatures with positive predicate clauses.
Split the input positions of each symbol into a finite tuple of active
positions and a tuple of parameter positions of any arity. For example
keep both inputs of ∧ and ∨ active and all inputs of ∃ and ∀ as
parameters. Positions here are arguments of the carrier sort. Ordinary
external parameters stay fixed throughout.

Assume the following syntactic conditions for each equation.

* At every parameter position the argument is a variable or a
  reindexing of a tuple of variables. No composite term occurs there.
* A variable used in a parameter position does not also occur actively
  in that equation. At the root a bare variable counts as active.
  There are only finitely many active variable occurrences per equation.

More generally the second condition may be replaced by the semantic
test at the end of the proof. No bound is placed on finitary nesting.
For example this covers the bounded distributive lattice equations
together with

    (∃b f_b) ∧ (∀c g_c) = (∀c g_c) ∧ (∃b f_b)
    (∃b h(inl b)) ∨ (∃b h(inr b)) = ∃z h(z)

where the second line uses one variable family h on a disjoint
sum of two copies of the index object and the right symbol quantifies
over that sum. In particular the last equation uses only reindexing,
with no ∨ term inside the quantifier. Separate occurrences of a
reindexed variable may overlap.

**Theorem.** For a finite presentation satisfying these conditions and
logical compatibility, the initial algebra A carries the required truth
predicate.

### Proof

Let P be the least predicate on A closed under all forward clauses.
To construct it use a subsingleton proof sort over A and a subsingleton
sort for each subformula in its own context. Introduce proofs by the
logical rules from the immediate subsorts, with recursive atoms read
in the main proof sort. The outermost evidence introduces a proof
at the corresponding operation value. This is one indexed initial
algebra. The subformula interpretations are included in the auxiliary
sorts by induction on formulas. Conversely their literal interpretations
extend any forward-closed predicate to a model. This proves the stated
minimality and handles ∀ over ∃ without any selection of witnesses.

**Open up only the active positions.** Let W be the ordinary tree
object for the signature with parameter slots filled by elements of
A and active slots occupied by subtrees. There are no equations at
this step. Write p : W → A for evaluation. Give W a predicate T by
the clauses, using P on the parameter slots and recursively computed
T on the active slots. The preceding proof-sort construction works
here too. Its least closed predicate equals its one-step image, since
the image operator F is monotone and F(T) ⊆ T makes F(T) itself
closed. Tree inversion gives the exact clause at each node.
Induction on W now gives

    T(w) ⇒ P(p(w)).                                                (1)

Indeed this is the forward clause on A after using positivity in
the active slots.

For a term t, fill its active variables by trees and its parameter
variables by elements of A, building a tree t' by the active operations.
A bare active variable gives its assigned tree. Take the least
equivalence relation R on W closed under the active operations with
fixed parameters and containing the two trees for each such instance
of an equation. This exists by the indexed proof-sort presentation of
reflexivity, symmetry, transitivity, congruence and the generating pairs.

Two equivalence relations contain R.

* Equality after p, by evaluation of the equations in A.
* Equivalence of T, by induction on the terms and logical compatibility
  at the independent assignments T(w) and P(a). It is a congruence
  since the parameter slots are fixed and the logical operations
  preserve pointwise equivalence.

Take the effective quotient q : W → D. Write d : D → A for the
factor of p. The active operations descend to D since finite products
of regular epis are regular epis, also in the parameter slices. For
the same reason the truth clauses for these operations still hold
for the descended predicate T' on D, with P on parameter slots.

**Close the parameter slots.** Make D an algebra of the original
signature by feeding its parameter arguments through d and using
its active operations. Then d is a homomorphism. For an assignment
in D, lift just the finite active variables to W, locally. Feed the
other variables through d. Induction on terms shows that the two
values are the q-images of a generating pair, hence equal. This
equality descends from the cover. Thus D satisfies the original
equations. An arbitrary infinitary tuple in D was never lifted.

Let i : A → D be the initial homomorphism, so d i = id. Put
S(a) = T'(i(a)). By (1) and descent along q, S ⊆ P. The exact clause
at i(a) uses S in active slots and P in parameter slots because
d i = id. Whenever a clause holds with S everywhere, it holds
with S active and P on the other slots by positivity. The descended
clause and the homomorphism i put the result in S. Hence S is
forward closed and P ⊆ S by minimality. Since P = S, the exact
clauses follow. ∎

**Overlapping variable test.** If a variable occurs both ways, generate
the relation using its chosen tree w for active occurrences and p(w)
for its parameter occurrences. It suffices that the two translated
formulas remain equivalent with a separate pair of predicate values
u,v for this variable subject to u ⇒ v. Use u = T(w) and v = P(p(w))
in (1). In checking the equation in D choose one lift for the variable,
so the parameter value is exactly its d-image. The rest of the proof
is unchanged. For a tuple with finitely many selected coordinates this
version requires a specified splitting into selected and remaining
positions or a direct verification that the assignments lift.

This construction does not give the constant-sequence law for an
all-parameter join. In the overlap test that law would require v ⇔ u
from u ⇒ v. Section 1 handles that law by a different construction.
Neither argument establishes the entire presentation of Σ.
