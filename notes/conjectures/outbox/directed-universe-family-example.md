# Running the family rule on a universe signature

Companion to [family carriers](directed-universe-family-carriers.md).
Here is a worked example of what the user of the proposed rule
would actually supply. The notation expands to ordinary diagrams,
the [finite signature checks](directed-universe-family-signatures.md)
and the closed tests of that note. This is not executable syntax.

## 1. A finite signature

Start with an earlier closed A. Take the following productions.

| Instances | Inputs | Output |
| --- | --- | --- |
| Four constants | none | A, 0, 1, ℕ respectively |
| Two objects | both | coproduct |
| Two objects | both | cartesian function object |
| Two objects | both | Gray tensor |
| A span | its three objects | pushout |
| A cospan | its three objects | pullback |
| An object | that object | components of its core |
| A family | its base and the values on its points | total |

For the last row use the groupoid of diagrams in the derived
classifier of the argument family. Thus it needs an expression for
the classifier of **a given family**, not the solution of this
signature. One can include 2 explicitly or use 1 ⊔ 1. The power
by 2 and subsets by characteristic maps in the full-model argument
use the function and pullback rows.

Take the observation Core and the successor Hom on pairs. The
two size checks are particularly short. The observation covers
the core by identity and the required hom lies at the given pair.
Both values have ordinary last presentations on the parent.
The signature is now fixed. Apply the mixed first rule and call
the family F over K. These are all the extra assumptions of this
example. The new primitive scheme never asks for a label of A
as an argument, or for a separate generator for small sets.

The nullary instance gives an occurrence of A by the image
condition. The two last tests of [§3](directed-universe-family-carriers.md#3-why-the-last-comparison-suffices)
turn that into a label with identification, uniquely. Applied
over K × K to the function instance they give a map

    m : K × K → K,    F_{m(k,l)} ≃ Fun(F_k,F_l)

with the law over the whole parameter groupoid. Hence a single
old natural number recursor with seed the label of A and step
the diagonal of m yields the tower of endofunction objects.
The corresponding operation for Gray tensor acts on equivalences.
This puts no Gray action on arbitrary directed maps of codes.

For the hierarchy use K ⊔ total(F) as the next seed. The two
fibres of the summand labelling map to 2 are small there by the
pullback row. The generic fibre of F is small there by the same
row applied over K. Thus the new comparison classifies the old
decoding and yields the fully faithful inclusion by the usual
hom calculation. No bound on the previous class follows merely
from the order of names.

## 2. Translating a dependent closure

Take a closed diagram

    Z → B → P,     P a groupoid,     Z → B cocartesian.

Suppose there is a map P → K classifying B with its comparison,
and a map Core(B) → K classifying the restriction of Z with its
comparison. Such comparisons include both inverses over the base.
By the given-family theorem the second supplies a map B to the
directed classifier of F with an identification of the family.
Transport it along the first comparison. It gives a map from P
to the groupoid of instances of the last row. Pull back that
production's image witness. The result is exactly

    Inv(Im_P R_F(Z → P) → P).

All maps here are old terms after the one mixed declaration. For
example one may form B by a pullback on previously classified
families, form Z at the points by the tensor row and give a
cocartesian family with that core restriction. Its transports
are part of the supplied diagram. There is no functoriality
assumption about tensor on a directed base.

This calculation iterates on a **finite tree of actual diagrams**:
each occurrence of a row is a map into its instance groupoid
and an identification with its output. Classify the input trees,
use the row and compose the comparisons. For a nested total take
the second input over the core of the current base. The tree is
allowed to have large parameters. Neither its parameter space nor
the state space K has to be small in F. This is the precise
criterion used here for translating later closures.

For a [literal S139 presentation](directed-universe-mere-closure.md#one-change-to-the-closure-rule)
the two premises instead give derivations at *generic points*.
For a displayed template in the list, generic membership terms
supply labels by separation. To assemble these and the maps of
the template into a diagram, either supply the old diagram, or
use the [visible generic-point interpretation](directed-universe-dependent.md#6-the-generic-point)
when its hypotheses hold. In that case interpret the entire input
tuple, the maps and their equations, and the output comparison
over P, respectively over Core(B). Fixed closed heads are constant
and occurrences of the generic point are the diagonal. Apply the
preceding calculation to the resulting maps. This route through
generic-point abstraction depends on the separate paper argument.
The rules themselves do not need this dependency.

The signature can contain further displayed templates at the
outset. In the full model, adding operations preserving the first
adequate bound leaves its answer unchanged. That fact does not
add an operation to a previously declared signature in syntax.
For a nullary countercheck, closing just the point under identity
gives the singleton support. Adding a constant for 0 really
changes that first problem.

## 3. Why the outside rule is essential

Use constants 0, 1 and discrete 2, observation Core and successors
all homs. In the full model take the separated family consisting
of those three classes, with their equivalences. It is closed under
observations and successors. It passes the interior first test
since the productions already cover its base. But take the family
of 0, 1 and the walking arrow. Its cores are 0, 1 and 2, and its
homs are empty or terminal. It passes the outside premises. No
cartesian map into the proposed answer exists since the walking
arrow is not discrete. This example satisfies size detection.

Conversely, with identity observations and no successors, every
separated support containing the seed passes the outside test for
its own bound. Only the seed class is forced by generation. Thus
one also needs the interior test.

[The finite program](directed-universe-family-check.py) compares
the two tests with independent enumeration of externally closed
competitors. On 41,472 three-state graphs with a seed, observation
function and an extra binary production there is exactly one
answer in each case. In 4,736 cases a candidate passes the
interior first test and fails the outside comparison. In 4,224
cases recurrence strictly enlarges the result of the ordinary
operations alone. The test also checks restriction of runs,
intersection with competitors and the effect of duplicate labels.
It concerns supports. Higher comparisons, gluing and the size
lemma are not finite graph computations.
