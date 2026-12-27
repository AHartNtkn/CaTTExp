# Checking the cases of a schematic image

Companion to [images of diagrams](directed-universe-family-image.md).
The following distinctions affect both leastness and the size of
the trusted checker.

**Simpler proof formats.** [Substitution of trees](directed-universe-family-splicing.md)
covers the universe application and has a precise limit.
[Sections in the old calculus](directed-universe-family-sections.md)
can replace the separate arithmetic proof language for general
certificates, at the cost of representing the case verifier.

## 1. The literal rule and a finite version

In the mathematical rule a case family is indexed by ordinary
derivations of diagrams in a fresh closed telescope. Use a
separate telescope for the ambient input and lift to D.
Concretely, take any checked template

    Δ ⊢ P, C, X, tree(C,X)

of the independent-input kind. Over a fixed table and a fresh
copy of Δ supply arbitrary closed d : P → D and an identification
of C with the pullback of the input along g d. In that extended
table the expected result is a proof of occurrence of X over d.
Allow arbitrary auxiliary fixed data in Δ. The checker for a
single result uses ordinary terms, earlier fixed heads and
introduction at already given images. Such introductions are
fresh closed instances in the case telescope. Check them by
their finite premises. Require the indicated final boundary
and scope. No case can call itself. Template data can include
arbitrary old terms using fixed constants abstracted as entries
with their types. Substituting back uses ordinary substitution
and reinstantiation of those intro heads. A parameter is never
a fresh family **assumed to satisfy a scheme**.

There is no compatibility proof between the results of two
cases. All results are sections of relative propositions.
After substitution, two proofs of the same required membership
agree. A uniform assignment of these derivations is the literal
premise. An unbounded list of derivations is unsuitable as a
finite proof term.

Here is one precise finite alternative for the paper design.
Fix a coding of finite derivations including explicit evidence
for local checks, fresh-name renamings and instantiations. Use
primitive recursive proof verification. A nontrivial terminating
elaboration algorithm need not itself be primitive recursive.
One may instead include its finite accepting traces and check
the traces. Use an inductive proof format so the following
predicates check **given proofs** without search.

    T(t)       t is a checked independent diagram template
    C(e,t,r)   r checks at the case boundary for elimination
               request e and template t

Here e includes its fixed table, target and earlier image names.
The local check on a reference uses the already verified prefix.
There is no recursive call verifying the totality of the
certificate currently being checked. Use a primitive recursive
program f on codes and a finite proof in primitive recursive
arithmetic with free input t of

    T(t) = 1   ⇒   C(e,t,f(t)) = 1.

Accept by checking that proof and the displayed formula, with
the codes of the actual checkers fixed. One can use equational
proofs with quantifier-free induction on numerals. This adds a
real proof checker. Its soundness for this purpose needs just
evaluation on standard finite inputs. Induct on the proof,
interpreting primitive recursion by finite iteration and the
induction rule by induction on the given numeral. Consequently
each actual t gives an ordinary derivation, the only fact the
[model proof](directed-universe-family-image-proof.md) uses.
There is no arithmetic reflection principle in object terms.
The indexing here is over derivations, never over semantic
points or all maps between categories.

This option gives a checkable *sufficient* premise. It does
not decide whether an arbitrary assignment works. Even for
a target with a fixed successful routine, modifying that routine
to emit a malformed proof when a machine halts within the length
of the template would decide nonhalting if correctness of all
such programs were decidable. Use the identity template with
arbitrarily many unused data entries to make lengths unbounded.
This argument concerns recognizing programs presented without a
proof. It says nothing against a smaller complete set of rules
for some particular class of targets.

## 2. The small cases one would actually write

All the following are fixed transformations of the input
derivation. They need only copying, lifting through a fresh
prefix, composition of comparisons, tree transport and adding
a fixed derivation suffix. For the tree operation it suffices
to introduce a transport node around the supplied tree.
Admissible reindexing can be recorded with its substitution
and boundary, with the ordinary substitution proof used to
expand it. These give finite proof templates checked by
substitution, without an arithmetic proof at each use.

* **Change the input.** Given H(A') and an identification
  A' ≃ g*A, the case for g*H(A) ≤ H(A') takes the given
  diagram, composes its input comparison with the specified
  one and uses introduction for H(A'). Reversing the roles
  proves the other inclusion. In the latter direction keep
  the map to the new base alongside the old one.
* **Change the target.** Given the case for Z and a comparison
  Z ≤ Z', compose membership proofs. For a fibre product of
  conditions use both cases on the same diagram. To compare
  with a separated restriction, introduce into its ambient
  family and prove the extra predicate at the resulting label.
* **Use an existing comparison.** Given H(A) ≤ Z, introduce
  on the supplied diagram and compose. Thus even a theory
  keeping only the single ordinary comparison as the interface
  can export individual formation instances.
* **Finite represented diagrams.** For the scheme consisting
  of reindexings of a specified finite list, match the selected
  summand and pull back its generic proof. Conversely apply
  the cases to the identity reindexings. There is no infinite
  case problem here.

The first item is enough to prove the restriction laws used in
positive comparison. For that application one can put just
the base-change comparison in the primitive interface and use
ordinary maps H(Z) ≤ Z throughout. This small fragment alone
has a precise weakness.

## 3. Two ways to overstate the result

**An opaque tree can amount to finite tests.** Consider the
simpler proposed induction rule on a given F without image
objects. The new step is a finite generic proof over two
labels a,b and a token saying the second is formed from the
first. Suppose the only uses of the token are reindexing,
transport and applying formation in finitely many earlier
answers H when the input occurs there. Collect those answers
in L. Work instead on the groupoid of pairs satisfying
D_L from [the test rule](directed-universe-family-tests.md#3-the-two-rules-for-an-ordinary-formation-source).
Replace each use of the token by evaluating the corresponding
implication, pulled back and transported as indicated. The
remaining proof is ordinary substitution. This gives exactly
the extra step on D_L. Conversely a token supplies each conjunct
by restricting to the input membership locus. Thus this format
of generic step buys no stronger induction. This calculation
does not apply to a program that analyzes a derivation.

**Introduction and base change do not specify an image.**
In the full model start with the actual diagram relation and add
the output discrete μ at input 1, where μ is the first adequate
cut for seed 1. Do this on every input family by pullback of
the same enlarged relation. Relative separation, introduction,
change of input and both restriction laws still hold. Choose
proof supplies above μ. The worked first problem now admits
the discrete μ. This is the [reviewer's counterexample](directed-universe-family-tests-review-two.md#2-a-closed-model-with-a-smaller-named-competitor)
for the reduced interface. In the mathematical image property
one can take the genuine image as target and introduce every
case there. The extra output makes the conclusion false.
In a closed table the genuine image might have no independent
name. This example refutes the reduced interface as an absolute
specification. It does **not** prove or refute the analogous
claim for every certified program.

## 4. Recommendation

There are three answers to the original design questions.

1. Positive comparison is a theorem for **arbitrary supplied
   image algebras**, and hence for arbitrary closed targets
   with certified uniform cases. The literal mathematical
   rule accepts a family of proofs for every generic diagram.
   It does not extract uniform proofs from external facts
   about particular closed terms.
2. This uses no special applicability condition on the other
   operations. The essential cost is in the new source itself.
3. On the resulting families ordinary formation becomes one
   production. Forming its domain still needs an image of a
   scheme. Ordinary finite image does not by itself do that job.

For a mathematical account I would use the full image property.
For an executable kernel I would prototype the base-change
fragment first and label its leastness explicitly relative to
the supplied image operation. I would not put an arithmetic
proof checker into the sheet just to claim absolute leastness.
The remaining design problem is to find a small case language
with sufficiently expressive elimination, or a representation
of this particular scheme by old diagrams. Neither an
implementation of that language nor a theorem that all models
of its finite certificates have the least classical cut is
claimed here.

The [finite support check](directed-universe-family-image-check.py)
tests both restriction laws on 819,200 pairs of presentations
across three-value graphs, including empty and duplicate labels.
It verifies 6,400 comparisons with eligible supports. Adding a
single output to one row strictly enlarges 128 first answers.
It tests neither gluing nor the verification of case programs.
