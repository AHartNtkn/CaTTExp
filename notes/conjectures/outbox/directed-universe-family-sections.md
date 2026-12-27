# Checking general cases with the existing proof language

For [schematic images](directed-universe-family-image.md).
[Substitution of trees](directed-universe-family-splicing.md)
handles the applications without arithmetization. There is
also a way to keep at least the power of the previous
[arithmetic certificate](directed-universe-family-image-checking.md#1-the-literal-rule-and-a-finite-version)
without adding an arithmetic **proof language** to the sheet.

Use a section in the ordinary calculus. Its type expresses a
fact about a fixed checker on finite data. Soundness needs one
independently established standard interpretation of the old
calculus. There is no reflection of a term into a new equality
in that calculus.

## 1. A single projection

Keep the previous finite, proof-relevant template and case
judgments. Fix their representation once. The following are
primitive recursive predicates on natural numbers.

    T(t)       t is a checked template with its derivation
    C(e,t,r)   r is a checked answer at the prescribed boundary

Use a trace if a checking step involves a more general computation.
Here e codes a **request**, including the earlier declarations
needed for typing and the required target, before adding its
conclusion. The result r contains an ordinary derivation, with
any case-local introductions and evidence for their premises.
References are checked in the given prefix. The new elimination
is unavailable. Do not ask C to recognize the validity of
arbitrary image certificates. In particular C does not call
this section rule. Treat the verified prefix as a telescope of
fixed heads, with flags giving the permitted introductions.
No generic case may assume a new instance of the rule it is
justifying.

Write N for the ordinary natural numbers and use the truth
fibre of a Boolean map, formed by pullback. In the old syntax
define the following **fixed** diagram.

    Templates = { t in N | T(t) }
    Results   = { (e,t,r) in N³ | T(t) and C(e,t,r) }
    q : Results → N × Templates,   (e,t,r) ↦ (e,t).

For request e, take the pullback q_e at the literal numeral
for its code. Accept a **closed old proof** of

    s : Templates → Results_e,      q_e s ≃ id.

Check both pieces by the usual typing and boundary tests. Asking
for an inverse to q_e would be wrong. Two cases can prove the
same membership differently. Even the traces may differ. One
can instead ask for an inverse to the relative image inclusion,
with the same external validity argument below. The section
version keeps a proof-producing map.

There is no new arithmetic theory, universal evaluator for terms
of the sheet or user-supplied assertion that a verifier is
correct. The expected projection is fixed by the rule. Only
the numeral and the proof vary. Large numerals can be expressed
by binary doubling and successor, with a fixed expansion.

## 2. Why the section suffices

Use the old full standard model **once**, prior to the extension
by schematic images. Natural numbers there are standard and
discrete. The interpretation of q is exactly the projection of
the indicated relation on finite codes, assuming the representation
check in §3. For each actual t the section and triangle therefore
give a standard r with C(e,t,r). Decode that ordinary proof.
This is precisely what the [full and comma proofs](directed-universe-family-image-proof.md)
need at a template. Its fresh fixed parameters can now be
interpreted in the model currently under construction.

Several distinctions matter.

* The meaning of the codes is established in one independent
  model. No semantic parameter, category or glued point in
  another model is encoded. Only a finite proof over abstract
  data is recovered. No assertion that every model has standard
  natural numbers occurs.
* The certificate is checked in the fixed old language. The
  indexed request may **describe** new heads by finite data.
  Those heads are not constants available to the proof of the
  section. In particular one cannot first assume the requested
  image comparison and use it to certify its own cases. Quoting
  the certificate inside its own request is unnecessary.
* A noncomputable choice of ordinary proofs is unnecessary.
  On a valid template enumerate finite r and stop on acceptance.
  The preceding argument proves termination for this use.
  Neither the object checker nor the lift needs to execute this
  search while checking the original elimination entry. If actual
  computations are wanted, the old numeral readout is an
  alternative on the section applied to a supplied template
  point. The soundness argument does not depend on normalization.
* Mere consistency of an arbitrary theory of numbers would not
  justify this extraction. The independent standard model of the
  old rules is a substantive hypothesis.

## 3. Representation and comparison with the arithmetic option

There are two separate verification tasks.

**Once for the verifier.** Use the old first signature for zero
and successor and the finite set with two points. A primitive
recursive definition translates to an ordinary map between
finite powers of N. For recursion on n with parameters x,
iterate on triples (x,n,y), starting at (x,0,g(x)) and stepping
to (x,n+1,h(x,n,y)), then project. Use recursion with parameters
or transpose into a function object. The equations are cells.
Induction on the primitive recursive definition, and ordinary
induction on the standard input in the model, identify the
result with the specified function. This gives a mechanical
translation for explicit T and C, including bounded trace
checks. True fibres and products then have the required
interpretation. One must also verify that the accepting traces
are exactly the intended finite derivations. For example a
verifier that forgets freshness, silently admits an extra local
head, or checks only the type of the final term without the
requested endpoints is unsound. Using one fixed inductive
specification of local checks and proving agreement with the
implementation is preferable to maintaining two parsers.
This note has not implemented that correspondence.

**For a supplied arithmetic certificate.** The ordinary calculus
can replay the primitive recursive arithmetic option under the
usual discrete number and finite set laws. Here are the details
of the simulation. Represent each primitive recursive function
as above. Translate an equation as the equality locus on the
tuple of inputs. It is a proposition since N is discrete.
Composition and the two recursion comparisons interpret the
defining equations. Congruence and substitution are transport
and composition. Equality on N is decidable by nested number
recursion, comparing zero and successors. The zero and successor
cases are disjoint and successor is monic by the initial algebra
isomorphism 1 ⊔ N ≃ N and disjoint sums. Hence quantifier-free
Boolean tests and their truth loci interpret classical
propositional reasoning by finite case distinction.

For induction with parameters take the predicate subobject
B ↪ X × N. Base and step give a map X → B above zero and an
endomorphism of B above identity times successor. Parameterized
recursion gives X × N → B. Its projection agrees with identity
by uniqueness for the same recursion data. Thus it is a section.
This interprets quantifier-free induction without an arithmetic
axiom. Apply the resulting implication at the generic point
of Templates. Pair that input with the translated f(t) and
the proof of acceptance. The pullback gives s and its triangle.
The code for e must be the actual fixed numeral in both proofs.
Thus the previous certificate format can be treated as a
**surface** language. No claim of the converse is needed.

## 4. Design judgment

For the ordinary universe construction the cheaper
[substitution rules](directed-universe-family-splicing.md)
avoid even representing T and C. For general programs I would
choose this section over a second proof calculus **if** a checked
representation of the case verifier were already available.
Without it, reducing the number of proof languages has left a
substantial trusted specification. The section is a sufficient
finite certificate, not evidence that every mathematical family
of cases admits such a proof. In particular I have no argument
that all models of just the section-certified declarations force
the intended least classical cut. The extra-constant model for
substitution cases does not decide that stronger question.
