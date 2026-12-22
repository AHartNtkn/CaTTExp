# Independent check: the two semistrict surface answers of 2026-12-22

*Thread "Check the semistrict surface answers independently". Subjects: `conjectures/answered/semistrict-surface-gray-kernel-2026-12-22.md` and `conjectures/answered/semistrict-surface-heads-2026-12-22.md` (ledger S65, S66(b), S66(c)). The braid, wide A,U and heads arguments were worked through before reading the owner thread's verification sections.*

"Argument level" means each step was re-derived or followed on paper. "Construction level" means the construction was read and no gap was found, but not every compatibility was re-derived. Nothing here is formalized.

## Verdicts

| Claim | Verdict |
|---|---|
| Wide {U, I_j} fails in dimension j + 4, for every j ≥ 1 | **holds**, argument level, with and without A |
| The same over plain CaTT at j = 0 (dimension 4) | **holds**, argument level |
| Wide {A, U} is conservative in every finite context and dimension (variable form) | **holds**, argument level, given the inputs in §2 |
| Rank bound: types through dimension j + 3 need only A,U | **holds**, argument level |
| {A, I_a, I_c} and {I_a, I_b, I_{b+1}} fail (surface reading of (ii)) | **holds**, argument level |
| Exchange-only positive rows (one cut, two cuts, triple-avoiding sets in the immediate reading) | **holds**, argument level |
| {A, I_j} is conservative | read at construction level, no gap found |
| Dimension-raising lemma; object-valued heads are nullary | **holds**, argument level, for signatures without binders |
| Binder counterexample | **holds**, argument level |
| Literal (C2) types only for object arities | **holds** |

## 1. The diagonal braid (analysis §§1–3)

**Conversion.** Every link of the binary braid types, and every (ii) instance used has a kernel-typed tuple, so the failure does not depend on the reading of (ii).
- R, L, D are ≈ 1 by (ii) and U. The comparisons R ↔ L and D ; R ↔ 1_e then have generic types congruent to an endo type, so they collapse too.
- The naturality head R_p ; c → (c ▷ 1) ; R_q has both faces ≈ c on its generic arity. This is the only use of a law that is not raw-parallel. It also uses congruence in a coherence's generic type, which the definition of ≈ includes.
- *Without A.* Each associator used has R or D as one factor. After conversion it is parallel to an identity on a two-factor string. The surface has a coherence there, on the generic pair of 2-discs with a converted generic type. Whiskering and composing need only U. This closes the step the owner had read at construction level only, so the row "U present: conservative iff no exchange" stands.

**Separation.** Cells of dimension n = j + 2 are lists of colours, (n+1)-cells are colour-preserving bijections, higher cells are identities.
- A generic n-cell uses each class of n-positions at most once, because a pasting context has no directed loops, and the two faces of a higher cell use the same classes.
- So distinct temporary colours determine the bijection of each (n+1)-head, and the two faces of an (n+2)-head agree.
- An operation head with two columns of positive dimension has an identity as projected value, so it contributes the empty list.
- E(a, b) can only exchange the two positions. Recolouring b to a keeps the exchange, and the identity fixes both.

**Script.** `tools/researcher-checks/semistrict-surface-2026-12-22/diagonal-braid-model.py` evaluates the vertices of the braid in this list model and in the address model of round 1, Response 4. Both give the exchange. The list model satisfies c ▷ 1 = c and fails interchange of the two whiskerings. The address model does the reverse. This is consistent with round 1: its result that the surface detects *every* two-variable braid is for the raw-parallel relation.

**Plain CaTT.** At j = 0 both halves use only data CaTT has. So the wide {U, I} surface fails over CaTT in dimension 4 at (x, a : 1ₓ → 1ₓ). Round 3's positive result is raw-parallel and is not contradicted.

## 2. Wide A,U (A,U part)

**What was followed.**
- *Rank operad (§3).* One operad per cut. The cuts share only the operadic unit and the constants 1_a. Reduction to alternating trees terminates and is confluent: a constant has one parent, and different cuts have no other common operations.
- *Subdivisions (§4).* The single-entry chart is initial over each operation, also for unit gaps and for action nullaries. The chart maps commute as substitutions because lower products are strictly associative and 1_a ∗ 1_b = 1_{a∗b}.
- *Action (§5).* The prescriptions on faces, zero edges and one edges agree on the terminal copy of the path space. The lifting inclusion is a pushout-product with a trivial cofibration.
- *Strict evaluation (§6).* Path algebras are formed over the formal coefficients L_Q before evaluating in L, so poles identified by a labelling cause no conflict. Berger–Moerdijk applies because the operads are nonsymmetric.
- *Return (§7).* The lift is taken at the raw boundary already evaluated in the middle of the span.
- *Consistency.* The list model of §1 satisfies all the A,U equations and separates E(a, a) from the identity, as the theorem requires. It fails exchange, which the theorem does not impose.

**The round-3 inputs.**
- *R3.5.* The A,U part uses only its site, frame, high-globe and cylinder constructions, and restates them. Those were checked here in the restated form. It does **not** use R3.2–R3.4 or the cosimplicial algebra B_Z of R3.5. So wide A,U does not depend on the unverified part of round 3.
- *R3.6.* Only the pattern (resolve, act on charts, compare) is reused. No statement about insertion or published normal forms enters.
- *R3.19.* Followed in full for the variable rule and in the wide form of §8. A head with a top slot is an operation with one active column, so thickening that slot gives a head between the two restrictions. Mutual reachability is then a congruence, and the quotient receives every surface head.
- **R3.2–R3.5 as a whole are still unverified.** The raw-parallel result over plain CaTT depends on them (ledger S19).

**Other inputs.** The raw model structure for the variable rule (checked 2026-12-16) and left properness (unit-condition r6). The left-properness argument uses only that substitutions are separated by their values on globes, that heads are freely chosen, and that chart realization detects weak equivalences. All three hold for the variable rule.

## 3. The no-unit rows

- *Negative rows.* Both contexts were recomputed, including every composability condition. The two tiles have the changes X, Y in opposite spatial orders at cut c, so the integer model gives 1 and 0. X and Y cannot be separated below cut c: both need the middle globe g in the first case, and both need the first step of the directed square in the second. One (ii) instance has a tuple typed only by conversion, so the kernel reading is open, as stated.
- *Positive exchange rows.* At a root there is at most one exchange, or the double edge that the disk fills. Under the immediate reading, the products that must split uniquely can change only if a < b and b, b + 1 all lie in J.
- *All-cuts reading [argued].* The obvious extension of the second negative context to c > b + 1 does not separate. X and Y can then be composed at an intermediate cut l with b < l < c, so the factor test of overlap §4 fails. This settles nothing about those sets.

## 4. Heads

- *Weight argument.* D = h[ι⁰] contains the last parameter of the first copy. No declared type of the cylinder context, no closed term and no earlier boundary action contains D. Coherences preserve the weight by projection to ordinary strict positions, inverses negate it, and inverse laws have weight 0 on both sides. The faces of h̃ have weights 1 and 0.
- *Scope.* The argument needs every non-nullary former of output dimension m + 1 excluded, so it covers signatures without binders. Destructors are handled directly.
- *Binder counterexample.* Over the empty context the two objects are joined by a converted identity. No kernel arrow changes the colour.
- *H0.* It is proved only for the kernel without marks and destructors. The answer takes H0 as a hypothesis, so its conclusions stand, but it is not a known fact for T.

## 5. The follow-up prompts

Changes requested before sending, all made: H0 limited to the bare kernel, with destructors in the signature; the dimension lemma limited to signatures without binders; ρ defined by recursion along the signature; item 7 of the gray-kernel prompt marked as not independently checked (PR 1181). This PR adds three more: item 5 of the heads prompt says that the literal case needs conservativity with marks and destructors, not only bare H0; item 6 of the heads prompt says that "head" there excludes destructors, and the gray-kernel prompt records round 1, Response 11 (raw-parallel conservativity at iterated suspensions of 2-computads) as known but not independently checked. No question changes.

## 6. Open items

| Item | Owner |
|---|---|
| ≈ʳ_{A,U,I⁺} over the Gray kernel; kernel reading of (ii); all-cuts reading | "Settle what the surface may identify" (S65) |
| Sufficiency of weak cylinder actions, destructors and binders included | same thread (S66(c)) |
| Independent check of R3.2–R3.11, and of round 1, Response 11 | S19; needs an owner, requested from the coordinator |
