# Independent check: faithfulness modulo unfolding and (S-∀-nat) (`conservativity-reduction.md` §9, PR 2144)

2026-12-22, thread "Check kernel derivations and research answers". Done by hand, against spec §1.6 (opaque definitions), §3.7 (evidence), §3.9 (schemes, (S-conj)), §6.8, and the filed rounds of `semistrict-surface-heads-*` (r1 in the archive, r2–r7, the r7 revision, and the fourth answer in the outbox).

## Verdict: the design is right, with four conditions

Judging the surface against the kernel with opaque definitions unfolded is coherent. It removes every opaque-based separation in the filed rounds. With (S-∀-nat), restricted to invertible cylinders, it also removes the neutral-instance one. The conditions:
- **C1.** (S-∀-nat) must be stated for **invertible** cylinders only, as (S-conj) is.
- **C2.** Two marks do not move along changes of inputs: gap marks (mix) and the bare object atom. Exporting either by (opq-mark), or taking either as an argument, needs its own treatment.
- **C3.** Named-but-unbuilt lemma terms (trhom_C, trinit_Δ, any clause the checkers read "until the elaborator builds it") are rigid heads of exactly the opaque kind. Each one must be unfolded, i.e. built, or given an action.
- **C4.** Dropping the quantifier over further rules is legitimate only if the kernel has no user-declared mark rules. That should be said. Certificates are derivations, not rules.

The guarantee "a client is accepted for every body" is exactly conservativity for the unfolded kernel, restated. It holds once the open steps hold: actions (item 6, now including (S-∀-nat) and actions on evidence arguments), (FU), (B′) and (G) for Desc^μ and marked indices. It is not an extra fact.

## 1. Unfolding: is a client accepted regardless of the body?

Surface typing is syntactic and reads no body. So acceptance is independent of the body, and only the elaborated term depends on it. Elaboration must still *succeed* for every body that passes its own block, and that is the conservativity theorem.

Item by item:
- **Marks exported by (opq-mark).**
  - At identical arguments: the block derives body m, and the kernel mark judgment is stable under substitution, so body[σ] m holds. Fine.
  - At ≈-related arguments: the mark is moved along the body's action cylinder body[σ] ⇝ body[σ′]. This works for `inv`, `ps` and schemes via conj and (S-conj), and for object marks via their datum.
  - **It fails for gap marks**, whose conj works only at fixed inputs and output (PR 1977's check), **and for the bare object atom**, which spec §6.8 says is not invariant. Hence C2. Either forbid exporting them through (opq-mark) at moving arguments, or keep those applications literal.
- **Evidence arguments.** ≈ relates evidence built at ≈-related coherences (round 1 uses this). So the body's action must also run along a *change of evidence*. This obligation is not in item 6's list yet: call it (E-act).
  - For property schemes and `inv`, it is trivial or given by (DES)'s uniqueness: two evidences give terms joined by `inv` cells.
  - For proof-relevant schemes, closed evidence is handled by its clause cells (coherences, certificates), and neutral evidence by (S-∀-nat). Add (E-act) to item 6.
- **Types that mention an opaque name.** The kernel judges |A|, and changing the body changes |A| and the elaborated term together. No client fails, because the surface compares A syntactically. Fine.
- **Opaque definitions that use other opaque definitions.** Unfolding is iterated and terminates, because definitions are not recursive, so nesting is finite. The body's action is the composite of the inner bodies' actions. Fine.
- **What is lost** is stated correctly: kernel-level reuse of a checked client across bodies. The native checker must re-elaborate clients when a body changes.

## 2. (S-∀-nat)

- **Soundness, at invertible cylinders.** In Cat_ω and in the coinductively complete model, a proof-relevant scheme denotes a structure on the *space* of cells, as in (S-conj)'s soundness proof. A universal clause at a marked variable is then a section over the space of substitutions into Π. That space is an ∞-groupoid, so the section is natural along paths, i.e. along invertible cylinders.
  - This gives (S-∀-nat) at invertible cylinders.
  - Its scope is exactly (S-conj)'s: models in which an `inv` cylinder is a path. It is not covered by Theorem 9.5's generality.
- **Lax cylinders: not sound in general.** The rule needs C1.
  - Along a directed change δ ⇒ δ′ there is no reason for R-structures to be related. For R = Inv, a forward cylinder between the chosen inverses, over a lax cylinder of the subject, yields by taking mates a reverse cell for the change. [Argued, not written out.]
  - The proposal writes "a cylinder δ ⇝ δ′ in Π (with evidence for its marked entries)". It should say "all of whose cells are `inv`, with evidence", as (S-conj) does.
  - Round 1 needs only the invertible case. Its δ₀ ⇝ δ₁ is built from coherence cells.
- **Collapse.** None at invertible cylinders. The rule adds a term, not an identification, and it is valid in the intended models.
- **Canonicity.** The rule is a new head nat(e; c) that is neutral only at a neutral e. At every other evidence form it must reduce to a constructed cylinder, by a comparison cell rather than definitionally:
  - (S-coh′): the action of the coherence;
  - certificates: the action of the recipe's terms;
  - conj(c; e): naturality of the transport, which is built from (DES) heads and coherences;
  - dinv, dλ, dρ, can, rel: through (DES)'s uniqueness;
  - built-in Trunc_n's fill: fillers are unique up to contractible choice.

  This list should be part of the rule, so the gluing (C5⁺) has a row to read.
- **Rule class.** It fits. It is a lift with a displayed boundary and a comparison, in (FULL-lift)'s pattern, with no definitional equation.
- **Does it follow from the clause being a map out of its telescope? Not in the kernel as it stands.** A ∀-clause is read by syntactic substitution (S-∀), and instances at different δ are unrelated heads. It *would* be derived if the clause were stated as a map out of the representing object of Π, since BREP's cell clause whiskered by that map is the cylinder. That is a redesign of schemes, not something in the kernel. So the semantic justification is that reading, and syntactically the rule is new.

## 3. Every filed counterexample

| Round | Counterexample | Status under unfolding + (S-∀-nat) |
|---|---|---|
| r1 (archive) | Conjecture 4.1's (C2) does not type; object-valued heads | not a separation; superseded by 4.1′ and 4.1″ |
| r2 | square of closed bodies: different transports round a square | not a counterexample to the new statement; it is the coherence requirement on actions, (FU) and (B′), which stays a proof obligation |
| r3 | a binder whose result type inspects its body | excluded: 𝒦's binders are schematic, with template result types |
| r4 | degenerate: every type inhabited | excluded by the base clause |
| r5 | η chosen independently of ε | repaired: η is derived (spec §6.8), and BREP-cone is coherent with β |
| r6 Q1 | a guard requiring one witness at two types equal only after conversion | not in 𝒦: every rule's premises form a one-type telescope (§9, PR 1876) |
| r7, round 1 | neutral instance at a P-marked variable | **blocked by (S-∀-nat)**, invertible case: δ₀ ⇝ δ₁ is `inv`, and the projections move along the R-evidence cylinder |
| r7 revised, round 2 | FULL's undisplayed boundary, plus rigid arguments | blocked by (D), which is kept; the opaque-map variant is blocked by unfolding |
| round 3 | opaque O reading an instance | blocked by unfolding |
| round 4 (outbox) | a further rule specialising at f := 1_W; ε(t) against opaque-exported evidence | blocked by unfolding (O → ⊤, and exported evidence becomes the body's), together with (E-act). The added rule is outside the fixed kernel if C4 holds |

On round 4's mechanism in the fixed kernel: I looked for a rule that uses a generic premise and its specialisation at an identity in another premise, and found none. (GRPD-intro) as SUB-uni at h := 1_C and the proposed (FULL-mark) map clause both display their premise. FULL-mark's matcher skips an identity last factor, which identifies u ; 1 with u. But no premise uses both a generic f and its instance, so the mechanism has nothing to act on. That agrees with the author's list.

## 4. Other heads the kernel knows nothing about

- **Neutral projections πᵢ(t; e)** at a marked variable: the subject is a fixed variable, so ≈ cannot move it. Under substitution they are evidence projections, and under conj they are transports. No new head.
- **Context variables under binders.** A variable has no arguments for ≈ to move. Composites with it are coherences, with actions. Under β's σ, a body's variables are substituted, and the body's formers act. No new head beyond the formers' (FU) items.
- **Certificates.** These are checked derivations whose outputs are terms with actions. Their applicability depends on the scheme, not on the inputs. No new head.
- **Stored outputs of closed binders, and lemma names: a real one (C3).** Spec §1.6 and the drafts give some derived terms a name that the checkers read as a clause until the elaborator builds the term:
  - trinit_Δ;
  - trhom_C after `rule-replacements.md` Part B;
  - any (T-…) shortcut kept as a "closure certificate of a scheme".

  Until it is built, such a name is a rigid head over its arguments C and its premise evidence. The surface, with ≈ congruent in all arguments, would identify trhom_C at ≈-related C, and the kernel would have no cell. Either the kernel unfolds these names to their constructed terms, which then must exist as terms and not only on paper, or each gets an action. The same applies to any μΔ output that a checker stores rather than recomputes. rec, η and β have their actions under (FU); only stored *names* are at issue.
- **Evidence for gap marks** (mix intro(e)): it does not transport along changes, as in C2.

## Owner

"Settle what the surface may identify" (the author):
- state C1 in the rule;
- add (E-act) and the canonicity list to item 6;
- decide C2 for gap marks and bare atoms;
- record C3 against the lemma names;
- state C4.

C3 also concerns the threads that own trhom_C and trinit_Δ: "Verify coherence for homwise Steiner diagrams" and the checkers.

## 5. The BREP/INIT counterexample (`reviews/semistrict-surface-heads-r7-display-analysis-check-2026-12-22.md` §5)

### 5.1 Second reading of "in T it is not inhabited": holds

The separating interpretation reads one thing, the constructor of K's evidence argument. It is the right unitor when that argument is (opq-mark) of R, and k otherwise. Everything else is read through bodies. Three points needed checking.
- **Stability under substitution.** An interpretation that reads raw syntax is compositional as long as no rule substitutes *into* a variable carrying H-evidence and then compares the result with an earlier reading.
  - The rules that substitute are head application h[σ], which is read through the body, so raw substitution is used and is consistent, and the binders (BREP's τ, FULL's point, positive contexts).
  - **No binder can bind a user-scheme-marked variable.** Spec §9.3's mark clauses for entries are inv, ps, mix, grpd_k, ⋆^{≤n} and linv_p, and FULL and Λ bind unmarked points and positive contexts. So the constructor of an evidence term inside a binder body never changes under the binder's substitution.
  - The check states this as "no binder of §2 binds an H-marked variable". It is right, and the reason above should be said.
- **Evidence by (S-conj).** At generic s, H-evidence for a cell of type (1_X ; s) ⇒ s *is* T-typable: conj along an `inv` cylinder from R[X, X, s]. So a T-typed c′ = K[X, x, s, k, t′; conj(…)] exists over Δ, and BREP gives c′[τ] ⇛ λ in T.
  - But c′[τ] is not the K-application in the target type: its arguments differ from R[B, B, 1_B] with ρ(1_B).
  - K is opaque and has no action, so nothing joins the two.
  - The interpretation reads conj as "other", so it gives k, consistently.
- **The rules are preserved.** K's type is (x ; s) ⇒ x on both branches. In T, the opq-mark branch arises only at s = 1_X literally, where the unitor has that type. K exports no marks. H has no clauses, so its evidence has trivial semantics. The circle with its generator separates.

So the counterexample holds against the kernel with rigid opaque applications, (O-i).

### 5.2 Does judging modulo unfolding remove it? Yes

Unfolding K to its body k turns the target type into k[τ] ⇛ λ, that is λ ⇛ λ, which the identity inhabits. R unfolds to the unitor and plays no further part. The example's only rigid reader was K.

### 5.3 A variant with no opaque definition? None found

The mechanism needs two things:
- BREP (or INIT) specialising a body typed by conversion at τ, where the conversion becomes literal;
- a **rigid head whose output the kernel's rules do not determine up to contractible choice**, reading the specialised argument.

Once opaque definitions are unfolded, the candidates for the second ingredient are these.
- **Neutral instances and projections of proof-relevant user schemes.**
  - The P-marked variable lives in Γ only, because no binder binds one (§5.1). So inside a body, the instance is inst(hyp_f, δ) with δ typed by conversion.
  - At τ, δ[τ] is a T-telescope that is ≈ to the T-typed δ′. Pure conservativity for telescopes gives an `inv` cylinder δ[τ] ⇝ δ′, and (S-∀-nat) at invertible cylinders (C1) moves the instance along it.
  - **Blocked by (S-∀-nat).** Without it, this *is* an opaque-free variant: round 1's mechanism inside a BREP body.
- **(DES) destructors** t⁻ˡ at a converted argument: two inverses are joined by `inv` cells derivable in T from λ and ρ. So no separating type exists. Not a variant.
- **Lemma names read as clauses** (trhom_C, trinit_Δ; C3). Their outputs are fillers or initial-algebra data, unique up to contractible choice by derivable rules ((T-ctr), INIT's uniqueness). So any two are joined in T. **Not a variant, provided each such name has its uniqueness derivable.** This narrows C3: it bites only for a name without derivable uniqueness.
- **Context variables typed by conversion.** A Δ entry y : p ⇛ q with p : (s ; 1) ⇒ s and q : (1 ; s) ⇒ s is ≈-typable, and it becomes a T-type at s := 1. But y is generic: no interpretation can read it, and rec_τ's value at y is fixed by τ. With no reading head, there is no separation. Not a variant.
- **Gap-mark evidence** (mix intro(e)) is displayed under (D) and read by no rigid head. Not a variant.

**Conclusion.** Unfolding together with (S-∀-nat) at invertible cylinders removes every known instance of the mechanism. Unfolding alone is **not** enough: neutral instances inside BREP bodies are an opaque-free variant unless (S-∀-nat) is adopted. The display-analysis check's recommended repair, recorded conversion, is an alternative to unfolding for opaque heads. It is not needed for these examples once opaque definitions are unfolded.
