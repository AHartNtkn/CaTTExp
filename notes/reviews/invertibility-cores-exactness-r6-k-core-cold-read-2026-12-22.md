# Cold reading: `conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md` (the k-core version, PR 2138)

2026-12-22, thread "Check kernel derivations and research answers". First reading of any version of this file by this thread.

## Verdict: not final. One substantive gap, the rest wording

**S1, substantive (sent to the author).** The question is whether a *finite term* gives the k-core. The candidate's definition does not show that it is one.
- **A₀ is not defined.** "The evaluation A₀ → X at grade 0 of every groupoid-parametrised globe of Y that passes the k-test" names no object. A reader cannot tell whether A₀ is:
  - a finite coproduct over n < k, which would be enough, because a globe of dimension n ≥ k passes the k-test only if it factors through D^{k−1};
  - a family over 𝔻 → N;
  - something else.

  In each case the prompt should say which, and why it is a term. "Passes the k-test", at a globe of variable dimension, is not one of item 4's predicates as written.
- **The constructor uniform in n, and V_n, are not shown to be terms.** The pseudo n-cell constructor B^♮_n(X) → [Dⁿ, X]^♮ "for each n ≥ k" is either infinitely many constructors, which item 5's finiteness forbids, or one constructor whose target is a cotensor of the sort X by the *varying* globe 𝔻_n over N.
  - Item 5's target condition admits cotensors by *fixed* objects only.
  - The usual way to write maps 𝔻_n → S uniformly as a finite limit is [𝔻, S ⊔ ⊤] ×_{[𝔻, ⊤ ⊔ ⊤]} N. That needs a colimit of the sort in the target, which item 5 forbids.
  - The same applies to "V_n ⊆ [Dⁿ, Y] indexed over n ≥ k through 𝔻", though there Y is fixed, so the trick is admissible in a fixed object.

  Without this, a researcher can answer "the candidate is not a finite term", and stop. **Fix:** state the fibred cotensor as a term, and either
  - extend item 5's target condition explicitly, with the extension stated as an assumption, or
  - restate the candidate so that the target is a cotensor by the fixed object 𝔻, with the base condition picking out the fibre.

**Attacker's pass.**
- No quick proof or counterexample from the listed items. Limit-type terms are excluded by the walking adjunction, and k = 2 reduces through homs to the 1-test, which needs the zig-zag homs of pseudo pushouts that the prompt lists as open.
- Groupoidal Y is a trivial instance. Its k-core is Y, and the candidate is equivalent to Y at the level of the argument. There is nothing to report.
- "Any finite term" was imprecise in the second clause of the Main question. It now reads "a finite term in one object variable Y, built from the formers above".

**Known statements, checked at the strength given.**
- These are correct, by my own check or against the repository's sources:
  - the detection lemma and its proof;
  - the low-core outline (it needs item 8 at both variances, which the prompt includes);
  - the four transfers;
  - the three non-transfers;
  - the pseudo-constructor counterexample (a lax transformation between constant maps D¹ → Y with identity components);
  - the walking triangle, the fibres and the cocartesian lifts of l and r, which I checked by hand.
- The counts 362 and 32 match `reviews/k-core-closure-check-2026-12-22.md`. The lattice-weights claim is a verified researcher answer.
- **Wording fixes applied:**
  - the low-core outline is now said to be an unpublished sketch, not a published proof;
  - Q(X, i), graded sequence and stage points are now defined. They were used but never defined.
- **Left to the author:** "the base change at the poles" names poles that appear nowhere else. One clause saying which suspensions, or which colimit, would fix it.

**Self-containedness and form.**
- No project context.
- It leads with the general question, all k ≥ 2, with k = 2 only as the fallback.
- The walking-triangle and weights paragraphs are long. They are relevant, because they exclude the obvious class of counter-structures, so keep them.
- The title is accurate. The file name's "exactness" is a relic of earlier rounds, but it is not read by the recipient.
- There is no change note in the file, which is right for an outbox prompt.

**Status:** ready to send once S1 is fixed. The wording fixes are applied in this PR.
