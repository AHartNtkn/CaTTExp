# Check of the researcher prompt on the smallest uniform type theory

*2026-12-23, thread "Ask researchers for the smallest kernel". The prompt is `../conjectures/answered/smallest-uniform-type-theory-prompt-2026-12-23.md`. The readers were subagents of that thread, given only the text of the prompt and no project context. Their mathematics is by hand, argument level.*

| Reading | What it looked for | Outcome |
|---|---|---|
| 1 | can it be followed; cheap answers; steering | seven things to fix, all applied. The main ones: hypotheses under a quantifier, what a universal property means, whether new judgments are allowed, a side condition that hides a proof |
| 2 | is every statement true in (∞,ω)-categories; are the citations right | no wanted result flatly false. Fixed: the operation case of the suggested coherence condition, "no object classifies propositions" (D¹ does, classically), the versions of Cat_ω, the join construction without a universe (Uemura, Prop. 4.7; Sattler–Wärn, §7.1) |
| 3 | both, on the revised text, by a new reader | nothing that has to be fixed; six improvements, applied |
| 4 | §3.5, the results that joined `../wanted-results.md` during the work | three things to fix, applied: the simplex category is only the 1-core of the object of fibres of the ordinals, actions of a group on a general object, and the example for naturality of terms |

The edits after reading 4 use the replacement texts of its report, and one added sentence says that the list of results is not closed. They were not read again by a new reader.

*Collapse test (`../conjectures/README.md`).* The prompt states one rule set, CaTT's (coh), and says that it is unsound in 𝒦 as it stands. Readings 2 and 3 tried the suggested replacement on small pasting contexts (one object, arrows, vertical composites, whiskerings, two and three adjacent 2-cells, a 3-cell beside a 2-cell). It gives the interchanger and not its reverse.

*Against the source list.* Every row of `../wanted-results.md` at 860eda2a is in the prompt, with these differences: "algebras of a monad" is required for monads on a 1-category only; calculus of fractions, and monads given with all higher coherence, are left out; the opposite category as an object and Freudenthal are marked as not required; the naturality of open terms is stated as a property of the theory and not as a statement about 𝒦.
