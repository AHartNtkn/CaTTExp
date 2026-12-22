# Anthony's stated preferences

*Collected 2026-12-14 from the project chat, the spec walkthrough and the project standards, for an audit of the design (`archive/design-preference-audit.md`, whose rows are closed). Notes cite these as P1–P14.*

| # | Preference | Source |
|---|---|---|
| P1 | No universes, ever. Lawvere-style binders (System F ∀, (co)ends) are welcome. | standard 5; walkthrough 2026-11-21 |
| P2 | No definitional β/η or other equalities beyond CaTT's; universal properties witnessed by cells. | standard 5 |
| P3 | Rule classes matching the aesthetic and usability of published CaTT variants; "general classes of rules and constructions". | standard 5; project brief 2026-11-18 |
| P4 | Most general version (lax over pseudo) until a concrete reason to specialise. | standard 4 |
| P5 | A growing list of special-purpose rules is "extraordinarily bad"; seek a small fixed set of general principles. | walkthrough 2026-11-21 (F10) |
| P6 | Replace separate commitments by general infrastructure so the systems "unify and simplify" and talk to each other. | project chat 2026-11-25 (S37) |
| P7 | Invertibility should not be special; it is one declared infinite tower among others. | 2026-11-24 (S35) |
| P8 | No mechanism for choosing a class of models; no per-file switches ("why would we allow that in the first place?"); files carry no meaning. Models remain a legitimate justification tool. | walkthrough 2026-11-24 (S31, S32) |
| P9 | "Why are we using strict anything, ever?" Strictness only as a decision device. | walkthrough 2026-11-24 (S29) |
| P10 | Users cannot assert existence: no postulates; assumptions are context variables. | walkthrough 2026-11-23 (S28) |
| P11 | Kernel and surface kept apart; optimisations live above the kernel, proved conservative ("if we only had the kernel, this concept wouldn't arise"). | chat 2026-11-21; walkthrough 2026-11-22 (S19, S24) |
| P12 | The spec states the current answer only, no history. | walkthrough 2026-11-21 (S18) |
| P13 | Why two object constructions (descent and initiality) if one would do? | chat 2026-11-23 |
| P14 | Surface aligned with the kernel rather than with historical convention. | walkthrough Q0.1 |
