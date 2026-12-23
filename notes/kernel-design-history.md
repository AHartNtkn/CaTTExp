# Two cases behind the principles of chapter 0, §0.7

*Moved out of the spec on 2026-12-23. "The question of how to say it finitely" has since been answered: a fibration is the context Fib(X) of the kernel sheet, §7 (`fibrations-by-lifts.md`).*

**How it went wrong: the fibration types.** Being a cocartesian fibration was defined by lifting conditions at every level of homs. No finite list of data says that, so five fibration types were made primitive. Each step after that was sound, and each was needed only because of the one before:
- the types had no introduction rule, so a rule for finite certificates was added, with stages and projections;
- induction on invertible cells did not move their elements, so (ind) got an extra clause for them;
- transport along lax cells did not follow from the definition, so it became a further set of rules.

Every review asked whether the next rule was sound. None asked whether the definition was right. The question to ask at the first step was: what does a fibration do, and can that be said by finitely many cells? Transport is what it does, so transport should be the definition, not the repair. How to say it finitely is an open question (ledger S105, item (e)), and until it is answered the kernel does without the five types.

**How it was put right: the invertible cells.** The rules for them had been collected one at a time: reflexivity, induction with its comparison cell, cells from inverse data, and a list of five witnesses that grew whenever a rule made a new kind of invertible cell. Each was sound. Asked for the one idea behind them, the answer was CaTT's own coherence rule, over contexts that may contain invertible cells: such a cell is contracted, and CaTT's condition is asked of what is left. Induction and the witnesses then follow. One operation stands beside the rule, that a cell with an inverse is invertible. It cannot be derived, but that is not why it is there. It is there because a user who has proved an equivalence should be able to use it wherever an invertible cell is asked for (`notes/invertible-cells-by-coherence.md`).

*Source:* this section was written by Claude on 2026-12-23, as an account of its own mistakes in judging additions to the kernel, when Anthony asked what had gone wrong. The items under review by this standard are listed in `notes/ad-hoc-primitives.md`.
