# What Anthony said, in context

*Thread "Recheck past decisions against their context", 2026-12-22. This note records Anthony's own words on the design, with the date, any condition, and the design in place at the time. It replaces the table of "stated preferences" of 2026-12-14, which paraphrased some questions and remarks as preferences. Notes cite the P-numbers of §3, so they are kept.*

## 0. The rule

Anthony, 2026-12-22: "The actual context of what systems were in place when acclaimed past decisions were made needs to be noted, because when those context changes, the decision is meaningless."

1. **A decision attributed to a person carries four things:** the exact words, the date, any condition in them, and the design in place (which kernel, and which theorems or counterexamples shaped the options). Without a source it is not that person's decision. Say what it does rest on.
2. **It lapses when the design that shaped its options changes, or when its condition is not met.** A lapsed decision is an open question with an owner in `open-issues.md`. Whatever rests on it is listed and reopened, unless it has other grounds.
3. **A question is not a preference, and agreeing to a proposal is not choosing it.** Record a question as a question, and "that's fine" as agreement to a proposal, naming who proposed it.
4. **Evidence settles a lapsed decision** (standard 3). Anthony is not asked to choose again.
5. **A decision made "by evidence" follows the same rule.** It names the design it was measured on. If one of its grounds is an earlier decision that lapses, that ground is struck and the rest is re-weighed.

**The designs in place.**

| period (UTC) | kernel | what it did to the options |
|---|---|---|
| to 2026-11-18 14:12 | not chosen; P and two-tier L were being compared | – |
| 2026-11-18 to 2026-12-16 06:13 | uniform L: interchange directed inside objects too | proper semistrictness disproved, `inv` not decided by letter rules, marks `ord`, `iord` and `split` needed |
| from 2026-12-16 06:13 | two-tier L | associators and units conservative on the pure part, `inv` exact, every object ordinary |

Quotes marked W are from the spec walkthrough thread. All dates are UTC, so an evening message can carry the next day's date.

## 1. Lapsed or open

| question | what was said | why it is open | owner |
|---|---|---|---|
| **Q0.3**, strictness or insertion in the surface | Anthony's words (2026-12-14, replying to a description of an elaborator that inserts associators and unitors as kernel terms): "hmm, if that can be done everywhere, then this is more convenient than switches. It's essentially something like an "auto" proof feature. If the choice is between this and switches, I'd want this." On 2026-12-22 Anthony said that reading this as a decision was wrong ("I never agreed to that"). The remark is conditional on insertion working everywhere. That is not yet the case, since the filler refuses some holes (`notes/conservativity-reduction.md` §7.3). It was also made when the kernel was uniform L. In Anthony's words (2026-12-22): "that question was asked when we were using the old Uniform L design, which was significantly more restrictive in terms of its options. In particular, we disproved the possibility of having proper semi-strictness in that setting, which is why this question even came up." So the remark has no standing over two-tier L, where semistrictness has not been disproved. **Q0.3 is open.** Anthony, 2026-12-22, on strictness in the surface: "Also, if we use strictness, it should be opt-in. The only reason it was opt-in, again, was because of the uniform setting." Asked whether he meant that it should not be opt-in, he answered: "Yes, if it is opt-in, that is bad. That completely undermines the point." So the live options over two-tier L are strictness that is always on, and insertion. Opt-in strictness is not an option. **Settled by evidence on 2026-12-30 (S87), not by these words:** strictness that is always on (`spec/10-surface.md` §10.2). Earlier, 2026-11-18, before any kernel was chosen: "'Strict by default?' at the end, but not from the beginning. I agree on the ergonomics, but that means this is not an immediate concern." | conditional on insertion working "everywhere", and made over uniform L | thread "Settle what the surface may identify" (S66) |
| **Strictness as "an opt-in convenience"** (formerly S6, S19) | W 2026-11-22: "I explicitly endorsed strictifying 2-of-three operations (associators and unitors, or some other combination) in the *user facing* language, just not the core. This would be implemented by rewrite rules, and similar rules can be added for other things." | "Opt-in" was never in Anthony's words. It was the notes' gloss, and Anthony rejected it on 2026-12-22: "if it is opt-in, that is bad. That completely undermines the point." What stands is "not the core". An earlier message fits this: on 2026-11-18 (before any kernel was chosen), "'Strict by default?' at the end, but not from the beginning. I agree on the ergonomics, but that means this is not an immediate concern." | same thread, as part of Q0.3 |
| **Trust by re-checking (S62), for an always-strict surface** | W 2026-11-22, on re-checking everything in the kernel: "this is a shit design. […] we can verify that any conservative extension of the kernal is actually conservative […] Forcing everything through the kernel, like, actually, would result in a horrendously slow and memory hungry system." On 2026-12-16 at 06:01 Anthony forwarded six external notes, one of which argues for re-checking with sharing, with "I also got this collection of notes, which I think are right". | S62 was then settled by the comparison in `trust-policy.md`. For producers that emit kernel terms it stands: sharing answers the cost objection, and the reasons do not depend on the kernel. But it was worked out while uniform L was still the kernel (merged at 06:15, two minutes after the switch was chosen and before it was carried out). Strictness was not conservative there, and so trust by a conservativity theorem had no strict surface to apply to. Under two-tier L it may have one. Whether an always-strict surface is elaborated and re-checked, or trusted by a theorem, has not been compared. **Compared and settled 2026-12-30 (S87):** it is elaborated and re-checked, with sharing (`trust-policy.md`, scope note). | same thread, as part of Q0.3 (S87) |

## 2. Decisions that stand

None of these depends on uniform L, except where the last column says so.

| decision | words and date | whose choice, and what it rests on |
|---|---|---|
| **Two-tier L is the kernel** (spec §0.4) | 2026-12-16 06:09: "I made the choice because you convinced me that uniform L was forced by our canonical model. I would likely have told you that uniform L is simply wrong, *not* more general, had I been informed it didn't match our intended model". At 06:13 Anthony picked "Two-tier L is the kernel" on a decision card. | Anthony's choice. Condition: it matches 𝒦, whose homs are ordinary ω-categories. If the reference model changes, this lapses. The earlier choice of uniform L (2026-11-18) lapsed for exactly this reason. |
| **Kernel and surface kept apart** (§0.5) | 2026-11-21: "'Kernel and surface kept apart' yes, that's essential." | Anthony's agreement to the principle as proposed. |
| **Q0.1**, diagrammatic order | W 2026-11-23: "I think it makes the most sense to make everything as aligned as possible. Asking the user to do busy work in their head that's not actually necessary seems pointless to me, and I don't see the point of picking something just because it's historically common. We should pick the objectively best option, ignoring past choices, here and now." | Anthony's principle. Both kernels are diagrammatic. Writing application as `x ; F` is the notes' inference from it, not something Anthony said. |
| **Q0.2 and Q6.1**, elements as `x : ⊤ → C` | W 2026-11-23: "Intuitively, the correct thing would be to just have A. If a user wants to define a macro like `El(C) := ⊤ → C`, they can do that themselves." | Anthony's choice. |
| **Q1.1**, distinct names | W 2026-11-23: "I agree. I think A is the better choice here." | Anthony's agreement with the recommendation. |
| **Q1.2**, top-dimensional arguments | W 2026-11-23: "Yeah, that's fine." | Agreement to a proposal. One reason given for it was that arguments are matched by plain syntactic comparison. If the surface converts up to ≈ (Q0.3), that reason has to be re-checked (S87). |
| **Q1.3**, contexts in any order | W 2026-11-23: "I can accept then. We can continue." | Agreement to a proposal. |
| **No postulates** (P10, S28) | W 2026-11-23: "The user should not just be allowed to assert the existence of something. Postulates, as you've described them, are fundamentally incompatible with everything." | Anthony's choice. |
| **No switch for the class of models** (P8, S31, S32) | W 2026-11-24, on "the file states its setting": "Why would we allow that in the first place?" Then: "I'm not saying that we should never use models at all […] You said there's a switch so that you can change the intended set of models. That's what I'm objecting to." | Anthony's objection. It was to the uniform-L law switches, which are gone, and it is worded generally. On the same day Anthony also said that "the project doesn't have the intent of adhering to any particular model", while on 2026-12-16 they spoke of "our intended model". Spec §0.1 reads both as: 𝒦 is the reference model, and there is no menu of models. |
| **Files carry no meaning** (P8) | W 2026-11-24: "files should not have semantic meaning." | Anthony's choice. |

**Sections (Q3.3 D).** W 2026-11-24: "One option, which would get you the kind of ergonomics that I think you were gesturing at, is to have local environments and declarations". This was offered as an option, over uniform L's marks. It was adopted on 2026-12-16 on measurements over two-tier L, so it rests on those.

**How surface choices are made.** 2026-11-20: "When we actually do get to the implementation side, I'd like to be much more involved with the process. Having, you know, different ergonomic aspects and capabilities explained to me fairly slowly and deliberately to make sure I fully digest what's being made." This asks for explanation. It does not reserve the choices, which standard 3 leaves to the evidence. Q2.2–Q9.4 were settled by evidence on 2026-12-16 without being explained to Anthony, so they are **provisional** until the walkthrough has covered them (ledger T7). §4.1 says which to start with.

**A changed request is announced once.** 2026-12-22: "You are overcomplicating this. Just never, ever send me a reminder to tell them to reread something." The context: Anthony had been told more than once about a request that hadn't changed in between. Asked what a "reminder" is, the coordinator explained it as bringing up a reread Anthony has already been told about, and said it would mention a real change once and not again. Anthony replied "Thank you." Changing a request in place is still fine. So the rule is: when a request really changes, tell Anthony once, and never bring that version up again. Anthony passes each such message on immediately, so repeating it sends the researchers back to unchanged text. This is about working with Anthony, not a design decision, so it does not depend on the kernel.

## 3. The preferences P1–P14

The project standards are Anthony's rules for the project. Where a row below only restates a standard, the words behind it are given.

| # | what holds | the words | note |
|---|---|---|---|
| P1 | A universe is a research goal. No universe rule enters the kernel until a definition fits its style, with soundness and canonicity proved. | 2026-12-23: "We could have a research program looking for the appropriate notion of (infinity, infinity)-universe, I don't consider that open questions a blocker." and "You can change the rule." This replaces "No universes, ever", from 2026-11-18: "'U0 for now, U_fp later?' how about neither, ever?" | Standard 5. On Lawvere-style binders the words are weaker than the old "welcome": W 2026-11-21, "I would not be opposed to some adaptation of (co)end calculus concepts, if possible." |
| P2 | No definitional β/η **in the kernel**; universal properties are witnessed by cells. | 2026-11-18: "'Definitional β for FREE-ELIM' I don't like it, and it clashes with the core aesthetic of the theory." | Standard 5, which is about the kernel. Asked on 2026-12-22 (over two-tier L) whether it should say so, Anthony answered: "Yeah, I think it's fine for the kernel, which things are judged against to not be strict, and strictness to be judged against them. I was mainly talking about the circus that the user actually sees." ("Circus" is read as a slip for "surface".) So surface strictness is a separate question, judged against the kernel (Q0.3), and standard 5 is no argument against it. |
| P3 | Rule classes matching the aesthetic of published CaTT variants. | Project brief, 2026-11-18. | Standard 5. |
| P4 | The most general version until there is a concrete reason to specialise. | 2026-11-18: "All I meant was that we should steer towards the most general version until we have a concrete reason to do otherwise." | Standard 4. This reply was what led to uniform L. The words of 2026-12-16 in §2 limit it: a theory is not more general for having models that do not match 𝒦 (spec §0.4). |
| P5 | A growing list of extra rules is a defect. | W 2026-11-21: "'a growing list of extra rules' that's actually extraordinarily bad." | "Seek a small fixed set of general principles" is the notes' conclusion from it. |
| P6 | Look for general infrastructure in place of separate commitments. | 2026-11-25: "I suspect it would be possible to replace some of the existing commitments with more general infrastructure that would unify and simplify and allow the disparate systems to properly talk to and collaborate with eachother." | A conjecture, which `unified-engine.md` investigates. |
| P7 | *A question, not a preference.* | 2026-11-24: "I do wonder if they're even necessary or desirable in the first place. […] Is there any reason why we need to treat invertibility specially instead of just having it be handled like any other infinite tower of coherences […]?" | Answered on evidence in `mark-schemes.md`. Schemes rest on that comparison (`design-decisions.md` §9), not on this row. |
| P8 | No switch for the class of models; files carry no meaning. | See §2. | |
| P9 | *A question, not a preference.* | W 2026-11-24: "Why are we using strict anything, ever?" | Asked about the strict free objects in the kernel's side condition (S29). "Strictness only as a decision device" was the answer given, and it is about the kernel. It says nothing about the surface. |
| P10 | No postulates. | See §2. | |
| P11 | Kernel and surface kept apart. | See §2. | The old quote for this row, "If we only had the kernel, this concept wouldn't arise in the first place, right?" (W 2026-11-22), is a question about homotopicality (S24). |
| P12 | The spec states the current system, not its history. | W 2026-11-21: "'An earlier version of this section' Why are historical notes part of the spec?" | Also S84, 2026-12-22. |
| P13 | *A question, not a preference:* what descent gives that initiality does not. | 2026-11-23 (F12). | Answered in `descent-vs-init.md`. |
| P14 | The surface is aligned with the kernel, not with convention. | See Q0.1 in §2. | |

Two items elsewhere are also questions or remarks rather than decisions:
- **Invertibility is the coinductive notion** (`free-objects.md` §0 item 4). On 2026-11-18 Anthony answered the question "inductive or coinductive invertibility" with "this isn't a quesiton." The reading there is that of the CaTT models and ICaTT, and it rests on those.
- **Defining rules away** (S51, S53, S74, S78) came from Anthony's questions. The results rest on their proofs.

## 4. What rests on a lapsed decision

| item in the current design | what it took from the lapsed decision | now | owner |
|---|---|---|---|
| Q5.1, derived constructions both by name and by automatic insertion | the insertion half cited Q0.3 | The named half stands: the names are user abbreviations (Q1.2), used throughout the vignettes. The insertion half was open with Q0.3. Settled by evidence 2026-12-30: cells between ≈ ends are inserted, as part of strictness (`spec/10-surface.md` §10.2). | settled (S87, closed) |
| Q9.4, fillers run at every hole | cited Q0.3 | That the filler never fails on parallel pairs with equal normal forms still holds (`FillTotal.fill-ok`). Whether the surface fills silently was open with Q0.3. Settled 2026-12-30: gaps between ≈ ends need no fill, and other holes are filled where the user writes `?`. | settled (S87, closed) |
| S62 for an always-strict surface | see §1 | the project's choice on evidence, 2026-12-30, not an answer to the whole objection: elaborated and re-checked, with sharing. It answers the cost half only as far as measured, on small files (`trust-policy.md`, scope note) | settled (S87, closed) |
| Q1.2's matching | see §2 | stands; its reason has to be re-checked if the surface converts | same (S87) |
| Q4.2, bases written as contexts | cited Q0.3 as one ground | stands on the measurement in `14-diagrams` | – |
| Q7.2, pattern matching with β inserted; Q9.3, the same for families | called β "the same kind" of cell as Q0.3 inserts | stands: β is `inv` by BREP's head marks (measured), and β is not part of ≈, so it is inserted under either answer to Q0.3 | – |
| Q8.3, implicit currying | same | stands on `15-multimaps`: the types fix each step, and only invertible cells are inserted | – |
| The inserter in `checker/` (`insert.rs`, `fill.rs`), S73(a), `surface-producers.md` | built for insertion | useful under either answer, since a strict surface that is re-checked needs the same cells. Not evidence for insertion. | S73's owner |

### 4.1 Where the walkthrough should start

All of Q2.2–Q9.4 are provisional (§2). They were measured with the two-tier checker, so none now depends on uniform L. By how much each depends on strict or inserted coherences:

| group | questions | what to explain |
|---|---|---|
| 1. Settled only with Q0.3 | Q5.1 (automatic half), Q9.4 | whether the surface closes gaps without being asked |
| 2. Inserts cells, for a reason of its own | Q7.2, Q9.3 (β), Q8.3 (currying) | which cells are inserted, and that they are always invertible |
| 3. Touched by Q0.3 at the edges | Q4.2 (bracketings in a base are visible unless the surface is strict); Q5.2 (showing generated terms, which includes inserted ones); Q1.2, settled earlier (matching up to ≈) | what changes on screen under each answer to Q0.3 |
| 4. First raised over uniform L, then measured over two-tier L | Q3.3 (its options were about the marks `ord`, `iord`, `split`); Q2.3 (what an error can print); Q2.2 and Q3.1 (first counted on 2026-11-18) | the two-tier measurement |
| 5. Independent of both | Q3.2, Q4.1, Q6.1, Q6.2, Q6.3, Q7.1, Q8.1, Q8.2, Q9.1, Q9.2 | – |

## 5. Decisions made by evidence while uniform L was the kernel

`two-tier-redecisions.md` re-examined `design-decisions.md` §§1–15 on 2026-12-16. This is a second pass over what is still live there, asking only whether a reason depended on uniform L.

| decision | date | result |
|---|---|---|
| §2, bases read weakly | 2026-11-20 | stands: homotopicality is undecidable whatever the interchange |
| §3, the Gray templates | 2026-11-20 | stands: they derive everything the alternative does and more, are decidable, and are exact over the lax-grid model |
| §4, shape row K2 | 2026-11-21 | already replaced by one sort (§10) |
| §7, colimits and free objects as initial models | 2026-12-14 | stands: soundness comes from the INIT theorem. The one uniform-L obstacle is gone (A3). |
| §8, contraction | 2026-12-14 | already replaced by the row (×-out) |
| §9, mark schemes | 2026-12-14 | (a) and (b) stand: they derive strictly more, in either kernel. (c), the object modes, is moot. |
| §10, one sort in chapter 8 | 2026-12-14 | stands: soundness and exactness are over Cat_ω, and the conservativity condition (C5⁺) is the same for both options |
| §13, BREP | 2026-12-15 | stands: the reason was one schema in place of two, with initial models derived from it. `two-tier-redecisions.md` §3 lists it as unchanged. |
| §14, split marks as theorems | 2026-12-16 | moot |
| §15 (S62), trust by re-checking | 2026-12-16, at the switch | stands for producers of kernel terms; **open** for an always-strict surface (§1) |
| §18, invertibility as a judgment with evidence | 2026-11-24 | stands: the limit on decidable judgments (Theorem 3.3 of `marking-alternatives.md`) is stated for two-tier L and for P. A4 replaced the certificates inside the judgment. |
| Surface decisions Q2.2–Q9.4 | 2026-12-16, after the switch | measured over two-tier L; only the grounds listed in §4 are affected |
