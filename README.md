# CaTTExp

CaTTExp is the design of a proof assistant in which the basic objects are ω-categories. An ω-category has objects, arrows between objects, 2-cells between arrows, and so on in every dimension, and its laws hold up to higher cells instead of as equations.

The starting point is CaTT, the type theory of Finster and Mimram ([arXiv:1706.02866](https://arxiv.org/abs/1706.02866)), which describes the cells of *one* weak ω-category. The theory here describes the world that *all* ω-categories form together. Its objects are ω-categories, its arrows are functors, and its 2-cells are lax transformations. On top of that it has limits, free objects, function objects and families, so that ordinary mathematics can be done in it. The long-term aim is an internal language for the ω-category of ω-categories that is pleasant to use.

This is a research repository. It holds a specification, two implementations of its rules, and the notes and proofs behind them. It is not a finished proof assistant.

## An example

In CaTT, a diagram of cells that can be pasted together has a composite, and any two ways to write the same composite are joined by an invertible cell. That rule is kept here, with one change: the order in which two transformations are applied matters.

Take functors `f, f' : x → y` and `g, g' : y → z`, with transformations `a : f → f'` and `b : g → g'`. There are two ways to get from `f ; g` to `f' ; g'`, by applying `b` first or `a` first. For lax transformations these differ, and there is a cell from one to the other but not back. In the input language of the checker:

```
import "prelude.ktt"

-- from "b first" to "a first": accepted
coh interchange (x y : *) (f f' : x -> y) (a : f -> f') (z : *) (g g' : y -> z) (b : g -> g')
  : vcomp(whiskL(f, b), whiskR(a, g')) -> vcomp(whiskR(a, g), whiskL(f', b))

-- from "a first" to "b first": the checker has to refuse it
fail coh interchange_back (x y : *) (f f' : x -> y) (a : f -> f') (z : *) (g g' : y -> z) (b : g -> g')
  : vcomp(whiskR(a, g), whiskL(f', b)) -> vcomp(whiskL(f, b), whiskR(a, g'))
```

Here `*` is the type of objects, `vcomp` composes 2-cells, and `whiskL` and `whiskR` compose a 2-cell with an arrow on its left or right. `coh` asks for a cell of the given type, and `fail` marks a line that must be rejected.

## Ideas behind the design

- **Equations are cells.** Two terms are equal only if they are the same expression after substitution, and nothing computes. For example, a map into a product agrees with its components up to an invertible cell that the theory provides.
- **Lax comes first.** Where a construction has a lax and a pseudo version, the rules give the lax one. The pseudo one is had by assuming that certain cells are invertible.
- **The kernel is small.** A rule is added only if it gives a result that is wanted and is not a special case of a better rule. Notions such as fibrations are definitions, not rules.
- **The kernel and the surface are separate.** The kernel is the set of rules that a checker implements, with everything written out. The surface is what a person would write, and it is translated into kernel terms that the checker then checks.

The reasons are in [chapter 0 of the specification](spec/00-principles.md).

## Where to start

| If you want to | Go to |
|---|---|
| understand the theory | [`spec/`](spec/README.md), chapters 0 to 3 first. They assume that you know CaTT |
| see every rule in one place | [`spec/kernel-summary.md`](spec/kernel-summary.md) |
| see worked examples | [`checker/vignettes/`](checker/vignettes), for example [the natural numbers](checker/vignettes/05-nat.ktt), with addition and its associativity |
| know what is proved and what is not | [`notes/spec-status.md`](notes/spec-status.md), chapter by chapter |
| know why a choice was made | [`notes/design-decisions.md`](notes/design-decisions.md) |
| find an open problem | [`notes/open-issues.md`](notes/open-issues.md) for the work list, [`notes/conjectures/`](notes/conjectures/README.md) for mathematical questions |

## Try the checker

`kcheck` is written in Rust and needs only `cargo`:

```sh
cd checker
cargo build --release
./target/release/kcheck vignettes/05-nat.ktt
```

It prints one line for each item in the file, and a total. To try the example above, save it as a `.ktt` file in `checker/vignettes/`, next to `prelude.ktt`, and run `kcheck` on it. [`checker/README.md`](checker/README.md) says which part of the kernel it covers and how its results are compared with the Rocq formalization.

## What is in each folder

| Folder | Contents |
|---|---|
| [`spec/`](spec/README.md) | The specification: the current rules, and chapters that explain them. If a note disagrees with it, one of them has a mistake: please record it in `notes/open-issues.md` |
| [`checker/`](checker/README.md) | `kcheck`, a fast checker for files of kernel terms, and the example files |
| [`rocq/`](rocq/README.md) | The kernel's rules formalized in the Rocq prover, with proofs about them |
| [`notes/`](notes/README.md) | Proofs, comparisons, reviews and open questions, indexed by topic. Notes that are no longer used are in `notes/archive/` |
| [`tools/`](tools/README.md) | Python scripts that generate terms, test conjectures on small cases, and check the notes |
| `scripts/` | Smaller calculations that particular notes refer to |
| `archive/` | An earlier formalization in Agda, kept as a record |

## Making a change

- **A rule:** follow [the steps in `spec/README.md`](spec/README.md#changing-a-rule), which list the files that change together.
- **The Rocq code:** run the script that [`rocq/README.md`](rocq/README.md) names before merging.
- **Any Markdown file:** run both checks below. Each has to report 0 problems.

  ```sh
  python3 tools/check_links.py
  python3 tools/check_note_links.py
  ```

  Markdown reads a formula such as `[f](x)` as a link, so put formulas in backticks.
- **An open problem that you find or close:** update [`notes/open-issues.md`](notes/open-issues.md).
