# (CYL-ind) as stated in the draft's §5: recheck (2026-12-22, ledger S66)

*Checked: `notes/s-forall-nat-draft.md` §5 (PRs 2183, 2184), and what it uses of `notes/cylinder-induction.md` (statement only; its proofs were not checked). Method: by hand, plus kcheck for §4. Same reviewer as `s-forall-nat-second-check-2026-12-22.md`.*

> **Superseded in part (2026-12-22).** The mark `inv°` proposed in §1 is withdrawn: R1 should be dropped instead, and (S-conj) needs no restriction (§5). See `cyl-ind-check-2026-12-22.md` §11. The findings of §§1–4 stand.

## Verdict

**Not yet, but one change repairs the main points.** The rule itself, applied once, is sound as far as I can see. The problem is that "unconditional" as defined in §5.1 is too strict: it forbids variables, and every use after the first needs the rule at a variable cylinder. That restriction is the option I recommended in the second check (B, option 1), and the recommendation was wrong for the inductive rule. The repair is to track "invertible with no tower" as a mark of its own, which variables can carry.

| Point | Status in §5 |
|---|---|
| A, comparison through ∀-clauses | recursion right; two repairs (§2) |
| B, stability | stable, but too strict to use twice (§1); one instability in the scan of A (§3) |
| C, faces supplied as data | met |
| D, conditions on s and R | met, up to §3 |
| E1, type of the computation cell | met in outline (d_k conjugated along comp) |
| E2, property by certificate | met |
| E3, uniqueness of (DES) inverses | listed as owed |
| F, cylinder as an argument | met |

## 1. The rule cannot be iterated

§5.1 allows no hypothesis leaf. In the premise Γ, δ′ : Π, c : δ ⇝ δ′ ⊢ A, the cylinder c consists of variables marked `inv`. So A may not contain ind at c or at a face of c. But the draft needs that everywhere after the first step:

- **§5.3, level k ≥ 2.** A_k is a type of cylinders whose faces are "the derived nat_{k−1} on the faces of c". Those faces are variables, so A_k is not well formed.
- **§5.3, (C1)–(C5) and canonicity.** These are inductions on types that mention ind at a variable cylinder.
- **§5.1's Q-comparison.** It uses "a generic unconditional cylinder". A generic cylinder is made of variables, so by the definition none is unconditional.
- **§5.7, every action above dimension 0.** The boundary of the action of a cell mentions the action of its ends (§4 has the example).
- **`cylinder-induction.md`.** Its statement concludes over the generic E_δ, so Lemmas 1–4 and Theorem 5 use the form that §5 has given up.

Only level 1 of (S-∀-nat) and the action on object-valued definitions remain.

**Repair: a tracked mark.** Write `inv°` for "`inv` by evidence that uses no tower".
- It is a judgment on evidence. A leaf may be a variable or an opaque name, if that variable or name is itself marked `inv°`. It may not be a clock, a cyclic fixE or a plain `inv` leaf. `inv°` implies `inv`.
- A cylinder of (CYL-ind) has all its cells `inv°`, and so do the variables c in the premise on A.
- A substitution must send an `inv°` variable to an `inv°` cell. An opaque definition exports `inv°` only if its body has it over its parameters.

*Stability.* Under substitution, a leaf becomes evidence that is `inv°` by the condition on substitutions. Under unfolding, the exported leaf becomes the body's evidence, which is `inv°` over parameters that receive `inv°` cells. *Use.* c is `inv°` in A, so the rule iterates, and the conclusion may even be stated over E_δ as in `cylinder-induction.md`. *Meaning in C.* An `inv°` hypothesis is read as an equivalence, which is what the rule's soundness uses. *Coverage.* (S-coh′) cells are `inv°`, so ≈'s cylinders qualify.

**The alternative** is still to drop the restriction by proving soundness in the marked gluing (`kernel-soundness.md` §39.6). Then plain `inv` is enough and no second mark is needed. That is simpler for users, but the proof doesn't exist yet.

## 2. Two repairs to the Q-comparison

1. **The comparison's own cells need the restriction.** §5.1 asks for "a checked `inv` cell between the projections". It is part of the cylinder, so a tower-sourced cell there causes the same trouble as anywhere else in c: in C its ends need not be equivalent. Ask for `inv°`.
2. **Clauses without a ∀.** An ∃-clause can be followed by "Z carries R′" with R′ proof-relevant and no ∀. State that this counts as a ∀-clause over the empty telescope, and that the evidence on it is compared along the cell chosen for Z.

## 3. The exception for opaque leaves, and the scan of A

**The exception survives substitution and unfolding, but doesn't admit the exports it was written for.** If o's recorded evidence has no hypothesis leaf, then it has none after substitution, and unfolding puts in exactly that evidence. So it is stable. But for an export o ⊗ D¹, the evidence uses the parameter e, which is a variable marked `inv`. By §5.1 that is a hypothesis leaf, so the flag is off. §5.4's claim that the evidence is "unconditional whenever the evidence inside b is" is false for the same reason. A small example is an opaque w(e) := whiskL(f, e): it is `inv` only because e is. With `inv°` this is settled, because e is an `inv°` parameter and the export is `inv°` over it.

**The scan of A is not stable as worded.** "A may contain no gap mark and no bare object atom" fails after substitution: a variable of Γ that occurs in A can be replaced by a term that contains one. Such a term is constant along c, so it does no harm. **Repair:** forbid these forms, and formers without an action, only where they depend on δ′ or c. Substitution for variables of Γ adds only constant parts, so this version is stable.

**State the mark clause in §5.2.** §5.7 uses "ind is `inv` when d is", and §5.3 needs nat to be a cell of a cylinder. It should be a clause of the rule: ind(A; d; δ′, c) is `inv°` when d is, and comp is `inv°`. Also say in §5.2 what A ranges over (cell types, evidence, comparisons of evidence), as `cylinder-induction.md` does.

## 4. "Conversion needs no exports" on the `Paths` client

**False with §5.1 as it stands. With `inv°` it holds on this client, assuming the rule is sound.** What the client used, and its replacement:

| Export | Replacement by ind | With §5.1 | With `inv°` |
|---|---|---|---|
| `Paths_D1(e)` | A := Paths(f) → Paths(f₂), d := id | yes | yes |
| `Paths_unit(f)` | its computation cell | yes | yes |
| `src_D1`, `tgt_D1` | A := (T(e) ; src(f₂) → src(f)), where T(e) is ind at e | **no**: A has ind at a variable | yes |
| `Paths_D2(h)` | A := (T(e) → T(e₂)), over e₂ and h | **no**, same reason | yes |
| functoriality (argued before) | A := (T(e) ; T(e₂) → T(e ; e₂)) | **no**, same reason | yes |

So under §5.1 the client can move a point, but can't show that its source is unchanged.

*Machine-checked part.* kcheck has no ind. I checked that each induction with a cell type has its base point d, by name only and over both bodies: `ind-body.ktt` in `tools/researcher-checks/action-exports-2026-12-22/`, 0 failed. The functoriality base point uses the replacement for `Paths_D2`. The inductions themselves are by hand.

**Count:** 0 exports. The client instead writes 4 inductions with their types A (transport, source, target, D²), so its own term is larger, and nothing is generated or cached per definition.

**The admission flag must match §5.2.** §5.7 keeps only "no C2 form". §5.2 also asks that every former in A have an established action, and A's opaque names hide such formers. Until (E-act) is settled, the flag has to record both.

## 5. A question about (S-conj)

Spec §3.9's (S-conj) takes a cylinder "all of whose cells are `inv` by e_c", with no restriction on e_c. Its soundness reads the cylinder as a path in C. By `kernel-soundness.md` §38.7, a tower-sourced cell need not be an equivalence there. So (S-conj) seems to need the same restriction, or the same gluing argument. I have not looked for a counterexample. For "Prove the whole kernel sound" to settle, together with the choice in §1.
