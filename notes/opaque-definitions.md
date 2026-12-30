# Opaque definitions: opacity without postulates (2026-12-16, ledger S76)

> **This note is about an earlier kernel**, which had a judgment for marks. In the present kernel invertibility is data, given by cells of type t ≡ u (`spec/03-invertible-cells.md`). So the interface of an opaque definition is its context and its types, and the clause (opq-mark) is not a rule: a definition is exported with the data that it is invertible as further entries (chapter 1, §1.6). §4.5 is about the present rules.

*Thread "Add opaque definitions without postulates". Prompted by point 1 of the external "blind spot" review that Anthony forwarded on 2026-12-16: under `trust-policy.md` §4.2 every `let` is a transparent shared node, so a change to a proof can break clients that used its unfolding. Companion files: `checker/vignettes/19-opaque.ktt`, `20-opaque-refactor.ktt`, `checker/vignettes/opaque/`; Agda `archive/agda/src/CaTTExp/Opaque/`.*

## 0. Result

- **Adopted: opaque definitions.** A block `opaque S … end S` checks its typed `let`s as ordinary transparent definitions. At `end S` each one becomes an **opaque head**: an operation head (spec §1.1) whose arity context, type and marks are the ones its body was checked at. Its kernel rule is the head rule (op), and one mark clause (opq-mark). No rule reads the body. So a client can depend on the interface (name, parameters, type, marks) and on nothing else.
- **It is not a postulate.** An opaque head comes with a body that the kernel checked. Unfolding each opaque head into its body maps every derivation to a derivation without opaque heads (§4). So a judgment that does not mention an opaque head is derivable with opaque definitions exactly when it is derivable without them (conservativity), and every model interprets the head as its body (soundness). The signature stays closed to *assumptions* (spec §1.6, ledger S28). The one thing a user adds is a head that is eliminable by construction.
- **No new definitional equality.** Making a definition opaque removes an identification instead of adding one. o[σ] is a head node and is not identical to b[σ]. Equality stays syntactic identity, and standard 5 holds.
- **Proved.**
  - The unfolding theorem is **Agda-checked** for CaTT with heads, marked contexts, any pasting predicate and any side condition (`CaTTExp.Opaque.Conservative`: `tm'`, `conservative`). The mark judgment is a parameter there, and its stability under unfolding (`MarkUnf`) is a hypothesis.
  - `CaTTExp.Opaque.Example` discharges that hypothesis for a judgment with variable marks and (opq-mark), and runs a closed instance.
  - For the kernel's own mark judgment, stability is argued rule by rule (§4.3). Its Agda proof is open: S76(a).
  - An independent review found the Agda honest, with caveats. They are addressed here and in the headers.
- **Prototyped and tested.**
  - `kcheck` has the kernel rule and the `opaque` block. `--unfold-opaque` re-checks every check that mentions an opaque head after unfolding all of them. That is the theorem, tested on the implementation.
  - The refactoring test: vignette 05's arithmetic is written once against the interface of addition (`opaque/client.ktt`), then checked over two different implementations of addition (vignettes 19 and 20). Both pass unchanged, and both pass `--unfold-opaque`.
  - Without an opaque block, the same change to `add` breaks vignette 05's proofs of `add_z` and of the uniqueness step. Both are recorded as negative controls in vignette 20.

## 1. The problem

Under `trust-policy.md` §4.2, a definition denotes its unfolded tree, and identity of terms is identity of unfolded trees. Inside one file this is what makes sharing free. Across a library it has a cost: a client can use the unfolding of a definition, and nothing marks the places where it does. In vignette 05:
- `add_z := beta(N; N, m, succ; top; z)` has type `comp(zero, add(m)) -> m` only because `add(m)` *is* `rec(N; N, m, succ)`;
- `assoc_maps` applies the raw cone rule at `rec(N; N, plus(m, n), succ)`, which is `add(plus(m, n))` only by unfolding.

So any change to the body of `add`, even to an equivalent term, breaks both. Vignette 20 measures this. With `add(m) := gen ; rec(N; N, m, succ)` (a different term of the same type), 05's proofs fail with "the term has type comp(zero, rec(N; N, m, succ)) -> m, expected comp(zero, add_t(m)) -> m" and "the term has type h -> rec(N; N, m, succ), expected h -> add_t(m)".

How much existing code relies on unfoldings? `kcheck --opaque-all` makes every typed `let` opaque the moment it is checked:
- Over the vignettes 01–17, **75 of 756 items fail**, cascades included.
- The failures sit in the files that build objects by BREP (05 ℕ: 14, 12 ℕ with insertion: 14, 17 producers: 17, 07 S¹: 8, 06 ℤ: 6, 09: 4, 13 trees: 4, 10: 3, 16 DESC: 3, 04 limits: 2).
- Files of pure coherences or marks lose nothing.

The failures are the places where a proof uses a definition's universal property (β, η, cone cells) through its unfolding. That is the part an interface has to export (§5).

## 2. Options (standard 3)

| | A. Opaque heads in the kernel (adopted) | B. Opacity in the surface only | C. Interface as context variables | D. Status quo (transparent only) |
|---|---|---|---|---|
| What the kernel checks for a client | the client, against the heads' interfaces | the client after unfolding (opacity is an elaborator discipline) | the client, in a context that declares the interface | the client, unfolded |
| Change a body, keep the interface | clients unchanged, not re-checked | clients unchanged in source, re-checked unfolded (passes by the theorem) | clients unchanged; the instantiation is re-checked | clients that used the unfolding break |
| Can the interface say `add(m)` for a parameter m? | yes (a head has an arity) | yes | no: a context variable is a cell with fixed boundary, so `add : N → N` cannot take m. Needs currying through an internal hom or multimaps | n/a |
| Trusted base | grows by the rule (op) at opaque heads and (opq-mark), with the conservativity theorem | unchanged | unchanged | unchanged |
| Cost of checking a client | per use, one interface instance | per use, the unfolded body (shared) | per use, one variable | as B |
| Stability of statements that mention a proof (a 3-cell about `assoc_maps`) | stable | stable in source; kernel-level types still change | stable inside the section | breaks if the proof changes |

**Worked examples.**
1. *Reimplementing `add` (vignettes 19 and 20).*
   - Under A, the client file is imported unchanged over both implementations and checks.
   - Under B, it also checks, but the kernel sees a different term each time.
   - Under C, `add`, `add_z`, `add_s` and `add_uniq` must be context variables. `add(m)` is not expressible: `m : ⊤ → N` would have to be curried into `add : ⊤ → [N, N]` with evaluation cells, and every client lemma carries the interface as section assumptions.
   - Under D, the client breaks (§1).
2. *A boundary that names a proof* (`client.ktt`: `assoc_maps(m, n) -> assoc_maps(m, n)`). Under A, the type contains the head `assoc_maps`, the name of the client lemma whose proof is `add_uniq`'s. Its kernel type is the same whatever `add_uniq`'s proof is. Under B and D the kernel type is the unfolded proof, and it changes when the proof does.
3. *A coherence over opaque terms.* `id2(dbl(f, g))` checks: heads may occur in a coherence's arguments. `coh dbl_comp : dbl(f, g) -> comp(f, g)` is rejected: heads may not occur in a coherence's type (spec §1.4, S69). Under every option the coherence `comp(f, g) -> comp(f, g)` exists. An opaque block does not hide the fact that dbl(f, g) is comp(f, g) from coherences, because it hides it from everything.

**Why A.**
- B gives source stability only. The kernel's types still change with the bodies, so certificates, cached checks and any statement-level tooling (S73, hole display) see the unfolding.
- C cannot express parameterized interfaces without currying, which in this kernel means internal homs or multimaps at every use (no Π, no universes; standard 5).
- D is the problem.
- A's price is one kernel rule, and it is an instance of a rule the kernel already has: an opaque head is an operation head (§1.1, (op)). The only new obligation is the conservativity theorem, which is proved.
- A and B can coexist: `--unfold-opaque` is B's check, run as a test of A.

## 3. The rule

### 3.1 Kernel

A **opaque definition** is a signature entry o with:
- an arity context Δ_o (marked);
- a type B_o with Δ_o ⊢ B_o;
- a finite set of marks M_o;
- a body b_o.

Δ_o and B_o may mention earlier opaque heads, never o. The entry is admitted when, with the earlier heads unfolded, |Δ_o| ⊢ b_o : |B_o| and |Δ_o| ⊢ b_o m for every m ∈ M_o. These are ordinary kernel judgments, checked once when the entry is made.

```
        Γ ⊢ σ : Δ_o                                         Γ ⊢ σ : Δ_o     m ∈ M_o
  ───────────────────────  (op) at an opaque head            ───────────────────────  (opq-mark)
   Γ ⊢ o[σ] : B_o[σ]                                              Γ ⊢ o[σ] m
```

- o is a head, so it is excluded from a coherence's context and type (head-free, §1.4).
- The body is never read by a typing or mark rule, so a derivation that uses o depends on (Δ_o, B_o, M_o) only (**interface stability**, true by construction).
- The checker stores M_o as the marks it derives for b_o over Δ_o. For cells these are `inv` and `ps`; for objects, the object atoms closed under entailment. They are positive information: o[σ] gains no mark from σ beyond what the (opq-mark) clause and the type-reading clauses (OBJ-k, INV-obj) give. b_o[σ] may have more marks, for example when σ sends a parameter to an `inv` cell. Those are the implementation's marks and are hidden. A parameter's marks are required of the argument, as for any substitution.
- Object formers do not see through an opaque object. If `N` were opaque, `rec(N; …)` would be rejected, because the former needs `Mu{…}`. An abstract type exports its operations as opaque heads instead.

### 3.2 Surface

```
opaque Add
let add (m : top -> N) : N -> N := rec(N; N, m, succ)
let add_z (m : top -> N) : comp(zero, add(m)) -> m := beta(N; N, m, succ; top; z)
…
end Add
```

- Inside the block the `let`s are transparent: `add_z`'s body is checked at `comp(zero, rec(N; N, m, succ)) -> m`, which is its declared type unfolded.
- At `end Add`, in order, each `let` is re-elaborated from its declared parameters and type, with the earlier names of the block already opaque. So `add_z`'s interface names the head `add`.
- The elaborator checks that this interface unfolds to the one the body was checked at, stores the marks, and replaces the name by the head.
- An opaque `let` must have a declared type. Transparent `let`s are unchanged.

## 4. Soundness and conservativity

### 4.1 Statement

Let 𝕊 be a signature, and 𝕊 + o its extension by one opaque definition. Unfolding |−| replaces every o[σ] by b_o[|σ|] and is the identity elsewhere.

**Theorem.** If Γ ⊢_{𝕊+o} J, then |Γ| ⊢_𝕊 |J|, for each judgment form: contexts, types, terms, substitutions into o-free contexts, and marks.

**Corollaries.**
- *Conservativity:* if Γ and J do not mention o, then Γ ⊢_{𝕊+o} J implies Γ ⊢_𝕊 J.
- *Soundness:* a model of 𝕊 is a model of 𝕊 + o with ⟦o⟧ := ⟦b_o⟧.
- *Telescopes:* opacity is iterated by unfolding the last head first.

### 4.2 Proof

Induction on the derivation, one case per rule. Three facts do the work:
1. **Unfolding commutes with substitution on o-free syntax:** |A[σ]| = A[|σ|] when A does not mention o. Every type a rule instantiates by a substitution qualifies: a coherence's type (head-free), an earlier head's interface (written before o), and o's own interface.
2. **The substitution lemma of 𝕊**, for typing and marks. It gives |Γ| ⊢ b_o[|σ|] : B_o[|σ|] and the marks M_o at the (op) and (opq-mark) cases for o.
3. **Every other rule is unfolding-stable** (§4.3): its premises about syntax hold of the unfolded terms whenever they hold of the opaque ones.

In the Agda proof, (1) and (2) are lemmas and the rules of §1 are cases. The mark judgment is a parameter whose stability under unfolding (fact 3 for marks) is a hypothesis.

### 4.3 Per-rule audit (fact 3)

A rule is unfolding-stable when each premise that inspects syntax is preserved by |−|. Equality premises are preserved by any function. The danger would be a *negative* premise, one that holds of o[σ] but fails of b_o[σ] ("t is not of the form …", "t does not mention x" is fine since unfolding only removes variables). The audit found none outside head-free data.

| Rule class | Syntactic premises | Why stable |
|---|---|---|
| Structural (ε), (ext), (⋆), (→), (var), (⟨⟩), (ext-sub) | lookup | entrywise unfolding (Agda `ctx'`, `ty'`, `lookup-unf`) |
| (coh) | Δ ⊢ps, SC_𝔉(Δ, t →_A u), Var(…) = Var(Δ), head-free | all are about Δ and t →_A u, which are head-free and hence o-free; only σ unfolds (Agda, coh case) |
| (op), other heads | Valid(h); the interface | Valid(h) is about h; the interface is o-free (Agda, `early` case) |
| (op) and (opq-mark) at o | none | the body's derivation, substituted (Agda, `last` case; `hdSub` supplies the unfolded σ) |
| (MARK), substitution preserves marks | declared marks of entries | unchanged by unfolding |
| (COH) and its clauses (COH-inv), (OP-inv), (OP-ps), (INV-fac), (PS-fac), (INV⇒PS) | marks of the arguments γ; F(Δ, μ_γ) | Δ is head-free. Each argument's marks only grow under unfolding (induction), and invertibility in F(Δ, μ) is monotone in μ: adjoining more inverses keeps every inverse |
| (OBJ-k), (INV-obj), (OBJ-seg) | object marks of objects in the type | object marks of o[σ] are M_o ⊆ marks of b_o[σ] (substitution); entailment closure is monotone |
| (DES), (DES-inv), BREP head marks, (LAM-inv), FULL-mark, the evidence layer | a mark premise, or the former of the term | mark premises: by induction. Formers: o[σ] is not a former, so such a clause never fires on it; it fires on the unfolding at most more often |
| BREP positivity and target condition | the shape of Δ's and Φ's types; "X-free"; "W over Γ alone" | an opaque term counts as X-free only when its arguments are, and is otherwise rejected (it is not a positive former). Freeness of variables is preserved because unfolding never adds variables |
| BREP formation, legs, Λ, β, η, cone, (C1)–(C4) | typing premises | by induction |
| (T-lim), (T-init), (O-init), per-scheme certificates | object marks; recognised sources | monotone; an unrecognised (opaque) source only removes marks |
| FULL, SUB | typing and mark premises; a closed level profile | by induction; the profile is a list of marks |
| DESC | the computed context Desc^μ(Γ; γ) (Gray cylinder of Γ) | the cylinder needs t↑, which the kernel builds only for coherences (S46), so an opaque head in Γ is rejected. Rejection only |
| Chapter 8: planar substitution, rows, (GB-cut), (GB-dcut) | matching against templates of formers and variables | a successful match of o[σ] at a template variable is still a match after unfolding; at a former position it fails |

The checker implementation (`checker/src/check.rs`) follows this table:
- `infer` of `Opq` is (op).
- `inv_raw`, `ps_raw` and `obj_marks` of `Opq` read the stored marks.
- `pure_head` rejects `Opq` in a coherence's context and type.
- `positive_src` treats an `Opq` that mentions Δ as non-positive.
- Every other clause falls through on `Opq` to "no mark" or a rejection.

### 4.5 The rules of the present kernel, and the morphism program (2026-12-23) [argued, read]

> **Simpler since 2026-12-23** (`morphisms-by-contraction.md` §3). The type of a morphism does not read the form of a term any more, so it commutes literally with unfolding. The row below that is not stable is gone, and so are the moves ϑ: ‖–‖ is plain unfolding.

> **Read 2026-12-23 (`reviews/opaque-unfolding-check-2026-12-23.md`).** Conservativity holds. The moves are needed at operation entries too, when an opaque head is inside a source or target (P2). Unfold the whole telescope at once, and there is one move for each entry, however deep the definitions are nested. The statement for the kernel of the sheet, without marks, is in §3 there.

*Thread "Review the conservativity reduction proof", for the statement in `theorem-r-proof.md` S.6.*

**The new rules pass the audit of §4.3**, except one. These are:
- the planar coherence rule with contraction, (coh-β), (eqv) and the entry forms;
- the signatures, the first and last classification, (form), (lift), (unit), (nat), (nat-β), (shape);
- Img, (full), (img), (cells);
- (DESC), (DESC-maps) and their duals, (A1), (C1′), `trunc n`.

Their syntactic premises are typing premises, tests on head-free data, or matches against formers, which an opaque head fails. The classification of an expression as K reads only "an object over Γ with no carrier". Unfolding never adds a variable, so K stays K, even if b_o uses μ.

| Rule class | Syntactic premises | Why stable |
|---|---|---|
| The program for the type of a morphism (spec ch. 9 §9.3): h_u is h_d at an entry, 1 over Γ, the pasting P(u) at a composite or coherence, and nat_u(h) otherwise | the form of u | **not stable.** At u = o[w] with w mentioning entries, the program gives nat_u(h). At |u| = b_o[|w|] it may give P(|u|). The two cells have the same type, but they are different terms. |

**Repair: unfold up to a transport.** For every term c over Γ, Δ there is a derivable cell ϑ_c : nat_c(h) ≡ P(c), where P is the program. Both sides inhabit the type of nat_c(h), and both reduce to the coherence cell at h = 1_σ: the left by (nat-β), the right by (coh-β) at each step of the pasting. (nat-β) determines such a cell, by the coslice lemma (`canonicity-new-kernel-assembled.md` §10.2), with step 2 as repaired in `reviews/theorem-r-new-packages-check-2026-12-23.md` §6. This holds at entries too, where it gives nat_d(h) ≡ h_d.

So ‖–‖ is |–| except at morphisms. Five corrections come from the reading (`reviews/opaque-unfolding-check-2026-12-23.md`):
- (a) the moves are needed at **operation entries** too, and not only at cell entries. An opaque head can stand inside a source or target, for example in the cone of a limit, and then T(h) itself changes;
- (b) commutation with substitution is **literal**, because the program never looks inside terms over Γ;
- (c) unfold the **whole telescope in one pass**, so there is one move for each entry, whatever the nesting;
- (d) the admission premise of a body compares with ‖B_o‖, not with B_o, since otherwise a correct block can be refused at its end;
- (e) the statement has **no marks** and no (opq-mark). Data such as invertibility are further definitions in the telescope.

For cells, ϑ needs (nat) stated at cells with the program's type. That gap is in the sheet's §6, and the reader has sent it to the sheet's thread.

> **Theorem′ (opaque definitions add no power; the review's §3).** Let 𝕊 be the kernel of the sheet, and 𝕊⁺ its extension by a telescope of opaque definitions, each with an admitted body. The only rule for them is (op). There is a translation ‖–‖ from 𝕊⁺ to 𝕊, commuting with substitution, such that:
> 1. if J is derivable in 𝕊⁺, then ‖J‖ is derivable in 𝕊. Here J is Γ ⊢, Γ ⊢ A, Γ ⊢ t : A or Δ ⊢ σ : Γ, with multimaps and cells of type ≡ included;
> 2. ‖–‖ is the identity on expressions without opaque heads, so a judgment without opaque heads is derivable in 𝕊⁺ exactly when it is in 𝕊;
> 3. ‖–‖ replaces each head by its body, and moves the components of a morphism along the cells ϑ. It is plain unfolding where no opaque head with an argument over the entries occurs in a signature or in the c of (nat);
> 4. every model of 𝕊 is a model of 𝕊⁺, with ‖–‖ for the interpretation.

*Proof.* The induction of §4.2. At a rule that takes or gives a morphism, the unfolded instance differs from the 𝕊-instance only by the ϑ-moves. Every type of 𝕊 is invariant along ≡ by transport, which is a coherence of the one rule. Facts 1 and 2 hold literally, by (b). ∎ *Status:* argued and read, with (a)–(e) applied. The Agda theorem (§4.4) is about the older system, with marks. It covers neither the program nor the moves.

*Not covered by this section.* P4 of the review: the sheet's §2 allows closed constants in a coherence, and an opaque constant stops being one after unfolding. The repair is to delete "and closed constants" in §2, and it belongs to the sheet's thread.

*Why not change the program instead.* Using nat at coherences and composites would bring back the circularity at entries, which the structural program removes (check §6). Using the pasting at o[w] would need o's body. So the transport is the repair.

### 4.4 What the Agda covers

`archive/agda/src/CaTTExp/Opaque/`:
- `Syntax` and `Typing`: CaTT with heads `hd j σ` typed by an interface list, as in `Ops.Typing`. Contexts are marked, as in `Binder.TypingWith`. The pasting predicate, side condition and mark judgment are parameters.
- `Subst`: the substitution lemma, given scoped interfaces (`WFI`) and mark stability under substitution (`MarkSub`).
- `Conservative`:
  - the theorem (`ctx'`, `ty'`, `tm'`, `sub'`);
  - the corollaries `conservative`, `conservative-ctx` and `conservative-ty`.
  The hypotheses are `WFI`, `MarkSub`, the head-freeness facts, the body's derivation, and `MarkUnf`.
  `MarkUnf` says marks are stable under unfolding for terms whose occurrences of o are *good*: their unfolded arguments are a base substitution into Δ_o.
  The theorem proves that every occurrence in a well-typed term is good (`occ`). So `MarkUnf` can be discharged by structural induction on the term, at occurrences below nested coherences. This is proved for a conjunctive clause; the kernel's (COH) also needs monotonicity of F(Δ, μ) in μ (§4.3, on paper) (revised 2026-12-16, S76(a) step 1).
- `Example`:
  - `MarkSub` and `MarkUnf` proved for the judgment with (MARK) and (opq-mark), giving `conservativeEx` with no mark hypothesis left;
  - a closed instance in which a derivation of `hd 0 (x)` unfolds to `x`, and the head application fills a marked entry only through (opq-mark).
- `ExampleRec`: the same, for a judgment that also recurses into the arguments of coherences, in the shape of (OP-inv)/(INV-fac): coh Δ A σ has m when every argument has m. An opaque head may then occur at any depth below a coherence, and `MarkUnf` is still proved (`conservativeRec`).

Independent review (2026-12-16, honest with caveats) found these caveats:
- *The corollary is the easy part.* In this rule system it also follows from the subformula property. The content is `tm'`: judgments that mention o go to base judgments, which is the soundness reading. The headers say so now.
- *`MarkUnf` is not discharged for the kernel's mark judgment.* Its clauses recurse into the arguments of operations (OP-inv) and read types (OBJ-k, INV⇒PS).
  - Recursion into coherence arguments is now proved for a conjunctive clause (the occurrence form of `MarkUnf`, `ExampleRec`). The kernel's (COH) also needs F(Δ, μ) to be monotone in μ, which is on paper only.
  - Type-reading clauses and the port to the kernel's `Gray/MarksBG` remain. §4.3 argues them on paper; the Agda is **S76(a)**.
- *Head-freeness in the Agda is stricter than S69.* It excludes empty-arity heads (opaque constants) from coherence types, and so does the native checker. Spec §1.4 allows constants of closed type there. `Binder/CohConstFree` proves such constants never occur in typable coherence types, so the restriction loses nothing (S76(b), closed, §6).

## 5. Using it

- **Interfaces export universal properties.**
  - `opaque/add-v1.ktt` exports `add`, its β-cells `add_z` and `add_s`, and `add_uniq`: the comparison from any model morphism h with structure cells to `add(m)`, which is the cone rule with the identity comparison folded in.
  - With `add_uniq`, the client proves 0 + n ⇒ n and associativity without seeing `rec`. The identity is a model morphism to (N, zero, succ), so `add_uniq` gives id ⇒ add(zero), and its inverse exists because ℕ is a set.
  - This is the usual abstract-data-type discipline: what `--opaque-all` breaks (§1) is what an interface must state.
- **Marks.** The stored marks are what the body has over the parameters. `keepi` (`inv` parameter) is `inv` and `keep` is not. An argument must carry the parameter's marks (vignette 19 controls).
- **Producers.** The coherence inserter T₁, holes and `match` see an opaque term as an atom (a head in σ), which is what spec §1.4 already requires of heads. The hole filler's library search does not yet try opaque lemmas (`fill_by_name` searches coherence heads). That is an improvement, not a defect.
- **Measurements.** Opacity costs one interface instance per use. In vignette 19 the client's largest check (1 + (1 + 1)) has 93 DAG nodes and tree size 1.48·10⁴, against 107 and 2.10·10⁴ in 05, because opaque heads are not expanded; it checks in 0.3 ms either way.

## 6. Open items

- **S76(a)** Agda: discharge `MarkUnf` for the kernel's mark judgment. *Step 1 done:* the occurrence form, and a judgment that recurses into coherence arguments (`ExampleRec`). *Remaining:* clauses that read the type of t (OBJ-k, INV-obj, INV⇒PS); these need type inference to commute with unfolding on well-typed terms, which follows from uniqueness of types; `MarkUnf` would again have to carry the typing derivation, which the occurrence form dropped (it is in scope where `MarkUnf` is used). Then the port to `Gray/MarksBG`. That means the binder kernel `Gray/MarksBG` with an (opq-mark) clause (an opaque head is a head of `Binder.HeadSpec` with stored marks), or `Gray/MarksG` with heads. Equivalently, prove the unfolding theorem for `MarksBG.Kernel`, with marks and typing in one induction. Owner: this thread.
- **S76(b)** Opaque constants in coherence types. **Closed by S70 (2026-12-16).** `Binder/CohConstFree` proves that constants of closed type never occur in a typable coherence type, so the kernel that forbids them derives exactly the same judgments (`Same`). An opaque head of empty arity is such a constant; this identification is a paper step, and the conclusion also holds if it is modelled as an empty-arity head, which the binder kernel's head-free test already excludes. Forbidding every opaque head in coherence types, as the checker and `CaTTExp.Opaque` do, therefore loses nothing. It also keeps `ps` and `side` out of the unfolding argument.
- **S76(c)** Suspension. **Argued (2026-12-16).** By spec §1.5, a head suspends when the signature gives a head Σh with arity ΣΓ_h and type ΣA_h. For an opaque head o, take Σo to be the opaque definition of Σb_o, with interface (ΣΔ_o, ΣB_o) and marks M_o. It is admissible whenever every head in b_o has a suspension. In that case the suspension theorem (`Binder.Suspension`) sends the body's derivation Δ_o ⊢ b_o : B_o to ΣΔ_o ⊢ Σb_o : ΣB_o. That theorem has hypotheses:
  - suspendable syntax, whose heads have honest suspensions (`HeadSusp`);
  - plain CaTT's side condition;
  - a mark judgment preserved by Σ (`MarkΣ`), proved for (MARK) alone.

  So for the kernel's marks it is not yet established that Σo can carry M_o. That Σ(o[σ]) := Σo[Σσ] commutes with unfolding is also argued, not proved. The checker has no suspension, so nothing is implemented.
- The shared table format (S62(a), owned by the runnable-checker work) gains one node kind, an opaque head with its interface. `Dag.Sound` must cover it when the format is extended. Recorded under S62(a).
