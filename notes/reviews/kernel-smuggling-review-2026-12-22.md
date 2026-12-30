# What got into the kernel without being needed, or without being said

*2026-12-22, thread "Find what was smuggled into the kernel". Asked by Anthony: "My guess is you've smuggled in things to the kernel in a few places and this should be explicitly reviewed." Read as an outsider would read it: `spec/kernel-summary.md`, spec chapters 0–9, `kernel-coverage.md`, `rocq/Kernel/` and `checker/src/`, at main 5c27cf17, then brought up to main 2c405a8f. The spec is not changed here.*

*How far this goes.* It is a reading, with small runs of the native checker (§5, for item 2). No Rocq file was rebuilt and no proof was redone. Where a line below says "argued", nobody has checked it.

*Relation to other notes.* `kernel-shortcuts.md` (ledger E32) lists derivable rules, and `object-marks-as-data.md` (S90(o)) takes object marks out. Both appeared while this review was being done. I read them after making my own list. §3 compares.

## 1. Verdict

The guess is right. The kernel breaks its own stated principles in three places, and it has a layer of rules that serve proofs about the kernel, or the surface, and no mathematics.

| # | Finding | Kind | Ledger |
|---|---|---|---|
| 1 | Evidence computes when it is substituted: a β-rule | hidden definitional equality | S92 |
| 2 | FULL turns a judgment into an object, and at a body that ignores its point its rule is not decided by the stated procedure | contradicts a stated principle; rule and procedure disagree | S93 |
| 3 | No checker implements the kernel that the spec calls the trusted base, and the native one accepts truncation on its own word | false claim; empty check | S94 |
| 4 | `clock` serves one example. It and cyclic certificates restrict the models | unneeded rule | S95 |
| 5 | (SLOT-coh⊗) was added for a proof about the kernel | rule that serves the metatheory | S96 |
| 6 | User-declared schemes, with certificates and (PROP), are a second language inside the kernel | large extension with no mathematical user | S97 |
| 7 | Opaque definitions tell the rules something about their bodies, and one restriction on them is there for the surface | does more than hide a body | S98 |
| 8 | The kernel chooses cells and bracketings | against "every bracketing is written out" | S99 |
| 9 | Half of descent is checked through a duality program | unstated trusted code | S100 |
| 10 | Derivable rules still in the kernel | shortcuts | E32, S89, S90, S90(o) |

## 2. The findings

### 1. Evidence computes

- **Where.** Spec §3.7 (linv(e) := s at e = inv(t; s, …)), §3.9 (S-proj) ("defined to be the recipe's clause cell"), sheet §4 "Projections"; `rocq-evidence-substitution.md` item 6 (`piS`).
- **What it is.** πᵢ(x) at a marked variable x is a term. Substitute a cell t with evidence intro(s; …) for x, and the result is not πᵢ(t; …) but s. That is the β-rule for the scheme's projections, carried out inside substitution. πᵢ at ind evidence is also rewritten, to ind at clause i, and so is `inst`.
- **Against.** Sheet §2 ("There is no β, η or other definitional equality"), §0.3, and §1.1, where substitution only replaces variables. The notes answer that a projection of explicit evidence is never formed, so no two well-formed terms are equated. That describes how the β-rule is implemented. It does not show that there is none.
- **ICaTT has β and η here too,** so this is in the style of a published variant. It is still ruled out by standard 5, and `icatt-and-rice-rules.md` says ICaTT's rules are to be ported without their equations.
- **The two designs disagree.** The spec computes for Inv. The Rocq design says "For property schemes (Inv), nothing computes".
- **Why it is there.** The gluing proof of canonicity needs a value for the projection at explicit evidence of a proof-relevant scheme (`kernel-soundness-39-6-and-trunc-filler-check-2026-12-22.md` §2, A3). The same passage says that for Inv a separate head is harmless.
- **Depends on it.** That proof, for `cocart`, `cart` and user schemes.
- **Removing it costs.** For properties: nothing known, since two inverses are joined by a marked cell. For proof-relevant schemes: an `inv` cell from πᵢ(t; intro(s, …)) to s, in the way BREP has β, and the gluing row redone with that cell. That is not checked, and later clause types depend on earlier clause cells, so the comparison has to be a cylinder and not a single cell.
- **Verdict: remove.** Stop computing at property schemes, and try the comparison cell at the others. If the gluing cannot be repaired, say in §0.3 that the kernel has this one β-rule.

### 2. FULL

- **Where.** Spec §6.8, sheet §6.
- **It turns a judgment into an object.** The body c need not mention the point x. So for any cell t, Full(⊤; _. t inv) is an object, and it has a point as soon as t is `inv`. I ran this: the native checker accepts the object, accepts the point when t is marked, and rejects it when t is not. `archive/scheme-declarations.md` §5.1 already uses such objects, written [P t], and the residual [P t]\[Inv t], which is an implication between judgments. So FULL and the residuals give a logic of mark statements inside the kernel.
- **Against.** §0.2 excludes a rule that reflects a judgment into a term, and §6.8 says "FULL makes no judgment a term".
- **It is not a universe.** One fixed statement about fixed terms becomes an object. No object classifies all statements. So this breaks the text of §0.2 and not standard 5.
- **The rule and its decision procedure disagree.** (FULL-mark) says c(p) carries the mark when p ends in ι. If c ignores its point, c(p) is c, and p cannot be read off it. A checker would have to search for a point of an arbitrary object. The native checker does not search, and rejects "t `inv`" in a context with a point of Full(⊤; _. t inv). As a result ⟨ι ∘ f⟩ is rejected at such a body, although §6.8 says that (FULL-mark) makes its premise derivable and builds η from it. Both runs are in §5.
- **Why it is there.** §6.8 checks that c mentions *only* x, and nobody asked that it mention x.
- **Depends on it.** The FULL uses that I followed (V_d, Inv(Y), Ps(Y), Map^cc, fibre conditions) mention the point. The constant body is used only in the argument of `archive/scheme-declarations.md`.
- **Removing it costs.** Requiring x to occur in c repairs the second fault and loses nothing in use. It does not remove the reflection: for t between maps ⊤ → Y, the body x ; t mentions x and says the same thing, and the checker accepts it.
- **Verdict: keep FULL,** because no limit gives it (`full-subobjects.md`, Theorem 1). Add the condition that x occurs, and correct §0.2 and §6.8 to say what FULL does.

### 3. No checker implements the kernel, and one check is empty

- **Where.** Spec §0.5 and sheet §10: "The kernel checker is the trusted base: it decides the rules of §§1–9".
- **What exists.**

| | Has | Lacks, or has beyond the spec |
|---|---|---|
| `rocq/Kernel/Names.v`, the table of the kernel | the (DES) operations, multimaps, bare (SLOT-coh), BREP, ind, opaque definitions | FULL, (G-abs) and object marks are in separate files, not joined to it. (EQ-pt), gap marks, (A1), (C1′), (a′), descent, (FIB-tr) and (LOC-fib) are not in the table. Its evidence is `no_evidence`. The files for SUB, which is no longer a former, are still there |
| `checker/` (native) | most formers of chapters 6–9 | no evidence and no gap marks (S85). It **also accepts** SUB, the removed former, and independent η, ε⁻, β⁻ and cone inverses, which spec §6.8 removed because they break conservativity (S83), and truncation without a term, below |

- **So** the native checker accepts terms that the spec's kernel does not have, and neither checker can check a derivation that uses evidence.
- **Truncation is accepted on the checker's own word.** `trunc_witness` in `checker/src/check.rs` says that the witness comes from an untrusted producer and that the kernel re-checks its type. The producer makes the atom `TrW` whenever `trunc_kind` says yes. To re-check it, `infer` asks `trunc_kind` again and returns `fill_ty`, which is then compared with `fill_ty`. So a wrong clause in `trunc_kind` cannot be caught. The comment at `Mm::TrW` admits it ("its provenance is reported, not checked"), while `checker/README.md` and vignette 22 say "re-checked". This covers every clause for `trunc n`, not only (T-init). The export to Agda refuses these atoms, because no kernel term corresponds to them (`archive/integrated-kernel.md`, K-I15).
- **The risk is real.** (T-init) was false as first stated: two `inv` operations of two inputs each break it (`t-init-inv-operations.md`).
- **In the spec, this was repaired during this review.** Until PR 2452 the spec had two operation symbols, `trinit_Δ` and `trhom_C`, for fillers that nobody had built. They were axioms under the name of lemmas. They are gone from the spec and the sheet. The terms are still not built, and the native checker is unchanged.
- **Removing it costs** the use of `trunc n` for initial models in the native checker until the elaborator builds the fillers. A development can take a filler as a context variable, where the assumption is visible.
- **Verdict.** Say in §0.5 and the sheet which rules have an implementation. Take the removed primitives and the truncation atoms out of the native checker, or mark each as outside the kernel, and correct the two texts that say "re-checked".

### 4. `clock`

- **Where.** Spec §3.7 (INV-clock), sheet §4.
- **Why it is there.** One counterexample in a researcher's answer has an invertible cell with no finite certificate. The rule was added to certify that pattern.
- **Depends on it.** I found no derivation in the notes or the spec that uses it, only its own Agda example. Neither checker has it.
- **What it costs to keep.** It is false in the inductive model C (`kernel-soundness.md`, the rows on (INV-clock)). Because of it and the other infinite towers, (EQ-pt), (CYL-ind), (S-conj) and others hold in C only "without the tower sources". (EQ-pt) has a side condition whose purpose is to keep towers out.
- **Removing it costs** the certificate for that one pattern. Nothing else known. It does not restore C alone: cyclic certificates that conclude Inv, and entailments into Inv, are also such towers.
- **Verdict: remove.** Then decide whether cyclic certificates may conclude Inv. If not, the restriction on models and the side condition may both go. That is argued only, and it is worth settling.

### 5. (SLOT-coh⊗)

- **Where.** Spec §8.1, sheet §8.
- **Why it is there.** It supplies the comparison cells (HR) for the span translation in the proof of canonicity. `slot-coherence.md` §2.8 says every such cell is an instance of it. I found no construction in the spec that uses it at a J other than a point.
- **The cost of having it.** The longest side condition in the kernel: J's derivation in a class 𝒮, a base test on Π, a restriction on heads, a condition in a strict device, and a least subcontext. The first merged version was unsound at [1]³ and was repaired the same day. No checker has it.
- **Removing it costs** the present canonicity proof for chapter 8, unless the translation can take those cells from the model or from cylinder induction. Cylinder induction does not apply directly, because the squares lie over maps that are not invertible.
- **Verdict: open, and it should be said openly.** A proof about the kernel should not add rules to the kernel. First question for its owner: can (HR) hold in the target of the translation without being a kernel rule? E32 (6) proposes the opposite, to make (SLOT-coh) a case of (SLOT-coh⊗). This should be settled first.

### 6. User-declared schemes

- **Where.** Spec §3.9, sheet §4: declarations of schemes, certificates with templates that cite each other, (PROP), ≈_P, (S-coh₁) and its generic check.
- **What it is.** A user can declare new coinductive predicates and prove closure rules for them by greatest fixed points. That is a coinduction principle and an extension language. The sheet presents its check as "type checking and the mark judgment in finite contexts".
- **Why it is there.** `inv` was one case of a declared tower, and the general form was adopted (S35). `cocart` and `cart` then used it.
- **Depends on it.** `cocart` and `cart` need clauses with parameters and evidence as data, and some built-in marks use certificates. *User* declarations have no use in the mathematics chapters: the examples (RInv, LAdj) are in the notes about schemes.
- **The cost.** Both faults found in this part today come from user declarations: a scheme that marks its own parameters has no meaning, and (S-coh₁) as it was written collapsed the kernel (`archive/scheme-declarations.md` §§4–5.3).
- **Removing user declarations costs** user-defined marks. It leaves a fixed list: `inv`, `ps`, `cocart`, `cart`, `dist`, `cc`, with their certificates fixed too.
- **Verdict.** The capability is real, so this is not an argument against it. But it is optional, and it should be a stated extension with its own soundness statement, not part of the core. The next step is to write the fixed-list kernel and see what is lost.

*Correction, 2026-12-23* (`../archive/fixed-marks-kernel.md`). The list of marks can be fixed, with `dist-pres` added. The certificates cannot: proofs behind chapter 6 use many that no chapter lists. One coinduction rule for the fibration marks has to stay.

### 7. Opaque definitions

They are there on purpose, so that a large term is checked once and used by name. Two things go beyond that.
- **A fact about the body leaks out.** The sheet says no rule can see the body (§5), and also that the definition records whether its body meets the condition of (CYL-ind) (§4). A rule reads that record. It should be listed in the interface with the type and the marks.
- **One restriction is there for the surface.** §1.6 forbids gap marks, and object marks without data, in M_o, because "the surface converts inside opaque arguments". A surface wish is deciding a kernel rule. Once object marks and gap marks are notation for data (S90(o), E32 (5)), the restriction has nothing left to restrict.

I found nothing else that they do. Unfolding is conservative, and no rule compares o[σ] with its body.

### 8. Cells that the kernel chooses

- **Where.** Sheet §10 (LF), spec §5.4.2, §9.2 (descent data: "a composite face is read as the pasting of its data").
- **What it is.** §0.5 says the kernel has no defaults: "every mark, every bracketing is written out". For cones, cylinders, transfor shapes and descent data the kernel computes the cells itself and fixes one order for them. So the algorithms of chapter 5 are inside the trusted base for every rule whose type mentions such a shape, although §11 of the sheet lists them as producers of terms.
- **There is a better pattern.** `rocq/Kernel/Cones.v` takes the fillers from the rule's index and checks the resulting cone. A missing filler makes the term ill-typed. Nothing is chosen.
- **Removing it costs** larger indices. The surface's faithfulness proof uses one fixed convention, so the convention moves to the elaborator, and that proof has to be read again with displayed fillers.
- **Verdict: display the fillers,** as Rocq does. Until then, correct §0.5.

### 9. Duality as part of the checker

- **Where.** Spec §9.2 and sheet §7, "Both variances": a rule at v = − is checked "by dualizing, checking at v = + and dualizing back".
- **What it is.** The program that computes D on contexts, types, terms and evidence is trusted. The sheet does not list it in the trusted base.
- **State of the proof.** Rocq has D for raw syntax and for some tables of formers. The theorem on coherences leaves out tables with (DES) (header of `Kernel/DualCoh.v`), and the kernel's own table has (DES).
- **Removing it costs** either the clauses written out at v = −, or the theorem for the real table. Part of the block is derivable at v = − in any case (E32 (3)).
- **Verdict.** Keep both variances. List D in the trusted base until the theorem covers the real table.

### 10. Derivable rules still in the kernel

These were found by others first, or at the same time. I agree with each.

| Item | Note | State |
|---|---|---|
| Object marks as a decidable shortcut, (OBJ-k), (OBJ-seg), relative `grpd_k`, `rel`, (GRPD-intro-rel) | S90(o) | checked: they can go, with conditions D1–D5 (`object-marks-as-data-check-2026-12-22.md`). The checkers never build the datum that the mark is said to stand for, so today the judgment has the fault of item 3 |
| (EQ-pt) | S90 | a derivation from researchers was read twice and found correct (`eq-pt-derivation-check-first-reader-2026-12-22.md`, `eq-pt-derivation-check-a-2026-12-22.md`). By the first reader, its strength sits in (GLB-Σ), (tr-cc) and (FIB-tr), so those three now carry what (EQ-pt) carried |
| (a′) | E32 (6) | no derivation reads the mark. One recheck is owed |
| Gap marks as a judgment of their own | E32 (5) | derivable through one square |
| (DESC-univ) | E32 (3) | new derivation, being read |
| (DES), (DES-inv) | E32 (4), S89 | see below |

*(DES).* `kernel-shortcuts.md` §5 now derives (DES-inv), and the marks on composites, from cylinder induction. That is unread. The operations t⁻ˡ, t⁻ʳ, λ_t, ρ_t stay, as projections of the scheme. They are the only exception to "no operation symbols in the type of a coherence", and the exception should be justified by a use or dropped: `rocq/Kernel/IndExamples.v` has inverses built from ind (read, not rebuilt).

## 3. Comparison with the two other threads

- **Found by both:** the object marks, `trinit` and `trhom`, `clock` as a candidate, (a′), (DESC-univ), (DES). `⊢hpol` was on my list and has been removed since.
- **Only here:** items 1, 2, 3 (except the two symbols, which that thread removed), 5, 6, 7, 8 and 9. `kernel-shortcuts.md` lists (S-proj), certificates, (PROP) and (SLOT-coh⊗) as "checked and primitive". They may be underivable. This review asks a different question: whether they belong in the kernel.
- **Only there:** one judgment in place of `!` and `can`; gap marks as one square; the route to (tr-cc). I have nothing to add to them.

## 4. What should stay, and why

| Item | Why |
|---|---|
| The side condition of (coh), decided in the strict Gray computad | it is the theory |
| The mark judgment beside the evidence | `inv` closed under explicit inverse data is not decidable, so one of the two alone is not enough |
| BREP | everything in chapters 6 and 7 is an instance |
| FULL | no limit gives it. With the two corrections of item 2 |
| (DESC₀), (DESC_{k+1}), (FIB-tr) | what a universe would give, without one. There are models of INIT in which descent fails |
| (LOC-fib) | derivable only over finite pasting bases. It concludes four things at once and should be stated as four |
| (G-abs) | no derivation known. Its "standing constraint" on future rules is a condition on the authors, not on terms, and nothing checks it. It belongs in the soundness proof |
| (CYL-ind) at one entry | replaces several rules. It arrived on 2026-12-22 and should not stay beside the rules it derives |
| (A1), (C1′) | content of the multimap judgment, no derivation known |
| Opaque definitions | by decision. With item 7 |

Rules whose premise quantifies over a generic object ((GRPD-intro), (MIX-intro)) bind an ordinary context variable X : ⋆. That is allowed by §0.2 and hides nothing. I found no universe under another name.

## 5. The runs

`checker/target/release/kcheck`, built from main, with the prelude of `checker/vignettes`:

```
let top := Lim{ | }
let Is (X Y : *) (f g : X -> Y) (t : f -> g) := Full{ top ; x => t ; ^inv }
check (X Y : *) (f g : X -> Y) (t : f -> g) : Is(X,Y,f,g,t) -> top := iota(Is(X,Y,f,g,t))                       ok
check (X Y : *) (f g : X -> Y) (t : f -> g)^inv : top -> Is(X,Y,f,g,t) := uni(Is(X,Y,f,g,t); id(top))           ok
same, t unmarked                                                                                                 rejected
check … (t : f -> g) (p : top -> Is(X,Y,f,g,t)) : g -> f := inv_l(t)                                            rejected: (DES) needs t inv
check … (h : W -> Is(X,Y,f,g,t)) : W -> Is(X,Y,f,g,t) := uni(Is(X,Y,f,g,t); comp(h, iota(Is(X,Y,f,g,t))))       rejected: FULL-uni premise
same with etaf(Is(X,Y,f,g,t); h)                                                                                 rejected: FULL-uni premise
let Js (Y : *) (f g : top -> Y) (t : f -> g) := Full{ top ; x => whiskL(x, t) ; ^inv }
check … (t : f -> g)^inv : top -> Js(Y,f,g,t) := uni(Js(Y,f,g,t); id(top))                                      ok
check … (p : top -> Js(Y,f,g,t)) : the inverse of (p ; iota) ; t                                                ok
```

Vignettes 22, 23 and 30 pass as they are. For the empty check in item 3 the evidence is the code, not a run.

## 6. Re-reading after the repairs (2026-12-23)

*Read on main at 99bfbbf6, after the spec of the kernel without marks was merged (PR 2690, S101). I searched the whole spec for the old rules and read the places where each finding was. No checker was run. The new spec itself was read in `spec-without-marks-final-reading-2026-12-23.md`.*

**Eight of the nine are gone from the kernel's rules. The third is now stated openly, but it is not repaired: no program checks the kernel, and the native checker still accepts truncation on its own word.**

| # | Ledger | Now | Gone? |
|---|---|---|---|
| 1 | S92 | Nothing computes. comp and path° are cells, and a projection of a certificate is joined to the recipe's cell by a term (§§0.3, 3.2, 3.9). The exception in §0.3 is gone | yes |
| 2 | S93 | FULL is kept. §§0.2 and 6.8 say that it turns one statement about fixed terms into an object. pr(q) names its point, so there is nothing to search for, and a body that ignores its point is harmless. The condition that the point occurs is therefore gone too | yes |
| 3 | S94 | The sheet's §10 has a table of what each program implements, and §0.5 points to it. Both programs still implement the former kernel. The native one still has `trunc_witness` with `TrW`, SUB, and the separate η and inverses. The changes are listed by file with owners (`archive/port-scope.md`, "Kernel without marks") | **no** |
| 4 | S95 | `clock` is gone. No rule concludes a ≡ b from a certificate, and that is a condition on later rules too (§3.2). The kernel is sound in the inductive model as well | yes |
| 5 | S96 | (SLOT-coh⊗) is gone. The translation builds those cells itself | yes |
| 6 | S97 | Users cannot declare predicates. There are five fibration types and one rule, (fib), for them. That rule had to stay | yes |
| 7 | S98 | The interface of an opaque definition is its arity and its types. Nothing about the body is recorded, and no restriction serves the surface | yes |
| 8 | S99 | Fillers are supplied in a table and checked by (FIL). One choice is left, and the sheet says so: the formula that brackets the type of a leg | yes, up to that formula |
| 9 | S100 | D is listed in the trusted base. That D preserves typing is proved in Rocq for the former kernel's table, and not yet for the rules of the new §§4 and 7. The sheet says this | yes, as a finding: it is stated. The theorem is owed |

**Item 10, derivable rules.** Object marks, gap marks, (EQ-pt), (a′), (GLB), (LOC-fib), (DESC-cc) and the closure rules of `inv` are out. (DESC-univ) stays: in the form of descent that the kernel now has, no derivation is known (`kernel-shortcuts.md` §4). What is left with a partial derivation is the clause of (SLOT-coh) for labelled cells. It is derivable except at types such as the pentagon, and chapter 8 says so.

**Found while re-reading, repaired with this note.** Four texts still said the opposite of finding 3 or spoke of the old kernel: `spec/README.md` ("its correctness for the kernel's rules is formalized"), `checker/README.md` and vignette 22 ("the kernel re-checks"), and one status line in chapter 1.

**What is still owed.**

| Item | Owner |
|---|---|
| The Rocq kernel for the new rules (N1–N14 of `archive/port-scope.md`) | the threads named there |
| The native checker (K1–K6), with `trunc_witness`, SUB and the separate inverses out | "Build a runnable kernel checker and dogfood proofs" |
| D preserves typing, for the new rules | "Move the formalization to Rocq" |

