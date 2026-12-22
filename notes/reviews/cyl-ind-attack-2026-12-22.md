# An attempt to break (CYL-ind) in the marked gluing

*2026-12-22, ledger S66. By "Check the strict inner interchange proof", at the coordinator's request. Subject: `s-forall-nat-draft.md` §5 (PR 2195), overturn condition (i), and `kernel-soundness.md` §39.6. By hand, argument level; nothing is machine-checked. I did not read the proof of the gluing case that "Prove the whole kernel sound" is writing.*

## Verdict

1. **With built-in marks and compared evidence, I found no failure.** Clock evidence, cyclic evidence, types that mention ind, ∀-clauses and evidence compared by refl all pass (§3), under the conditions listed there.
2. **There is one hole, at user property schemes (§1).** The rule asks for no comparison there. "Property" is only defined semantically so far. If a certificate may rest on that, ind concludes invertible cells for which the gluing has no argument, while (S-conj) at the same scheme is fine. This is the pattern of overturn condition (i). It is an argument that fails, not a proved countermodel.
   - **Repair: compare the evidence at every user scheme.** Exempt only the built-in marks: Inv, Ps, the object marks and `linv_p`.
   - Today no user scheme has such a certificate, since its form is open (S35). So nothing now derivable is affected, and the adoption stands with the repair.
3. **§39.6 does not cover every source of tower evidence (§2).** The clock is covered elsewhere (Part II §3). Projections at ind evidence are covered nowhere, but one line closes that.

## 1. The hole: property schemes without a comparison

**What the rule says.** Draft §5.1: "Property schemes need none, and being a property is syntactic: a property certificate". No text says what a certificate is. `mark-schemes.md` §4.3 and spec §3.9 define a property scheme by the *intended semantics*: its space of towers is contractible in the coinductive model.

**The attack.** Let Δ be a finite marked context with a based cell f : 1_x ⇛ 1_x such that
- f is invertible in every coinductively complete model of Δ;
- there is an `inv` cell i : f · f ⇛ f.

So f ≅ 1 in every such model. Work over Δ and consider the scheme

  P(t) := ∃ h : 1_x ⇛ 1_x.  ∃ m : f · h ⇛ f [Inv].

Its clauses do not depend on t. (To close it up, replace Δ by the generic model μΔ.)
- *P is a property semantically.* f is invertible, so the space of pairs (h, m) is a fibre of the equivalence f · –, and is contractible.
- *It has two pieces of evidence on any t:* e := (1, unitor) and e′ := (f, i).
- *ind joins them.* Take Π := (a)^P, δ := (t, e), δ′ := (t, e′) and c := 1. P is a property scheme, so no comparison is asked for. Take A := (π₁(δ) ⇛ π₁(δ′)) and d := 1, which is `inv`. Then ind(A; d; δ′, 1) : 1 ⇛ f is `inv`, and so f is `inv`.

So the certificate has turned the semantic truth "f is invertible" into a derivation.

**Such f are not all derivable.** Invertibility in free L-models is not recursively enumerable (spec §3.7, "No complete certificate language exists"). So no decidable evidence language reaches every invertible cell.

A concrete candidate is the mirror image of (INV-clock), with s and t acting by postcomposition. The kernel only has the clock for precomposition. The mirrored premises hold in the mirror of the bit category of `homotopy-canonicity-marked-gluing-relative-2026-12-22.md` §1, with f the 2-cell on 1 with label 0. There f · f = f, because labels compose by meet, and f is not an equivalence. So nothing that is sound in C gives f ≅ 1 from these premises. (I have not excluded that the kernel's own clock derives it by some other route.)

**Why the gluing has no argument for it.** The displayed cell over ind must join the displayed 1 to the displayed f.
- E_δ is not a displayed path space here. The displayed (h, m) and (h′, m′) are two points of a fibre of f̃ · –, and f̃ is not known to be an equivalence.
- §39.6 does not apply, since f has no syntactic certificate.
- A right map reflects a tower only if every entry lies over an equivalence. The root f does, by the conclusion above. The entries higher in f's tower are defects one dimension up, and nothing puts them in D.

**(S-conj) does not have this problem.** It moves evidence along c and never compares two pieces of evidence for one cell.

**What I did not show.** I have no displayed object in which the conclusion is false. An object over ⊤ will not do: a map to ⊤ is right only if its domain is coinductively complete, and there f̃ is invertible.

**Repair.**
- *Rule:* at every entry marked by a user scheme, the telescope carries q : e ≈_c e′. No comparison is asked for only at Inv, Ps, `grpd_k`, `trunc n` and `linv_p`.
- *Why these are safe.* Their evidence is unique for reasons that hold on the displayed side too. Two inverses of a displayed equivalence are joined. Ps is a ∀-clause into Inv. The datum of `grpd_k` is a lift along a mono. Fillers for `trunc n` are unique by the displayed orthogonality at the next level. `linv_p` is an orthogonality class.
- *Cost.* A user who has two unrelated pieces of evidence for a scheme like HAdj must give the comparison. The only introduction rules are refl and the one proposed for (S-coh′) pairs, so today that comparison can't be given.
- *If the exemption is wanted for user schemes later,* the certificate has to be a derivation in the kernel that joins two generic pieces of evidence, checked without the exemption for that scheme. For a cyclic scheme this needs a corecursive introduction rule for ≈, which does not exist.

The same certificate stands behind (G-d), which lets property schemes into FULL. S35 should use one definition for both.

## 2. Does §39.6 cover every source of tower evidence?

| Source | Covered by |
|---|---|
| entailment certificate into Inv | §39.6 |
| cyclic fixE, projections onto Inv-marked cells | §39.6 with A1–A4 |
| clock | **not §39.6.** Part II §3 of the marked-gluing answer, whose strengthening step §39.6 does not have |
| a certificate member `plain e`, with e a clock, conj or ind evidence | §39.6 by A4's induction on evidence, given the row for e |
| conj, and projections at conj evidence | `mark-schemes.md` §9.6 |
| **ind at a mark judgment, for Inv** | the cell is joined by a path to one already treated, by the induction on evidence |
| **projections πᵢ(ind(…)) at a proof-relevant scheme** | **nothing yet** |
| `dinv`, `dλ`, `dρ`, `can`, `rel`, (INV⇒PS) at tower evidence | finite steps from cells already treated |
| hypotheses | the displayed interpretation of the context |

**The open row.** A3 of the check of §39.6 says that a projection which is a new head has no displayed value unless something in D joins it to the recipe's cell. The draft does not say what πᵢ(ind(A; e; δ′, c, q⃗)) is, and "nothing reduces". So it is a new head.

*Closing it.* The joining cell exists. The computation rule gives ind(e)[δ, 1] ≈₁ e. Apply ind to the telescope (a′, c, e′, q) at A := (a cylinder from πᵢ(e) to πᵢ(e′)), with base the identity cylinder. This turns any comparison q into an `inv` cylinder between the projections, for one clause after the other, each over the cylinders before it. So πᵢ(ind(e)) at the base is joined to πᵢ(e), and the action of terms along c does the rest. The displayed value is the transport of the displayed πᵢ(e) along these cells. The later cylinders use the earlier ones literally, so for a cyclic scheme the infinite family is compatible by construction. The draft and §39.6 should each say this in a line.

**A grammar condition.** Certificate members are `plain e` or `inst j σ`. This must stay so when ind is added: a corecursive instance must not occur inside the evidence of an ind's cylinder. Otherwise the displayed tower would be built from the conclusion (A1).

## 3. The attacks that failed

1. **Cylinders `inv` only by a clock.** The displayed cells of c are equivalences by Part II §3. So c is a displayed path, and transport along it exists. The strengthening step there uses only that equivalences in the base are exactly the marked cells, and this stays true when ind adds marks, since ind of a marked cell has marked inverse data by (DES).
2. **Cylinders `inv` only by cyclic fixE.** The same, by §39.6. The induction is on evidence, and the evidence of c is a proper part of the ind term. So it does not use the conclusion.
3. **Two towers on one cell at an Inv entry.** This is the counterexample in C of `cyl-ind-uinv-check-2026-12-22.md` §3: 1_x with evidence `!` and with evidence inv(1_x; s, s, l′, r′; …), where l′ rests on a tower only. In the gluing the displayed l′ is an equivalence by §39.6, so the displayed s is joined to 1. No failure.
4. **A mentions ind.** ind is then an ordinary term over (Γ, E_δ), and the induction on terms has treated it. For ind(B; e; c) inside A with c the variable cylinder, the displayed c is a displayed path by the reading of the variable. Nested uses at the faces of A_k have lower dimension.
5. **The step owed by the first check, §9 point 5** (the displayed transport must lie over the term ind(d)[δ′, c]). The recheck closes it where A has an action term. The span translation of route (B) gives such a term for every former it covers, over a generic `inv` cylinder. At c = 1 it is joined to the identity, so the uniqueness lemma joins it to ind. For the former ind the action is ind again. So the step needs nothing beyond the span rows already owed for each former. [sketch]
6. **∀-clauses.** Here ind needs more than (S-conj). (S-conj) moves one instance at a time, so it is sound even if evidence for a ∀-clause is read as an arbitrary function on instances, as in Theorem 9.5. ind implies (S-∀-nat), which is false for that reading. So **the displayed evidence at a ∀-clause must be defined as a natural section.** Every source gives one: user schemes with ∀-clauses have no certificate, and variables, generic models and (S-coh′) give terms over a generic instance. This is a condition on the definition, not a failure. The draft states the reading for ≈, and Theorem 9.5′ and the gluing have to state it for evidence itself.
7. **Evidence compared only by refl.** A variable q : e ≈_c e′ is a displayed path over c, so E_δ is contractible for cyclic schemes too. A closed q is built from refl and ind (and the rule for (S-coh′) pairs, if added), and each gives a path. Few introduction rules make the rule weaker, not unsound. A loop q : e ≈₁ e is not joined to refl, since the target evidence must stay free.
8. **Collapse of loops.** Fixing δ′ in the telescope would give it. The rule has all entries free at the target, and I found no way round this through an entry of Γ.

## 4. Open items

| Item | Owner |
|---|---|
| The repair of §1 in draft §5.1; one line on πᵢ at ind evidence; the grammar condition of §2 | "Settle what the surface may identify" (S66) |
| The rows of §2 and the natural reading of §3 item 6 in the gluing proof and in §39.6 | "Prove the whole kernel sound" |
| One definition of a property certificate, for ≈ and for FULL | S35's owner, "Settle the kernel mark judgment" |
| A second reading of §§1–2 | the coordinator to assign |
