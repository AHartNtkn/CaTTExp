# Check of `kernel-soundness.md` §36 (BREP-β in the gluing) and §34.9 item 4 (tensor of free shapes)

2026-12-22, thread "Verify coherence for homwise Steiner diagrams", ledger E11, C5, S40. Argument level.

## 0. Verdict

| Claim | Result |
|---|---|
| §36: Theorem R over the syntax is still what BREP-β needs | **Right** |
| §36: Full and BREP share **one** open step, and invariance along D "is in hand" for both | **Not right as stated.** They share the marked setting. BREP needs two further things (§1) |
| Would an answer to the outbox prompt close both? | **Question 1 in full, yes. Question 2 (a)–(c) alone closes Full and not BREP.** 2(d) was too loose, and is now sharpened |
| §36: route (B) "has every rule input it needs" | **No**, two exceptions (§2) |
| §34.9 item 4: contractibility argument | **Right**, given that the restrictions agree |
| §34.9 item 4: "does not use the slot laws", "does not wait on items 1–3" | **Wrong.** It uses them, item 3 included (§3) |

## 1. What Full and BREP share, and what they do not

*Shared.* Both need the gluing in which only cells of D are equivalences: a presentation theorem, an ambient that interprets the formers, and the relative constructions there. Full inside a body also needs its test to be invariant along those paths.

*Not shared.*
1. **A strong algebra map is not a path.** BREP-β at σ needs naturality of c along rec_σ : μΔ → σ. Its structure squares are in D, but it is not itself invertible. Invariance along D (§35.2) moves a term along an *equivalence* of its inputs, so it says nothing about rec_σ. What gives naturality is the interpretation in spans: every former at the apex over J, with its universal property there. That is Theorem R for the marked Gl^J. It is a separate theorem even when the marked gluing at J = pt is complete.
2. **The naturality cell must be the prescribed one.** The gluing has to lie over the term β_σ(c) that the rule returns. Theorem R returns the relational cell ν_σ(c). The matching lemma (`c5plus-gluing-check-2026-12-22.md` §4, with the second reading's transport) joins the two. In the marked gluing this must be a cell of **D**, not only an invertible one. I expect it to be: the lemma uses κ, Λκ, β on cells, and (C1)'s triangle. κ is in D by (B3), Λκ is in D by (LAM-inv), and the others are comparison cells. §36 does not mention this step, and it should be written out.

*So the consolidated step has two parts:* (I) the marked gluing at J = pt, which closes Full, and (II) the same in spans, with the matching in D, which closes BREP-β. (II) contains (I).

*First bullet of §36* (bodies without Full over point-dependent bodies): I found no objection to route (B) with the existing gluing. There the syntactic data of every glued model map are in D already, and the other formers have no test at points. It stays a sketch, with the exceptions in §2.

## 2. Rule inputs of route (B) that are not in place

1. **DESC at a partial marking inside a body.** (LIFT-inv) covers DESC_{k+1} only when μ marks every positive-dimensional variable. For partial μ, both the mark of the filler and the marks of its mates are open (`marks-soundness.md` §11.2). §34.8 says this case occurs only inside binder bodies. That is BREP's case, so it is an open input of §36. `marks-soundness.md` §11.2 says that neither question is on C5⁺'s path. For BREP they are.
2. **(SLOT-coh) heads.** The span translation needs a clause for them: their transition cells have to be in D. They have no `inv` clause yet (§34.9 item 1), and (HR) was proved for the heads that existed before.

## 3. Tensor of free shapes

*The good part.* Restriction along generic diagrams is an equivalence of hom-objects at every level: curry one slot, use the free object's universal property, and use Gray closedness in ∞Cat. So the maps, and the cells between them, that have a *given* restriction form contractible spaces. In the finite theory the lift of an identification in D is a Λ-cell, hence in D by (LAM-inv). This settles the pentagon and everything above it, once the identifications of the restrictions are coherent.

*The gap.* "Both composites restrict to the same diagram." The restriction of p ∘ (p ⊗ 1) along the generic diagrams is p ∘ (p ∘ (η ⊗ η) ⊗ η). To identify it with η_{Δ⊗Θ⊗Λ} one must:
1. move the composition inside the slot, which is `nest`;
2. replace p ∘ (η_Δ ⊗ η_Θ) by η_{Δ⊗Θ} *inside a slot*. The two are joined by a cell of D, so this is the action of the slot on an invertible cell;
3. do the same for p ∘ (1 ⊗ p), and compare across the associator, which is itself built from the slot laws;
4. have these identifications agree with each other at the next levels.

Step 2 and its coherence are items 2 and 3 of §34.9's own list. So **item 4 waits on items 1–3**. Once they are in place the sketch gives item 4 with no new rule.

*Not circular elsewhere.* If the biclosed structure is assumed coherent and the free shapes monoidal, as the prompt does for former 3, nothing here affects the prompt.

## 4. Changes to the outbox prompt

`conjectures/answered/homotopy-canonicity-marked-gluing-prompt-2026-12-22.md`:
- Former 3 now says that ⟦Θ⟧ ⊗ ⟦Θ′⟧ ≃ ⟦Θ ⊗ Θ′⟧ is coherent, i.e. that ⟦–⟧ is monoidal on shapes.
- (UP-inv) now says that for descent it is assumed only over pseudo colimits, as in the rules.
- Known has the span translation, marked as a sketch.
- 2(d) asks for the two parts of §1: naturality along algebra maps that are not invertible, and agreement by cells of D with the β_σ that T returns.

## 5. Collapse test of the prompt's signature

The prompt was sent on 2026-12-22, by the coordinator's account most likely in the version of commit 523f9714. I looked for a point of ∅, a filler between arbitrary parallel cells, or a mark on an arbitrary cell. By hand; nothing was run in a checker.

- **Former 4, cells: collapse in the sent version.** It allowed cells between any parallel composites. With p : ⊤ → X, a cell between inl ∘ p and inr ∘ p in X ⊔ X is a signature with no algebra, and disjointness then gives a point of ∅. Spec §9.3 excludes this, since a cell's target obeys the target condition. The prompt did not say so.
- **Former 4, "initial at every cell level": too strong.** The directed clause needs (PW) (spec §9.3). Without it, it fails in 𝒱.
- **Former 4, inv operations and targets inside cotensors and homs: no collapse found.** Two reasons cover every signature of the corrected single-carrier grammar. (a) X = ⊤ is always an algebra: every target form is ⊤ at X = ⊤, and so is the source of every inv operation. So no signature is empty of algebras. (b) Targets, and sources of inv operations, preserve limits, and all sources are accessible. So algebras are closed under limits and form a presentable category, which has an initial object. Sorts over bases are not in the prompt, so the based-sort collapse does not arise there. They are with "Check the strict inner interchange proof" for the spec.
- **Former 5:** cells with non-invertible comparisons had to be excluded, as in spec §9.2.
- **Former 8:** W had to be independent of the bound algebra. Otherwise c = 1_X would give a map X → μΔ from every algebra. With that, no collapse found: ∀Δ.Φ is Φ at the initial algebra, and naturality of c in 𝒱 is Theorem R.
- **Formers 1, 2, 3, 6, 7 and the evidence rules:** no collapse found.

The correction is `conjectures/answered/homotopy-canonicity-marked-gluing-correction-2026-12-22.md`. The prompt on main has the same changes.
