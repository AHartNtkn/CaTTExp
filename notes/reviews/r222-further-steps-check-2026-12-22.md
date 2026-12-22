# Check of `r222-full-kernel.md` §3.6 ((F1), (F2) for Δ), §4.5 ("Further steps") and the cancellation lemma

*2026-12-22, thread "Verify coherence for homwise Steiner diagrams", ledger S66(c). Objects: PRs 1502 and 1505, and §§3–4 of `archive/conjectures/answered/semistrict-surface-heads-r4-2026-12-22.md`. The labels and strong (H0) were taken as corrected by `archive/reviews/r222-labels-strong-h0-2026-12-22.md` (PR 1509), but §1 below disagrees with that check on one point. Argument level. Finite checks in `tools/researcher-checks/label-criterion-2026-12-22/braiding-loop.ktt` (63 items, 0 failed).*

**Verdict.**

| Part | Result |
|---|---|
| Cancellation lemma (r4 §§3–4) | **Pass.** The left case at cut 0 is missing there, and it holds (§5) |
| §3.6, (F1) and (F2) for changes (s, R) | **The chains are right.** Three things are missing: the link from cylinders to changes (s, R), (C2′), and a correct reason for coherence (§3) |
| §4.5, naturality cells at identity-label cylinders | **Pass** for the semantic labels |
| §4.5, FULL and SUB | **Pass with fixes** (§4) |
| §4.5, DESC | **Pass only when μ marks every positive-dimensional variable, and with γ fixed** (§4) |
| §4.5 as a route to condition 3 | **Fails.** With the semantic labels, or any labels satisfying condition 1 of the criterion, condition 3 is false (§1) |

Conservativity itself is not refuted. What fails is the criterion used to prove it.

## 1. Condition 3 is false for these labels

**Counterexample.** Take the raw context X, C : ⋆, f : X → C, α : 1_f ⇒ 1_f, where α is a 3-cell (1_f is a 2-cell). Put i = 1_f, A = α ▹ i and B = i ◃ α. Both are 3-cells i ; i ⇒ i ; i. There is a raw 4-cell

  ℓ : A ; B ⇒ B ; A ⇒ A ; B.

The first step is Eckmann–Hilton interchange inside the hom. The second uses the unit comparisons B ⇒ A and A ⇒ B. Every head in ℓ is in the coherence case, so ℓ is `inv`. `kcheck` accepts ℓ and all its heads.

- *Equal labels.* The Gray image of ℓ is the identity on A ; B, because interchange inside a hom and units are strict in 𝔉. So ℓ and 1_{A ; B} are literally parallel raw terms with the same semantic label.
- *No comparison.* Interpret the pure fragment in the suspension of an ∞-groupoid: two objects X, C with hom(X, C) = S², f the base point, and α a generator of π₂(S²). Then ℓ is the self-braiding of α. Its class in π₃(S²) ≅ ℤ is the Hopf generator, which is not 0. So no cell ℓ → 1_{A ; B} exists in this model. By soundness of the pure rules, none is derivable.

This is not specific to the semantic labels. Condition 1 of the criterion (r3 answer §6) asks that pure expressions on a tree with equal Gray image have equal labels. Labels are also a congruence, stable under substitution, and contain the unit laws. Each coherence in ℓ is a substitution instance of a tree coherence with identity image, so its label is that of an identity. Hence ℓ ~ 1_{A ; B} for **every** such labelling, L_G included. Conditions 1 and 3 cannot both hold in all raw contexts. The project already knew the underlying fact for plain CaTT: full image equality is not conservative in (x, a : 1ₓ → 1ₓ) (`surface-conservativity.md`, Theorem C).

**Where the argument in §4.5 breaks.** R222 inhabits p → q when 1_p has the type p → q in the surface theory, that is, when **p ≈ q**. The note says that this holds "for p ~ q". It does not when p and q differ by interchange inside a hom, which is in the labels and not in ≈. The check in `archive/reviews/r222-labels-strong-h0-2026-12-22.md` §§3–4 confirmed "R222's premise is equal image in 𝔉". That is the wrong premise. The corrected F1 and F2 there are right as statements about a given k with identity image, but no such k need exist.

**What a repair has to do.** The labels must be finer.
- *Pure part.* Use ≈ itself. On ℓ this works, since ≈ has no interchange inside a hom. The return proof uses condition 1 when it replaces a pure head whose faces were typed by conversion. There it needs, on a tree, a raw t′ with t′ ≈ t at the prescribed boundary, not only equal image. This is hypothesis (KC) of `surface-conservativity.md` for head-free terms on trees. It looks provable, because each correction there is an instance of clause (ii).
- *Computed shapes.* Condition 2 for Cone needs P(s) ~ P(s′) for s ≈ s′, and P(s), P(s′) are not ≈ in general. So one must add these pairs and the coherences between them, and then show that substitution instances of the added pairs never compose to a loop like ℓ. This is the real open question. It concerns only the pure Gray kernel.
- *The comparison's label.* With finer labels, "k has identity label because its image is an identity" is no longer automatic. One needs k ≈ 1.

## 2. Removing collapsed action cells (F3 and N3)

The labels send h̃[C] to an identity for every cylinder C with identity label, **not only for the reflexivity cylinder**. (C2′) concerns only the reflexivity cylinder. So the step "replace each collapsed action cell by an identity through (C2′)" does not cover what it is used for:
- *It may not type.* If C goes from σ to σ′ with σ ~ σ′ but σ ≠ σ′, then h̃[C] goes from h[σ] to h[σ′]. These differ literally, so there is no identity to compare it with.
- *Order.* First choose a representative σ₀ in each label class and move every atom to it by (N3) and (N4). Then h̃[C] becomes h̃[C₀⁻¹ ∗ C ∗ C₀′], from h[σ₀] to itself, by **(C3)**. Its cylinder is joined to the reflexivity cylinder by condition 3 on the arguments, and the action turns that into a cell by **(C4)**. Only then does (C2′) apply.
- *So (N2) needs (C2′), (C3) and (C4) for every former.* The induction cannot run on the dimension of p, q, because arguments of h can have higher dimension than h[σ]. Raw size does not work either, because actions introduce new heads. The nesting depth of labels is a candidate measure.

**DES is a separate problem.** For BREP, FULL, SUB and DESC the action is a single atom (Λ, ⟨–⟩ or v), so collapsing it deletes one generator, as `archive/reviews/r222-labels-strong-h0-2026-12-22.md` §2 says. For DES the action built in §§3.2–3.4 is a **composite** of ρ_{t}⁻¹, λ_t, associators and other destructors. Sending that composite to an identity is a relation on the free category, not the deletion of a generator. The quotient is then not known to be free, and the content count does not apply to it. The composite cannot be avoided: t⁻ˡ and t′⁻ˡ are different raw atoms, and a coherence cannot join different atoms.

## 3. §3.6: changes of Δ

**(F1): the chain is right.** I checked each step: BREP-β for c′ at t, naturality of R′ in the apex, BREP-β for c at the model s′ ∘ t, and BREP-β for the composite. s ∘ s′ is of conjugation type if that class is read as closed under iterated conjugation, which should be said.

**(F2): right, using BREP's higher rules.** Φ₁(m) is the cone cell of m, and R₁ is applied to it. For cells between changes with k ≥ 1, the argument needs cone cells for cells between model morphisms. Spec §9.3 supplies them ((C2), (C4) of "(higher)"). The note should list this under "Uses".

**Missing, all fillable at sketch level:**
1. *From cylinders to changes.* (F1) and (F2) are proved for the pairs (s, R), while (C3) and (C4) are about cylinders. The pair for C is built from the actions κ_d of the heads in the types of Δ. To pass from the pair of C ∗ C′ to the composite of the two pairs one needs an `inv` cell between them. It is built declaration by declaration, from (C3), (C4) and the lower components. So this needs the **coherent** action of the heads in the types of Δ and in θ, not just (C1) as in the first part of §3.6. The induction on formation order supplies it.
2. *(C2′) for changes of Δ is not stated.* It holds. At the reflexivity cylinder, (C2′) for the heads in Δ and θ, together with §3.5's (C2′), gives a cell (s, R) ⇒ (id, id). By (F2), c_{s,R} is joined to c_{id,id} = Λ(π_gen), and BREP-η joins that to the identity.
3. *Coherence.* "Between maps whose cones are joined by `inv` cells. So the space of choices is contractible" does not follow: being joined gives a non-empty space, not a contractible one. Correct reason: post-composition with π_gen is an equivalence onto cones. So the comparison cells are determined, up to a contractible choice, by the cone-level cells they lift. The coherence of those comes from the coherence of β, of R in the apex, and of BREP-cone with composites ((C1)–(C4) of "(higher)").

**Not covered:** a change of the diagram context Θ of the cone target, when a declared type in Θ changes by ≈. §3.5 fixes Θ and moves θ. Congruence under cone targets includes this case. I expect Lemma 1's sections to work for Θ too, but nobody has written it.

## 4. §4.5: FULL, SUB and DESC

**Naturality cells: right.** At a cylinder of identity label the evaluation of 𝔉(Cyl(Q)) factors through the collapse to 𝔉(Q). There the cell has equal source and target, and an endo-cell in a loop-free Steiner category has a positive top chain with zero boundary, hence zero.

**FULL: right, with one fix.** The premise c¹(w ; ι ; L̃) `inv` is met by **evidence** (conjugating c⁰(w ; ι) by `inv` cells, §3.7), not by the judgment. FULL-uni accepts evidence. (C2′) holds: ι ; 1_L ⇒ 1 ; ι lifts to ⟨ι ; 1_L⟩ ⇒ 1, and the lift is `inv` by (LIFT-inv).

**SUB: right, with a different reason.** "ι is … wide" does not give contractibility, since ι is not full on cells. The reason is that **`inv`** cells lift along ι and their lifts are unique (SUB's rules on cells and (LIFT-inv)). That is enough, because every comparison here is `inv`. The premise is again met by evidence, because α ▹ (ι ; L̃) does not end in ι and needs an associator.

**DESC: two gaps.**
1. *(C1) at a partial μ.* The action must be `inv`. (LIFT-inv) covers DESC's v only when μ marks every positive-dimensional variable. Otherwise the inverse can be lifted, because θ⁻¹ is cocartesian. But the cell v ; v⁻ ⇒ 1 is again a lift that has to be `inv`, and so on without end. This gives an invertible tower, not a derivable mark. So neither (C1) nor `inv` comparisons for (C2′)–(C5) are available. It is the same open point as the partial-μ row of the mark thread (`marks-soundness.md` §11.2).
2. *Changes of γ.* The lift is over a fixed S, so only a change of e is treated. If γ changes, S = colim γ changes along an `inv` S̃. Then one first has to transport the fibration structure of gp(e⁰) ; S̃ over the new base and compare its restriction with e⁰ over γ̃. This looks routine but is not written.

**The question about identity cylinders.** Does each former's action at the reflexivity cylinder reduce to an identity?

| Former | (C2′) |
|---|---|
| DES | yes (§3.4, step 4) |
| BREP, change of body or θ | yes (§3.5) |
| BREP, change of Δ | yes, by §3 item 2 above; missing in the note |
| FULL, SUB | yes, by lifting the unitor |
| DESC, all positive-dimensional variables marked | yes, by essential injectivity of R_μ |
| DESC, partial μ | a cell exists, but is not derivably `inv` |

For condition 3 this is not enough, by §2: the action is needed at every cylinder of identity label.

## 5. The cancellation lemma (r4 §§3–4): pass

- *Boundaries.* At cut j, branch b = a_j is whiskered at the target by K_j(t_j z), and the other branch at the source by K_j(s_j z). Both then run from H_j^{a_j}(s_j z) to H_j^{1−a_j}(t_j z). The adjustments use only faces shared by parallel inputs, so they are literally the same for x and y.
- *Heads.* A and U have equal images and full variable use. For Q inside a hom the first adjustment is strict interchange, and it brings in q. For Q at cut 0 on the right I recomputed the differential of Z ⊗ Q and the signs a_m = (m − 1) mod 2.
- *Marks.* Coherence cases are `inv`. Q at the bottom dimension and at cut 0 is `inv` because q is, by (INV-fac).
- *Induction.* Removing the adjustments uses the lemma only at cuts j > i, where both sides are available. The case i = n − 1 has none.
- *Scope.* It uses only the bare Gray kernel and DES. The marks do not use the degenerate part (r4 §1), if v is assumed marked. The generator reruns here at 289 items, 0 failed.

**Addition: left cancellation at cut 0.** The answer proves cut 0 only on the right (x ∗₀ v). Lemma G's main form is u ; −, which is on the left. The same proof works there, with one change of signs. The atom is now Q ⊗ Z, with differential (U₁ − U₀) ⊗ Z − Q ⊗ (tZ − sZ), and

  source top chain U₀ ⊗ Z + Q ⊗ tZ, target top chain U₁ ⊗ Z + Q ⊗ sZ

in every degree. So **a_m = 0 for all m**: the branches do not alternate. The lower rows are U_ε ⊗ Z_j^ε + Q ⊗ Z_{j−1}^{−ε}, which match. `kcheck` accepts the heads for m = 2, 3 and rejects the reverse at m = 3. Together with the answer, the lemma then holds on both sides at every cut, and gives the injective half of Lemma G in all dimensions.

It does not repair §1: cancellation compares cells that are already joined after whiskering, and ℓ is not joined to the identity.

## 6. What is left, and for whom

For "Settle what the surface may identify":
- choose finer labels and restate conditions 1 and 3 (§1). This decides whether the criterion can be used at all;
- redo the removal of action cells with (C3) and (C4), and treat DES's composite (§2);
- add the three items of §3, and the change of Θ;
- fix the FULL and SUB reasons, and write DESC for changes of γ (§4).

For the mark thread: `inv` lifts at a partial μ (§4).
