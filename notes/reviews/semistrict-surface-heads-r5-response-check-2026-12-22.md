# Independent check: response to heads round 5 (as corrected)

*2026-12-22, thread "Check the DJ over L derivation". The object is `notes/conjectures/answered/semistrict-surface-heads-r5-2026-12-22.md`, at commit da5c7369 on main, with its script and `.ktt` file. I checked it against the prompt `semistrict-surface-heads-r5.md`, its correction, and spec §6.2, §6.8, §6.9 and §9.3.*

**Verdict: CORRECT.** Q1 is **false**, at dimension 1, already over the empty context.

- The failing former is **FULL**. Its two comparisons are independent: η_f : ⟨ι∘f⟩ ⇒ f (the response's d_f) and ε_{ι∘f}. Nothing relates η_f ▹ ι to ε_{ι∘f}.
- The defect is in **our kernel**, not only in the prompt's signature (§4 below).
- §5's triangle removes the example. §6's strong rule proves return, but it is not a usable design option yet (§5 below).
- I found no error. The fixes below concern scope and wording.

## Runs

- `python3 semistrict-surface-heads-r5-check.py` passes: 3888 substitution cases, and the groupoid checks for C2–C5.
- `checker/target/release/kcheck semistrict-surface-heads-r5.ktt` (built from main): 39 items, 0 failed. The one expected rejection is the diagonal, with type ⊤ → U(p0, p0) where ⊤ → U(p0, p1) is required.
- These runs check the closed construction only. Non-inhabitation rests on the arguments.

## 1. §2: the component

- Indices are FULL instances (L; x. c). Substitution cannot change the top node of the body.
- Substitution cannot create the fresh bound x either. So a body whose pattern is an identity on x ; rec(…) is preserved **and reflected**. A body that is an outer variable has no x, so it is not in the family.
- Typing forces A = ⊤ and L = M literally. c₁'s top node is a vertical composite, so (M; x. c₁) lies outside the component.
- The decision is always made on the input index, and a substitution instance lies in the same component. So the reading commutes with substitution.

**Correct.**

## 2. §3: the second reading respects every raw rule of 𝒦

The reading replaces d_f by j(T_{f;ι}) ; d_f on the component. It has d_f's type, and it is marked: the lift of a marked cell is marked, and composites of marked cells are marked. I checked each place where a rule looks at the *form* of a term, not only at its type:

- **Written-form mark rules.** FULL-mark and the SUB hook look at the factors of a **1-cell** composite. d_f is a 2-cell, so it is never such a factor. The reading changes no ι and no composite of maps. SUB's α ▹ v accepts any α at its level, including a read one.
- **Evidence and DES.** Both are monotone. A marked input stays marked, and DES applies to the read input.
- **BREP and DESC.** Their templates are built from head-free pure diagram syntax with read parameters. The inserted factor has the same boundary, and adds no free variable and no fixed object. (a) and (b) of the correction are covered as §4 of the response says.

**Correct for 𝒦.** For the kernel, see F1.

## 3. §4: the ℤ/2 invariant

- **The model.** J : M → BZ/2 is the recursion at the model (point, id, generator). J(T_h) = 1 by the strong square of S and its compatibility at R. Conjugation is trivial in an abelian group.
- **The invariant.** On a point of U(z, z), set I := J(v) − J(u). It is constant along every arrow of the limit, invertible or not, because after J the comparison squares become equations in a 1-groupoid.
- **Why the second limit.** A point of V gives *arrows*, not invertible cells, from one point to p₀ and to p₁. So I(p₀) = I(p₁) is forced. This is why V is needed: unequal loops alone would give only a higher obstruction.
- **The contradiction.** Interpret both readings in the same model. The lift comparison gives label(⟨T_m⟩ ▹ ι) = label(T_m) = 1. So the two readings force J(δ₀) = J(δ₁) and J(δ₀) + 1 = J(δ₁), which is impossible.

**Correct**, relative to the raw soundness of prompt §3 item 8, which is a sketch.

**§7** is an unconditional proof for the fallback fragment (DES, finite limits, FULL), in the context (L, z). It uses an elementary groupoid model in which d is twisted by the central involution of Aut(b) when that centre is ℤ/2. That choice is natural under isomorphisms and commutes with substitution, so the fragment's answer does not depend on item 8. I checked the model's clauses. **Correct.**

## 4. Does the counterexample live in our kernel?

**Yes.** Spec §6.8 lists **FULL-η** (η_f : ⟨ι∘f⟩ ⇒ f, η⁻_f, both inv) as a primitive, separate from FULL-uni's ε. No rule relates η_f ▹ ι to ε_{ι∘f}:

- the "(higher)" clause lifts cells between maps of the form ⟨h⟩, with boundaries ⟨h₀⟩ and ⟨h₁⟩, so it does not produce η;
- the Agda encoding `Binder/Full` has `kEta` and `kEtaI` as independent heads with only the inverse laws `kEtaL` and `kEtaR`;
- the native checker has `etaf` independent of `eps`, and the `.ktt` file type-checks against it.

**Where the triangle already exists: limits.** By spec §6.2, η is not a primitive there. With Δ empty, BREP-η is uni^w at n = 1 in horn form, with prescribed boundary (Λ(π∘f), f). Its (J2) comparison with the given cone data *is* the triangle. So the kernel already contains the repair pattern, but FULL does not use it.

**F1 (kernel transfer of the proof).** The kernel's FULL has more rules than 𝒦's:

- η and η⁻ on cells of every dimension, as naturality cylinders;
- the four inverse laws, as inv formers.

§3's syntactic reading has to give the read η each of these. Semantically they hold, because the twist is whiskering by the invertible modification A, which is natural at every level. So the clean transfer is semantic: interpret one raw derivation in two models of the kernel, one with η and one with η composed with j(⟦T⟧) on the component. Kernel soundness ("Prove the whole kernel sound") is an argument-level sketch, so the kernel-level non-inhabitation carries that dependence. The fragment form of §7 does not.

**F2 (same shape elsewhere).** Each of the following has an η listed beside its ε or β, with no stated triangle:

- **SUB-η** (spec §6.9: the four inverse laws of ε and η are formers);
- **BREP-η at nonempty Δ** (spec §9.3: η is listed separately, and (C1)–(C4) do not state π∘η ≅ β);
- possibly **DESC's** comparison.

For SUB and BREP the same twist applies in principle, using a ≈-variation of a parameter in place of FULL's body. This is not yet checked. The uniform repair is to make η the horn-form lift of ε (or of β) with prescribed boundary, as §6.2 already does for limits.

## 5. §5 and §6

- **§5 is correct.** With a marked triangle H ⇛ E, δ_b ⇛ 1_z by the DES inverse laws and unitors. Then p_b ≅ B(1_z), which gives a cone for V. The response rightly does not claim that the triangle gives global conservativity.
- **§6** is a correct return argument at argument level: clause 1 lifts generators, clause 2 fills fibres, and the correction to prescribed faces uses lower faces only. But it is not a design option yet. **Clause 2 is false in the twisted model of §3**, where δ₀ ≈ δ₁ but ⟦δ₀⟧ ≠ ⟦δ₁⟧. So the enlarged theory is sound only in models where ≈-related terms are already equivalent, and that is the open question itself. The response says this in its "Cost and limits" paragraph. It needs no fix, but it should not be read as a solution.

## 6. Open items

The repair is already under way: `notes/comparison-triangles.md` (SID, argued, unchecked) derives η from full faithfulness in FULL, SUB and BREP. That matches F2 and §6.2's horn-form pattern.

1. **Survey and repair**, including F2's audit and DESC and (LOC-fib) Fib data. Owner: "Settle what the surface may identify". It needs an independent check once stated.
2. **Conservativity with derived comparisons**, the next general question per standard 11. Owner: "Settle what the surface may identify".
3. **Agda (standard 9).** Encode FULL-η as derived (the horn lift of ε, with its triangle) in `Binder/Full`. Owner: to be assigned by the coordinator.
