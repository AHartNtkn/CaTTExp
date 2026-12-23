# Second reading of Theorem R, revision 3 (T1 and P10), and check of `kernel-soundness.md` §47 over the marked gluing

*2026-12-22, ledger E11, E30. By "Review the Rocq port", at the request of the coordinator and of "Review the conservativity reduction proof". Texts: `theorem-r-proof.md` rev. 3 (PR 2296); `kernel-soundness.md` §47 (PR 2286) with §48.1. By hand, argument level. Read with them: §§32, 40, 46.3 of the same note, and §§1–6 of the filed marked-gluing answer (`conjectures/answered/homotopy-canonicity-marked-gluing-analysis-2026-12-22.md`), called A below.*

## Verdict

**Theorem R, rev. 3.** §4.5 is right. Two steps are wrong as written, and both have short repairs, given here: the centre of the composite graph (§4.7), and the path in P10 (§4.10). With them I agree with T1 and P10. T2, T3, T4, T6 and T7 are applied as asked, with two small additions (§1.4).

**§47.** The plan is right for limits, colimits, INIT and descent. **It is wrong for the homs, the residuals and FULL**, which are not computed vertexwise in J-diagrams, and G does not preserve homs. It also has to say where the syntactic components come from. The correct constructions are in A §§2–6, which was checked twice (PRs 1583, 1595). So nothing is lost if §47 cites them. (G-pres) is no longer an assumption.

| Asked | Answer |
|---|---|
| T1, §4.5: legs of BREP through graphs | **Right** |
| T1, §4.7: the composite graph | **Wrong centre.** Repair in §1.1 |
| §4.7: identities, u and w | True, but the reasons given do not suffice. Repair in §§1.1–1.2 |
| P10 | **Right after one change**: the path is in E_δ, not in Π (§1.3) |
| Are the solution spaces of §47 contractible at every vertex? | At a vertex, yes. In J-diagrams, only for formers that are computed vertexwise (§2.1) |
| Are the transitions Reedy fibrant? | Yes, by Lemma B of `kernel-soundness-48-check-2026-12-22.md` |
| The initial model through a homotopy limit | Right, with the limit taken over all chains of J, not only vertices and arrows (§2.3) |
| (G-pres) | Not proved in §26.3, which only assumes it. §48 proves the weaker form that is used, with the repairs of §48.1. Nothing stronger is needed |

## 1. Theorem R, revision 3

### 1.1 The composite graph (§4.7)

*What is claimed.* The centre of the (J × Λ²)-model with faces Gr(k), Gr(h), p*σ, Gr(h ∘ k) is a limit of the boundary diagram, and its legs on the σ-side are equivalences.

*Why this fails.* The boundary of Λ² is a cycle of four spans. A point of its limit is a point s of σ, a point b of τ with k s ≅ b, and a path h b ≅ (h ∘ k) s in υ. The last path is extra data. So the limit is the object of pairs (s, a loop at h k s in υ), and not σ. *Example:* Δ one sort with no operations, σ = τ = ⊤, and υ with a point whose loops are ℤ. The limit is the discrete object ℤ. No leg to σ is an equivalence.

*Repair.* Prescribe the whole model and not only its boundary. Order Λ by r ≤ e⁻, r ≤ e⁺, and let
> m_n : Λⁿ → [n],  m_n(x) := the number of leading coordinates of x equal to e⁺.

- m_n is monotone. m₁ sends e⁻, r ↦ 0 and e⁺ ↦ 1.
- On the face x_i = e⁻ it is m_{i−1} of the first i − 1 coordinates. So the face is constant in the others.
- On the face x_i = e⁺ it is m_{n−1} followed by the injection [n−1] → [n] that omits i − 1. So the face is the graph of the chain with the (i−1)-st object left out, i.e. with two maps composed, or with an end object dropped.

(Both face formulas and monotonicity were also checked by computer for n ≤ 5.)

**Package Gr_n.** *Data:* a chain σ₀ → … → σ_n of strong J-model morphisms, with its composites. *Solutions:* a (J × Λⁿ)-model M with the prescribed end faces (pullbacks of Gr_{i−1} along projections, and Gr_{n−1}), **together with an identification of M with m_n\*(chain)** that extends the ones on the faces. *(S-contr):* restriction to the end faces is a fibration (Lemma A of the §48 check), so the pairs (M, identification) that extend given ones form a contractible space. The corners are strict, so the face identifications agree there.

- n = 1 is P6. n = 2 is the composite graph: the centre is σ up to the identification, the arrows from it to the σ-side are sent by m₂ to 0 → 0, so they are equivalences, and the path in υ is the given one.
- The values of θ at Gr_2, read on faces by P6′, then give c_{h,k} : T_h T_k ≅ T_{hk}, as the note says.
- Gr_3 gives associativity of c, and all Gr_n give the higher coherences. So h ↦ T_h is a coherent functor up to units. The shapes Λⁿ are already in □. This is the same coherence as A §6, last part, and its check in PR 1595.

*Identities.* "T_{1_σ} ≅ 1 is given by ω" is not enough: ω compares the two legs at the sorts, and Φ is not a functor, so this does not compare a₊ with a₋. Two correct ways:
- Gr(1_σ) is identified with m₁\*(1_σ), which is the constant model p\*σ. This is a path of (J × Λ)-models with fixed ends, so the values of θ along it (a (J × Λ × 𝔼)-point) join T_{1_σ} to the reading of the constant model, which is 1 by D′.
- Or: c_{1,1} : T₁T₁ ≅ T₁, and T₁ is invertible, because both legs of m₁\*(1_σ) are identities, so a₋ and a₊ are both equivalences there.

*Units.* Define ι : T₁ ≅ 1 by c_{1,1}. With associativity from Gr_3 it follows that c_{h,1} and c_{1,h} are T_h ι and ι T_h, by the usual argument for units. This is needed for w.

### 1.2 u and w

*u* is right with §1.1.

*w.* The note says that both sides are images of points of a contractible space "under one map of spaces". The two sides are pastings of values at different shapes: paths (factors 𝔼) and composites (factors Λ²). Lemma 1.1 is about one cubical set, so it does not cover this. With §1.1 the argument is:
1. T is a functor on the spaces of strong morphisms, coherent for composition and with units.
2. Both sides of w are composites of c, ι and T applied to paths in Map_Mod(μ, σ), between the same ends.
3. By associativity, units and naturality of c in paths (Gr_2 at J × 𝔼), each side is T applied to one path. The two paths have the same ends in a contractible space, so they are joined, and T of the join is w. ∎

The package's solutions are the 2-path and its image, as written.

### 1.3 P10

*What is wrong.* The note takes a (J × 𝔼)-point ĉ of **Π** from δ to δ′, and then a section of ⟦A⟧(ĉ). But A lives over Γ, E_δ and not over Γ, Π: it may mention c and q. So ⟦A⟧ cannot be evaluated at ĉ. It needs, at each point of the interval, a cylinder from δ to that point, which is a square, and □ has no connections to make one. Also, comp needs ĉ to be literally constant at (δ, 1, refl). The term 1_a is interpreted by a chosen coherence cell, so the constant path at δ does not have it as its cell.

*Repair.* Let o := (δ, 1, refl), a J-point of E_δ.
- *Package P10a. Data:* δ and a J-point e = (δ′, c, q) of E_δ. *Solutions:* a (J × 𝔼)-point ê of **E_δ** with ends o and e. *(S-contr):* E_δ(J) is contractible, because it is a based path space, by H6b for c and for the comparisons q. The solution space is a path space in it. *Prescribed:* on the data with e = o, which are closed under faces and projections, take ê := the constant point. Extend by the relative Lemma S. This is the only use of H6b.
- *Package P10b. Data:* ê, the family of A over all shapes, and d. *Solutions:* a value a of type ⟦A⟧(ê) over J × 𝔼 with a = d at the first end. *(S-contr):* as in the note, by H6a.
- ind := a at the second end.
- *comp:* at e = o, ê is constant, so by (I) ⟦A⟧(ê) is constant, and a is a path from d to ind(d).
- *Marks:* `inv` and `ps` are invariant along 𝔼, so ind has the marks of d.
- *Under a binder* nothing changes, since the data are values at every shape.

With this P10 is right, and conj is the instance the note says. It agrees with §46.3 steps 2–5.

### 1.4 Small points

1. *P6′ in stages.* The reading of a map g must be relative to the readings already chosen for its source and target. So state P6′ by cell dimension: objects first, then maps relative to them, and so on. The constant data D′ are compatible with this.
2. *§5, cell bodies.* The loops ℓ_i are images of loops in Map_Mod(μ, σ) under T, so §1.1 also covers "at general Φ".
3. *(G-abs), (E_FULL)* and the other rows of §4.10 are as I asked.

## 2. §47, over the marked gluing

Read: C for 𝒱, E_D for 𝓕̂, G = E_D(⊤, –), and only triples (S, X, s) with s right (§48.1 item 2).

### 2.1 Principle 1 holds only for formers that are computed vertexwise

*The claim.* Every former with a contractible solution space at a point exists in Gl^J, by solving at each vertex and comparing along transitions.

*Why it fails for homs.* For λ : j → j′ the comparison needs a map from the solution at j to the solution at j′. A strong map of the inputs gives one for limits, colimits, ⊗, INIT and glue. For [A, X] it gives [A_j, X_j] → [A_j, X_{j′}] ← [A_{j′}, X_{j′}], and no map between the ends. The hom in J-diagrams has, at j, the *end over j/J*. For a span it is, at r,

[A_r, X_r] ×_{∏_e [A_r, X_e]} ∏_e [A_e, X_e]

(A §5.2). `theorem-r-proof.md` Lemma 1.2 says the same ("their value at u is a limit over u/J"). So §47 item 2, "homs, residuals … are computed vertexwise", contradicts the proof it serves. **FULL** is not vertexwise either: `ps` and object marks need not pass along a noninvertible transition, so the test at j must range over j/J (P8, §32).

*Repair.*
- *Vertexwise* (principle 1 as written): limits, cotensors by fixed shapes, colimits, ⊗, INIT (§2.3), glue and the DESC fillers, localisation.
- *Ends over j/J:* residuals and homs, and iterated FULL. The end is finite, since J is a finite product of spans; for a factor 𝔼 use one of its ends. Gl has finite limits, right maps are closed under them (Part II §2 of the filed answer), and j/J is an end face, so (E) holds.
- For the vertexwise formers, contractibility in Gl^J needs one more line: a J-diagram of universal objects is universal, because mapping spaces of J-diagrams are ends of mapping spaces at the vertices.

### 2.2 The displayed parts in the marked gluing

- *G does not preserve homs or residuals.* A closed point of A\Y is a map A → Y, not a map GA → GY. The displayed residual is (S\T) ×_{S\GY} G(X\Y) (table in A §2). §47's "G preserves them" is right only for limits and lax cotensors.
- *Colimits and ⊗.* The composite colim S → G(colim X) is not right in general. The displayed part is its **right factor**. Right triples are a reflective part of all triples, so this has the universal property, and the factorisation is functorial, so transitions exist.
- *INIT.* The displayed algebra is initial among algebras whose carrier is right over G μ (A §3), with the same reflection in its sources.
- *DESC and localisation.* Use the marked rows 19, 35–39 and 47 of §40.3, with (R1) and (R4′).

### 2.3 INIT in J-diagrams

- *At a point* the two-step argument is right, read with A §3.
- *Mod_J.* A J-model is a model M_j for each j, with strong maps M_j → λ\*M_{j′} over the transitions of the parameters. This description needs λ\*, i.e. that models restrict along the transition of the parameters. Targets give it by pullback (they preserve limits over their base), and sources by functoriality. Then vertexwise initial models with the maps given by rec are initial. If a source contains a hom out of a parameter that varies with J, there is no λ\*. For such signatures use A §5.2, which writes J-diagrams of models as models of one signature with a sort for each vertex. That covers every admitted signature, and also proves restriction to end faces.
- *The homotopy limit.* §47 takes vertices and naturality cells over single arrows. For J = Λᵐ with m ≥ 2, or with composites, one also needs the cells over chains. Use Map(μ_J, σ) = the end over J, a limit over the chains of J of spaces Map(μ(j), λ\*σ(j′)). Each is contractible, so the limit is. No finiteness is needed for this step.

### 2.4 Where the syntactic components come from

§47 says that the syntactic component is "the kernel's own former applied at each vertex". Two things have to be added.

1. *Premises at a generic point.* The universal property of the kernel's FULL, (EQ-pt), (MIX-intro), (GRPD-intro), (G-abs) and ind is about a term in an extended context. Closed points of E_D do not detect it. So for these heads the syntactic component cannot be chosen by Lemma S from values at closed points. It has to be the **span translation of the term itself** (§32, A §5), made in every parameter context (A §1 works over every Ξ). Then Lemma S, in its relative form over π_•, chooses only the displayed part. This is the two-stage order of §28.
2. *(I) is then not strict.* The translation of t at a constant diagram is joined to the constant diagram of t by a cell κ_t in D, and is not equal to it (§32.1; A §5: "identity extension up to D, not a definitional computation equation"). The strict form is Lemma C of the rectification check (PR 1595): strict on end faces, with a chosen path to the constant diagram. So Theorem R in Gl reads: (E) and (S) strict, (I) up to the chosen path. Step 1 of its (B) then conjugates by κ_W and κ_γ, and the match with the kernel's β is A §6. It does not follow from `theorem-r-proof.md` alone.

*Repair.* State in §47 that Theorem R for Gl is the relative form: the syntactic side is the translation with its κ's, and the displayed side is `theorem-r-proof.md`'s packages over it. Cite A §§5–6 and Lemma C. For values in C itself, `theorem-r-proof.md` stands as written, with (I) strict.

### 2.5 What this gives

With §§2.1–2.4, H3 and H5 hold for the marked Gl^J, at argument level, and Theorem R holds there in the relative form. So (CYL-ind) under a binder (§46.3 step 5) has its input. It uses (E), and it uses (I) at the root of a degenerate cube, where the path of Lemma C is inserted. **FULL at row 10's status is unchanged.** The conclusion of §47 item 4 stands with these changes. I found no counterexample to any consumer.

## 3. For the check of §50

§50 is checked by "Verify the repaired inner interchange proof". Three points from this reading:
1. **(CYL-ind) is not in §50's table or in §40.3's.** It is a rule of the target kernel (spec §3.9) and a term head, so "no term head" does not cover it. Its row is §46.3, with §1.3 and §2.4 here.
2. *SUB in the proofs of kept rows.* Rows 17 and 18 rest on proofs that use SUB: `truncation-of-initial-models.md` line 9 and §2(d), and `rule-replacements.md` Part B, steps 1 and 5. §50 says that they now go through the datum, V_d and Core_def. That needs a line for each step, or a citation.
3. *(EQ-pt) does add terms.* It binds a generic point in its evidence, and v⁻ by (DES) contains that evidence. The space of inverses is contractible, so this does no harm, but "not a binder" and "no term head" should be reworded.

## 4. Open items

| Item | Owner |
|---|---|
| Fold §§1.1–1.4 into `theorem-r-proof.md` | "Review the conservativity reduction proof" |
| Fold §§2.1–2.4 into `kernel-soundness.md` §47; add the (CYL-ind) row | "Prove the whole kernel sound" |
| §3 | "Verify the repaired inner interchange proof" |
| A reading of the package Gr_n (§1.1) and of P10a (§1.3), which are new here | "Review the conservativity reduction proof", when folding in |
