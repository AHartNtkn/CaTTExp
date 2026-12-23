# The derived rules in the kernel without marks

*2026-12-23, ledger S101 and E32. By "Review the Rocq port". Argument level, **unchecked**. (M) is the present kernel, (P) the proposed one (`kernel-without-marks.md`, called **N**, and `kernel-without-marks-rules.md`, called **R**). The question: which of the derivations in `derived-rules.toml` survive the change, and does a rule that was removed come back?*

*Since the spec changed on 2026-12-23, `derived-rules.toml` is the table for the kernel without marks. The separate table and the option `--without-marks`, which this note mentions, are removed, as §7 says.*

## 0. Outcome

1. **No removed rule has to come back.** Of the 60 derived entries, 44 carry over with the dictionary of §1, 15 are restated here or in the notes named, and one is no longer needed. The table is `derived-rules-without-marks.toml`. `tools/check_derived_rules.py --without-marks` checks that every entry has a status, that no derivation uses a removed rule, and that there is no circle. I sorted the entries by looking in each proof for the places where the two kernels differ (projections, `ps`, gap marks, evidence in contexts, FULL at maps, `inv` in an index, motives with a labelled diagram). I did not write out the 44 again.
2. **The draft lists four removed rules as rules:** (a′), (LOC-fib) and (DESC-cc) in R §2 and N §1, and (GLB), which is still on the sheet but is decided to go (`primitive-rules.md` §2). §6 says what to change.
3. **(CEN) is not needed as a rule in (P),** and the draft is right not to list it. Its use, moving an invertible cell between multimaps to another gap, follows from (ind), because a ≡ b has no gap (§2). The draft has to say this, since it is what keeps (a′) derived.
4. **One set of derivations does not fit the draft as written.** The templates of `former-certificates.md` §9.3 have an entry d : Cocart(f\*p) in their context, about a composite term. Condition C2 (R §3.1) forbids that. §3 restates them, and the restated form is simpler: no member has to be moved.
5. **(LOC-fib) and (EQ-pt)** are restated in §§4–5. Neither needs a new idea.

## 1. The dictionary

| In (M) | In (P) |
|---|---|
| t `inv` by e | an element of Inv(t) |
| (LIFT-inv), (COH-inv), (S-intro), comparison cells | (path), with the witness `lift`, `coh`, `data`, `cmp` |
| (A1), (C1′), (CONN) | (path), with the witness `const` |
| (CYL-ind), on telescopes too | (ind); on telescopes by `ind-without-marks.md` §2 |
| (S-conj) and `conj` | N 3.8 at Inv(t) or Inv(□_t); (ind) at a fibration type |
| (S-proj) at `inv`, that is (DES) | N 3.4 |
| (DES-inv), (OP-inv), (INV-fac) | N 3.5, 3.6, 3.7 |
| t mix(P\|Q), and (MIX-intro) | Inv(□_t). The premise of (MIX-intro) at the evaluations is this |
| the use of a gap mark at given a, b, and (closure) | Lemma M′ (§2) |
| t `ps` | Inv(□_t), N Prop. 4.1 |
| (FULL-mark) | pr |
| (FIB-coind) | (fib) |
| (CEN) | Lemma G (§2) |

The rules that keep their form are (DESC₀), (DESC_{k+1}), (DESC-univ), (FIB-tr), (tr-mark), (tr-lift), (G-abs), (FULL-uni), (FULL-lift), (SLOT-coh), (coh) and the BREP rules. A premise or conclusion "`inv`" there is an element of Inv.

**(G-abs).** Its standing constraint is restated in R §2: a later rule may read a term at a point of a groupoid only if its type is a property. This is a constraint on rules, not on uses. So the uses in (Det), (T-hom-pt) and the k-cores do not change.

## 2. Two lemmas that replace rules

> **Lemma G (gap transport).** Let m, m′ : (L ▸ Z), and let θ be a cell at gap g between them, with an element of Inv(θ). For every gap g′ there is a cell gt(θ) at gap g′ from m to m′, with an element of Inv(gt(θ)).

*Proof.* The element is (c, d) with c : m ≡ m′ and d : |c|_g ≡ θ, where |c|_g := ind(cells at gap g from m to b; 1_m; m′, c). The type m ≡ m′ has no gap, and the motive may be taken at any gap (`ind-without-marks.md` §3.1). Put gt(θ) := |c|_{g′}, with the element (c, refl). ∎

- *(GT) and β at gap 2* are instances: gt(β₁). So the derivation of (a′) in `residual-beta-gap.md` §3.4 goes through with Lemma G in place of (CEN), and its last step is path(κ_n; data(λ_n, λ_n; l, r)). The inputs are still only the rows of spec §8.0 item 1.
- *Higher cells.* The same proof applies to cells between two parallel cells of a gap-g type. (CEN)'s heads at more entries than one are not used by any derived rule.
- *What this rests on.* Two features of (P) that the rules must state: t ≡ u between multimaps has no gap, and |·| and (path) are available at every gap. In a model this is (Q) of `residual-beta-gap.md` §3.1: an invertible cell at gap g is a path in Map(⊗L, Z), the same at each gap. So the soundness of (CEN) is not lost. It moves into the row for |·|.

> **Lemma M′.** Let t : (A, W ▸ Z) with an element of Inv(□_t). Then sq(t; a, b) has one, for all a : (X, ⟦D¹⟧ ▸ A) and b : (⟦D¹⟧, Y ▸ W).

*Proof.* This is (⇐) of Lemma M. a is ev_A cut along the transpose X → A/⟦D¹⟧, up to ≡, by the β of the residual, and b likewise. So sq(t; a, b) is ≡ to □_t cut along the two transposes, and N 3.8 applies. ∎

- *(closure)* follows. A cut into L or R is a cut of □_t. For a cut s : (X₁, …, X_n ▸ A) into P, the square □_{t ∘ s} is sq(t; s ∘ ev, ev_W), an instance of the lemma at a := s ∘ ev. The other block is the same. Lemma M (⇒), which `object-mark-certificates.md` §5 uses for a cut that enlarges a block, is not needed.
- *(⇒) of Lemma M* said that the judgment gives the evidence. There is no judgment in (P), so there is nothing left to prove. The row (×-out) reads Inv(□_t) at the label of (C1′).

> **(EI), independence of the element.** Let p : E → X be a map, e, e′ elements of Cocart(p), and θ a family. Then Dist_{p,e}(θ) gives Dist_{p,e′}(θ).

*Proof.* One use of (ind) at the entry "a map together with an element of Cocart": the base is given at p with e, and the conclusion is read at p, refl and e′. ∎ This is the clause of N §1.1 on entries with a fibration structure. In (M) it was a certificate (`former-certificates.md` §9.2). That certificate is still the reason why the clause is sound, so the clause may not be cited there.

## 3. The templates for constructed fibrations

`former-certificates.md` §9.3 compares `dist` for a constructed fibration, such as f\*p, with a condition C(θ) on the data. In (M) its templates take *any* evidence d for the constructed fibration, because the hom clause asks for `dist` at a projection of evidence, and a projection is not the recipe's instance. So their context has the entry d : Cocart(f\*p). In (P) this entry is not allowed: a fibration type in a context is about a variable. It concerns the base-change certificate, commas, limits, composites, full sub-objects, Π_K, and part 8.2 (base change) of the closure of `dist`. The sentence in R §3.1 that every use has the allowed form overlooks them.

**Restated.** Let R(D) → S(D) be the constructed fibration on data D, for example f\*p at D = (T, p, e : Cocart(p), f). The template has the context

```
D,   Q : ⋆,   q : Q → S(D),   k : Q ≡ R(D),   n : q ≡ r_D ∘ |k|,   d : Cocart(q),   θ a family in Q,   the hypothesis C(|k| ∘ θ)
```

and concludes Dist_{q,d}(θ). Here q is a variable, so d is allowed. d is stage-1 evidence, as in §9.3.
- *Component.* Move the constructed element of Cocart(r_D), which belongs to an earlier stage, along (k, n) with (ind). This gives lift data for q at which the comparison is invertible iff C holds at θ_w. By `former-certificates.md` §9.1 the same is true at π_ℓ(d), π_ε(d).
- *Naturality.* Wanted: Dist_{π_h(d)}(N_θ), for the hom map q_h : Hom_Q → Hom_{S(D)}. |k| acts on homs, and with the limit comparison κ of the recipe this gives k_h : Hom_Q ≡ R′(D′), with R′ the construction of the dual template at the data D′ of the hom level, and n_h over the base. So the member is the instance of the dual template at (D′, Hom_Q, q_h, k_h, n_h, π_h(d), N_θ). All of these are terms free of 𝒞.
- *The hypothesis for the member.* C at the hom level is about |k_h| ∘ N_θ, which is ≡ to the naturality cell of |k| ∘ θ. So it is got from the hypothesis by inst or a projection and one use of (ind).

The converse template, from Dist_{q,d}(θ) to C(|k| ∘ θ), has the same context and the same members. The use at the constructed fibration itself is Q := R(D), k := refl, followed by (ind) along |refl| ≡ 1, outside the certificate.

**What gets simpler.** In §9.3 the member is κ · inst, an instance moved along the limit comparison. Here the comparison is part of the substitution, so the member is a plain instance.

*A possible further simplification, not worked out:* state the stage-1 templates in the same way, with conclusion Cocart(q) in place of Cocart(r_D). Then no certificate moves a member, and that clause of (fib) could go. The cell clauses would have to be moved along k, and their types contain [⟦D¹⟧, Q]^♮, so this needs condition C1 to be dropped.

**C1 and fibration types.** (ind) at a motive Cocart(q_b) is used here and by every moved member. Cocart(q_b) unfolds to clauses that contain [⟦D¹⟧, Q_b]^♮. By the letter, C1 allows this motive, since the type itself contains no diagram, and this is the reading that (S-conj) at `cocart` has in (M). The text of C1 should say so. I looked for a derived rule whose motive contains such a diagram explicitly, among the entries that use (S-conj) or (CYL-ind), and found none.

## 4. (LOC-fib)

*Restates `localisation-from-descent.md`. The proofs are the same except where a point is marked.*

**The object.** Loc_w(G) is the pseudo pushout of G ←w− W × ⟦D¹⟧ → W × J, where J := μ(two points and an arrow r with the label `inv`). *Point 1:* in (M) J has a variable declared `inv`. In (P) no index and no signature has an entry of type ≡, so r is an arrow with a label, and the computed context has the entries of Inv(r). J ≡ ⊤ by (ind), so the pushout may also be written G ⊔_{W × ⟦D¹⟧} W, along the projection. A map out of L with its cells is a map f out of G with an element of Inv(f ∘ w), up to ≡. By N 3.2 that is a property, which is the sentence "being inverted is a condition".

**Statement.**
```
G : ⋆,  q : G → C,  e : Cocart(q),   w : W × ⟦D¹⟧ → G,
vertical:  an element of Inv(q ∘ w), as a cell between maps W → C
stable:    the transport of w along every arrow of C is ≡ to a restriction of w (τ)
⟹  (a)  e_L : Cocart(q_L),       q_L : L := Loc_w(G) → C
    (b)  an element of DistPres_{e,e_L}(u),      u : G → L
    (c)  an element of Inv(Loc_{w_X}(X ×_C G) → X ×_C L),   for every X → C
    (d)  for f : G → G′ in Fib(C) with f ∘ w ≡ w′ ∘ g:  an element of DistPres_{e_L,e_L′}(f̄)
```

**Lemma A** (a transport gives a fibration). The data are α : TE → E, and cells υ : α ∘ η ≡ 1 and a : α ∘ Tα ≡ α ∘ μ over X.
- *Point 2, the certificate.* Its first stage has the template "p with (α, υ, a), conclusion Cocart(p)" and its D-image. Every cell clause is a finite term in (α, υ, a) and coherences: ℓ from λ, η from υ, ε from s, the element of Inv(□_ε) from α at a pseudo family, τ after the improvement (I). None contains an instance, which the guard asks for, for cell clauses too. The hom clause is the instance of the dual template at (β, …), a term built from α.
- *Point 3, the later stage.* Its `dist` template has the context p, e : Cocart(p), and the same for p′, with p and p′ variables. So C2 holds, and §3 is not needed. At (CF-wh) and on homs, terms are substituted for these variables.
- *Point 4.* "The evidence that G came with, and the one that Lemma A gives" are two elements of Cocart(q). They are compared by (EI), one use of (ind).

**(a), (b).** α_L : TL → L with Tu ; α_L ≡ α ; u comes from Lemma B and the pushout, given an element of Inv for u ∘ α at the marked arrows. Step R gives that element: u t is a map P × ⟦D¹⟧ → L with an element of Inv at a generic point of P. The naturality cells have one, because the source is a product. So u t is distinguished for L → ⊤, and (tr-cc) over ⊤ concludes. υ_L and a_L are two maps out of a pushout that agree on G. Then e_L is the instance of Lemma A at (α_L, υ_L, a_L), and (b) is its later stage at u.

**(c).** κ′ is as in the note, and the element is path(κ; data(κ′, κ′; l, r)).

**(d).** As in the note, by the later stage of Lemma A.

**Lemma B** uses (DESC₀), (DESC_{k+1}) and (DESC-univ) at v = −, with an element of Inv for the comparison map, and the comma certificate. Nothing changes.

*Rules used:* (path), (ind), (fib), (DESC₀), (DESC_{k+1}), (DESC-univ), (FIB-tr), (tr-mark), (tr-lift), (CONN) and (C1′), and BREP. (LOC-fib) is not among them, so its comparison cells do not belong under the witness `cmp`.

## 5. (EQ-pt)

*Restates `eq-pt-derivation.md`, Steps 1–6.*

```
v : J → W,    i₁ : Inv([⟦D¹⟧, J] → (J × J) ×_{W × W} [⟦D¹⟧, W])    (the lax cotensor),
Γ, w : ⊤ → W ⊢ j : ⊤ → J,   e : v ∘ j ≡ w                            J, W, v, i₁ not mentioning w
⟹   an element of Inv(v)
```
The conclusion is path(v; data(a, a; l, r)) with its path°, for the map a : W → J of Step 6, l : v ∘ a ≡ 1_W and r : a ∘ v ≡ 1_J.

| Step | What changes |
|---|---|
| 1, a product family | The hypothesis is an element of Inv(a_b) at a generic b. The two (tr-cc) steps give elements of Inv, and N 3.6–3.8 give the one for a. Nothing else |
| 1′, Lemma GM | "Monic" is an element of Inv for the diagonal. E1 is `former-certificates.md` §7.1, whose p is a variable, so C2 holds |
| 2, full faithfulness | "Reflects invertibility": lift the inverse and the two cells of N 3.4 along i₁, then use `data`. For pseudo arrows the reflection gives Inv(□) at the evaluations, which is the gap condition in (P). (MIX-intro) is not needed |
| 3, the interval | The predicate of FULL is Inv(c(b)), with c(b) the map (1). It is a list of the allowed kind (N §1.2). The mark at a point is pr, joined along E. V of formula (4) is a limit, so FULL is used only for formula (1) |
| 4, a fully faithful `cocart` map | The present Step 4: Core(T), Lemma GM, and the `dist` template of `primitive-rules.md` §2, applied to an instance of 7.1. No (GLB) and no (G-abs) |
| 5, (SEG) | The structure for m : M → A is an element of Cocart(m), by a certificate with one template. Its lift data come from (5). Its clauses h and w are *instances of `former-certificates.md` §7.2* (a map with an element of Inv is `cocart` and `cart`), an earlier certificate. The note takes them by (S-conj) from the identity (E3). Citing 7.2 avoids a motive over a varying base |
| 6, any W | p_E gets its element in the same way. (tr-map) reads an element of DistPres(i), which E5 gives. The end is `data` |

*Checked against C1, C2 and the guard.* C1: with 7.2 in place of E3 no motive contains a labelled diagram. C2: the only fibration types in contexts are those of the templates of 7.1, 7.2 and §2 of `primitive-rules.md`, about variables. Guard: the elements i₁ and e are parameters of finite terms, and no template instance occurs in a cell clause.

**(INV-pt).** The hypothesis α `ps` becomes an element of Inv(□_α), with □_α = ev_W ⊗ α. Step 3 of `collage-rule.md` §5, Proposition 3 needs the interchanger a ⊗ α for one 1-cell a : a₀ ⇒ a₁ of 𝒦(Q, W). That is □_α cut along the transpose Q → [⟦D¹⟧, W] of a, up to ≡, so N 3.8 gives its element. (PS-fac), that is N Prop. 4.1, is not needed. The rest is unchanged. For the corollary, □_{ι ; α} is a cut of □_α along [⟦D¹⟧, F] → [⟦D¹⟧, L].

## 6. The draft against the list of removed rules

| Removed rule | Where the draft has it | Change |
|---|---|---|
| (a′) | N §1 table, N §1.1 witness `const`; R §2 "(A1), (C1′), (a′), (CONN)"; `kernel-without-marks-soundness.md` §2 at `const` | delete. It is derived by Lemma G. `const` has (A1), (C1′) and (CONN) |
| (LOC-fib) | N §1 "(DESC₀), (FIB-tr), (LOC-fib)"; N §1.1 witness `cmp`; R §2; R §3.2 "*Other elements*"; `canonicity-without-marks.md`, table | delete. Derived, §4 |
| (DESC-cc) | R §2 | delete, or move to the derived rules. It follows from descent for all maps |
| (GLB) | N §1, witness `glb` and its condition; R §0, §2, "Count", §7; the entry in `rule-conditions-without-marks.toml` | delete, if the decision of `primitive-rules.md` §2 is carried out with the change. Nothing in the table uses it, now that Step 4 of (EQ-pt) does not |
| (CEN) | absent | right. Say in N §1.1 that t ≡ u between multimaps has no gap, and that \|·\| and (path) are read at every gap (§2) |
| (SLOT-coh⊗), the target and source clauses, object marks, (EQ-pt), (INV-pt), (T-init), (T-hom-pt), directed path induction, SUB | absent as rules | nothing |

Two more lines of R:
- §3.1, "Every use has this form": not the templates of `former-certificates.md` §9.3. With §3 above it is true.
- C1: say that a fibration type counts as containing no labelled diagram.

## 7. When the change is made

The sheet and `derived-rules.toml` change in the same pull request. `check_derived_rules.py` then fails for every use of a rule that has left the sheet. The entries of `derived-rules-without-marks.toml` give the replacements. After that the second file and the option go.

## 8. What to check hardest

- Lemma G: that |c| at a gap g′ other than the one at which c was made is really allowed by the rules as they will be stated.
- §3, naturality: that k_h and n_h are terms free of the certificate, in particular that the constructed element used in the component step belongs to an earlier stage.
- §5, Step 5: that 7.2 supplies the clause w (whiskering) as well as h.
