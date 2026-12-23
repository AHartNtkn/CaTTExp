# The derived rules in the kernel without marks

*2026-12-23, ledger S101 and E32. By "Review the Rocq port". Argument level. **§§2–5 checked 2026-12-23** (`reviews/derived-rules-without-marks-check-2026-12-23.md`): they hold with repairs D1 (§3, the target of q varies too) and D2 (§2, the identity at a gap is kept when the clause of (CEN) goes), and with a second citation in Step 5 of §5. All are applied here. Compared with the sheet and `derived-rules.toml` as they are since marks left the spec (PR 2690). (M) is the kernel with marks, (P) the one without, N is `kernel-without-marks.md`. The question: which derivations survive the change, and does a rule that was removed come back?*

## 0. Outcome

1. **No removed rule has come back.** The sheet has none of (a′), (LOC-fib), (DESC-cc), (GLB), (EQ-pt), (INV-pt), (MIX-intro) or (CYL-ind) in §§4–9. I read the list of its rules. `check_derived_rules.py` passes: 68 derived entries, no circle. The tables in N §1 and `kernel-without-marks-rules.md` §2 still list (a′), (LOC-fib) and (DESC-cc) as rules, but both notes say that the spec holds where they differ.
2. **One set of derivations breaks a condition of the sheet.** The templates of `former-certificates.md` §9.3 have an entry d : Cocart(f\*p) in their context, about a composite term. Sheet §4 allows a variable of a fibration type only if it is about a variable. Restated in §3. In the new form no member has to be moved.
3. **The part of (CEN) that forgets gaps has no use left.** Its one user is (a′), and there moving an invertible cell to another gap by |c| is enough (§2). So that part of (SLOT-coh) can go, if the identity 1_a stays a term in every gap.
4. **(LOC-fib) and (EQ-pt)** are restated in §§4–5. Neither needs a new idea.
5. Smaller changes to the entries: §6.

## 1. How the entries sort

I looked in each proof for the places where the two kernels differ: projections of evidence, `ps`, gap marks, fibration marks in contexts, FULL at maps, `inv` in an index. I did not write out again the ones that carry over.

| | Entries |
|---|---|
| Restated in N §3 or `ind-without-marks.md` | (S-conj), (CYL-ind) on telescopes |
| Restated in §2 | (a′), and Lemma M, whose half (⇐) is now (MIX-intro) |
| Restated in §3 | the base-change certificate, Lemmas 1 and 3–5 of `k-core-inputs.md`, (DJ-cocart_L), closure of `dist` and `cc` at 8.2 |
| Simpler | independence of evidence (EI) |
| Restated in §§4–5 | transport (Lemma A), (LOC-fib), (EQ-pt), (INV-pt) |
| Not needed any more | (CYL-ind) on telescopes with gap marks; `conj` as an entry of its own |
| Carry over, with "`inv`" read as an element of Inv | the rest |

**(G-abs).** The restated constraint of spec §6.10 (a rule may read a term at a point of a groupoid only if its type is a property) is about later rules. Only (T-hom-pt) still uses the rule. Lemma A1, the inner gaps and the k-cores do without it (`g-abs-uses.md` §3.1).

## 2. Gap transport, gap conditions, independence

**(a′) without (CEN).** The chain of `residual-beta-gap.md` §3.4 uses two moves between gaps: β₂ from β₁, and (GT), from m ≅ m′ at the last gap to the same at the gap before. Each moves *one* invertible cell between two multimaps. By `gaps-and-invertible-cells.md`, Proposition 3, that is |c|_{g′} for the element (c, d) of Inv. β₁ has its element at its own gap, by the witness `cmp`. The other inputs are the rows of spec §8.0 item 1. So (iii) of spec §8.0 needs (ind), (path), those rows and the identities at every gap, and not (CEN).
- *The identity at a gap (D2 of the check).* |c|_g := ind(a →_g b; 1_a; b, c) starts from 1_a in gap g. For a : (L, R ▸ Z) with R not empty this is a multimap (L, ⟦D¹⟧, R ▸ Z), and without (CEN) no other line of sheet §8 gives it. So the sheet has to say: the identity 1_a of a multimap a is a term in every gap. This adds no strength. The unit row gives a° : (L, ⊤, R ▸ Z). Substitute ! : (⟦D¹⟧ ▸ ⊤) in it. The result is an arrow in gap g whose ends are joined to a by the row's β, and (ind) moves both ends to a. The other coherences of the coherence case are |c|_g, for c given by the witness `coh` in the last gap.
- In `derived-rules.toml` (a′) is the only entry that uses "CEN". So no derived rule needs a coherence whose labelled entries stand at several gaps, or a head of the `inv` form at another gap.
- *What goes:* the words "at any gap" in the clause of sheet §8. Its last sentence, that a coherence may stand at any gap, is replaced by the one on identities. The clause itself (labelled cells collapsed to one node) stays for the reason given in that note, the types with an earlier instance at a coherence.
- *Uses outside the table.* I searched the notes and the spec for the name. `syn-pair-algebraic-gluing.md` cites (CEN) for the residual by a disk being the lax cotensor, which is (a′). The other places describe the rule. An argument that uses it without the name would not be found this way.

**Lemma M.** In (P) mix(A|W) for t *is* Inv(□_t). The use at given a and b is an instance: a is ev_A cut along its transpose, up to ≡, and b likewise, so sq(t; a, b) is ≡ to a cut of □_t.
- A cut s : (X₁, …, X_n ▸ A) into a block: □_{t ∘ s} is sq(t; s ∘ ev, ev_W), the instance at a := s ∘ ev. So (cut) needs only this half of Lemma M. The half through (×-out) is not needed.

**(EI).** Let e, e′ be elements of Cocart(p). Dist_{p,e}(θ) gives Dist_{p,e′}(θ) by one use of (ind), with b := p, Q(b) := Cocart(b), q₀ := e, q₁ := e′ and c₁ := refl. The certificate of `former-certificates.md` §9.2 is still the reason why (ind) with Q is sound, so (EI) may not be cited there.

## 3. The templates for constructed fibrations

`former-certificates.md` §9.3 compares `dist` for a constructed fibration, such as f\*p, with a condition C(θ) on the data. In (M) its templates take *any* evidence d for the constructed fibration, because the hom clause asks for `dist` at a projection of evidence, and a projection is not the recipe's instance. So their context has the entry d : Cocart(f\*p). This entry is not allowed in (P): a fibration type in a context is about a variable. It concerns the base-change certificate, commas, limits, composites, full sub-objects, Π_K, and part 8.2 (base change) of the closure of `dist`. The sentence in `kernel-without-marks-rules.md` §3.1 that every use has the allowed form overlooks them.

**Restated.** Let r_D : R(D) → S(D) be the constructed fibration on data D, for example f\*p at D = (T, p, e : Cocart(p), f). The template has the context

```
D,   S : ⋆,   m : S ≡ S(D),   Q : ⋆,   q : Q → S,   k : Q ≡ R(D),   n : |m| ∘ q ≡ r_D ∘ |k|,
d : Cocart¹(q),   θ a family in Q,   the hypothesis C(|k| ∘ θ)
```

and concludes Dist_{q,d}(θ). Here q is a variable, so d is allowed. Cocart¹ is Cocart without (CF-wh), at every level, so d is stage-1 evidence, as in §9.3.

*Why S is a variable too (D1 of the check).* The member is at the hom level, where the map is q_h : Hom_Q(x, y) → Hom_S(q x, q y). The construction at the hom data D′ ends in S(D′), which is Hom_{S(D)}(r_D |k| x, r_D |k| y). The two are joined by m and n, but they are not the same term. With the target fixed as S(D), the member would not be an instance of the template.

- *Component.* Move θ to R(D) along k, and q to r_D along (k, m, n), with (ind). Then use (ind) once more for the map: b := r_D, Q(b) := Cocart¹(b), with the motive Inv(the comparison that the structure on b gives at |k| ∘ θ_w). The premise is needed at one choice of the structure on r_D. Take the constructed element, for which the recipe shows it from C(θ_w). It belongs to an earlier stage, so it is complete. The conclusion holds at every choice, so at d. `former-certificates.md` §9.1 is not cited, since it is the reason why this use of (ind) is sound.
- *Naturality.* Wanted: Dist_{π_h(d)}(N_θ), for the hom map q_h. |k| acts on homs, and with the limit comparison κ of the recipe this gives k_h : Hom_Q ≡ R′(D′), with R′ the construction of the dual template. m_h : Hom_S(q x, q y) ≡ S(D′) is the action of m followed by composition with the components of n, and n_h comes from n in the same way. So the member is the instance of the dual template at (D′, Hom_S, m_h, Hom_Q, q_h, k_h, n_h, π_h(d), N_θ). All of these are terms free of 𝒞: κ compares two limits and mentions no fibration structure, and D′ has the evidence of D only through projections of variables.
- *The hypothesis for the member.* C at the hom level is about |k_h| ∘ N_θ, which is ≡ to the naturality cell of |k| ∘ θ. So it is got from the hypothesis by inst or a projection and one use of (ind).

The converse template, from Dist_{q,d}(θ) to C(|k| ∘ θ), has the same context and the same members. The use at the constructed fibration itself is S := S(D), Q := R(D), with m and k := refl, followed by (ind) along |refl| ≡ 1, outside the certificate.

**The rows of the table in §9.3.**
- *Base change, commas, products over a base, composites, Π_K:* as above.
- *Groupoidal base, E and X `grpd_1`, p invertible:* the constructed fibration is the variable p itself, so d is allowed and nothing changes.
- *Full(E; e. Π):* its homs are those of E, so there is no dual instance. The member is the hypothesis: inst gives Dist at the hom map of E, and one use of (ind) moves it to Hom_Q ≡ Hom_E.

**The clause (CF-wh), a later stage.** Let χ, χ′ be distinguished in the homs of R(D). The converse template gives C for each, (CF-wh) of the data gives C for the whiskered family, and the forward template gives Dist. The substitution is Q := Hom_{R(D)} with k := κ. Both templates are of an earlier stage.

**What gets simpler.** In §9.3 the member is κ · inst, an instance moved along the limit comparison. Here the comparison is part of the substitution, so the member is a plain instance.

*A possible further simplification, not worked out:* state the stage-1 templates in the same way, with conclusion Cocart(q) in place of Cocart(r_D). Then no certificate moves a member, and that clause of (fib) could go. The cell clauses would have to be moved along k by (ind). Their types contain [⟦D¹⟧, Q]^♮, which is allowed since the condition on labelled diagrams in motives was dropped.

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
- *Point 3, the later stage.* Its `dist` template has the context p, e : Cocart(p), and the same for p′, with p and p′ variables. So the sheet's condition holds, and §3 is not needed. At (CF-wh) and on homs, terms are substituted for these variables.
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
| 1′, Lemma GM | "Monic" is an element of Inv for the diagonal. E1 is `former-certificates.md` §7.1, whose p is a variable |
| 2, full faithfulness | "Reflects invertibility": lift the inverse and the two cells of N 3.4 along i₁, then use `data`. For pseudo arrows the reflection gives Inv(□) at the evaluations, which is the gap condition in (P). (MIX-intro) is not needed |
| 3, the interval | The predicate of FULL is Inv(c(b)), with c(b) the map (1). It is a list of the allowed kind (N §1.2). The mark at a point is pr, joined along E. V of formula (4) is a limit, so FULL is used only for formula (1) |
| 4, a fully faithful `cocart` map | The present Step 4: Core(T), Lemma GM, and the `dist` template of `primitive-rules.md` §2, applied to an instance of 7.1. No (GLB) and no (G-abs) |
| 5, (SEG) | The structure for m : M → A is an element of Cocart(m), by a certificate with one template. Its lift data come from (5). Its clause h is an instance of `former-certificates.md` §7.2 (a map with an element of Inv is `cocart` and `cart`), an earlier certificate. Its clause w is an instance of the `dist` part of 7.2: over an invertible map every family is distinguished, for any evidence. The certificate for Cart alone does not give w, since its own whiskering clause is about the homs of the hom maps of m, one level up. The note takes h and w by (S-conj) from the identity (E3), which works too |
| 6, any W | p_E gets its element in the same way. (tr-map) reads an element of DistPres(i), which E5 gives. The end is `data` |

*Checked against the conditions of the sheet.* The only fibration types in contexts are those of the templates of 7.1, 7.2 and §2 of `primitive-rules.md`, about variables. For the guard of (fib): the elements i₁ and e are parameters of finite terms, and no template instance occurs in a cell clause.

**(INV-pt).** The hypothesis α `ps` becomes an element of Inv(□_α), with □_α = ev_W ⊗ α. Step 3 of `collage-rule.md` §5, Proposition 3 needs the interchanger a ⊗ α for one 1-cell a : a₀ ⇒ a₁ of 𝒦(Q, W). That is □_α cut along the transpose Q → [⟦D¹⟧, W] of a, up to ≡, so N 3.8 gives its element. (PS-fac), that is N Prop. 4.1, is not needed. The rest is unchanged. For the corollary, □_{ι ; α} is a cut of □_α along [⟦D¹⟧, F] → [⟦D¹⟧, L].

## 6. Changes to `derived-rules.toml`

*(a′) is changed in PR 2757, together with the clause in the sheet. The other rows are done.*

| Entry | Change |
|---|---|
| (a′) | "CEN" becomes the transport between gaps, which uses (ind) and the identities at every gap, by §2 |
| (EI) | uses (ind) only |
| (INV-pt) | "pseudo cells" becomes (S-conj), by §5. "pseudo cells" then has no user |
| `cut` | (S-conj) and (BREP-β), not (×-out) |
| the entries of §3 | add (ind) |

## 7. The check

`reviews/derived-rules-without-marks-check-2026-12-23.md` read §§2–5 and answers the three points that I had listed as the hardest: k_h, m_h and n_h are complete terms (§3), no argument was found that uses (CEN) at two labelled entries in different gaps (§2), and 7.2 gives the clause w through its `dist` part (§5). The repairs were written in afterwards and have not been read again.
