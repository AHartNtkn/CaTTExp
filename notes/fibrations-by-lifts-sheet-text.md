# Fib(X) by lifts: every use of ρ, min, i, a or u, and the text that replaces it

*2026-12-23, "Settle the kernel mark judgment", at the coordinator's request. This is for "Make the kernel uniform in CaTT style", so that the change to the sheet is one edit once `fibrations-by-lifts.md` has been read. Argument level, **unread**. Composites follow the sheet: g ∘ f, and x ▹ y is y whiskered by x, so ℓ ▹ p means p after ℓ, and t ◃ ℓ means ℓ precomposed with t.*

## 0. Summary

**Mechanical changes.** The sheet's uses of the old data are mechanical, except one: (DJ-cocart_L), the free fibration, needs the square S₁ (`fibrations-by-lifts.md` §4). S₁ is given by (lift) at a 1-cell of structures (`cells-of-structures.md` §5). So that repair goes on the sheet first, or in the same edit, and the other thread's order is right.

**Proofs that need more than a word change.**
- **Proposition B**, part 1. Its line "Inv(α_P · ρ_P) holds on P" has no direct translation. j is Inv of a map of objects over T P × P, and its W-points over P are not glued from those of the pieces. This is used by (DESC-maps) at both types. A proof is proposed in §3, unread.
- **The unit a, t and associativity.** They were entries or used i. They become consequences of j by the Yoneda argument (§2). These are short, and also unread.

Everything else in the descent notes uses only α, the transport, its lift and maps of fibrations. Those keep their statements.

## 1. Sheet `spec/kernel-summary.md`

**§7, first paragraph.**
- *Old:* "For p : E → X, the lax comma is T E := E ×_X [⟦D¹⟧, X], with cod : T E → X, η : E → T E (identities), and ρ : 1 ⇒ η ∘ α, the image under Tα of the connection square, corrected by a. These are limit terms (§6). **Fib(X)** is notation for the context"
- *New:* "For p : E → X, the lax comma is T E := E ×_X [⟦D¹⟧, X], with pr : T E → E, cod : T E → X and uni : p ∘ pr → cod, the cell of the cotensor. These are limit terms (§6). **Fib(X)** is notation for the context"

**§7, the box.** *New:*
```
E : ⋆,  p : E → X,  α : T E → E,  o : p ∘ α ≡ cod,
ℓ : pr → α,                    the lift, a lax cell between maps T E → E
c : |o| · (p ▹ ℓ) ≡ uni,       the lift of f lies over f
j : Inv(P)
```
with the two last structures over T E × E, and the parameter W on the left:
```
L  :=  ∀(W ; t : W → T E,  e : W → E,  v : α ∘ t → e)
Q  :=  ∀(W ; t : W → T E,  e : W → E,  a : pr ∘ t → e,  k : cod ∘ t → p ∘ e,  r : p ▹ a ≡ k · (t ◃ uni))
P  :   v  ↦  ( v · (t ◃ ℓ),   (p ▹ v) · |t ◃ o|⁻¹,   the cell from c )
```

**§7, the paragraph after the box.**
- *Old:* "with β : cod ∘ η ≡ p the cell of the cotensor. … an element of Inv of the canonical comparison α′ ∘ T_b h ⇒ h ∘ α."
- *New:* "j says that to give an arrow out of α(e, f) is to give an arrow out of e with a factorisation of its image through f: ℓ is a lift of uni. Fib(X) is a property of (E, p): any two elements are joined (`notes/fibrations-by-lifts.md` §2). A **map of fibrations** F → F′ over b : X → X′ is h : E → E′, s : p′ ∘ h ≡ b ∘ p, and Inv(c_h), where c_h : α′ ∘ T_b h → h ∘ α is the cell that j′ gives from the point (h ▹ ℓ, k, r) of Q′ at t := T_b h and e := h ∘ α. k and r come from o, s and c. Equivalently, h ▹ ℓ is a lift."
- Keep "Nothing in this paragraph is a rule. …", with the reference changed to `notes/fibrations-by-lifts.md` §§4, 6.

**§7, Tests.** *New:* "*Tests* (`notes/fibrations-by-lifts.md` §3).
(a) 1_X is a fibration, also with directed 2-cells: α := cod and ℓ := uni. Its naturality cells are the fillers of lax squares, which may be directed.
(b) The non-invertible endo-transformation over ⊤ is refused at ⟦D¹⟧-points of P, though P is the identity at points. So j is Inv of a map of objects and not of each hom.
(c) A second lift over X with p = 1_X is ≡ to uni, because c has type ≡.
Forms with a unit u and Inv(u ▹ η), Inv(α ▹ u), or with u pseudo, fail (b) or (a) (`notes/fib-as-adjunction.md` §2). The form uses no connection and no square term."
- The last sentence of the old Tests ("The connection min … is a term by (lift) at an arrow (§6).") goes.

**§7, Variance.**
- *Old:* "has T E := X ↓ p, with dom in place of cod, ρ : η ∘ α ⇒ 1, and the comparison of a map of fibrations in the other direction."
- *New:* "has T E := X ↓ p, with dom in place of cod, ℓ : α → pr, L and Q with their cells reversed, and the comparison of a map of fibrations in the other direction."

**§11, Descent as operations, the map objects.**
- *Old:* "with Tm := (m, pr) : W ⊗ T E → T E′ and c_m := α′ · Tm · ρ."
- *New:* "with Tm := (m, pr) : W ⊗ T E → T E′ and c_m : α′ ∘ Tm → m ∘ (W ⊗ α), the cell that j′ gives from the point (m ▹ (W ⊗ ℓ), k, r) of Q′, as for a map of fibrations (§7)."
- The entries c′, r and the sentence "as in Fib(X)" stay.

**§11, Transport and fibrations.** Change the header sentence to: "Derived as terms from the entries of Fib(X), limits and (coh), at argument level (`notes/fibrations-by-lifts.md` §§4, 6; `notes/fibrations-by-lifts-sheet-text.md` §2; unread). (DJ-cocart_L) also uses (lift) at a 1-cell of structures (§6)." The rows:
```
(tr)            c : c₀ ⇒ c₁ : B → X,  F : Fib(X)   ⟹   tr_c := α ∘ ⟨pr_E, ĉ ∘ pr_B⟩ : c₀*E → c₁*E over B, and its lift λ_c := ⟨pr_E, ĉ ∘ pr_B⟩ ◃ ℓ
(tr-lift)       a cell u from s to T′ over h ∘ c   ⟹   v : tr_c ∘ s ⇒ T′ over h with v · λ_c ≅ u, unique at every level      (j at t := ⟨s, ĉ⟩)
(tr-cc)         two lifts of one cell are joined by an invertible cell
(base-change)   f : Y → X,  F : Fib(X)   ⟹   f*F : Fib(Y), with α_f := ⟨cod, α ∘ T_f⟩ and ℓ_f := ⟨the arrow of Y, T_f ◃ ℓ, from c⟩, and f*E → E a map of fibrations over f
(DJ-cocart_L)   q : Y → X   ⟹   cod : T Y → X is a fibration (the free one), with ℓ given by the square S₁; at q := a : ⊤ → C it is a ↓ C → C
(DJ-sec_L)      r : Fib(C),  e : ⊤ → E over a   ⟹   α_r ∘ T(e) : a ↓ C → E, a map of fibrations sending η to e
(DJ-uni_L)      every map of fibrations a ↓ C → E is joined to α_r ∘ T(h′ ∘ η) by an invertible cell
```
In (DJ-sec_L) and (DJ-uni_L), η : E → T E is the identity-arrow map, a limit term. It stays as a term and is no longer an entry of anything.

**§11, Derived again with descent.** Statements unchanged. "(tr-comp), (tr-ps)" now rest on §2 below in place of the associativity lemma from i.

**§12 or wherever (img), (cells) use `i :`.** Those are other cells, not fibration data. No change.

## 2. The short derivations from j

Fix F : Fib(X). Write y for the point (ℓ, |o|⁻¹, r_c) of Q at t := 1, e := α. By §2.1 of `fibrations-by-lifts.md`, P(v) ≡ v · y.

- **The unit a : α ∘ η ≅ 1_E.** At t := η and e := 1_E, the point (1, 1, β-cell) of Q gives, by j, a cell v : α ∘ η → 1 with v · (η ◃ ℓ) ≡ 1. Then P((η ◃ ℓ) · v) ≡ (η ◃ ℓ) · v · (η ◃ ℓ) ≡ η ◃ ℓ ≡ P(1). So (η ◃ ℓ) · v ≡ 1, since P is invertible, and v is invertible with inverse η ◃ ℓ.
- **t : p ▹ a ≡ (o ▹ η) · β.** This is the k-component of the equation P(v) ≡ (1, 1, β) above.
- **Associativity α ∘ T α ≅ α ∘ μ.** The cells (ℓ at (α(e, f), g)) · (ℓ at (e, f)) and ℓ at (e, f ; g) both make their targets represent arrows out of e over f ; g. For the first this is j applied twice, the argument of "Composites" in `fibrations-by-lifts.md` §4 with p and q both equal to F. Two representing objects are joined by the unique cell under them, by §2.2 there. This gives (tr-comp), and then (tr-ps) with the unit a.
- **Equivalences over the base are maps of fibrations** (Lemma E). An equivalence g over X carries lifts to lifts, because j is stated by limits and an equivalence preserves them.

## 3. The descent notes

| Place | Uses | Replacement |
|---|---|---|
| `descent-comparison-form.md` §2 Lemma 1 | Lemma E | as is, by §2 |
| §2 Lemma 2 | (effective), monic fibrations | as is |
| §2 Lemma 3 | Proposition B | as is, once Proposition B is reproved (below) |
| §3.2 Lemma 4 | T E₀, the free fibration; ĥ := α₁ ∘ T h | needs (DJ-cocart_L), so S₁. Otherwise as is |
| §3.2 Lemma 5 | (x, 0) ↓ S as a fibration | the comma projection: S₁ again, by `fibrations-by-lifts.md` §4. Otherwise as is |
| §3.3 | the comparison c_n; (tr-comp) | c_n is c_h of §1; (tr-comp) from §2 |
| `what-could-still-go.md` §2, the case ≡ | Cyl(m) a fibration: Proposition B along X, (effective) along I | as is, given Proposition B |
| `lost-results-still-wanted.md` §2.1 Lemma 1 | "R i ≡ 1 by the unit a. R ζ is invertible, by Inv(α · ρ)" | *New:* "R i ≡ 1 by the unit a (derived from j, `fibrations-by-lifts-sheet-text.md` §2). R ζ is the cell α(η ◃ ℓ) at u_! e, which the unit a inverts." ζ has component (ℓ_u, 1_k), so it is built from ℓ in place of ρ |
| §2.2 Proposition B, part 1 | "the unit and associativity cells are glued" (C-2: a, o, t), "Inv(α_P · ρ_P) holds on P" (C-3) | glue o, ℓ and c; Inv(P_P) needs a proof, see below |
| §2.3 Proposition B′ | "the laws hold as in Proposition B" | as Proposition B |
| `universality-new-kernel.md` lines 7 and 59 | "(E, p, α, a, Inv(α·ρ))"; "by the invertible cell α·ρ and the unit a" | "(E, p, α, o, ℓ, c, Inv(P))"; "by (tr-ps)" |
| `descent-from-algebras.md` §§1–2 | the old entries throughout | superseded. Add a line at the top that points to `fibrations-by-lifts.md` §§4, 6 and this note. The derived-rules entries for tr, tr-lift, base-change and DJ-* get new quotes from those places |
| `lost-results-triage.md` §5, tr-comp, tr-map | "from i", "j : Inv(α′ ∘ T_b h ⇒ h ∘ α)" | §2 above; "Inv(c_h)" |
| `rocq-desc-plan.md` D1, D2 | `rho`, the entries a, t, i; j : Inv(α′ · T_b h · ρ) | D1: `lax_comma` with `pr`, `cod`, `uni`; `fib_ctx` := E, p, α, o, ℓ, c, j : Inv(P), with L and Q as last structures. D2: h, s, Inv(c_h), or "h ▹ ℓ is a lift" |

**Proposition B with lifts (proposal).** Let P be the colimit of the totals E_v, along transport-preserving maps q_v, with every index cell labelled.
1. Q(P) := P ×_C [I, C] is the colimit of the Q(E_v), as before, by (universal)⁻. So α_P, o_P, ℓ_P and c_P are glued from the pieces. ℓ_P glues because each q_v preserves lifts.
2. For j_P, the lift form is used: (α_P, ℓ_P) is a lift of uni_P. L_P and Q_P are objects over T P × P. Each of them is a two-sided fibration, cartesian in t, because both precompose. So by (universal)⁻ in the variable t, each is the colimit of its restrictions to T E_v × P. It is enough that P_P is invertible over each T E_v × P.
3. Over T E_v × P, P_P is P for the map q_v. It says that q_v ▹ ℓ_v is a lift into P for maps e into all of P. For e in the image of E_v this is j_v together with q_v being a map of fibrations. For a general e : W → P, the step is again a colimit, now in e. L and Q are covariant in e. Write e as glued from W ×_P E_w over the pieces. Then the cells α t → e factor through the gluing.

Step 3 is the one that has to be checked.

**A second route, preferred (03:40Z).** It goes back to a condition on maps *out of* T P, which a colimit tests on its pieces. It needs (lift) at a 1-cell of structures (`cells-of-structures.md` §5), which (DJ-cocart_L) needs anyway.
- *ρ is a term.* With that rule, a lax square in T E with three sides given and an identity filler is a cell of structures. So ρ : 1 ⇒ η ∘ α (the old connection) is a term built from ℓ, |o| and c. Its components are ℓ at t and the square with sides cod t, 1, p ℓ and filler c. The ρ of the old sheet is the same cell. It is used here in a proof and is not an entry of Fib(X).
- *Lemma (j ⇔ Inv(α · ρ)), given o, ℓ, c **and the unit a with t**. (Corrected: without a and t it is false, `reviews/descent-proof-with-lifts-check-2026-12-23.md` §1a. So a and t are glued too.)*
  - (⇒) P(α · ρ followed by the unit a) is the point y, and so is P(1_α). By j, α · ρ ≅ 1 up to a, so it is invertible.
  - (⇐) This is the lax-idempotent argument of `cocart-as-comma-algebras.md` §2.3 (i). A point (a, k, r) of Q at (t, e) is an arrow t → η(e) of T E. It is a cell between maps W → T E, by the same rule. Send it to v := a_e · (α ▹ (a, k, r)) : α t → e. P sends v back to (a, k, r) by the naturality of ρ and by t. The other composite is v ↦ v · (α · ρ at t), up to a, and Inv(α · ρ) inverts it.
- *Proposition B.* Glue α_P, o_P, ℓ_P, c_P as in step 1. ρ_P is the term above, so on each piece T E_v it restricts to ρ_v. α_P · ρ_P is a cell between maps out of T P = colim T E_v, so it is invertible iff it is on every piece (R2 of the α-lift check, with the fillers at the gluing cells, which are ≡ here). On each piece it is α_v · ρ_v up to q_v, and that is invertible by (⇒) for E_v. So Inv(α_P · ρ_P) holds, and (⇐) gives j_P.

This route needs no colimit in e and no two-sided fibration. Its (⇐) step is the only new argument, and it is the classical one. "Extend classifiers and fibration colimits" read the old Proposition B, so it is the natural reader.

> **Step 3 is not needed** (`fib-two-forms-agree.md`, read and correct): the algebra form and the lift form agree, so the old Proposition B gives the new one.

## 4. Open

| Item | Owner |
|---|---|
| A reading of §§2–3 | requested from the coordinator, with `fibrations-by-lifts.md` |
| Proposition B with lifts: the second route of §3, its lemma (j ⇔ Inv(α · ρ)) | this thread; a reading requested |
| (lift) at cells (S₁), on the sheet before or with this change | "Make the kernel uniform in CaTT style" |
| The sheet edit of §1 | done |
| Rocq D1, D2 in this form | "Move the formalization to Rocq" |
