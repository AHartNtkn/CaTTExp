# What (G-abs) is still needed for

*2026-12-23, ledger E28. Thread "Check the strict inner interchange proof". Argument level. It starts from the researchers' note `conjectures/answered/g-abs-and-proof-relevant-schemes.md` (the Note). The Note is checked: §§2–5 in `reviews/g-abs-germ-separation-check-2026-12-23.md`, §7 in `reviews/g-abs-section-7-check-2026-12-23.md`. **All sections are checked:** §§2–4 in `reviews/g-abs-uses-check-2026-12-23.md` (N1–N4 applied), §6 in `reviews/g-abs-uses-s6-check-2026-12-23.md`, §§5 and 7 in `reviews/g-abs-uses-s5-s7-check-2026-12-23.md` (P1–P3, W1 and W2 applied). Unchecked are §9 and the paragraph on ℕ in §3.1.*

> **The fibration types are leaving the kernel (2026-12-23).** §§2, 3.1, 5 and 7 rest on them. What still holds is in `without-fibration-types.md`. The replacement of (G-abs) by (wh), §9, still stands.

## 0. Outcome

1. The Note's separation does not apply to the present kernel. Its counterexample needs two user-declared schemes, and the kernel no longer has any.
2. (G-abs) does not follow from the other rules, even with (INV-grpd) added, if a term at a generic point is read as a family over the points of G (§6, a model). Whether it is *admissible*, that is, whether every term t(g) that the kernel can write comes from a map, is a different question and is open.
3. No derivation listed here needs (G-abs) for data. Each use either concerns a monic map, where the Note's Lemma replaces it, or concludes only that a map or a cell is `inv`.
4. So for these derivations, (G-abs) can be replaced by one mark rule, (INV-grpd) of §3. This would remove a binding former and a row of the lifting rule.
5. The form of (INV-grpd) for cells is derivable, and with it (GLB) without (G-abs) (§5). What is left is the form for maps. (W) in §7 is its case for groupoids. (W) is known to give the form for maps only when the target has a height bound (§7), and that is all the remaining use needs (§3.1).

6. The researchers' second note, `conjectures/answered/g-abs-fixed-marks.md`, removes more uses. So **the only use left is (T-hom-pt)**, and (W) is enough for it (§3.1). Its §8 is checked (`reviews/g-abs-fixed-marks-s8-check-2026-12-23.md`), and so are its §§2–5 (`reviews/g-abs-fixed-marks-s2-5-check-2026-12-23.md`). The inner gaps at k ≥ 2 were a second use. It is removed in `inner-gap-without-globes.md` §4.1 (checked, `reviews/inner-gap-4-1-check-2026-12-23.md`).

## 1. The separation and the present kernel

The Note's context is G `grpd_1` with a : ⊤ → G marked P, where P(a) says "every u : ⊤ → G carries Q", and Q(v) is "there is a w parallel to v", with w free data. The projection t(g) := π_w(inst(e, g)) is then a term at a generic point g that comes from a hypothesis and not from a map.

- Schemes left the kernel in S97. The marks are `inv`, `ps`, `cocart`, `cart`, `dist`, `dist-pres`, `cc`. All are properties: their data are determined up to contractible choice.
- So no hypothesis of the kernel is a free choice at each point. The universal clauses of `dist`, `dist-pres` and `cc` conclude marks, not data.
- The Note agrees (its §6): "the fragment with only property hypotheses" remains open.

So the Note is a result about the extension `declared-marks-extension.md`. There, a proof that eliminates (G-abs) is impossible, given the assumptions of its §2.

*Without marks* (t ≡ u in place of `inv`): the same answer. Hypotheses are objects, cells and identifications a ≡ b between given cells. None of them is a function of a point variable. So the counterexample cannot be written, and the question is open there too.

## 2. The Note's Lemma

> **Lemma (monic maps to a groupoid).** Let m : M → U be monic, U `grpd_1`, and suppose that a generic point of U lifts through m. Then m is `inv`.

I read the proof and found no gap. It is Step 4 of `eq-pt-derivation.md` with A := U. U ⊗ I is a product, by the source clause, so the arrow γ is a product family and Step 1 there applies without (GLB). m is `cocart`, since the base is a groupoid. M ×_U M → M is `inv`, since m is monic, so descent applies. It uses neither (G-abs), nor (GLB), nor FULL, nor (EQ-pt).

*Consequence.* A map k : U → W from a groupoid lifts through a monic J → W as soon as its value at a generic point of U does. Pull J back along k.

## 3. The uses

**(INV-grpd)** denotes this statement:

```
G with its grpd_1 datum,   p : A → B over G,   A, B, p not mentioning g
Γ, g : ⊤ → G ⊢ p_g : A_g → B_g  inv
⟹  Γ ⊢ p  inv        (by evidence)
```

It follows from (G-abs) (`truncation-from-homs.md`, Proposition Q), so it is sound. It also gives the form for cells: *if V → G and a cell α : f ⇒ g between maps V → Z is `inv` on V_g for a generic g, then α is `inv`.* Proof: let p : V ×_{[I, Z]} Z → V be the pullback of the constant arrows Z → [I, Z] along α. p is monic, and α is `inv` iff p has a section (`collage-rule.md` §5, Proposition 3, steps 1–2, which hold for lax α too). At g, p_g is monic with a section, so it is `inv`.

| Use | What it needs | After the change |
|---|---|---|
| (EQ-pt), Step 2: lifts of U → W | a monic map | the Lemma |
| (EQ-pt), Step 6: k on the groupoid A₀ | a monic map | the Lemma |
| spec §3.3, "one point variable suffices" | a monic map, by full faithfulness | the Lemma |
| Lemma A1 and A(1) of `inner-gap-without-globes.md`: (CORE-tail) at an inner gap | C → [⟦D¹⟧, C] is monic, and [⟦D¹⟧, C] is a groupoid | the Lemma |
| `k-test-closure.md`, "Encoding": U → Λ lifts to K = core_m | K → Λ is monic | the Lemma |
| `k-test-closure.md` (K1); `k-core-closure.md` (K1) | a test by `inv` over a groupoid | (INV-grpd), cell form. Both are superseded by T1 of `k-core-theorem.md` |
| (Det), (Det°) of `k-core-theorem.md` §1, and through them T1 and the inner gaps at k ≥ 2 | a map over Core(S) has an inverse | (INV-grpd) |
| T2 of `k-core-theorem.md` | the same, over a groupoid B | (INV-grpd) |
| T2, second sentence: a map W → H_b that passes H_m lifts to K | a monic map over B, with W no groupoid | (INV-grpd) |
| (T-hom-pt), `rule-replacements.md` Part B, and so (O-pd) | r : E_G → … is an equivalence over G | (INV-grpd), at r directly |
| (GLB) on the left, `primitive-rules.md` §2, Step 3 | N_θ is `inv` over Core(T) | (INV-grpd), cell form |
| `primitive-rules.md` §5: a family c(x), given at points, over Core(L) | **data** | not covered. It is needed only if FULL is to be derived, not while FULL is a rule |

(EQ-pt) needs neither (G-abs) nor (GLB) nor (INV-grpd). Its Step 4 is now done with the Lemma (`reviews/g-abs-section-7-check-2026-12-23.md` §2.1, read by me and correct). So (INV-grpd) is needed only for the general form of (GLB), and for the maps in the table that are not monic.

**Lemma A1 without (G-abs), and why this is no circle.** Step 2 of its proof (`reviews/components-test-check-2026-12-23.md` §3) asks for a section of v : D_{j−1}C → G, G := D_jC. v is monic (`collage-rule.md` §5, Proposition 3, step 2), G is a groupoid, and a generic point lifts. So the Lemma makes v `inv`. The Lemma uses the source clause, and the source clause uses Lemma A1, but only when the groupoid is in the right block. In the Lemma, U is in the left block of U ⊗ I. There the cells of U are in the last gap, where use_1 is known before. `derived-rules.toml` has the two halves as separate entries. The Lemma also needs (CONN). So Lemma A1 now comes after (CONN), and (CONN) may not be derived by `connection-marks.md`, whose case Y = U′ uses the source clause in the right block. This is a second reason to keep (CONN).

### 3.1 What is left after the researchers' second note

References "R §n" are to `conjectures/answered/g-abs-fixed-marks.md`.

| Use in the table above | Replaced by | Rests on |
|---|---|---|
| (EQ-pt); spec §3.3; Lemma A1 and A(1); the "Encoding" step | Lemma GM | checked |
| (K1); T2, first sentence; T1 | the test of cells, Corollary 2 of §5, with D⁺ and D⁻ | checked |
| T2, second sentence (monic maps over B) | T_m commutes with change of groupoid base, R §2 | checked |
| (Det), (Det°) in the k-cores | Lemmas D⁺ and D⁻, with one hom object computed over the whole of Core², R §§3–5 | checked |
| (Det), (Det°) in the inner gaps at k ≥ 2 | the same idea, `inner-gap-without-globes.md` §4.1 | checked |
| (GLB) on the left | Corollary 3 of §5 | checked |
| **(T-hom-pt)**, and through it (O-pd), (T-hom⁻), T-graph, T-loc | **(W)**, by R §8 | checked, given R §2 |
| `primitive-rules.md` §5, data c(x) | not needed while FULL is a rule | |

So:
- (G-abs) can be replaced by (W), which is smaller than (INV-grpd): it speaks of groupoids only.
- (INV-grpd) for a target with no height bound has no use left.
- (W) is needed only for statements about `trunc`. The cores, the marks and descent do not need it.
- Pasting objects may not need it either. `truncation-of-initial-models.md` has an argued proof of (O-pd) without (T-hom-pt).

*What (T-hom-pt) needs exactly* (checked, `reviews/pointwise-equivalences-known-facts-check-2026-12-23.md`). For a groupoid X it is the statement **(T)**: if the paths between generic points of X are (n−1)-truncated, then X is n-truncated. (W) implies (T). Conversely (T) implies (W) when B is truncated: by induction on the truncation level of B the paths of P are truncated, so P is by (T), and then use the truncated case of §7. Whether (T) is weaker than (W) in general is open.

R §6 and R §7 (sections when the arrow comparison is fully faithful, and maps over G with complemented diagonal) are results beyond these uses. They replace none of the rows. Both are checked (`reviews/g-abs-fixed-marks-s6-s7-check-2026-12-23.md`, F1–F4).

*F4 there: ℕ has a complemented diagonal* [unchecked]. Put A := 1 ⊔ ℕ ⊔ ℕ and let e : ℕ × A → ℕ² send (n, ∗) to (n, n), (n, l k) to (n, n+1+k) and (n, r k) to (n+1+k, n). ℕ × A is the initial object with a map from A and an endomorphism, by recursion with parameters, and e commutes with this structure, ℕ² having A → ℕ² and s × s. By recursion on both variables there is d : ℕ² → ℕ × A with d(0, 0) = (0, ∗), d(0, m+1) = (0, l m), d(m+1, 0) = (0, r m) and d(sm, sn) = (s × 1) d(m, n). The nested recursion is legal through the residual ℕ\(–). Then d e ≡ 1 by uniqueness of maps out of ℕ × A, and e d ≡ 1 by uniqueness of the recursion on both variables. So ℕ² ≃ ℕ ⊔ (ℕ ⊔ ℕ) × ℕ, with the diagonal as the first part.

**The rule itself has not changed yet.** Its replacement by (W) waits for the form of §9.

## 4. The two options

| | (G-abs), as now | (INV-grpd) |
|---|---|---|
| Kind | a binding former: abs, β, and lifts at every level | a mark rule: one evidence head, no term former |
| Concludes | data: a section over G | a property |
| Derivations of §3 | all | all but the last row |
| What only it gives | a map G → Z from any term t(g). *Example:* if t(g) uses an initial model or a full sub-object whose definition mentions g, there is no general way to write the map without abs | nothing |
| Restriction on later rules (`kernel-soundness.md` §44.3) | a term at a generic point of G must be natural along the paths of G | none from this rule: its premise is a property, so it can be read point by point |

*Without marks* the rule reads: from data of an inverse of p_g at a generic g, conclude data of an inverse of p. No comparison with the given data is needed, because inverses are unique up to ≡.

The surface language may want the first row's example. If (G-abs) is admissible, nothing is lost. That is question (b) below.

## 5. The form for cells is derivable

> **Theorem 1.** Let p : E → X be `cocart`, V → T → G maps, and θ : f ⇒ g a family over V → T, over an identity in X. Suppose that θ restricted to V_g is `inv`, for a generic g : ⊤ → G. Then θ is `dist` over T. G need not be a groupoid.

The earlier obstacle was that a template cannot have the hypothesis "`inv` at a generic g". FULL turns this hypothesis into an object:

    F_θ := Full(G; g. θ|_{V_g} inv),      ι : F_θ → G.

*Proof.* The template has as context p, V → T → G, θ, and a section s : G → F_θ with ι s ≅ 1. Its conclusion is that θ is `dist` over T.
- *Component.* Let v be a generic point of V, over the point g of G. Then s g is a point of F_θ, so by (FULL-mark) θ restricted to V_{ι s g} is `inv`. The cell ι s ≅ 1 gives an equivalence V_{ι s g} ≃ V_g over V, since a pullback along a point is a limit with `inv` cells, and (S-conj) moves the mark along it. So θ|_{V_g} is `inv`. So θ_v is `inv`, and it is distinguished (`former-certificates.md` §8.1).
- *Naturality.* N_θ is a family over V₁ := [I, V]_T, the arrows vertical over T, with V₁ → T → G. The fibre of V₁ over g consists of arrows of V_g, since V → G factors through T. There N_θ is the naturality cell of θ|_{V_g}, so it is `inv` by (INV-fac), given that θ|_{V_g} is. This holds at a generic g, by the hypothesis s as above. So (FULL-uni) at 1_G gives a section of F_{N_θ} → G, and the member is an instance of the dual template. Its base is T₁, the pairs over T, with T₁ → T → G through the source. Its context has F_{N_θ} only as the type of the parameter s′, and no corecursive instance is used in the evidence for s′.

To use the template, get s from the premise by (FULL-uni) at 1_G. ∎

> **Corollary 2 (cells over a groupoid).** Let G be `grpd_1`, V → G, and α : f ⇒ g a cell between maps V → Z that is `inv` on V_g for a generic g. Then α is `inv`.

*Proof.* Read α for the fibration V × Z → V, as in `primitive-rules.md` §2. Its components are `inv`. Its naturality cell N_α is a family over [I, V], with T := (V × Z) × (V × Z) and T → G through the source in V. The fibre over g consists of the arrows of V with source in V_g. Since G is a groupoid, [I, V] ≃ [I, V]_G over G, so this fibre is [I, V_g] and N_α is `inv` on it. By Theorem 1, N_α is `dist`. So α is `dist`, and (tr-cc) makes it `inv`. ∎

> **Corollary 3 ((GLB) on the left without (G-abs)).** The claim of `primitive-rules.md` §2 holds with Theorem 1 in place of its Step 3: take G := T. The fibre of [I, W] over a pair of points (x, y) is Hom_W(x, y), and N_θ is `inv` on it by the second premise.

So with (CONN) kept, (GLB) goes without (G-abs) and without (INV-grpd).

*Used:* FULL at `inv` tests, (FIB-coind), (tr-lift), (tr-cc), (INV-fac), (CONN) for the certificate of Z → ⊤. *Not used:* (G-abs), (EQ-pt), (GLB).

*Check hardest:* that the body g ↦ θ|_{V_g} is a legal body of FULL, with a domain that depends on g (formula (1) of `eq-pt-derivation.md` is of this kind); that F_{N_θ} may occur in the substitution of a member; and the fibre of V₁ over g in Corollary 2.

## 6. A model where (G-abs) fails and the other rules hold

*The model.* Let 𝒳 be the ∞-topos of parametrized spectra: its objects are pairs (S, E) of a space S and a family E of spectra over S. That this is an ∞-topos is known, as the case n = 1 of n-excisive functors (Anel–Biedermann–Finster–Joyal, arXiv:1703.09632). Take ω-categories in 𝒳, with constant shapes, and read a point variable x : ⊤ → L as ranging over the space of global points of L, as in `primitive-rules.md` §4.

*Facts.*
- ⊤ = (pt, 0), and the space of points of (S, E) is S.
- A monic map into (S, E) is the restriction of (S, E) to a union of components of S. So monic maps are detected at points.
- A map over (S, E) is invertible iff its base change along every point ⊤ → (S, E) is. On fibres this is the statement that a map of spectra over E is invertible iff it is on the fibres of the maps to E.

*(G-abs) fails.* Let G := (pt, Hℤ) and let P := (pt, Hℤ) → G be multiplication by 2. Both are groupoids. G has one point, and P has one point over it, so there is a term t(g). But 2 has no section, so there is no map G → P over G.

*The other rules.*
- BREP, DESC, (FIB-tr) and chapter 8 are statements about all objects. They hold in the ω-categories of any ∞-topos, to the extent assumed in `primitive-rules.md` §4.
- FULL holds: a set of points closed under paths is a union of components of S, and it gives a sub-object. A map factors through it iff it does so on points.
- (tr-lift) at every χ holds, with `dist` tested at points: the locus where a family of arrows is `inv` is monic, so it is everything if it contains every point.
- (INV-grpd), and with it (W) below, holds by the third fact.

So no proof can derive (G-abs) from these rules uniformly in the term t. This settles the open question at the end of `primitive-rules.md` §4: (tr-lift) at every χ, and even (INV-grpd), do not give (G-abs). It agrees with the result there, because the only truncated objects of 𝒳 are spaces, and G here is not truncated. It also agrees with Proposition 2 of `reviews/g-abs-germ-separation-check-2026-12-23.md` (families of sets), which I read and found correct: the diagonal of P → G is not monic here.

*How sharp it is.* In models of this kind (G-abs) holds for every P → G with n-truncated fibres, for a numeral n and any groupoid G (`reviews/g-abs-uses-s6-check-2026-12-23.md` §2, checked). So a truncation hypothesis belongs on the fibres and not on G.

*What it does not show.* The term t(g) in this example is a value of the model. No closed context of the kernel is shown to produce such a t. So admissibility stays open.

## 7. The form for maps

> **(W)** Let f : P → B be a map of groupoids, and let P_b → ⊤ be `inv` for a generic point b of B. Then f is `inv`.

(W) is the case A := P, B = G of (INV-grpd). It is Whitehead's theorem read at points.

- *Truncated f* (checked, `reviews/g-abs-families-of-sets-check-2026-12-23.md`). If f is n-truncated for a numeral n, then f is `inv`, by induction on n: the diagonal of f is (n−1)-truncated and is `inv` at points, so f is monic, and Lemma GM applies.
- *Monic p over G, with B `grpd_k` for a numeral k.* Here (W) is not needed. The induction hypothesis keeps the form "over a groupoid, and `inv` on the fibre at a generic point". Without that it is false for k ≥ 2, since Core(B) → B is monic and lifts points. At k = 1 this is Lemma GM. For the step, argue as in the next item: every map met there is monic.
- *In general* there is no derivation, and none of (INV-grpd) from (W) when the target has no height bound (`reviews/g-abs-uses-s5-s7-check-2026-12-23.md` W1 lists three routes that fail). Full faithfulness of p is the same statement one level up, without end. The object of inverses of p over G would be monic over G, and Lemma GM would then finish. But it is a dependent product along B → G, and the kernel has no such former.
- *No countermodel among ∞-topos models read by global points.* Suppose monic maps in 𝒳 are detected at global points, as (tr-lift) at every χ requires (`primitive-rules.md` §4, step 1). Let D := ΔΓB, with its counit D → B. Its image is monic over B and contains every global point, so it is B. So D → B is an effective epimorphism, and pullback along it is conservative. Over D, which is a colimit of points, f is `inv` because its fibres at points are. So f is `inv`. The same argument gives (INV-grpd). A countermodel has to be of another kind.
- *One may assume that P is a loop object* (checked, `reviews/pointwise-equivalences-known-facts-check-2026-12-23.md`). Fix a numeral n. If (W) holds for every P that is an n-fold loop object over B, then it holds in general. First, (W) for maps with a section is enough: P ×_B P → P has the diagonal as a section and contractible fibres at points, so it is `inv`, f is monic, and Lemma GM applies. Second, let f have a section s. Then B ×_P B → B is the loop object of P at s, with contractible fibres at points. If it is `inv`, then s is monic. A generic point p of P lifts through s, since the fibre over f p is contractible. So s is `inv` by Lemma GM, and f is too. Repeat n times.
- *Targets of finite height.* (W) implies (INV-grpd) when B is `grpd_d` for a numeral d (`conjectures/answered/g-abs-fixed-marks.md` §8, checked). The proof is by induction on d, through homs over Core(A)², with D⁺, D⁻ and (EQ-pt).
- *What is derivable.* The image of f, an initial model, is monic over B and lifts points, so it is B by Lemma GM. The same holds for each iterated diagonal. So f is ∞-connected. That is not enough by itself.
- *Outbox.* The general question is written up in `archive/conjectures/retired/pointwise-equivalences-over-a-groupoid.md`.

**What still needs the form for maps:** (Det) and (Det°) where the map is not a pullback of a constant-arrow map, so full faithfulness from homs in `k-core-theorem.md`, and the second sentence of T2, which has monic maps; and (T-hom-pt), where the maps are not monic. T1, (K1) and the first sentence of T2 are tests of cells, so Corollary 2 serves them.

*Without marks:* the same. The hypothesis F_θ is the full sub-object on the points g with Inv(θ|_{V_g}).

**Admissibility of (G-abs) meets the same obstacle** (a remark from the same review, not a proof). Argue by recursion on the term t(g): each former applied at g should be the fibre of a former over G. FULL is no obstacle, since Full(L_g; x. c(g, x)) is the fibre of Full(L; y. c(r y, y)) for r : L → G. The internal hom is the first obstacle. The total object of g ↦ [A_g, B_g] is a dependent product along A → G, which is the former that (W) lacks. So a proof has to show that such products can be added conservatively, or avoid them.

**Admissible or derivable: which one do we need?** For (INV-grpd), admissibility means: if Γ, g ⊢ p_g `inv` is derivable, then so is Γ ⊢ p `inv`.
- *It would be enough for every use in §3.* A context never holds a hypothesis about a bound g: it declares objects, cells and marks of given cells. In each use the premise is a derivation in Γ, g, produced in the course of the proof or handed over by a rule premise such as that of (T-hom-pt). So each use is an instance of the admissible form. An admissible rule adds no theorem in any context.
- *What it costs.* A lemma such as (T-hom-pt) would then be a statement about derivations. Its witness is computed from the derivation of its premise and not by one term with that evidence plugged in. So it could not be checked once and used as an opaque definition: it would be rebuilt at every use. The assistant is meant to check large definitions once and use them by name. **So admissibility alone is no reason to drop the rule.** If (W) turns out admissible and not derivable, record that it adds no theorems, with this cost beside it.
- *What it does not cover.* The extension with declared marks (`declared-marks-extension.md`), where a hypothesis can speak about all points g. There the rule would be needed.
- *Status.* Not proved. Replaying a derivation over G at the diagonal point turns p_g into p. Limits, FULL and residuals X\A_g with X constant replay directly. Two steps do not: internal homs [A_g, B_g] with a source that depends on g, and recursion out of an initial model with parameters that depend on g, which the kernel obtains by currying into such a hom.

## 8. Open items

| Item | Owner |
|---|---|
| (a) (W): derivation or countermodel | this thread, and `archive/conjectures/retired/pointwise-equivalences-over-a-groupoid.md` |
| (b) Are (INV-grpd) and (G-abs) admissible in the present kernel? The first would be enough (§7) | **answered yes for visible terms**, conditional on a reading of §2 of `reviews/universe-families-over-a-groupoid-reading-2026-12-27.md` (ledger S140) |
| (g) The form of the rule in CaTT style, §9 | agreed with "Rebuild invertible cells in CaTT style". An independent reading is requested from the coordinator |
| (f) Is (T) of §3.1 weaker than (W), or derivable? | this thread, and question 3 of the outbox prompt |
| (d) The spec change, (G-abs) to (W) in the form of §9, together with the new §4 of the sheet ("Rebuild invertible cells in CaTT style"). The list of edits is in §9. The derivations in the spec no longer cite (G-abs), except (T-hom-pt). The places: spec §6.9 "(for Lemma A1 at inner gaps)", §6.10, the sheet's G-abs rows and its (LIFT-inv) instance | this thread |

## 9. The form of (W) as a CaTT operation

(W) as stated has a premise in a longer context, Γ, b : ⊤ → B. A CaTT operation has an arity, which is a context, and a type over it, and no premise that binds a variable. (W) has such a form, because FULL already turns the premise into an object.

*Checked* (`reviews/g-abs-uses-s9-wh-check-2026-12-23.md`). *P1:* the datum of F_f comes from (GRPD-intro), since ι reflects invertible cells. *P2:* whc_f and whd_f below are together the telescope Inv(π), and nothing more is identified. *P3:* the premise at a generic point has not left the kernel. It is in (FULL-uni). *Adopted form:* P need not be a groupoid, so the arity below drops the datum of P, and (W) is read with P arbitrary too.

For a map f : P → B of groupoids let

    F_f := Full(B; b. Inv(P_b → ⊤)),      ι : F_f → B.

```
(wh)   arity:   B, P : ⋆,  the grpd_1 data of B and P,  f : P → B
       type:    wh_f : Inv(P ×_B F_f → F_f)
```
In words: over the part of B where the fibres are contractible, f is invertible. `wh` is one operation symbol. It binds nothing, and it needs no judgment about a generic point.

> **Proposition.** Given FULL, limits and (S-conj), (wh) and (W) prove the same.

*Proof.*
- *(W) gives (wh).* F_f is a groupoid: it is full in B, so an arrow of F_f is an arrow of B between points of F_f, which is `inv`, and its inverse lifts by (FULL-lift). P ×_B F_f is a limit of groupoids. At a generic point q of F_f the fibre of the projection is P_{ι q}, and it is contractible by (FULL-pr). So (W) applies.
- *(wh) gives (W).* Let P_b → ⊤ be invertible for a generic b. Then (FULL-uni) at 1_B gives s : B → F_f with ι s ≡ 1. Pull the equivalence P ×_B F_f → F_f back along s. The result is P ×_B B → B, along ι s ≡ 1, so it is f up to ≡. ∎

*Another reading.* (FULL-pr) says that a **point** q of F_f gives an element of Inv(P_{ι q} → ⊤). (wh) says the same for a map q : U → F_f from any **groupoid** U: it gives an element of Inv(U ×_B P → U). So (wh) extends the projection of FULL from points to groupoids of points, at bodies of this kind.

*The other rules of §4 in the same way.* The same step applies to (INV-grpd) for maps: take F_p := Full(G; g. Inv(p_g)) and conclude Inv(p restricted to F_p). For (G-abs) it does not apply, since the premise there is data and not a property, and FULL takes properties only. So replacing (G-abs) by (wh) also removes a binding former.

*Agreed form* (with "Rebuild invertible cells in CaTT style", 2026-12-23). Inv(t) stays the telescope (c : a ≡ b, d : |c| ≡ t). So (wh) is two operation symbols with the same arity Γ_wh = (B, P : ⋆, their grpd_1 data, f : P → B). With π : P ×_B F_f → F_f the projection:

```
whc_f : P ×_B F_f ≡ F_f
whd_f : |whc_f| ≡ π
```

There is no computation rule. The maps of (A1), (C1′) and (CONN) take the same form in that rebuild.

*The spec change, to be made together with the new §4 of the sheet:*
1. Sheet §1: delete abs(G, q, r; g. t : A) and β_t from the terms. Sheet §6: delete the block G-abs and its row in the table of (LIFT), and add the two symbols, after FULL. Sheet §10: its row in the table of what is implemented.
2. Spec ch. 0 §0.2 and ch. 1 (Binders, the table of displayed premises, the list of extensions, the count of binding formers): four binding formers in place of five.
3. Ch. 3 (Lifts) and ch. 7 §7.1 (Rows): delete (G-abs).
4. Ch. 6 §6.10: replace by (wh), with (W) as the derived rule, the proposition above, and soundness. The reading of terms at a point of a groupoid (`kernel-soundness.md` §44.3) was there to justify (G-abs). (wh) concludes a property and does not need it, but whether a later rule still should obey it is to be said there.
5. Ch. 9 §9.1 and the sheet's line on (T-hom-pt): (W) in place of (G-abs). `rule-replacements.md` B.3 step 1: the reduction of `reviews/g-abs-fixed-marks-s8-check-2026-12-23.md`.
6. `kernel-soundness.md`: a row for (wh) in place of row 51 ("Prove the whole kernel sound"). `derived-rules.toml` and `rule-conditions.toml`. `rocq/Kernel/GAbs*.v` stays as a record and is not ported.

*What is open.* Whether (wh) is derivable is the same question as for (W). The form as an operation does not decide it. The coherence rule planned for ≡-cells is not expected to give it: that rule contracts a finite context along variables, and a contractible fibre at a generic point is a statement about all points of B. This is a reason to expect independence, and not a proof.
