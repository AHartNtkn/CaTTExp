# Check of §7 of `g-abs-and-proof-relevant-schemes` : (EQ-pt) without (G-abs)

*2026-12-23, "Verify the repaired inner interchange proof", at the coordinator's request. Object: §7 of `conjectures/answered/g-abs-and-proof-relevant-schemes.md` (commit 9a6863d2). §§1–6 were not read for correctness. By hand, argument level.*

**Verdict: correct, with no circular use.** Both uses of (G-abs) in `eq-pt-derivation.md` go, and the section rule for fully faithful maps follows. One caution, D1: the notes have decided to drop (GLB) and derive it with (G-abs), which would bring (G-abs) back into (EQ-pt). §2.1 below removes this: the one step that uses (GLB) can be done with the new lemma instead, without (GLB) and without (G-abs).

## 1. The Lemma

*m : M → U monic, U with its `grpd_1` datum, and u : ⊤ → U ⊢ j(u) : ⊤ → M, m j(u) ≅ u. Then m is an equivalence.*

**Step 1, a₀ ≃ a₁ in C = (U ⊗ I) ⊔_{M ⊗ I} M.**
- *The cylinder γ is a product family.* This is mix(U | I) by the source clause of spec §8.1, which holds because U has a `grpd_1` datum. That clause comes from use_1 at level 1, (INV-fac) and (MIX-intro) with **unrestricted** parameters. So neither (GLB) nor (EQ-pt) enters. By (×-out), γ factors through U × I.
- *At a generic u it is `inv`.* γ at m j(u) is `inv`, by the collapse of M ⊗ I in C, and (S-conj) along m j(u) ≅ u moves this to u.
- *Hence γ is `inv` as a cell between maps.* This is Step 1 of `eq-pt-derivation.md` §2 with B := U and Y := C. It uses (tr-lift) over ⊤, the derived (tr-cc), and the certificates E1 for C → ⊤ and E2. I went through these again for (G-abs), (INV-pt) and (EQ-pt), and none is used. The certificates need min and max on I, so (CONN). E2 is applied to the naturality cells, which are `inv` *as families* because γ is a product family. So the step does not assume what it proves.
- This is simpler than Step 4 of the derivation. There A is arbitrary, and the product mark has to be proved with (GLB-Σ). Here the groupoid U gives it at once.

**Step 2, the family over U ⊗ I.**
- m and 1_U are `cocart` by E1 (`former-certificates.md` §7.1, base U). The certificate asks nothing of M.
- Lax DESC₀ over the one-arrow diagram 1_U, with families m at the start and 1_U at the end, and transition m : M → U over U. It preserves distinguished cells, since over a groupoidal base those are the `inv` ones. So Q → U ⊗ I exists.
- *Pulled back along m ⊗ I.* The datum becomes M ×_U M → M at the start, 1_M at the end, and the projection to the base M as transition. All three maps are equivalences because m is monic. **The transition is not an equivalence over U, and nothing uses that it is.** Only the restriction to M ⊗ I has to be constant, because M ⊗ I is where the gluing of step 3 happens.
- The equivalence of this datum with the constant one on 1_M has the projection and 1 as components, and a coherence as comparison. An equivalence of data is a map of Desc^μ with cocartesian components, so (DESC_{k+1}) at k = 0 lifts it, and (LIFT-inv) makes the lift `inv`. That restriction along m ⊗ I and gluing commute is the uniqueness half of the same rule. So Q restricted to M ⊗ I is ≃ 1_{M ⊗ I}.

**Step 3.** The span U ⊗ I ← M ⊗ I → M carries the families Q, 1, 1_M, and both transitions are equivalences: one by step 2, the other because the pullback of an identity is an identity. So DESC₀ at μ = all gives R → C. Then a₀*R ≃ m and a₁*R ≃ 1_U over U. Pullback along joined maps gives equivalent families, so m ≃ 1_U over U by step 1. The equivalence U → M over U is the section, with its triangle. Since m is the composite of an equivalence with 1_U, it is `inv`. ∎

**Which hypothesis is used where.**

| Example | What fails |
|---|---|
| U := I, M := ∂I, the two ends | U is no groupoid. Here a generic point does lift, by (Ends), so this hypothesis is needed. U ⊗ I is not a product and step 1 stops |
| a double cover M → U with a point lift chosen at each u | m is not monic. The projection M ×_U M → M is no equivalence, and step 2 stops. This is the content of (G-abs) |
| M := ∅ → U | no point lift |
| condensed families (`primitive-rules.md` §4) | (tr-lift) is not available there, and step 1 needs it |

The last row agrees with the separation there: the lemma is not a consequence of the rules without (tr-lift).

## 2. The use in (EQ-pt)

- *Monic.* A map that is fully faithful in the lax sense is monic (`eq-pt-derivation.md` §3), and its pullback along k : U → W is again both. The generic lift is j at w := k u, with its comparison. J, W, v and k do not mention u, so the pullback is formed over Γ. The lemma gives a section, that is, a lift of k.
- *First place* (§3, the item on groupoids U → W, used in Step 4 for X = U and for the poles of X = U ⊗ ΣC). There U is a variable with its datum, and the lemma is applied in that context. Only the lift and its triangle are read. Right.
- *Second place* (Step 6, the lift of k on A₀). A₀ is a groupoid by E6, that is `collage-rule.md` §8, Lemma 3. That section uses DJ-cocart_L, (FIB-tr), DESC and the rows (×-out). I found no (G-abs) in it. (The inner-gap tail of Core, which does use (G-abs), is not used by Lemma 3.)
- *No third place.* I searched the derivation and the notes it cites: `former-certificates.md` §7, `collage-rule.md` §§4 and 8, and the interval formulas with their source. The closing sentence of §7 of the derivation, "w was discharged by (G-abs)", should now say "by the lemma".

**D1.** `primitive-rules.md` §2 decides to drop (GLB) on both sides and keep (CONN). It derives the left form from (tr-lift), **(G-abs)** and a certificate. Step 4 of (EQ-pt) uses the left form. So with that decision (EQ-pt) would still depend on (G-abs), through (GLB). The lemma does not replace (G-abs) in that general derivation: there inverse data is assembled over a base W₁ ×_T U that is no groupoid.

### 2.1 Step 4 without (GLB) and without (G-abs) [argued here, needs a reader]

*Step 4 asks:* m : M → A is fully faithful and `cocart`, a generic point lifts, P := (A ⊗ I) ⊔_{M ⊗ I} M, and γ : a₀ ⇒ a₁ is the cylinder cell between maps A → P. Show that γ is `inv`.

*Proof.* Follow the proof of the claim in `primitive-rules.md` §2 with W := A, Z := P, θ := γ. That is: show that γ is `dist` for the fibration A × P → A, and conclude by (tr-cc) over 1_A.
1. *Components.* At a generic point of A, γ is `inv`: the point lifts to M, and M ⊗ I is collapsed in P.
2. *Naturality.* N_γ is a family over V := [I, A] in the hom fibration over T := (A × P) × (A × P), and q : V → T gives the two ends. By the template there, it is enough that N_γ is `inv` on V′ := V ×_T U, where U := Core(T).
   - U has a `grpd_1` datum. Its two maps x, y : U → A lift to M **by the lemma of §1**, applied to the pullbacks of m along x and y.
   - The universal arrow α : V′ ⊗ I → A has the ends x and y, composed with V′ → U. So its ends lift to M, and α lifts to M by full faithfulness.
   - So the square of γ at α, a map V′ ⊗ I ⊗ I → A ⊗ I → P, factors through M ⊗ I → M. The second I is collapsed, so the square is `inv`, as a family over V′.
3. So N_γ is `dist` by the template, γ is `dist`, and (tr-cc) gives that γ is `inv`. ∎

This is where the general claim needed (G-abs): to pass from "`inv` at each u" to "`inv` over V′". Here the lift to M gives the second statement directly.

*Used:* the lemma, (FF) with lifted ends, Core(T) with its datum, the template of `primitive-rules.md` §2, (tr-lift). *Not used:* (GLB), (G-abs), (EQ-pt). (CONN) stays, for min and max. The datum of Core is needed at the last gap only, so the inner-gap tail with its use of (G-abs) does not enter.

**So with (CONN) kept, (EQ-pt) needs neither (GLB) nor (G-abs).**

## 3. The section rule for fully faithful maps

*r : P → Y fully faithful, q : Y → G, and a section of r over Y_g for a generic g. Then there is a section over Y with the β comparison, at every level.* Correct.
- At a generic y, take g := q y and the point (y, 1) of Y_g. The section there gives a point of P over y. So (EQ-pt) applies, and r is `inv`.
- For an equivalence r, the sections of r over Y, and over Y_g, form a contractible object, at maps and at cells with given ends. So the lifts exist and agree with the given data up to `inv` cells, and all comparisons between them are unique up to a cell. That is β and the higher rows of (LIFT).
- G does not have to be a groupoid for this case.

## 4. What this changes

- `eq-pt-derivation.md`: the row (G-abs) of §1, the last item of §3, and in §7 the lift on A₀ and the closing sentence. The lemma goes in as a step after Step 1, and §2.1 replaces the paragraph "γ is `inv`" of Step 4 once it has been read.
- (EQ-pt), and with it (INV-pt) and invertibility at maps on a full sub-object, no longer read (G-abs), if Step 4 is done as in §2.1. The k-cores still do, through (Det) and T2 of `k-core-theorem.md`.
- (G-abs) stays a rule. What is left for it is data that is not a property, and maps that are not fully faithful.
