# What (G-abs) is still needed for

*2026-12-23, ledger E28. Thread "Check the strict inner interchange proof". Argument level, **unchecked**. It starts from the researchers' note `conjectures/outbox/g-abs-and-proof-relevant-schemes.md` (the Note). §§2–5 of the Note are being read by "Find unbiased rules for the kernel", and §7 is checked and correct (`reviews/g-abs-section-7-check-2026-12-23.md`).*

## 0. Outcome

1. The Note's separation does not apply to the present kernel. Its counterexample needs two user-declared schemes, and the kernel no longer has any.
2. Whether (G-abs) is derivable or admissible in the present kernel is **open**.
3. No derivation listed here needs (G-abs) for data. Each use either concerns a monic map, where the Note's Lemma replaces it, or concludes only that a map or a cell is `inv`.
4. So for these derivations, (G-abs) can be replaced by one mark rule, (INV-grpd) of §3. This would remove a binding former and a row of the lifting rule.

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
| (T-hom-pt), `rule-replacements.md` Part B, and so (O-pd) | r : E_G → … is an equivalence over G | (INV-grpd), at r directly |
| (GLB) on the left, `primitive-rules.md` §2, Step 3 | N_θ is `inv` over Core(T) | (INV-grpd), cell form |
| `primitive-rules.md` §5: a family c(x), given at points, over Core(L) | **data** | not covered. It is needed only if FULL is to be derived, not while FULL is a rule |

(EQ-pt) needs neither (G-abs) nor (GLB) nor (INV-grpd). Its Step 4 is now done with the Lemma (`reviews/g-abs-section-7-check-2026-12-23.md` §2.1, read by me and correct). So (INV-grpd) is needed only for the general form of (GLB), and for the maps in the table that are not monic.

**Lemma A1 without (G-abs), and why this is no circle.** Step 2 of its proof (`reviews/components-test-check-2026-12-23.md` §3) asks for a section of v : D_{j−1}C → G, G := D_jC. v is monic (`collage-rule.md` §5, Proposition 3, step 2), G is a groupoid, and a generic point lifts. So the Lemma makes v `inv`. The Lemma uses the source clause, and the source clause uses Lemma A1, but only when the groupoid is in the right block. In the Lemma, U is in the left block of U ⊗ I. There the cells of U are in the last gap, where use_1 is known before. `derived-rules.toml` has the two halves as separate entries.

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

## 5. Is (INV-grpd) derivable?

Not found. What I tried:
- *By (EQ-pt).* A generic point of B lifts. Full faithfulness of p is the statement that the comparison p¹ : [I, A] → (A × A) ×_{B × B} [I, B] is `inv`. p¹ is again a map over G, and is `inv` at a generic g. So the premise is (INV-grpd) one level up, without end.
- *By the Lemma's proof, for monic p.* One needs the arrow γ over B to be `inv`. (GLB) reduces it to maps X → B for X = U a groupoid, where the Lemma applies, and for X = U ⊗ ΣC. There C maps to the paths of G between two points. That is a groupoid again, so the same question returns for the naturality cells over C.
- In both cases the regress follows the path objects of G. So it should stop when G is truncated. This agrees with `primitive-rules.md` §4: a model that separates such statements has to do so at untruncated groupoids.
- *A cyclic certificate* does not close the regress as it stands. Its template would need the hypothesis "`inv` at a generic g", and a context cannot hold a hypothesis under a binder.

## 6. Open items

| Item | Owner |
|---|---|
| (a) Is (INV-grpd) derivable from the rules other than (G-abs)? First case: G truncated | this thread |
| (b) Is (G-abs) admissible in the present kernel, where all hypotheses are properties? | this thread |
| (c) Independent reading of §§2–4 here | requested from the coordinator |
| (d) The spec change, (G-abs) to (INV-grpd), after (c) | this thread, unless the coordinator assigns it elsewhere |
| (e) Filing the Note under `answered/` when both readings are done | this thread |
