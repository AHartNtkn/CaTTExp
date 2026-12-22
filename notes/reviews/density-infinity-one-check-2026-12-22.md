# Independent check of density for (∞,1)-objects, the 2-core claim and (CONE)

*2026-12-22, ledger S64(c⁗)(ix). By "Verify the repaired inner interchange proof". Subject: `k-core-by-homs.md` §4 (PR 2160) and §5 (PR 2164), their use of §§2–3, and `groupoid-core.md` §1.23. By hand, argument level.*

*Scope of independence.* §4 and §1.23 are not mine. The two repairs in `k-core-density-check-2026-12-22.md` (PR 2155) are. I reread them in §5, but that does not count as an independent check. PR 2165 has since checked both independently.

## Verdict

**The proof of (SEG) is correct with one replacement, and density holds for every W whose cells at levels ≥ 2 are invertible.** The replacement (§2) makes the proof shorter: one pushout takes the place of the infinite join.

**The chain to the 2-core holds at sketch level**, with the term stated as in §3. It uses monicity of t, proves it, and assumes a 2-core nowhere.

**For every k: the k-cores need only density, and that reduction is correct. (CONE) as stated is false for k ≥ 3, already in the ambient** (§6). So it is neither equivalent to density nor usable as a sufficient condition. §6 gives a corrected statement, (CONE′), which is equivalent to density. **The researcher request must not use (CONE) as written.**

| Point | Answer |
|---|---|
| Cone equivalence C ≃ P^◁ over X | Correct |
| Joins and the union over N | **Gap**: the stages G_n are a recursion into fibrations. Not needed, by §2 |
| Is (SEG) needed only for the A used there? | Yes |
| A is an (∞,1)-object | True, but not for the reason given (§1) |
| Known obstructions | None is contradicted (§4) |
| (CONE) | **False for m ≥ 2.** (CONE′) replaces it |
| My two repairs | They hold (also PR 2165). **My objection to the pullback formula was wrong** (§5) |

## 1. Section 4, step by step

**Which A.** Let K := E ×_{ΣW} [I, ΣW]^♮ be the object of lifting problems for (CF-1). The target of the lift is a map K → E_W. E is the pullback of J^◁ → W^◁, and a map into a cone is determined by its part over 1. So the target lies in E exactly when K₁ → W lifts to J, where K₁ is the part with target t. Take A := K₁, over I by the source. Then A₀ = Core(W) = X and A₁ = J. So (SEG) is needed only here. The rest of (CF-1) for E follows from full faithfulness of E → E_W.

**A is an (∞,1)-object.** The note says it is a finite limit of (∞,1)-objects. ΣW and E_W are not (∞,1)-objects, since the arrows of W are 2-cells of ΣW. The statement is still true, by homs over groupoid poles:
- between two points over 0 the hom is a hom of X, and between two points over 1 it is a hom of J;
- from g over 0 to w over 1, a cell is an arrow g′ → w with g ≅ g′, because the squares are pseudo and the target is fixed. So the hom is Hom_W(g, w), a groupoid.

The hom-wise test then gives the claim.

**Full faithfulness of J^◁ → W^◁** is used and not argued. It holds by Step 1's argument: the map of arrow objects is a map of fibrations in each variable, and at groupoid poles the homs are ⊤, empty, or homs of J and W.

**Step 1, the cone.** Correct.
- A₀ → A is fully faithful, since an arrow of A with both ends over 0 lies over the identity. So C₀ = [I, X] ≃ X.
- K : C × I → C exists. The evaluation C ⊗ I → A factors through C × I, because the mixed cells are at levels ≥ 2. Then use min.
- κ is over I: along P × {t} the target runs through an arrow over 0 → 1.
- *Families over X.* K, κ and λ fix the source x. The universal property relative to X is that of the cartesian fibration over I with fibres X and P and transition P → X: a map B → P^◁ over I is a map B → X and a map B₁ → P over X. So λ and λκ ≃ 1 hold over X.
- *κλ ≃ 1.* The cell is c, t ↦ K(c, max(a(c), t)), a map on C × I, so it is pseudo. At a groupoid point the parameter splits into a part over 0 and a part over 1, and the cell is invertible on both. Item 6's point test makes it invertible.

**Step 2, lifting k q.** Correct. Full faithfulness is used at the parameter P, which is not a groupoid. The lift P ⊗ I → J factors through P × I because v reflects invertibility.

**Step 3.** Correct. {1} → I is a cocartesian fibration, since the only arrow out of 1 is the identity.

**Step 4.** Each pushout of fibrations over A along preserving maps is again one, with total space the pushout. It is the localisation of the total over A × (span) at the lifts of the span's arrows. These are vertical over A, and stable under transport because the maps preserve cocartesian arrows. So a join G_n ×_A G is fine for each numeral n.

*The gap* is the union over N. "Every structure interpreting items 1–8" has only the constructions of those items. The family (G_n) over N, with fibration structure at generic n, is a recursion whose hypothesis is a whole (CF-hom) tower. This is the gap found in `rel-reduction-check-2026-12-22.md` §2. The partial tuples of §3 there would repair it, but a simpler argument is available.

## 2. A shorter Step 4: A is one pushout

**Lemma.** Let A → I have A₀ = X a groupoid. Put C := X ↓ A and P := C₁ = C ×_A A₁. Then

    C ⊔_P A₁  →  A   is an equivalence.

*Proof.* C, A₁ and P are cocartesian fibrations over A, and the two maps out of P preserve cocartesian cells. By item 8 the pushout F is a cocartesian fibration over A, and its fibres at groupoid points are the pushouts of the fibres. A groupoid point of A splits into a part over 0 and a part over 1.
- At a over 1: C_a = P_a and (A₁)_a = ⊤. So F_a = P_a ⊔_{P_a} ⊤ = ⊤.
- At x over 0: P_x and (A₁)_x are empty, and C_x = {x′ → x in X} = ⊤. So F_x = ⊤.

By Lemma D⁺ applied to F → A, F ≃ A. ∎

*Use.* C → A factors through M by Step 2 of the note, and A₁ → A does too. The two agree on P, because M → A is monic. So A ≃ F → M is a section of a mono, and M ≃ A. ∎

- This is the gluing "A from A₀, A₁ and the arrows between them" that §3 of the note says is missing.
- **The lemma does not use that A is an (∞,1)-object.** So for k ≥ 3 only one thing is left: that C → A factors through M, that is, the cone step for a lax contraction.

## 3. The chain to the 2-core

| Step | Uses | Status |
|---|---|---|
| (a) closure at k = 2 | Core, DESC | checked sketch (PR 2141) |
| (b) t passes H₂ | (a), induction over N | follows |
| (c) t reflects invertibility, so T is an (∞,1)-object | the kernel-pair constructor, Theorem A | checked sketch (`low-cores-higher-cuts.md` §5.1) |
| (d) (EF) for (∞,1)-objects | §§3–4 of the note, §2 here | this check |
| (e) Δ : T → T ×_Y T is fully faithful, and groupoid points lift | §1.23 | holds, below |
| (f) t is monic | (d) at Δ | follows |
| (g) density for (∞,1)-objects | (d), Step 1 at n = 1 | follows |
| (h) collapse of the high cells of W | (a) | checked in PR 2165 §1 |
| (i) the lifting rule | (f), (g), (h), Prop. 2 | follows |

**(e), checked.** A pair of arrows of T with the same ends and the same image in Y is a point of the kernel pair of h : [D¹, T] → D(t, t). So Δ is fully faithful as soon as h is monic. Detection in each variable reduces that to stage points. There Hom_T is the colimit of the stage homs (Proposition 1 of the low-core note) and maps to the groupoid Core(Hom_Y). Over a groupoid, pseudo descent commutes the colimit with the kernel pair, and the kernel-pair constructor contracts it one stage later. The statement on points uses only invertible arrows. T ×_Y T is an (∞,1)-object, because a cell of it is invertible when its two projections are.

**Is monicity needed?** Yes. Prop. 2 applies density to T ×_Y W → W, which has to be a mono, and uniqueness of the lift is monicity. It is proved in (f), before the lifting rule.

**Is a 2-core assumed anywhere?** No. (a) uses only Core. (d) does not mention T. (f) uses (d) at an object already known to be an (∞,1)-object by (b) and (c).

**Which term.** r6's candidate has two formation problems (`groupoid-core.md` §1.23): the constructor uniform in n, and A₀. At k = 2 neither is needed. Take
- points Core(Y) at grade 0, and the shift;
- one pseudo arrow constructor B → [D¹, X]^♮ with B := X² ×_{Y²} [D¹, Y]^♮;
- the kernel-pair constructor.

The chain holds for this T. In (b), B × D¹ passes H₂, because its mixed cells are inverted and the cells of B at levels ≥ 2 go to cells of X. (c), (e) and (f) use only the kernel pair. In (i), the globes of an (∞,1)-object W′ that matter are points and arrows, and T receives both. So **the 2-core claim should be stated for this term.**

**Where item 7's lax clause is used.** The note names one place, the transition W → J along W ⊗ I → ΣW. It is the decisive one. There are two others: Lemma D⁺ glues over ⟦D¹⟧ with a lax arrow, and so does the cartesian form of X^◁. The first enters Step 1 of §3 and Step 4.

## 4. Against the known obstructions

| Obstruction in r6 or earlier rounds | Outcome |
|---|---|
| Decorated interval, J = I^♭ → W = I^♯ | All of §4 is consistent with it. Objects over the unmarked I carry marks only in their fibres, so (SEG) holds there. The proof then needs a transition I^♯ → I^♭, which does not exist. So the lax clause fails, as the walking triangle says. In fact E → ΣW is that example |
| Countable structure (items 1–6, pseudo descent) | No conflict: it does not have the lax clause |
| Freely weighted decorations | No conflict: they collapse to the ambient |
| Limit-type terms fail for the 2-core (walking adjunction) | No conflict: T is an initial algebra. W there is not an (∞,1)-object, so density is applied only to its collapse W′ |
| Lax constructor fails H_k | The constructor is pseudo |
| Word localisation | Not used |
| Globe density is independent of the six formers | No conflict: descent is used |

## 5. The two repairs of PR 2155, reread by their author

- **Retraction.** That review says the formula "the pullback of cod : [I, I] → I along A → I is A ⊔_{A₁} (A₁ × I)" fails at A = I. That is wrong. I glued at the end 1. Glued along A₁ × {0}, as the note now says, it gives the chain 00 → 10 → 11, which is [I, I]. The original Step 2 was right. The cartesian fibration X^◁ is an alternative, not a repair. PR 2165 §2 repeats my wrong counterexample; its other points stand.
- **The collapse W → W′.** I find no error on rereading. The leg U_n ⊗ Dⁿ⁻¹ → W′ is, up to an invertible cell, the source face of a globe of W, so its high cells are inverted because those of W are. The family over n uses [𝔻_n, W] as a limit over N, not as the target of a constructor, so the formation problem of §1.23 does not arise.
- The 2-core claim depends on the collapse, and not on X^◁. PR 2165 §1 reads the collapse independently and agrees.

## 6. Section 5 of the note: every k

**Proposition 3 (monicity) is correct**, under its hypotheses: the rule at k − 1, closure at k, and density for objects with invertible cells at levels ≥ k.
- The lax constructor is harmless. The mixed cell of a j-cell κ of K has level j + 1. If j + 1 ≥ k, then κ is invertible, and so is the mixed cell.
- K → Hom_{X_{n+1}} comes from the constructor. For stage points outside Core(Y), the kernel-pair constructor first moves the ends into Core(Y).
- H_n → K → H_{n+1} is the shift, by naturality of the kernel-pair comparison at the pair (φ, φ̃). Here H_n need not be a groupoid.
- (EF) at Δ applies, since T and T ×_Y T have invertible cells at levels ≥ k.

**So the k-cores need only density.** With Prop. 2, the collapse and closure, the induction starts at Core and uses at stage k only stage k − 1 and density. Conversely, the rules of the homs-based terms up to k give density, as PR 2165 §4 argues: density one level down lifts K ⊗ I to J, and then Prop. 1 applies. So:

> The homs-based terms T_2, …, T_k all have the lifting rule if and only if (D)_W holds for every W whose cells at levels ≥ k are invertible.

This uses Prop. 3 only. PR 2165 §3, step 4 (monicity without density) is not needed for it, and I have not checked it.

### (CONE) is false for m ≥ 2

N is localised only at the 2-cells g ⊗ I with g a cocartesian *arrow*. The mixed cells of higher distinguished cells of P stay non-invertible, and C inverts them.

*Counterexample, in the ambient.*
- Let A have objects x, a′, a, arrows f : x → a′ and u, w : a′ → a, and a 2-cell θ : u ⇒ w. Let x lie over 0 and the rest over 1. Then A₀ = ⊤ and A₁ = D².
- P has the points p₀ = (a′, f), p₁ = (a, u f) and p₂ = (a, w f). It is the free directed triangle, with arrows g : p₀ → p₁ over u, r : p₁ → p₂ over 1_a, w̄ : p₀ → p₂ over w, and one 2-cell θ̄ : r g ⇒ w̄ over θ. The arrows g and w̄ are cocartesian, and r is not. (With the other orientation of fillers the picture is the mirror image.)
- P ⊗ I is free, with one 3-cell θ̄ ⊗ I outside P's own cells. So there is a map N → B³ℕ that sends this 3-cell to 1 and every cell of dimension at most 2 to an identity. It respects the localisation, which inverts 2-cells only.
- C = x ↓ A is a 2-category, so every 3-cell of C is invertible. Every map C → B³ℕ sends all 3-cells to 0. So N → C is not an equivalence. ∎

At m = 1 every mixed cell is inverted, so §4 is not affected.

*Where the note's argument goes wrong.* It says the homs of N are the localisation of P / p at the cocartesian arrows, and that this is Hom_A(x, a) / f. The reflection of P / p onto that slice has a unit that is only lax. Its naturality cells are distinguished 2-cells of P, and these have to be inverted too.

### The corrected statement

No localisation is needed. Let c : P ⊗ I → C be the lax contraction, from the point 1_x to the point p.

> **(CONE′)** Let A → I with A₀ = X groupoidal, C := X ↓ A and P := C₁. Then every mono M′ → C through which X → C and c factor is an equivalence.

**(CONE′) for the objects A with invertible cells at levels > m′, for all m′ ≤ m, is equivalent to density for such objects.**
- *It suffices.* Let M := A ×_W J as in §4 of the note, and M′ := C ×_A M. X factors through M′. The family P ⊗ I → C → W has both ends in J, so it lifts by full faithfulness, and c factors through M′. So M′ = C, that is, C → A factors through M. The Lemma of §2 finishes, in every dimension. The case m − 1 supplies Step 1.
- *It is necessary.* Let M′ be as in (CONE′).
  - Points: a groupoid point of C lies in X or in P, and P is the end of c at 1. So all points lift.
  - Homs between two points of X, or two points of P, lift.
  - From 1_x to p = (a, f), the hom of C is S := Hom_A(x, a) / f. Send (v, v ⇒ f) to the contraction 1_x → (a, v) followed by the arrow (a, v) → (a, f) of P. This map S → Hom_{M′}(1_x, p) is a section of a mono, so the homs agree.
  - So M′ → C is fully faithful with all points lifting, and it is a case of (EF) for C. C has invertible cells at the same levels as A.

*A localised form* is also possible: invert in P ⊗ I every cell that C inverts. That would suffice, but its necessity needs the homs of N in items 1–8, and (CONE′) avoids this.

(CONE′) is equivalent to density, so it is a reformulation and not progress towards a proof. It isolates one mono over one arrow. **For r6: lead with density or (EF), and give (CONE′) as a known equivalent form.**

## 7. One correction to §1.23

It says that "the low-core proof gives density for every W with invertible cells at levels 1 to d". That repeats the claim withdrawn after PR 2155: the low cores' constructor is lax and takes a cotensor of Y as a parameter, so their rule does not give density.

## 8. Open items and owners

1. The write-up of the k = 2 chain, with §2 and the term of §3: "Get the groupoid core by comprehension", with "Verify coherence for homwise Steiner diagrams" for §§4–5 of its note.
2. r6: at k = 2 the fallback is answered at sketch level. The question that remains is density for W with non-invertible cells at some level ≥ 2, with (CONE′) as an equivalent form. Owner: "Get the groupoid core by comprehension".
3. (CONE′) for m ≥ 2: "Verify coherence for homwise Steiner diagrams".
4. An independent reading of the Lemma in §2 and of §6 here, and of PR 2165 §3 step 4: coordinator to assign.
