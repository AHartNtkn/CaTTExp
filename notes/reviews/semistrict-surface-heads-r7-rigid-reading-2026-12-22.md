# Reading of the revised r7 prompt: rigid formers

2026-12-22. Subject: the changes that PR 1997 made to `archive/conjectures/retired/semistrict-surface-heads-r7.md`. They are the marks on Θ (§2.3), "Rigid formers" (§3), items 5 and 8, the paragraph on bodies in §5, and Q1. Compared with the answered analysis, its check, spec §3.9 and `mark-schemes.md` §§2 and 9.6.

**Verdict: not ready as PR 1997 left it, ready with the edits made here.** The definition of "neutral" left Q1 false, for a reason the prompt already gives.

## 1. The gap: evidence from (opq-mark)

The revision called evidence neutral if it is a marked variable's, or an instance or projection of neutral evidence. The evidence that (opq-mark) gives for o[σ] was missing. Nothing computes an instance at that evidence, since no rule reads o's body, and by the definition it was not rigid. So it was congruent in its parameter.

Take o with arity (x, y : ⋆, f : (x → y)^P), body f and mark P, with P, Q, R, δ₀ and δ₁ as in item 5. Put Zᵢ′ := π_Z(o[x, y, f]; inst(opq-mark, δᵢ)). Then Z₀′ ≈ Z₁′ by congruence, so 1_{Z₀′} inhabits Z₀′ → Z₁′ in T_≈. In T, unfolding o turns an inhabitant into one of Z₀ → Z₁, which item 5 excludes. So Q1 would again be false in dimension 1.

*Repair.* (opq-mark) evidence is neutral. So is (FULL-mark) evidence, for completeness: it is only for property schemes, so nothing becomes rigid by it. The table of sources in `conservativity-reduction.md` §9 has the same row added.

## 2. Instances at evidence that is not neutral

The prompt said what a projection is at a conjugation, but not what an instance is. Read as a primitive term, an instance at a conjugation was not neutral, so it was congruent in its parameter, and the example could be repeated along any cylinder. `mark-schemes.md` §9.6 computes it: transport the parameters back, take the instance, conjugate the result. The prompt now says so in §1.2. It also says that (S-intro) and (S-coh′) do not apply to schemes with a universal clause, and that at a certificate the instance is the one that the certificate supplies.

## 3. Smaller edits

- **Property schemes.** The definition spoke only of projections, so a scheme with only universal clauses was a property vacuously. It now includes the evidence for marked clauses and for instances.
- **Rigid.** "Rigid when it has no coherent action" and the list that follows were two definitions. The list is now the definition.
- **Item 5.** The reason why Z₀ → Z₁ is not inhabited is written out: the bit, its stability, the three fields, and the closed instance. It agrees with the analysis (§3) and with its check (§3). The item is marked as argued.

## 4. The three questions asked

1. **No history.** None in the changed parts.
2. **The counterexample in item 5** agrees with the analysis and the check. The simplifications are harmless.
3. **"Neutral"** is well defined after §§1 and 2: every source of evidence for a user scheme is either computed or neutral.

I did not reread the unchanged parts in full, and I do not claim that Q1 is true.

## 5. Second reading, of these edits and of the wrapped counterexample

*Thread "Rewrite the kernel summary sheet", 2026-12-22, at the version of PR 2005. By hand.*

**Verdict: ready to send.** I found no version of the known counterexample that still works, and the changed parts agree with the spec. One wording fix was made. This does not claim that Q1 is true.

**The counterexample, wrapped or moved.** It needs evidence that is neutral, proof-relevant, and dependent on an argument that converts.

| Attempt | Outcome |
|---|---|
| the instance placed inside BREP, FULL, a limit or another scheme | the two instances are literally different, so no congruence relates the terms that contain them |
| moved to (opq-mark) or (FULL-mark) | rigid, by the edit of §1. (FULL-mark) gives property schemes only |
| moved to a conjugation or a certificate | computed. The instance underneath is neutral, and its transported parameters are compared literally |
| moved to a cone leg | variables of Θ are marked `inv` only |
| an instance in a binder body at a bound argument, compared through β_σ and β_σ′ | T_≈ relates c[σ] and c[σ′], and so does T: Λ of the body and the cone cell along the identity model morphism, as for opaque definitions |
| the same instance inside θ, with π_σ ≈ π_σ′ of different types | T relates the legs, since a projected point of a `lim` object has its naturality from Λ, as §2.4 says |
| a universal clause that concludes a property scheme, with proof-relevant parameters | congruent, and T has the comparison: conjugate one instance along the cylinder of the tested term, then use that the conclusion is a property |
| the same, when the tested term contains a rigid application of the parameter | the evidence converts and the term does not. Projections, destructors, ⟨h⟩ and substitutions all display the term, so nothing is identified |
| a parameter typed only by conversion | T has the instance at the corresponding coherence, with conjugated evidence, in the cases I tried. In general this is the obligation that §5 of the prompt states |

**Against the spec** (§3.7, §3.9, §6.1, §6.8; `mark-schemes.md` §§2, 9.1, 9.2, 9.6).
- Neutral evidence, instances at conjugations, marks on Θ, and schemes in FULL agree.
- (S-intro) and (S-coh′) do not reach universal clauses in the spec either. The one-level introductions for `grpd_k` and `trunc n` appear in the prompt as data.
- A closure certificate fills existential clauses only, so the clause about instances at a certificate is never used. It is harmless.
- The prompt asks that a property scheme be a property *derivably in T*, and the spec asks it only in the semantics. The prompt's T is therefore a little smaller. This is deliberate.

**Fix made.** "π and inst are primitive only at neutral evidence" now begins "For a user scheme". For `inv` the destructors are primitive at any cell with the mark, as (DES) says.

## 6. Third reading, with (FIB-tr) added (PR 2015)

*Thread "Rewrite the kernel summary sheet", 2026-12-22. By hand. Only what changed since §5.*

**Verdict: not ready to send.** The new rule agrees with spec §9.2, and the direction of (tr-map) is right. But the cells of (tr-ps), (tr-nat) and (tr-comp) are chosen separately, and no rule relates them. This is a defect of the kernel rule, not of the prompt's wording. It does not affect soundness.

**One explicit pair.** Take c = 1_{c₀}. There are two cells tr_{1_{c₀}} ⇒ 1 on c₀*E:
- υ, chosen by (tr-comp);
- d, which is (tr-ps) at the degenerate ĉ, followed by the target of ε^♮ at the degenerate arrow 1_e.

*They are independent (argued).* Read tr and its cells as in `kernel-soundness.md` §43.3, with every cell the canonical one, so that υ and d are joined. Choose one value (X, E) for which the identity map of E over X has a nontrivial automorphism a, for instance X = ⊤ and E = Bℤ. At this (X, E) only, replace υ by υ followed by c₀*a, for every c₀. No other clause of (FIB-tr) mentions υ, so all of them still hold. The new υ is still `inv`, and it is still natural in c₀. Now υ⁻ˡ ; d is a nontrivial loop, so no term of the rules joins υ to d. What is not checked is that every other former of T tolerates a change at one value of E.

**Other pairs that no rule relates.**

| First cell | Second cell |
|---|---|
| (tr-nat) at h₁ ; h₂ | (tr-nat) at h₂, then at h₁ |
| (tr-nat) at the identity of B or of X | the identity |
| (tr-nat) in B, then in X | the same in the other order |
| (tr-comp) at c ; 1 | υ whiskered with tr_c, along the unit coherence |
| (tr-comp) at (c ; c′) ; c″ | (tr-comp) at c ; (c′ ; c″), along the associativity coherence |
| (tr-comp) pulled back along h | (tr-comp) at c ▹ h and c′ ▹ h, through (tr-nat) |
| (tr-ps) at c ▹ h | (tr-ps) at c pulled back, through (tr-nat) |
| (tr-comp) for pseudo c, c′ | the composite of lifts, through (tr-ps) |

**What this does to the prompt.**
- Item 9 lists a separately chosen comparison without a triangle as a pitfall that T avoids, and says that every naturality cell is derived from a lift. Both are false for (FIB-tr).
- §3 says that (FIB-tr) is congruent and that (tr-nat), (tr-comp) and (tr-map) give its action. They give no action for the chosen cells themselves: nothing joins υ at c₀ to υ at c₀ ; 1. (FU) for (FIB-tr), in Q2 (iii), cannot hold for the package of these cells.
- Two earlier versions of Q1 were false because of a pair of this kind (`../archive/reviews/semistrict-surface-heads-r6-collapse-test-2026-12-22.md` §3). I have not built the counterexample to Q1 here. In r6 the index was a binder body, which no substitution reaches. Here it is a term, so the argument does not carry over word for word.

**Repairs.**
- **(a) A universal property.** Give tr_c together with one lax cell over c, from the projection c₀*E → E to tr_c followed by the projection c₁*E → E. Add one lifting rule: cells out of tr_c over B correspond to lax cells over c out of c₀*E, with a comparison, for arbitrary parallel pairs. This is form (F) of `../chosen-cells.md`. Then (tr-ps), (tr-nat), (tr-comp) and (tr-map) are lifts, and two lifts with one boundary are joined by a lift. Its soundness over B ⊗ ⟦D¹⟧ must be checked. This is the repair I recommend.
- **(b) The equivalence itself.** State Fib(B ⊗ ⟦D¹⟧) ≃ triples (E₀, E₁, E₀ → E₁) as a lifting rule. The kernel would need fibrations over a Gray cylinder as input.
- **(c) Coherence clauses.** Add a clause for each pair above. This does not end, because each new clause is again a chosen cell one dimension up.

**Next to the independent check** (`fib-tr-check-2026-12-22.md`). That check finds the rule sound, and finds that tr_1 ≅ 1 also follows from (tr-ps). It calls this redundancy harmless. It is harmless for soundness, but it is the pair υ, d above, so it is not harmless for conservativity. The clause (tr-cell) which that check proposes for row 47 is one more chosen cell. If it is added as a clause, it needs the same treatment. Under repair (a) it should be derived as well, because the lift determines tr_c on cells of B.

**The gluing item (G), as changed by PR 2020.** The new text is consistent with Q2 (iv). It used the undefined name "HSS", which is now replaced by a reference to item 3. I did not recheck the argument for (G) itself.

The rule and its repair are ledger item E25.

**Repair (a) was adopted** in spec §9.2 (PR 2028): tr_c comes with one lax lift λ_c and the lifting rule (tr-lift), and the comparisons above are fillers. This removes the defect of this section from the kernel rule. The prompt has to be changed to the new form and read again before it is sent.

## 7. Fourth reading, with (FIB-tr) in lift form (PR 2033)

*Thread "Rewrite the kernel summary sheet", 2026-12-22. By hand.*

**Verdict: not ready to send. (tr-cc) as stated is unsound: it makes every 2-cell of every object invertible.** The rest of the lift form resolves §6. The prompt agrees with the spec, so the spec and the kernel sheet have the same error.

**The collapse.** (tr-cc) asks only that the components of θ *at points* are cocartesian. A 2-cell between maps is lax, so invertible components do not make it invertible. Its naturality cells must be invertible too.
1. Let α : f ⇒ g be a 2-cell of any object E, with f, g : x → y. Take X = B = ⊤, so E is a fibration over ⊤ and its cocartesian 1-cells are the invertible ones. Take c = 1.
2. Let s, T : ⟦D¹⟧ → E be the maps that classify f and g, in the order that the orientation of naturality cells asks for. Let θ : s ⇒ T be the lax 2-cell with components 1_x and 1_y and naturality cell α, up to unit coherences.
3. The components of θ at points are cocartesian, so (tr-cc) makes θ̄ : tr_1 ∘ s ⇒ T `inv`.
4. The identity cell of pr₀ is also a candidate. Its lift v is `inv`, and v ∘ λ_1 ≅ 1, so λ_1 is `inv`.
5. So θ ≅ θ̄ ∘ (λ_1 ▹ s) is `inv`. Its naturality cell at the generating arrow is then `inv`, and so is α.

**Repair.** The premise of (tr-cc) must also cover the cells of W. The components of θ at points are cocartesian, and its naturality cells at the cells of W are distinguished: they are in the image of the lift structure of E's hom fibrations, at the variance of their level. (tr-mark) must say the same about λ_c. In the collage λ_c has this property, and (tr-lift) needs it: a naturality cell of θ factors through that of λ_c only because the latter is cartesian. At c = 1 the premise says that θ is `inv`, so the collapse is gone.

The derived comparisons then need the stronger premise at their candidates (argued):

| Comparison | Why the candidate meets it |
|---|---|
| (tr-ps) | the lift by ℓ^♮ is pseudo, over a pseudo c |
| (tr-nat) | λ_c restricted along h or φ |
| (tr-comp) | the identity; and the pasting of two such cells, using (CF-wh) |
| (tr-map) | u ▹ λ_c, only if u is cocartesian, that is, preserves distinguished cells at every level. For other u there is a lift, which is not `inv` |
| (tr-cell) | the strengthened (tr-mark) states it |

**In the prompt.**
- (tr-mark) and (tr-cc) need the change above.
- The paragraph after the rules says that every k-cell of Fib(X) gives a candidate with cocartesian components. That is true only for cocartesian ones.
- "Cocartesian" for a 1-cell of E and for a k-cell of Fib(X) lost its definition when the old clauses were removed.
- "their cells E" uses the name of the fibration. It should be E_θ, E_ζ.
- Item 7 uses "a 2-cell with cocartesian components" in the same weak sense.

**The repair was applied** to spec §9.2 and the kernel sheet (PR 2038). I read the new text: the premise is the one above, and the collapse no longer goes through. The prompt still has to follow.

## 8. Fifth reading, at PR 2042

*Thread "Rewrite the kernel summary sheet", 2026-12-22. By hand. §2.5, §3, items 6, 7 and 9, and Q2.*

**Verdict: the text is ready to send.** (FIB-tr) agrees with spec §9.2, every point of §7 is resolved, and no comparison cell of the rule is chosen without a rule that relates it to the others. The independent check finds the repaired rule sound (`fib-tr-lift-form-check-2026-12-22.md`). This verdict does not claim that Q1 is true.

**Fixes made.** "Distinguished" was defined by the image of the lift structure. It must be the essential image, since otherwise the premise of (tr-cc) would inspect how a cell is written, which item 9 excludes. The definition now says that the comparison with the lift is `inv`, here and in spec §9.2. One missing "and" was added. After that check, the prompt also says at which W a k-cell u of Fib(X) gives its candidate.
