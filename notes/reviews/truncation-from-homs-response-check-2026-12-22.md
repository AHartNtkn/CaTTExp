# Check of the partial response to `truncation-from-homs-at-points`

2026-12-22, thread "Check the DJ over L derivation", at the coordinator's request. It is independent of the owner, "Verify coherence for homwise Steiner diagrams".
- Read: `conjectures/answered/truncation-from-homs-at-points-analysis-2026-12-22.md` (commit c54033ea), against the prompt as sent (`archive/conjectures/answered/truncation-from-homs-at-points-prompt-2026-12-22.md`, items 1–6).
- Order: §1, §2, §3, §5, §6, then §§4 and 7.
- Level: argument level.

## 0. Verdict

**Everything the response claims holds.** It is a partial answer, as it says. The question is neither proved nor refuted.

What it establishes:
- **(i) An exact reformulation (§§1–2).** C is n-truncated iff a single involution σ of H = E ×_B E is homotopic to 1, and the point hypothesis is exactly that σ is trivial on every fixed-pole fibre H_{x,y}. Here E = [∂D^{n+2}, C] and B = [Dⁿ, C].
- **(ii) Globes already see it (§3).** Rσ ≃ 1 under the hypothesis, and so σ ∘ e_H ≃ e_H coherently. That makes no element of order 2 in the kernel of π₀Aut_𝒦(H) → π₀Aut_𝒞(RH) a sufficient principle.
- **(iii) A stronger necessary condition (§4).** A counterexample embeds every Sym(J) in that kernel.
- **(iv) A case split (§6).** Either the cap Sub(C; ∅, n+1) is a proper mono invisible to R, or C is (n+1)-groupoidal and the failure is a nonterminal loop object in 𝒦/B whose fibres at points are terminal.

The only additions I make are three small missing lines (L1–L3).

## 1. The lemma of §1: holds

Setup: j picks one n-face of ∂D^{n+2}, b folds both hemispheres by σ_{n+1}, bj = 1, r = j*, d = b*, and rd = 1. These are correct.

**(1) ⟹ (2).**
- The universal filler is an (n+2)-cell, so it is `inv`, so it factors through the doubling δ : [D^{n+1}, C] → E.
- The resulting universal (n+1)-cell is `inv`, so it factors through a_{n+1}.
- Since δ ∘ a_{n+1} = d, this gives a right inverse of d. With the left inverse r, d is an equivalence.
- "`inv` at every W" is what the prompt's (n+1)-groupoidal gives, so the factorisations exist with parameter E.

**(2) ⟹ (1).**
- a_{n+1} is a retract of d in the arrow category. Domains are identities. On codomains, δ is followed by the restriction h* to a hemisphere, with h*δ = 1, δ a_{n+1} = d and h* d = a_{n+1}.
- So a_{n+1} is an equivalence.

**Propagation.** I checked the identification T_{k+1} ≃ [I, T_k] ×_{T_k × T_k} (C × C).
- With the prompt's convention Map(W, [A, C]) = Map(W ⊗ A, C), and D^{k+1} the collapse of I ⊗ Dᵏ with its lids collapsed separately, one gets Map(W ⊗ I ⊗ Dᵏ, C) = Map(W, [I, T_k]), and the lids become constant diagrams.
- W ⊗ – preserves the pushout, and ι carries the shape identities.
- a_{k+1} = [I, a_k] ×_{a_k × a_k} 1, so every higher degeneracy is an equivalence once a_{n+1} is.
- d = ∂ ∘ a_{n+2} ∘ a_{n+1} gives the universal filler a_{n+2} a_{n+1} d⁻¹.
- (2) ⟺ (3) uses rd = 1.

So the lemma uses item 1 only, and the response says so.

## 2. The swap criterion of §2: holds, unbased

- **(⇒).** Precompose a path σ ≃ 1 with (1_E, dr) : E → H, which is a map into the pullback because r dr = r. Then project to the first factor. That gives 1_E ≃ dr. The path is a path in Map(H, H), with no basepoint or slice condition, which is what the argument needs.
- **(⇐).** **L1:** say that σ is an automorphism in 𝒦/B. If H → B is an equivalence, Map_{/B}(H, H) is contractible, so σ ≃ 1 there, and hence in 𝒦.
- **Fibres.** Suspending with the lids collapsed to the poles gives [ΣA, C]_{x,y} ≃ [A, Hom_C(x, y)]. Here Dⁿ = ΣD^{n−1}, ∂D^{n+2} = Σ∂D^{n+1}, and j and b are suspensions. So B_{x,y}, E_{x,y}, r_{x,y}, d_{x,y} and σ_{x,y} are §1's data for M = Hom_C(x, y) at level n − 1, which is valid for n ≥ 1.
- So "Hom_C(x, y) is (n−1)-truncated for all points" ⟺ "[σ_{x,y}] = 1 for all points", and "C n-truncated" ⟺ "[σ] = 1". The reformulation is exact.

## 3. Coherent detection (§3): holds

- R exists by the adjoint functor theorem.
- R[ιA, C] ≃ [A, RC]: on V both sides are Map(ι(V ⊗ A), C), because ι is strong monoidal.
- R preserves pullbacks and points.
- R carries §1's d to the d of RC, naturally in the shapes. So R preserves n-truncatedness, and Hom_{RC}(x, y) ≃ R Hom_C(x, y).
- The theorem in 𝒞 then gives RC n-truncated, so Rr is an equivalence and [Rσ] = 1.
- Transposing gives σ ∘ e_H ≃ e_H as one homotopy.

On the sufficient principle:
- σ² ≃ 1, because reversing the comparison path twice gives it back. So [σ] has order 1 or 2 in the kernel, and "no element of order 2" forces [σ] = 1.
- "R faithful on the homotopy category" and "e_H epimorphic in the homotopy category" each suffice too. For the second, σ e_H ≃ 1 · e_H.

## 4. The descent test of §5: holds

- S is the pseudo coequaliser of the two identities of ⊤.
- A family over S is (H₀, H₁) with transitions 1 and σ. Every object over ⊤ is a cocartesian fibration.
- A preserving map to the constant family is u₀, u₁ with invertible cells u₁ ≃ u₀ (identity edge) and u₁ σ ≃ u₀. So u σ ≃ u, and cancelling the equivalence u gives σ ≃ 1.
- The converse is the equivalence of descent data. This uses item 3's maps clause, that preserving maps are the same as maps of families.

The three conditions are equivalent, and the response correctly says that §5 only reformulates §2. The missing step is still the cancellation.

## 5. The case split of §6: holds, with two lines to add

U = Sub(C; ∅, n+1).
- If U → C is an equivalence, the inclusion's property from item 5 makes C (n+1)-groupoidal.
- Otherwise U is proper. The split is exhaustive.

**Case U proper.**
- For k ≤ n, ιDᵏ is (n+1)-groupoidal, by the generated-objects item (Proposition H, checked). So every map ιDᵏ → C factors through U.
- For k > n, every ordinary k-globe of C factors through Dⁿ up to equivalence, because RC is n-truncated (§3).
- So Map(Dᵏ, RU) → Map(Dᵏ, RC) is monic (R preserves pullbacks) and surjective on π₀, hence an equivalence. Globes detect equivalences in 𝒞, so RU ≃ RC.
- The case relies on the generated-globe result only for k ≤ n, as it says.

**Case C (n+1)-groupoidal.**
- **L2.** Here [D^{n+1}, C] ≃ B needs a_{n+1} to be monic as well as essentially surjective. That holds because W ⊗ ισ_{n+1} is an epimorphism: σ is one in 𝒞, ι preserves pushouts, and so does W ⊗ –. Write this line.
- Then E ≃ B ×_P B with P = [∂D^{n+1}, C] and v the boundary of the identity. Over B, by the chosen face, this is the loop object Ω_B(P, v) in 𝒦/B, since slices create pullbacks. Here r is its structure map and d its unit.
- Its fibre over any point of B is the fibre of r_{x,y}, which is an equivalence by §2. So the fibre is terminal.
- So the reduction "given the cap, base change to points detecting terminality of these loop objects suffices" is correct.
- **L3.** This needs n ≥ 1, so that a point of B has poles. That is the prompt's range. Say so.

## 6. §§4 and 7

**§4.**
- The permutation action on the J-fold fibre power H_J over B is trivial after R, because RH_J → RB is an equivalence.
- It is injective, by inserting 1_E in coordinate i and dr elsewhere. If π moves i and π ≃ 1, then 1_E ≃ dr.
- So Sym(J) embeds in the kernel. The consequences hold: solvable kernels are excluded by J = 5, and finite kernels by a countable J. Countable powers exist because 𝒦 is presentable.

**§7.** The arrow-category example is right.
- R is evaluation at the source.
- C = (∅ → D^{n+1}) has no points and is not truncated.
- The structure violates item 6, as the prompt says. So it shows only that R's limit-preservation alone cannot finish §3.

## 7. For the owner and the filing

- **Record (i)–(iv) as lemmas from items 1, 3 and 5,** at argument level. Add L1–L3.
- **Status of the question.** It is open, and the remaining step is now one sharp statement:

  **(Canc)** *Do items 1–6 force cancellation of the counit e_H : ιRH → H on this one involution? That is: σ e_H ≃ e_H ⟹ σ ≃ 1.*

  Equivalently, the question is whether there is a model, satisfying descent, with an automorphism of order 2 invisible to R. This is the single step the response isolates, and it is general: it is independent of n and of C.
- **Reply to Anthony's offer.** A short message to the same research team fits better than a new request, because the line is advancing on one general step and not case by case.
  - The message should ask (Canc) in the form "does item 3 (descent, including over the loop S of §5) force σ ≃ 1 from σ e_H ≃ e_H, or is there a model of 1–6 whose kernel of π₀Aut_𝒦(X) → π₀Aut_𝒞(RX) has 2-torsion?"
  - It should mention that §4 forces a counterexample to embed every Sym(J), so a countermodel needs kernels that are infinite and not solvable.
- **No consequence for the kernel yet.** (T-hom-pt) stays primitive. Note that R sees only global globes. So the sufficient principle (R faithful on the homotopy category) is stronger than the prompt's "known" condition for ω-categories internal to an ∞-topos, which tests by U ⊗ Dᵏ with U a groupoid, and it does not follow from that condition.

Owner of the line: "Verify coherence for homwise Steiner diagrams".
