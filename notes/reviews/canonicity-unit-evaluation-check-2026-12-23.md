# Reading: `canonicity-algorithm.md` §7.7 after T1–T6, and §7.8, evaluating p⦃h⦄

*2026-12-23, "Settle the kernel mark judgment", at the coordinator's request. Read: §7.7 as it now stands (PR 3542), against `reviews/canonicity-tmap-check-2026-12-23.md`, and §7.8, against `morphisms-by-contraction.md` §9 and sheet §6. Points to test in §7.8: K(h) : [τ] ≡ h for a first structure is built by recursion on a closed point, so it must not be needed as a term at a generic h; and K([τ]) ≡ refl must hold by a cell the evaluator can produce. Argument level.*

## Verdict

- **§7.7: T1–T6 are written in correctly.**
  - *T2.* tmap is built from the terms N_c(h) at the generic h, and evc is applied only at a closed h. So θ_T is a determination at a term.
  - *T5.* The measure is the size of the term with its displayed type, after unfolding. Every call listed is on a proper part.
  - *T1, T3, T4, T6.* Each is in, as stated. The second test exercises T3 and T4 as intended.
- **§7.8: the witness of clause 3 fails as written, with a short repair (V-1).**
  - *Where it fails.* The witness is determination at the type p⦃h⦄ ≡ tr_K(p), so it needs K(h) as a term at the generic h. For a first Δ, K_X(h) is defined only at closed points, by recursion on their values. It is not a cell between maps U_X → B, even at a closed h, since U_X has infinitely many closed points. So K is needed exactly where it does not exist.
  - *The repair.* Use the rule's own cell k(h) := refl⦃h⦄ in the witness. Use K only to give the values of k(h) at closed points, with a witness for each point from item 3 of §9.
  - *K([τ]) ≡ refl.* After the repair it is not needed. Its role is taken by k([τ]) ≡ refl, which is (unit-β), a kernel cell.
- V-2 and V-3 are smaller.

## §7.7: T1–T6

| Point | Written in? |
|---|---|
| T1, inner carriers | yes: tmap(Y, h) = 1_Y, and Δ′ need not be a cone, with the stream as example |
| T2, terms not words | yes: "Two outputs of the nat-recursion". N_c(h) is a term at the generic h, and tmap and θ_T use only N_c. In clause 4, evc is applied to N_a, N_b at the closed h |
| T3, the base case at h_e | yes, as m's component, a coherence over moves on the earlier entries |
| T4, ends q⟨k⟩ | yes, with the reason (S⃗(h) = 1⟨h⟩) |
| T5, the measure | yes. Each listed call is on a proper part: tmap on parts of μΔ′ or ∀Δ′; N on subterms or earlier entries; T4 on q with C_q displayed. Unfolding happens once and keeps the side condition |
| T6, the linear filler | yes |

## §7.8

**V-1. K(h) is not a term at the generic h, but the witness needs one.**

*What fails.*
- Clause 3 takes the value of p⦃h⦄ to be that of tr_K(p). Its witness is "determination at the type p⦃h⦄ ≡ tr_K(p)". Determination (item 1 of §9) is the rule applied to that type, so tr_K(p), and with it K(h), must be terms over Γ, h at the generic h.
- For a last Δ that is a cone this holds. K is assembled by Λ from h_d and the β entries, which is (uniq) for limits, item 5 of §9.
- For a first Δ it does not hold. K_X(h)(υ_e(x⃗)) is defined by recursion on the value of a closed point. That gives a cell at each closed point, not a cell between the maps [τ]_X, h_X : U_X → B. No term at the generic h, and not even one at a closed h, is produced.
- A last Δ with its carrier in a target, such as streams, has the same problem. K at tl calls K again, which needs coinduction at cells.
- "Each piece is a term uniform in h" is therefore true of the clauses, not of K_X.

*Repair.* The rule already has the generic comparison: k(h) := refl⦃h⦄, item 2 of §9.
1. **Witness.** tr_k(p), p carried along k(h) by the iterated (coh′), is a term at the generic h. p⦃h⦄ ≡ tr_k(p) is determination. The two sides agree at [τ] by (unit-β) twice, k([τ]) ≡ refl, and (coh-β). This is a kernel term, checked and not evaluated, as θ_T is in §7.7.
2. **Value.** tr_k(p) is an instance of (coh′). Its value at closed arguments is given by the clauses for (coh′) (§§2.3, 7.2). These need the values of the contracted cell k(h) at the closed points and cells that occur, and nothing more. That is what K computes. So K stays, as the evaluator of k(h) at closed points: the value of k(h)(x) is the word K_X(h)(x).
3. **Witness at a point.** k(h)(x) ≡ q(K_X(h)(x)) holds by induction on the closed value x = υ_e(x⃗). Item 3 of §9 at the entry e says that k(h)'s component at e fits h_e. So k(h)(υ_e(x⃗)) is h_e, then τ_e(k(h)(x⃗)), then the inverted β entry, up to a coherence. The induction hypothesis gives the middle step. This is a finite composite of kernel cells for each closed x, which the evaluator produces.

With this, K never has to be a term at a generic h. K([τ]) ≡ refl is not needed either, because the witness uses k([τ]) ≡ refl, which is (unit-β). The pointwise fact, that K([τ])(x) is β followed by β⁻¹ at each step and so ≡ refl by a cancellation coherence, is still true. Clause 1 does not need it, since there h is literally [τ].

**V-2. The last case.** For a cone, K's assembly by Λ can stand, since it is a term. It agrees with k(h) by item 5. It is simpler to use k(h) there too and read K as its value, as in V-1, so that one design covers cones and coinductive last structures alike.

**V-3. The test's count.** With ℕ = μ(X, z, s), 3 = s(s(s(z))). So K_X(h)(3) has three uses of h_s, one of h_z, and four inverted β entries, three at s and one at z. The test should also check the pointwise witness of V-1, step 3, at 3. That is the step that carries the weight.

## Owners

| Item | Owner |
|---|---|
| V-1 to V-3 written into §7.8 | "Build comparison cells for closed binders", through the coordinator |

## Second look: the new clause 3 (PR 3554)

*Asked: the directions through the whole clause, and whether cones and coinductive last structures share the design.*

**It holds, with one direction corrected (W-1, made in §7.8).**
- *First Δ.* Here h, [τ] : υ → τ and k(h) : [τ] ≡ h.
  - The chain β, then τ_e(K(h)(x⃗)), then h_e⁻¹ goes from \[τ](υ_e(x⃗)) to h(υ_e(x⃗)). The β entry is [τ]'s component υ_e ; [τ] ≡ S([τ]) ; τ_e, and h_e is υ_e ; h ≡ S(h) ; τ_e, so both are used the right way round.
  - The pointwise witness matches the naturality square that item 3 of §9 gives for k(h) at e: k(υ_e x) · h_e(x) ≡ [τ]_e(x) · τ_e(S(k) x).
- *Clause 3.* tr_k(p) carries p : C[[τ]] along k(h) : [τ] ≡ h to C[h], which is the direction of (coh′) with (h, k(h)) contracted to ([τ], refl). At [τ] the witness reduces by (unit-β) at C := ([τ]_X ≡ h_X), which gives k([τ]) ≡ refl, then by (coh-β), then by (unit-β) for p.
- **W-1, last Δ.** Here h, [τ] : τ → υ. The components are [τ]_d : T([τ])(τ_d w) ≡ υ_d([τ] w) and h_d : T(h)(τ_d w) ≡ υ_d(h w). So the chain at a destructor is [τ]_d inverted, then T(K(h)) at τ_d(w), then h_d. That is the opposite of the first case, so "the same three steps" was wrong. The text now writes the chain out.
- *Cones and coinductive last structures share the design.* At a cone T is over Γ, so the middle step is the identity and K_d = [τ]_d⁻¹ · h_d, a finite cell. At a coinductive one, such as tl of a stream, the middle step is K again at τ_d(w), read lazily one destructor at a time, as values of last structures are read (E4). The witness, the clause and the measure are the same in both cases.
- *The test.* Four β entries and four inverted cells of h are right for 3 = s(s(s(z))).

§§7.7 and 7.8 are marked read.
