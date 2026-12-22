# Independent check: cut one from fibrewise localisation

*2026-12-22, by "Verify the repaired inner interchange proof", at the coordinator's request. The objects are three notes of the revised round-six answer: `invertibility-cores-exactness-r6-revised.md`, `-remaining.md` and `-localisation.md` (commits up to 6f45371b). By hand, argument level. Their finite script passes. The companion notes `-outgoing` and `-absorption` are checked by "Extend classifiers and fibration colimits"; I use their results (1), (2) and the outgoing-comma calculation as given.*

## 1. Verdict

**The three notes are CORRECT, given the companion notes.** At cut one, the comparison (4) implies all four comparisons, and (4) holds with fibrewise localisation. In our kernel cut one then holds **conditionally**: (P) is not enough by itself, the test of mixed cells on globes is needed as well (§4). The core term is finite.

Notation: A = [I, T], B = T × T with a crossing in Y that is invertible at points, h : A → B. Subscripts say which entries are pulled back to X.

## 2. (4) ⟹ (5) ⟹ everything (`-remaining` §§1–2)

- *(4) ⟹ (5).* Correct. The target projections of B_{XT} and B are cocartesian, so item 7 gives Q₂(B_{XX}) ≃ B_{XT} and Q₂(B_{TX}) ≃ B. The rest is commuting two coequalisers.
- *The section.* Correct, and slightly more holds. By (5), Map_{/B}(B, A) is the equaliser of two maps between copies of Map_{/B}(B_{XT}, A), which is contractible because h_{XT} is an equivalence. So the section l is unique.
- *lh ≃ 1.*
  - Lifts of hj : T → B through h form a contractible space, by the same argument on T = Q(X), since over X the first endpoint is q. So lhj ≃ j over T × T.
  - r = lh is over T × T, so it fixes the off-base side of a universal cell. The image under t of its filler is the image of the old one, by hr ≃ h. As t reflects invertibility of principal cells of globes, the new filler is invertible at groupoid parameters. For pseudo families the point test gives it uniformly.
  - So r preserves universal cells, and it agrees with 1 on j. Hence r ≃ 1. In the kernel this is the free property of the outgoing comma (DJ_L) and does not need the separate uniqueness proof of `-outgoing` §2.
- *Monicity.* Correct. The pullback of h along the constant arrows Y → V is T → T ×_Y T.
- *The four comparisons.*
  - c_{V ×_{Y₁} X} is (4).
  - c_{T ×_{Y₀} V} is item 7 along a target projection.
  - c_T is Q of X ×_Y T ≃ X, compared with T ×_Y T ≃ T.
  - c_X comes from `-absorption` §6 and (2).
- *§3, §4.* Correct. The example over B²ℕ refutes only the use of item 7 for the source projection, as the note says.

## 3. (4) from one outgoing comma (`-localisation`)

**The retraction, §1: correct for arbitrary parameters.** Over a generic parameter, (w, (z, x, f)) with z = u w goes to the identity arrow at u w. Back, (w, g : u w → z, (z, x, f)) goes to (w, x, f ∘ t(g)).
- Composition of lax arrows with a generic parameter exists, by the composable-edge pushout.
- f ∘ t(g) is invertible at points because t passes L₁. The restriction V is full on all cells, so this is all that has to be checked.
- The composite is the identity by the unitor.
- *Naturality.* For the shift with cocone path c, L(i) sends (w, g) to (i w, g c⁻), and f t(g c⁻) is f t(g) transported along c. So the retraction is a map of the two parallel pairs and of the cocones, and (4) is a retract of (6).

No use is made of P → T being a fibration, and no use of (P).

**The two inputs, §2, in our kernel.**

| Input | Source in the kernel | Status |
|---|---|---|
| Outgoing comma of any q : X → T is the free fibration, for preserving maps | DJ_L and DJ-cocart_L (spec §9.4), read for a general map in place of a point (`universe-classifiers-higher.md` §2.3 step 2) | derived, sketch |
| E ↦ U_T E ×_T P preserves this coequaliser of fibrations, for an arbitrary P → T | §3 of the source-variable response, from (LOC-fib) | follows |

For the second, each premise of (LOC-fib) is met. The marking w is the family of lifts of the arrows of the index graph with T fixed. It is vertical (ν). It is stable under transport in T, because both routes lift one composite in T × J (τ). The clause "for every a : X → C, the comparison is `inv`" is stated for arbitrary a, so it applies to p : P → T. The functoriality clause gives the universal property among preserving maps. The pushout presentation of the parallel pair uses one coproduct and one span, so M → T × J is a finite DESC₀ gluing.

So T = Q(X) in the slice gives L(1_T) = colim in Fib(T), and (6) follows. The researchers are right that round six's items 6 and 7 do not state this. **(LOC-fib) is a rule of our kernel, so the gap they name is not a gap for us.**

## 4. Cut one in our kernel

**What it depends on.**
1. *The point test (P)*, for the pseudo families in `-absorption` §§2 and 5 and in the final reduction.
2. *The mixed-cell test:* W ⊗ I → Z extends to W × I if it inverts the mixed cells of the *groupoid-parametrised globes* of W. This is an open assumption in item 3 of the cores prompt. The kernel's (MIX-intro) tests every parameter. `-absorption` §5 needs the globe form: reflection of invertibility by t is proved only on globes, and T has no known bound, so Lemma A of `truncation-from-homs.md` does not supply it. Together 1 and 2 are (GLT).
3. (LOC-fib), DESC and DJ_L, as above.
4. The construction of X by INIT, and L₁(t), as the cores line already has them.

*Later the same day:* item 2 can be replaced by the relative mark on t (`globe-tests-check-2026-12-22.md` §6), so (GLT) is not needed.

So the answer to "given (P)?" is: **not from (P) alone, by this proof. From (GLT), yes**, at sketch level. The step to look at for removing item 2 is only this one: a lift g : q x ⇒ z over a generic W whose image in Y is constant is invertible.

**Is it finite?** Yes for the term, and yes for the proof as far as I can see.
- T is one graph colimit of one INIT object over ℕ × Y. The localisation is used for one finite diagram. The iteration i^n is ℕ-recursion. The bar resolution and presentability in §§3–4 of the source-variable response are not used.
- *The family of globes over ℕ is not needed at cut one.* One can take A₀ := Core(Y), points only. `-absorption` uses A₀ only to lift points. In the final reduction, let W → Y pass, and let M = T ×_Y W, a mono.
  - Its homs are those of W, since h is an equivalence.
  - Let a pseudo family K × I → W start in M. Its image in Y is invertible at points, so by (P) it is constant, and its end lies in M too.
  - So M → W is a cocartesian fibration, and it contains the points.
  - By the points-only gluing lemma (`truncation-from-homs-points-only-check-2026-12-22.md` §5), M ≃ W.

  This removes the two inputs that round six assumes about 𝔻 → N, at d = 1. A second reading is wanted.
- What does not exist yet is the written kernel term for the lifting rule.

**Consequence.** Given (GLT), Sub(Y; {1}) has a finite term with its lifting rule. This removes no rule yet, since SUB is needed for the other profiles.

## 5. Cuts d ≥ 2

Three things stop the argument as written.
1. *Boundaries.* Q([∂Dᵈ, X]) → [∂Dᵈ, T] is not proved. At d = 1 the boundary is two points, and the proof treats them as two independent variables. For d ≥ 2 the boundary contains arrows of T, which have to be replaced by arrows of a stage.
2. *The constructor.* Absorption uses a constructor on a single arrow with two given ends. The higher one takes a whole d-boundary at a common grade.
3. *The retraction.* It composes the crossing with t of an arrow, which is invertible because t passes L₁ *and* the crossing is an arrow. For d ≥ 2 the test cell is a d-cell, and base change is along V → [∂Dᵈ, Y].

**A route for 1 [suggestion, not proved].** With (LOC-fib) the obstacle looks smaller than the notes say. The colimit lemma gives [I, T] as a double colimit of the commas D(q, q), for any graded sequence. What is left is to compute arrows q x → q y of T as the colimit of the arrows i^a x → i^b y of X at a common grade. That is encode–decode: form these colimits as fibrations over X (allowed by (LOC-fib) with an ℕ-indexed family), descend them to T along i, and compare with the free fibration on x. If this works, it gives (b) for arrows, and then for ∂Dᵈ by iterating on homs. After that, 2 and 3 could be tried in the hom between two stage points, where a d-cell is a (d−1)-cell.

So the prompt's question should be asked again with fibrewise localisation added to its items. That is our kernel, and the general form may then have a positive answer.

## 6. Owners

- Everything in §§4–5, the second reading of A₀ := Core(Y), and adding fibrewise localisation to the request: "Get the groupoid core by comprehension".
- (GLT) and (P): "Verify coherence for homwise Steiner diagrams" (S82).
- `-outgoing` and `-absorption`: "Extend classifiers and fibration colimits".
