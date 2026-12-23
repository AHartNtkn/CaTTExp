# Check of `product-comparison.md`: (C1′) is independent, and A × ⟦D¹⟧ is derivable

*2026-12-23, "Find what was smuggled into the kernel", at the coordinator's request. Read at main after PR 3017, with `descent-and-what-it-gives.md` §§1, 2, `collage-rule.md` §4, `ordinary-math.md` Theorem 6.4, and the descent rules on the sheet. Argument level.*

## 0. Verdict

| Claim | Verdict |
|---|---|
| §1: (C1′) fails in 𝒬, and the other rules hold there | **Holds.** Descent does hold in 𝒬 (§1). Two rules are missing from the list, and they hold too |
| §2, Theorem 1: P(A, I) ≃ A × I | **Holds.** Step 2 needs one more sentence on how descent applies to the inverted squares (§2) |
| §2, Consequences | right, because the function object is defined by A × X → C |
| §3: (C1′) stays, with (A1), as (prod) | **I agree**, for the reason given there and a second one (§3) |

## 1. Descent in 𝒬

This was named as a weak point. It holds, for these reasons.
- *Fibrations are pointwise.* The data (α, o, a, t, i) of a fibration live over p ↓ X, and commas are pointwise because I is constant. So a fibration over S in 𝒬 is a sequence of fibrations E_m → S_m with transition maps that commute with transport. These are the maps of fibrations E_m → E_{m+1} over S_m → S_{m+1}.
- *The base is pointwise.* Pseudo pushouts are colimits, and S ⊗ I is pointwise.
- *Level 0.* In each degree glue F_B, F_C and e. The transition map from degree m to m + 1 is a map of fibrations between two fibrations over S_m: the glued one, and the base change of the next one. By level 1 in Cat_ω it is given by the transition maps of F_B and F_C and a cell σ, and σ is the naturality of e. Level 1 has to be available for a fibration that is not given as glued, such as this base change. The rule says so.
- *Coherence.* There is nothing more to choose. ℕ is free on its successor steps, so a sequence is given by its one-step maps.
- *Levels k ≥ 1* are the same argument for maps and cells.
- *The cartesian images* are the same with the other comma.

Two rules are not on the list of §1 and should be added. Both hold.
- *The first-or-last rule with (nat), (nat-β).* 𝒬 is presentable and biclosed, so first and last structures exist. (nat) is the argument of Theorem R in 𝒬^J = Fun(ℕ, Cat_ω^J), where ⊗ is computed at each vertex of J.
- *Coherences over trees* hold because a constant shape in a gap acts degree by degree.

The counterexample itself is right. A = W = y(1) is a set, P(A, W) = y(2) and A × W = y(1), and there is no map y(1) → y(2).

## 2. Theorem 1

**Step 2, the inverted squares.** The text says "over the inverted squares it says that h commutes with transport". The two descent rules are stated for S ⊗ I and for pseudo pushouts, so one has to see P as built from these. It is:
- Let K := [I, A]. The square with a cell of type ≡ is a pseudo pushout of two paths of length 2 along their composites: C′ = (I ∨ I) ⊔_I (I ∨ I). The lax square is C = I ⊗ I. So P is the pushout of A ⊗ I and K ⊗ C′ along K ⊗ C.
- A fibration over K ⊗ C is described by (DESC-lax) used twice, over K and over K ⊗ I. Its data are four fibrations over K, the maps along the sides, and one lax cell. Over K ⊗ C′, by (DESC-po), it is the same with a cell of type ≡.
- So a fibration over A ⊗ I extends over P exactly when that cell is invertible, and then in one way. For maps of fibrations the extension asks nothing more. The cell is the comparison of h with the transports along the generic arrow K ⊗ I → A, so the condition is that h is a map of fibrations. That includes the 2-cells of A, since K contains them as arrows between its points.

**The rest of step 2** is right.
- E exists: it is the base change of the target projection [I, A] → A along P → A.
- In "h₀, h₁ with h₁ ≡ tr ∘ h₀", the pair determines a map only if tr ∘ h₀ is a map of fibrations. Here tr is one, because F lives over P. Over A ⊗ I it would not be, and the step would fail. That is where the inversion is used, and it is worth saying.
- [I, A] with the target projection is the free fibration on 1_A, so h₀ is a map A → i₀*F over A. The argument works in every context, as Lemma 1 asks.

**Step 3.** The comparison E → (crossing arrows of A × I) is a map of fibrations that fixes the generator e, so it is the identity of [I, A]. ✓

**Step 4** uses (COLL′), and so (gen). That is allowed, since (gen) is on the list. The theorem therefore depends on (gen), which should be said in its statement.

**In 𝒬 the theorem is true**, as it must be: I is constant, so P(A, I) is pointwise.

**Consequences.** "For a family over a groupoid V take A × V for A" is right only because the function object is defined with ×. A family of arrows is then a map A × (V ⊗ I) → B, and V ⊗ I ≃ V × I. If the function object were defined by multimaps with inverted mixed cells, the object to use would be P(A, V), and P(A, V) ≃ A × V is (C1′) again. The definition should be cited there.

## 3. Should (C1′) be in the kernel?

The questions of standard 14:
- *Does it give a wanted result?* Yes: functions of two arguments are functions on pairs, already for two sets. By §1 it is not available otherwise.
- *Does it exist only because of an earlier choice?* That choice is ⊗ for two arbitrary objects. If ⊗ were allowed only with a shape on one side, there would be nothing to compare, by Theorem 1. But then the object of functors with lax transformations, A\C for a variable A, would go, and so would functors of two variables with directed interchange. Both are wanted. Once ⊗ is there for all objects, a user has two notions of a function of two arguments, and for sets they must agree. So the choice stands, and the comparison comes with it.
- *Is it a special case of a better rule?* It is the case n = 2 of (prod), which has (A1) as n = 0. The other cases follow.
- *Is a smaller rule enough?* Perhaps the case of two groupoids. The function objects of the two kinds have the same objects by that case, and the same arrows by Theorem 1. To conclude for all A and W one has to go on through all dimensions, and I have no finite argument for that. It would also be a rule with an extra condition, so (prod) is the better statement in any case.

## 4. For the author

1. Add the two rules of §1 to the list, and the reason why descent passes to sequences (level 1 for fibrations that are not given as glued).
2. Add the presentation of C′ as a pseudo pushout to step 2, and say where the inversion is used.
3. Say that Theorem 1 uses (gen).
4. Cite the definition of the function object in the first consequence.
