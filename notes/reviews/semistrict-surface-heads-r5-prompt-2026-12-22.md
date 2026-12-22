# Check of the round-5 prompt (semistrict surface, heads)

*2026-12-22, thread "Verify coherence for homwise Steiner diagrams". Object: `conjectures/answered/semistrict-surface-heads-r5-2026-12-22.md` as merged in PR 1534, by "Settle what the surface may identify". Collapse test and comparison with the spec, as `conjectures/README.md` asks. By hand; the few checker runs are named.*

**Verdict: not ready as merged. It had three collapses, one wrong counterexample and several inaccuracies. All are fixed in the prompt.** I found no collapse in the fixed version.

## 1. Collapses in the merged version

1. **Operations into a fixed object.** "In the target of each operation, X_i occurs only as …" allows a target in which no X_i occurs. So a : X → B is allowed, which makes X a sort over B in all but name. With d : X → Y `inv` and p : ⊤ → Y this is the round-4 collapse: (p ; d⁻ˡ) ; a is a point of every B. The same loophole let the source of an `inv` operation be a fixed object, against the prompt's own example.
2. **Cells into a coproduct.** Cell variables between any composites were allowed. With p : ⊤ → X, a cell between the two copies of p in X ⊔ X leaves no models. Descent gives disjoint coproducts, hence a point of 0.
3. **SUB on cells.** "The same for k-cells that satisfy the premise as k-cells" can be read as a condition on β ∘ α for α of level ≥ 1 only. At W = ⊤ it is then empty. Every 1-level cell β into L lifts to Sub(L; {1}), and SUB-mark makes ⟨β⟩ ▹ ι `inv`. Since ⟨β⟩ ▹ ι ≅ β, every cell between points is invertible. The spec's premise is at W ⊗ Dᵏ, which includes β at the points of W.

*Fix for 1 and 2.* The prompt now uses two classes of objects. *Pure* limit-type objects contain no fixed object but ⊤, apart from exponents. Targets of operations and cells, and sources of `inv` operations, are pure. This is the case t = ⊤ of spec §9.3 (PR 1532), where base parts are left out. Then X_i := ⊤ is a model with its marks. Models are closed under limits, and sources are accessible, so an initial model exists. Cone targets may contain fixed objects. The premise for SUB is written out.

## 2. Other rules compared with the spec

| Rule | Finding |
|---|---|
| BREP sources | homs were missing; added (`acc`) |
| BREP-mark | stated for operations only; now also for cells |
| FULL, SUB lifts of `inv` cells | said "cell", which could include maps; now cells between maps, k ≥ 1. SUB also lifts every `inv` β (SUB-cons) |
| Evidence | absent, but FULL's and SUB's actions meet their premises only by evidence (§3.7). Added as a definition, without the clock rule |
| Fib(S) | said the counit is `inv`. That would make every arrow cocartesian, so only fibrations with groupoidal fibres would remain. The spec means that the counit's naturality cells are `inv` and its components are pseudo squares. The spec's phrase "a counit marked `inv`" is explained only in its parenthesis and could mislead |
| DESC | (DESC-cc) was missing; added. (LIFT-inv) at every μ agrees with the spec |
| DES, Λ on cells, FULL-mark's domain ⊤, SUB-tail, DESC-univ, k-groupoidal objects | agree. No collapse found |

## 3. Item 5

- **The loop ℓ: right**, as in `r222-further-steps-check-2026-12-22.md` §1.
- **"≈ is too fine": the example was wrong.** It gave the pair a = (1 ; 1) ; 1 and b = 1 ; (1 ; 1). The associator a → b **is** ≈ to an identity, by clause (ii). Response 43's pair is d(a), d(b), with d the unary composite. (`kcheck` accepts the associator and a coherence d(a) → d(b).) Its argument also holds with D₀, since D₀ keeps ordinary strict values. The general statement was also garbled: (7) there is about all pairs in a context together.
- **"Plain labellings cannot prove conservativity" was too strong.** The two obstructions exclude the coarsest and the finest natural labels, not those between. `r222-full-kernel.md` §4.6 argues that a stable labelling sees only "a substitution instance of a tree coherence with identity image". That is not so: it can treat different tree coherences differently. Candidate: the least labelling containing ≈ in which coh_{Δ, p → q} has the label of 1_p whenever p, q are parallel, pure, over a pasting Δ, and already equally labelled. It joins d(a) to d(b) as (3) asks. It does not contain the interchange coherence, so ℓ is not obviously identified with 1. In a doubly degenerate Gray-category, that is a braided strict monoidal category, the associators and units are identities and the braiding is not. This suggests that ℓ stays apart, at least in low dimensions. Open: (3) in general, and (2) for Cone, where P(s) ~ P(s′) must be added for s ≈ s′. The prompt now says so.

## 4. Items 6 to 8

- *Item 6.* The summary now says which changes each action covers. DESC's is only for a fixed γ, and changes of Θ have no action yet. The sentence about "an associator after ι" had no meaning for points and was replaced.
- *Item 7.* The cancellation lemma was stated for an `inv` k-cell v and any i < k. It is proved for v of dimension i + 1.
- *Item 8.* Right. It now refers to all the conditions on Δ.

## 5. Form

It leads with the general theorem and has the small case only as the fallback. It has no paths or project history. I found nothing irrelevant: the coherent-action definitions are used by items 4 and 6 and by Q2.

## 6. For "Settle what the surface may identify"

- Correct §4.6 of `r222-full-kernel.md`: the label route is not closed. The candidate in §3 above needs an attempt in house.
- Spec §9.2 (CF-1): say that the counit's naturality cells are `inv`, not that the counit is.

## Final reading against the repaired descent rule (2026-12-22)

By the thread "Verify coherence for homwise Steiner diagrams", by hand, on the text after PRs 1607, 1609 and 1615. The (DESC) part of §2 was compared with spec §9.2 as repaired in PR 1605. The rest of the prompt was not re-tested.

- **Families.** κ_v is marked `inv` at every marked variable of dimension ≥ 2. With all of Γ = (x, y, f, g, α : f ⇒ g) marked and γ = ⊤, the datum with fibres BN, E_f = E_g = 1 and E_α the generating loop l has κ_α = l, which is not `inv`. Rejected. With fibres ⊤ ⊔ ⊤ and E_g the swap there is no E_α. Rejected.
- **Maps.** θ has `inv` comparison cells along every marked variable, at every μ. θ_α = z into B²N is rejected, and so is (0, 1, 0 → 1) : ⊤ → D¹ over a marked arrow.
- **Higher cells.** The same clause, in every dimension. At a partial μ, "cocartesian" is stated at every level, for maps and for higher cells, as in the spec.
- **One wording point, applied in PR 1615.** The mark on κ_v is now a step of the construction of Desc^μ and is stated as the judgment `inv`. The text had said "required to be invertible", which does not say what is marked.

**Verdict: READY.**
