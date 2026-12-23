# Two finite operations that give back the core and the tests at points

*2026-12-23, ledger E28. Thread "Check the strict inner interchange proof". Argument level, **unchecked**. Proposals, not rules. They answer O2–O4 of `without-fibration-types.md` §5. I = ⟦D¹⟧, [I, X] is the lax cotensor.*

## 0. Outcome

| Wanted result | Operation that gives it |
|---|---|
| The core of an object is a groupoid | **(susp)**: the hom of a suspension ΣY between its two poles is Y |
| A map is an equivalence if it is one on points and on homs between points. From it: (EQ-pt), (INV-pt), and (T-hom-pt) up to one computation | **(eq)** |

Both are operations over a context. They bind nothing, have no computation rule, and mention no fibration. With them, neither (G-abs) nor (wh) is needed.

## 1. (susp)

Let ΣY be Y ⊗ I with its ends collapsed to s and t, a finite initial model. Let φ̂_Y : Y → {s} ×_{ΣY} [I, ΣY] ×_{ΣY} {t} be the transpose of Y ⊗ I → ΣY.

```
(susp)   arity:  Y : ⋆        type:  Inv(φ̂_Y)
```

*Example.* For Y = ⟦Dⁿ⟧ it says that the arrows of ⟦Dⁿ⁺¹⟧ from its source point to its target point form ⟦Dⁿ⟧.

*What it gives.* This is Lemma 2 of `collage-rule.md` §8.1, whose proof used transport and descent. Nothing else in the proofs of the rules for Core uses them. So with (susp) as an operation these are proved again: (MIX-refl), **(CORE-tail)** and **(CORE-grpd)**, and (O-init-g) at k = 1. I recomputed this from `derived-rules.toml`. (CORE-tail) at the inner gaps also needs Lemma A1, see §2.

*Why something is needed.* The proof that a cell a of Y is invertible, given that its Gray square with I is, has to map Y ⊗ I to an object in which a can be recovered. ΣY is that object. I found no other one that the remaining rules can describe.

*If a finite notion of transport comes back* with descent over ΣY, then (susp) is derived again and can go.

## 2. (eq)

> **(E)** Let f : P → B be a map. Suppose that
> 1. at a generic point b of B, the fibre P_b is contractible;
> 2. at generic points x, y of P, the map Hom_P(x, y) → Hom_B(f x, f y) is an equivalence.
>
> Then f is an equivalence.

This is the usual theorem that a functor is an equivalence if it is essentially surjective and fully faithful, with full faithfulness read at pairs of points.

As an operation, with FULL holding the two premises:

    F := Full(B; b. Inv(P_b → ⊤)),      H := Full(P × P; (x, y). Inv(Hom_P(x, y) → Hom_B(f x, f y)))

```
(eq)   arity:  P, B : ⋆,  f : P → B,  s : B → F,  ι s ≡ 1,  t : P × P → H,  ι t ≡ 1
       type:   Inv(f)
```
If FULL changes, (E) can be stated with its two premises at generic points instead.

*Sound in Cat_ω.* Premises 1 and 2 say that f is essentially surjective and induces equivalences on homs.

*It is not derivable* from the rules that remain without (G-abs), by the map (∅ → ∅) → (∅ → ⊤) in the model of `without-fibration-types.md` §3.

**What it gives.**
- *(EQ-pt).* Let v : J → W be fully faithful, and let a generic point w lift. Full faithfulness gives 2. v is monic, so J_w is monic over ⊤ and has a point. So it is contractible, which is 1. ∎
- *(INV-pt).* From (EQ-pt), by `collage-rule.md` §5, Proposition 3. That proof uses no transport.
- *Lemma GM.* A monic map m : M → U to a groupoid is fully faithful: M is a groupoid too, and the comparison [I, M] → M² ×_{U²} [I, U] is M → M ×_U M. So GM is a case of (EQ-pt). ∎
- *Lemma A1, and the source clause on the right.* From GM (`g-abs-uses.md` §3). This was the last use of (G-abs) with a proof. **So (G-abs) can go without (wh).**
- *(T-hom-pt), up to the computation in step 2.* Let n ≥ 1, and let Hom_C(x, y) be `trunc (n − 1)` at generic points. C is `trunc n` iff d : [⟦Dⁿ⟧, C] → [⟦∂Dⁿ⁺²⟧, C], f ↦ (1_f, 1_f), is an equivalence. Apply (E) to d.
  1. *Fibres.* d is a map over C × C, by the poles. Over (x, y) it is the same map d for the object Hom_C(x, y), one dimension down. That one is an equivalence. So the fibre of d at a generic point is contractible.
  2. *Homs.* Let u, v be points of [⟦Dⁿ⟧, C], with poles x₀, y₀ and x₁, y₁, and K := Hom_C(x₀, y₁). A map from u to v consists of two arrows, x₀ → x₁ and y₀ → y₁, and a cell with values in K. d acts on it through the map d for K, one dimension down, which is an equivalence. This is the analogue of Lemma 3 of `inner-gap-without-globes.md`. The proof there uses descent over I. For globes it should be a finite computation with the shapes I ⊗ ⟦Dⁿ⟧ and I ⊗ ⟦∂Dⁿ⁺²⟧, for each numeral n. **I have not written it out.**

  The route through (W) and Lemmas D⁺, D⁻ is not needed.

**Is (E) one rule for both (EQ-pt) and (W)?** It gives (EQ-pt). It gives (W) when B is truncated, through (T-hom-pt). It is not visibly enough for (W) in general, since premise 2 for a map of groupoids is again a statement about contractible fibres, one level up. No wanted result needs (W) in general, so this is not a loss.

**What it does not give:** Lemmas D⁺ and D⁻, tests of cells over a groupoid, and what rests on them: the k-cores for k ≥ 2 and the inner gaps for k ≥ 2.

## 3. (CONN)

No result that keeps its proof uses (CONN). Its uses were the certificate for Y → ⊤, (EQ-pt), Lemma GM in its old proof, the k-cores and the inner gaps for k ≥ 2. So for now it serves nothing that is proved.

*The repair in* `reviews/derive-connections-check-2026-12-23.md` *§7.* I read it. In the old kernel the argument is right: FULL with lifts in every gap gives the statement (P), and the lift of the universal arrow (V, I, Y ▸ V ⊗ I ⊗ Y) is a section of ι. The wider form of (FULL-lift) is sound for the reason given there. But the argument needs Lemma 1 of `derive-connections.md` and Lemma E, so (FIB-tr), (tr-cc) and DESC₁. They leave. So **the repair does not derive (CONN) in the new kernel**. Lemma E is even false in the model of `without-fibration-types.md` §3.

*The marks for A × I in `k-core-inputs.md` §5, Step 1*, have the same gap. That section rests on descent and leaves with it. The gap is marked there.

## 4. Open items

| Item | Owner |
|---|---|
| Independent reading of §§1–2 | requested from the coordinator |
| The computation in step 2 of (T-hom-pt) | this thread |
| The form of (E) and its place next to FULL | this thread, with "Make the kernel uniform in CaTT style" |
| Is min : I × I → I wanted? If so, (CONN) or a derivation of it | "Make the kernel uniform in CaTT style" |
