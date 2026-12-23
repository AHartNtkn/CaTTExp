# FULL, Inv(Y), Map^cc and the cores in a kernel without marks

*2026-12-23, ledger S101 (and S93). By "Get the groupoid core by comprehension", for "Decide whether the kernel needs marks". This reads `kernel-without-marks.md` (design (P): a cell type t ≡ u, |·|, (ind), (inv)) against chapter 6 §§6.8–6.10 and the uses of `inv` in chapters 6–9. Argument level, unchecked. It also reads spec §6.8 "Object marks as tests" (PR 2524).*

## 0. Summary

- **FULL needs (FULL-lift) in (P), and §1.2 of the design leaves it out.** Without it Full(L; x. Π; z) is only the limit L ×_… Π, and Inv(Y) becomes the pseudo version, which is not the full sub-object (`full-subobjects.md` Theorem 1). With (FULL-lift) restored, every present use goes through.
- **At which properties is FULL used?** Every present use has the form Π = Inv(c₁(x)), …, Inv(c_n(x)), or a certified fibration structure. So in (P) FULL can be stated at **finite lists of Inv(c_i(x))**, with z supplied by Theorem 3.2, plus certified fibration structures. A general telescope with a property proof z is more than any use needs.
- **The "strange power" cannot go, and it is not FULL's.** For t : a → b between points of Y, [Inv t] := Full(⊤; x. Inv(x ; t)) is the fibre at t of the mono Hom_{Core(Y)}(a, b) → Hom_Y(a, b). Core is a limit term (§6.9), so this object exists without FULL, in (M) and in (P). It is a fibre of an inclusion of hom objects, not a reflection of judgments. In (P) it is also a pullback of the ≡-labelled limit along (a, b), with a second ≡-entry for |c| ≡ t. To remove it one would have to remove the core or ≡-labelled limits. Both are needed.
- **What gets simpler.** S93's occurrence condition becomes unnecessary, because pr(q) names the point. FULL-mark's syntactic matcher (bracketing, identity last factors, S66(c)) goes. The property certificate of Inv is Theorem 3.2. The invariance of FULL along `inv` cells is (ind).
- **What a mark did that (P) does not:** decide the premise of FULL-uni and (CORE-uni) by search. In (P) the elaborator writes the data. Infinite towers are not used by anything in chapters 6–9 (the clock is gone).
- **PR 2524's "Object marks as tests":** correct as far as I can see, with one point to state (§4).

## 1. FULL in (P)

The design's §1.2:
```
Γ, x : ⊤ → L ⊢ Π(x) a telescope,   Γ, x, π, π′ : Π(x) ⊢ z : π ≡ π′      ⟹  Full(L; x. Π; z),  ι
q : ⊤ → Full                                                             ⟹  pr(q) : Π(q ; ι)
h : W → L,   Γ, w : ⊤ → W ⊢ π : Π(w ; h)                                 ⟹  ⟨h; π⟩,  ε : ι ∘ ⟨h; π⟩ ≡ h
```
1. **(FULL-lift) is missing and is the whole point.** What FULL adds over limits is that its cells are *all* lax cells of L between selected points. The kernel cannot get this from limits: Inv(Y) is not a marked cotensor of Y for any shape (`full-subobjects.md` §1, Theorem 1, Agda-checked). So the design must keep
   ```
   u, u′ parallel k-cells of 𝒦(W, Full), α : ι·u → ι·u′   ⟹   ᾱ : u → u′,  E_α : ι·ᾱ ≡ α
   ```
   in both cell types: for α : ι·u ≡ ι·u′ the lift is in ≡ as well. That is (LIFT) for → and for ≡, which the design's §1.1 already states for the other formers. η, the lifts between ⟨–⟩'s and uniqueness are then derived as now (§6.8, "Derived cells").
2. **pr and ⟨–⟩ need a comparison.** pr(w ; ⟨h; π⟩) and π are both in Π(w ; h) up to ε. Since z makes Π a property, the comparison is z transported along ε by (ind). So no new rule is needed, but it should be stated so that nothing computes.
3. **z entry by entry.** Later entries of Π depend on earlier ones. So "π ≡ π′ entry by entry" is a cylinder over the telescope, as in (CYL-ind), not a list of separate ≡-cells. At Π = Inv(c) this is Theorem 3.2 as it stands.
4. **Which Π are used.** Every FULL in the spec and notes:

| Use | Π in (P) |
|---|---|
| Inv(Y) := Full([⟦D¹⟧, Y]; x. (λ ∘ x) inv) | Inv(λ ∘ x) |
| Ps(Y) | Inv(□_{λ ∘ x}) (design §4) |
| lim^{pt} (LIM-pt) | Inv(λ_v ∘ x) |
| Map^cc_C(E, E′) := Full(Map_C(E, E′); i. κ_i inv) | Inv(κ_i) |
| V_d(C) := Full([⟦Dᵈ⟧, C]; θ. (λ ∘ θ) inv) (`linv_p`) | Inv(λ ∘ θ) |
| object-mark tests (§6.8, PR 2524) | Inv(κ_{C(x)}), Inv(ρ), Inv(ι_{V_d}) |
| the interval formulas in `eq-pt-derivation.md` §4, V := Full(I × D; (d, f). ρ_d f inv) | Inv(ρ_d f) |
| (Ends), `collage-rule.md` §4.1 Lemma 4 step 3: F := Full(I; b. c(b) inv), c(b) : (⊤_b ×_I ⊤₀) ⊔ (⊤_b ×_I ⊤₁) → ⊤, a map whose domain depends on b (added 2026-12-23, `reviews/full-mark-2026-12-23.md` §7.4) | Inv(c(b)) |
| Full(B; b. E_b trunc n) | Inv(κ_{E_b}), Inv(ρ_{E_b}) |
| FULL at `cocart`, `cart` | the fibration structure, with its property certificate (`property-certificates.md` §4.1, argued) |
| ⟨–⟩ of gap-marked maps | Inv(□) (Lemma M of `object-mark-certificates.md`) |

So FULL can be stated at finite lists of Inv(c_i(x)), with z := Theorem 3.2 componentwise and no z premise, plus certified fibration structures. This is closer to the present rule (marks in ms) and needs no check that an arbitrary telescope is a property.

## 2. The strange power

The kernel review (`reviews/kernel-smuggling-review-2026-12-22.md` item 2) found that FULL makes a mark statement an object, and S93's occurrence condition does not stop it: Full(⊤; x. (x ; t) inv).

**This object exists without FULL.** Let t : a → b be an arrow between points of Y. Core(Y) has the same points as Y, by (CORE-uni) at a point. On homs, ι : Core(Y) → Y gives a mono Hom_{Core(Y)}(a, b) → Hom_Y(a, b), where Hom is the pullback of the lax cotensor. Its fibre at t is contractible when t is invertible and empty otherwise. That fibre is [Inv t]. Core(Y) is a limit term (§6.9), so [Inv t] is a finite limit of limit terms. For a k-cell t between maps, use the core of the hom object in which t is an arrow.
- In (P) the same object is the pullback of the ≡-labelled limit {(p, q, c : p ≡ q)} along (a, b), with one more ≡-entry d : |c| ≡ t.
- So the power comes from having a notion of invertible cell together with limits and the core. It is not about FULL. Removing it would mean removing ≡-labelled (marked) limits or the core. The marked cotensor is needed for (CF-1) and DESC, and the core for (G-abs) and the k-cores.
- It is harmless for standard 5. No object classifies statements. Each [Inv t] is a fibre of a fixed map between fixed objects. The text of §0.2 and §6.8 (PR 2444) can say this instead of "FULL turns a mark statement into an object", which suggests a power that FULL alone has.

## 3. The cores and the uses of `inv` in chapters 6–9

| Place | Today | In (P) | Change |
|---|---|---|---|
| Core(Y), all-marked lim(Y → (Y⊗I)/I ← I\ᵐ(Y⊗I)) | all entries `inv`, the marked residual | all entries ≡; the residual's mixed cells ≡-data (Lemma M) | none in substance |
| (CORE-uni) | premise: (h ∘ α) inv at a generic 1-cell | premise: a term Inv(h ∘ α) over Γ, X, α | the elaborator writes it |
| (CORE-cons), (CORE-η), (CORE-tail), (CORE-grpd) | conclude marks | conclude Inv-data, ē : f ≡ g | none |
| `grpd_k` datum, (GRPD-intro), use_k | ε inv; substitution at u_C | ε : d ∘ s ≡ 1; the same substitution | none |
| T_k and its lifting rule | built from Core, pullbacks, a pseudo coequaliser; lifting by (EQ-pt) | the same, with ≡-labelled colimit entries; (EQ-pt) derived as in `eq-pt-derivation.md` with ≡-data | none |
| `linv_p`, V_d | FULL at inv | FULL at Inv(λ ∘ θ) | none |
| (G-abs) | reads `grpd_1`, lift `inv` by (LIFT-inv) | reads the datum; the lift's comparison is ≡ | none |
| Inv(Y), Ps(Y), Map^cc | FULL | FULL at Inv(…), with (FULL-lift) | (FULL-lift) must stay (§1) |
| marked limits, labels μ, (LIM-pt) | marks on cone entries | ≡-entries | none |
| ch. 7 (LIFT-inv) | lifts of inv cells are inv | (LIFT) at ≡ | none |
| ch. 8 gap marks, (MIX-intro), target and source clauses, (×-out) | judgment on all mixed cells | Inv(□_t); the target clause becomes a term built from use_k at the target | the clauses become library terms |
| ch. 9 CF-1 (η, ε^♮'s naturality, τ_ℓ), CF-hom's distinguished cells, `cc` | `inv` clauses inside a scheme | ≡-entries inside the scheme | the scheme stays (design §0) |
| ch. 9 DESC's side condition "θ inv", (DESC-cc), (tr-cc), (FIB-tr) | marks, or evidence | ≡-data | none |
| ch. 9 `trunc n` telescope, (T-fill) | fillers `inv` | fillers in ≡ | none |

**What gets simpler.**
- FULL: no occurrence condition, no syntactic matcher, no property certificate for Inv. With §1 item 4 there is no z premise either.
- The core's derived rules no longer need "at evidence": the premise and conclusion are data already.
- The question of which FULL-uni premises a decision procedure can find (S93's disagreement) disappears.

**What breaks.** Nothing in chapters 6–9 that I found, provided (FULL-lift) is kept. One point needs care: the object-mark tests use bodies whose *objects* depend on x (κ_{C(x)}). In (M), invariance of such a FULL along `inv` paths of points is (S-conj) through (CYL-ind). In (P) it is (ind) at the type Inv(κ_{C(x)}). That needs each former to be natural in its parameters along ≡, the same condition (Core) that (CYL-ind) has now (`kernel-soundness.md` §46, and the historical remark at §34 about bodies whose objects depend on x).

**What a mark did that (P) does not.**
- *Search.* FULL-uni's and (CORE-uni)'s premises are decided by the mark judgment today. In (P) they are terms, written by the elaborator. For (CORE-uni) at a groupoid source this is use_1 applied to the generic cell, so it is mechanical.
- *Towers.* No `inv` in chapters 6–9 comes from an infinite tower now. `clock` is gone, and (EQ-pt) is derived from finite data.
- *Short premises for FULL at a composite.* (FULL-mark) at p = u ; ι gives c(p) ms by a syntactic match. In (P), pr(u) gives Π(u ; ι) as a term. This is the same content.

## 4. Spec §6.8 "Object marks as tests" (PR 2524)

I read the three rows.
- *`grpd_k`.* The test "κ_C is `inv`" is equivalent to the datum by Lemma U (b ⇔ c) of `grpd-k-cotensor.md`, which is checked. Right.
- *`linv_p`.* The datum gives ι ∘ s_d ≅ 1 by ε_d. Then ι ∘ (s_d ∘ ι) ≅ ι by ε_d ▹ ι, and (FULL-lift) lifts this to s_d ∘ ι ≅ 1, `inv` by (LIFT-inv). So ι is invertible. Conversely an inverse of ι is a datum. Right.
- *`trunc n`.* From the telescope, ρ ∘ σ ≅ 1 is the filler transposed, and σ ∘ ρ ≅ 1 is a filler one level up between parallel (n+2)-cells, `inv` because it has level ≥ n + 1. Conversely an inverse σ of ρ gives a filler, moved along ρ ∘ σ ≅ 1. Both directions also need κ_C at k = max(n + 1, 1), and the row includes it, with the poset as the reason. The cases n = −2 (C → ⊤ invertible) and n = −1 (ρ : [⟦D¹⟧, C] → C × C invertible) come out right. Right, relative to (T-fill) at every level ≥ n + 2.
- *One point to state.* The bodies κ_{C(x)}, ρ_{C(x)} and ι_{V_d(C(x))} are cells whose objects depend on x. The spec's sentence "FULL is invariant along `inv` cells between points at every mark … It holds for the object-mark tests below too" relies on (S-conj) through (CYL-ind) at such bodies. That should cite the (Core) condition of (CYL-ind) (`kernel-soundness.md` §46.3), because §34 of that note records that a syntactic mark on such a body was once not invariant.
