# Collapse test of PR 1578: companions up to an `inv` cell, and evidence in (LOC-fib)

*Thread "Verify coherence for homwise Steiner diagrams", 2026-12-22. By hand, argument level. Nothing was run. Relies on the soundness theorem of `signatures-by-construction-2026-12-22.md` §1, including its use of Theorem R, which I did not recheck.*

**Verdict: both changes pass. I found no collapse.** For the first, two conditions in the text carry the soundness, and dropping either one collapses. The spec gets one clarification.

## 1. Spec §9.3: s[t] ≅ d♭ by an `inv` cell

Write ε : s[t] ≅ d♭ for the chosen cell.

**Reduction to the literal rule.** An entry (d♭, s, ε) has the same models as the entry (s[t], s, 1), because a model's structure is d_M : S(M) → T(M) with d_M ; T(!) ≅ s_M, and ε does not occur in it. The marks agree as well. `inv`, `ps`, mix and the relative `grpd_k` are read semantically up to an invertible cell, so d♭ has one exactly when s[t] does. So the looser rule admits no signature that the literal rule does not already admit up to equivalence.

**Loops.** Replace ε by ε ; ω with ω an invertible loop of d♭ : S[t] → T[t]. Two things could depend on it.
- *The base model.* Its companion at d is ε⁻¹, so it changes to another one. The structures of the entry on the terminal carriers are the points of Map_{/T[t]}(S[t], T[t]), which is contractible. So the two base models are equivalent, by a unique equivalence.
- *Later entries.* The map ! has the companions as components. So for T = Hom_X(d, d′), T(!) is conjugated by them, and ω can enter T(!). Suppose the worst case, that a later entry is checked with a T(!) which at the base carriers is a self-equivalence φ of T[t] different from the identity. The structures over s are then the d with d ; φ ≅ s[t], again a contractible space, with solution s[t] ; φ⁻¹. That solution is `inv`, `ps` or mix-marked exactly when s[t] is. So a terminal model with the marks still exists, and the proof of the theorem goes through.

*Direct tests.* B = S¹ with base point b and loop ω.
- d : ⊤ → X over b with ε = ω. The initial model is X = ⊤, as for ε = 1. No loop of X appears.
- d, d′ : ⊤ → X over b with ε = 1 and ε′ = ω, and r : d ⇒ d′ `inv` over a path β of b. The choice of ε′ only renames the path that r lies over. The initial model is contractible in every case, with one path r over a loop that B already has.
- The same with B = ⊤ ⊔ ⊤ and d, d′ over different points. r needs a cell inl ⇒ inr over Γ. ε cannot supply one, since it is a loop at each point separately.
- r marked `inv` over a non-invertible β♭ : excluded, since ε[1-up] : β[t] ≅ β♭ carries the failure of the mark from β♭ to β[t] and back.

So a choice of ε puts no new `inv` cell and no new identification into a based sort.

**What must not be loosened.**
1. *ε must be `inv`.* Let B have a non-invertible 2-cell e ⇒ 1_b with e : b → b not invertible. If ε could be directed, β♭ := 1_b would meet the `inv` premise while r lies over β = e. Then e would be `inv`.
2. *s and β must be over the earlier entries only.* Take β := r ▹ p, with r° the identity. Then β[t] ≅ β♭ holds for free and r is not constrained over B. Let a : ⊤ → X lie over b in S¹, and r : a ⇒ a `inv` with β♭ := 1_b. Both r = 1 and r = ω are then models on the carrier S¹. The generic model maps to both over S¹, so 1_b ≅ ω. This is false, and with ℤ = ΩS¹ it gives 0 = 1. The text has the condition ("over the earlier entries"). It should stay visible, since the literal rule did not state it.

**Clarification added to the spec:** the cells are over Γ, the base model takes their inverses as its companions, and the two conditions above are named. An implementation must store ε, because the types of later companions use it.

## 2. Spec §9.2: evidence at ν, τ, σ in (LOC-fib)

**Passes.** Evidence denotes an invertible cell (spec §3.7). What remains is whether the *choice* of cell can matter. It cannot, because each premise is used only as a property:
- *ν* says that the arrows of w lie over invertible arrows of C. ν may move the ends of the arrow, so w's arrow x → y may lie over a loop ω of C. Then cocartesian transport along ω, which is an equivalence, turns it into an arrow ω_!x → y of a fibre. Inverting one is the same as inverting the other.
- *τ* says that the transport of an arrow of w is equivalent to an arrow of w. It is a factorisation up to an invertible cell.
- *σ* says that f sends arrows of w to arrows of w′, up to equivalence in [⟦D¹⟧, G′]^♮. σ need not lie over C. Loc(f) does not depend on it: G → Loc_w(G) is an epimorphism, so a map out of Loc_w(G) that extends a given map of G is unique if it exists. For the same reason the comparison Loc(f) ; q_{L′} ≅ q_L is the unique extension of the one on G.

*Tests.* With C = ⟦D¹⟧ and w an arrow over the non-invertible arrow, no ν exists, bare or by evidence. In G = I × D² → I, the marking of higher cells is still excluded, since w takes values in arrows. An infinite tower without finite evidence is not accepted, so nothing changes for coinductive equivalences.

The new wording for the counit ("ε^♮ with `inv` naturality cells") is right and agrees with CF-1.

## 3. Agreement

"Check the strict inner interchange proof", which owns spec §9.3, rechecked §1 by argument on 2026-12-22 and agrees. It adds that the theorem's (OP) step uses only s ≅ S(!) ; d♭, so ε is exactly what the proof needs, and that the change adds no dependency on Theorem R. §2 has not been read by anyone else.
