# Whitehead's theorem is not derivable, and how it relates to (cells)

*2026-12-23, ledger S125 item I. By "Check the strict inner interchange proof", at the coordinator's request. Argument level. **Read, and it holds** (`reviews/whitehead-and-cells-check-2026-12-23.md`, with W-1 to W-4 written in).*

> **Since S137 this is about the earlier rules.** Assumption 10 is now (fill), which gives (cubes) and (W). "The rules" below are those with (cells) or (cubes) in its place. The model of §1 is no model of (fill).

## 0. Outcome

> **(W)** If f : X → Y is a map of groupoids and ‖f‖ₙ is invertible, in families over Y, for every n : ℕ, then f is invertible.

1. **(W) does not follow from the rules.** There is a model of all of them in which a groupoid is n-connected for every n and is not ⊤ (§2).
2. **(cells) does not follow from (W)** and the other rules either (§3). So the two are independent of each other.
3. They are the same kind of statement, about two different infinities (§4). (cells) says that an object has no more than its *directed cells of every dimension.* (W) says that a groupoid has no more than its *homotopy groups of every degree.*
4. For truncated groupoids (W) is derivable, and nothing on the lists needs more. I do not propose it as a rule (§5).

## 1. The model: families of ω-categories over a topos

Let 𝔛 be an ∞-topos. Let 𝒱_𝔛 be the ω-categories in 𝔛, that is, the functors 𝔛ᵒᵖ → Cat_ω that preserve limits. In other words 𝒱_𝔛 = Cat_ω ⊗ 𝔛. An object X has objects X(Θ) of 𝔛, for the pasting shapes Θ, with the conditions of Segal and of completeness. Its groupoids are the objects of 𝔛.

> **Proposition 1.** 𝒱_𝔛 satisfies every rule of the sheet, (cells) included.

*Proof.* 𝔛 is a left exact localisation of a category of presheaves of spaces, so 𝒱_𝔛 is a localisation λ of the presheaves with values in Cat_ω. The conditions on the X(Θ) are finite limits. So λ is computed on each X(Θ), and it **preserves finite limits, all colimits, ⊗ and ×.** It also preserves [K, –] for a finite shape K such as ⟦D¹⟧, because the value of [K, X] at Θ is a finite limit of values of X (W-2). In presheaves everything is pointwise, but for one thing: a family there is a fibration iff it is one at each stage *and the restriction maps preserve lifts*. For the glued object of (effective) they do, by `descent-single-rule-soundness.md` §2 for diagrams of any shape (W-1). So all the rules hold there. They pass to 𝒱_𝔛 as follows.
- *First and last structures, residuals, functions for ×.* 𝒱_𝔛 is presentable, and ⊗ and × preserve colimits in each variable, as for any tensor product of presentable monoidal categories. (nat) by the argument for Cat_ω, which uses only this, and diagram models. These are of the same kind, since Fun(J, 𝒱_𝔛) = 𝒱_{Fun(J, 𝔛)}.
- *(coh), (coh′), (arrow).* They speak of free shapes, which are constant: the images under Cat_ω → 𝒱_𝔛, a functor that preserves colimits and ⊗. The comparison ⟦Dʲ ⊗ D¹⟧ → ⟦Dʲ⟧ ⊗ ⟦D¹⟧ is the image of an equivalence.
- *(eqv).* An invertible k-cell is a path, since each X is complete, and this is a finite limit condition on the X(Θ).
- *(prod).* P(A₁, …, Aₙ) is a colimit, and λ preserves it, the products and the invertible maps.
- *(img).* The image formed in presheaves is fully faithful over L, a finite limit condition, and it has the core G. λ preserves both. And λ of it is the image in 𝒱_𝔛: a fully faithful map in 𝒱_𝔛 is one in presheaves, so the maps into it are the same (W-4).
- *(effective),* at ≡ and →. G_∼(h) is a colimit of finite limits. Being a fibration and Inv of the ends are finite limit data. λ preserves all of them.
- *(cells).* D is constant and ℕ is the sum of copies of ⊤, so Cell(X) is the sum over n of the X(Dⁿ). A map that is invertible at every X(Dⁿ) is so at every X(Θ), by Segal. ∎

*(nat) and open contexts* were gone through step by step in the review, §2. A context is a space of data in 𝒱_𝔛, read outside the topos, so nothing has to be stable under a change of stage. No step uses that 𝔛 is hypercomplete, in (nat), (cells) or (effective).

## 2. (W) fails in it

Take for 𝔛 the ∞-topos of **parametrised spectra**: its objects are pairs (X, E) of a space X and a family E of spectra over X. It is a topos, the one of 1-excisive functors from finite pointed spaces to spaces (Biedermann and Rezk; [Hoyois, arXiv:1611.02267](https://arxiv.org/abs/1611.02267); [Anel, Biedermann, Finster, Joyal, arXiv:1703.09632](https://arxiv.org/abs/1703.09632)).

> **Proposition 2.** For every spectrum E and every n, ‖(⊤, E)‖ₙ = ⊤. But (⊤, E) ≃ ⊤ only if E = 0.

*Proof.* The terminal object is (⊤, 0).
- *Truncated objects.* Maps (⊤, Σᵏ𝕊) → (X, E), for an integer k, are a point x of X with a point of Ω^∞Σ⁻ᵏE_x. If (X, E) is n-truncated, these spaces are n-truncated for **every** k. So all homotopy groups of E_x vanish, and E = 0. So the n-truncated objects are the (X, 0) with X an n-type.
- *Truncation.* Maps (Y, F) → (X, 0) are maps Y → X. So ‖(Y, F)‖ₙ = (‖Y‖ₙ, 0), and at Y = ⊤ it is the terminal object. ∎

So with X := (⊤, 𝕊) and Y := ⊤ the hypothesis of (W) holds and the conclusion fails. The quantifier over n : ℕ inside the kernel is the one over numbers here, since ℕ is a sum of copies of ⊤. ∎

**What the model shows besides.**
- The kernel can not prove that a groupoid is the limit of its truncations, since that gives (W).
- The object X is a groupoid with all πₙ trivial that is not contractible. Every theorem of the kernel holds for it, Blakers–Massey and descent among them.

*Why not one of the models used for (cells).* In 𝒩 (`cells-and-ghost-disks.md` §2.7) the groupoids are spaces, so (W) holds there. A model for (W) has to change the groupoids, and a model for (cells) has to leave them and change the objects with directed cells.

## 3. (cells) does not follow from (W)

𝒩 satisfies all rules but (cells). A groupoid of 𝒩 is a space with only its least marks, so the maps between groupoids are those of spaces, and (W) is Whitehead's theorem. ∎

| | (cells) | (W) |
|---|---|---|
| Cat_ω | holds | holds |
| 𝒩, marked cells | **fails** | holds |
| 𝒱_𝔛, 𝔛 the parametrised spectra | holds | **fails** |

## 4. The relation

**At a groupoid (cells) says nothing.** If X is a groupoid, X → [⟦Dⁿ⟧, X] is invertible, so the part of Cell(X) over n is X for every n. So Cell(f) is f, once for each n.

**(W) says nothing about directed cells,** since its hypothesis is about groupoids.

**Together** they give the theorem that one expects for ω-categories:

> With (cells) and (W), a map f : X → Y of any two objects is invertible iff for every n the map of groupoids Core[⟦Dⁿ⟧, f] is an isomorphism on all homotopy groups, at all base points, and on components.

Here the base point is the generic one, in families over the source, and "for every n" is one datum over ℕ (W-3). For a general topos 𝔛, a groupoid of 𝒱_𝔛 that is not empty can have no point ⊤ → X.

**The common form.** Both say that a map is invertible if it is seen to be so at each stage of a sequence indexed by ℕ. The stages are the cells of dimension n for (cells), and the truncations ‖–‖ₙ for (W). Neither follows by induction on ℕ, for the same reason: the induction gives an inverse at every finite stage, and nothing puts these together.

*A difference.* In (cells) the data at stage n are whole groupoids, with all their homotopy. In (W) they are sets with group structure. That is why (cells) is true in 𝒱_𝔛 for every topos, and (W) is not: (cells) is about the shapes Dⁿ, which are generators of Cat_ω, and (W) is about the spheres, which need not detect maps in 𝔛.

## 5. What stays derivable, and whether (W) should be a rule

**For truncated maps (W) is a theorem.** If f is k-truncated for some number k, and ‖f‖ₖ is invertible, then f is both k-connected and k-truncated, so it is invertible by the uniqueness of the factorisation (`wanted-rows-second-batch.md` §3). In terms of homotopy groups, for groupoids that are k-types, by induction on k with Corollary 5a there.

**As a rule.** (W) is true in the reference model, so it would be sound. Against it:
- no row of either list needs it but F11 itself. Blakers–Massey, Freudenthal and π₄(S³) are about a fixed degree (`blakers-massey-and-pi4.md`);
- it would remove the models over a topos in which it fails, and with them the reading of the kernel as a language for such a topos.

*Added 2026-12-23* ([`opetopic-types-without-truncation.md`](opetopic-types-without-truncation.md), unread): (W) follows from the convergence of Postnikov towers and does not imply it, and they agree given countable choice. Opetopic types without truncation (row H3) need neither. For a groupoid given by a list of cells, coded by numbers, (W) is derivable (Theorem 7 there).

*Changed 2026-12-23* ([`whitehead-by-coinduction-reading-2026-12-23.md`](reviews/whitehead-by-coinduction-reading-2026-12-23.md)): the second reason above is withdrawn, as a nonstandard model does not count by standard 14. And (W) need not be one more rule. It can come by a better statement of (cubes), with the same number of assumptions. **This is now done:** assumption 10 is (fill), which gives (cubes) and (W) (sheet §8). §§1 to 3 here are about the rules with (cubes) in its place.

*The earlier conclusion, now superseded:* by standard 14 it stays off the sheet, as a true statement that is not derivable. A user who needs it can take it as a hypothesis on a given object: "X is the limit of its truncations" is Inv of one map.
