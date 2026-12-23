# Reading of `inverses-for-different-reasons.md` §2, and whether the choice in §0 is forced

*2026-12-23, thread "Settle what the surface may identify", independent reader, at the coordinator's request. Level: argument. Read on main after PR 2681. This first part covers §2 and item 4 of §0. Steps 2, 3, H1 and (f) of §3 follow in a second part.*

## Verdict

- **The collapse of §2 is correct**, with one precision (C1).
- **"One of these, not both" is not shown by §2.** Propositions 1 and 2 forbid identifying two *reasons*, and identifying two *cancellation cells*. They say nothing about identifying only the inverse cells. So the second option of item 4 has a form that §2 does not exclude. Whether that form is conservative is open (C2).
- **For the user, the choice is not forced either way.** Item 4's second option can be had **by elaboration**, with no identification at all, as long as one reason is recorded per cell and context (C3). §4's fallback already describes this.
- **Recommendation for the surface:** the elaboration form. `f⁻¹` names the user's g wherever the user has supplied one, and otherwise the boxed inverse. Where two recorded reasons meet, the elaborator inserts the joining cell and shows it. This needs neither Claim 3 nor C2.

## C1. Proposition 1 holds up to a cell, which is enough

"e = e′ as terms" gives, by congruence, a reflexivity cell comp ≡ comp · α at the identified type. Cancelling comp then gives a **cell** α ⇛ refl, not α = refl as terms, since cancellation is itself up to a cell. That is what makes it a collapse: in a model where 1_x has a non-trivial loop (K(ℤ, 2)), no such cell exists. So the statement should read "every α : 1_x ≡ 1_x is joined to refl", and the conclusion stands. Proposition 2 is right as stated: identifying λ(e) with λ(e′) gives the same cell.

## C2. The form of the second option that §2 leaves open

Item 4's second option is "`f⁻¹` *is* the g that the user supplied". With `f⁻¹` independent of the reason, this means: **all supplied inverse cells of one f are the same term**, g = g′. The cancellation cells λ, λ′ stay separate symbols, joined by a cell.
- Proposition 2's example does not reach this. In it the two reasons have the same first entry, so the inverse cells are the same term already, and the collapse comes from λ.
- *A test case for C2.* Take the context x, h : x → x, η : h ≡ 1_x. Then h is an inverse of 1_x, by a reason built from η, and so is 1_x itself. So C2 identifies the **variable** h with 1_x. This is a weak reflection: h = 1_x without η = refl.
  - I found no type that becomes inhabited. ind's motive is over a generic (y, p), so h = 1_x cannot be used inside it. T already has a transport along η between A[h] and A[1_x].
  - But two such identifications along η and η′ are used silently. That is the same kind of loop as p_κ ; q⁻¹ in (G), and it is not excluded.
  - The binder example of §3 applies here too: F(z. g) and F(z. g′) for a binder F without a universal property.
- **Status:** open. I do not recommend this form, because the elaboration form (C3) gives the user the same thing without it.

## C3. The user-visible choice, by elaboration

The surface can let `f⁻¹` stand for the user's g **without identifying anything**. The elaborator records one reason per cell and context, and inserts the joining cell, by Inv_prop and ind, where two reasons meet. This is §4's "until Claim 3 is checked" procedure. Its correctness needs only `marks-to-equiv.md` Theorems 1–3, which cover the cases without binders and with one layer of them.

**Example.** A user has f : A → B, with g : B → A and cells l : g ; f ≡ 1, r : f ; g ≡ 1, and a lemma P(g) about g.

| | Option H: `f⁻¹` hides its reason (box) | Option E: `f⁻¹` is the supplied g, by elaboration |
|---|---|---|
| The user writes | `f⁻¹` | `f⁻¹` |
| It means | linv(box(f)), a symbol of f alone | g |
| Using P(g) at `f⁻¹` | the elaborator inserts the transport along κ : `f⁻¹` ≡ g, shown on unfolding | applies directly |
| f is also invertible as h ; k, with h, k invertible | the same `f⁻¹`: no cell appears | `f⁻¹` still means g in this context. A term built from (h ; k)⁻¹ = k⁻¹ ; h⁻¹ meets g through one inserted cell, where the two reasons meet |
| Two proofs of invertibility, in two lemmas, later used together | identified silently, if Claim 3 holds | a joining cell, inserted where they meet |
| What it rests on | Claim 3 (§3), unchecked | Theorems 1–3 of `marks-to-equiv.md`; for deeper binders, Claim 3 too |

- *What the user feels.* H is quieter when invertibility comes from the library, which is the common case, for composites, whiskers and limits of invertibles. E is quieter when the user has a hand-made inverse with lemmas about it. In H the user meets one cell κ for each supplied inverse. In E the user meets one cell where two sources of invertibility meet.
- *They can coexist.* The two do not conflict, because neither identifies anything that §2 forbids. Both write `f⁻¹`. Under E the elaborator picks the recorded reason, and under H the box. A surface can use E where a reason was supplied by name in the context, and H elsewhere. Each insertion is visible, and Proposition 1 never applies, because no two reasons become one term.

## Next

The second part covers steps 2 and 3, H1 and (f) of §3, in the order the author asked for.

# Part 2: §3, steps 2 and 3, H1 and (f)

*Same reader, same day, in the order the author asked for. Level: argument.*

## Verdict for part 2

Step 3 holds, with two precisions. Step 2 is not right as written, but it has a repair with one condition (S-1). H1 needs one point made explicit (H-1). I found nothing against (f) at the level of the kernel summary. **Theorem 4 then stands, conditional on S-1's condition.**

## S-1. Step 2: the frame description is not literal, and the homotopy pullback needs a condition

- *What is claimed.* The fibre of Δ̂ at σ has as n-simplices the elements of Δₙ[σ], for a frame Δₙ.
- *What fails.* Cell_t is produced by a factorization in E, so its simplices are not syntactic. The fibre of Δ̂ at σ is a space of maps into a fibrant replacement. At best it is weakly equivalent to the nerve of the frame, and showing that is the content of the step. So the sentence describes the conclusion, not a proof of it.
- *Repair.*
  - y(Ξ, Δ) is an iterated strict pullback of the maps y(Dᵗ) → y(∂Dᵗ) along syntactic maps, since context extension is a pullback in C and Yoneda preserves pullbacks. Δ̂ is the same iterated pullback of Cell_t ↠ Cell_{∂t}.
  - By H1, C is a fibration category. In its ∞-localization C[W⁻¹], pullbacks along fibrations are homotopy pullbacks (Szumiło; Cisinski, *Higher categories and homotopical algebra*, §7.5). E, the injective structure localised at y(W), presents presheaves on C[W⁻¹], and Yoneda there preserves the limits that exist. So y(Ξ, Δ) is the homotopy pullback of the y(Dᵗ) → y(∂Dᵗ) over the syntactic diagram.
  - Since y(Dᵗ) → Cell_t is a local equivalence over y(∂Dᵗ) → Cell_{∂t}, the two iterated pullbacks agree, **provided the strict pullbacks that define Δ̂ are homotopy pullbacks in E**.
- *The condition.* A left Bousfield localization of the injective structure need not be right proper, and y(Ξ) is not fibrant in it. So a strict pullback of the fibration Cell_t ↠ Cell_{∂t} along y(Ξ) → Cell_{∂t} need not be a homotopy pullback.
  - The fix is to build Δ̂ over a fibrant replacement R(y Ξ), or to prove that pullbacks of the Cell-fibrations along maps from representables are homotopy pullbacks. The second should follow from y(Dᵗ) → y(∂Dᵗ) being a syntactic fibration, by the previous point, but it has to be said.
  - Steps 3 and 6 use only that y(Ξ, Δ) → Δ̂ is a local equivalence, so they are unaffected once this holds.

## S-2. Step 3 holds

- *Prescription on S is consistent.* A body in S is determined on y(Ξ, Δ) by a term, because y(Dᵗ) ↪ Cell_t is a monomorphism. The prescribed value depends only on that term, so two extensions of one syntactic restriction get the same value. That is consistent.
- *Legs, β and lifts.* Pairs (b, s) with b ∈ S and s a syntactic element form a sub-presheaf, since substitution keeps syntactic elements syntactic. Its inclusion into all pairs is a monomorphism, so a cofibration. Over a fixed value, the fibre of legs is contractible by universality: the H2 argument, with step 2 used to compare model cones with syntactic ones. So groups of outputs extend one after another, as stated.
- *Precision 1.* The value prescribed on S has to be universal in the model, against model cones over the extension b̂, and not only against syntactic cones. This follows from step 2, since cones over b̂ are determined by their restriction to y(Ξ, Δ) up to a contractible choice. So it depends on S-1.
- *Precision 2.* Two bodies in S whose terms are distinct but ≡-joined get two distinct syntactic values. That is right, but the sentence "S determines its syntactic part" should say *the term*, not its class.

## H-1. H1: path objects for the fibration types

- The path-category axioms ask for a path object for **every** object, also for contexts that end in an entry of one of the five fibration types. The note says that such an entry "has no entry" in its path object, because any two elements are exchangeable.
- That is the right idea, but as a path object it needs the factorization P → P^I → P × P with the first map an equivalence. Taking P^I := P × P makes the diagonal an equivalence only if P → 1 is one fibrewise, i.e. P is a proposition in the homotopical sense. The five types are claimed to be properties, so this holds, but then H1 **depends on that claim**, which the note states as "this needs the five types to be properties" under (d). The dependency should be listed with H1, not only in the table.
- Van den Berg's theorem is for type theories with Σ. Here telescopes play the role of Σ, and fibrations are composites of context projections, which compose. I see no obstacle, but the note should say which axiom uses Σ in the source and why telescopes suffice.

## (f)

At the level of `spec/kernel-summary.md` §6, `acc` and `lim` read only the head former, the classes of its object parts and where the sorts occur. The induction given is right for that. The remaining risk is the one the note names, a condition in the full spec that reads more. I did not find one in ch. 9, §9.3, but I did not read every rule.

## Owners

| Item | Owner |
|---|---|
| S-1: the homotopy-pullback condition in step 2; replace the frame sentence by the argument above | the author of `inverses-for-different-reasons.md` |
| H-1: list the dependency on the five fibration types being properties with H1 | the same |
| A reading of the full spec for (f) | the same, or the coordinator to assign |
