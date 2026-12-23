# Second reading of the repairs to §10 (normalization in 𝒞)

*2026-12-23, by "Prove the whole kernel sound". By hand, argument level. Object: §§2–3 of `reviews/lemma-p-normalization-check-2026-12-23.md` (repairs N1–N7), read against `syn-pair-algebraic-gluing.md` §10 (PR 2751) and `probe-fragment.md`. I am neither CCB nor the first reader.*

## 0. Verdict

**The repairs hold, and I found no obstruction to Lemma P_𝒞. But the list of pairs is still not complete, and two of the fillers need restating.**
- N1, N4, N5, N6 and N7 are right as given. N4 needs the order condition Q4 below.
- **N2 is right.** It needs two additions: the open-term square has to be a stated lemma, and the refl case becomes a critical pair (Q2).
- **N3's pair is real, and its filler is right in substance.** It should be stated over the Steiner context of the tensor, uncurried through (j) and (CEN), not "over the chain ⊤ → ⟦θ₁⟧ → W". RC is proved for strong Steiner contexts, and a chain of homs is not one.
- **Four more items (Q1–Q4).** Each has a filler from formers already in 𝒞, so none is an obstruction. Q1 corrects the completeness paragraph: nested steps are **not** filled by `coh`.

So Lemma P stands at argument level, conditional on writing in N1–N7 and Q1–Q4. I would not call it proved before one more reading of the rewritten §10.

| # | Point | Verdict | Filler or repair |
|---|---|---|---|
| N1 | ⊗ only between tensors of shapes | right | — |
| N2 | conjugate by N(w_u), N(w_v) | right, with (a)–(c) below | open-term square lemma |
| N3 | two slots at once | real pair; restate the filler | RC over Steiner(θ₁ ⊗ θ₂), via (j) and (CEN) |
| N4 | uncurried dimension | right, given Q4 | — |
| N5 | relative cuts in place of η | right | — |
| N6 | INIT and BREP rows | right | — |
| N7 | laxator not strict | right (agrees with `probe-fragment-check` §5) | — |
| **Q1** | a step at a non-generic, non-composite argument (nested) | **missing**; the completeness paragraph says `coh` fills it, which is wrong | the open-term square of N2 at ε[x] |
| **Q2** | (CYL-ind) comp against N2's conjugation at e = refl | **missing** | comp at J's motive, with `coh` units |
| **Q3** | clause 5's list of maps F is incomplete | **missing cases** | every former with a cell argument; N3 also for p |
| **Q4** | clause 1 against "arguments first" | **order gap** | tests push into the head of T |

## 1. N2

The diagnosis is right. N(T) must have boundary N(∂T). Clause 4′ gives N(d), whose boundary is N(∂d), and that is the normal form of a different term. Also, "e ≅ refl" does not type when a ≠ b. The conjugation repair is right. The cylinder c(T) is J : T ≅ w_u⁻¹ · d · w_v (from (ind), with identity sides), followed by the `coh` action on the cylinders (c(w_u)⁻¹, c(d), c(w_v)). Its sides are c(u(b, e)) and c(v(b, e)) literally, which is what clause 2's typing needs. Three additions:

**(a) Write the open-term square as a lemma.** The recursion in step 3 is really a fundamental lemma:

> For every open 𝒞-term u(x⃗), and every list of normalized cylinders (e_i, c(e_i)), there is a 𝒞-square with top u(e⃗), sides c(u(a⃗)) and c(u(b⃗)), and bottom a normal cell.

It is proved by recursion on u. Three things have to be said:
1. A head F acts on squares through (CYL-ind) at the motive F(x). This is item 8 of `probe-fragment.md`, so it is in 𝒞.
2. The bottom F(bottoms) is not normal yet. It is normalized by clause 5, on terms of the same dimension but smaller size without tests, so N4's measure covers it.
3. Step cells occur as heads too, as in Q1.

Without it written as a lemma, it is unclear that step 3 never calls clause 4′ on w_u. Clause 4′ on w_u = ind(refl; e) would produce w-cylinders for the motive of w_u's own boundary, and those include u(b, e) again. So that call would loop. Recursion on u avoids it, and the note should say so.

**(b) Clause precedence.** The conjugation coh[N(w_u)⁻¹, N(d), N(w_v)] is normal only at a tensor output. At other outputs, clause 1 must fire first. The rewritten §10 should fix this order: clause 1 before every other clause.

**(c) The refl case** is now covered twice: by clause 4 with comp, and by the conjugation. That is Q2.

## 2. N3

**The pair is real.** The two orders of evaluating f ∘ (c, c′) use different step atoms: ε at f ∘ (1, c′) and ε at f ∘ (c, 1). So no `coh` with those atoms as variables relates them. §10.3's "disjoint positions" kind does not apply, for the reason the first reader gives.

**The images agree.** After the arguments are normalized, both sides are L-composites of f's evaluations at generic tensor cells g_i ⊗ g′_j, through the shape-pair row (j). In the strict Gray tensor Steiner(θ₁ ⊗ θ₂), the cell c ⊗ c′ has a single value, and any two pasting decompositions of it into cells g_i ⊗ g′_j are equal. So the images agree.

**Restate the filler.** The first reader joins the two orders by `coh` "over the chain ⊤ → ⟦θ₁⟧ → W". RC is unary relative coherence over a strong Steiner context, and a two-stage chain of a shape and a hom out of it is not one. Use instead the uncurried form. Transport both composites along κ_n and (j) to cells over Steiner(θ₁ ⊗ θ₂), apply RC there, and transport back. The transport cells are rows (g) and (j), so the composite stays in 𝒞. With slots between or to the left, first combine them by the cut, as the first reader says (G1).

**N3 occurs for p as well.** p(a, b) with composites in both slots is the same pair with f = p. This is also Q3.

**The fifth kind** (a head against evaluation's rebracketing) is right: it is a (SLOT-coh) head one dimension up, over the context with the generic x inserted. The test is right: the inputs are unary nodes, so a directed cell stays on the spine.

## 3. Further missing items

**Q1: nested steps are not filled by `coh`.** Let ε be a row's β-cell at generic data, and a a non-generic argument that is not a composite. An example is a = ev(Λt, η) in a slot of a cut. The atom ε[a] : ĥ(a) ≅ h(a) can occur in an arbitrary 𝒞-cell. Under "arguments first", c(ĥ(a)) normalizes a first, through c(a), and then fires ε at N(a). The square for the atom ε[a] therefore compares ε[a] with ε[N(a)] along c(a). That is the naturality of the open term ε[x] along the cylinder c(a). No `coh` gives it, because ε is a variable to `coh`. *Filler:* the open-term square of N2 (a), applied to ε[x] with the environment (a, N(a), c(a)). The first reader's completeness paragraph puts "(1)–(1) nested" under `coh`. It should say: nested steps are filled by the open-term square, and disjoint ones by `coh`.

**Q2: comp against the conjugation.** At e = refl there are two routes:
- clause 4 with comp : ind(d; refl) ≅ d;
- N2's conjugation coh[N(w_u)⁻¹, N(d), N(w_v)], where w_u = ind(refl; refl).

The atom comp then needs a square. *Filler:* comp at J's motive gives J[refl] ≅ the unit `coh`, and comp at w_u's motive gives w_u[refl] ≅ refl, so N(w_u) = id. What remains is `coh`'s unit law. In the rewritten §10, either drop the refl sub-case of 4′ and keep only the conjugation, or list this pair.

**Q3: clause 5's maps F.** Clause 5 lists the cut, ev, a leg and the slot action. A map applied to a composite or whiskered cell also occurs for:
- p (N3 applies);
- the (DES) destructors;
- the shape-pair row's maps;
- ind, at its d argument: ind(coh[τ]; e).

Each needs its functoriality-on-composites cell, which is a `coh` by §9.5's argument for every former whose output is a cell of a multimap. Each also needs the first-kind pair, β against functoriality, with the row's level-1 uniqueness cell as the filler. For ind there is no row uniqueness. Its first-kind pair is filled by the open-term square, as in Q1. Λ, κ_n and tt have non-tensor outputs or no cell arguments, so clause 1 covers them.

**Q4: clause 1 against "arguments first".** For T into a residual, clause 1 calls N on the test ev(T, η). If arguments are normalized first, that call normalizes T, which loops. N4's measure does not decrease here, since the uncurried dimension and the size without tests are both equal. *Repair:* the test does not renormalize T. It is pushed into T's head:
- Λt goes to t, by β;
- coh[σ] goes to the tests of the σ's;
- a cut ĥ(g) into a residual goes to the uncurried cut's β at (g, η), a step of row (c);
- a leg goes to lim's β;
- κ_n goes to (CEN)'s β.

Each lowers the size without tests, as N4 wants. **One question for CCB.** §10.1 also allows terms "over closed 𝒪-contexts". A variable x of residual type has the test ev(x, η), which is not an L-composite of generic tensor cells. So either such contexts are dropped, since the probe contexts P_θ⃗ are enough for Lemma L, or normal forms admit ev(x, η) as a generic atom. I recommend dropping them. Nothing in N7's route uses them.

## 4. The rest of the first reader's §§4–5

- *Relative uniqueness of the rows (N5).* Right. Spec §8.3 states the relative forms at every level. With N5, an η atom's square compares two relative cuts whose tests differ by the triangle cell, and that square is filled by relative uniqueness one level up.
- *Relative existence from RC.* Right. Steiner(θ⃗) is a free strict ω-category (Steiner 1993, strongly loop-free case), so every cell has an L-term. The conjugation of the boundaries is by induction on dimension, keeping the cylinders globular.
- *Discreteness at non-tensor outputs.* Right. An invertible cell of a strict lax residual of loop-free complexes has invertible components in the target, so its components are identities, and so is the cell.

## 5. What this changes

- §10 is rewritten with N1–N7 and Q1–Q4 (owner CCB). Then one more reading, of the rewritten section as a whole (any thread other than CCB).
- The operads prompt stays as it is. If Lemma P_𝒞 holds, the algebraic route closes clause 1 without it. Question 2 of the prompt is still the free case of the rectification route, so the prompt stays useful whatever happens.

## 6. The first reader's §7, and §§10.8–10.10 as written (PRs 2785, 2791, 2797)

*Added at the coordinator's request. My items above are renamed Q1–Q4, so that they do not clash with the first reader's M1 and M2.*

**§10.9 is N2 as written in.** My §1 applies to it unchanged.
- The open-term square of step 4 should be stated as a lemma.
- Step 4's added detail is right. When the outer former is in u and the inner one in a or b, the square needed is the test of c(e), and it exists by N5. This is the same mechanism as Q1, so Q1 can be written as a second sentence of that detail: "a step whose argument is non-generic is compared along c of its argument by the same square."
- §10.9 drops clause 4′'s refl sub-case. So comp is not fired at ind(d; refl), and as an atom it needs Q2's square. Row 6 of the completed list should say this.

**Rows 3 and 4 of §10.8's list.**
- Row 3 (N3) is right, but **its filler should be restated as in my §2**: over Steiner(θ₁ ⊗ θ₂), through (j) and κ_n, not over the chain. That is how the first reader's own §7 argument runs: "two ways of splitting the one cell f ∘ (c, c′), whose image is the whole Gray product". That argument is right, and it is an argument about the tensor, not about the chain.
- On direction: the slot order is fixed, so only one direction of the tensor occurs. Agreed. The 12 script interchanges at *inverses* in two slots are easier still, since the image is an identity.
- Row 4 is right. With two directed arguments, currying first puts one on the spine at a time, so the (SLOT-coh) test passes. I find no further case.
- Row 1 says "at generic arguments". The non-generic case is Q1, and it is not filled by `coh`.

**Row 5** (a map applied to an inverse law) is right: uniqueness of inverses, which is (DES) with `coh`.

**M1 (inverses and paths as terms).** Right.
- For c⁻¹, the inverted square has bottom κ⁻¹, and κ⁻¹ and N(c⁻¹) are parallel `coh` cells with equal image, so RC joins them.
- For a path q, N(q) := path(κ; coh) is right given the current ≡ rules. It is a step of the kind that §10.9's header calls replaceable, so it moves with §10.9 if ≡ is rebuilt as a coherence rule.

**M2 (other motives).** Right. At a multimap type the motive does not depend on (b, c). So T ≅ d is a cell of (ind) at the constant motive, with base comp, and not an equation. c(T) is that cell followed by c(d). It has no boundary to correct. At a path type, the cell-type argument applies with M1.

**The three hand arguments.**
1. *Comparisons between comparisons are not a gap.* Agreed. c is a function on terms, and the joins J, J′ of §10.4 are themselves 𝒞-terms, compared by normalizing them. So fillers never have to agree with each other, and no overlap of three steps arises.
2. *Head against rebracketing gives no further case.* Agreed, as above.
3. *N3 covers the Gray directions.* Agreed, with the restatement over the tensor.

**N4 as written in §10.8 needs Q4.** §10.8 says that clause 1, T ↦ ev(T, η), "decreases in the second component". But the size of ev(T, η) without its test is the size of T, so it does not decrease. What does decrease is the residual depth of the output, which the bullet also mentions. So the measure should be:
1. the uncurried dimension;
2. then the residual depth of the output;
3. then the size without tests.

Even then, under "arguments first", N(ev(T, η)) would call N(T), which has larger residual depth. So the test must be pushed into T's head, as in Q4.

**Q3 against the script.** The script's functoriality rules cover the cut, ev, the slot action, p, multimap application and substitution. They do not cover the (DES) destructors, the shape-pair row's maps, or ind at its d argument. The first two are rows, and their filler is as for the others. ind at d is filled by §10.9's open-term square.

**Conclusion.** Every part of §10 has now been read by someone other than its author: N2 and §10.9, N3, rows 3–5, M1 and M2 here, the rest by the first reader. **Lemma P_𝒞 holds at argument level once Q1–Q4 are written in.** Q1–Q4 are short, and each uses only formers already in 𝒞: the open-term square, comp, the rows' functoriality, and the order of tests. They do not need another reading. Re-reading the rewritten clause 1 and the measure would be enough. Owner of the write-in: CCB.
