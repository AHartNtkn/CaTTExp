# Check of Theorem 38a (Cauchy reals) and Proposition 35a (weak bisimulation)

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request (PRs 3842, 3843). By hand, argument level, against `spec/kernel-summary.md` §6 (*Signatures*, *Carriers over an object*) and the HoTT book §11.3. The places to press were 35a step 2, its last case, and 38a steps 2 and 5. This reading follows G12-1 of `sketched-rows-13-15-check-2026-12-23.md`.*

## 0. Verdict

- **The new declaration of the reals is accepted by today's sheet** (§1).
- **Proposition 35a holds.** I checked the last case of step 2 in full (§2).
- **Theorem 38a is not yet proved.** Steps 1 and 4 to 9 hold given steps 2 and 3, and step 5 holds given them. Step 2 holds for maps ℚ → ℚ, but not as stated, for maps ℚ → R or for functions of two variables. Step 3 has the same gap. Both need Lemma L below, which is not a rule of N and which no step derives (G38-1). So "a complete ordered field with no recursion into propositions" is open. The statement itself is true (HoTT book §11.3).

## 1. The declaration (G12-1 as written in)

Each entry against the grammar of §6:
- *Carriers.* R : ⋆ is unbased. N : ⋆ is over ℚ₊, which is an object over Γ. This is allowed, while "over ℚ₊ × R × R" was not.
- *π₁, π₂ : (N ▸ R)* end in a carrier, so they are first. *rat : (ℚ ▸ R)* is first.
- *lim.* Its source is a limit, a ∀Δ′, made of x : (ℚ₊ ▸ R) and, for all δ, ε, a point of N over δ + ε with two cells π₁ ≡ x_δ and π₂ ≡ x_ε. The carriers R and N stand in the targets of the entries of this last Δ′, which are open places. The cells are cell entries between any terms. It ends in R, so it is first.
- *The four closure rules* end in N over a term of ℚ₊, with cells of type (S ▸ R) that fix π₁ and π₂. These are first.
- *Separation*, u ≡ v from a section ℚ₊ → N with the given images, is a cell entry of type (S ▸ R), so first. *Joining*, a cell of type ≡ between the two projections from N ×_{ℚ₊ × R × R} N to N, is of type (S ▸ N), so first.

So it is a first signature. Two remarks:
- With joining, each fibre of N over (ε, u, v) is a proposition: an inhabited fibre is contractible on the joining cells. So "u ∼_ε v" is that fibre, and mere existence adds nothing.
- R is a groupoid and then a set. Core(R) and Core(N) form a sub-structure, because the source of lim restricted to cores is a groupoid. Then u ≡ v ⟺ ∀ε u ∼_ε v, by separation and reflexivity (step 1), and this is a proposition. The note uses both facts and should say so.

## 2. Proposition 35a

- *Coinduction up to ≈.* Q ∪ ≈ is a post-fixed point, because step is monotone. This holds. step_Q has to be read as the first **locus**, that is the (−1)-truncation of the inductive family, because two derivations of one pair may differ, for example tau/tau against the 4th and 5th rules. All inductions in the proof have propositions as motives, so this is allowed. ≈, the last structure in families with values in step, is monic, because by Lambek its fibres are those of step.
- *Step 1* holds. The induction is on step_≈(tau t, u) with the motive "for all t, if the left side is tau t then t ≈ u". The ret and vis rules are excluded by disjointness of the sum, and tau is injective.
- *Step 2, the last case* (t = tau t′, u = tau u′, t′ ≈ u′). The inner induction on D₃ : step_≈(v, w) has the motive P(v, w) := for all t′ ≈ v, step_Q(tau t′, w).
  - *v ret or vis.* The note says "step(t′, v) is of the cases above without the last one". That derivation D₄ is not a sub-derivation of the outer one, so the outer induction hypothesis does not apply to it. It is enough, though, that the cases ret, vis and rule 4 of the outer induction never used the tau/tau case. With v not a tau, D₄ can end only in those cases. So a separate induction on D₄ gives step_Q(t′, w), using v ≈ w, which holds since step_≈ ⊂ ≈. Then rule 4 applies. This should be written as a lemma: for v not a tau, step_≈(t′, v) and v ≈ w give step_Q(t′, w).
  - *v = tau v′ and w = tau w′ with v′ ≈ w′*: t′ ≈ v′ by step 1, so Q(t′, w′), and the tau/tau rule applies. *v = tau v′ and step(v′, w)*: P(v′, w), at t′ ≈ v′. *w = tau w′ and step(v, w′)*: P(v, w′), then rule 5.

  So the case holds. ≈ ⊂ Q by reflexivity, so step_Q is step_{Q ∪ ≈}.
- *Step 3* holds. The induction is on step_≈(t, t′), and its sub-derivations stay inside ≈. At ret it uses k r ≈ k′ r. bind keeps tau and vis by Proposition 35.

This is the proof of Xia et al. (POPL 2020) in the form with finitely many taus on each side.

## 3. Theorem 38a

**Steps 1, 4, 5 to 9.** These hold, given d with the triangle inequality and d(x_δ, lim x) ≤ δ.
- *Step 1* also needs induction on N, with R fixed: a locus of N closed under the four rules is all of N. It follows in the same way, since (R, Q) is a structure and the composite back to (R, N) is the identity.
- *Step 4* is induction on N, with the three rules checked.
- *Step 5*, which was a place to press, is an induction on u with an inner induction on v. The choice d(u, v) + 2δ + 2η < ε and the bound d(x_δ, y_η) ≤ δ + d(u, v) + η are right.
- *Steps 6 to 9* follow.

**G38-1, step 2 (a place to press).** Recursion into (R, N) with rat′ := f needs the four closure rules of the target for its own elements. The fourth is rule 4 of N, since lim′ = lim. But the second and the third ask:

> **Lemma L.** u ∼_{ε−δ} y_δ ⟹ u ∼_ε lim y, and x_δ ∼_{ε−δ} v ⟹ lim x ∼_ε v, for **all** reals u and v.

N has these only for u, v rational. So step 2 holds when f takes rational values, because then rat′ q = rat(f q) and rules 2 and 3 of N apply. That gives d(q, –) for rational q, and every map ℚ → ℚ with a Lipschitz constant. It does not give f : ℚ → R in general. It also does not give the two-variable functions, whose targets ("maps R → R that keep every ∼_ε", with pointwise limits) ask for Lemma L at the values d(q, v), which are not rational. So +, max, min and d on R × R are not constructed.

**Step 3** has the same gap. "x_δ ∼_{δ+θ} lim x … for x_δ = lim y the fourth, by induction on x_δ" needs y_η ∼ x_{θ′} from y_η ∼ x_δ and x_δ ∼ x_{θ′}, which is the triangle inequality for ∼.

*Why a direct induction does not close it.* Both Lemma L and the triangle inequality need a case analysis on the middle real, and N has no inversion. lim y ≡ rat r can hold, through separation, so "the last rule used" is not determined by the shape of the terms. An inversion lemma for N is an encode–decode argument, and that needs a family over R × R. The HoTT book gets roundedness, Lemma L and the triangle inequality exactly from its relation ≈, defined by recursion into propositions (§11.3). So do the formalisations I know of (Gilbert, CPP 2017; Booij's thesis, 2020). The distance function cannot replace ≈ here, because d on R × R is itself made by the recursion that needs Lemma L.

*Routes* (standards 1 and 14):
- **(a)** The project's usual replacement for a universe: the classifier of `directed-classifier.md` for one given family of propositions, closed under what the recursion for ≈ uses (finite meets, ∃ over ℚ₊, and the fibres of N). By its Corollary *Closure* the classifier has these operations. The recursion for ≈ then has a target without a universe, as BAut(F) and Fin do.
- **(b)** Find a construction of d, or of Lemma L, in which every target rule involves rationals only. d(q, –) is of this kind; d(u, –) for u = lim x needs one more idea.

Until one of them is done, the row G12 is "the reals are defined and are an Archimedean ordered group on ℚ-Lipschitz maps of one variable", and the completeness and field claims are open.

## 4. Items

| Item | Owner |
|---|---|
| G38-1: Lemma L (and with it step 2 for real values and two variables, and step 3), by route (a) or (b) | "List wanted results from the literature" (author) |
| 35a: the lemma for v not a tau; step_Q as a (−1)-truncation | the author |
| §1: R is a groupoid and a set, said in two lines | the author |
