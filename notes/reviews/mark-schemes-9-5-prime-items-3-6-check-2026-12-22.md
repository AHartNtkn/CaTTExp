# Check of Theorem 9.5′, items 3′ and 6′ (`mark-schemes.md` §9.5)

Independent check, 2026-12-22, by "Review the Rocq port", for coverage gap G8. Argument level.

**Verdict.** Items 3′ and 6′ are right for schemes whose ∀-parameters carry no mark of the scheme being defined. **Without that condition the theorem is false as stated, and so is Theorem 9.5**, because the space of towers need not exist (S1). The spec does not state the condition. Two smaller points: 6′ needs its coalgebra argument stated in spaces (S2), and its scope needs a line (S3). No built-in scheme fails, but `cocart` needs one sentence (S1).

## 1. The missing condition

> **S1 (gap in the statement; repair is one formation condition).** A ∀-clause is (Π, s, R), with Π a parameter context. Π may contain marked variables, and Theorem 9.5′ says so: points of Π^≃(M) come "together with Q-towers at the proof-relevant marked entries". Nothing forbids that Q is P itself, or a scheme mutual with P. Then towers occur to the left of the ∀, F is not a functor, and there is no final coalgebra to interpret P.

*Example.* For a cell t : u → v let

    P(t) := ∀ (y : u → v)^P, (c : y → t)^inv.  t carries Inv.

It has one ∀-clause, is suspension-stable, and passes every condition in spec §3.9. An interpretation X of P would need X(t) ≅ Π over (y, c, p ∈ X(y)) of Inv(t). Take t not invertible in M. Every y with an `inv` cell to t is not invertible either.
- If X(y) is inhabited for some such y, then the instance at (y, 1, p) for y itself puts y in Inv. Contradiction. So every X(y) is empty.
- Then the product for X(t) is over the empty set, so X(t) has a point. Contradiction.

So no family X satisfies the defining equation, in the product reading or the natural one. This is Curry's paradox as a scheme.

*What it does not show.* It is not a derivation of a contradiction in the kernel. ∀-clauses with parameters have no introduction rule and no certificates, so P-evidence comes only from hypotheses, and the kernel cannot build the paradoxical evidence. What fails is the soundness proof: a context with a P-marked variable has no interpretation, so Theorem 9.5, 9.5′ and everything that cites them for "every user scheme" have a hole there.

*Repair.* Add to the formation of schemes (spec §3.9, kernel sheet §Schemes, setting of §9.5):

> The names of a mutual declaration may occur as marks of ∃-clauses and as the scheme R that a ∀-clause concludes. They may not occur in the parameters Π of a ∀-clause. Marks in Π are `inv`, `ps`, the object marks, gap marks, or schemes declared before.

This is strict positivity, as for INIT's signatures. It is decidable by a look at the declaration. With it, towers are built along the order of declarations. At each stage Π^≃(M) is a fixed space, and F is a polynomial functor. Ps, Grpd_k, Trunc_n, `dist` and ≈_P satisfy it: their parameters are unmarked or carry earlier marks.

*`cocart` and `cart`.* Their clause (CF-wh) is a `dist-pres` mark, and `dist-pres` reads "every `dist` family goes to a `dist` family". So `dist` stands in a parameter, and `dist` is read from the `cart` evidence of the hom maps, which is part of the same declaration. This is not the bad case. `dist` uses only the lift data ε^♮ of that evidence, never (CF-wh). So first form the towers without (CF-wh), then define `dist` on them, then impose (CF-wh) at every level as a condition. That is a sub-family of a final coalgebra. The formation condition should allow this order (a mark in Π may be a property read from the ∃-data of the evidence), and `kernel-soundness.md` §45 should say it in a sentence.

The Agda and Rocq towers (`Schemes/Tower`) already satisfy it by their types: `Forall : Name → Cell → Set` cannot mention `Tow`. So the formalized theorem is about the repaired statement.

## 2. Item 3′

Right, given S1.
- *The reading exists.* Read Cell as the space of cells of D, or of the gluing, and Tow as a family over it. The ∃-clauses are sums over spaces of cells. The ∀-factor is the dependent product along Π^≃ → Cell. Sections over a space commute with limits, and sums over a space commute with connected limits. So F preserves limits of towers 1 ← F(1) ← …, and the final coalgebra is that limit.
- *Evaluation.* An instance δ, with its evidence, is a point of Π^≃(M) over ⟦t⟧. The value of the section there lies in Tow_R(s[t, δ]). This commutes with substitution, because both sides are read at the same point.
- *Paths.* A path in Π^≃ is an `inv` cylinder with a path of Q-towers over it. In D and in the gluing `inv` cells are the equivalences, so this is the space of points of Π with their towers, and nothing extra is assumed. The restriction of scope (D, the gluing, C without the tower sources) is needed and is stated.
- *Under a binder.* Apply the theorem to the model of J-diagrams. This is (Core_J), which item 8b already uses.

## 3. Item 6′

The conclusion is right. The argument given is too short.

> **S2.** "Its transport along a path is again a coalgebra map with the same restriction to Tow, so it equals the original by uniqueness" compares two maps one path at a time. That gives a comparison for each path and no coherence between them. *Say instead:* F lives on families over the *space* Cell^≃. The instances of the templates form such a family: R := the sum over templates of the core of the interpreted generic context Θ, with its towers, mapped to Cell^≃ by the template's root. It is a map of spaces by (Core), item 8b. The recipe is a map R → F(R ⊔ Tow) over Cell^≃, again by (Core) for its terms. Finality in spaces gives a contractible space of coalgebra maps R ⊔ Tow → Tow. Any such map is a map of families, so it is natural along paths of every dimension, and nothing has to be shown afterwards.

This form also covers two things the present one leaves out. Members conjugated along limit comparisons (`former-certificates.md` §1) are members of R ⊔ Tow, because a family over a space is closed under transport. Suspended members are covered by letting R range over all suspensions.

> **S3.** §9.2 says that a scheme with a ∀-clause gets no certificate. So 6′ concerns certificates whose conclusion Q has no ∀-parameters. The ∀-clauses that matter are those of the *hypotheses*: in an entailment certificate P ⊑ Q, or for a generic P-cell in a template, the recipe may use instances inst(e, δ). Item 3′ makes them natural. Say this in 6′. The line "Computed … Closure and entailment certificates" in `kernel-soundness.md` §39.4 lists certificates among evidence at ∀-clauses. It should refer to parameter-free mark clauses only, as §46.4 does.

*In the gluing.* The argument is applied to Gl as a model. The syntactic component of the tower of a certificate instance is the unfolding of the certificate, and the semantic component is the coalgebra map over it. Both are produced by the same recipe, so the glued recipe is a coalgebra on displayed instances, and finality is used in displayed families over the syntactic towers. This agrees with row 14.

## 4. Consequences

- (S-∀) at computed evidence and `kernel-soundness.md` §46.4 rest on item 3′. They hold, given S1.
- G8 can be closed once S1–S3 are applied. Assumption lists that name items 3′ and 6′ as unread can replace them by the formation condition S1.

## 5. Owners

S1–S3 in the spec, the kernel sheet and `mark-schemes.md`: "Prove the whole kernel sound".
