# Canonicity for the open universe rules

*2026-12-27, S139. Thread "Check canonicity of the closure rule", at the coordinator's request. It takes up §4 item 1 of [`universe-rule-design-suggestions-2026-12-27.md`](universe-rule-design-suggestions-2026-12-27.md) (**D**). It uses [`mere-closure-canonicity-check-2026-12-27.md`](mere-closure-canonicity-check-2026-12-27.md) (**M**). Argument level, unread.*

> **Status.** The design is now `universe-as-last-family.md` (**L**), and its canonicity proof is written by "Design a universe of ω-categories". This note was finished when that was decided. It is kept for the model of §2, the way of removing names in §3, and §5, which says what carries over to L.

## 0. Outcome

1. **The two rules of D do not give uniform codes.** From them one gets a code for Fun(D_a, D_b) at a generic pair (a, b), but no map m : C² → C. §2 has a model where both rules hold and m does not exist. So D §2, "Read as a section", is not a derivation, and T8 is lost with it.
2. **One more rule repairs this:** if the fibre at a generic point of a groupoid is small, the family is small over the groupoid.
3. **With it, canonicity holds, by a shorter proof than for mere closure.** The names are removed one at a time in the open context. Families over a groupoid, claim (1) and the pasting argument are not needed.
4. **For L:** its (lift) already contains the third rule. The proof for closed instances is short (§5.1). For open instances there is one step that I expect to give trouble, and a way through it (§5.2).
5. The third rule is equivalent to a principle that does not mention universes: *a monic map to a groupoid is invertible if a generic point lifts* (§4). The sheet dropped this because nothing wanted used it.

## 1. The rules

K, F, π are closed, and `Small(X)`, `Small_P(q)` are as in D §2. In any context:
```
(small-form)    Δ first or last,  Small(K) for each fixed object K of Δ              ⟹   Small(U_X) for each carrier X
(small-total)   Fib(q : A → B),  Small(B),  Small_B(q)                               ⟹   Small(A)
(small-point)   P with its grpd₁ datum,  q : A → P,   x : ⊤ → P ⊢ Small(A_x)         ⟹   Small_P(q)
```
(small-point) binds x. Its term records the derivation under the binder, so checking needs no search.

*Uniform codes with it.* Take P := C² and q the family of the Fun(D_a, D_b). (small-form) gives the premise, and Small_P(q) is a section of codes by Im R_F ≃ R_D. That is m with its decoding law.

*Mere closure follows.* Its generic premises give Small(B_x) and Small(A_y). (small-point) over Core(B) gives Small_B(q), so Small of each fibre of q ; b by (small-total), and (small-point) over P gives the conclusion. The base change of a fibration is one, so the premise Fib is there.

## 2. The two rules alone are not enough

*The model.* Take diagrams X₀ → X₁ of ω-categories, and read a context as the space of its global values, so that a point ⊤ → X is a point of X₀. The rules of the sheet hold here, since none of them tests at a generic point (`without-fibration-types.md` §3). Let κ be inaccessible and L a set of size κ. Let
- K₀ be the groupoid of κ-small categories,
- K₁ be K₀ together with one more component, for L,

and F the family of these categories.

*Both rules hold.* If X is small, stage 0 gives a name k in K₀ for the whole diagram, so X₀ → X₁ is an equivalence and X is a constant κ-small diagram. A formation from such objects is again constant and κ-small. The same holds for totals.

*No m.* At stage 1 the object C² has the point (L, L), and Fun(L, L) has 2^κ objects. It is not κ-small and not equivalent to L, so it has no code in K₁. ∎

The global points do not see L. So a rule that speaks about generic points only says nothing over C². (small-point) fails in this model, as it must: take P := (∅ → ⊤), which has no points, and any family over it.

## 3. Canonicity

> **Theorem.** With the three rules, closed observations at free shapes and at ℕ are canonical, relative to the inputs of S107.

**The larger syntax.** S_{n+1} adds to S_n a name r : ⊤ → R_F(X) for every closed object X of S_n with a closed proof of Small(X) in S_n. S∞ is the union. Given a closed proof of Small_P(q) and a point x of P, the proof pulls back to Small(A_x). So G R_F(q) → G P covers, for every q that has such a proof. In M the names were attached to a fixed list of instances. Here the rules are open, so instances that mention names exist too, and the stages take care of them.

**The rows.** The family is glued by triples as in M §1. By the comparison there, a glued Small_P(q) over a given syntactic one exists as soon as all semantic fibres of q are κ-small. Conversely, a glued proof of Small gives a κ-small semantic part, by the one-way image argument.

| Rule | Row |
|---|---|
| (small-form) | the premises make the fixed objects κ-small, so the carriers are κ-small by M, Proposition 3 |
| (small-total) | B is κ-small. A semantic point of B lies over a term ⊤ → B, which lifts to Core(B), so all fibres over B are κ-small. With Fib(q) the total is |
| (small-point) | every semantic point of P lies over a term of S∞. Interpret the premise at it. So every fibre is κ-small |

**Open terms.** Open heads have to be interpreted over diagrams of shape J too, for (nat). Let X be such a diagram with a proof of Small(X). A name is a point of a groupoid that is constant along J, so the transitions of X are equivalences.
- (small-form), (small-total): formation and totals respect equivalences, so the result has invertible transitions, and it is κ-small at each vertex.
- (small-point): a point p of P at a vertex j moves along the arrows out of j, so it is a point over the part j/J. The premise there says that the fibres of q over it are small and that their transitions are equivalences. This is the conclusion at j.

All conclusions are properties, so nothing is chosen, and the comparisons under restriction are unique.

**Removing the names.** Let Q be the closed proposition z ≡ v, proved in a context (r₁ : ⊤ → Z₁, …, r_n : ⊤ → Z_n), with Z_j := R_F(X_j), and Small(X_j) proved from r₁, …, r_{j−1}. Work in Γ′ := (r₁, …, r_{n−1}).
1. Let W be the tree for Q (M §3.1). It is an object of the kernel in any context.
2. In Γ′, r : ⊤ → Z_n the proposition Q holds, so W ≃ ⊤, and Small(W) by (small-form) at ⊤, which has no fixed objects.
3. (small-point) with P := Z_n and q : Z_n × W → Z_n gives Small over Z_n. This is an instance in Γ′, which is allowed since the rule is open.
4. Z_n covers ⊤, because Small(X_n) says so. The image of R_F(W) in ⊤ is monic and Z_n maps to it, so it is all of ⊤. That is Small(W) in Γ′.
5. The tree gives Q in Γ′.

After n steps Q is proved in the empty context. ∎

*Why this is shorter.* For the closed rule, step 3 is not allowed in Γ′. So M first has to replace Γ′ by one closed groupoid, and that is what claim (1), the translation of every kernel rule into families, is for.

*Without (small-point)* the gluing still runs and gives z ≡ v with names. Step 3 has no replacement, so I have no proof of canonicity for the two rules of D alone, and no counterexample.

## 4. What the third rule says

> **Proposition.** Given the first two rules, one family with the seed ⊤, and descent, (small-point) is equivalent to:
> ```
> (mono-point)   P a groupoid,  m : M → P monic,   x : ⊤ → P ⊢ a point of M over x     ⟹    Inv(m)
> ```

*Proof.* (mono-point) gives (small-point): the image of R_F(q) in P is monic, and Small(A_x) is a lift of x. Conversely let W → P be the relative tree for m (`conjectures/outbox/directed-universe-local-descent.md` §3). At a generic x it is a point, so it is small there. (small-point) gives a code over P, and the diagonal argument gives a section of m. ∎

So there are two ways to state it:

| | (small-point) | (mono-point) |
|---|---|---|
| Speaks about | the universe | all groupoids |
| Without a universe | says nothing | a new test. For closed maps it is admissible already (claim (1) for terms) |
| What it gives | uniform codes, mere closure, canonicity by §3 | the same, and tests of properties at a generic point |
| Status on the sheet | new | known as Lemma GM, listed in §11 as "not wanted", since nothing used it |

By standard 14 the question is whether the rule is a special case of a better one. It is: (mono-point) explains it, and says in one line that *a groupoid has no more to it than its points, as far as properties go*. Its cost is that it excludes models such as the one of §2 also for the kernel without a universe. (small-point) excludes them only where a universe is present.

*Can one do without either?* Only by stating (small-form) for signatures indexed by P, with sources that are tensors over P. The grammar has no such signatures. By §2, some step from points to P is needed for uniform codes.

## 5. What carries over to the universe as a last family

### 5.1 Closed instances

| Part of the older proofs | For L |
|---|---|
| Size: M, Proposition 3, with totals of families | needed as it is. It has to be an induction on the clauses of "small": El_a is the semantic part of a glued code, U_X(Φ) is Proposition 3, F\*El is a small sum of small fibres |
| The glued U: triples (s, A, v : A → D_s) with s in GU and D the family G El | needed. Its arrows from (s, A, v) to (t, B, w) are pairs of a functor A → B and an arrow s → t of GU that agree in Fun(A, D_t) (`conjectures/outbox/directed-universe-gluing.md`, "Lift of the universal family"; checked). A comma with lax squares would be wrong |
| (lift) | The semantic part of F has small fibres: a semantic point of B lies over a term b, and the premise is interpreted there. A map B_c → glued U over G[F] is the same as a small family over B_c with a map of families to the pulled-back D. F has exactly one |
| (unit), (unit-β) | The same sentence says that the pairs (h, k) over the syntactic ones form a contractible space |
| Names, images, the tree for removing names, families over a groupoid (F, W-1) | not needed |

The section "Canonicity for the revised rule" of `conjectures/outbox/directed-universe-closure.md` is the groupoid case. *I read it, and it holds:*
- the lift of K, F uses no property of F;
- a generic premise is interpreted over an arbitrary semantic point, not only over the values of closed terms;
- given a syntactic representation, the rest contracts by semantic univalence, once the fibre is small;
- the syntactic inverse is used before its lift is made, so there is no circle.

It depends on S107 and on the size proof.

### 5.2 Open instances: the step to watch

(nat) needs open terms over diagrams of a finite shape J, in the model and in the syntax.
- *In the model* there is no difficulty. "Small" has to mean "κ-small, with invertible transitions". This is an induction on its clauses. For a family F over a diagram B it says that the squares of F are pullbacks at every point, so they are pullbacks, and the classifying maps fit together.
- *In the syntax* one has a transition B_j → B_k and a map from F_j to the pullback of F_k over B_j. The induction on "small" shows that it is an equivalence **at a generic point b**. To compare [F_j] with [F_k] by (unit) one needs it over all of B_j. That is a step from a generic point to the object, and the sheet has no such rule. In the model of §2 such steps fail.

*A way through:* the rule (lift) of L gives the step itself.

> **Lemma.** With L's rules, (mono-point) of §4 holds in every context.

*Proof.* Let m : M → P be monic, P a groupoid, with a point of M over a generic x. The relative tree W → P for m is a family, since P is a groupoid. At x it is contractible, so W_x ≡ ⊤, and ⊤ is a small expression without places. (lift) gives a code W → P over P, and the diagonal argument of M §3.1 gives a section of m. ∎

Apply it to P := Core(B_j) and the object of inverses of the comparison, which is monic. Then the comparison is an equivalence on all fibres, and so an equivalence, since both sides are families over B_j. The object of inverses over Core(B_j) is a last structure with sources extended along the fixed Core(B_j), so it is legal.

*Two remarks.*
- The tree is needed after all, but only inside this lemma, and nothing has to be removed at the readout.
- So L contains a test at generic points, for monic maps to groupoids. L §7, item 3 should say so, since the sheet lists such tests as not wanted. By §2 some step of this kind is needed for uniform codes.

## 6. Open

| Item | Owner |
|---|---|
| Canonicity of L, written in full | "Design a universe of ω-categories"; reader: this thread |
| Reading of §§2 and 5.2 | "Design a universe of ω-categories", when it uses them |
