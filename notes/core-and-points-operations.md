# Two finite operations that give back the core and the tests at points

*2026-12-23, ledger E28. Thread "Check the strict inner interchange proof". Argument level. §§1, 2, 2A are checked (`reviews/core-and-points-operations-s1-2-check-2026-12-23.md`, `reviews/full-by-image-check-2026-12-23.md`), §2C is checked (`reviews/wanted-results-and-core-2c-check-2026-12-23.md`), with its points C1, C3, C4, A2, A3 and A6 applied here afterwards. The condition on cone sources is also checked in `reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md`. Proposals, not rules. They answer O2–O4 of `without-fibration-types.md` §5. I = ⟦D¹⟧, [I, X] is the lax cotensor.*

## 0. Outcome

| Wanted result | Operation that gives it |
|---|---|
| The core of an object is a groupoid | **(susp)**: the hom of a suspension ΣY between its two poles is Y |
| A map is an equivalence if it is one on points and on homs between points. From it: (EQ-pt), (INV-pt), and (T-hom-pt) up to one computation | **(eq)** |

Both are operations over a context. They bind nothing, have no computation rule, and mention no fibration. With them, neither (G-abs) nor (wh) is needed.

**Better than (eq), added 2026-12-23: §2A.** An operation **(gen)** with one object as its whole arity, "every object is the full image of its core". It has no premise at a generic point and does not use FULL. It gives (EQ-pt), (INV-pt) and (FULL-uni) with "at a generic point" replaced by "over the core". I propose (gen) in place of (eq). §2 stays for comparison.

### Should these rules exist?

"It cannot be derived" is not a reason for either. For each: the wanted result, the earlier choice that makes it necessary, and whether it is a case of something better.

| | Wanted result | The earlier choice | A case of something better? |
|---|---|---|---|
| (susp) | the objects of Y form a groupoid Core(Y) | Core(Y) is *defined* by a limit through Y ⊗ I, whose only visible property is about maps W → Y with invertible cells. That the result is a groupoid is then a theorem about gluing. **This definition is the first suspect.** | Yes, probably: homs of pushouts. If one operation gives those, (susp) is an instance and should not be stated |
| (gen) | a fully faithful functor that hits every object is an equivalence; maps into a full subcategory | none found: it relates two notions that the kernel has anyway, the core and the arrows | It is a pair with (img). Both say that an object is its collection of objects with the arrows between them. One statement for both is not found |
| (eq) | the same | reading properties at a point ⊤ → W | Yes: (gen). So (eq) should not be added |

**Done in §2B:** with Core given by its universal property, (susp) is not needed. *What was asked:* a definition from which "is a groupoid" is immediate, and see what the universal property then costs. (susp) should wait for that and for the answer on pushouts.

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

## 2A. (gen): the same without points and without FULL

**The operation.** Let ι : Core(B) → B, and let Img(g) be the full image of a family g, the initial model of `full-by-image.md` §1: it has the objects of g and all arrows between them.

```
(gen)   arity:  B : ⋆        type:  Inv( Img(ι_B) → B )
```
In words: an object is given by its collection of objects and the arrows between them. It stands next to the operation (img) of `full-by-image.md`, Inv(G → Core(Img(g))) for G → Core(L) monic. (img) says that taking the image adds no objects. (gen) says that the core misses none.

> **(E′)** Let f : P → B be fully faithful, that is, [I, P] → P² ×_{B²} [I, B] is an equivalence. Let s : Core(B) → P with f s ≡ ι. Then f is an equivalence.

(E′) was also proposed independently in `reviews/full-by-image-check-2026-12-23.md` §4.

*(gen) gives (E′).* P is over B, with the map s from Core(B), and it has all arrows of B between its objects, because f is fully faithful. So it is a model of the signature of Img(ι_B), and initiality gives Img(ι_B) → P over B. With (gen) this is a section of f. f is monic, being fully faithful, and a monic map with a section is an equivalence. ∎
*(E′) gives (gen),* applied to Img(ι_B) → B with s := j. So the two are equivalent.

**What it gives.** Each statement has "at a generic point w of W" replaced by "over ι : Core(W) → W".
- *(EQ-pt):* a fully faithful v : J → W such that ι : Core(W) → W lifts to J is an equivalence. This is (E′).
- *(INV-pt):* let α be a k-cell of 𝒦(W, Z) that is ps, with ι_W ; α invertible. Then α is invertible. Steps 1–3 of `collage-rule.md` §5, Proposition 3, give a fully faithful v : J → W through which a map h lifts iff h ; α is invertible. So ι_W lifts, and (E′) applies. ∎
- *(FULL-uni)* for the full image of a monic g : G → Core(L): if h ∘ ι_W factors through G, then h : W → L factors through Img(g). The pullback of Img(g) → L along h is fully faithful, and ι_W lifts to it. This is the argument of `full-by-image.md` §3 with (E′) for (EQ-pt), so it does not need (Ends).
- *Lemma GM* has no content in this form, since Core(U) ≃ U for a groupoid U: a monic map with a section is an equivalence.

**Sound.** In Cat_ω, an ω-category is its space of objects with its homs. This also holds at each stage of a presheaf model, where Core is computed stagewise. So (gen) is true in the model of `without-fibration-types.md` §3, where the statements at points fail. So (gen) does not give those, and the model does not show that (gen) is underivable. I have no derivation of it.

**What it does not give.**
1. *Statements at a generic point ⊤ → W.* A user checks the cell once, at the object ι of W with parameter in Core(W), and not at a point. I know of no wanted result that needs the version at points.
2. *Lemma A1.* It says that for a groupoid C the constant map C → I\C is an equivalence, when the datum of C gives this for [I, C]. The premise "over the core" is here the claim itself. **Proposal:** put both sides in the datum: C is a groupoid when C → [I, C] and C → I\C are equivalences. Then (CORE-grpd) has to give both, from (susp) and its mirror image. To be checked.
3. *Full faithfulness tested on pairs of objects.* (E′) asks for it on all of P². The version (E″) asks only for Core(P)² ×_{P²} [I, P] → Core(P)² ×_{B²} [I, B]. (T-hom-pt) needs (E″), and also the hom formula of `inner-gap-without-globes.md` Lemma 2, whose proof uses descent over I and max. So the finite computation of §2 is not only a computation: with a generic object in the middle, I ⊗ W ⊗ I is not a finite shape.

**Truncation without (T-hom-pt).** A use of (T-hom-pt) needs "C is `trunc n`" from "its homs are `trunc (n−1)`". This can be the definition, by recursion on the numeral n, for a map K → U with U a groupoid:
- K is `trunc (−2)` over U when K → U is an equivalence;
- K is `trunc n` over U when (Core(K) ×_U Core(K)) ×_{K × K} [I, K]_U is `trunc (n−1)` over Core(K) ×_U Core(K), where [I, K]_U is the vertical cotensor.

*Correction:* for n ≥ 0 this is not the usual notion, since the walking arrow is `trunc 0` by it. Start at `trunc 0` := K → [∂D², K]_U is an equivalence, and use the homs for n ≥ 1 only (`reviews/wanted-rows-derivations-check-2026-12-23.md` §5).

Then (T-hom-pt), over the core, is the definition. What has to be proved instead is the filler: two parallel (n+1)-cells of K with any parameters agree. *Update:* `wanted-rows-derivations.md` §4 has the corrected definition, which starts at sets, and proves it equal to the usual one, given the entry (F⁺) of §2 there. (E″) of item 3 is Corollary 2 there. Both checked.

## 2B. The core by its universal property

*2026-12-23, argument level, unchecked. The answer to "try another definition of Core first".*

**What is wanted.** Core(Y) is the largest groupoid in Y: it is a groupoid, and every map from a groupoid to Y goes through it, in one way. The present definition is a limit through Y ⊗ I, and none of this can be read off from it. Say it directly instead. Let "G is `grpd_k`" be the datum of the kernel.

| Operation | Arity | Result |
|---|---|---|
| core | Y : ⋆ | Core(Y) : ⋆, ι : Core(Y) → Y |
| grpd | Y : ⋆ | the `grpd_1` datum of Core(Y) |
| mono | Y : ⋆ | Inv( Core(Y) → Core(Y) ×_Y Core(Y) ) |
| factor | Y, G : ⋆, a `grpd_1` datum of G, h : G → Y | ⟨h⟩ : G → Core(Y), ε_h : ι ⟨h⟩ ≡ h |

All arities are finite contexts. Nothing is bound and there is no gluing.

**The old rules.**
- (CORE-grpd) is given, and (CORE-tail) at the last gap follows from it. (CORE-cons) and (CORE-η) are mono.
- *(CORE-uni), for h : W → Y with W any object, follows with (gen).* Suppose h ∘ a is invertible for every arrow a of W. Let P := W ×_Y Core(Y), with projection v : P → W.
  1. v is monic, by mono. It is fully faithful, in family form: let E := [I, W], with universal arrow ã : E ⊗ I → W. The hypothesis is that the cell h ∘ ã, with parameter E, is of type ≡. This includes its naturality in E, so it covers the higher cells of W. Let E′ := P² ×_{W²} E, with ends p₀, p₁ : E′ → Core(Y). Then ι p₀ ≡ h ã₀ ≡ h ã₁ ≡ ι p₁, so p₀ ≡ p₁ by mono, over that cell. Since h ∘ ã is of type ≡, it is joined to a constant arrow. So E′ ⊗ I → E′ → Core(Y), by p₀, is a lift of h ∘ ã along ι with the given ends, and with ã it gives E′ ⊗ I → P. That is a section of the comparison [I, P] → P² ×_{W²} [I, W], and this comparison is monic because v is.
  2. ι_W lifts to P, because h ∘ ι_W has a groupoid as its domain and factors.
  3. By (E′), v is an equivalence. So h factors through Core(Y). ∎

So **(susp) is not needed.**

**The k-cores.** The same four operations with `grpd_k` in place of `grpd_1` give the largest `grpd_k` object T_k(Y) in Y. In Cat_ω it has the objects and the cells up to dimension k of Y, and above that the invertible ones. So one schema covers every numeral k, and the construction of T_k with its proof through D^± is not needed. Whether a wanted result uses k ≥ 2 decides if the schema is stated for k = 1 only.

**Sound.** In Cat_ω, and stagewise in a presheaf model: a map from a `grpd_k` object sends cells above k to invertible ones, and these are closed under composition. A map into Y that lands in T_k(Y) does so in one way.

**Compared with the limit and (susp).**

| | Limit through Y ⊗ I, with (susp) | Universal property |
|---|---|---|
| New operations | one | four |
| What they say | something about suspensions, from which the core is found to be a groupoid | what the core is |
| k ≥ 2 | a separate construction, with proofs that no longer exist | the same four |
| (CORE-uni) for a general W | part of the limit | uses (gen) |

**Superseded by §2C,** which needs no operations beyond the rule for limits. Counting operations favours the limit. By what each says, and for k ≥ 2, the universal property is better, and I propose it. If an operation for homs of pushouts is adopted for its own results, (susp) comes for free, and the comparison at k = 1 should be made again.

**Together.** Core with (gen) and (img) say: an object is a groupoid of objects with arrows between them, and a full subcategory is given by choosing some of the objects.

## 2C. The core as a limit in the kernel's own form

*2026-12-23, argument level. **Checked:** the derivations in `reviews/wanted-results-and-core-2c-check-2026-12-23.md`, and soundness of the condition on entries, with a complete proof of the Claim, in `reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md` (P1: – ×_G A needs W, or the sort, over G; say *globular* pasting context). It replaces the four operations of §2B by one entry of a cone. The derivations in §2B from the four operations stay valid.*

**The form.** A limit is an object C with maps W → C corresponding to cones Φ(W), for every W. An entry of a cone is a map e : W → T, or e : A × W → T. The core is described by maps from *groupoids* only, and that is what stops the existing form. But the groupoid can be made from W. Let

    |W| := μ( X;  η : W → X;  the grpd_1 datum of X ),

the free groupoid on W, an initial model that the kernel has. Then

> **Core(Y) := ∀(). ( e : |W| → Y ).**

So Core(Y) is an instance of the rule for limits, if an entry may have the source |W|.

**What follows, with no further rule.** Write Z for a groupoid.
1. *Reflection:* maps |W| → Z over W ↔ maps W → Z, by initiality. (Every map between groupoids under W is a map of models: the datum is a property.) So |Z| ≃ Z.
2. *ι.* The universal cone is ε : |Core(Y)| → Y. Put ι := ε ∘ η.
3. *factor.* For G a groupoid, h : G → Y is a map |G| → Y, so a map G → Core(Y).
4. *grpd.* Maps W ⊗ I → Core(Y) are maps |W ⊗ I| → Y. And |W ⊗ I| ≃ |W|: both have the same maps to every groupoid Z, since maps W ⊗ I → Z are maps W → [I, Z] ≃ Z. So [I, Core(Y)] ≃ Core(Y). The other side, I ⊗ W, is the same if the datum has it.
5. *mono.* Let f, g : |W| → Y agree on W by a cell t. Their equaliser E := |W| ×_{Y×Y} Y, with a cell of type ≡, is a groupoid:
   [I, E] ≃ [I, |W|] ×_{[I,Y]²} [I, Y] ≃ |W| ×_{[I,Y]²} [I, Y] ≃ |W| ×_{Y²} Y = E. The first step is that cotensors preserve limits, the second that |W| is a groupoid, the third that the constant map Y → [I, Y] is monic. That lemma is the Corollary of Lemma E⁺ in `invertible-cells-by-coherence.md` §4. It uses (eqv), and it must: in a model that is not complete the constant map need not be monic. It uses neither (CONN), (susp), (gen) nor a point. (The proof of Lemma 0 in `wanted-results.md` §4 has a gap: it contracts a loop.)
   So (η, t) : W → E extends to |W| → E. This is a section of E → |W|, and it gives f ≡ g, agreeing on W with t. ∎ The last clause is what gives the inverse of the diagonal Core(Y) → Core(Y) ×_Y Core(Y).

So the four operations of §2B are theorems, and neither (susp) nor (gen) is used. The k-core T_k(Y) is the same with |W|_k, the free `grpd_k` object.

**What the extension is.** The kernel already has entries of this kind, one by one:

| Entry e : S(W) → Y | The limit |
|---|---|
| A ⊗ W, W ⊗ A | the residuals A\Y, Y/A |
| A × W, which by (C1′) is μ(X, m : (A, W ▸ X) labelled) | functions A → Y for × |
| W ×_G A over a groupoid G | function objects between the members of a family (F of `wanted-results.md` §4) |
| \|W\|_k | the cores |

One rule covers them: *an entry may have as its source a construction S(W) that preserves colimits in W.* That condition is necessary, because maps W → C always turn colimits in W into limits. By the adjoint functor theorem it is also sufficient in a presentable model.

*The condition on the syntax* is proposed below. Being an initial model in which W occurs once is not enough: S(W) = A ⊔ W does not preserve colimits. Tensors do, because every operation uses W exactly once. |W| does, because groupoids are closed under colimits.

**A condition on the syntax (proposal).** Let W be the apex and X a sort. *Linear expressions* are

    L ::= W | X | A ⊗ L | L ⊗ A | A × L | L ×_G A,        A not mentioning W or X, G a groupoid.

> A signature Δ(W) with one sort X is **linear** if every entry is one of:
> 1. an operation d : L → X with L linear;
> 2. a cell r : u → v or r : u ≡ v between two maps L → X with L linear;
> 3. the `grpd_k` datum of X.
>
> **Claim.** If Δ(W) is linear, then W ↦ μΔ(W) preserves colimits. So e : μΔ(W) → T is an allowed entry.

*Proof:* `reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md` §2, for presentable models, without a formula for the free algebra. In short: each operation is unary in X, so colimits of algebras are computed on X. For an operation X × X → X this fails.

*For L ×_G A,* the apex W, or the sort X, is an object **over G**, and the limit is formed over G. The map to G is part of the base and is not an entry of Δ. (An entry X → G would not be linear.)

*Examples.* |W| has one operation W → X and the datum. A × W is given by m with source A ⊗ W, and cells. A ⊔ W is not linear, since the source of A → X does not contain W or X.

*As a judgment.* Clauses 1 and 2 are a condition on occurrences, like the variable conditions of CaTT: in the source of every entry, W or X occurs exactly once, as an input or as the base-changed factor of ×_G. Clause 3 is best read as the type of the sort: X : ⋆, or X : ⋆_k for "`grpd_k` objects". Then the rule is: *sorts have type ⋆ or ⋆_k, and every entry is linear.* All five constructions of the table pass. (The end of this section replaces ⋆_k by ordinary entries.)

> **Proposition: clause 3 cannot be avoided.** No signature with clauses 1 and 2 only has μΔ(W) ≃ |W| over W, for every W.

*Proof.* Let h : W → Y be any map. Make Y a model of Δ(W).
- Each linear L(X) has a projection L(X) → X, which forgets the A's, and L(W) has one to W. Interpret d : L(X) → X by the projection, and d : L(W) → X by the projection followed by h.
- Then every map L → X written with these operations is the projection from L, or the projection followed by h if L contains W. So the two ends u, v of each cell agree, and r is an identity.

If η is an operation W → X, it is interpreted by h. So if μΔ(W) ≃ |W|, every h : W → Y extends along W → |W|. For W = Y = I and h = 1 the walking arrow would be a retract of |I|, which is a groupoid. That is false. ∎ In general η is a term W → μΔ(W) built from the operations, and the same interpretation sends it to h.

So the groupoid sort is a real second ingredient. The wanted results that need it are "the core is a groupoid" and what rests on it, such as "ℕ is a groupoid" and (gen). The other four constructions need only ⋆.

### Is the groupoid sort a mark? The same with ordinary entries

*2026-12-23, argument level, unchecked. A question of the coordinator.*

**No sort ⋆_k and no mark is needed.** "X is a groupoid" can be two ordinary entries over the generic arrow of X:

    (f : x → y in X) ⊢ c_f : x ≡ y,        (f : x → y in X) ⊢ r_f : |c_f| ≡ f.

In words: every arrow of X is a cell of type ≡. As maps, c : [I, X] → [I, X]^≡, where [I, X]^≡ is the object of cells x ≡ y in X, a limit, and r says that c is a section of the map that forgets ≡. For level k use the generic k-cell. So

> |W| := μ( X;  η : W → X;  c;  r )

is an ordinary initial model. Nothing is assigned to X from outside, and to use the entries is to apply c and r. The higher cells of X are invertible too: a 2-cell of X is an arrow of [I, X] with constant ends, and c sends it to an arrow between cells of type ≡. From here on, clause 3 means these two entries.

**What does not go away.** They have the source [I, X]. That is an ordinary source for a signature, but it is not linear. So the condition for cone entries still has a second clause, and here is exactly why.

1. *Linear entries are not enough:* the proposition above.
2. *Sources [I, X] cannot be allowed in general.* Take one entry (f : x → y in X) ⊢ b_f : y → x, with no law, and S(W) := μ(X; η; b). The walking composite [2] is the pushout of two arrows. S([2]) has a new arrow b_{gf} for the composite. In the pushout of S(I) and S(I) as plain objects, no such arrow is there. So S does not preserve this pushout, and there is no object that represents maps S(W) → Y.
3. *What makes c, r different:* they are unique, and every arrow of a glued object is a composite of arrows of the pieces. An inverse of g f must be the composite of the inverses. So the structure on a glued object is determined by the pieces, and it exists there. This is the closure of groupoids under colimits.

**Is this closure a theorem?** Inside the kernel, yes, from the core: let Q be a colimit of groupoids X_i. Each X_i → Q factors through Core(Q), compatibly, since ι is monic. So 1_Q factors through Core(Q), Q is a retract of a groupoid, and it is a groupoid. But this uses Core, so it uses the clause. In the other direction, Core(Y) exists for all Y exactly when |–| preserves colimits. So the clause and the closure are the same statement, and the clause cannot be proved from the linear part. That is the price of having cores at all: this clause, or the limit through Y ⊗ I with (susp).

**Which cells may be inverted?** Let K be a finite context and t a cell of K. An *inversion entry* asks, for every K-diagram in X, that its cell t is of type ≡. The case K = Dᵏ with t the top cell is the generic k-cell. Uniqueness of inverses holds for every (K, t). Is that enough to preserve colimits? **No.**

*Counterexample.* Let K be the free loop, one object x with an arrow t : x → x. So every endomorphism is to be inverted. The arrows f : x → y and g : y → x have no loops but identities, so S changes neither. Glue them: now g f is a loop, and S inverts it. The pushout of the pieces does not. So S does not preserve this pushout.

So two things are used, and not one: the inverse is unique, and the cells to be inverted in a glued object are composites of such cells in the pieces. Every k-cell of a colimit is a composite of k-cells of the pieces. A loop is not a composite of loops.

*The right generality is a pasting context.* Let K be a pasting context and t a k-cell of K that is not an identity. Then the entry asks exactly that every k-cell of X is of type ≡: put a given k-cell in one place of t and identities in the others, and conversely t is itself a k-cell. So all such entries are allowed, and all of them say the same as the generic k-cell for some k.

*Cells over a linear source.* If t is a cell between two maps L → X with L linear, then the entry "t is of type ≡" is already linear: the inverse has the source L ⊗ I.

**The condition, final form.** Every entry of S(W) is one of:
1. *linear:* its target is X, and W or X occurs exactly once in its source;
2. *an inversion:* a cell t of a **pasting context** Θ over X is of type ≡. The source of the entry is [⟦Θ⟧, X].

The target X matters: with an entry X → Z, Z not a sort, there is no initial model, since morphisms keep the composite W → Z. In clause 2, Θ is a globular pasting context. There the collapse of Θ onto the given k-cell exists, because sources and targets are variables. For Gray shapes it would need a lemma.

Both are conditions on contexts of the kind CaTT has.

**Why clause 2 is there** (project standard 14).
- *The wanted result:* the objects of Y form a groupoid Core(Y). With it come "ℕ is a groupoid", (gen), and the full subcategories.
- *It is not covered by clause 1:* the proposition on projections.
- *It cannot be widened to all sources [K, X]:* without a law, reversed arrows (item 2 above) are a counterexample. With inverses, but for loops in place of a pasting context, the example here is one.
- *The choice behind it:* that cores exist. In the reference model this is the same fact as "free groupoids preserve colimits". The known alternative is the old limit through Y ⊗ I with (susp).

### Text for the spec (draft)

> **Sources over the apex.** An entry of a cone over W may be e : S(W) → T, where S(W) = μ(X; Δ) and every entry of Δ has the target X and is *linear* or an *inversion*. Linear: its source is built from exactly one occurrence of W or X by A ⊗ –, – ⊗ A, A × –, and – ×_G A over a groupoid G, with A and G not mentioning W or X. For – ×_G A, the apex W (or X) is an object over G, with its map to G given earlier in the cone or as the base of the sort, and not as an entry of Δ. Inversion: for a globular pasting context K over X and a cell t : u → v of K, the pair c : u ≡ v, r : |c| ≡ t. When Δ has only the operation that makes S(W) one of A ⊗ W, W ⊗ A, A × W, W ×_G A, the source is written in that way.
>
> **Groupoids.** G is a groupoid if it has the entries (f : x → y in G) ⊢ c_f : x ≡ y, r_f : |c_f| ≡ f. The free groupoid on W is |W| := μ(X; η : W → X; c; r).
>
> **The core.** Core(Y) := ∀(). (e : |W| → Y), with ι := e ∘ η. *Derived:* Core(Y) is a groupoid; ι is monic; every map from a groupoid to Y factors through ι, uniquely up to ≡ (by the Corollary of Lemma E⁺, that Y → [⟦D¹⟧, Y] is monic). With k-cells in place of arrows this gives the k-core.
>
> *Example.* For Y = ⟦D¹⟧ the core has the two ends and no arrow between them. A map |W| → ⟦D¹⟧ sends every arrow of W to an identity.

### Higher cells: |W| ⊗ S ≃ |W ⊗ S|

*2026-12-23, argument level, unchecked. Asked by "Rewrite the kernel summary sheet". S = Sⁿ is the free object on an n-loop of type ≡. The derivation of the higher cells of a cone (`brep-without-higher-cells.md` §2) needs this for the entry |W|. It uses the rule for limits for maps only, with uniqueness up to ≡.*

1. *Core for maps.* The derivations 1–5 of §2C (reflection, ι, factor, grpd, mono) use maps W → Core(Y) and their uniqueness up to ≡, and no higher cells of cones. For mono as a statement about Core(Y) → Core(Y) ×_Y Core(Y): its two projections to Core(Y) agree after ι, so they agree, and the diagonal has an inverse. So cells of type ≡ lift along ι at every level.
2. *G ⊗ S is a groupoid when G is.* Put Q := G ⊗ S, that is, G with one n-loop of type ≡ glued on, with parameters in G. The map G → Q factors through Core(Q), because G is a groupoid. The loop is a cell of type ≡, so it lifts along ι by 1. This gives s : Q → Core(Q) with ι s ≡ 1, by the uniqueness for maps out of Q. So Q is a retract of a groupoid, and a groupoid: the retract of an equivalence is an equivalence.
3. *[S, Z] is a groupoid when Z is.* Maps V → [S, Z] are maps V → Z with an n-loop of type ≡. That is a limit of copies of Z, and limits of groupoids are groupoids.
4. *The comparison.* W ⊗ S → |W| ⊗ S has a groupoid as target by 2, so it extends to |W ⊗ S| → |W| ⊗ S. In the other direction, W ⊗ S → |W ⊗ S| is a map W → [S, |W ⊗ S|] into a groupoid by 3, so it extends to |W|, and gives |W| ⊗ S → |W ⊗ S|. The composites agree with the identities on W ⊗ S, so they are identities by initiality, and by 3 for the one on |W| ⊗ S. ∎

*No circle:* Core is used for maps only, and the result gives the higher cells.

**Correction to §2A, item 2.** A datum on both sides, [I, C] and I\C, gives Lemma A1 for the two outer positions of an arrow. It does not visibly give the inner position, cells of the form Z ⊗ I ⊗ W → C, since Z\C is again only known to be a groupoid on one side. What is needed there is D¹ ⊗ U ≃ D¹ × U for a groupoid U. Through the core this says that Core([I, T]) → Core(I\T) is an equivalence for every T: the arrows of T, as a groupoid, are the same from either side. **Answered 2026-12-23** (`groupoid-on-the-right.md`, checked): Lemma A1 is derived for every groupoid with the one-sided datum, by gluing. Z\C has that datum, so the inner position follows, and the datum needs only one side.

## 3. (CONN)

No result that keeps its proof uses (CONN). Its uses were the certificate for Y → ⊤, (EQ-pt), Lemma GM in its old proof, the k-cores and the inner gaps for k ≥ 2. So for now it serves nothing that is proved.

*The repair in* `reviews/derive-connections-check-2026-12-23.md` *§7.* I read it. In the old kernel the argument is right: FULL with lifts in every gap gives the statement (P), and the lift of the universal arrow (V, I, Y ▸ V ⊗ I ⊗ Y) is a section of ι. The wider form of (FULL-lift) is sound for the reason given there. But the argument needs Lemma 1 of `derive-connections.md` and Lemma E, so (FIB-tr), (tr-cc) and DESC₁. They leave. So **the repair does not derive (CONN) in the new kernel**. Lemma E is even false in the model of `without-fibration-types.md` §3.

*The marks for A × I in `k-core-inputs.md` §5, Step 1*, have the same gap. That section rests on descent and leaves with it. The gap is marked there.

## 4. Open items

| Item | Owner |
|---|---|
| Independent reading of §§1–2 | requested from the coordinator |
| The computation in step 2 of (T-hom-pt) | this thread |
| (gen) and (img) as the two operations for full images, in place of FULL and (EQ-pt) | this thread, with "Make the kernel uniform in CaTT style" |
| Second look at the two repairs in §2B step 1 and §2C item 5 | "Get the groupoid core by comprehension" |
| D¹ ⊗ U ≃ D¹ × U for a groupoid U (§2C, end) | "Verify the repaired inner interchange proof" |
| Truncation by recursion, or (E″) with the hom formula (§2A) | this thread, after the list of wanted results |
| ~~Is min : I × I → I wanted?~~ **Closed: not wanted, (CONN) removed.** The map D¹ ⊗ D¹ → D¹ stays, as a map out of a free object | |
