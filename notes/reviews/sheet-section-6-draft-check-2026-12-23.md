# Check of the draft of sheet §6, first or last structures; and of `gen-from-cells.md`

*2026-12-23, by "Find unbiased rules for the kernel", at the coordinator's request. Argument level. The draft (`archive/sheet-section-6-first-or-last.md`) is read as a stranger to the project would read it, next to CaTT's presentation. Version of PR 3086. Are all clauses needed, is each stated once, and does the text agree with `theorem-r-new-packages-check-2026-12-23.md` §6 and F1 of `kernel-combination-attack.md`?*

## 0. Verdict

**The design is right, but two conditions in the text admit instances with no first or last structure (§1).** Both are in the wording: the sheet has the first one right, and hides the second.

| # | Point | Kind |
|---|---|---|
| 1 | *Last:* "sources linear" is asked of each Sᵢ, so (X, X ▸ A) passes. Exactly one Sᵢ may contain a carrier | **unsound as written** |
| 2 | *First:* a target over Γ needs the base model, and the text only says "has a base model, as on the sheet now". Without it (X, z : ⊤ → X, p : X → A) has no first structure | **unsound as a stranger reads it** |
| 3 | "Covariant: a morphism acts on it" is a property and not a grammar. It admits (X → Bool) → Bool | **unsound as written** |
| 4 | (nat) and (nat-β) "for cells c of every dimension" can go. The case of maps gives them, with (shape) (§2) | clause not needed |
| 5 | The type of a morphism matches the repair, since PR 3080. The reason why (nat) is not used for all of u belongs in the notes | order of the text |
| 6 | F1 matches. With point 4 it needs no sentence | simplification |
| 7 | Signature, direction and covariance are defined in a circle. (nat) is for signatures without a direction, but "a signature is given with a direction" | order of the text |
| 8 | Statements that are consequences stand inside the rule | order of the text |

(form), (lift), (unit), (nat) and (nat-β) are all needed (§3). A replacement text is in §4. `gen-from-cells.md` is right (§5).

## 1. The two conditions

**Last: one occurrence.** Take Σ = (X, m : (X, X ▸ A)) in sets, A = {a, b}. Each of the two sources is X, which is linear. Suppose (U, m) is last. The structures with one point and value a give a point p of U with m(p, p) = a, and it is the only point with this property, by uniqueness. A structure with two points x, y and m = a on the diagonal has to send both to p. So m(x, y) = a. But m(x, y) = b is allowed. So there is no last structure. A list of sources is a tensor, and X ⊗ X does not preserve colimits.

The converse error is there as well: in the instance (A, W ▸ C) the source A is over Γ and is not linear by the list, so A\C does not pass.

*Correction:* exactly one of the Sᵢ is linear, and the others are objects over Γ. "Linear" then means one occurrence of one carrier, also when there are several carriers. The sheet has "exactly one occurrence".

**First: targets over Γ.** Take Σ = (X, z : ⊤ → X, p : X → A) in sets, with A of two elements. A morphism preserves p(z), so no structure maps to all others. The reason is that structures are closed under limits only if T(⊤) = ⊤, and a constant target does not have this. The base model repairs it: it fixes the value of p, and U is first among the structures over it. So it is a part of the rule, not a convenience. "Carriers may lie over an object of Γ" does not say this.

*A shorter way to say it.* The sheet lists the values t_d and the cells d°. These are exactly the data of a morphism to t. So:

> For the direction *first*, a structure t : Σ[B] over Γ is displayed. Structures are structures σ with a morphism ! : σ → t, and morphisms are over t. When no object over Γ occurs in a target, B = ⊤, and t and ! are left out.

This uses only words that the text has already defined. It is the mirror image of the structures *under* σ of the determination lemma.

**Covariance has to be a grammar.** "A morphism of the carriers acts on it" holds for X ↦ (X → Bool) → Bool, and (X, ((X → Bool) → Bool) → X) has no first structure, by Cantor's argument. A grammar:

    K over Γ  |  X  |  ⊤  |  a limit of covariant expressions  |  A\F, F/A, A\ᵐF  |  μΣ′

with A over Γ, F covariant, and Σ′ a signature with the direction *first*, over Γ and the carriers, in which the carriers of Σ occur only in sources, covariantly. The base model of Σ′ is over Γ.
- The case μΣ′ gives S ⊗ K, K × S, |S|, ⊤ ⊔ X and the coproducts and pushouts. So every linear expression is covariant.
- *The carriers must not occur in the targets of Σ′.* For h : A → B the map μΣ′(A) → μΣ′(B) comes from (lift): μΣ′(B) is a structure of Σ′(A), by composing its operations with S(h) at their sources. With A in a target there is no such structure.
- On μΣ′, the action of h is this [–].

## 2. (nat) for maps is enough

> **Added 2026-12-23.** Enough for strength, but the program that types a morphism needs nat at a cell with its ends moved along h_a and h_b, and the derived term has other ends. So (nat) is to be stated for cells too: `opaque-unfolding-check-2026-12-23.md` P1.

Let c : u → v be a cell between multimaps (S₁, …, Sₙ ▸ T) over Γ, Σ. By (shape), c is a multimap rec c : (S₁, …, Sₙ, ⟦D¹⟧ ▸ T). Its sources are covariant, since ⟦D¹⟧ is over Γ. (nat) for maps gives

    (rec c)[σ] ; T(h)  ≡  (S(h), 1) ; (rec c)[τ].

1. Restrict to the generators of ⟦D¹⟧. At the ends this gives cells q_u and q_v of the types of nat_u(h) and nat_v(h), and over the arrow it gives the square of c[σ] ; T(h) and S(h) ; c[τ] with sides q_u and q_v. This is (nat) for c, but for the sides.
2. *The determination lemma needs only this.* There c is a loop δ, a cell of type ≡. The shape is a point with a loop, so both ends give the same q. The lemma concludes that δ(h) is trivial after conjugation with q, and so it is trivial. It does not matter which q it is.
   - *Which shape (added 2026-12-23, "Rewrite the kernel summary sheet", after a reading by "Prove SUB's binder laws").* The loop δ : w ≡ w is fed to (shape) with Θ := (x, l : x ≡ x), the free loop, and not with ⟦D¹⟧. (shape) allows this, since a boundary is any pair of parallel terms and may be the same variable twice. (nat) for the map rec δ : (S, ⟦Θ⟧ ▸ T) then gives one cell q at the one point x. With ⟦D¹⟧ there would be two cells, q₀ and q₁, one at each end. To join them one would need the lemma for w, which has the same dimension as the term that the lemma is being proved for, so that way is circular. For a term of dimension k, Θ is the k-cell with its boundary and one loop on it.
3. By the lemma q_u ≡ nat_u(h) and q_v ≡ nat_v(h): these are two candidates for one term, and at h = 1_σ both are the coherence cell, by (nat-β) for rec c and for u. So the sides can be replaced.
4. The same for ≡, and for k-cells with ⟦Dᵏ⟧, by induction on k. (nat-β) for c is the restriction of (nat-β) for rec c. ∎

*Order.* The type of a morphism uses (nat) at the ends of the cell entries r. Those are terms over earlier entries, so the induction is on Σ first and then on k.

So both clauses can be stated for maps only, in one dimension, as every rule of CaTT is. **F1 disappears with it:** a cell k between morphisms cannot be put in the place of h, and no S(k) is ever written, so no sentence is needed to forbid it. The present text agrees with F1, in the sentence "h is a morphism, and never a cell between morphisms".

## 3. The clauses, one by one

| Clause | Needed? |
|---|---|
| (form), (lift) | yes |
| (unit) | yes. (nat) for the term [–] at h = [υ] gives only that [υ] is idempotent. An object with a non-trivial idempotent, as in a weakly first structure, has the other clauses |
| (nat), maps | yes, for uniqueness and for opaque terms |
| (nat), cells | no, §2 |
| (nat-β), maps | yes, the circle example of `ad-hoc-primitives.md` §2.3 |
| (nat-β), cells | no, §2 |
| (shape) | yes, but it is stated on the sheet. Refer to it, and do not repeat it |
| "There is no entry S ≡ T between objects" | follows from the two forms of an entry. Keep it as a remark or drop it |

*Stated twice in the draft:* how the ends are moved (as k_u, k_v, and again as "the cell that moves a term u"); `lim` (in the table, in the list and on the sheet); (shape).

*Not part of the rule, move to "Derived":* "In particular (nat) at an entry d gives h_d"; the remark on opaque definitions; "no rule may say so" on coinductive inverses, which belongs to the soundness notes and to the paragraph on cells of type ≡.

*Compound conclusions.* CaTT's rules give one term each. (lift) and (unit) give a list. Say once: "a conclusion that is a structure or a morphism stands for one operation symbol for each carrier and each entry." Say also that all of them are stable under substitution in Γ, U_Σ[θ] = U_{Σ[θ]}, as for coh.

*A letter.* In the table of instances the apex is W in some rows and X in others. One letter is enough, since the apex is the carrier.

## 4. Replacement text

> ### Signatures and structures
>
> A **signature** Σ over Γ is a context that extends Γ by carriers X : ⋆ and entries
> ```
> d : (S₁, …, Sₙ ▸ T)      n ≥ 0                 an operation
> r : u → v,   r : u ≡ v                         u, v parallel terms over the earlier entries, between multimaps as above
> ```
> where the Sᵢ and T are **covariant** expressions:
> ```
> F ::= K | X | ⊤ | a limit of F's | A\F | F/A | A\ᵐF | μΣ′        K, A over Γ;  Σ′ first, with X in its sources only
> ```
> An expression is **`lim`** if μΣ′ is not used. It is **linear** if it is one of X, S ⊗ K, K ⊗ S, K × S, N ×_P S, |S|, |S|_k, with S linear, K over Γ and N → P a fibration over Γ. For N ×_P S, S lies over P by an earlier entry.
>
> - Σ is **first** if every T is `lim`. A structure t of Σ over Γ is then displayed, the base.
> - Σ is **last** if in every entry exactly one Sᵢ is linear, and the others are over Γ.
>
> The terms u, v, and those inside a limit, are any terms.
>
> A **structure** σ on A is a substitution σ : Σ[A/X]. A **morphism** h : σ → τ has a map h_X for each carrier, a cell h_d : σ_d ; T(h) ≡ (S₁(h), …, Sₙ(h)) ; τ_d for each operation, and for each r a cell of type ≡ between σ_r ▹ T(h) and S(h) ◃ τ_r, moved along the cells h_u and h_v at its ends. Here T(h) is the action of T: h_X at X, 1 at K, composition at a cotensor, [–] at μΣ′, and at a limit the cone of the legs e_i ; T_i(h), with its cells moved in the same way. The cell **h_u** : u[σ] ; T(h) ≡ S(h) ; u[τ], for a term u over the earlier entries, is
> - h_d at an entry d, and an identity at a term over Γ;
> - at a composite or a coherence, the pasting of the cells of its arguments;
> - in every other case nat_u(h), below.
>
> For a first Σ, structures come with a morphism ! to t, and morphisms are over t. When no object over Γ occurs in a target, t is ⊤ and nothing is displayed.
>
> ### The rule
> ```
> (form)     Σ first or last                        ⟹   U_Σ,   υ : Σ[U_Σ]
> (lift)     σ : Σ[A]                               ⟹   [σ] : υ → σ  if Σ is first,     [σ] : σ → υ  if Σ is last
> (unit)                                            ⟹   [υ] ≡ 1_υ
> (nat)      Σ any signature,  Γ, Σ ⊢ c : (S₁, …, Sₙ ▸ T),  h : σ → τ
>                                                   ⟹   nat_c(h) : c[σ] ; T(h) ≡ (S₁(h), …, Sₙ(h)) ; c[τ]
> (nat-β)    σ : Σ[A]                               ⟹   nat_c(1_σ) ≡ the coherence cell of this type
> ```
> A conclusion that is a structure or a morphism stands for one operation symbol for each carrier and each entry. Everything is stable under substitution in Γ.
>
> *Derived.* Naturality for cells c of every dimension, by (shape). nat_d(h) ≡ h_d, and nat is compatible with composites of morphisms. Uniqueness: the morphisms υ → σ (first), or σ → υ (last), form a contractible object. Change of structure, and terms over a variable structure, as in the draft.

A signature can be both first and last. So where it matters the direction is written: μΣ for the first structure, ∀Σ for the last. This is the notation of the draft, and U can then be dropped.

*One thing to check in this text.* "The pasting of the cells of its arguments" at a coherence is one instance of the coherence rule, after the composites at the ends are named by variables. The program has to write down that instance. "Prove SUB's binder laws" has the computation for Rocq, and should say if the wording fits it.

## 5. `gen-from-cells.md`

- *§2, the Proposition and the Corollary:* **right.** Uniqueness of lifts, because m is monic, is what makes the pushout case go through without coherence data. For the closure under G ⊗ –, use G ⊗ (X ⊗ I) = (G ⊗ X) ⊗ I, that G ⊗ G′ is a groupoid, and that G ⊗ – preserves pushouts.
- *It can be widened by recursion on ℕ.* Let X → ℕ be a family in which X₀ is cellular and X_{n+1} is made from X_n by the steps of 𝒞, uniformly in n. For x : X → B, take the locus of the n over which x lifts: the cone entry has the source W ×_ℕ X. It is monic over ℕ, since lifts are unique. It contains 0 and is closed under successor, by the steps of the Proposition over the groupoid ℕ. So it is ℕ, and x lifts. The telescope of X₀ → X₁ → … is a pushout of such families, so (gen) holds there too, for example at free ω-categories on graphs.
- *§3:* right as a description of where the argument stops. T(m) → [I, B] is the pullback of m along the source map, and that map has a section, so if T(m) → [I, B] is invertible then so is m. The circle is there.
- *§4:* right. In a model where an object is determined by its core and its homs, as in every Segal-type model, (gen) holds. So a countermodel has to have objects with more to them than their cells. The note says this in terms of generation under colimits, which is the same.
- *§5:* (gen) stays as a rule on its wanted results. Agreed.

## 6. Owners

| Item | Owner |
|---|---|
| §§1–4: the draft | "Rewrite the kernel summary sheet" |
| §1, the condition on *last* and the grammar, in `ad-hoc-primitives.md` §2.3 and `rules-from-wanted-results.md` §6.3 | "Make the kernel uniform in CaTT style" |
| A reading of §2 | "Prove SUB's binder laws", with the lemma it rests on |
| §5, the wider class | "Extend classifiers and fibration colimits" |
