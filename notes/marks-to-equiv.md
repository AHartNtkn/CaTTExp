# From the kernel with marks to the kernel with ≡

*2026-12-23, ledger S101. By "Verify the repaired inner interchange proof". The direction that `kernel-without-marks-rules.md` §5.3 leaves open. [argued, **unchecked**. The check is with "Decide whether the kernel needs marks".]*

(M) is the present kernel, with t⁻ˡ depending on t alone. (P) is the kernel of `kernel-without-marks.md` §1.1. "Plain" is as in `kernel-without-marks-rules.md` §5.1. A *destructor* is t⁻ˡ, t⁻ʳ, λ_t or ρ_t. A term t is **keyed** in a derivation if a destructor of t occurs in it, or if t fills a place of a term former that asks for an `inv` or `ps` cell: the cell of an `inv` cylinder in ind, the premise of ⟨h⟩ or of a lift, a marked parameter of an operation. In (P) those formers carry an element of Inv(t), or of Inv(□_t), inside the term.

## 0. Result

| Derivations of a plain statement in (M) | In (P) |
|---|---|
| Every keyed term lives over the ambient context (Theorem 1) | proved, with no transport anywhere |
| Keyed terms under binders, with reasons that agree at the instances used (Theorem 2) | proved, the same way |
| Reasons that disagree, one layer of binders (Theorem 3) | proved, with one transport at each output of a binding rule |
| Nested binders with disagreeing reasons | **open** (§5) |

No plain statement was found that (M) proves and (P) does not. The open case is not about ≡: it is already there between (M) and (M) with displayed evidence.

*Assumptions throughout.* No coherence has a destructor in its type, and projections at supplied evidence are terms and do not compute (S92, as in (M_e)). Without the second, a rule with a marked parameter x and x⁻ˡ in its output type can return a literal s, and the argument below does not cover it.

## 1. The idea

t⁻ˡ is a function of the raw term t. So the translation should be one too. Do not choose a reason for t. **Take a variable for it.** For each keyed term s of the derivation, add to the context a variable e_s for an element of Inv(s). Then two copies of s⁻ˡ have the same translation, whatever their reasons were. At the end the variables are replaced by actual elements. The statement is plain, so it does not mention them.

## 2. Keyed terms over the ambient context

> **Theorem 1.** Let D derive Γ ⊢ a : A in (M), with Γ ⊢ A plain, or plain over marks. Suppose every keyed term in D is a term over Γ. Then A has a term over Γ in (P).

*Proof.*
1. *The context.* Let S be the finite set of keyed raw terms in D, closed under keyed subterms and ordered so that subterms come first. Define T on raw terms: T is the identity on variables and formers, and T(s⁻ˡ) := the inverse built by ind from e_s, likewise for the other three. At a former that carries an element for s, T puts e_s. Let Γ⁺ be Γ, with each marked entry replaced by its three entries, followed by e_s : Inv(T s), or Inv(□_{T s}) at a `ps` place, for s ∈ S in order. T s mentions only e_{s′} with s′ a proper subterm, so this is a context once step 3 is known for smaller terms.
2. *T commutes with the substitutions that typing uses.* The context and type of a coherence have no destructor, so T(A′[σ]) = A′[T σ] on the nose. In a binding rule, a body B over Γ, Θ is instantiated at some θ. Its keyed terms are over Γ, so θ does not touch them, and T(B[θ]) = T(B)[T θ].
3. *Typing.* By induction on D, each Δ ⊢ u : B in D gives T u : T B in (P) over Γ⁺ and the rest of Δ. By step 2, equal raw types have equal translations, so no conversion is needed. A premise "t is invertible", or "`ps`", with t arbitrary, goes to an element built by the lemma for its clause (`kernel-without-marks.md` §§3, 4). The reason may be any one, because the element is used as an argument of a rule and never appears in a type. (A type can contain only the elements e_t, because every term former that holds one takes it from the table.)
4. *Closing.* Each s ∈ S is `inv` in (M). By step 3 this gives an element of Inv(T s) over Γ and the earlier e's. Substitute these one after another. T a becomes a term of T A = A. For Γ with marks, A is over the three-entry context, as in Theorem 5.1. ∎

*The one place to check* is the list of keyed places. If some former of (P) holds an element of Inv that (M) leaves out, and it is missing from the list, T is not a function of the raw term there.

*What this covers.* The whole core with (DES), all rules without binders, and binding formers whose bodies use inverses of ambient cells only.

## 3. Under binders, when the reasons agree

Under a binder e_s cannot be a variable: s may depend on the bound part, and the kernel has no functions. So choose an element ev(s) over Γ, Θ for each s ∈ S over Γ, Θ.

> **Theorem 2.** Theorem 1 holds for any D for which a choice ev exists with ev(s)[T θ] = ev(s[θ]) for every instantiation θ of a body in D and every s in that body.

*Proof.* Step 2 is the hypothesis. The rest is as before. ∎

When s[θ] is over Γ and comes from one body only, put ev(s[θ]) := ev(s)[T θ]. So the only obstacle is one raw term that is an instance of two bodies, with two reasons.

**The smallest conflict.** Let t and u be marked in Γ, and t ⊗ u a mixed cell. One body has a plain bound cell z and uses (z ⊗ u)⁻ˡ. The reason is u. Another has a plain bound z′ and uses (t ⊗ z′)⁻ˡ. The reason is t. At z := t and z′ := u both are (t ⊗ u)⁻ˡ in (M). In (P) they are two inverses, joined by a cell. No choice of ev avoids this, because in each body only one reason is available.

## 4. One layer of conflicts

> **Theorem 3.** Theorem 1 holds for D such that, inside a body, no keyed term that depends on the bound part occurs in the type of an output of a binding rule, or in the body of a further binding former.

*Proof.* Use variables e_s for the s over Γ, as in §2, and any ev(s) for the s in bodies.
- *Bodies.* By hypothesis, a body term or type B over Γ, Θ depends on its bound keyed terms through a uniform expression: B = B̂(ev(s₁), …, ev(s_n)), where B̂ is a term of (P) over variables ε₁ : Inv(s₁), …, in order. Hence T(B)[T θ] = B̂[T θ](ev(s)[T θ]) and T(B[θ]) = B̂[T θ](e_{s[θ]}). They are two points of one family over the telescope ε, which is contractible by `Inv_prop`.
- *Outputs.* Let N be an output of a binding rule at θ (a leg, pr, an ind). (P)'s rule gives N₀ : T(B)[T θ]. Define T(N) := N₀ moved along the path p_θ from ev(s)[T θ] to e_{s[θ]}. The path is one fixed term. So T(N) is a function of the raw term, and its type is T(B[θ]).
- *Rules about outputs.* β says that Λc ; leg → c[θ], and similarly for cone cells, ε and comp. (P) gives this with N₀ and T(c)[T θ]. The statement needed has T(N) and T(c[θ]). Both sides are given over a general path out of ev(s)[T θ]. By (ind) on that path it is enough at refl, where comp takes the moved N₀ to N₀. So the cell exists. It is an arrow with an element of Inv, which is how it is used. It is not the comparison cell itself, so a rule that asks for the *witness* `cmp` gets the element instead.
- *No iteration.* By hypothesis no T(N) with a transport in it stands in a body in a way that depends on Θ. So a transport is never substituted into, and no two transports have to be compared. Everything over Γ is a function of the raw term, so types over Γ agree on the nose.

Close as in Theorem 1. ∎

## 5. What is left

If a body contains an output N of an inner binding rule, T(N) has a transport along p_θ over Γ, Θ. Instantiating Θ gives a transport along p_θ[θ′], and T of the instance has one along p_{θθ′}. The two paths join the same points of a contractible telescope up to the change of ev, so there is a cell between them. The types of later terms then depend on this cell, and so on up. If the inner term is a *former* whose body has a conflict, one also needs that ∀Δ.Φ(ε) and ∀Δ.Φ(ε′) agree when ε and ε′ agree over Γ, Δ. (LIFT) at ≡ gives an equivalence of the two objects that commutes with the legs, and it is unique as such.

So the general case needs this:

> **(H)** For each raw term u over Γ, Θ there is a family of ≡-cylinders between its translations at different reasons. The family is contractible in every dimension, contains refl, and is closed under composition, substitution, and the action of every former, binding formers included.

This has the form of (GC\*) in `conservativity-reduction.md`. It should be much easier than (GC\*). There the comparisons are between terms that a strict law identifies, and two of them can differ by a braiding. Here every comparison comes from paths in properties. In the models (H) holds, because the space of reasons is contractible. What is missing is an induction in the syntax that carries all dimensions at once.

*A route that does not close it.* One can try to bind the reasons too: replace the bound part Θ of every body by Θ, e_s : Inv(s) for its keyed terms s. The translation is then a function of the raw term under binders as well, and at an instance θ one supplies e_{s[θ]}. Three things stop this.
- *Bodies of Λ.* In Λc, with c over Γ, Δ, the terms keyed in c are not part of the former, so Δ cannot bind their reasons. They have to be chosen, and Λ(c[θ′]) and (Λc)[θ′] can again have different ones.
- *Merging.* Two keyed terms s₁ ≠ s₂ of an inner body can become equal under an outer instance. The instance then binds two reasons, and the same raw former, met directly, binds one.
- *Signatures.* An entry of type Inv(s) in Δ is a (CELL), whose source must be `acc`. The source of a derived term s need not be.

The first one is enough to stop it: every use of an inverse in the body of a Λ is of that kind.

*It is the elimination of one definitional equality.* (M) is (M_e) with the equation t⁻ˡ(e) = t⁻ˡ(e′). Removing such an equation is Hofmann's theorem for extensional type theory, whose proof uses uniqueness of identity proofs to identify two transports along the same equation. Contractibility of Inv(t) plays that part here, but only up to cells.

*It is independent of the choice between marks and ≡.* The merged judgment of E32 (7) displays evidence. It has the same relation to (M). So (H) is not an argument for keeping marks, unless t⁻ˡ is to depend on t alone for ever.

## 6. Open items

| Item | Owner |
|---|---|
| Check of this note, first step 3 of Theorem 1 and "rules about outputs" in Theorem 3 | "Decide whether the kernel needs marks" |
| (H), or a direct argument for nested binders | this thread |
