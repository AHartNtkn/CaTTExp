# Can (coh′), (nat) and (unit) be one rule?

*2026-12-23, "Make the kernel uniform in CaTT style", at the coordinator's request. Argument level. §§3 and 4 are read (`reviews/one-contraction-rule-check-2026-12-23.md`): §3 holds, and §4 holds with K-1 there. Examined and not adopted (§§7, 8). Background: `morphisms-by-contraction.md` §§2, 9.*

> **Reopened 2026-12-28** ([three-simplifications.md](three-simplifications.md) §2, ledger S149). The end of §7 compares "both together" with the pure (con) system. Against the sheet, (coh) over ⊢ct with (con) has three rules in place of six, and it keeps examples 1 to 3 as single coherences. *Later the same day:* the mixed form is read and on the sheet, as the current choice.

## 0. Answer

**It can be done, and it should not be adopted.** The part of (coh′) that contracts cells of type ≡, and (nat) and (unit), are one rule (con) with one β, over a judgment Γ ⊢ E ▷ δ with three cases. CaTT's own rule (coh) over a plain pasting context stays beside it. But (con) at a cell of type ≡ is path induction, one cell at a time. The present rule says that a whole context is contractible and has one coherence, and that is CaTT's design (§7). The middle option, one rule for (nat) and (unit) only, is right but saves little (§8). **So the sheet stays as it is.** What is worth keeping from this note is §3, the two closures that are false.

The first version of this note recommended (con), by three tests: length, the condition of (nat), and mixing. They leave out the form of the coherence rule. By those tests alone:

- *Shorter:* six rules become three, with the three cases of the judgment. The judgment ⊢ct, the patterns (Θ, A₀) and ρ, and the set C of contracted entries go (§5).
- *The condition of (nat)* becomes a clause that all cases have. For ≡ and (unit) it is empty (§2).
- *Mixing* adds nothing if contexts are contracted one step at a time. **The obvious closure under context extension is false in Cat_ω,** in two ways (§3). So the judgment is not closed under extension. Iterated use of the rule gives what is true of it.

## 1. The judgment and the rule

**Γ ⊢ E ▷ δ**: E is a list of entries over Γ, and δ is an instance of E over Γ. It is read "E contracts to δ". There are three cases.
```
(≡)      (y : B,  c : u ≡ y)                 ▷  (u, refl_u)           also with c : y ≡ u
(mor)    (B : ⋆ …,  τ : Δ[B],  h : σ → τ)    ▷  (B := A, σ, 1_σ)      σ : Δ[A] over Γ;  free carriers B
(lift)   (h : υ → τ)   or   (h : τ → υ)      ▷  [τ]                   τ over Γ; Δ first, or last
         (f, κ : f|_{Dᵏ} ≡ α)                ▷  ([α], its cells)      f : (X⃗, ⟦Dᵏ⟧, Y⃗ ▸ A)
         (f, κ_d : f ; υ_d ≡ σ_d)            ▷  ([σ], its cells)      f : (W₁, …, Wₙ ▸ ∀Δ)
```
Only (mor) has free carriers. For a based first Δ the morphisms are over the base.

**The rule.** Let Φ be further entries, and C a type of cells over Γ, E, Φ.
```
(con)      Γ ⊢ E ▷ δ,    Φ ⊢ C covariant in E,    Γ, Φ[δ] ⊢ p : C[δ]      ⟹    Γ, E, Φ ⊢ con_{E,Φ,C}(p) : C
(con-β)                                                                   ⟹    con_{E,Φ,C}(p)[δ] ≡ p
```
In words: *to give a cell over a context that contracts, give it at the point.*

**Covariant in E.** The free carriers of E, and every variable whose type depends on them, do not occur in Φ or in the sources of C. The target of C is a covariant expression F (sheet §6) in the free carriers. The ends of C are any terms. If E has no free carriers, this says nothing.

(coh) is the rule of sheet §2, with t ≡ u allowed in the coherence case.

## 2. Is the condition of (nat) a case now, or still an exception?

It is a case, and Φ shows it. The entries in Φ and the sources of C are both inputs. The condition treats them alike: a free carrier may occur in the output, covariantly, and not in an input. The reason is the same for all three cases. δ is the first among the instances of E, so there is an arrow δ → e to every instance e, and C has to be carried along it.
- For (≡) and (lift) all these arrows are invertible. So every C is carried, in inputs too. In (≡) this is because c is of type ≡, and in (lift) because τ is fixed and only h varies (`reviews/unit-by-contraction-reading-2026-12-23.md`).
- For (mor) the carriers vary too, and the arrow is h, a map. So (mor) is a different situation, and one rule can cover it only with a clause that speaks about the free carriers.

What stays is that the cases record different data: (mor) has free carriers and the others have none. In (≡) the variable y may itself be an object, with c : A ≡ y. It is not a free carrier. So the clause cannot be read off as "covariant in the object variables", and "free" has to be written in the case (mor).

## 3. Mixing

**What holds.** Let Γ ⊢ E ▷ δ and Γ, E ⊢ E′ ▷ δ′. Given C over Γ, E, E′ and p : C[δ′][δ], use (con) for E at the type C[δ′], and then for E′ at C. This gives a term of C, and it is ≡ p at (δ, δ′[δ]) by two uses of (con-β). So a list of cases can be contracted, and that is **derived**. The condition is asked at each step: C covariant in E′, and C[δ′] covariant in E. Each step is one of the present rules, so nothing gets stronger.

**Two closures that are false.** Both refute natural one-line versions of the judgment. In both, A := μ(X) is the empty object, B := ⊤ and h : A → B is the only map.
1. *Conditions checked at once.* "(E, E′) ▷ (δ, δ′), for C covariant in the free carriers of E and E′." Let D be an object, E := (B, h : A → B) and E′ := (B′, h′ : B\D → B′). The type C := (⊤ ▸ B′) is covariant in B and in B′. At the point it is (⊤ ▸ A\D), and the empty object A has a map to D. With D := A, B := ⊤, B′ := ⊤\A and h′ := 1 this gives ⊤ ▸ ⊤\A, a point of the empty object. *What went wrong:* the step E′ puts B\D for B′. So C[δ′] = (⊤ ▸ B\D) is not covariant in B. Step by step, the rule refuses it.
2. *Any later entries.* "If E ▷ δ then (E, Φ) contracts to Φ[δ]", for all three cases. Let E := (B, h : A → B), Φ := (y : ⊤ → B) and C := (⊤ ▸ ∀(a : W → A, r : a ; h ≡ ! ; y)), a preimage of y. The target is covariant in B. At the point B = A, h = 1 a preimage of y is y itself. So every map h : A → B would have a preimage for every point, and for A empty and B := ⊤ this is false. *What went wrong:* y is an input over B. This is the clause on Φ.

So the word "covariant" has to be about the whole of Φ ⊢ C and about one step.

**The later entries that are allowed add nothing.** For (mor), Φ does not mention E, so it can be moved into Γ. For (lift), entries φ : Φ(h) go back to Φ([τ]) and forth again by the present rule (`reviews/unit-by-contraction-attack-2026-12-23.md` §4). For (≡), (coh′) has them now.

*A stronger condition on Φ is not needed.* Φ could be allowed to be contravariant in B, such as φ : B → D. The case is derived: use (mor) for the signature Δ with one more entry φ : (X ▸ D), at the structure σ with a new variable φ₀ : A → D over Γ. Then put φ₀ := h ; φ, and the identity cell for the entry at φ.

## 4. Strength

**Present rules from the new ones.**
- (nat), (unit) and both β are (con) and (con-β) with Φ empty.
- *(coh′) at a pattern (Θ, A₀) with Θ ⊢ct Θ₀.* Contract the cells of type ≡ one after the other. The states of the contraction are the contexts E, Φ of the steps. At the end the context is Θ₀ and the type is A₀[κ], which has a term by (coh). So coh_{Θ,A₀} is an iterated con of a (coh).
- *(coh′) in general* is the iterated con of coh_{Θ,A₀}[ρ] along C. (coh-β) is the composite of the (con-β).

**New rules from the present ones: (con) for (≡) from (coh′) and (coh-β).** Only this case is new, since p is arbitrary. *(Not quite: the new (coh) is stronger too, since it accepts terms with con(p) for any p. See K-1 of `reviews/one-contraction-rule-check-2026-12-23.md`.)*

*Step 1, Φ empty.* Let e be the generic instance (y, c) and p : C[δ]. By recursion on the dimension, C is compared with C[δ] by moves. Each move is given over e, and at δ it is trivial by cells of (coh-β).
- *Objects.* For an object X(e) in C, (coh′) at (X(δ) ▸ X(e)) and at (X(e) ▸ X(δ)) gives i_X and j_X. At δ the type is X(δ) ▸ X(δ), and the pattern is the identity of one object. So i_X[δ] ≡ 1 and j_X[δ] ≡ 1 by (coh-β).
- *Ends.* Let t(e) : (X⃗(e) ▸ Z(e)) be an end. Take A := (i_X⃗ ; t(e) ; j_Z ≡ t(δ)). At δ this is i_X⃗[δ] ; t(δ) ; j_Z[δ] ≡ t(δ). It is an instance of the pattern with entries for objects x⃗, z, for endomaps a⃗ and b, for cells α_k : a_k ≡ 1 and β : b ≡ 1, and for a multimap t, at the type (a⃗ ; t ; b ≡ t). The pattern contracts to t alone, where the type is a unit coherence. For ρ put the cells of (coh-β) for α_k and β. So (coh′) gives a cell m_t over e, and (coh-β) says that at δ it is that unit coherence.
- *Higher ends.* The move of a cell r(e) : t(e) → t′(e) is i ◃ r(e) ▹ j, composed with m_t and m_t′ at its ends. That it is ≡ r(δ) is again a type A. At δ all parts of the move are joined to trivial ones by the cells found so far. These cells are the entries of the pattern, each is contracted, and what is left is r alone.

The moves are invertible, so p moved backwards has the type C over e. At δ it is ≡ p, by the same kind of pattern with p for r. That is (con-β).

*Step 2, later entries, by recursion on the length of Φ.* Over Γ, E, Φ move each φ back by step 1. This gives φ₀ : Φ[δ], and cells w : fwd(φ₀) ≡ φ, one for each entry, each over the earlier ones. Over Γ, Φ[δ] and E, step 1 gives a term of C(e, fwd(φ₀)) from its value at δ. That value is p moved along fwd_δ(φ₀) ≡ φ₀. Then replace fwd(φ₀) by φ along the cells w, one entry at a time and the last one first. Each replacement is step 1 for the pair (z, w : fwd(φ₀) ≡ z). At δ all of it is trivial, as before.

So over (≡) the two forms have the same strength, up to moves.

**In Cat_ω** both are true for a direct reason. For (≡) and (lift), the space of E is contractible, so Γ, E, Φ and Γ, Φ[δ] are equivalent, and p is transported. For (mor) it is `morphisms-by-contraction.md` §4, "Directly".

**One sentence of the decision device has to stay.** (coh) speaks of operation-free terms t, u over a pasting context. They must be allowed to contain con for (≡), since composites of cells of type ≡ are made with it. In SC, a term of type ≡ has the value of an identity, and con_{E,Φ,C}(p) at an instance has the value of p there. This is today's sentence "a coherence over a context with cells of type ≡ has the value of its contraction". Can (coh) be restricted to terms without con? The attempt is to replace each con(p)[w, d] by p moved along coherences. To compare the two one needs the same statement one dimension higher, without end. So I do not claim it, and nothing here needs it.

## 5. Is it shorter?

*What goes from the sheet:* the judgment Θ ⊢ct Θ₀ and its paragraph, the paragraph on patterns, the premises (Θ, A₀), ρ and A[κ] = A₀[ρ] of (coh′), the display C of contracted entries with the theorem that the order does not matter, the formers coh_{Δ,A;C;Θ,A₀,ρ}, cohβ, unitβ and natβ, the two extra forms of (unit), and the sentences that compare the three rules.

*What comes:* the table of cases, (con), (con-β), and "covariant in E".

| | now | with (con) |
|---|---|---|
| rules | (coh′), (coh-β), (unit), (unit-β), (nat), (nat-β) | (coh), (con), (con-β) |
| judgments on contexts | ⊢ps, ⊢ct | ⊢ps, ▷ (one step, read off the entries) |
| term formers | coh, coh with five displays, cohβ, p⦃h⦄, unitβ, p⟨h⟩, natβ | coh, con, conβ |
| side conditions | SC, pattern, covariance in (nat) | SC, covariance in E |
| words, for the statements and their conditions | about 1,100 | about 300 for §1 here, and perhaps 500 with the readings and examples a sheet needs |

*What becomes longer.* A coherence over several cells of type ≡ is one term now, and is an iterated con then. For example the composite of c and d is con along d of c, and associativity is con along three cells, of a coherence between composites of refl. Terms for coherences with n cells of type ≡ have n nested binders. The elaborator writes them, and it can keep "contract all of them, highest dimension first" as an algorithm. The theorem on orders (`contraction-without-display.md`) then shows that this algorithm finds a contraction if there is one. It leaves the trusted text.

*Two terms that are equal now* may be different then: two orders of contraction give different iterated con. They are joined by a cell of type ≡, by (con) at that type.

## 6. Two objections, and the verdict

1. *Is it in CaTT's style?* (coh) becomes nearly the published rule, extended by t ≡ u in the coherence case and by the value of con in SC (§7, example 2). (con) is a rule with a given term p, and that is not the form of CaTT's rule, whose conclusion has no term as input. But (nat) and (unit) have that form already. The present (coh′) avoids it for cells of type ≡ only by the pattern, which says in effect "p is a coherence". `ad-hoc-primitives.md` §2 explains why the pattern may not be a plain pasting context: a given cell d : P ≡ Q has to be moved. With (con) one takes p := d.
2. *Is it only three rules under one name?* The cases of ▷ are three statements of the same kind, "this is a first instance", and each has its own reason. A new universal property would need a new case. But the parts that were stated three times, namely types, terms, β, stability and the reading in words, are stated once. The soundness, canonicity and Theorem R arguments also share one shape: a value prescribed at the point is extended along δ → e.

**Verdict.** On length, on the condition of (nat) and on mixing, (con) does well. The gain is mostly in (coh′). There it is bought by giving up the coherence rule over contractible contexts, and §7 shows that this is the wrong trade.

## 7. Is it closer to CaTT? Examples

In CaTT, contractibility is a property of a whole context, and each type over it that satisfies the side condition has one coherence. Θ ⊢ct Θ₀ keeps that for cells of type ≡. (con) replaces it by a rule with a given term p, used once for each cell. Four examples, with "now" for (coh′) and "(con)" for the proposal.

**1. Associativity of three cells.** Let Δ₃ := (x, y, c : x ≡ y, z, d : y ≡ z, w, e : z ≡ w).
```
now      c · d   :=  coh_{(x,y,c,z,d), x ≡ z}
         assoc   :=  coh_{Δ₃, (c · d) · e ≡ c · (d · e)}
(con)    c · d   :=  con_{(z,d), x ≡ z}(c)
         assoc   :=  con_{(y,c), (z,d,w,e), A}( con_{(z,d), (w,e), A₁}( con_{(w,e), A₂}( coh_{(x), A₃} ) ) )
```
Here A is the type of assoc, and A₁, A₂, A₃ are its instances after one, two and three contractions. A₃ is (refl · refl) · refl ≡ refl · (refl · refl).
- The new term has three nested binders and three intermediate types. The order of the three contractions is a choice, and each order gives another term. The composite c · d is also a choice: contracting c instead of d gives another one.
- For the pentagon it is one coherence now, and four nested binders then.

**2. Interchange with one invertible cell.** Let Θ := (x, y, f, f′ : x → y, α : f ≡ f′, z, g, g′ : y → z, β : g → g′).
```
now      coh_{Θ, (f ◁ β) ; (|α| ▷ g′) ≡ (|α| ▷ g) ; (f′ ◁ β)}
(con)    con_{(f′,α), (z,g,g′,β), A}( coh_{(x,y,f,z,g,g′,β), (f ◁ β) ; (|refl| ▷ g′) ≡ (|refl| ▷ g) ; (f ◁ β)} )
```
The two are nearly the same length, since one cell is contracted. But the inner coherence has |refl| in its type. That is a term made with (con), so SC has to know its value. So (coh) does **not** become CaTT's published rule literally, as §6 says. Without a cell of type ≡ in the context it still needs the clause for them.

**3. A triangle identity.** Over (x, y, c : x ≡ y) let η : refl_x ≡ c · c⁻¹ and ε : c⁻¹ · c ≡ refl_y be the coherences of these types.
```
now      coh_{(x,y,c), T}                T := the pasting of η ▷ c, the associator and c ◁ ε is ≡ to the pasting of the unitors
(con)    con_{(y,c), T}( coh_{(x), T[x, refl]} )
```
One more layer in (con), and here also η, ε, the inverse, the composite, the associator and the unitors inside T are nested terms. So T[x, refl] is a type between terms con(…) at refl. None of them reduces, and SC evaluates them all. Now, the same evaluation is done once, for a coherence whose type mentions coherences only.

*A triangle for given data* (t, s, l, r of (eqv) as variables) is no coherence in either system, since that context does not contract. It is derived in the same way in both.

**4. Moving a given cell.** Let d : P(u) ≡ Q(u), where P and Q contain other formers, and move d along c : u ≡ y.
```
now      coh_{Δ, P(y) ≡ Q(y); {c}; (p, q, d : p ≡ q), p ≡ q, (P(u), Q(u), d)}         Δ := (…, d, y, c)
(con)    con_{(y,c), P(y) ≡ Q(y)}(d)
```
Here (con) is better. The general form of (coh′) has to describe d as an instance of a pattern.

| | (coh′) with ⊢ct | (con) |
|---|---|---|
| 1–3, coherences | one term for one context and type, found without search | nested, with choices of order |
| 4, moves over other formers | five displays | one step |
| what is contractible | a whole context, as in CaTT | one entry, as in path induction |

Examples 1 to 3 are the everyday use, and they are what CaTT is about. Example 4 is what elaborators write. So (coh′) stays. That it needs a pattern in example 4 is a cost of having other formers beside coherences, and not a sign that the coherence rule is wrong.

*Both together?* One could keep (coh) over ⊢ct, for examples 1 to 3, and use (con) at ≡ in place of the general form of (coh′), for example 4. Then every coherence over ⊢ct is derivable from the others in a second way (§4). So the kernel would have one rule more than it needs, and path induction would be primitive. Now it is derived.

## 8. The middle option: (nat) and (unit) as one rule

Keep (coh′) and (coh-β). Take (con) and (con-β) with the cases (mor) and (lift) only, and Φ empty.

- *It holds.* §3 shows that nothing is added.
- *Two rules and two formers go.* In their place come the judgment ▷ with its cases, and the clause "covariant in E". The cases have to be written out with the same premises that the two rules have now. The reading in words and the β are said once instead of twice.
- *The clause stays an exception.* It speaks about free carriers, only (mor) has them, and there are only two kinds of case left. The two situations differ: in (unit) τ is fixed and nothing but a point of a contractible space varies, and in (nat) τ varies too and 1_σ is only the first.

So it is the same content with a common name. The sheet already says in one sentence that (coh′), (nat) and (unit) have the same form, and what is contracted to what in each. I would leave it at that. If a third universal property ever needs such a rule, the judgment ▷ is the place for it, and then the common rule pays.
