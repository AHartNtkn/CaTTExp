# Check: canonicity as an algorithm (`canonicity-algorithm.md` §§2.1–2.6)

*2026-12-23, thread "Find unbiased rules for the kernel", at the coordinator's request. The note is by "Build comparison cells for closed binders". The rules are those of `spec/kernel-summary.md` §§2, 4–6. Level: paper argument, nothing run. §§3 and 4 of the note were not checked.*

## Verdict

**The method is right: the evaluator terminates, and it returns a numeral with a cell of the kernel. §2.3 cannot be implemented as written.** One definition is wrong (B1), and clauses are missing (B2). Use the clauses of §2 below.

| Point | Verdict |
|---|---|
| Values at limits (§2.2) | **B1: wrong.** Some closed tuples have no value, and for others the witness needs a theorem of descent |
| Clauses of §2.3 | rec, π and composition right; **B2: missing** are rec out of a free shape, its points, and \|c\| for c : A ≡ B between objects |
| Termination, §2.3 | right, with the statement in §3 |
| Witnesses are kernel terms | right after B1. Three are misnamed (B3), and opaque definitions have to be unfolded first (B4) |
| Function objects (§2.6) | right after B1, which is needed there even more. Witnesses through substitution are right |
| §2.4, cells of free shapes | the claim does not follow from the evaluator (B5) |

## 1. Points

**B1 (values at limits).** §2.2 takes as values the tuples (v_i) "with f_k-images equal as values", and fills the ≡-entries of the quote with the witnesses of the images.
- *A closed tuple with no value.* Let Θ = (x, y : ⋆, c : x ≡ y) and L := ∀(e : W → ⊤, r : ! ; x ≡ ! ; y), a limit over ⟦Θ⟧. Then Λ⟨1, c⟩ : ⊤ → L is closed. Its images are the values x and y, which are different.
- *A closed tuple with no witness.* Let L := ∀(e : W → ⊤, r : ! ; z ≡ ! ; z), the loops of ℕ at 0. For a closed loop r₀, eval has to return a cell Λ⟨1, r₀⟩ ≡ Λ⟨1, refl⟩. That gives r₀ ≡ refl. §2.4 says itself that this is a theorem of descent and outside the fragment. Every pullback over ℕ has this problem.
- *At function types* the condition compares closures. Two closures can be joined by a cell and be different as values, and no algorithm decides it.

**Repair: the value of a tuple keeps the cells.** A value of a limit is ((v_i), (r_k)) with v_i values and r_k closed cells between the quoted images, *unevaluated*. The quote is Λ⟨q(v_i), r_k⟩. No values are compared. Nothing is lost, since no clause returns a point that depends on what an r_k is, except through \|c\| (B2). The witness in the clause for Λ then comes from the coherence rule alone.

**B2 (missing clauses).**
1. *Free shapes.* The fragment contains ⟦Θ⟧, but no clause covers its points η(x) or rec ϑ : ⟦Θ⟧ → T.
2. *\|c\| for c : A ≡ B between objects.* The coherence rule contracts such cells (sheet §§4, 8). In the leg T ≡ T_pat, the pattern is conjugated by σ(c), so \|c\| occurs as a map, and it has to be applied to a value. (coh-β) does not remove it, since it only speaks of the identity. In a closed term of the fragment, c is an eqv or a coherence of closed equivalences. No signature entry gives such a c.

**B3 (names of witnesses).**
- eval(z) and the other base cases have a unit coherence as witness, not refl: the point is composed in front.
- At a composite, the witness is not a (coh-β) step. It is an associativity coherence followed by the witnesses of the factors. (coh-β) occurs only in the leg of the general form.
- u(θ) and the β cells are not rules of the sheet any more. The β cells are entries of [σ]. u(θ) is a derived term, given in §2.

**B4 (opaque definitions).** A closed term may use an opaque constant n : ⊤ → ℕ. No rule sees its body, so there is no cell from n to a numeral. The evaluator has to unfold opaque definitions before it starts, and the answer is about the unfolded term. The output should say so. In a kernel where a library is made of opaque definitions, this is the usual case.

**B5 (§2.4).** For a closed c : t ≡ u at a free shape, the cell c ≡ w_t · κ · w_u⁻¹ "comes from N's normal form". N is defined on coherences. In the fragment c can also be an entry π_r of a limit, a β cell or an instance of (nat). For these one needs an evaluator for cells, and eval does not have one. So the sentence states part 3 of canonicity and does not compute it. Also Θ must be a pasting context: for Θ = (x, c : x ≡ x), the cell c is not ≡ to a coherence. This does not affect the numerals.

## 2. Clauses to implement (replaces §2.3)

A term is a map or a multimap t : (X₁, …, X_n ▸ A). `ev(t; u⃗)` takes values u_i of the X_i and returns (v, w) with w : t ∘ (q u₁, …, q u_n) ≡ q v. For a closed t : ⊤ → A the input is ∗.

**Values and quotes.**

| Object | Value | Quote |
|---|---|---|
| ⊤ | ∗ | 1 |
| ⟦Θ⟧ | an object variable x of Θ | η(x) |
| ℕ | n | q(0) := υ_z, q(n + 1) := q(n) ; υ_s |
| limit of a cone (e_i; r_k) | ((v_i), (r_k)), r_k a closed cell between the images of the q(v_i) | Λ⟨q(v_i), r_k⟩ |

**Clauses.** "assoc" is one plain coherence, and · is composition of cells of type ≡.
```
ev(1; u)            = (u, unit)
ev(f₁ ; … ; f_n; u) = v₀ := u,  (v_i, w_i) := ev(f_i; v_{i−1});      (v_n, assoc · (w₁ ▹ f₂ ; … ; f_n) · … · w_n)
ev(! ; u)           = (∗, uniqueness at ⊤)
ev(η(x); ∗)         = (x, unit)
ev(rec ϑ; x)        = (v, recβ_x · w),                                (v, w) := ev(ϑ_x; ∗)
ev(υ_z; ∗)          = (0, unit)
ev(υ_s; n)          = (n + 1, refl)
ev([σ]; 0)          = (v₀, [σ]_z · w₀),                               (v₀, w₀) := ev(σ_z; ∗)
ev([σ]; n + 1)      = (v_{n+1}, assoc · (q(n) ◃ [σ]_s) · assoc · (W_n ▹ σ_s) · w),
                      (v_n, W_n) := ev([σ]; n),   (v_{n+1}, w) := ev(σ_s; v_n)
ev(υ_{e_i}; ((v), r)) = (v_i, [–]_{e_i}⁻¹)                            the leg of a pairing
ev(Λ⟨c_i, s_k⟩; u)  = (((v_i), (r_k)), N · C),                         (v_i, w_i) := ev(c_i; u)
                      r_k := q(u) ◃ s_k moved along the w_i
                      N := nat_{[–]}(q(u))⁻¹                           q(u) ; Λ⟨c, s⟩ ≡ Λ⟨q(u) ; c, q(u) ◃ s⟩
                      C : Λ⟨q(u) ; c, q(u) ◃ s⟩ ≡ Λ⟨q(v), r⟩           by the coherence rule, contracting the w_i
ev(coh[σ]; u)       = plain form: the composite clause, for the maps in σ in the order of the pattern
                      general form: the leg T ≡ T_pat, then ev(T_pat; u)
ev(|c|; u), c : A ≡ B
    c = eqv(t; s, s′; l, r)     = ev(t; u), with eqv° in front
    c = eqv(t; s, s′; l, r)⁻¹   = ev(s; u), with the cell |c⁻¹| ≡ s in front
    c = a coherence of closed equivalences:  the cell to the composite of the |c_j^{±1}| that its context displays, then the composite clause
```
- *N is legal.* q(u) is a morphism of cones from (q(u) ; c, q(u) ◃ s) to (c, s), with coherences as its cells, and (nat) at the term [–] over the cone signature gives N.
- *C is legal.* It is an instance of (coh′): the context has the two lists of legs, the cells w_i between them and the cells s_k. After contraction the type is Λ⟨c, s⟩ ≡ Λ⟨c, mv(s; refl, refl)⟩, and mv(s; refl, refl) ≡ s is (coh-β). So C is two instances: one contracts the w_i, one a cell s ≡ s′. This is the only place where the type of the leg has to be watched, because kernel equality is syntactic.
- *(ind) for witnesses.* The action of a term c[x] on a cell w : t ≡ t′ is (coh′) with Θ = (y : B) and A₀ = (y ≡ y). It is legal for every c, binders included.

The induction over n costs one use of [σ]_s for each step, and the size of the witness is linear in the number of evaluation steps, if q(n) is shared.

## 3. Termination

*Statement.* Call t computable if ev(t; u⃗) is defined for all values u⃗ of its inputs. Every term of the fragment without function objects is computable, by induction on t.
- Composites of computable maps are computable.
- [σ] is computable by a second induction on n, since σ_z and σ_s are smaller terms.
- For the general form of the coherence rule, T_pat is not a subterm of coh[σ], and it can be larger. It is a composite of components of σ and of the \|σ(c)\|, all of which are smaller. So it is computable. "Term size" as the measure does not cover this case.
- For \|c\| the induction is on c, with t and s both in it.

Cells are never evaluated, so they play no role. ✓

*A remark on strength.* rec_σ : ℕ → X has no further input, so before §2.6 a function of two arguments, such as addition, can't be defined by recursion. This is a remark on the fragment and no error.

## 4. Function objects (§2.6)

- *Values.* A closure is (c, u⃗) with c : (A, W⃗ ▸ B) and u⃗ values of W⃗. Its quote is q(u⃗) ; curry(c). In the note's clause for curry the witness is refl or a unit, depending on how the point is composed. ✓
- *Application.* ev(ev_{A,B}; (a, (c, u⃗))) = (v, assoc · β_ev · w) with (v, w) := ev(c; a, u⃗). The inputs are in the order of the multimap, so the environment splits without copying or moving anything. ✓ The other residual is the mirror image. For A\ᵐB the input is one value of the product A × (A\ᵐB), and the clause for pairs is used first. ✓
- *Termination.* Computability has to be defined by recursion on the object:
  - at ℕ and ⟦Θ⟧ every value is computable, and at a limit when its components are;
  - (c, u⃗) is computable at A\B if ev(c; a, u⃗) is defined and computable for each computable a.

  A term is computable if it sends computable inputs to computable outputs. Every clause preserves this. At [σ] with values in A\B it is the induction on n, with closures as the v_n. This is Tait's proof, as the note says. ✓ The recursion on objects is well founded, because the objects of the fragment are built from smaller ones.
- *B1 is essential here.* With the definition of §2.2, a pullback over a function object needs equality of closures. The note says that (nat) is not needed, because closures are never compared. That is true only after the repair.
- *⊗ and the unit.* A closed point of U ⊗ V has the value (u, v), with quote m ∘ (q u, q v). ✓ Going between ( ▸ A) and ⊤ → A uses (A1). Its inverse is an operation ⊤ → I, so it needs a clause, with the inverse law of (A1) as witness.

## 5. Owners

| Item | Owner |
|---|---|
| B1–B5 and the clauses of §2 in the note | "Build comparison cells for closed binders" |
| Implementation from §2 of this review, with unfolding first (B4) | "Build a runnable kernel checker and dogfood proofs" |
| An evaluator for cells of free shapes (B5) | "Build comparison cells for closed binders" |

*Tests for the implementation:* the example of §2.5; the tuple Λ⟨1, c⟩ over (x, y, c : x ≡ y); a pullback over ℕ with a loop that is not syntactically refl, projected to ℕ; \|c\| for c an eqv, and its inverse, applied to a numeral; and recursion into A\B, once function objects are added.
