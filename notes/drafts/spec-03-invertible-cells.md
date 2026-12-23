# Draft: chapter 3, the parts that change

*2026-12-23, ledger S105. By "Decide whether the kernel needs marks". Draft text for `spec/03-invertibility-markings.md`, from `notes/invertible-cells-by-coherence.md`, with the repairs R1–R7 of its check and the comparison cell (coh-β) of `notes/canonicity-one-coherence-rule.md`. The spec is unchanged. This text can go in once the fibration types of §3.9 are gone, or together with that change. It replaces the introduction, §3.2 up to "Objects with data", and the first part of §3.3. The last section lists the smaller edits.*

---

# Chapter 3. Invertible cells

The lax core makes every interchanger across objects directed. Pseudo transformations, groupoids and equivalences need invertible cells. So beside the arrow type t → u there is a type **t ≡ u** of invertible cells from t to u.

There is one rule for them, and it is the coherence rule of chapter 1. In CaTT, a coherence is a term over a pasting context. Here the context may also contain invertible cells. An invertible cell c : u ≡ y says that y is another name for u. So replace y by u and c by an identity. If the coherence rule accepts what is left, it accepts the original.

- With no invertible cells in the context, this is CaTT's rule.
- With only invertible cells, it is Brunerie's rule for weak ω-groupoids.

One operation, (eqv), turns an arrow with an inverse into an invertible cell. Everything else in this chapter is defined or derived.

**Why the type is there.** Every universal property is stated with it: a limit, a free object or a function object has comparison cells, and they are invertible. So are the cells that say two things are the same. That is the wanted result. (Chapter 0, §0.7. The older reason, that no finite context of arrows presents an invertible cell, is true but is no reason to add a rule.)

## 3.1 Notation

*(unchanged)*

## 3.2 The type of invertible cells

```
A, B ::= ⋆ | t →_A u | t ≡_B u           For →, A is ⋆ or an arrow type.
                                         For ≡, B is any type of cells, or t and u are parallel multimaps.
```

### Contraction

Let Δ be a context, and let c : u ≡_B y or c : y ≡_B u be an entry of it, where y is a variable and u does not mention y. **Contracting** c removes y and c from Δ, and puts u for y and refl_u for c in the later entries. A context is contracted along several cells one after the other. The result is a context Γ₀ and a substitution κ from Γ₀ to Δ.

*Example.* Take f, f′ : x → y, c : f ≡ f′ and g : y → z. Contracting c gives f : x → y and g : y → z.

A loop c : x ≡ x cannot be contracted, since both ends are the same variable.

### The rule

Call Θ, with a type A₀ of cells over it, a **pattern** if
1. Θ contracts, along all its cells of type ≡, to a pasting context Θ₀;
2. the types in Θ and A₀ are built from variables and from coherences whose own contexts and types are patterns;
3. A₀, after contraction, satisfies the side condition SC of chapter 1 over Θ₀. If A₀ is a type t ≡ u, it has to be the coherence case.

```
(coh)    (Θ, A₀) a pattern,   Γ ⊢ σ : Θ                               ⟹  coh_{Θ, A₀}[σ] : A₀[σ]
```

*Example.* From the context above, f ; g ≡ f′ ; g. After contraction it says f ; g ≡ f ; g, which is in the coherence case. So whiskering takes invertible cells to invertible cells.

**Types with other formers.** The type of a coherence in CaTT contains only variables and coherences. Moving a cell along c : a ≡ b needs more, since its type may contain any former of the kernel. So the rule has a second form. The pattern is asked for only after the contraction, up to a substitution:
```
(coh′)   Δ contracts to Γ₀ by κ,   Δ ⊢ A a type of cells,
         (Θ, A₀) a pattern,   Γ₀ ⊢ ρ : Θ,   A[κ] = A₀[ρ],   Γ ⊢ σ : Δ     ⟹  coh_{Δ, A; Θ, A₀, ρ}[σ] : A[σ]
(coh-β)  the same premises,   Γ ⊢ γ : Γ₀                                  ⟹  a cell  coh_{Δ, A; Θ, A₀, ρ}[κ][γ] ≡ coh_{Θ, A₀}[ρ][γ]
```
Here A[κ] and A₀[ρ] are the same expression, so both sides of (coh-β) have the same type. (coh-β) says that the new term is the pattern's term when the contracted cells are identities. The first form is the case Δ = Θ, A = A₀, with nothing contracted. Some cells of type ≡ may stay in Γ₀, where they are treated like any other entry.

*Example.* Let L(y) be an object built from y by any formers, and c : x ≡ y. The type L(x) ≡ L(y) contracts to L(x) ≡ L(x). That is z ≡ z with z := L(x). So L(x) ≡ L(y) has a term, and at y := x, c := refl it is joined to refl.

**Why (coh-β) is there.** Take a loop w : x ≡ x and a cell c : x ≡ y. Contracting c shows that x ≡ y has a term. Without (coh-β) that term could be c, or w · c, and no rule would say which. So a circle would have closed loops that are not joined to any power of its generator (`notes/canonicity-one-coherence-rule.md` §1). The first form needs no such cell, since there it is itself a coherence.

### Definitions
```
refl_a   :=  the coherence x ≡ x over one generic cell x : B, at a : B
|c|      :=  the coherence x → y over (x, y, c : x ≡ y)
Inv(t)   :=  (c : a ≡ b,  d : |c| ≡ t)                                    for t : a → b
```
|c| is the arrow that underlies c. An element of Inv(t) says that t is invertible. It is two entries, not one.

### The operation (eqv)
```
(eqv)    t : a → b,   s, s′ : b → a,   l : s ; t ≡ 1_b,   r : t ; s′ ≡ 1_a      ⟹  eqv(t; s, s′; l, r) : a ≡ b
                                                                                   eqv°(t; s, s′; l, r) : |eqv(t; s, s′; l, r)| ≡ t
```
An arrow with an inverse on each side comes from an invertible cell. a and b are objects, arrows, or parallel multimaps, with t in the last gap. A user who has proved that t is an equivalence can then use it wherever an invertible cell is asked for. The rule is an assumption. It does not follow from (coh), because contraction starts from a cell of type ≡ and never from an arrow. l and r have type ≡. With arrows in their place, every adjunction would be an equivalence.

### Conditions

- **The value of a term in SC.** SC compares terms in the free device 𝔉(Θ₀). There a term of type t ≡ u has the value of the identity on t, and so has its arrow |c|. A coherence over a context with cells of type ≡ has the value of the coherence over the contracted context.
- **Multimaps.** In chapter 8 the contexts are planar, and Θ₀ is a planar pasting context with the condition of (SLOT-coh). For cells in a gap between the inputs, one more kind of Θ₀ is accepted: the cells of a single multimap, all in one gap g, with A₀ in the same gap. This gives the identity of a multimap and |c| in every gap.
- **Where cells of type ≡ may occur.** In contexts and in patterns. Not in a signature (chapter 9, §9.3) or an index (chapter 6). There, an arrow that should be invertible has a **label**, and the context that the former computes contains the entries of Inv. A signature with an entry S ≡ T between objects would give A ≡ B for all A and B.
- **Terms of the second form,** (coh′), are not allowed inside a pattern. In a positive context they do not mention a sort.
- **No infinite towers.** No rule concludes a cell of type ≡ from a certificate or from infinitely many cells. This is also a condition on rules added later. It is why the kernel is sound in the inductive model as well as in the coinductive one (§3.10).

**Decidability.** A term displays Δ, the cells to contract, A, Θ, A₀ and ρ. The checker computes κ, compares two expressions, and decides SC. It searches for nothing, and nothing computes.

**What is refused.** These have no term, as they should:

| Type | Reason |
|---|---|
| y → x from an arrow f : x → y | SC fails |
| x ≡ y from an arrow f : x → y | SC fails |
| c ≡ refl for a loop c : x ≡ x | nothing to contract |
| c ≡ d for c, d : x ≡ y | after contracting c, d is a loop |
| the reverse interchanger of two directed cells | its sides have different values in 𝔉 |

**The duality.** D(t ≡ u) := (Dt ≡ Du), and D of a coherence is the coherence over the dual context and type. D(eqv(t; …)) is the inverse of eqv(Dt; …) where D reverses t.

**How invertibility is written in this spec.** "t is `inv`" means that an element of Inv(t) is given. An entry (x : a → b)^{inv} of a context stands for three entries: x : a → b, c : a ≡ b, d : |c| ≡ x. A substitution into such an entry supplies a term t and an element of Inv(t). A cell written t ≅ u is one of type t ≡ u, or its arrow, whichever the place asks for.

### Objects with data

*(unchanged)*

## 3.3 What is derived

Each line of the first table is one coherence. The context is given, and the type after contraction shows why it is accepted.

| Statement | Context | After contraction | Old name |
|---|---|---|---|
| the inverse c⁻¹ : y ≡ x | x, y, c : x ≡ y | x ≡ x | (DES) |
| the composite c · d : x ≡ z | x, y, c, z, d : y ≡ z | x ≡ x | |
| c⁻¹ · c ≡ refl, and c · c⁻¹ ≡ refl | x, y, c | both sides are cells over a point | λ, ρ |
| \|c · d\| ≡ \|c\| ; \|d\| | x, y, c, z, d | 1 ≡ 1 ; 1 | (OP-inv) |
| f ; g ≡ f′ ; g | f, f′, c : f ≡ f′, g | f ; g ≡ f ; g | (OP-inv), whiskering |
| the interchanger of c with a directed β, as a cell of type ≡ | c : f ≡ f′, β : g → g′ | f ▷ β on both sides, up to units | (INV-fac) |
| a coherence of the coherence case, as a cell of type ≡ | a pasting context | itself | (COH-inv) |
| t ≡ t′ and Inv(t) give Inv(t′) | x, y, c, t, d : \|c\| ≡ t, t′, q : t ≡ t′ | x ≡ x, and 1 ≡ 1 | (S-conj) |

More generally, let t be a coherence of the operation case over a pasting context, with cells of type ≡ among its top cells. If all top cells are of type ≡, contraction gives an identity, so t comes from a cell of type ≡.

**Induction.** Moving structure along an invertible cell is a theorem, for every type of cells.

> **Proposition 3.3.1.** Let Γ, y : B, c : a ≡_B y ⊢ A be a type of cells, with any formers in it, and d : A[a, refl_a]. There are terms
> ind(A; d) : A over Γ, y, c, and comp(A; d) : ind(A; d)[a, refl_a] ≡ d.

*Proof.* Contract c in the context (Γ, d, y, c). The type A becomes A[a, refl_a], which is the type of d. The type of a generic cell, over that cell and its boundary, is a pattern. So (coh′) applies, with ρ sending the generic cell to d. By (coh-β), ind(A; d)[a, refl_a] is the coherence "x has the type of x" at d, that is, the composite of the single cell d. This is ≡ d by one more coherence. ∎

So induction is a single instance of the rule in every dimension. (Checked by "Decide whether the kernel needs marks". `tools/contractible-contexts/canonical.py` runs dimensions 1 to 3.) Without (coh-β) one can still build an ind and a comp, by recursion on the dimension of A (`notes/invertible-cells-by-coherence.md` §4), but other terms stay undetermined.

For a multimap type, the pattern is a generic multimap with its own type (not run). Induction into a telescope, and with later variables that depend on y and c, are derived as before (`notes/ind-without-marks.md` §§1.2, 1.3). Later chapters call the general case **(CYL-ind)**.

**What needs (eqv).** Let ê be (eqv) corrected so that ê at an identity is joined to refl.

| Statement | Old name |
|---|---|
| Inv(t) has an element iff t has an inverse on each side | inv-intro |
| the inverse of eqv(t; s, s′; l, r) is joined to s and to s′ | computation of projections |
| \|c\| ≡ \|c′\| gives c ≡ c′ (Lemma E of `notes/invertible-cells-by-coherence.md`) | |
| Inv(t), and the data of (eqv) for t, are properties: any two elements are joined | comparison of evidence |

*(The rest of §3.3 is unchanged, from "The names in the table stay in use", except as listed below.)*

---

## Other edits to the chapter

- **§3.3, "Inverses".** "all built from e by (ind)" becomes "all coherences over the entries of e".
- **§3.3, "Lifts".** (LIFT) has a form for ≡: from θ : R u ≡ R u′ it gives a cell u ≡ u′. This is what was called (LIFT-inv). It is part of the change to chapter 7.
- **Everywhere.** "(path) with the witness `data`" becomes "(eqv)", "the witness `coh`" becomes "(coh)", "the witness `lift`" becomes "(LIFT) at ≡", and "the witness `cmp`" goes, since comparison cells have type ≡.
- **§3.4.** No change to the statements. In Proposition 3.4.1, "a coherence over a disk" stays.
- **§3.7.** Add the comparison with a separate induction rule and list of witnesses (the kernel of 2026-12-23, ledger S101): one rule in place of seven pieces, and one term for a composite with several invertible cells, where the former rules needed one induction for each. The rule with (coh-β) proves the same as its first form together with (ind) and comp (`notes/canonicity-one-coherence-rule.md` Prop. 3).
- **§3.7, conservativity.** The theorem was proved for the former rules. The new rules derive the former ones, by Proposition 3.3.1 and (eqv), at types of cells and multimap types. The converse is argued only for coherences whose types contain no earlier coherence over a context with cells of type ≡. The rest is open.
- **§3.10, soundness.** `notes/reviews/invertible-cells-by-coherence-s6-check-2026-12-23.md`: sound in complete models. Canonicity for the rule with (coh-β) is argued in `notes/canonicity-one-coherence-rule.md`, unchecked.
- **§3.10, Status.** The Rocq files on refl, (ind) and (path) are about the former rules.
