# The induction rule in a kernel without marks

*2026-12-23, ledger S101. By "Find unbiased rules for the kernel", on the rules of `kernel-without-marks.md` §1.1. [argued, unchecked, except where a Rocq name is given. The Rocq file is `rocq/CylinderMoves.v`. It takes the rule as an interface over Rocq types.]*

> **Checked 2026-12-23** (`reviews/ind-without-marks-check-2026-12-23.md`). The rules hold: one inverse is enough, substitution needs no side condition, and (coh≡) can go at types over ≡. **The model of Proposition 3 does not interpret CaTT's operation case.** A corrected model there shows that no bound on the dimension is enough. No single dimension is needed, though: the witness in dimension n + 1 gives it in dimension n. Points I1–I7 are for the author.

## 0. Answers

| Question | Answer |
|---|---|
| What may A be in (ind)? | Every type of the kernel, multimap types and the five fibration types included. The motive ⋆ is definable, so it may be left out (`canonicity-without-marks.md` Prop. 4). The side condition is empty (§1) |
| Variables that depend on b and c | Not covered by the rule as written, but derived (`ind_in`, §1.3). `InvertibleCells.v` uses this silently, because its motives contain functions |
| Is one entry enough? | Yes, and the proof is shorter than for marks (§2) |
| Can \|·\| be derived? | Yes, and it should be. Then (coh→) is CaTT's rule, both cases included, and the exception for \|κ\| disappears (§3.1) |
| Can refl be derived? | **No, and the note has a gap here.** A coherence x ≡ x over a disk gives refl only at ⋆ and at arrow types. (ind) also needs it at the types t ≡ u and at multimap types. refl has to be a rule (§3.2) |
| One kind of inverse data for (inv) | Yes: a single inverse s, with s ; t ≡ 1 and t ; s ≡ 1 (§3.3) |
| (coh≡) in one form | **No.** No bound on the dimension is enough (§4). What can go is (coh≡) at types over ≡ |

## 1. The rule

### 1.1 Statement

Types: A, B ::= ⋆ | t →_A u | t ≡_A u | 𝑋⃗ ▸ Z, and the cells t →_A u and t ≡_A u over a multimap type.

```
(refl)  Γ ⊢ a : B                                                       ⟹  refl_a : a ≡_B a
(ind)   Γ ⊢ a : B,    Γ, b : B, c : a ≡_B b ⊢ A type,
        Γ ⊢ d : A[a, refl_a],    Γ ⊢ b₀ : B,    Γ ⊢ c₀ : a ≡_B b₀        ⟹  ind(B, a, A; d; b₀, c₀) : A[b₀, c₀]
(comp)  the first three premises                                        ⟹  comp(B, a, A; d) : ind(B, a, A; d; a, refl_a) ≡ d
```

What each form of A gives:

| A | Reading of ind | Condition |
|---|---|---|
| ⋆ | the constant object d, with comp := refl_d. No rule is needed (`canonicity-without-marks.md` Prop. 4) | none |
| t →_{A′} u | a cell moved along c | none. t, u, A′ may contain any former, with b and c anywhere in it |
| t ≡_{A′} u | an invertible cell moved along c. This replaces the rule's mark clause | none |
| 𝑋⃗ ▸ Z, or a cell over it | a multimap whose inputs and output depend on (b, c) | none. A gap mark is ≡-data about □_t, so it moves as a further entry (§1.2) |
| "s carries Q", Q ∈ {`cocart`, `cart`, `dist`, `dist-pres`, `cc`} | evidence moved along c | no comp. This form was missing in the first version of the note. It is now there, with the fibration structures as types, restricted to the fixed list (`reviews/kernel-without-marks-repairs-check-2026-12-23.md` P2, C2). (S-conj) at these marks is derived from it |

- *Formers inside A.* The components of A are arbitrary terms over Γ, b, c. BREP, FULL, (G-abs), opaque definitions, path and ind itself may occur in them, with b and c inside their bound parts. Nothing is asked, because every former acts on ≡ by (ind).
- *Marked entries.* b carries no mark. If B is the type of a map that also carries a fibration structure Q, the entry is (b, with Q) and nothing compares the evidence at b with that at a. This clause of (CYL-ind) has to stay too. Contracting c alone leaves a free q at a, and d is given only at the evidence of a.
- *The opacity bit* of an opaque definition is no longer needed.

### 1.2 A telescope as the type

This is derived. For A = (y : A₁, A₂(y)) with base (d₁, d₂), the first component is ind(A₁; d₁). The second is ind at A₂[b, c; ind(A₁; d₁; b, c)], with d₂ moved back along comp₁ as base. Its value at the base, moved along comp₁, is ≡ d₂ (`ind_snd`, `ind_snd_kappa`).

### 1.3 Substitution, and variables that depend on the entry

*Substitution.* Only A is under the binder:
```
ind(B, a, A; d; b₀, c₀)[σ] = ind(B[σ], a[σ], A[σ, b, c]; d[σ]; b₀[σ], c₀[σ]),      comp likewise.
```
There is no side condition, so there is nothing to check for stability.

*Under a binder.* Inside the body of a former with bound part Δ, the ambient context is Γ, Δ, and the rule is used there as it stands. a, c₀ and d may mention Δ. As before, ind may not occur in the context or type of a coherence. In a positive context Δ of BREP, an ind may occur only if no sort of Δ occurs in it: a sort inside A or d has no polarity.

*Variables after the entry.* A user often has a goal over Γ, b, c, Θ, where Θ mentions b and c. The rule has no place for Θ, and the kernel has no function types to put it into A. The needed form is

    Γ, b, c, Θ ⊢ A type,    Γ, Θ[a, refl] ⊢ d : A[a, refl]    ⟹    a term of A over Γ, b, c, Θ, with its comp.

> **Proposition 1.** This form is derived from (ind). (`ind_in`, `ind_in_kappa`)

*Proof.* Let θ : Θ[b, c], and let θ⁻ : Θ[a, refl] be θ moved back (Lemma 0 of `cylinder-induction.md`: moves have inverses on both sides). Use (ind) at the type A[b, c; shift_c(θ⁻)], where θ⁻ is a fixed parameter, with d(θ⁻) moved along comp⁻ as base. This gives an element over shift_c(θ⁻). Move it along shift_c(θ⁻) ≡ θ. At the base the two moves compose to one along a path θ⁻ ≡ θ, and that takes d(θ⁻) to d(θ), by (ind) on the path. For several entries in Θ, use telescopes as types (§1.2) and as entries (§2). ∎

*Consequence for `InvertibleCells.v`.* Its lemmas `tp`, `prop_tp`, `out_co` and `decode_onto` use motives of the form "P a → P b" or "∀ D, …". The kernel has no such type. By Proposition 1 they are still theorems of the kernel, with the quantified part as Θ. The note should say this.

## 2. One entry is enough

The proof of Proposition 0 carries over, and four of its cases disappear, because an entry of type t ≡ u is an ordinary entry and a gap mark is one too. What is left is the two-entry step, which is `ext_based`, starting from `point_based`.

*The cylinder of a later entry.* Define it by the carried value: over c₀ : δ₀ ≡ δ₀′, a cylinder from a to x′ is c_x : ind(B; a; δ₀′, c₀) ≡ x′. This is the form that Rocq checks. It is a type of the kernel, and it needs neither the lax cotensor nor square types. The square form (for a 1-cell, x ; |q| ≡ |p| ; x′) is equivalent to it by (ind) on c₀, since at refl both say a ≡ x′ up to units.

*Limit of the check.* Entries with a fibration structure are covered by the paper proof only. It uses the clause on marked entries of §1.1.

## 3. The least biased basic rules

### 3.1 The coercion

Let 1_a be the identity arrow, a coherence of CaTT. Put |c| := ind(a → b; 1_a; b, c). The note keeps |·| primitive because its associators have type t ≡ u, so a pentagon must mention |κ|. The other choice is to keep CaTT's coherences as arrows in both cases:

```
(coh)    CaTT's rule for L as it is now, operation case and coherence case, at arrow types only.
(path)   Γ ⊢ t : a → b,   w a witness for t      ⟹   path(t; w) : a ≡ b,    path°(t; w) : |path(t; w)| ≡ t
witness  w ::= coh                  if t is coh_{Δ, p→q}[σ] in the coherence case
            |  (s; l, r)            s : b → a,  l : s ; t ≡ 1_b,  r : t ; s ≡ 1_a
```

- **|·| is derived,** and no rule reads it. The types of coherences contain arrow coherences only, exactly as in CaTT. The exception for |κ|, and with it the last exception in the coherence rule, is gone.
- **Pure CaTT stays a part of the kernel, word for word.** In the note's version an associator is no longer an arrow term.
- **One rule introduces ≡** apart from refl. (coh≡) and (inv) are its two kinds of witness.
- *Nothing is lost.* A type that mentions |path(κ; coh)| is joined to the type with κ in its place, by (ind) along path°. So a cell between pastings of coerced coherences exists iff the one between the arrow coherences does.
- *Cost.* The witness `coh` is a second reading of the coherence side condition. The present kernel has the same as (COH-inv).

### 3.2 refl

In the note, refl_t is the coherence x ≡ x over a disk. The context of a coherence has only arrow variables. So this gives refl_a for a : ⋆ and for a : t → u. It does not give refl_c for c : t ≡ u, nor for a multimap. But "for ≡, any A" is used at once: Theorem 3.2 speaks about cells between elements of a ≡ b, and (comp) at A = (t ≡ u) concludes one. (ind) at such a B is not even statable without refl.

*Repair:* refl is a rule at every type, as in §1.1. It is the introduction rule that (ind) belongs to. Allowing disks with ≡-variables in (coh≡) would also work, but it puts ≡-variables into pasting contexts for this one purpose. At arrow types refl_a and path(1_a; coh) are joined, since both have coercion ≡ 1_a and the coercion is an embedding (`co_lift`).

### 3.3 One inverse in (inv)

Two inverses s, s′ are used in type theory because then the *data* are a property. Here that is not needed, since "t is invertible" is defined as (c : a ≡ b, |c| ≡ t), which is a property in any case.

> **Proposition 2.** (inv) with (s, s′; l, r) and (inv) with (s; l, r) are interderivable.

*Proof.* From two inverses, s ≡ s ; (t ; s′) ≡ (s ; t) ; s′ ≡ s′, so s serves on both sides. Conversely take s′ := s. ∎

`Inv_prop` still holds: its proof uses the rule for two inverses, which is derived. Two paths made from the same (t, s) with different l, r are joined, by the same theorem.

The form with one inverse has fewer premises, and duality exchanges l and r and nothing else. "One kind of cell" in the strict sense is also possible: a chain s ; t ≡ 1, t′ ; s ≡ 1. It gives t′ ≡ t and is again interderivable, but it is not symmetric under duality. So I recommend (s; l, r).

## 4. (coh≡) is needed in every dimension

> **Proposition 3 [sketch].** For the core with (ind), (path) from inverse data, refl, and (coh≡) for coherences of dimension 2, meaning t ≡ u for 1-cells t, u, the pentagon is not derivable. The same holds one level up at every dimension, so no bound on the dimension of (coh≡) gives the next one.

*The first case.* Work in homotopy type theory, with ≡ read as the identity type. Take K := K(ℤ, 2) as the type of objects, Hom(p, q) := ℕ × (p = q), composition (n, α) ; (m, β) := (n + m, α · β), and identity (0, refl).
- An arrow (n, α) has an inverse only if n = 0, and then it comes from the path α. So (path) from inverse data holds, and (ind) is path induction.
- For t, u with the same strict image there is t ≡ u, naturally. As associator at (n, m, k) take the usual one times ω(n, m, k) ∈ ℤ = Ω²K, with ω(1, 1, 1) = 1 and ω = 0 elsewhere. It is trivial if one argument is 0.
- The two sides of the pentagon at (1, 1, 1, 1) differ by δω(1, 1, 1, 1) = ω(1,1,1) − ω(2,1,1) + ω(1,2,1) − ω(1,1,2) + ω(1,1,1) = 2 ≠ 0. ℤ is a set, so there is no cell between them.

*Higher.* With K(ℤ, m + 1) and a cochain on ℕ of degree m + 2 that is not a cocycle, the coherences below that level are the usual ones, and the next one fails in the same way. This is Stasheff's sequence of conditions A₃, A₄, … .

*Why (ind) cannot help.* (ind) contracts a variable of type a ≡ b. The variables of a pasting context are arrows, and an associator f, g, h has no ≡-variable to contract.

**What can be left out.**
- *(coh≡) at types over ≡.* If p, q : a ≡ b, then p ≡ q follows from |p| ≡ |q|, by `co_lift`. So the witness `coh` is needed for arrows only, which is how §3.1 states it.
- *Contexts with ≡-variables.* A coherence over a pasting context some of whose variables have type t ≡ u, used through |·|, is derived by (ind) from the context where they are contracted. This supports §7 of the note on (SLOT-coh).
- *In CaTT itself* one form is enough in each context: a full term t is ≡ the coherence of its own type. In L it is not, since two full terms with the same boundary can have different strict images, such as the two layerings of two cells across an object. So the side condition ⟦t⟧ = ⟦u⟧ stays.

## 5. Proposed text for §1.1 of the note

```
(refl)   at every type
(ind)    §1.1, with the form for fibration structures and entries that carry one
(coh)    as in the present spec, both cases, arrow types only, no exceptions
(path)   §3.1, with the witnesses coh and (s; l, r)
(LIFT)   as in the note
|c| := ind(a → b; 1_a; b, c)
```
Five rules, and |·| is a definition. If fibration structures become data of their own (S97), the two extra clauses of (ind) go.

## 6. What a check should look at

1. §3.1: that no coherence type of the present spec needs an element of ≡ once arrow coherences are kept.
2. §3.2: that no use of refl at ≡ types can be avoided.
3. Proposition 3: the model of the first case, in particular that operations other than composition (whiskers and pastings of higher cells) can be interpreted. All cells above dimension 1 are paths there.
4. Proposition 1 for Θ with a fibration structure on an entry.
