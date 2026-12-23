# One lifting rule for the kernel's universal properties

What S. Mimram's "An unbiased simply typed combinatory logic" (CSL 2026, [PDF](http://www.lix.polytechnique.fr/Labo/Samuel.Mimram/docs/mimram_cccatt.pdf)) can and cannot do for this kernel. Earlier notes on the paper: `internal-hom.md` §5.7 (summary) and `archive/closed-structure.md` Parts A and C (planar and higher versions). The companion note on naturality is [parametricity-axiom.md](parametricity-axiom.md).

Tags: [Rocq] checked in `rocq/Kernel/Lift.v`; [argued] a hand argument; [known] shown elsewhere in the notes.

## 1. Result

1. Mimram's rule, "a type that passes a shape test is inhabited, and any two inhabitants are equal", is unsound as a rule for lax limits, and no shape test can handle initial models (§2). [argued]
2. The version that survives replaces the type by an *extension*: an object or cell v together with an invertible comparison of its restriction with a given θ. This is the schema (LIFT) of spec ch. 7, §7.1.
3. With it, about twelve rules become one schema in two clauses and a table with one row per former (§3). At BREP (Φ = X), FULL and SUB this has been checked in Rocq (§4).
4. The change is in the presentation. The same instances are derivable, so expressive power, decidability, soundness and canonicity do not move. [argued]

## 2. Why the rule on types fails

Mimram's rules: if Θ | Γ ⊢ A is a pasting type (proof search is deterministic, no two hypotheses have the same target variable), it is inhabited, and any two terms of it are equal. This is right for the simply typed λ-calculus because such a type has exactly one inhabitant up to βη.

**Lax limit of one arrow.** Take W, e : Y₀ → Y₁, c₀ : W → Y₀, c₁ : W → Y₁ and c_e : c₁ ⇒ c₀ ; e. The maps W → lim(e) include ⟨c₀, c₁, c_e⟩ and ⟨c₀, c₀ ; e, 1⟩. In Cat with W = Y₀ = ⊤, Y₁ = [1], e = 1 and c₁ = 0, the limit is [1] and these maps are the objects 0 and 1. Equating them equates their projections: with Y₀ = W, c₀ = 1, e = g, c₁ = f and c_e = α, it makes f ≅ g for every 2-cell α : f ⇒ g. So the rule supplies a reverse for every lax cell.

**Initial models.** Over z : ⊤ → Z and s : Z → Z, the type ℕ → Z has rec(z, s), rec(z, s ; s) and rec(z ; s, s). In Set at Z = ℕ these are n, 2n and n + 1. They use the same variables at the same types, so no test on shapes picks one.

**Bodies under a binder.** BREP's body lives over Γ, Δ, and the premises of FULL and SUB are judgments at a generic point. Neither is a hypothesis in a closed context, so a rule on closed pasting types cannot state them.

**Where it works.** ⊤, finite products, loop-free pseudo limits, and balanced planar sequents for ⊗, \ and / (`archive/closed-structure.md`, Theorem A). [argued; the planar case is known] There its cells are already derivable, so it is useful as a surface command (write a type, get the term), not as a kernel rule.

## 3. The schema

A row is a restriction R : X → Y with a condition saying which θ it admits. For every row:

```
(LIFT₀)       θ an object of Y that the row admits     ⟹  lift θ in X,        cmp θ : R(lift θ) ≅ θ       inv
(LIFT_{k+1})  u, u′ parallel k-cells of X,
              θ : R u → R u′ that the row admits        ⟹  lift θ : u → u′,    cmp θ : R(lift θ) ≅ θ       inv
(LIFT-inv)    θ inv                                     ⟹  lift θ inv
```

(LIFT-inv) holds at every row for k ≥ 1. It was stated for BREP, FULL, SUB and DESC first, and was extended to G-abs and tr on 2026-12-22 (S88(d); `marks-soundness.md` §11, "The rows G-abs and tr"). It is needed there: η and the comparison of two lifts are lifts of `inv` cells, and they must be `inv`.

| Row | R | Which θ are admitted | Rules it replaces |
|---|---|---|---|
| BREP | (W → ∀Δ.Φ) → cones to Φ over Γ, Δ, by the legs | all | BREP-intro, BREP-β, (higher), LAM-inv |
| FULL | (W → Full) → (W → X), by ι | at level 0, the generic-point premise; above, all | FULL-uni, FULL-lift, FULL-inv |
| SUB *(removed from the kernel, PR 2294; the core is a limit term, spec 06 §6.9)* | (W → Sub) → (W → X), by ι | the profile's premises, or θ inv | SUB-uni, SUB-lift, SUB-cons |
| G-abs | Sect(P → Y) → Sect_g(P_g → Y_g) | all | the conclusion of (G-abs) |
| tr | the restriction along a distinguished χ, such as λ_c, in (tr-lift) | all | the conclusion of (tr-lift) |
| DESC | R_μ on fibrations over glue | all; at partial μ, cocartesian θ | DESC₀, DESC_{k+1} |

**Worked example, products.** The product Y₀ × Y₁ is the BREP row for two objects with no arrow. R sends f : W → Y₀ × Y₁ to the pair (f ; p₀, f ; p₁).
- LIFT₀ at (a, b) gives ⟨a, b⟩ with ⟨a, b⟩ ; p₀ ≅ a and ⟨a, b⟩ ; p₁ ≅ b.
- Uniqueness is not a separate rule. If f also has f ; p₀ ≅ a and f ; p₁ ≅ b, composing gives an invertible θ : R⟨a, b⟩ → R f. LIFT₁ and LIFT-inv lift it to an invertible cell ⟨a, b⟩ → f.
- For the lax limit of §2, the same argument needs an invertible θ between the two cones. There is none, so the two maps stay distinct.

**What the schema does not absorb.** The formation rules and legs; (BREP-cone), which says the legs are natural; the marks of BREP, FULL and SUB, with SUB's tail; Fib's data; (FIB-tr)'s λ_c with (tr-mark); DESC-cc and DESC-univ; LOC-fib; the truncation data. Each row also asserts that its R is an equivalence, which is the content of the former.

**Lax cells.** lift θ has θ's direction. A reverse of the walking square (`design-decisions.md` §3.2(b)) would need a reversed θ, and LIFT-inv applies only when θ is inv.

**Chapter 8 (option G3 of `design-decisions.md` §3).** The cut templates are lifts at the rows for \, / and ⊗, and (SLOT-coh) is the unbiased rule for planar substitution. A test on types alone fails by §2 as soon as limits or initial models are allowed. The uniform test that gives G2's cells is "an extension at one of the rows". [argued]

## 4. The Rocq check

`rocq/Kernel/Lift.v` defines a row and four rule records from it: the lift of a map, its comparison, the lift of a cell at any level k ≥ 1, and its comparison. Twelve theorems say that the records in `Brep.v` (at Φ = X_i), `Full.v` and `Sub.v` equal these four at three rows, whenever the former's own test on its name and index passes. Twelve more are the converse: if one of these names has a rule at an index, the index has that shape, the test passes, and the rule is the generic record. So the formers hide no other case. All are closed under the global context, and the file passed its independent review (PR 2174). The generic comparison takes the lift as an argument, and each former supplies its own; the generic record does not say that the two belong together.

Not covered: BREP at general Φ (`BrepPhi.v`), whose bodies are tuples; (SUB-lift) at a non-inv cell, which `Sub.v` does not have; G-abs, tr and DESC, which are not in the Rocq kernel yet.

## 5. Comparison with separate rules

| | Separate rules | One schema and a table |
|---|---|---|
| Rules to read | about 12, each with its own names for lift and comparison | 2 clauses, LIFT-inv, 6 rows |
| Adding a former | new intro, β, higher and mark rules, with rows in `chosen-cells.md` | one row |
| A user's view | ⟨h⟩, ε, ᾱ, E, abs, β_t | the same names can stay as notation |
| Proofs about the kernel | one case per rule | one case, with a hypothesis per row |
| Expressive power, decidability, soundness, canonicity | | the same instances, so the same [argued] |

**Verdict.** Adopt the schema as the way the sheet states these rules, and let the Rocq kernel build the records from rows. The gain is in size and in proofs by cases. It proves nothing new.
