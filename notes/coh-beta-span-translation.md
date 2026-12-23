# The span translation of the general coherence rule and of (coh-β)

*2026-12-23, by "Build comparison cells for closed binders" (CCB). This is row T1 of `canonicity-new-kernel-assembled.md` (S107). The rule is `invertible-cells-by-coherence.md` (**C**) §2, third version (PR 2845), with (coh-β). It continues `kernel-soundness.md` §§30–32.3 (route (B), the span translation t^J). Argument level, **unchecked**. The circle case comes first, because that is where the gap was (`canonicity-one-coherence-rule.md` (**O**) Prop. 1).*

## 0. Result

1. **The circle case closes, in the syntax and in the translation.**
   - Let ℓ := coh_{Δ,A}[a, ω] be the closed loop of O Prop. 1. Then ℓ ≡ ω is derivable, so ℓ is joined to a power of ω (§1).
   - Its span translation is defined, and so is that of the (coh-β) cell it uses.
2. **Every instance of the general rule translates, and so does every (coh-β).** The vertex clause is the rule at each vertex. The transition cell is one instance of the rule over the cylinder context, given by derived ind (C §4, O Prop. 2) with the base (coh-β) · HR_pattern · (coh-β)⁻¹. The transition of (coh-β) is the comp of that ind, which is again (coh-β) (§2).
3. **One presentation choice is needed:** the cylinder of a ≡-entry is stated in *solved form*, so that the cylinder context contracts (§2.1). This is the one point a reader should look at first.
4. **The clash script under (coh-β)** has 160 pairs: 146 join, 12 are interchanges, and 2 are open, both associativity. The two transport pairs of the old kernel disappear (§3).

## 1. The circle

**Setting.** S is the initial model of a point a and an invertible loop ω : a ≡ a.
- Δ := (y : ⊤ → S, c : a ≡ y), and A := (a ≡ y).
- Contracting (y, c) leaves Γ₀ = (), with κ = (a, refl_a). Then A[κ] = (a ≡ a) is the pattern (u : ⋆ ⊢ u ≡ u) at ρ = (a). So the rule gives q := coh_{Δ,A} : a ≡ y over Δ, with

      (coh-β)   β : q[a, refl] ≡ refl_a.

- The closed loop is ℓ := q[a, ω] : a ≡ a.

> **Proposition 1.1.** q ≡ c over Δ. Hence ℓ ≡ ω.

*Proof.* The type q ≡ c over Δ is a cell type, and its contraction at κ is q[a, refl] ≡ refl_a. That is the type of β, so derived ind (O Prop. 2: one instance of the rule, with the disk pattern and d := β) gives a term of q ≡ c over Δ. Substituting (a, ω) gives ℓ ≡ ω. ∎

So the closed loops that O Prop. 1 found undetermined without (coh-β) are determined with it. The same argument gives q ≡ (the obvious term) for every instance whose type has an evident inhabitant over Δ. In general, an instance is ≡ to any term of its type that has the same contraction up to (coh-β).

**The translation of ℓ.** ℓ is closed. Route (B) translates a closed term by the uniform clause at each vertex, ℓ^J_r := ℓ, together with the identity-extension cell κ_ℓ : ℓ^J ≅ c(ℓ) (`kernel-soundness.md` §32.1). For ℓ = q[a, ω], κ_ℓ is built from:
- κ_a and κ_ω, the constant data of a and ω;
- the transition cell of q at the constant cylinder, which is §2 at a constant J-point.

By §2, that transition cell is ind(β_r · HR_refl[a^J] · β_{r′}⁻¹), where HR_refl is the (HR) cell of the plain coherence refl. At a constant point every piece is a coherence with invertible arguments, so κ_ℓ ∈ D, as (B3) needs. The value of ℓ in the gluing is the transport of refl's value along ω's path, which is ω, in agreement with Proposition 1.1.

## 2. The general clause

Let T = coh_{Δ,A}[σ], with Δ contracting to Γ₀ by κ, and A[κ] = A₀[ρ] for a pattern (Θ, A₀). Let J ∈ □_Λ, and let σ^J be a J-point. By (B2), the transitions of a J-point are derivably invertible, so every transition is a ≡-cell.

**Vertex clause.** T^J_r := coh_{Δ,A}[σ^J_r]. This is uniform, so it is strictly stable under substitution (§32.1).

**Transition clause.** For a transition r → r′ of J, the transition cell of T is a term of the cell type HR(A) over the cylinder context Δ^{r→r′}. This type is "the square relating T_r and T_{r′} along the transitions of the arguments". It is given by

    T^J_{r→r′} := ind_{Δ^{r→r′}}( β_r · HR_{Θ,A₀}[ρ^{r→r′}] · β_{r′}⁻¹ ),

where:
- ind is derived ind (O Prop. 2), so this is one instance of the general rule, over Δ^{r→r′} with its base as an extra entry;
- β_r is (coh-β) at vertex r;
- HR_{Θ,A₀} is the transition cell of the pattern. The pattern is a plain coherence, so this is the (HR) cell of r6 and `hr-without-a-rule.md`, or, for invertible transitions, the instance of §2.2.

For this to be an instance, Δ^{r→r′} must contract to Γ₀^{r→r′}, and the contracted type must be the type of the base. That is §2.1.

### 2.1 The cylinder context contracts (solved form)

*Superseded by R2 in §5: solve for τ_y instead, at every J.*


Δ^{r→r′} has, for each entry x of Δ:
- copies x_r and x_{r′};
- a transition τ_x : x_r ≡ x_{r′} (invertible by (B2));
- for an entry of cell type, a square relating τ at its boundary.

**Solved form.** For a ≡-entry c : u ≡ y, state the cylinder of (y, c) as follows:
- y_{r′} is a variable, and τ_y : y_r ≡ y_{r′};
- c_{r′} is a variable, with the square s_c : c_{r′} ≡ τ_u⁻¹ · c_r · τ_y.

The left side of s_c is a variable that does not occur on the right. This is equivalent to the usual square, since every side is invertible and moving cells across is a coherence.

**Contraction.** Contract in the order of Δ:
- (y_r, c_r) as in Δ;
- then (y_{r′}, τ_y), since y_{r′} is free and τ_y : y_r ≡ y_{r′};
- then (c_{r′}, s_c), since c_{r′} is a variable side.

Each step is C §2's contraction, with the variable on the side the rule allows. What is left is Γ₀^{r→r′}: the cylinder of the uncontracted entries, together with the τ's of the contracted ones, which have become determined. The contracted HR(A) is HR(A)[κ^{r→r′}].

**The base has that type.** HR(A)[κ^{r→r′}] relates T_r[κ_r] and T_{r′}[κ_{r′}], which are coh_{Δ,A}[κ] at the two ends. β_r and β_{r′} rewrite both ends to the pattern instances coh_{Θ,A₀}[ρ_r] and coh_{Θ,A₀}[ρ_{r′}], and HR_{Θ,A₀}[ρ^{r→r′}] relates those. So the base β_r · HR · β_{r′}⁻¹ has the type HR(A)[κ^{r→r′}]. The equality is literal, since the composite is formed by `coh` with HR(A)'s ends as its boundary.

**Is solved form compatible with the uniform translation?** It is a choice of the cylinder type for ≡-entries, uniform in the entry. So substitution stability (§32.1) holds. The (HR) cells of the other formers do not read ≡-entries' cylinders. *A reader should check this.* In particular, check that the transitions of a J-point produced by Theorem R's graphs of strong maps (§32.3 (B5)) can be put in solved form. They are ≡-cells by (B2), so solved form is a coherence away, but that coherence then enters κ_γ.

### 2.2 Plain coherences at invertible transitions

For the pattern itself, at invertible transitions, there is a shortcut. The cylinder Θ^{r→r′} contracts entirely to Θ_r, by solved forms at every entry. The contracted HR type is then

    coh_{Θ,A₀}[ρ_r] ≡ conj(refl's; coh_{Θ,A₀}[ρ_r]).

That is literally the pure pattern (x ≡ conj(refl_s, x, refl_t)) over the disk of x's type, at (ends, coh_{Θ,A₀}[ρ_r]). So HR_{Θ,A₀} at invertible transitions is one instance of the rule. Its (coh-β) says that it is the unit coherence at refl transitions. r6's (HR) cells are then needed only at directed J, that is, for the (SLOT-coh) heads in `hr-without-a-rule.md`. There the coherence is plain, and nothing changes.

### 2.3 The translation of (coh-β)

(coh-β) is a ≡-cell term β : coh_{Δ,A}[κ] ≡ coh_{Θ,A₀}[ρ] over Γ₀.
- *Vertex clause:* β^J_r := β at σ^J_r.
- *Transition clause:* a 2-cylinder between T^J_{r→r′}[κ^{r→r′}] and HR_{Θ,A₀}[ρ^{r→r′}], with sides β_r and β_{r′}. By the transition clause, T^J_{r→r′}[κ^{r→r′}] = ind(base)[κ^{r→r′}]. Its comparison with the base is comp of that ind, which is (coh-β) of the ind instance (O Prop. 2). Composed with the unit coherences that cancel β_r and β_{r′}, this is the transition cell of β.

It is again one (coh-β) followed by a plain coherence, so the translation is closed under its own clauses.

### 2.4 Directed J

*Withdrawn, and replaced by R2 in §5.*


For J with directed edges, the (B2) transitions of a J-point are still invertible. Directed edges of J act on the cells of the data through the Gray cylinder, and on ≡-entries through invertible squares. So §§2.1–2.3 apply, with solved forms at the invertible transitions. A directed square of a variable y with c : a ≡ y is then determined through c, as in §2.1. *A reader should check this for J = [1] at an entry whose type is directed*, since there the transition of y is a directed cell and solved form is stated relative to c.

## 3. The clash script under (coh-β)

`scripts/lemma-p/critical_pairs.py --coh-beta`:
- ind is replaced by an instance of the rule;
- comp is replaced by (coh-β);
- there is no step for transport along a composite. A non-refl argument is normalized by Lemma OTS's conjugation (`syn-pair-algebraic-gluing.md` §10.13), not rewritten.

Run of 2026-12-23: **160 pairs, of which 146 join, 12 are interchanges and 2 are open.** The open ones are both associativity (`coh`). The two pairs for transport along c⁻¹ · c, which needed §10.9 before, are gone, as O §4 predicted. Without the flag the script gives the old result unchanged: 170 pairs, 4 open. The outputs are `scripts/lemma-p/critical_pairs.out` and `scripts/lemma-p/critical_pairs.coh-beta.out`.

## 4. Open

| Item | Owner |
|---|---|
| Check of §§1–2, first the solved form (§2.1) at points from (B5), and at directed J (§2.4) | a thread other than CCB |
| §10 of `syn-pair-algebraic-gluing.md` restated for the new rule (O §4 table) | CCB, after the check |

## 5. Repairs after the reading (2026-12-23) [read]

*From §5.2 of `canonicity-new-kernel-assembled.md` (PR 2940, "Prove the whole kernel sound"). R1 and R2 are adopted as given there. Where they differ, they govern §§2.1–2.4.*

**R2: solve for the transition of y, at every J (replaces the solved form of §2.1, and §2.4).** For a ≡-entry c : u ≡ y, contract each copy by its own cell, (y_r, c_r) and (y_{r′}, c_{r′}). Then state the cylinder of y as

    s : τ_y ≡ |c_r|⁻¹ ; τ_u ; |c_{r′}|,

with τ_y a variable on the left that does not occur on the right. That is a contraction step of (E) at the cell type of τ_y, and it inverts only the c's, which are always invertible. So it works whether τ_u is invertible or directed. After contraction, τ_y becomes τ_u up to units.

The form of §2.1, s_c : c_{r′} ≡ τ_u⁻¹ · c_r · τ_y, needs τ_u⁻¹, which does not exist along a directed edge. §2.4's claim that "(B2) transitions are still invertible" holds for the transitions of the invertible data, not for directed edges of J. So §2.4 is withdrawn, and R2 covers directed J with no separate argument.

*(B5) points.* Theorem R's graphs give the transitions as ordinary squares. Putting them in R2's form is an equivalence of contexts that moves invertible cells across, of the same kind as E1 in `canonicity-new-kernel-assembled.md` §5. Its cell is a coherence with invertible arguments, so it lies in D, and κ_γ stays in D after composing with it. That answers the first check asked for in §2.1.

**R1: the base takes the comparisons of A's ends.** HR(A)[κ^{r→r′}] has as its sides the transitions of A's ends. When those ends are themselves general instances, their transitions are ind(base′) at κ, which is not literally base′. So the base of §2 is the composite, formed by `coh` over HR(A)'s ends, of:
- β_r, HR_{Θ,A₀}[ρ^{r→r′}] and β_{r′}⁻¹;
- the comparisons comp = (coh-β) of the ind instances that translate A's ends, one dimension down.

With these arguments, "formed by `coh` with HR(A)'s ends as its boundary" is literal. The recursion is on the dimension of A's ends, and it terminates at ends that are variables or plain coherences, where no comparison is needed.

**Status.** With R1 and R2, the reader finds §1 and §§2.1–2.3 right, and no obstruction to T1. T1 is read at argument level.
