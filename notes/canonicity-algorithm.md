# Canonicity as an algorithm

*2026-12-23, "Build comparison cells for closed binders" (CCB), at the coordinator's request. **The part for points runs** since 2026-12-30: `kcheck --canon` (§8, with what differs from the plan), and so does the winding number (§8.7). The rest is at argument level and has not been run. **§2 is read** (`reviews/canonicity-algorithm-check-2026-12-23.md`): the method, termination and function objects are right. The repairs B1–B5 are written in below, and **the clauses to implement are those of §2 of the review**, which replace §2.3. The question: can the canonicity proof of `canonicity-new-kernel-assembled.md` (§0) be turned into an algorithm? Given a closed term t : ⊤ → ℕ, we want a numeral n and a cell w : t ≡ sⁿ z built from the kernel's own cells.*

## 0. Answer

1. **Yes, for the fragment of coherences, ℕ with recursion, and finite limits** (§2). The algorithm evaluates a closed term to a *value* together with a *witness*, which is a kernel cell from the term to the quoted value. It is a structural recursion on terms in an environment of values. It terminates, and every witness is a composite of:
   - (coh) and (coh-β) instances;
   - the β cells of rec and of limits;
   - the witnesses of subterms.
2. **The gluing proof as written is not an algorithm,** because its semantic component is a model of Cat_ω. Its constructive core is the part that never looks at that model: the syntactic component, the span translation, and the normalization N/c of Lemma P_𝒞. §1 sorts each step.
3. **The algorithm is a normaliser of points that outputs the kernel cells a model would supply** (K1 of `reviews/canonicity-algorithm-1-3-check-2026-12-23.md`). After B1, values carry closed cells unevaluated and are never compared, so they are *not* a model of the rules. The sorting of §1 is unchanged. Values are numerals, closed points of free shapes, and tuples with their cells. This is the usual move from a gluing argument to normalization by evaluation (Coquand's canonicity for cubical type theory, Sterling–Angiuli's synthetic Tait computability). Here the witnesses are cells of type ≡, not equations.

## 1. Which steps are constructive

| Step of the proof | Constructive? | What it uses |
|---|---|---|
| Syntactic component of every row (the rules themselves) | yes | syntax |
| Span translation t^J and Theorem R's syntactic side (route (B)) | yes | structural recursion on terms (T1, §§7–8) |
| Lemma P_𝒞: normal forms N and the cylinder map c (§10.13, §4, §14) | yes | structural recursion on displayed syntax. Termination is stated in §4 |
| Clash list | yes, run | `scripts/lemma-p/critical_pairs.py` |
| Lemma U (contractibility of morphisms out of first structures) | yes | syntactic induction on level |
| (nat-β) determines nat (§10.2) | yes | a construction of the joining cell |
| C presents Cat_ω, Campion's Gray tensor (F1) | **no**: classical model-category theory | citation |
| Gl fibrantly presented (F3) | **no**: fibrant replacement, model structures | classical |
| Last structures exist in C, and in the slices of §10.4 | **no**: presentability and the adjoint functor theorem, which use large colimits and, in the usual proofs, choice | §6.3 of `rules-from-wanted-results.md` |
| Descent in C (straightening) | **no** | Loubaton, Gepner–Heine, citation |
| K1, (cells) in C | **no**: they use completeness of the inductive model at every dimension | classical |
| Read-off: fullness at probe objects, G(⟦Θ⟧) ≃ ⟦Θ⟧_C | **half**: the inverse direction is N, which is constructive; the claim that N hits everything uses the semantic model | Lemma P_𝒞 |

**The pattern.** Every non-constructive step is about the semantic model C. The witnesses that canonicity produces live on the syntactic side, and they come from the compatibility cells of glued values. In a glued value (v, t, α), α is a cell of G(A_syn), and a cell of G(A_syn) is a closed syntactic cell. So the algorithm follows the proof's construction of glued points and outputs those compatibility cells, without building a model: values keep closed cells as unevaluated data (B1). For a fragment this is §2. *(Restated after the second reading, K1.)* By K4 of that reading, the general case reduces to one missing piece: an evaluator for closed arrows and cells, including those of glued bases (§6.4).

## 2. The algorithm for coherences, ℕ with recursion, and finite limits

### 2.1 The fragment

- *Objects:* ⊤, free shapes ⟦Θ⟧, ℕ = first (X; z : ⊤ → X, s : X → X), and finite limits of these (products, pullbacks, and cones with ≡-entries).
- *Terms:*
  - variables;
  - coherences, in plain or general form;
  - composition, which is a coherence;
  - z, s, and rec_σ for a structure σ = (σ_z, σ_s) on an object of the fragment;
  - legs π_i and pairing Λ⟨c_i⟩;
  - β cells of rec and of limits;
  - uniqueness cells u(θ), and cells of type ≡.
- *Not in the fragment:* residuals, exponentials, Core and Img, descent, last structures other than finite limits, and directed cells inside ℕ.

### 2.2 Values and quoting

> **Read 2026-12-23 (`reviews/canonicity-algorithm-check-2026-12-23.md`): the method is right, two things change.** The values at limits below are wrong: a tuple has to keep its cells unevaluated, and values are never compared (B1). §2.3 misses clauses for free shapes and for equivalences between objects (B2). The clauses to implement are in §2 of the review.

| Object A | Values V(A) | Quote q_A(v) : ⊤ → A |
|---|---|---|
| ⊤ | one value ∗ | 1 |
| ℕ | n ∈ ℕ | sⁿ ∘ z |
| ⟦Θ⟧ | the 0-cells of Θ, that is, its object variables | the point η(x) |
| lim of a cone (e_i; r_k) with ≡-entries | ((v_i), (r_k)): values v_i, and **closed cells r_k between the quoted images, kept unevaluated** (B1) | Λ⟨q(v_i), r_k⟩ |

*Repair B1.* The first version took tuples "with f_k-images equal as values". That is wrong. For Θ = (x, y, c : x ≡ y), the closed tuple Λ⟨1, c⟩ has images x ≠ y. And a loop of ℕ in a pullback would need descent for its witness. **No values are ever compared.** Cells stay as data in the value, and the witness for Λ comes from the coherence rule alone.

A *map value* X → Y is a function on values, given by the term itself and evaluated pointwise. In this first-order fragment there are no function objects, so a map is never stored as a value.

### 2.3 Evaluation

*The clauses that run are in §8.* *Superseded by §2 of the review, which has the full clause list.*
- *B2:* it adds the clauses for free shapes (η(x), rec out of ⟦Θ⟧), for |c| with c : A ≡ B between objects, and for the legs.
- *B3:* it uses the correct witness names. Base cases have a unit coherence, composites an associativity coherence, the β cells are entries of [σ], and u(θ) is derived.
- *Termination:* its measure covers T_pat, which need not be a subterm.

The sketch below is kept for orientation only.

**B4: opaque definitions are unfolded first.** No rule sees an opaque body, so the answer is about the unfolded term, and the output says so.

`eval(t, ρ)` takes a term t : W → A and an environment ρ. The environment gives each variable a value and a witness, and a point of W. It returns a value v ∈ V(A) and a witness w : t[ρ] ≡ q_A(v). Here t[ρ] is t with ρ's quoted values substituted.

```
eval(x, ρ)                = ρ(x)                                   -- value and witness from the environment
eval(f ; g, ρ)            = let (v, w) = eval(f, ρ)
                                (v′, w′) = eval(g, ρ[in := v])
                            in (v′, (g ∘ w) · w′)                   -- whisker, then compose (coherences)
eval(z, ρ)                = (0, refl)
eval(s ∘ t, ρ)            = let (n, w) = eval(t, ρ) in (n + 1, s ∘ w)
eval(rec_σ ∘ t, ρ)        = let (n, w) = eval(t, ρ)
                            in iterate n:
                                 (v₀, w₀) = eval(σ_z, ρ)            -- with β_z : rec ∘ z ≡ σ_z
                                 (v_{k+1}, w_{k+1}) = eval(σ_s, ρ[in := v_k])
                               witness: (rec ∘ w) · β_s^{(n)} · (σ_s chain of the w_k)
eval(π_i ∘ t, ρ)          = let ((v_j), w) = eval(t, ρ) in (v_i, (π_i ∘ w) · β_{π_i})
eval(Λ⟨c_j⟩ ∘ t, ρ)       = let (u, w) = eval(t, ρ)
                                (v_j, w_j) = eval(c_j, ρ[in := u])
                            in ((v_j), u(θ))                         -- θ assembled from β_{π_j} and the w_j
eval(coh_{Δ,A}[σ], ρ)     = plain form: evaluate σ's components; the value is the operation case's
                              composite of their values; the witness is the coherence's own
                              (coh-β) step composed with the components' witnesses
                            general form: as §4 of canonicity-new-kernel-assembled.md:
                              the leg T ≡ T_pat as a step, then eval(T_pat, ρ)
```

`β_s^{(n)}` is the n-fold composite rec ∘ sⁿ ∘ z ≡ σ_sⁿ ∘ σ_z, built from β_s and β_z by whiskering. Every `·` is composition of cells of type ≡, which is a coherence. Every `g ∘ w` is whiskering, also a coherence.

**Termination.**
- Each clause recurses on displayed subterms, except rec, which recurses n times on σ_s.
- n is a value already computed, a finite numeral.
- σ_s is a displayed subterm, so each iteration is a call on a smaller term.

So eval terminates by induction on (term size, then n). This is the first-order Tait argument. No logical relation at function types is needed, because the fragment has no exponentials.

**The answer for ℕ.** For closed t : ⊤ → ℕ, eval(t, ∅) = (n, w), with w : t ≡ sⁿ ∘ z, and w is a composite of kernel cells.

### 2.4 Cells

*Repair B5.* The claim below is part 3 of canonicity, and eval does **not** compute it: eval never evaluates cells, and N is defined on coherences only.
- A closed c : t ≡ u may be an entry r_k of a limit, a β entry of [σ], or an instance of (nat). An evaluator for cells is open (owner CCB, §5).
- Θ must also be a pasting context: for Θ = (x, c : x ≡ x), c is not ≡ to a coherence.

The numerals are unaffected.

*The first version, kept for reference:*

The fragment's terms include closed cells c : t ≡ u. eval treats them as steps, as in §4 of the assembled note: they never need a value of their own, because they enter only as legs and as entries σ(c) at contracted variables. For a closed c : t ≡ u between closed terms of a free shape, part 3 of canonicity asks for a coherence. The algorithm returns:
- w_t · κ · w_u⁻¹, where κ is the normal coherence between the quoted values (Lemma P_𝒞's N);
- the cell c ≡ w_t · κ · w_u⁻¹. It comes from N's normal form for ≡-cells at free shapes, which is the RC `coh` (`tools/rc_oracle.py` computes strict images by Steiner tableaux).

**Not covered: cells in ℕ.** A closed loop c : n ≡ n in ℕ is ≡ to refl only if ℕ is discrete, which in the kernel is a theorem of descent (`descent-and-what-it-gives.md` §4.7). Descent is outside this fragment. So for ℕ the algorithm returns the numeral and the witness, and it says nothing about other cells of ℕ.

### 2.5 Example

Let t := π₁ ∘ Λ⟨rec_{(2, s∘s)} ∘ s ∘ z, z⟩ : ⊤ → ℕ. This is the first component of a pair whose first entry is recursion with base 2 and step +2, at 1.
- eval(s ∘ z) = (1, refl).
- rec at 1: v₀ = 2 with witness β_z, then v₁ = 4 with witness β_s whiskered. The witness is rec ∘ s ∘ z ≡ (s ∘ s) ∘ rec ∘ z ≡ (s∘s) ∘ s ∘ s ∘ z.
- The pair: value (4, 0), witness u(θ).
- π₁: value 4, witness (π₁ ∘ u(θ)) · β_{π₁}.

Output: 4, with w : t ≡ s⁴ ∘ z. The cell is a composite of β_{π₁}, u(θ), β_s, β_z and associativity coherences.

### 2.6 Extension: residuals (values at function types)

*Added the same day. Argued, unchecked.* Add the residual A\B with its evaluation ev : (A, A\B ▸ B), abstraction curry(c) for c : (A, W ▸ B), and their β cell β_ev : ev ∘ (1, curry c) ≡ c. The other residual B/A is the mirror image.

- **Values.** V(A\B) := closures (c, ρ), where c is a term and ρ an environment of values with witnesses. The quote is q(c, ρ) := curry(c)[q ρ].
- **New clauses:**
  ```
  eval(curry(c), ρ)          = ((c, ρ), refl)
  eval(ev ∘ (a, f), ρ)       = let (u, w_a) = eval(a, ρ)
                                   ((c, ρ′), w_f) = eval(f, ρ)
                                   (v, w) = eval(c, ρ′[in := u])
                               in (v, ev ∘ (w_a, w_f) · β_ev · w)
  ```
- **Witnesses through substitution.** Several clauses need c[t] ≡ c[q v] from w : t ≡ q v, for a term c with a free variable. This is the action of c on the cell w. It is one instance of the general coherence rule: contract (x, y, w : x ≡ y) to x, so it is a coherence and needs no new rule. This also covers the variable clause when a variable's witness is used under a context.
- **Termination is no longer structural.** rec can now produce functions (higher-order primitive recursion, as in Gödel's T), and ev runs a closure's body. The standard proof is Tait's: define computable values by induction on the object, with closures computable when they send computable arguments to computable results, and show that every term is computable. The proof is constructive, and the evaluator is total on the fragment with residuals. The witnesses add nothing to the termination argument, since they are built alongside the values.
- **Where (nat) enters.** It does not, for the evaluator. A witness is needed only per application, not as a natural family. (nat) would be needed if a closure value had to be compared with another closure as a value. That is a question about cells at function types, which canonicity does not ask.
- **Multimaps.** A multimap (X⃗ ▸ Y) is treated like a residual of its last input. Composites are coherences, already covered, and ⊗ values are tuples whose quote is the universal multimap applied to the quoted entries.

## 3. Beyond the fragment

| Former | Value model | Status |
|---|---|---|
| residuals, ⊗, multimaps | closures with per-application witnesses (§2.6) | argued; termination by Tait's method; (nat) not needed |
| Core | *Since S122:* a last structure ∀(X; ι, k, k′, two cells) (sheet §6). Its values are read through its destructors, as for every last structure (E4). The `grpd_k` clause on its carrier is gone | argued, as last structures |
| Img, (cells), (img), (A1), (C1′) | the Inv cells need no value, since they are determined by O8. **But each Inv gives a map |c⁻¹| that a closed term can apply** (K2), with these clauses: (A1)'s inverse ⊤ → I gives the point x; (C1′)'s inverse gives (a, w) ↦ m(a, w); (img)'s inverse gives j(x) ↦ x, since Img's other entries make only arrows; (gen)'s inverse gives b ↦ j(b); for (fill) (assumption 10 since S137), c⁻¹ at a closed k-cell is the clause of `reviews/whitehead-by-coinduction-soundness-canonicity-2026-12-23.md` §3.1: recurse to the faces, lift once along the boundary map with σ = i⁻¹ (1 + 2k calls), and contract once. At a closed cell of type ≡ between parallel k-globes it is §3.2 there, one σ call at (k, m), through the retract C^D_k f. At a point it is i⁻¹ at (y, 0, 0), whose canonical value is η(x), and the clause reads off x. Before that, for (cubes) (S131), evaluate the inverse of Cube(f) from i at the 0-cube (0, y), which is the 0-cell; (cells) is now derived and is interpreted by its body (`cubes-in-place-of-disks.md` §4, read in `reviews/cubes-in-place-of-disks-check-2026-12-23.md`) | argued, by the second reading |
| \|S\| sources of last structures | s(r) has the value of r's source, read off its displayed type (K3) | argued |
| descent, (DESC-tr) | values of fibrations over a glued base, given piecewise (§6) | argued: transport and maps are computed piecewise; cells of the base are kept as words |
| last structures (streams, conaturals) | values are coinductive (productive) objects. A closed stream's value is a process that computes each observation | each finite observation is computable by running the corecursion; the existence proof of §10.4 is replaced by the corecursion itself |
| BREP or (nat) at open terms | a value of an open term is its evaluation in an environment, which eval already is | constructive |

*Revised by §6.* Descent is **not** an obstruction for transport, or for maps out of glued families: both are computed piecewise, and the identifying cells are the rule's own outputs. What is left is the evaluator for cells (B5), applied to cells of colimits. Last structures are not an obstruction for finite observations either, since corecursion is productive. Residuals are not one, since Tait's method covers them.

## 6. Computing with descent

*Added the same day, at the coordinator's request. Argued, unchecked.*

### 6.00 The rules as they stand now (S124)

*Added for S122–S124. This subsection maps §§6.1–6.4, which were written for (DESC), onto the sheet's §7 as it is now. Argued, unchecked.*
- **(DESC) is now (effective)** at ∼ ∈ {→, ≡}. Its arity is the fibrations on the pieces and the map h over the overlap. Its type is a fibration structure on G_∼(h) → S, together with Inv of the maps from the given total objects into the restrictions. The other half, (universal), and the rules for cartesian families are derived terms. By B4 they are unfolded.
- **The lax base is the Gray cylinder** S := A ⊗ I, with ends ι₀, ι₁ and generating cell c. "The lax pushout" in §6.1 means this cylinder. A general lax pushout is a pseudo pushout of it, and so falls under the case ≡.
- **The glued total object is a first structure:** G_→(h) := μ(X; d : D → X, i₁ : E₁ → X, g : s₁ ; d ≡ h ; i₁), with D := (A ⊗ I) ×_A E₀, and at ≡ the pushout of the two legs. So the tagged points of §6.1 are its closed points: d(z, e) or i₁(e′). They come from the row for first structures (Lemma L), and no separate clause is needed. Maps out of G_∼(h) are rec, evaluated by its β.
- **Fib(X) is shorter:** (E, p, α, o, ℓ, c, j), where j is a property of ℓ. Transport is the derived tr_c := α ∘ ⟨pr_E, ĉ ∘ pr_B⟩ (sheet §11), and the comparison for composites is (tr-lift) with (tr-cc). §6.1 used "a composite of a, i and coherences" for it. In the new names this is (tr-lift)'s v at the two lifts λ, which is a derived term, unfolded by B4.
- **The value of transport along c in G_→(h).** At a point m₀(e) = d(s₀ e), the value is i₁(h(e)). The arrow is d applied to the cylinder cell from s₀ e to s₁ e, followed by g. The witness is (tr-cc), which joins this arrow to α's chosen lift λ_c. For that, the arrow must be cocartesian. **This is (glue-tr) of sheet §11**, proved in `descent-one-rule.md` §2 and read twice. So it is no new step, and the cell called ζ in §6.1 is this identification. *Read* (`reviews/canonicity-algorithm-6-00-check-2026-12-23.md`; an argument of its own that stood here had a gap, G-1 there).
- **The inverses of the end maps** on closed points of G_→(h) (G-2 there): at the end 0, m₀(e) ↦ e. At the end 1 there are two kinds of points, i₁(e′) ↦ e′, and d(s₁ e) ↦ h(e) with the witness g.
- **At ≡** the same holds with the two legs. Here the arrow is |g| for the gluing cell g, so it is invertible, and invertible cells are cocartesian. The inverse transport goes through h's (eqv) data, as before.

The rest of §6 stands, with ζ read as above, γ_B and γ_C read as the Inv of the end maps, and "(DESC-·, maps)" read as (DESC-maps)⁺, which `descent-is-effectivity.md` §4 derives from (effective)⁺.

### 6.0 An algorithm exists anyway

Canonicity holds and checking is decidable. So a numeral and its cell can be found by search: enumerate the pairs (n, w) and check "w : t ≡ sⁿ ∘ z". The search ends, because canonicity says some pair passes.
- That this terminates is proved classically. Constructively it is Markov's principle applied to a decidable predicate.
- It gives no bound and no structure. **The question here is the structural one:** whether eval extends to (DESC) with clauses of its own.

### 6.1 Values of fibrations, piecewise

Keep the discipline of B1: cells are data, and they are never compared.
- **Points of a glued base** S = B ⊔_A C (T = ≡), or the lax pushout (T = →), are ι_B(v) or ι_C(v).
- **Cells of S** are kept as words in generators: cells of B and of C under ι, the gluing cells c_a at a ∈ A, and their inverses at T = ≡. A closed cell of S becomes a word by evaluating it as a cell. In the cases below it is a composite of generators, read off the term. In general this is the cell evaluator (B5).
- **A value of F : Fib(S)** is given piecewise:
  - the values of F_B over ι_B-points, and of F_C over ι_C-points;
  - for a generator p, a transport function tr_p on values, with a witness.

**Transport of glue(F_B, F_C, e).**
- Along a generator inside B or C: the transport of F_B or F_C, moved along the restriction cells γ_B or γ_C, which (DESC) returns with their Inv.
- Along a gluing cell c_a: e itself. The witness is the rule's cell ζ : tr_c(glue)|_A ≡ e.
- Along c_a⁻¹ (T = ≡): the inverse s from e's (eqv) data, with witness l or r.
- Along a word p₁ · … · p_k: fold the generators. The witness composes the comparison tr_{p·q} ≡ tr_q ∘ tr_p, which is (tr-lift)'s comparison, a composite of a, i and coherences (`descent-from-algebras.md` §2.2), with the generators' witnesses.

**A map of glued families** is given by (DESC-·, maps) from pieces (h_B, h_C, σ). Its value is h_B on ι_B-points and h_C on ι_C-points. σ is the witness that it commutes with transport along gluing cells. The inverse that the operation returns is never evaluated: it is the comparison's Inv, determined by O8, and the value is read from the pieces.

**At T = → (the lax pushout)** transport along the gluing arrow is the given map h, with witness ζ. There are no inverses, and there is no word with c⁻¹. This is the easier case, as expected.

### 6.2 The winding number

*It runs since 2026-12-30, §8.7, for the present entries over ⋆. There the value is read by |i⁻¹|, and transport is not used.*

Take:
- S¹ := μ(X; x : ⊤ → X; ℓ : x ≡ x);
- ℤ := μ(X; z : ⊤ → X; s : X → X with its (eqv) inverse data);
- W : Fib(S¹), glued from (ℤ, s), as in §3 of `descent-and-what-it-gives.md` at V = ⊤ and R = ⊤.

*Input:* tr_{ℓ³}(W)(z), where ℓ³ := ℓ · ℓ · ℓ is a composite coherence.

1. ℓ³ becomes the word [ℓ, ℓ, ℓ]. The witness is the associativity coherence that brackets it.
2. Transport along the word: tr_{ℓ³} ≡ tr_ℓ ∘ tr_ℓ ∘ tr_ℓ, by two comparison cells.
3. Each tr_ℓ ≡ s, by ζ.
4. s ∘ s ∘ s ∘ z evaluates in ℤ to 3, with an associativity coherence and the unit coherence at z.

**Output:** 3, and a cell tr_{ℓ³}(W)(z) ≡ z ; s ; s ; s. It is the composite of:
- the bracketing coherence, whiskered into tr;
- two (tr-lift) comparisons;
- three copies of ζ, each whiskered;
- the ℤ-side coherences.

Every factor is a kernel cell, and nothing is searched. For ℓ⁻¹ the word is [ℓ⁻¹], step 3 uses the inverse data of s, and the value is −1, written z ; s⁻¹.

This is also the **encode** map of the proof that ΩS¹ ≃ ℤ (§4.1 there): encode(v) := tr_v(z). So eval computes the winding number of any closed loop whose term is a composite of ℓ and ℓ⁻¹ and coherences.

### 6.3 What carries over from cubical Glue types

| In cubical type theory | Here |
|---|---|
| Glue [φ ↦ (T, e)] A, and ua e as a special case | glue(F_B, F_C, e) along the gluing cell |
| Transport in ua e is e's forward map, which holds definitionally | tr_c(glue) ≡ e is the cell ζ, returned by (DESC) |
| comp in a Glue type uses the contractible fibres of e to repair the boundary, which must match definitionally | **not needed.** Boundaries match up to cells of type ≡, and those cells are carried in the witness. The filling step disappears |
| Transport along an inverse path uses e's inverse through contractible fibres | the (eqv) inverse s, with l or r as witness |
| Transport along a composite path is computed by composing | the (tr-lift) comparison |
| Regularity questions (transport along refl) | (coh-β) at the identity, and the unit a of the algebra |

**What carries over is the shape of the computation:** transport in a glued family along a gluing cell is the gluing equivalence, and along a composite it is the composite of the pieces. **What does not carry over is the hard part of cubical Glue,** the composition operation that makes boundaries agree definitionally. The kernel has no definitional boundaries to satisfy, so a witness cell replaces the filler.

The directed case, gluing along an arrow, has no cubical counterpart. It is like transport in covariant families of directed type theory (Riehl–Shulman), where transport along an arrow is the given functor.

*Second reading (K4 of `reviews/canonicity-algorithm-1-3-check-2026-12-23.md`).* A point depends on a cell only through transport. Points of glued families are tagged values, where the γ's are the tags, and transport along the gluing cell is e with ζ. **So the two open items are one:** an evaluator for closed arrows and cells, at free shapes (B5) and at glued bases. The winding number is its test.

### 6.4 What is left

1. **Cells of colimits as words** for closed cells that are not composites of generators. Examples are cells produced by (nat), by the inverse returned by (DESC-·, maps), or by a coherence over a context with cells of S. This is B5, the cell evaluator, now with colimit generators. Words are kept unevaluated, so no word problem has to be solved: the higher homotopy of S never needs computing.
2. **The (tr-lift) comparison as an explicit term.** `descent-from-algebras.md` §2.2 names it as a composite of a, i and coherences. Its i_{qp} step is a sketch there, and eval needs it written out.
3. **Points of total spaces** Σ_S F, through universality (`descent-and-what-it-gives.md` §5, unchecked as a whole). A point is (ι(v), f), and its value is computed piecewise if universality holds as stated.

None of these is a known obstruction.

## 7. An evaluator for closed arrows and cells (B5, and glued bases)

*Added the same day. Argued, unchecked. By K4 of the second reading, this is the one missing piece, for part 3 at free shapes and for descent.*

### 7.1 Cell values

A *cell value* at an object A, between values v and v′, is a **word**: a formal composite, in the order of a pasting, of generator cells applied to values, and of their inverses where the generators are of type ≡. The generators depend on A:

| Object | Generator cells |
|---|---|
| ⟦Θ⟧ | the positive-dimensional variables of Θ |
| a first structure μΔ | the cell entries of Δ, at values. Examples are ℓ for S¹, and the r entries of glued graphs |
| a glued base B ⊔_A C, or the lax pushout | images of the generators of B and of C, and the gluing cells c_a at a ∈ A |
| a limit | tuples of words, one per leg, with the cone's cells as further data (B1) |
| ℕ, ⊤ | none: a cell value there is an empty word, up to the data cells it carries |

The quote q(word) is the composite term. Words are **never compared**, the discipline of B1. So no word problem is solved, and the higher homotopy of a colimit is never computed.

### 7.2 Clauses

`evc(c; u⃗)` takes a closed cell or arrow c, between maps applied to values u⃗. It returns a word w and a witness c[q u⃗] ≡ q(w), mirroring the clauses of eval.
```
evc(generator g; u⃗)        = ([g u⃗], unit)
evc(c · c′)                = concatenate; witness: associativity, and the two witnesses
evc(c⁻¹)                   = reverse and invert the generators; witness: the inverse coherences
evc(f ◃ c), whiskering     = map f over the word: each generator g goes to evc(f ∘ g); the action of f on a
                             generator is read from f's clauses:
                               rec_σ on an entry d of Δ gives σ_d, with the β entry of [σ] at d as witness;
                               a leg or a pairing acts componentwise;
                               a coherence acts by its pasting
evc(coh[σ])                plain: the pasting of the words of σ's cell components; witness: the coherence
                             general: the leg T ≡ T_pat as a step, then evc(T_pat)
evc(β entry of [σ] at d)   = the word of σ_d at the values
evc(nat_c(h))              = by recursion on c, the constructive form of §10.2:
                               c an entry d: the cell h_d;
                               c a composite: paste the nat's of the factors;
                               c a coherence: the coherence's own naturality, which is a coherence;
                               c = [–]: h's cells
                             the witness is the determination cell of §10.2 at those pieces
evc(r_k of a limit value)  = evc on the closed cell r_k, which a value carries unevaluated
evc(eqv(t; s, s′; l, r))   = evc(t); for the inverse, evc(s), with l or r
evc(ζ, γ of (DESC))        = generators of the glued family's transport (§6.1)
evc(Inv-given maps)        = the K2 clauses of §3, applied to the cells
```

**Repairs from the reading of §§6–7** (`reviews/canonicity-algorithm-6-7-check-2026-12-23.md`). These clauses replace or extend the ones above.

- **(E1) Inverses by cases.** "Reverse and invert" holds only when every letter is an ≡-letter. In general evc(c⁻¹) is defined by the form of c:
  - an ≡-letter g: the letter g⁻¹;
  - c = eqv(t; s, s′; l, r): the word of s, or of s′, with l or r as witness;
  - a composite c₁ · c₂: evc(c₂⁻¹) · evc(c₁⁻¹);
  - a coherence: its inverse coherence, by (coh);
  - an Inv-given cell: the clause of E3.

  This covers eqv of a composite of directed B-arrows, and of the lax gluing arrow, where the word has directed letters.
- **(E2) Higher cells.** For a cell of dimension ≥ 2, the word also carries coherence letters, such as associators and interchangers, that record how its factors are bracketed and whiskered. N reads them before normalizing. Words of arrows need none, so transport (§6) is unaffected.
- **(E3) One clause per Inv operation:**
  - (A1): the inverse ⊤ → I gives the point x;
  - (C1′): (a, w) ↦ m(a, w);
  - (img): j(x) ↦ x;
  - (gen): b ↦ j(b);
  - (fill): c⁻¹ by `reviews/whitehead-by-coinduction-soundness-canonicity-2026-12-23.md` §§3.1–3.2. At a point, i⁻¹ at (y, 0, 0) has the canonical value η(x), and the clause returns x. At a k-cell it makes 1 + 2k calls along the boundary map and one contraction. At a cell of type ≡ of dimension m between parallel k-globes it makes one call at (k, m). (cubes) is derived (S137). Before that: (cubes), through i at the 0-cube (0, x), which is the 0-cell. Q₀ = ⊤ = D₀, so the clause is the old one for (cells), now derived (S131);
  - (DESC): e's inverse through (eqv), with ζ.
- **(E4) Further cell values,** since f ◃ c can take c from any object:
  - residuals: cell closures, read as in Tait's method;
  - last structures: cells given by their destructors' values;
  - Img: words in letters d(w);
  - Core: a last structure since S122, so its cells are given by its destructors' values, as in the line above. Words of invertible cells with inverse data are no longer needed.
- **(E5) Further clauses of nat_c(h):** legs, pairings, |eqv|, operation symbols and glue maps. Each acts componentwise, or through its defining cell.

**Termination.** Calls are ordered lexicographically:
1. ‖t‖, the size of the term, with T_pat counted through its components;
2. the length of the numeral or word being folded.

This covers the mutual recursion of eval and evc. A call on f ∘ g, with g a letter, is smaller than the call on f ◃ c. nat_c(h) recurses on c.

**Choice of word.** A cell can have several words. At a decidable type the computed value does not depend on the choice. For numerals, q(n) ≡ q(n′) forces n = n′, by ℕ's code family. At other types, the values from two words may differ, and they are then joined by a cell.

**The two items of §6.4 are not obstructions.** (tr-lift) is needed only for the witness, and it is a derived uniqueness cell. Points of total spaces are tags; universality is needed only to define maps out of them.

### 7.3 What it gives

- **Part 3 at free shapes** (Θ a pasting context). For closed c : t ≡ u in ⟦Θ⟧, evc gives a word in the cells of Θ. Lemma P_𝒞's N then takes the word to its normal form, a coherence κ, through the RC `coh` of `tools/rc_oracle.py`, which computes strict images by Steiner tableaux. So the output is c ≡ w_t · κ · w_u⁻¹ with a kernel witness. This is what §2.4 claimed, now computed.
- **Descent.** Evaluating a closed cell p of a glued base gives a word in generators, and transport along p folds over it (§6.1). This is §6.4 item 1.
- **The winding number of any closed loop of S¹,** not only composites of ℓ: evc(p) gives a word in ℓ^{±1}, and tr folds s^{±1} over it.

### 7.4 What is not claimed

- **No normal forms of words outside free shapes.** For S¹ the word ℓ · ℓ⁻¹ is kept as is, and its transport is computed as s ∘ s⁻¹ ≡ 1. That it is ≡ refl in S¹ is a theorem (ΩS¹ ≃ ℤ), and evc does not need it.
- **Cells of ℕ.** Words at ℕ are empty, up to the data cells they carry. A closed loop at a numeral is not shown ≡ refl: that needs discreteness, a theorem of descent.
- **Opaque definitions** are unfolded first (B4).

### 7.5 Tests

1. ℓ · ℓ · ℓ⁻¹ in S¹, with transport of z: the result is 1.
2. A closed cell c : t ≡ u in ⟦Θ⟧ for Θ = (x, y, f, g : x → y, α : f ⇒ g), built as a whiskered β entry. The result is α with its witness.
3. nat_c(h) for c := σ_s ∘ σ_s, over ℕ-structures, at h = [σ]. The result is the pasting of two β entries.
4. A limit value whose r_k is a coherence. Projecting the cell along a leg gives the coherence's word.


### 7.6 Cells as inputs: (arrow), and the derived (tensor)

*Rewritten for S123 (`spec/kernel-summary.md` §6, PR 3632; metatheory rows in `s122-s123-metatheory.md` §1). (arrow) replaces both (tensor) and disks as inputs. (tensor) and (shape) are now derived (sheet §11). The clause written here earlier, which evaluated the inverse s of (tensor) by its Inv data, is no longer a clause. It becomes the evaluation of a derived term, as described below. Argued, unchecked.*

**(arrow) gives three reduction rules.** For a j-cell, [p, q, r] is built from two ends p, q and a cell r between them, in the gap after X⃗, with the input I := ⟦D¹⟧. The three β cells
```
[p, q, r][0] ≡ p        [p, q, r][1] ≡ q        [p, q, r][i] ≡ r
```
are the reduction rules for a closed [p, q, r] at the cells 0, 1 and i of I. At a closed argument, the value of the input I is a word in 0, 1, i and their coherence letters (E2), since I is a free shape.
```
eval([p, q, r] at 0 or 1)    = eval(p) or eval(q)        witness: the β cell
evc([p, q, r] ◃ i)           = evc(r)                     witness: the β cell at i
evc([p, q, r] ◃ word)        = letter by letter; a coherence letter goes to its pasting, an inverse letter by E1
```
The ends s[0], s[i] and so on in the type ∂ᵢ of r are literally faces of s and t, so they need no move (`reviews/free-arrow-check-2026-12-23.md` §5). At j ≥ 1, c[i] is the total cell of c and i, which stand in neighbouring gaps. So evc meets [p, q, r] ◃ i only after whiskering by the other inputs' values, and the clause for f ◃ c (§7.2) applies. *Termination:* there is no recursive call, and the call on r is on a displayed premise.

**(unit) for (arrow).** A cylinder c with cells κ₀, κ₁, κᵢ is contracted to [p, q, r] (sheet §6). Its evaluation is §7.8, with (c, κ₀, κ₁, κᵢ) in place of (h, the k's). The comparison K is given by the three κ's at the three cells of I, with no recursion on a point, because I has finitely many cells.

**The derived (tensor) and (shape).** These are terms (sheet §11; the derivation is `conjectures/answered/free-arrow-proof-2026-12-23.md` §§2–4). By B4 they are unfolded before evaluation.
- *(shape)* at j + 1 comes from (shape) at j and (arrow) at j. ⟦Dʲ⁺¹⟧ is ⟦Dʲ⟧ ⊗ I with its two ends collapsed, and the collapse uses the constant diagram Bⱼ → B₀.
- *(tensor)'s inverse s*, read off the proof notes at outline level, is built from:
  - the recursor of U ⊗ V := μ(X, m : (U, V ▸ X)), a first structure, so its β applies at m-letters;
  - residual lifts, whose β is evaluation, for currying the side inputs away;
  - (arrow) lifts [p, q, r], one dimension at a time;
  - transports along cells of type ≡, which are (coh′) instances. These replace the padded ends by unpadded ones.

  Each piece has a clause.

So s(m(a₁, …, aₙ)) reduces, without the inverse data l, by:
1. the β of the recursor of ⊗ at m;
2. the residual β, only when there are side inputs to curry away (at (D¹, D¹) with no sides it does not occur, §7.6.1);
3. at each aᵢ, the β of (shape) at the generator, which by induction on dim aᵢ is the (arrow) β at i;
4. coherence letters from the padding of proof notes §2 (operations, from (D², D¹) on, §7.6.2), and (coh′) transports: face moves along β cells in every case from (D¹, D¹) on, and unit-cancellation transports, which enter only through the collapse of §4 there, from (D¹, D²) on (V-1).

The value is e_a⃗, together with the coherence letters of the padding (E2).

**The condition of the earlier §7.6 (a),** that canonical values of a tensor are m-words, still holds, and for the same reason: U ⊗ V is still the first structure μ(X, m), so its closed points and cell words come from the row for first structures (Lemma L, and §7.1 with E4). The pointer in `s122-s123-metatheory.md` §1 asks whether the body of the derived (tensor) reduces to (arrow) and residual lifts. The four steps above answer yes at outline level. That rests on the form of the derivation in the proof notes, which I read at outline level and did not check step by step. That check is the open item of this section.

#### 7.6.1 Worked example: the square, the inverse at (D¹, D¹)

*Step-by-step check of the derived body at the first case, from `conjectures/answered/free-arrow-proof-2026-12-23.md` §§3–4. Done by hand, argued.*

**The objects.**
- I := ⟦D¹⟧, with cells 0, 1, i : 0 → 1.
- T := I ⊗ I = μ(X, m : (I, I ▸ X)).
- Q := ⟦Q₁⟧, the square. Its cells are:
  - four points (0,0), (0,1), (1,0), (1,1);
  - four arrows 0⊗i : (0,0) → (0,1), 1⊗i : (1,0) → (1,1), i⊗0 : (0,0) → (1,0), i⊗1 : (0,1) → (1,1);
  - one 2-cell i⊗i : (0⊗i) ; (i⊗1) → (i⊗0) ; (1⊗i), in the orientation of ∂ᵢ at j = 1 (sheet §6: s[i] ; q → p ; t[i]).
- The comparison c : Q → T is [a ⊗ b], which sends a⊗b to the total cell of m at (a, b). The inverse is d : T → Q.

**The body of d.** By §4 of the proof notes, d is the E⁰-lift of q, the universal labelling of Q. At j = 1 the equivalence E⁰ of §3 there is the composite of three steps. **Each step inverts to one lift, so the body of d is a term in three lifts, and no other rule:**

| Step of E⁰ | What it is at j = 1 | Its inverse, at the labelling q |
|---|---|---|
| plug m | the first property of T | rec_T(σ), with σ : (I, I ▸ Q) |
| S₁ before I | (shape) at 1, which is (arrow) at j = 0 (S₁ = R₀), in the gap before the second I | σ := [s, t, α] : (I, I ▸ Q), from a 1-cell α : s → t between multimaps (I ▸ Q) |
| R₁ | (arrow) at j = 1, with X⃗ and Y⃗ empty | α := [p, q, r] : s → t, with s := [(0,0), (0,1), 0⊗i] and t := [(1,0), (1,1), 1⊗i], both (arrow) at j = 0, and p := i⊗0, q := i⊗1, r := i⊗i |

So
```
d  :=  rec_T( [ [(0,0), (0,1), 0⊗i],  [(1,0), (1,1), 1⊗i],  [p̃, q̃, r̃] ] )
p̃ := mv(i⊗0; (b⁰_s)⁻¹, (b⁰_t)⁻¹),   q̃ := mv(i⊗1; (b¹_s)⁻¹, (b¹_t)⁻¹),   r̃ := i⊗i moved along the composite face cells
```
*Repair V-1 of `reviews/tensor-inverse-hand-evaluation-check-2026-12-23.md`.* The (arrow) premises at j ≥ 1 must have the literal types s[0] → t[0], s[1] → t[1] and ∂ᵢ(s, t; p, q). The generators of Q have the types (0,0) → (1,0) and so on, which are joined to the literal ones only by the lower β cells b⁰_s : s[0] ≡ (0,0), etc. So the labels are the generators moved along those cells. Each move is a (coh′) transport, and its value at closed arguments comes from the general form of §2.3, with identity letters. So the values below stand.

Up to these moves, the types check:
- s and t are maps I → Q;
- α's type needs p : s[0] → t[0], which is (0,0) → (1,0), and q : s[1] → t[1], which is (0,1) → (1,1). Both hold.
- r : s[i] ; q → p ; t[i] is (0⊗i) ; (i⊗1) → (i⊗0) ; (1⊗i). This is the type of i⊗i.

*There is no padding at (1, 1),* since the pad/top step of §2 there enters only from (shape) at j ≥ 2. **There are (coh′) transports, though** (V-1): the face moves of p̃, q̃ and r̃ above, and, in the evaluation below, the moved β cells. The (lift) and rec β cells at higher generators are moved cells too, for example mv([p, q, r][i]; …) ≡ r. These have identity letters. The unit-cancellation transports are the only ones that come from the collapse (§7.6.3).

**Evaluation at the closed values.** Every closed cell of T is a word in m-letters at the cells of the two I's, with coherence letters (E2). The nine letters are as follows. The β of rec_T at m comes first throughout. "σ at (x, y)" means σ with x in the first slot and y in the second.

| Letter | Steps | Value |
|---|---|---|
| m(0, 0) | σ at (0, 0); [s, t, α][0] ≡ s; s[0] ≡ (0,0) | (0,0) |
| m(0, 1), m(1, 0), m(1, 1) | the same, with the β at 1 in place of 0 | (0,1), (1,0), (1,1) |
| m(0, i) | [s, t, α][0] ≡ s, then s at i: s[i] ≡ 0⊗i | 0⊗i |
| m(1, i) | t[i] ≡ 1⊗i | 1⊗i |
| m(i, 0) | [s, t, α][i] ≡ α, then α with 0 in the second slot: α[0] ≡ p | i⊗0 |
| m(i, 1) | α[1] ≡ q | i⊗1 |
| m(i, i) | [s, t, α][i] ≡ α, then α with i in the second slot, which is the total 2-cell α[i] ≡ r | i⊗i |

The value at m(i, i) is the generator e_{(i,i)} = i⊗i, as the outline claimed.

**The witness at m(i, i), in full.**
1. *The β of rec_T at m.* This gives d ◃ m(i, i) ≡ σ at (i, i).
2. *Total cell versus iterated plugging.* "σ at (i, i)" in the term is the total cell of the tree with σ over the two vertices i, i. The steps use "first i into slot 1, then i into slot 2". The two are joined by SC over the generic tree, in face order (proof notes §2, the first compatibility, and §4 for c). This is a coherence letter.
3. *The (arrow) β at i, in slot 1.* [s, t, α][i] ≡ α, plugged with i in slot 2. Plugging carries paths by congruence (proof notes §2, end of "A compatibility used below"), so this is one congruence instance, built as `canon_ap` builds it.
4. *The (arrow) β at i, for α at j = 1.* mv(α[i]; …) ≡ r̃, then r̃ ≡ i⊗i by the face moves (V-1), whose letters are identities.

The witness is the composite of the cells of steps 1–4. Each is a kernel cell, and nothing in it is evaluated. Every lower letter has the same witness, without step 2's 2-dimensional part, since its total cell is of dimension ≤ 1.

**A composite.** The closed 1-cell w := m(i, 0) ; m(1, i) of T has the word [m(i,0), m(1,i)], so d ◃ w has the word [i⊗0, 1⊗i]. The witness is whiskering and composition of the two letters' witnesses, which are coherences. The 2-cell m(i, i) goes from m(0,i) ; m(i,1) to m(i,0) ; m(1,i). Its image i⊗i has those images as faces, as the type of r requires.

**Inv on the sheet.** The derived (tensor) gives Inv([a ⊗ b]) by (eqv), from (c, d) and the two cells c ; d ≡ 1 and d ; c ≡ 1 of §4 there. Then it is moved along the SC cell between c and the sheet's map. The inverse in that Inv is d transported along this cell in a family whose inverse component is constant (T → Q). So it is ≡ d by one (ind), and its value is that of d. The cells c ; d ≡ 1 and d ; c ≡ 1 are uniqueness cells of (unit) at T and at Q. By §7.8 they are only witnesses, and they are never evaluated.

**What the check shows.**
- At (D¹, D¹) the inverse needs only the three β rules of (arrow) and the β of the recursor of ⊗. The earlier clause (the one that used l) is not needed.
- The step-by-step check of the outline is complete for this case. For larger cases, the pad/top transports of proof notes §2 enter at (shape) at j ≥ 2. The disk induction of §4 there adds one such transport for each shifted generator, "in dimension order". These are (coh′) instances over the subglobe, whose value at closed arguments is the value of the operation at the padded ends (§2.3, general form), followed by the coherence. Their termination is by dimension. *These have not been run by hand.* The next case to run is (D², D¹), the first with a transport, then (D¹, D²) through the collapse.

#### 7.6.2 The next case: (D², D¹), with the derived (shape) at 2

*Run by hand at the top letter, from proof notes §§2–4. Argued.*

**The objects.**
- B₂ := ⟦D²⟧, with generic globe η₂ : η₂⁻ ⇒ η₂⁺ between 1-cells of 0 → 1.
- T := B₂ ⊗ I = μ(X, m : (B₂, I ▸ X)).
- Q := ⟦Q₂⟧, the cylinder D² ⊗ D¹. Its top generator e := η₂ ⊗ i is a 3-cell.
- T₁ := I ⊗ I, with pairing m₁. This is the T of §7.6.1, now used with one side input.

**The body.** d := rec_T(σ), where σ : (B₂, I ▸ Q) is built in three steps.
1. *R₂ inverted.* (arrow) at j = 2, with X⃗ and Y⃗ empty, gives α := [p, q, r] : s → t. This is a 2-cell between multimaps (I ▸ Q). Its ends s, t are 1-cells built by (arrow) at j = 1 from Q's cells, and r := e.
2. *S₂ inverted, in the gap before I.* This is the derived (shape) at 2, proof notes §3. Its inverse is x ↦ u*(E₁⁻¹(pad x)), with:
   - **pad** (proof notes §2, j = 1): it turns the 2-cell x = α into a labelling of the cylinder D¹ ⊗ D¹ in M := M(–, I; Q). End 0 gets the source point x⁻₀ and an identity. End 1 gets x⁺₀ and an identity. The edges 0⊗i and 1⊗i get the two 1-cells x⁻₁ and x⁺₁. The square i⊗i gets the **operation** Op(α) : x⁻₁ ; 1 → 1 ; x⁺₁, whose value is α. top(pad x) ≡ x is a coherence (the units cancel).
   - **E₁⁻¹, with the side input I on the right.** This is the body of §7.6.1, valued in multimaps with one more input: rec_{T₁} of [[…], […], [p_y, q_y, r_y]], with y := pad α and r_y := Op(α). The side input is handled by "structures in multimaps" (sheet §11): curry I away into the residual Q/I, take rec_{T₁}, and evaluate. **So the residual β occurs here**, as §7.6 says it does when there are side inputs.
   - **u : B₂ → T₁**, which classifies top(E⁰(1_{T₁})) by the first property of B₂. So u(η₂) is the top label m₁(i, i), with faces m₁(0,i) ; m₁(i,1) and m₁(i,0) ; m₁(1,i).
3. *Plug m inverted.* rec_T, as before.

**Evaluation at the top letter m(η₂, i).**

| Step | Cell | Kind |
|---|---|---|
| 1 | d ◃ m(η₂, i) ≡ σ at (η₂, i) | β of rec_T |
| 2 | σ at (η₂, i) ≡ E₁⁻¹(pad α) at (u(η₂), i) | definition of u*, plugging |
| 3 | u(η₂) ≡ m₁(i, i), after face moves (V-1) | β of rec_{B₂} at η₂, moved, then the top comparison, a coherence |
| 4 | E₁⁻¹(pad α) at (m₁(i,i), i) ≡ the residual evaluation of rec_{T₁}(…) at m₁(i,i), applied to i | residual β, rec_{T₁} β |
| 5 | … ≡ r_y at i = Op(α) with i plugged | (arrow) β at j = 0 and j = 1, as in §7.6.1, with a congruence for the side slot |
| 6 | Op(α) at i ≡ κ(α[i]) | the operation's general form (§2.3): its value is α with units padded, so κ is a unit coherence |
| 7 | α[i] ≡ r = e | (arrow) β at j = 2 |

**Value:** κ(e), the generator e = η₂ ⊗ i with unit coherence letters from the padding (E2). The SC letters for total cell versus iterated plugging enter at steps 2 and 5, as in §7.6.1. Every cell is a kernel cell. The letters on the boundary (η₂⁻ ⊗ i and the others) go the same way through u's face comparisons. They lie one dimension lower, so they are the computation of §7.6.1 with a side input.

**What this case shows, against the outline of §7.6.**
- *The padding is an operation, not a transport.* It enters as Op(α) and as the coherence top(pad x) ≡ x. Its value is read by the general form of a coherence (§2.3). So at (D², D¹) the evaluator meets coherence letters, the residual β, three recursors (T, T₁, B₂) and (arrow) at j = 0, 1, 2. It meets no unit-cancellation transport. Face moves it does meet, as at (1, 1).
- *Two kinds of (coh′) transports (V-1).* Face moves occur in every case from (1, 1) on: in the (arrow) premises, in the moved β cells, and in u(η₂) ≡ m₁(i, i) after its face moves. They have identity letters. The **unit-cancellation** transports, which replace padded ends by unpadded ones "in dimension order", come only from the collapse of proof notes §4, for (k, j + 1) with j ≥ 1. The first case with them is (D¹, D²).
- *Termination.* The recursion follows the derivation. (shape) at j calls E at j − 1, and (tensor) at (k, j + 1) calls (k + j, 1). Both go down in j, and the letters are evaluated by the measure of §7.2.

**Left:** (D¹, D²), the first case with a transport through the collapse. Owner: CCB.

#### 7.6.3 (D¹, D²), through the collapse

*Run by hand at the top letter, from proof notes §4, third bullet. Argued.* This is the first case of (tensor) that is not of the form (k, 1). §4 gets it from (2, 1), the case of §7.6.2, in three moves.

**The body, in three moves.**
1. *Tensor the attachment on the right by I.*
   - P := B₁ ⊗ B₁ is ∂P with one 2-cell attached, by (1, 1) (§7.6.1).
   - P ⊗ I, relative to (∂P ⊗ I) ∪ (P ⊗ ∂I), attaches one 3-cell: the top of the cylinder on that 2-cell. This is the case (2, 1) (§7.6.2), at the attached 2-cell.
2. *Collapse.* Each end P ⊗ {0}, P ⊗ {1} is sent to its own copy of B₁, by collapsing the second factor B₁ to a vertex. The constant diagram B₁ → B₀ is rec_{B₁} at constant data. The result is B₁ ⊗ B₂, because B₁ ⊗ I with its ends collapsed is B₂. The collapse map ζ : B₁ ⊗ I → B₂ is rec, with the ends sent to the two points. *Repair V-2:* ζ(i ⊗ i) cannot be η₂, because the faces of i ⊗ i go to η₂⁻ ; 1 and 1 ; η₂⁺. So ζ(i ⊗ i) := Op(η₂), the padded operation, and ζ is the map v of proof notes §3.
3. *Contract and unpad.* On maps out, the collapsed ends come with chosen comparisons to constant diagrams. These pairs (end, comparison) are contracted, which is one (coh′) for each pair. A shifted generator i ⊗ i ⊗ i then becomes i ⊗ η₂ with its two ends padded by units, as in §2 of the proof notes. **The padded ends are replaced by the unpadded ones by transport, in dimension order.** These are (coh′) transports along the unit-cancellation cells.

**Evaluation at the top letter m(i, η₂) of B₁ ⊗ B₂.**

| Step | Cell | Kind |
|---|---|---|
| 1 | η₂ ≡ mv(ζ(m′(i, i)); λ, ρ), with m′ the pairing of B₁ ⊗ I (V-2) | β of the collapse rec at i ⊗ i, giving Op(η₂), then a unit-cancellation transport along the unit cells λ, ρ |
| 2 | m(i, ζ(m′(i,i))) ≡ the image of the 3-cell letter i ⊗ i ⊗ i of (B₁ ⊗ B₁) ⊗ I | SC over the generic three factors (the two bracketings have the strict value top ⊗ top ⊗ i), then the collapse |
| 3 | at i ⊗ i ⊗ i: the inverse at (2, 1) | §7.6.2 at the attached 2-cell, giving the cylinder's top generator with unit letters |
| 4 | the collapse on the side of the free object | rec at that generator: the shifted generator e_{(i, η₂)} with padded ends |
| 5 | contract the end comparisons | (coh′), one for each end. The comparison cells are the β cells of rec at constant data, not refl (V-3), so each goes by the general form of §2.3, with identity letters |
| 6 | unpad | (coh′) transports of e_{(i, η₂)} along the cells (padded end) ≡ (unpadded end), in dimension order |

**Value:** e_{(i, η₂)}, the generator i ⊗ η₂ of Ξ, with coherence letters on both sides.

At step 6 the transport cells are not refl, so (coh-β) does not apply directly. Their value comes from the general form of a coherence (§2.3): the leg T ≡ T_pat as a step, then the value of T_pat, which is the generator whiskered by the unit cells. So the word is
```
κ_pad · e_{(i, η₂)} · κ_pad′⁻¹
```
where κ_pad := |k|⁻¹ for the cell k : padded ≡ unpadded of the unit cancellation, and κ_pad′ the same at the other end (V-4). These are coherence letters (E2), and nothing is stuck. The witness is the composite of the cells in the table, each a kernel cell.

**What this case shows.**
- The fourth kind of step of the outline in §7.6 does occur, and only here, through the collapse. Its value at closed arguments is computed by the general form of a coherence, as the outline said.
- Its letters are units, so the image in a free shape's normal form (§7.3, through the RC `coh`) is the bare generator.
- *Termination* (repaired after the reading). (1, 2) calls (2, 1) and (1, 1). In general (k, j + 1) calls (k + j, 1), and, from its faces, (k′, j + 1) for k′ < k and (k, j′) for j′ ≤ j. Every (k, 1) calls (shape) at k, which calls E at k − 1. So the order is lexicographic in (j, k) for the tensor cases, with (shape) ordered by k below them. It is well founded.

**The check of the derived body is therefore complete for the three cases that exercise every kind of step:**
- (1, 1): recursors and (arrow);
- (2, 1): padding operations, residual β, and (shape) at 2;
- (1, 2): the collapse, and unit-cancellation transports.

Face moves occur in all three (V-1). *Read* (`reviews/tensor-inverse-hand-evaluation-check-2026-12-23.md`): all three values hold, and V-1 to V-4 are written in.

The general case is the same induction. It adds no new kind of step: pasting contexts are glued from disks, and lists are tensored one factor at a time, with an SC letter for iterated pairing.

**Arrows into a limit** are derived from (shape) and the residuals (sheet §11). So after unfolding they reach the clauses above. The row of §7.2 for r_k of a limit value is the value of that derived term.

### 7.7 (nat) by contraction: evaluating p⟨h⟩ at a closed morphism

*For points this is replaced by §8.3, and for cells of type ≡ between maps by §8.8, which need neither tmap nor θ_T. What follows is still the plan for the other cells.*

*Added after the sheet adopted (nat) as a contraction rule (`spec/kernel-summary.md` §6, `notes/morphisms-by-contraction.md`). It writes in K-3 of `reviews/contraction-nat-metatheory-check-2026-12-23.md`. **Read** (`reviews/canonicity-tmap-check-2026-12-23.md`; T1–T6 written in and checked again in `reviews/canonicity-unit-evaluation-check-2026-12-23.md`).*

**The point of K-3.** `contraction-nat-metatheory.md` §4 says that the evaluator computes p⟨h⟩ through its old body p ▹ T(h). On the sheet T(h) is 1_{T(σ)}⟨h⟩, the rule itself at C := (T(σ) ▸ T(τ)) with p := 1. So "compute p⟨h⟩ through p ▹ T(h)" is circular unless T(h) has a computation of its own. It has one: the old morphism program, by recursion on T. That program has left the checker's trusted text, but the evaluator still runs it. In the evaluator it is untrusted, because every value it gives comes with a witness that the checker checks. The witness uses ⟨h⟩ only as a kernel term, which is type-checked and never evaluated. So nothing is circular.

**Two outputs of the nat-recursion (T2).** The recursion of §7.2 for nat_c builds a **term** N_c(h) : c[σ, 1_σ] ; T(h) ≡ c[τ, h]. Its cases are:
- h_d at an entry;
- pastings at composites;
- the coherence's own naturality;
- h's cells at [–];
- the E5 cases;
- the base cases below.

The recursion builds N_c(h) at the generic h. evc is applied to N_c(h) only at a closed h. tmap uses the terms N_c, never the words, so tmap is a kernel term at the generic h. That is needed, because its witness θ_T is determination at the generic h.

The base cases of the recursion, for the components of the generic morphism. All moves here are along the morphism m : (σ, 1_σ) → (B, τ, h) of Δ^σ.
- *c = h_X, a carrier component:* the unit cell 1_A ; h_X ≡ h_X.
- *c = h_e, a cell component (T3):* m's component at the entry h_e compares (1_σ)_e, moved along m, with h_e. Here (1_σ)_e is the (nat-β) cell (S⃗(1) ; σ_e)⟨1_σ⟩ ≡ S⃗(1) ; σ_e. So N_{h_e} is h_e composed with the moves of its two ends, (S⃗(1) ; σ_e)⟨–⟩ and S⃗(–) ; τ_e, along m restricted to the entries before e. The filler is a coherence (`theorem-r-new-packages-check-2026-12-23.md` §6, step 2). Its letters are those moves, which are calls on earlier entries, so the order of the recursion is kept.
- *c = q⟨k⟩, an end that is itself a contraction term (T4):* N_{q⟨k⟩} is (nat-β)⁻¹ at k = 1, composed with the witness of clause 3 or 4 below for q at k, and moved along the N-cells of k's components. This is the rule's own naturality, read through clauses 3 and 4. q and k's components are proper subterms. This case is needed because the ends of C often contain ⟨⟩, as in S⃗(h) = 1⟨h⟩ at a source that is not a carrier.

**The recursion `tmap(T, h)`.** It takes a covariant expression T in the carriers, in the grammar F ::= K | X | μΔ′ | ∀Δ′ of sheet §6 (one table of places since S122), and the generic morphism h : σ → τ. It returns a term tmap(T, h) : T(A) → T(B) over Γ, Δ^σ. Write S⃗′(h) for tmap applied to each source.
```
tmap(X, h)            = h_X                                  X a carrier of Δ
tmap(Y, h)            = 1_Y                                  Y a carrier of an enclosing Δ′            (T1)
tmap(K, h)            = 1_K                                  K an object over Γ
tmap(K\F, h)          = Λ(ev ; tmap(F, h)),  and the same for F/K and K\ᵐF       K over Γ
tmap(μΔ′, h)          = [σ′_h] : μΔ′[A] → μΔ′[B],  where σ′_h is the Δ′[A]-structure on Y := μΔ′[B] with
                          operation entries   S⃗′(h) ; υ′_e[B]      (S′ read with Y fixed, by T1)
                          cell entries         the cell υ′_e[B], whiskered by S⃗′(h), with its two ends moved
                                               along the terms N_u(h) and N_v(h) of the earlier entries
tmap(∀Δ′, h)          = [ρ′_h] : ∀Δ′[A] → ∀Δ′[B],  where ρ′_h is the Δ′[B]-structure with carrier ∀Δ′[A]
                          and entries υ′_e[A] ; tmap(T′_e, h), with the cell entries moved as for μ
```
- *X.N (T6; shortened after S126).* X.N is now a lax pullback, N ↓ X := ∀(W; a : W → N, b : W → X, r : a ; n → b ; x), or X ↓ N, along any n : N → P. That is a cone, with N fixed and the carrier X only in a target. So **it is the case ∀Δ′ above, and needs no clause of its own.** tmap(N ↓ X, h) is [ρ′_h], whose entries are a, b ; h_X, and r with its end b ; x moved along h's component x[A] ≡ h_X ; x[B] at the entry x : X → P. This is what the earlier special clause wrote out by hand. The old source N ×_P X, for a fibration, is the derived (ext) of sheet §11. An entry e₀ with that source is a body built from e and the transport t, so the evaluator reduces it through e, and no case for it is needed either.
  The places beside the carrier in a last entry are fixed objects K, where tmap is 1.
- *Carriers over an object (S122).* In a first Δ′, a carrier declared over B has the map p and the cells o_d : d ; p ≡ w as entries that end in B, which is over Γ. In σ′_h they are moved like any cell entry, with tmap(B, h) = 1_B.
- Δ′ need not be a cone (T1). In a stream ∀(W, hd : W → X, tl : W → W), tl's target W is read at the apex ∀Δ′[A], by the clause for Y.
- The grammar covers every former of C. Cotensors, limits, homs at points and ⊤ are ∀Δ′, and ⊗, ⊔ and pushouts are μΔ′. The `grpd_k` clause on last carriers is gone from the sheet (S122). Core is now an ordinary last structure, so it is the case ∀Δ′, with the constant I as a fixed object.
- The terms in T may mention τ and h, as in ∀(e : W → B, r : e ; τ_f → e ; τ_g). Their moves are the terms N_c(h).
- At the closed h, the lifts [–] are evaluated by the clauses that already exist: the β of rec for μ, and the legs and Λ for ∀.

**Its witness.** tmap(T, h) is a term over Γ, Δ^σ. At h = 1_σ:
- the moves are ≡ to units, by (nat-β);
- σ′_1 is joined to υ′[A] by (coh′);
- (unit) gives [υ′] ≡ 1.

So determination (sheet §11) gives a kernel term
```
θ_T(h)  :  1⟨h⟩ ≡ tmap(T, h)
```
namely the rule at the type 1⟨h⟩ ≡ tmap(T, h), whose value at 1_σ is (nat-β) composed with the inverse of those cells. Its sources are T(σ), which is over Γ, and its target is T(B), so the side condition holds.

**The clause for p⟨h⟩.** Let h be closed, and p : C[σ, 1_σ].
1. Evaluate h. Its carrier maps are arrows, evaluated by eval. Its components h_e are closed cells, evaluated by evc.
2. *If h is literally 1_σ:* the value is that of p, and the witness is (nat-β).
3. *If p is a multimap* (C = (S⃗ ▸ T), all sources over Γ): the value is eval(p ; tmap(T, h)). The witness is p ◃ θ_T(h), composed with the determination cell p⟨h⟩ ≡ p ; 1⟨h⟩. That cell is one more instance of the rule, since both sides are p at 1_σ.
4. *If p is a cell a → b* (or a ≡ b) between multimaps of C, the word is
   ```
   evc(N_a(h))⁻¹ · evc(p ▹ tmap(T, h)) · evc(N_b(h))
   ```
   with the terms N_a, N_b built at the generic h and evaluated at the closed one. The ends a, b are closed at a closed h, so they are evaluated directly. The witness is the determination cell between p⟨h⟩ and this moved composite, which agree at 1_σ, together with θ_T(h). For higher cells it is the same one dimension up, with the boundary moves taken from the dimension below.
5. *nat_c(h)* (§7.2) is now the case of clause 4 at C := (c[σ] ; T(h) ≡ S⃗(h) ; c[τ]), with p the unit coherence. evc computes it through N_c(h), and its witness is determination, as before.

**Termination (T5).** The first component of the measure of §7.2 becomes the size of the input term **including its displayed type C**, taken after unfolding (B4). The depth of T does not work, because of T4: a q⟨k⟩ inside an end or inside a term of T has a target T_q that may be deeper than T. By precision 1 of `morphisms-by-contraction.md` §2, C_q is displayed inside q⟨k⟩, so it is part of the subterm. Every call is on a proper part:
- tmap on a source or target of an entry of Δ′, which is part of μΔ′ or ∀Δ′;
- N on a subterm, or on the earlier entries (T3);
- the case T4 on q, with C_q displayed inside it.

The other two components stay as they are. The calls to eval and evc that follow are on terms already in the input, or on the β entries and legs of lifts. B4 unfolds once, and the result is finite, since each definition mentions only earlier ones. Evaluation never unfolds again. Unfolding keeps the side condition. An opaque object in T is a K over Γ, and so is its unfolding, where tmap is 1. An opaque map inside a term of T becomes a term over the same context, where the recursion for N applies.

**Where this goes in the checker.** It goes in `checker/src/canon/`, next to `beta` and `compose`. It needs the first-or-last structure formers on the rebuilt kernel, which are not there yet. Two tests:
1. Take Σ = (X, s : X → X), σ the ℕ-structure, and h := [τ] for τ := (ℕ, s ; s). Then h is doubling, and tmap(μ(Y, y : (X ▸ Y)), h) takes y(3) to y(6).
2. A cell entry whose ends are composites through S(h), which exercises T3 and T4. Take Δ = (X, m : (X ⊗ X ▸ X), r : m ≡ m) at a closed h. The type of h_r has the end S(h) ; τ_r with S(h) = 1⟨h⟩ on X ⊗ X, so evaluating it goes through N_{1⟨h⟩} (T4) and the base case at h_m (T3).

In both, the witness should check.

### 7.8 (unit) by contraction: evaluating p⦃h⦄

*For points this is replaced by §8.3, which does not need K. What follows is still the plan for cells.*

*Added after the sheet adopted (unit) as a contraction rule (`morphisms-by-contraction.md` §9, PR 3526). **Read twice** (`reviews/canonicity-unit-evaluation-check-2026-12-23.md`): V-1 to V-3 are written in, and the second look checked the directions throughout. It corrected one direction, at last structures (W-1 there).*

**The setting.** For a first Δ, h : υ → τ, and for a last Δ, h : τ → υ, with τ fixed. The rule gives p⦃h⦄ : C from p : C[[τ]], with (unit-β) p⦃[τ]⦄ ≡ p. The generic comparison is the rule's own cell k(h) := refl⦃h⦄ : [τ] ≡ h, item 2 of §9.

The problem is the same as K-3. k(h) is a ⦃⦄-term, so its values cannot come from evaluating ⦃⦄. So the evaluator computes the values of k(h) at closed points itself, by a recursion K. **The witness uses k(h), and K only gives its values (V-1).** K is defined only at closed points, never at a generic h. It is not even a cell between maps at a closed h, since a carrier has infinitely many closed points.

**K, the values of k(h) at closed points.** By recursion on Δ and on the value of the point.
- *First Δ, at a carrier X and a closed point x of U_X.* By the row "Initial models" (Lemma L), x ≡ υ_e(x⃗), with x⃗ smaller. Then
  ```
  K_X(h)(υ_e(x⃗))  :=  [τ](υ_e(x⃗)) ≡ τ_e([τ](x⃗)) ≡ τ_e(h(x⃗)) ≡ h(υ_e(x⃗))
                       by the β entry of [τ] at e,  then τ_e(K(h)(x⃗)),  then h_e inverted
  ```
  At closed cells it acts letter by letter on the word (§7.1).
- *Last Δ* (V-2), cones and coinductive ones alike. Values into υ are given by their destructors' values (E4). So K at a closed point w is given at each destructor d by three steps, in the order opposite to the first case, since h and [τ] now point into υ:
  ```
  υ_d(K(h)(w))  :=  υ_d([τ](w)) ≡ T([τ])(τ_d(w)) ≡ T(h)(τ_d(w)) ≡ υ_d(h(w))
                    by the β entry of [τ] at d inverted,  then T(K(h)) at τ_d(w),  then h_d
  ```
  At a cone T is over Γ, so the middle step is the identity and K_d(h) = [τ]_d⁻¹ · h_d. A destructor whose target is the carrier, such as tl of a stream, calls K again at the point's tl-value. This is evaluated lazily, one destructor at a time, as values of last structures are (E4).
- *Cell entries e,* in the order of Δ. These are the fillers between h_e and [τ]_e, moved along the K of the earlier entries.

**The witness at a point (V-1, step 3).** k(h)(x) ≡ q(K_X(h)(x)), by induction on the closed value x = υ_e(x⃗). Item 3 of §9 at the entry e says that k(h)'s component at e fits h_e. So k(h)(υ_e(x⃗)) is, up to a coherence:
1. the β entry;
2. τ_e(k(h)(x⃗));
3. h_e inverted.

The induction hypothesis gives step 2. For each closed x, this is a finite composite of kernel cells, and the evaluator builds it. For a last Δ the induction runs over the destructors that are read.

**The clause for p⦃h⦄.** Let h be closed.
1. *If h is literally [τ]:* the value is that of p, and the witness is (unit-β).
2. *If C does not mention h:* the value is that of p, and the witness is determination (item 1 of §9).
3. *Otherwise.* Let tr_k(p) be p carried along k(h) by the iterated (coh′) of "Strength, back" in §9: contract k_X and then the k_e, in the order of Δ, and move p along the (coh-β) cells of the earlier contractions.
   - *Witness.* tr_k(p) is a term at the generic h, so p⦃h⦄ ≡ tr_k(p) is determination. The two sides agree at [τ], by (unit-β) twice, which gives k([τ]) ≡ refl, and then by (coh-β). This is a kernel term. It is checked and never evaluated, like θ_T in §7.7.
   - *Value.* tr_k(p) is an instance of (coh′). Its value at the closed h is given by the clauses for (coh′) of §2.3 and §7.2. Those clauses need the values of the contracted cell k(h) at the closed points and cells that occur, and nothing more. These values are the words of K, each with the pointwise witness above.
4. *Inputs beside the carrier.* The same, with f and κ in place of h (§9, last paragraph). K starts from κ in place of h's entry cells.

*K([τ]) ≡ refl is not needed.* The witness uses k([τ]) ≡ refl, which is (unit-β). Pointwise, K([τ])(x) is β followed by β⁻¹ at each step, so it is ≡ refl by a cancellation coherence. Clause 1 does not use this, because there h is literally [τ].

**Termination.** K recurses on the value of the closed point, which is finite and already computed. For a last Δ it recurses on the destructors read, which are finite in number. It also recurses on the entries of Δ, in order. tr_k(p) is a fixed number of (coh′) instances, one for each entry. So the measure goes down. It is the measure of §7.7, followed by the size of the value.

**Test (V-3).** First Δ = ℕ = μ(X, z, s) with τ := (ℕ, z, s ; s). Let h := [τ] ; 1_ℕ with its cells, which is not literally [τ]. Take C := ([τ]_X(3) ≡ h_X(3)) and p := refl.
- 3 = s(s(s(z))), so the value of p⦃h⦄ is the word K_X(h)(3). It has four β entries, three at s and one at z, and four inverted uses of h's cells, three of h_s and one of h_z.
- The test also checks the pointwise witness k(h)(3) ≡ q(K_X(h)(3)), which carries the weight of the clause.

## 8. The program, for points

*2026-12-30, "Compute closed terms to canonical form". Run. The termination argument of §8.5 was rewritten after its first reading (`reviews/canon-termination-reading-2026-12-30.md`, T-1 to T-3). The new text and the one in §8.7 are unread.*

`kcheck --canon FILE` evaluates every closed point of the file: every checked term of type (⊤, …, ⊤ ▸ A) or ( ▸ A). It prints the value and hands the checker a cell w : t ≡ value, whose type must be exactly that. The program is `checker/src/canon/` (`point.rs`, `con.rs`, `prod.rs`, and for structures over ⋆ `over.rs` and `word.rs`) and its tests are vignettes 66, 204 and 217. It adds no rule and is untrusted: a mistake in it can only give a refused witness or no answer. `CANON=1 checker/cross-check.sh` also gives the witnesses to the Rocq table of rules, which accepts all those of vignettes 66, 125 and 204, and those of §8.7.

### 8.1 Values

One function does everything: run(f; v⃗) takes a multimap f and values of its inputs, and gives the value of f ∘ v⃗ with its witness. A value is a multimap at values:

| Object | Value |
|---|---|
| a first structure, ⊗ | an operation υ_e at values |
| a last structure, A\C, C/A | a *closure:* a map into it at values. It is evaluated when a leg or an evaluation is applied to it |
| ⊤ | the point itself |

- Closures at last structures replace the tuples Λ⟨q(v_i), r_k⟩ of §2.2. A tuple has to be joined to the term by uniqueness, with the cells r_k in the witness. A closure needs no witness until a leg is read, and then the witness is the β cell of that leg. It works in the same way for cones and for streams, and B1 holds for free: no cell is looked at.
- A point of type ⊤ → A keeps its input ⊤ as an empty slot in the value. If the value does not use the slot exactly once, as in a pair (v, v) or a constant map, then no composite of operations has the type ⊤ → A. The program then evaluates t ∘ ∗, where ∗ : ( ▸ ⊤) is x ; ! for the free point x of ⟦D⁰⟧, and says so. By (prod) without factors the two are the same data.
- In a context with variables, a term that waits for a variable is a value as it is. So the same program evaluates open points.

### 8.2 Clauses

| f | Step |
|---|---|
| g ∘ (a₁, …, aₙ) | an associativity coherence, then the aᵢ, then g at their values. Values go into place by a congruence, which is (con) at (≡) |
| a coherence that is a map | the composite of the maps in it and of the \|c^±1\| of its cells between objects. The program searches for the composite. Its witness is one coherence, so the side condition checks the result of the search |
| [σ] of a first Δ, at υ_e(x⃗) | the β entry [σ]_e, after the cell p⟨h⟩ ≡ p ; h_X (Determination, sheet §11) |
| a leg υ_e, or an evaluation, at a closure | the β entry of [σ], or the residual β cell |
| p⦃e⦄ by any case of (con) | §8.3 |
| [p, q, r] of (arrow), at an end of I | κ₀ or κ₁ |
| \|c\| and \|c⁻¹\|, c : A ≡ B | by the form of c: (eqv) gives the map or the inverse. A coherence gives the composite as above. Under (con), \|p⦃e⦄\| ≡ \|p\|⦃e⦄ |
| ⊤ → ⟦D⁰⟧ from (prod) | the point x. The witness: two points of ⊤ are ≡, and \|c⁻¹\| cancels \|c\| |
| A × B → ⟦×⟧ from (prod) | m(a, b), for the parts a and b of the point. The witness: two points of A × B with the same parts are ≡ (`checker/src/canon/pairs.ktt`), and \|c⁻¹\| cancels \|c\| |

### 8.3 (con) at points: one principle instead of two recursions

§§7.7 and 7.8 evaluate p⟨h⟩ and p⦃h⦄ by building maps tmap(T, h), naturality cells N and values K(h) by recursion on the type and on terms, with a witness θ_T. For points none of this is needed.

Let e be the end of any case of (con): (≡), (lift) or (mor). Write δ for its start. By (con) itself, **two terms l(e) ≡ r(e) as soon as l(δ) ≡ r(δ)**, when both are defined at a generic e and the condition of (con) holds for the type l(e) ≡ r(e). So an equation "p⦃e⦄ commutes with one operation" follows from (con-β) at δ, on both sides. That gives all the clauses. Let C be the displayed type (S⃗ ▸ T).

1. *The arguments go inside:* p⦃e⦄ ∘ v⃗ ≡ (p ∘ v⃗)⦃e⦄. Then p ∘ v⃗ is evaluated, to x say.
2. *T does not mention e:* x⦃e⦄ ≡ x.
3. *T is a carrier X, at (mor):* x⟨h⟩ ≡ h_X ∘ x. *T is the end y, at (≡) between objects:* x⦃y, c⦄ ≡ \|c\| ∘ x.
4. *T is a first structure or ⊗:* x = υ_f(x⃗), and υ_f(x⃗)⦃e⦄ ≡ υ_f(x⃗⦃e⦄), each xᵢ in the type of its own input.
5. *T is a last structure or a residual:* the value is the closure x⦃e⦄. A leg or an evaluation d passes inside: d ∘ x⦃e⦄ ≡ (d ∘ x)⦃e⦄.
6. *An input F(y) of C mentions the end y, at (≡) between objects:* p⦃y, c⦄ ≡ (p ∘ b)⦃y, c⦄, where b : F(y) ▸ F(u) is the identity contracted back along c. On the right the input is fixed.

At (mor) the sources of C are over Γ, by the condition of (con). At (lift) the sheet has no condition on C, so an input can mention the end there too. Clause 6 is written for (≡) only, and the program refuses the case at (lift) (§8.6). No clause looks inside a term of T, so the cells of a signature in T, which were the reason for the terms N (T3, T4 of §7.7), play no part.

### 8.4 Tests

All with the witness checked:
- the numerals of §2.3 and the pairs of §2.5;
- addition by recursion into N\N and N/N, and the third element of a stream;
- a pullback over ℕ, with a cell in it that is not refl;
- numbers, maps, pairs and function objects carried along a cell N ≡ L between objects, also with the cell itself made by (con);
- doubling as a morphism of (X, s), inside a pair (test 1 of §7.7) and inside a function object;
- discarding an input, and a pair carried to ⟦×⟧ and back.

### 8.5 Termination

*Argued. Rewritten after two readings (`reviews/canon-termination-reading-2026-12-30.md`): it holds with the measure below (U-1). For signatures without entries over ⋆; §8.7 has the rest.* The claim is about one evaluation: it ends in a value. A closure is a value, and what it does under a leg is another evaluation.

**Computable points.** Tait's method, as in §2.6. A point is computable when its evaluation ends and the value v is as follows:
- *At a first structure or ⊗:* v = υ_e(x⃗) and each xᵢ is computable at its source. This is a *least* fixed point. The clause is monotone, because the carriers of a signature stand only in open places, and A in a source A\F is over Γ. So "below x" means below in the derivation that x is computable. It does not mean a smaller term: an argument can be a closure, and a point that an evaluation of this closure gives is below x.
- *At A\C and C/A:* every evaluation of v at computable points is computable.
- *At a last structure:* every leg of v, at computable points if the leg has inputs, is computable. A leg may end in the same structure, as the tail of a stream does, so this is a *greatest* fixed point. It says that every finite list of legs ends in a computable value.

A map is computable when it takes computable points to computable points.

**Lemma (con).** Let p be computable at C[δ], and let e be the end of a case of (con). At (≡) let |c| and |c⁻¹| be computable. At (lift) and (mor) let each map h_X be computable at the points of X that are below p(v⃗), for the inputs v⃗ in question. Then p⦃e⦄ is computable at v⃗.

*Proof.* The measure is lexicographic: first the number of inputs of C that mention the end, then the derivation that p(v⃗) is computable at the innermost first structure that the proof is inside of, and then the target T of C. The derivation comes before the target because of infinitary sources (U-1): from sup(f) in μ(X; sup : (ℕ\X) → X) the proof goes to f at ℕ\X and then to f(n) at X, so the target goes down and up again. The point f(n) has a derivation that is a proper part of the one for sup(f).
- *An input mentions the end.* Clause 6 of §8.3 is used once. It fixes all inputs, so the first number becomes 0. The back maps bᵢ have a fixed input, so for them the number is 0 already, and their target is an input of the old C. (An induction on T alone fails here: in C = (F(y) ▸ y) the input F can be larger than the target.)
- *T is a carrier or an end:* the value is h_X or |c^±1| after a point that is computable.
- *T is a first structure or ⊗:* clause 4 goes to the arguments. They lie at sources of T, which are smaller expressions, or at T itself and are below.
- *T is A\F or C/A:* an evaluation of x⦃e⦄ at a is (x at a)⦃e⦄, at the target F. If A mentions the end, which only (≡) allows, clause 6 comes first, once, and its back map has the target A, a part of T.
- *T is a last structure:* we have to show that every leg is computable, and may use coinduction. A leg of x⦃e⦄ is (d ∘ x)⦃e⦄. It lies at a smaller expression, where the induction applies, or at T again, where it has the same form with the computable point d ∘ x in place of x. So the points x⦃e⦄ with x computable, together with the computable points, are closed under legs. ∎

**Every map of the kernel is computable.** By induction on the term. The cases that need more than their parts:
- *[σ] from a first structure, at x.* By induction on the derivation that x is computable. The β entry gives σ_e at S([σ])(x⃗), which is 1⟨h⟩ with h = [σ]. So the lemma is used at the very morphism that is being proved computable. It asks for [σ] only at points below x, and there the induction hypothesis gives it.
- *[σ] into a last structure, at w.* By coinduction. A leg gives σ_d at w, followed by F([σ]), which is again (con) at (mor) with h = [σ]. The points [σ] ∘ w with w computable, together with the computable points, are closed under legs, by the argument of the lemma in the case of a last structure.
- *(eqv), (arrow), (prod), and coherences:* the value is given by parts that are computable by induction. (coh) gives a composite of the maps in it and of |c^±1| for its cells between objects.

**(eqv) and |c|.** |c| is evaluated by the form of c: (eqv) gives one of its two maps, a coherence gives a composite of the |cᵢ^±1|, and (con) gives |p|⦃e⦄. Each goes to a part of c.

### 8.6 What is refused

The program says "no value" and why. The reasons that a closed point can meet:
1. from §8.7: a path in the base that is not a word in the sense of that section, recursion out of a structure over ⋆, transport along an arrow of the base, and points without the input ⊤;
2. a leg whose source is X.N, with a base for its parameter;
3. an input of C at (≡) that depends on the cell c and not only on its end;
4. an input of C at (lift) that mentions the end, and an object that varies at (lift) in another place than the program knows, since the sheet has no condition on C there;
5. (con) at a target that is no carrier, end, structure, ⊗, A\C or C/A;
6. (con) at a point of a first structure whose value is not an operation of the structure at δ;
7. (img) and (fill);
8. more than 200,000 steps. This is a limit of the program and not of the algorithm.

### 8.7 Points of structures over ⋆: descent and the winding number

*2026-12-30. Run (`over.rs`, `word.rs`, `over.ktt`; tests in vignette 217). The termination argument is at the end.*

**The setting.** Δ has a carrier X with a family F over it: E, p : E → X, and the lifts. A point d : S → X with a value over it gives m : W → E and f : W → S, a cell c : m ; p ≡ f ; d, and an equivalence i : W ≡ Pb(p, d) with |i| ≡ (m, f, c). A cell r : x ≡ y between maps S → X with a value over it gives e₀ : Pb(p, x) ≡ Pb(p, y), which is what transport along r does. Write (e, s, g) for the point of Pb(p, d) with g : e ; p ≡ s ; d.

**Values.** z ; m at E, the given points at X, and |i| ∘ z at Pb(p, d). A leg reads the last one as (z ; m, z ; f, z ▹ c). Then z ; m ; p ≡ z ; f ; d by c.

**The one clause.** What is left is |i⁻¹| at a point (e, s, g). This is "which z has the coordinates e and s, when the path is g": the encode map of §6.2. The cell g is a closed cell of the base, and the program writes it as a word.

1. *Words.* A coherence between maps is a composite of the cells in it, each whiskered by maps, and of coherences with no cells. The program finds the composite by a search over the words of the context. Its witness is one coherence, so the side condition checks the result. This is done again inside the cells, until no cell is a coherence. a ; a⁻¹ is cancelled.
2. *The cell o of a pullback at a point (e, s, g)* is g, by the β rule, with the β cells of the two maps around it.
3. *The start.* Letters that move e are carried out first: (e, s, (k ▹ p) ; g) ≡ (e′, s, g) for k : e ≡ e′. Then comes the cell c of a value, and (z ; m, z ; f, z ▹ c) ≡ z ; |i′|.
4. *A letter r^±1.* (e, s, g) ; |e₀| ≡ (e, s, g ; (s ◃ r)). So the point after the letter is the point before it, followed by |e₀^±1|.
5. *A cell κ ▹ d with κ : s ≡ s′* moves s, and t stays. A letter r of Δ with maps after it, such as r ▹ d for d : X → X, is of this kind too: it is a cell of S = X, and e₀ is not used.
6. *Change of the base point.* If the point is known over d and r starts at x, where s ; d and a ; x are the same word, then the point t ≡ (e, s, g) is written over x as (t ; pe, a, (t ▹ o) · (κ ▹ d)), with κ : t ; pb ≡ s. It is a closure whose path is read off t, and not off g. Back from b ; d to d there is the map (pe, pb ; b, po).

So |i⁻¹|(e, s, g) ≡ z ; |i′| ; |e₁^±1| ; … ; |eₙ^±1| ; |i⁻¹|, and this composite is evaluated from the left. In the circle e₀ is |i⁻¹| ; s ; |i|, and everything between two s cancels.

**Transport is not used.** The clause needs one fact about the lifts α of F, in step 4: transport along an identity cell is 1.

**Lemma (ζ ≡ 1 at points).** Let F : Fib(X), x₀ : ⊤ → X, and t : V → E with t ; p ≡ ! ; x₀. Then t ; ζ ≡ t, where ζ is transport along the identity cells, and the cell lies over the identity.

*Proof.* The fibre Pb(p, x₀) is the value over x₀ of the constant family with the identity as its inverse data. So Proposition V of `associativity-from-connection.md` applies to it, and t factors through the fibre. ∎ (`zcE` and `zcX` in `over.ktt`, checked. No hypothesis on F, on either side of ⊗.)

**Tests** (vignette 217). The circle with the integers and the successor over it:

| Loop c | \|i⁻¹\|(0, 1, c) |
|---|---|
| refl | 0 |
| ℓ | s(0) |
| ℓ · ℓ · ℓ | s(s(s(0))) |
| ℓ · ℓ⁻¹ · ℓ | s(0) |
| ℓ⁻¹ | s⁻¹(0) |

Then the same with a family of loops n ◃ l, for n in ℤ, that act trivially: the loop at 1 gives 0, ℓ · (1 ◃ l) · ℓ gives s(s(0)), and (1 ◃ l) · ℓ · (0 ◃ l)⁻¹ gives s(0). These use steps 2, 5 and 6. All witnesses are checked. The same file on the other side of ⊗ gives the same values, and there the Rocq table accepts all witnesses. (On the side `before` the export leaves out terms that use a letter, `checker/README.md`.)

**What is refused.** Step 1 gives a word when g is built from the cells of Δ, cells between maps into S, W and E, coherences, cells o of pullbacks at points, and the cells of §8.8. It gives none for a cell of X that is a letter there, or for a coherence that uses the inverse of an equivalence, such as |i⁻¹| ; (|i| ; f) ≡ f. Also refused, without an obstruction that I know: transport along an arrow of X (its value is the map h of the arrow's value), cartesian families, recursion out of a structure over ⋆, a value over a map d that is not reached by step 6, and Δ over Core(Z).

**Termination** *(the version for S and W over Γ is read, X-1 to X-3 of the review file. The version here is more general. It is read too, and Y-1 to Y-3 are written in).* Order the letters of Δ by their place in the signature. In a word in X, call an atom u ▹ r_j^±1 ▹ w *active* if w is empty. Only active atoms are letters for step 4. The others are moved by step 5. Let ρ(g) be the largest active letter in the word of g, that is, the one that comes latest in the order, or 0 if there is none.

*Condition (P).* For each entry d : S → X with a value over it, with object W, and for each end x : S → X of a letter with a value over it, the points of S and of W hold no path of X: S and W are not made from a pullback over X. They may be a carrier or a total object E. A point of E is z ; m with z in some W, so under (P) it holds no path either. (S and W over Γ are a special case. X-2 asks about Δ := (X over ⋆ ; c : ⊤ → X over ℤ ; d : X → X over El_X ; r : c ≡ c over the successor), where S = X and W = E. This satisfies (P).)

*Claim.* Under (P), the evaluation of |i⁻¹| at a point (e, s, g) with computable e and s, and with a word for g, ends: in a value, or in a refusal of the list above. This is about the clauses without the step limit of §8.6.

*Letters of e₀.* The value of r may not mention r. The checker asks this for the whole value, and Rocq for w, c and every inverse datum: they are weakenings from the entries before r (U-2 of the review file, settled; tests in vignette 217 and `rocq/Tests/Refused.v`). So all letters in e₀[υ] are components υ_q with q before r. The entry r stands inside the term υ_q too, since the term contains Δ, but not as a letter.

*What is evaluated does not contain g.* Steps 3 to 6 make a term t with (e, s, g) ≡ t, from left to right: z ; |i′| at the start, then |e₁^±1| for a letter, a map (pe, pb ; b, po) for a base change downwards, and the closure of step 6 upwards. In all of them the earlier point comes in as t and not as (e, s, g).

*What comes back in step 6.* The path of the closure is (t ▹ o) · (κ ▹ d) with κ : t ; pb ≡ s. Here κ is a cell of S, so every atom of κ ▹ d ends in d, and none is active (Y-1). It can hold r, as r ▹ d, but that never leads to e₀ again.

*A map after a path makes no letter active* (Y-2). Only clause 3 of §8.8 replaces a letter by a cell σ_ℓ, and only for a map [σ] out of the letter's own first structure. For a letter of Δ this would be recursion out of a structure over ⋆, which is refused (above, and in `con.rs`, where `read` asks for a structure with no value over ⋆). For a letter of another structure, σ_ℓ is a part of g or of some e_j. Its active letters are counted in ρ(g), or come before r_j by the paragraph on e₀.

*Proof of the claim,* by induction on ρ(g) = r. Let 𝒞 be the points that are computable in the sense of §8.5, where a point of E is z ; m or a given one with z in 𝒞, and a point (e, s, g) of Pb(p, d) has e and s in 𝒞 and a word for g **with all active letters before r**. By the induction hypothesis |i⁻¹| takes a point of 𝒞 to a point of W in 𝒞.
- z ; |i′| is in 𝒞, since its path is z ▹ c′, and c′ is no letter.
- Let v be in 𝒞 and let r_j be an active letter of g. Its e_j is a term over the entries before r_j, and r_j is r or before it. So all letters in e_j are before r, and the induction on terms of §8.5 shows that |e_j^±1| takes v to a point of 𝒞. The new clauses are |i⁻¹|, which is the induction hypothesis, and maps into Pb(p, d) and E. A path that such a map makes has a word by §8.8, in the letters of e_j and of the paths in v. A map after a path only makes letters inactive.
- Step 5 does not change t. Step 6 gives a closure in 𝒞, by the last paragraph. By (P) its base point a holds no path, so a is in 𝒞. The downward change gives t ; (pe, pb ; b, po), whose path is that of t.
- So t is a point of 𝒞. The last step is |i⁻¹| at t, and it ends by the induction hypothesis. If ρ(g) = 0, then t is z ; |i′| up to steps 5 and 6, and the value is z. ∎

A cell that has no clause can stand in a word as an atom that moves neither e nor s. Then the program refuses, which is the second case of the claim.

*Without (P)* the claim is open, for S and for W (Y-3). If S = Pb(p, x), the base point s has a path of its own, with letters that ρ(g) does not count, and e_j can use this path. For W the example is a further entry d₂ : X → X over d₁ ; El_X, where W = Pb(p, d₁). To count the letters in these inner paths too is not enough: the step from r to letters before r fails, since e_r is applied to a point that can hold r. A case to test a proof on (by hand, not checked): let W over c be the object of (y, g, e) with g : y ≡ y and e over y, and let e_r(y, g, e) := (y, g, g · e). Then e_r at (c, r, z) needs e_r at z. This ends since z is nested less deep. So a proof needs an induction on the depth of the nesting, and has to show that e_r does not raise it, or bound how much.

*Tests* (vignette 261). In the example of X-2, the point 0 over d(c) is moved along refl, r ▹ d, (r ▹ d)², l, and words in r ▹ d and l^±1, where l : c ; d ≡ c ; d is a loop that acts trivially. The longest is (r ▹ d) · l · (r ▹ d) · l⁻¹ · (r ▹ d)⁻¹, with two base changes upwards. The value is the point 0 of E each time.

That some algorithm finds the value does not depend on this argument: canonicity gives a value with a witness, and a search finds it (§6.0).

### 8.8 Closed cells as words

*2026-12-30. Run (`cell.rs`, with the words of `word.rs` and `over.rs`; tests in vignette 261). The termination proof is argued, unread. This replaces the plan of §§7.2, 7.7 and 7.8 for cells of type ≡ between maps with one input.*

**The result.** A closed cell c : u ≡ v between maps is a word: a composite of generators g^±1, each whiskered by maps, with associativity and units between them. `kcheck --canon` prints the word, and the checker types the witness c ≡ word. §7 has a clause for each former. Here three of its clauses, for (nat), (unit) and (≡), are the one principle of §8.3: to have l(e) ≡ r(e) at every end e, it is enough to have it at δ.

**The clauses.** Coherences and cells of pullbacks are in §8.7, steps 1 and 2. For a composite u(τ⃗) of maps that do not vary and then operations τ_d, let N_u : u(σ⃗) ; h_X ≡ u(τ⃗) be made from the h_d and the naturality cells σ_d⟨h⟩ ≡ σ_d ; h_X. Here h_X goes to the left past one operation after the other. So N_u exists only if every operation after the first starts at a carrier Y, where h_X becomes h_Y. At another source S⃗ it becomes S⃗⟨h⟩, and the cell stays a letter.
1. *At the point:* p⦃δ⦄ ≡ p, by (con-β).
2. *(mor), at a cell type u ≡ v of maps into a carrier X:* p⟨h⟩ ≡ N_u⁻¹ ; ((p ▹ h_X) ; N_v). A side can also be q⟨h⟩ itself or a composite that ends in h_X. So a naturality cell that the user writes becomes the program's own one, and that one is a generator.
3. *A map out of a first structure after a cell of it:* υ_r ▹ [σ] ≡ N_u ; (σ_r ; N_v⁻¹). It follows from clause 2 at h = [σ] and the β entry υ_r⟨[σ]⟩ ≡ σ_r.
4. *(≡), at a cell k : t ≡ y between maps:* p⦃y, k⦄ ≡ K_u⁻¹ ; (p ; K_v), where K_u : u(t) ≡ u(y) has k at every y in the composite u.
5. *(lift), after generators:* w ▹ p⦃h⦄ ≡ M_u ; ((w ▹ p) ; M_v⁻¹), for a composite w of generators υ_d. A side u of the cell is a composite in which h_X stands once, or not at all. Let s be the composite of the maps before h_X in w ; u, back to a generator from an object that is no carrier. All these maps have to be generators. Then M_u is N_s at h followed by N_s⁻¹ at [τ], with N_s : s ; h_X ≡ s(τ⃗) from clause 2, taken at the morphism (τ⃗, h). If a side has no h_X, there is no M. If the ends have enough generators, w is empty. So a uniqueness cell is computed at the points of the structure, as [τ] is.
6. *(eqv), at an arrow t with a cell e : t ≡ |c|:* eqv(t, …) ≡ c, because the two cells have equal arrows (vignette 218). Such a c is found for t = |c|, and for a coherence whose arrows all have one: it is the same coherence between cells of type ≡.

nat_c(h) of §7.2 went by recursion on the term c. Clause 2 does not: at the identity morphism both sides are p, and the rest is (con).

**Tests** (vignette 261).

| Cell | Word |
|---|---|
| r⟨f⟩, for the map f of degree two from the circle to itself | r · r |
| (r⟨f⟩)⟨f⟩ | r · r · r · r |
| (r · r⁻¹)⟨f⟩ | 1 |
| β⁻¹ · (r ▹ f) · β, with a naturality cell written by hand | r · r |
| r · r moved along r | r · r |
| r at x ; s ≡ x ; s, under a map to the circle with r ↦ r · r | r · r |
| eqv(\|r\| ; \|r\|, …) | r · r |
| υ_x ▹ U between β cells, for the uniqueness cell U : [x] ≡ [x] that has r at the point | r⁻¹ |
| x ▹ U, x ; s ▹ U and x ; s ; s ▹ U, for the uniqueness cell U that has r at the point x, where s goes to the map of degree two | r⁻¹, r⁻¹ · r⁻¹ and r⁻⁴ |
| a uniqueness cell with x ; s in its ends, or with s there and after x | r⁻¹ · r⁻¹, and r · r in the other direction |

The same loops in the circle with the family of §8.7 have the winding numbers 2, 4, 0, 2, 2 and −1. The Rocq table accepts every witness that can be exported. Those that use a letter of a family on the side `before` can not (`checker/README.md`).

**Termination.** *Claim.* Without cells of pullbacks at points, every cell has a word, and the clauses find it in finitely many steps. Take the maps and cells for which there is no clause as generators.

*Proof.* Call a cell good if it has a word. Call a map h good if c ▹ h is good for every good c, and also h ▹ c, so that whiskering by h changes a word into a word. By induction on terms, every cell and every map is good:
- a variable and a map without a clause are good, because the letter whiskered by the map is a letter. A composite of good maps is good. A coherence is a composite of whiskered parts, so it is good, or it is a letter itself;
- *a generator υ_d* is good on the right. On the left clause 5 can apply to a letter p⦃h⦄, and gives w ▹ p with M_u and M_v. Here the induction is on the letter and not on the map (V-1): **every letter of the word of a term is that term or is built from proper parts of it,** by the cells N, M and β of the clauses. Each clause keeps this, since it uses parts only. So the letters of the word of p are smaller than p⦃h⦄, and M is made from h_d, which is a part too;
- *[σ] from a first structure:* the letters of c are υ_r^±1, or have no clause with [σ]. Clause 3 replaces υ_r ▹ [σ] by σ_r and N. The parts σ_r and h_d of these are parts of the term [σ], so they are good;
- *clause 2:* p, h_X and h_d are parts of the term. So p has a word, and p ▹ h_X has one because h_X is good. The naturality cell in N is a generator. For a side q⟨h⟩ there is one more generator, the β cell;
- *clause 4:* p and k are parts of the term. *Clause 6:* c is made from parts of t.

A word is finite, and a clause is used once for each letter of a part. ∎

With cells of pullbacks at points, the claim is relative to §§8.5 and 8.7, because step 2 evaluates the point.

**What is left as a generator.** These cells have a value, but the program keeps them as letters, and §8.7 refuses a path that goes through one of them:
- (eqv) from an arrow that clause 6 does not take to a cell, with its inverse data l and r, and the cells that an Inv rule gives (E3 of §7.2);
- (lift) after a point that is no composite of generators, or with another map before h_X in an end;
- cells into a last structure, except pullbacks, and cells of (arrow);
- cells between multimaps with several inputs or none, cells between cells, and directed cells. Clauses 2 and 4 use only (con), so they have the same form there.

## 5. Open

| Item | Owner |
|---|---|
| ~~Implement the clauses for points, with unfolding first (B4), and check the witnesses with the checker~~ | done 2026-12-30, §8 |
| The refusals of §§8.6 and 8.7 | "Compute closed terms to canonical form" |
| A reading of §8.5 | first reading: `reviews/canon-termination-reading-2026-12-30.md`. done twice: T-1 to T-3, S-1, S-2 and U-1 are written in |
| ~~A reading of §8.8~~ | done, V-1 and V-2 written in. Clause 6 and composites of several operations in clause 2 are newer |
| ~~A reading of the termination proof of §8.7~~ | done, X-1 to X-3 written in |
| ~~A reading of the version of the termination proof of §8.7 with (P)~~ | done (fifth reading), Y-1 to Y-3 written in |
| Termination of §8.7 without condition (P): S or W made from a pullback over X | "Compute closed terms to canonical form" |
| ~~B1–B5~~ | written in |
| An evaluator for closed arrows and cells, at free shapes (B5) and at glued bases (§6.4 item 1) | §7, read (`reviews/canonicity-algorithm-6-7-check-2026-12-23.md`), with E1–E5 written in. **Cells of type ≡ between maps run** (§8.8). Left: the list at the end of §8.8, and the tests 2 and 4 of §7.5: "Compute closed terms to canonical form" |
| Computing with descent | §6 (argued, unread). **The winding number runs** (§8.7). Left: §6.4 items 2–3, and item 1 as the row above: "Compute closed terms to canonical form" |
| A reading of §§1 and 3 | done: `reviews/canonicity-algorithm-1-3-check-2026-12-23.md`, K1–K4 written in |
| ~~Values at function types (residuals)~~ | §2.6 (argued, unread) |
| A constructive model of (DESC) for values | open; candidate for the outbox if it does not move |
| Evaluate p⟨h⟩ of (nat) by contraction, with T(h) by the recursion tmap on T (K-3 of `reviews/contraction-nat-metatheory-check-2026-12-23.md`) | §7.7, read (`reviews/canonicity-tmap-check-2026-12-23.md`), T1–T6 written in; for points §8.3 replaces it and for cells of type ≡ between maps §8.8, and both run |
| Evaluate p⦃h⦄ of (unit) by contraction | §7.8, read (`reviews/canonicity-unit-evaluation-check-2026-12-23.md`), V-1 to V-3 written in; for points §8.3 replaces it and for cells of type ≡ between maps §8.8, and both run |
| Bring the algorithm to S122–S124 | done: §6.00 (descent as (effective)), §7.6 ((arrow), derived (tensor)), §7.7 (one table of places, X.N, carriers over an object), §3 and E4 (Core as a last structure); argued, unread |
| The derived (tensor)'s inverse reduces by (arrow), residual and recursor β steps (§7.6) | (D¹, D¹) run by hand to the end in §7.6.1; done for the three cases that exercise every kind of step: (1,1) in §7.6.1, (2,1) in §7.6.2, (1,2) in §7.6.3; argued, unread |
| Transport along c in the glued G_→(h) is h, the cocartesian step (§6.00) | done: it is (glue-tr), sheet §11 (`reviews/canonicity-algorithm-6-00-check-2026-12-23.md`) |
