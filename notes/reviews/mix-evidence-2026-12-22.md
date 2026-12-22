# Review: evidence at mix premises (spec §8.1, commit d7481221)

Date: 2026-12-22. Independent check of the sub-bullet *evidence at mix premises* of the **Gap marks** bullet in spec §8.1, against spec §3.3 (Semantics), §3.4, §3.5, §3.7 and the (MIX-intro) bullet with its soundness argument (`notes/no-go-reexamined.md` §1.6, §4.5). Reference model: (∞,ω)-categories (coinductively complete), multimaps are maps out of Campion's Gray tensor, and `t mix(P|Q)` means that the full currying T : ⊗P ⊗ ⊗Q → M := L\(Z/R) sends every mixed cell c (the generating (p+q)-cell of Dᵖ ⊗ D^q, picked by σ and pushed forward along u_p ⊗ u_q, p, q ≥ 1) to an invertible cell of M.

## Verdict: CORRECT WITH FIXES

All three forms are sound in the reference model, and so is the cells version. But the text has a wrong reference (§3.5), a `conj` argument that is stated only for θ in one gap and leaves out part of the boundary of the naturality cell, a cells version that does not say which cell θ is, and a *Scope* line that does not say what a rule concludes when its mix premise is met by evidence. That last gap matters for decidability and for the *declared* clause. None of the fixes changes what is claimed.

## Findings

### (a) Invertible lax transformations; the §3.5 reference

**Holds; the reference is wrong.** Let θ : A ⊗ D¹ → M be a 1-cell of Fun^lax(A, M). If θ is invertible, it extends along D¹ → E¹ (completeness), and in A ⊗ E¹ every generator x ⊗ e is invertible by Lemma 2.1 (invertible factor, via Dᵐ ⊗ Eᵏ ≃ Dᵐ ⊗ Dᵏ⁻¹). So every component (x of dimension 0) and every naturality cell x ⊗ e (x of any dimension) is invertible. Conversely, Theorem 2.2′ says that a cell of Fun^lax(X, D) is invertible iff its adjunct inverts the cells x ⊗ top, so the condition is also sufficient. The same holds for the oplax hom, and for a slot in a middle gap (Lemma 2.1 is symmetric in the position of the invertible factor, as (INV-fac) is).

§3.5 is "Pseudo = L + marks" (Theorems 3.5.1, 3.5.2) and says nothing about this. The right references are §3.3 *Semantics* (Lemma 2.1, (INV-fac)) and Theorem 2.2′ (§3.3, restated in §3.4).

### (b) Two-out-of-three at a mixed (p+q)-cell; directions

**Holds, but the step as written is incomplete and is stated for one gap only.**

1. *Shape of the naturality cell.* Write n = p + q, and let θ be a lax transformation T ⇒ T′ between the curried maps (the slot is right of Q after currying). The naturality cell θ_c is the image of the top atom of Dⁿ ⊗ D¹ (the cylinder formula, Ara–Maltsiniotis Prop. B.1.6, which is the Leibniz formula of §2.5). Its source and target are pastings. One side contains T(c) and the other T′(c). In each, the n-cell is whiskered by the naturality cells θ_{s_k^± c} (k ≤ n − 2, of dimension k + 1) and composed in dimension n − 1 with the n-dimensional naturality cell θ_{s_{n−1}^∓ c} at a codimension-1 face. The text's "whiskered by invertible components on the faces of c" leaves out that (n − 1)-composite, and "components" should be "naturality cells θ_x at the boundary cells x of c". All of these cells are invertible by (a).
2. *The step.* Each side is invertible iff its T-cell is: 2-out-of-3 for the (n − 1)-composite with an invertible n-cell, then whisker reflection along invertible cells (whisker by the inverse). The second step needs the whiskering cells to be invertible, which is not true for an arbitrary pasting: x ∗₀ y with y invertible does not reflect invertibility of x unless y's boundary is invertible. Here it holds because the only whiskers are θ_{s_k c}, all invertible by (a). θ_c itself is invertible, so T(c) inv ⟺ T′(c) inv.
3. *Directions.* Which of T(c), T′(c) lies in the source depends on the parity of n and on lax versus oplax. The conclusion does not, because every cell pasted with T(c) or T′(c) is invertible and 2-out-of-3 and whisker reflection work on either side. The direction of θ (t ⇒ t′ or t′ ⇒ t) does not matter either.
4. *Gaps.* "The curried θ is an invertible transformation between the curried maps ⊗P ⊗ ⊗Q → L\(Z/R)" is true only when θ's slot sits at the end of the Q block (or, as an oplax cell, at the start of P). A slot inside L, R, P or Q, or between P and Q, does not curry to a cell of that hom. In the reference model every gap reduces to that case, and there is a shorter argument that needs no cylinder. θ inv at any gap means its full currying extends along D¹ → E¹. Transposing back, θ extends to X ⊗ E¹ ⊗ Y → Z, where X ⊗ E¹ ⊗ Y ≃ X ⊗ Y because the tensor preserves equivalences in each variable (the fact two-sided Lemma L already uses). The two endpoint inclusions are sections of the same equivalence, so they are homotopic, and t ≃ t′ in Map(⊗L ⊗ ⊗P ⊗ ⊗Q ⊗ ⊗R, Z) ≃ Map(⊗P ⊗ ⊗Q, M). `mix(P|Q)` picks out the image of the monomorphism Map(A[mixed⁻¹], M) → Map(A, M), a union of path components. So it is constant along paths. The cylinder argument stays useful for models where E¹ ≃ D⁰ is not available (the strict model with strict inverses), for θ at the end of Q.

### (c) intro(e): does MIX-intro use only invertibility of sq?

**Yes.** The soundness argument (two-sided Lemma L, `no-go-reexamined.md` §1.6 step 3, §4.5) starts from "α := sq(t; a, b) is invertible as a 2-cell of X\(Z/Y)" for every X, Y, a, b. It factors the transpose through σ₂ by completeness and uses nothing else about w. Inv evidence e in Γ, X, Y, a, b is sound in every model and under every interpretation of the generic entries (§3.7). So it gives exactly that premise. The explicit term w of (MIX-intro) is the special case e = inv(sq; s, s′, l, r; e_l, e_r), and e = ! is the case where the judgment already has sq inv. Two points the text should state:
- e is evidence for a cell at a time slot (X, ⟦D²⟧, Y ▸ Z), so it is read through its full currying, as the *Invertible cells* bullet says. That is the form §3.7's evidence and its soundness are stated for.
- intro(e) inherits (MIX-intro)'s owed citation (the inductive half of completeness of the Campion models). "Sound because evidence is sound" should say "relative to (MIX-intro)'s owed citation".

### (d) The cells version and the clause's warning

**Makes sense once θ is specified; it does not conflict with the warning.** Under the *cells* clause a k-cell α at a time slot carries the mark with its slot curried into the target, so α is a multimap with one more input in L or R. Then:
- `!` and intro(e) apply verbatim. sq(α; a, b) has the D² slot together with α's ⟦Dᵏ⟧ curried into the target, so e asks for invertibility in a hom that contains the slot. That is the right content: by Theorem 2.2′ it includes the mixed cells against the slot's top cell, which marked endpoints do not give.
- For conj, the phrase "an inv cell between such cells" is ambiguous. The natural reading is θ : α ⇛ α′ or α′ ⇛ α, a (k+1)-cell at the same slot between parallel k-cells. It is sound: θ ∘ (the collapse q_{k,1} : Dᵏ ⊗ D¹ → Dᵏ⁺¹) is a cell of the multimap hom of α read as a multimap, from α to α′. Its naturality cells are identities and θ, so it is invertible by Theorem 2.2′, and the base case applies. (Alternatively, an inv cell of that multimap hom with an extra D¹ slot is just the base case.)
- *No conflict with the warning.* conj transfers a mark that α already carries along an invertible cell *between cells*. Nothing derives α's mark from marks on its endpoints, and no form reads endpoints.

### (e) Decidability and the *declared* clause

**No break, given one clarification that the text leaves implicit.**
- *Checking* is decidable. sq(t; a, b) is built syntactically from t (probe-pair row, σ_□) with fresh X, Y, a, b. e is checked by §3.7. θ is type-checked with t as one endpoint, which fixes t′. m is checked by recursion. But "evidence adds no term" is false for intro(e) when e contains inv(…) data: it adds the terms inside e, which are type-checked as in §3.7. conj adds no term, and no form adds a term former.
- *Conclusions must be evidence.* If a rule whose mix premise is met by evidence could conclude the bare judgment (for example the *closure* clause concluding (t ∘ s) mix), then the judgment `mix` would be closed under intro(e) for arbitrary inv evidence. Deciding it would then mean searching for evidence, which is exactly the saturation that §3.7's theorem rules out for `inv` (no reduction for `mix` is given here, but the decidable reading should not depend on there being none). §3.7 avoids this with `can`, whose result is evidence. The mix layer needs the same: a closure form cut(m; s), and the rule that any other consumer (the (×-out) and marked-evaluation rows, C1′'s μ entry at a cut) records m in its own evidence or term. "No clause of the mark is changed" is true but does not say this.
- *Declared clause.* "A substitution must certify it" now allows certification by evidence m, as §3.7 allows for `inv` and §3.2 for `grpd_k` data ((S-sub)). Then a mark derived from the declared one, say by closure, survives substitution only as evidence (with `!` at the variable replaced by m), and that needs the cut(m; s) form above. Without the form, stability under substitution would fail for closure-derived marks. With it, the judgment's own substitution stability is unchanged (judgment-certified substitutions), and evidence-certified substitutions land in the evidence layer.

## Text fixes

Replace the whole sub-bullet *evidence at mix premises* (from "*evidence at mix premises* (2026-12-22, …" through "Agda: not yet encoded …") with:

```
  - *evidence at mix premises* (2026-12-22, argument level, independently checked, `notes/reviews/mix-evidence-2026-12-22.md`, fixes applied). Wherever a rule has a premise `t mix(P|Q)`, the premise may be met by evidence, the way §3.7 meets `inv` and `ps` premises. The evidence layer gains four forms, and each is checked structurally:
    ```
    m ::= !                       the judgment itself
        | intro(e)                (MIX-intro), with its premise met by inv evidence e (§3.7) for sq(t; a, b), read through its full currying, in Γ, X, Y, a, b with X, Y, a, b generic
        | conj(θ; e_θ; m)         t′ mix(P|Q) from m : t mix(P|Q), along a cell θ : t ⇒ t′ or t′ ⇒ t at a time slot in any gap, with e_θ inv evidence for θ
        | cut(m; s)               the *closure* clause applied to m: the cut of s into L, R, P or Q has the mark (with the enlarged block for a multi-input cut into P or Q)
    ```
    A rule whose mix premise is met by evidence concludes by evidence that records it (cut(m; s) for *closure*; the rows (×-out) and marked evaluation, and cuts into C1′'s entry, take m as part of their own evidence), never by the bare judgment. The judgment `t mix(P|Q)` and its clauses are unchanged. Under the *cells* clause the same forms apply one level up, to a k-cell α at a time slot read with its slot in the curried target: intro(e) with sq(α; a, b), and conj along θ : α ⇛ α′ or α′ ⇛ α, a (k+1)-cell at the same slot between parallel k-cells, with e_θ inv evidence. Neither reads α's endpoints, so the warning of the *cells* clause stands.

    *Soundness* (reference model).
    - *intro(e):* (MIX-intro)'s argument (two-sided Lemma L) uses its premise only as invertibility of sq(t; a, b), as a 2-cell of X\(Z/Y), at every X, Y, a, b. Inv evidence in the generic context gives exactly that (§3.7). Sound relative to (MIX-intro)'s owed citation.
    - *conj:* θ inv means its full currying extends along D¹ → E¹, so θ extends to X ⊗ E¹ ⊗ Y → Z in its slot. The tensor preserves equivalences, so X ⊗ E¹ ⊗ Y ≃ X ⊗ Y, and both endpoint inclusions are sections of that equivalence. Hence t ≃ t′ in Map(⊗L ⊗ ⊗P ⊗ ⊗Q ⊗ ⊗R, Z) ≃ Map(⊗P ⊗ ⊗Q, L\(Z/R)). `mix(P|Q)` holds on a union of path components (the image of maps out of the localization at the mixed cells), so t′ has it iff t does. When θ's slot is at the end of Q (a lax transformation between the curried maps; the start of P is the oplax mirror), there is also a direct argument, valid wherever Lemma 2.1 holds. An invertible lax transformation has invertible components and naturality cells at every level (Lemma 2.1, §3.3; conversely Theorem 2.2′). At a mixed n-cell c, n = p + q, the naturality cell θ_c (the cylinder formula, §2.5) has on one side t(c) and on the other t′(c). Each side's n-cell is whiskered only by naturality cells θ_x at boundary cells x of c and composed in dimension n − 1 with the naturality cell at a codimension-1 face, all invertible. By 2-out-of-3 and whisker reflection along invertible cells, t′(c) is invertible iff t(c) is. Which side carries which depends on the parity of n and on the direction of θ, but the conclusion does not.
    - *cells:* θ ∘ q_{k,1} (q_{k,1} : Dᵏ ⊗ D¹ → Dᵏ⁺¹ the collapse) is a cell from α to α′ of the multimap hom of α read as a multimap, with naturality cells identities and θ, so it is inv by Theorem 2.2′ and the base case applies.
    - *Scope:* checking is decidable. sq(t; a, b) is built from t, θ is type-checked with t or α as an endpoint, and e, e_θ, m are checked recursively by §3.7 and this layer. conj and cut add no term; intro(e) adds only the terms inside e, type-checked as in §3.7. No term former is added. A substitution may certify a declared gap mark by evidence ((S-sub), §3.9). Marks derived from it then survive the substitution as evidence, through cut. Substitutions certified by the judgment keep the judgment's substitution stability.

    Agda: not yet encoded (`Binder/GapMark` has the declared and closure clauses only).
```

Smaller fixes if the sub-bullet is not replaced whole:
1. "An invertible lax cell has invertible components and naturality cells (§3.5)" → "An invertible lax cell has invertible components and naturality cells at every level (Lemma 2.1, §3.3; conversely Theorem 2.2′)".
2. "evidence adds no term" → "conj adds no term; intro(e) adds only the terms inside e, type-checked as in §3.7; no term former is added".
3. "for a cell at a time slot together with an inv cell between such cells" → "for a k-cell α at a time slot, with conj along an inv (k+1)-cell θ : α ⇛ α′ or α′ ⇛ α at the same slot".
4. Add the cut(m; s) form and the sentence that rules with evidence-met mix premises conclude by evidence.
5. *intro(e)* soundness: add "relative to (MIX-intro)'s owed citation".
