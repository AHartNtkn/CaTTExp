# Decidability of checking, for the kernel as it now stands

*2026-12-23, thread "Check kernel derivations and decidability", at the coordinator's request. Argument level, unchecked. Read against `spec/kernel-summary.md` as of main after PR 2993, `one-pasting-rule.md` §§1, 4, `rules-from-wanted-results.md` §§4.2, 6–6.3, and `descent-and-what-it-gives.md` §1. The old argument (spec ch. 1 §1.5, the certified checker `CaTTExp.CheckWith` with `Completeness`, and the binder kernel `CaTTExp.Binder.CheckWith`) covers CaTT with operation symbols and INIT's binder. It does not cover the rules changed on 2026-12-23. Ledger S110.*

## 0. Verdict, for the sheet as merged (after PRs 3626, 3632 and 3634)

*Updated 2026-12-23 late. The sections on forms that have left the sheet are removed: §4.1 (BREP), §4.2 (first draft), §4.7 (nat_u(h)) and §6 (DESC-po, DESC-lax). They are in the history of this file.*

**Checking is decidable and types are unique, for every rule of the sheet.** Each repair below is of one kind: something the rule says the checker "knows" has to be displayed in the term. The type of a morphism is no longer computed by a program on terms. It is a fixed formula with recursion on the length of Δ (§4.8).

| Rule (sheet) | Types unique | Premises decidable from what is displayed | Where |
|---|---|---|---|
| Coherence over globular and planar pasting contexts, contraction, (coh′), (coh-β) | yes | yes, with the set of contracted cells displayed | §2, P1, P13 |
| (eqv), in every gap | yes | yes | §3 |
| Signatures: one table of places (first ends in a carrier, last starts from Y or Y.N with fixed objects beside it), carriers over an object | yes | yes, from the types of the written entries alone, with a source that is a tensor read after the universal multimap (A-1) | §4.10, P7 |
| (form), (lift), (unit) by contraction, (unit-β) | yes | yes: C is displayed, and [τ] is substituted for the generic h. No condition on C | §4.9 |
| (nat), (nat-β) by contraction | yes | yes: C is displayed, its sources are scanned for B, τ and h, and its target is checked against the grammar F (polarity) | §4.8 |
| (arrow), and A\C and C/A on a list | yes, with ∂ᵢ written in [p, q, r] and c[i] (A-2) | yes: s, t, the gap and A are read from the types of p and r, and SC checks ∂ᵢ once | §4.10 |
| (prod), (img), (fill) (since S137; formerly (cells), (cubes)); (tensor) and (shape) are derived | yes | yes: fixed arities, every premise term by a fixed formula | §5.1, §4.5 |
| Fib(X) with ℓ cocartesian, maps of fibrations | yes | yes: Inv(χ(ℓ)) is a fixed formula, L and R pass the table, `move` is a fixed term | §4.10, P11 |
| (effective) at ≡ and →, with P(h) | yes | yes: the glued object is a fixed term, and only the maps of the ends are in the type | §4.6 |
| Opaque definitions | yes | yes | §4.4 |

## 1. What has to be shown

The kernel's claim (spec ch. 0 §0.6, sheet §1) is that every judgment is decidable, and that terms carry their premises ("displayed boundaries"), so that types are unique. For a rule set of CaTT's form this follows from four properties of each rule.

1. **Syntax-directed.** The head of a term names one rule. Its conclusion type is a function of the displayed arguments.
2. **Premises are of three kinds:**
   - (a) typing judgments on displayed sub-expressions, strictly smaller, or on expressions computed from them by a fixed total program;
   - (b) syntactic equalities of expressions after substitution;
   - (c) decidable side conditions that read only displayed data.
3. **No existential premise.** No premise asks that *some* term, factorisation, order or witness exists unless it is displayed.
4. **The programs terminate.** Substitution, contraction, the value ⟦–⟧ of a coherence, and the program of sheet §10, which computes the types of model morphisms and of cells of cones.

Given these, a checker recurses on the term. It returns the unique type or fails, and completeness holds because each rule has exactly one way to apply. This is the structure of `CaTTExp.CheckWith`, and of its binder version. Equality is syntactic identity after substitution, so (b) is decidable once substitution terminates. Substitution is structural.

What follows checks 1–4 rule by rule.

## 2. Coherence over planar pasting contexts

The term is coh_{Δ,A;Θ,A₀,ρ}[σ], with the list of contracted entries of Δ displayed. Its type is A[σ]. Recall the rule: Δ contracts to Γ₀ by κ, (Θ, A₀) is a pattern, Γ₀ ⊢ ρ : Θ, A[κ] = A₀[ρ], and Γ ⊢ σ : Δ (sheet §4; `rules-from-wanted-results.md` §4.2), with SC replaced by the planar condition of `one-pasting-rule.md` §1.

- *Contraction of Δ.* This is decidable and deterministic. Each listed entry c : u ≡ y (or y ≡ u) must have y a variable that u does not mention. Remove y and c, put u for y and refl_u for c. Then check that the result Γ₀ is a well-formed context **in the order it inherits**. That check is needed: u may mention a variable declared after y, so an entry between them would refer forward. This is the ordering problem raised on 2026-12-23 ("a valid idempotent mgu can keep a later variable and leave an earlier declaration referring forward to it"). Checking Γ₀ ⊢ settles it. Reordering is not allowed, so no search is needed.
- *A[κ] = A₀[ρ], Γ₀ ⊢ ρ : Θ, Γ ⊢ σ : Δ.* These are of kinds (a) and (b).
- **P1. The pattern's own contraction is not displayed.** "(Θ, A₀) is a pattern if Θ contracts along *all* its cells of type ≡ to a pasting context Θ₀". No list is given for Θ. Each ≡ entry can be contracted at either end, when both ends are variables, and in different orders. The result Θ₀ can differ in which variable survives and in its order, so "Θ₀ ⊢ps", which reads the order of the list, can hold for one choice and fail for another. Example: Θ = (x, z, f : x → z, y, c : y ≡ x). Removing y (putting x for it) leaves x, z, f, a pasting context. Removing x (putting y for it) leaves z, f : y → z, y, where f refers forward to y, so it is not a context in that order. So the choice decides acceptance.
  - *As stated* this is a finite search: at most 2^m · m! choices for m entries of type ≡. So it is decidable, but the checker finds something, and two choices can give different values ⟦–⟧ in 𝔉(Θ₀) up to renaming.
  - *Repair:* display the contraction of Θ as for Δ, a list with an orientation for each entry. This is in line with "displayed boundaries" and costs nothing, since patterns are written by the elaborator. The sheet and chapter 3 now say so.
  - *No canonical choice works* (C1 of the check, run in Rocq). In Θ = (x, z, y, f : x → y, z′, g : y → z′, c : z ≡ z′), with type x → z, removing the later z′ leaves (x, z, y, f, g : y → z), a context but not a pasting context, while removing the earlier z leaves (x, y, f, z′, g : y → z′), which is accepted. So "always remove the later variable" is not a repair.
  - *The display chooses nothing that matters* (Proposition 1 of the check). Two lists that both give pasting contexts give the same context and the same κ up to renaming, since each κ is a most general solution of the same equations and a pasting context is determined, with its order, by its entries. So types stay unique, and two terms that differ only in the list are joined by one coherence.
- *The planar SC* (`one-pasting-rule.md` §1). It is decidable:
  - read the tree off the context, as CaTT reads a pasting context off a list;
  - form the input word;
  - test that the shapes stand together, a linear scan;
  - compute ⟦s⟧, ⟦t⟧ and ∂^±τ_T in the Gray tensor of the shapes, which after currying (Proposition 1, step 1 there) is chapter 2's 𝔉 of ΣΘ₁ ∨ … ∨ ΣΘ_m. **With one addition (C3 of the check):** inside s and t, a nested coherence over its own tree T′ keeps every vertex of T′, a vertex without cells getting the point as its shape, in the gap given by the substitution. A vertex of T′ without cells can be filled by one of T with cells, so composing it away first loses a factor of the value. Alternatively, compute values in the tensor vertex by vertex and use chapter 2 only for the final comparison. Both are total;
  - compare.

  Chapter 2's test is decidable and Agda-checked (`Gray/Support.agda`, `Gray/Typing.agda`). Its fast form is open (ledger S77(t)), which is a cost question. Var(s) = Var(T) is a scan.
- *Values of nested coherences.* A pattern's types are built from variables and coherences over patterns. ⟦coh⟧ is its type's ⟦s⟧, or the total cell in the operation case. This is a recursion on displayed sub-terms, so it is well-founded.
- *Composite as a coherence.* f ∘ ⟪L, g, R⟫ is the operation case over a two-vertex tree. Its type is (L, X⃗, R ▸ Z), read off the displayed tree. So the planar substitution former and (SLOT-coh) of sheet §5 become instances, and nothing else needs checking.
- *(coh-β).* It has the same premises and γ : Γ₀. Its type, coh[κ][γ] ≡ coh_{Θ,A₀}[ρ][γ], is determined.
- *The unit case.* "⊤ may not be the target of an entry of T" and "a term into ⊤ in a pattern has only ⊤ among its inputs" are syntactic, provided ⊤ is one fixed closed expression. An object that is merely equivalent to ⊤ is not deleted, which is right: the test stays syntactic.

## 3. (eqv)

eqv(t; s, s′; l, r) : a ≡ b and eqv°(…) : |eqv(…)| ≡ t. The types are determined.

- t, s, s′, l, r are displayed, and their types are checked (kind (a)).
- The types of l and r must be **syntactically** s ; t ≡ 1_b and t ; s′ ≡ 1_a (kind (b)). For that, s ; t and 1_b must be fixed terms. With one coherence rule they are: the operation case over the tree of (s, t) in the gap g that t's type displays, and the identity as the operation case of the one-object tree. With `one-pasting-rule.md` adopted, (eqv) holds in every gap, and the gap is read off t : a →_g b.
- a, b are objects, arrows or parallel multimaps: a syntactic case split on the type of t.
- |c| is a fixed coherence (sheet §4).

Nothing to flag.

## 4. Universal objects

*§§4.1 and 4.2 (the binder form and the first draft) are removed. Both forms have left the sheet.*

### 4.3 The first-or-last rule, final form (`reviews/sheet-section-6-draft-check-2026-12-23.md` §4)

*2026-12-23, at the coordinator's request. This replaces §4.1 and §4.2: the binder is leaving the spec. Verdict: **decidable, types unique, with one display (P7) and one direction mark (P8).***

- *Covariant expressions.* F ::= K | X | ⊤ | a limit of F's | A\F | F/A | A\ᵐF | μΣ′. This is a grammar test. The condition on μΣ′ (first, X in its sources only) is the same test applied to Σ′, recursively on its size, plus a free-variable scan.
- *`lim`* is the same grammar without μΣ′. *First* asks that every target is `lim`. It is a scan.
- *Linear* is a grammar: X, S ⊗ K, K ⊗ S, K × S, N ×_P S, |S|, |S|_k, with S linear and K over Γ. *Last* asks that in every entry exactly one source is linear and the others are over Γ. That is a count plus a free-variable test.
  - **P7** (*withdrawn, S126, PR 3679*). It asked for the fibration datum of N → P to be displayed in a source N ×_P S. The primitive source is now the lax pullback N ↓ X or X ↓ N along any map, a fixed last structure, so nothing is displayed. A source N ×_P X is the derived rule (ext) of sheet §11, whose term takes the fibration as an argument, as any derived term does.
  - "S lies over P by an earlier entry" names the entry. It is a lookup.
- *Both first and last.* A signature can be both, and then (lift) has two possible types. **P8.** So the term displays the direction, μΣ or ∀Σ, as the draft's notation already does. With it the type of [σ] is determined.
- *The morphism type.* T(h) follows the grammar of T: h_X, 1, composition at a cotensor, [–] at μΣ′, and Λ of the cone at a limit. The cell h_u is h_d at an entry, an identity over Γ, the pasting of its arguments at a composite or coherence (one coherence instance, which the program writes after naming the ends), and **nat_u(h) in every other case**. So no term body is read, and an opaque definition is no obstacle: this is the (nat) form of C2. The program is a function by recursion on (position of the entry, size of its target), where "[–] at μΣ′" recurses into a smaller signature. Its output is one expression, so types are unique.
- *(form), (lift), (unit).* U_Σ and υ are determined by Σ and the direction. [σ] is determined by σ and the direction. (unit) is one fixed type. "A conclusion that is a structure or morphism stands for one operation symbol for each carrier and entry": the components are indexed by the entries of Σ, so the family of symbols is read off Σ.
- *(nat), (nat-β).* Σ is any signature, c is typed over Γ, Σ, and h is a morphism, whose type is the program's output. The conclusion's type is determined by c and h. (nat-β) has a fixed type. Nothing is found.
- *Base structure of a first Σ.* It is displayed with its morphism !. When no object over Γ occurs in a target it is ⊤, and nothing is displayed. That test is a scan.
- *The one thing to check* (§4 of the draft check): that "the pasting of the cells of its arguments" is one instance of the coherence rule after the ends are named. It is a fixed construction from the coherence's type, so it is computed. Its exact form is with "Prove SUB's binder laws".

### 4.4 Abbreviations in signatures and cones

These are not rules, but they are read by the checker when it checks a signature, so they must be decidable too.

- **P4. Relative `grpd_k`.** The sheet says "a map has a relative datum if it is the structure map of a sort that carries it, is invertible, has a `grpd_k` source, or is a composite of such maps". Read as a test on a given map, this is not decidable:
  - "is invertible" asks for an element of Inv that is not displayed;
  - "is a composite of such maps" asks for a factorisation. Equality is syntactic, so only a literal composite term could be recognised, and a map ≡ to a composite would be refused without warning.

  *Repair:* the relative datum is displayed, as an entry (s, ε) of the signature, as the sheet already does for `grpd_k` on a sort. The four cases become ways to *construct* that entry, which are derived lemmas, not tests.
- **P5. Inverse entries of form (iii).** "One inverse s with one cell, when t is already known to be monic". "Known" has to mean that an element of Inv(t's diagonal) is displayed, or that t is syntactically one of the maps with a fixed proof of monicity (d_C, per the cited Proposition 3). *Repair:* say which. The `grpd_k` datum's d_C is the only current use, and its monicity is a fixed derived term, so the second reading suffices today. **Resolved 2026-12-23:** the form is no longer a rule. d_C and δ_n have retractions, so one section with one cell is a property, and nothing has to be displayed (chapter 3, "How to say in a signature that a cell or map t is invertible").
- *"X and μΔ carry an object datum m only when X is unbased or its base carries m".* This is a check against the displayed data of the base, so it is decidable once P4 is repaired.

### 4.5 Today's changes to the spec (2026-12-23, evening)

*At the coordinator's request. Read against `spec/kernel-summary.md` on main after PR 3285, `cells-of-structures.md` §5 (third version), `fibrations-by-lifts.md` and `descent-comparison-form.md`. **Verdict: every change stays decidable with unique types.** Four places ask the checker to compare a type that is not literally the one it can compute. Each is repaired by writing a fixed formula into the rule (P9–P12). None needs a search.*

| Change | Checkable by comparing displayed types? | Flag |
|---|---|---|
| (lift), (unit) for arrows into a limit | yes for the premise m, once the move is said to be h_u. **No, as written, for the conclusion [κ, m] ; υ_r ≡ m and for (unit)** | **P9** |
| Cell entries at another source or in another gap, read as operations S(X) → [⟦Dʲ⟧, T] | yes, if the signature is written in that form. The test "source X, gap after X" is a scan | **P10** (wording) |
| `grpd_k` datum on carriers; linear sources X and N ×_P X only | yes. The datum's entries are compared literally with Inv(ev_k) at the displayed k, or with its vertical form over B. X.N is a lax pullback N ↓ X or X ↓ N along any map, a fixed last structure, so nothing is displayed (S126) | — |
| (prod) | yes. One symbol for each n, with n displayed. Its map is the lift of the projections, which use the inverse from (prod) at n = 0, so the type of the symbol at n names that earlier term. That is allowed, as for opaque definitions | — |
| New Fib(X) with ℓ, c, Inv(P) | yes for Fib(X) itself, given that "the cell from c" in P is a fixed formula. **No, as written, for a map of fibrations stated by c_h** | **P11** |
| Descent as (universal) and (effective) | yes, once the three "canonical" maps are written as terms in the symbols' types | **P12** |
| Descent as one rule, (effective) at ≡ and → with the pullback (later the same day) | yes, with no repair: the glued object is a fixed term, and of P12 only the ends remain | §4.6 |

**P9. Arrows into a limit.** The premise m : ∂(κ, r) is A_T[ρ] with the faces at f and f′ "moved along υ|Δ₀ ≡ p ; υ₀".
- *What the move is.* f ; υ_r has the type f ; u[υ|Δ₀] → f ; v[υ|Δ₀]. The interchange cell κ ; u has the ends f ; p ; u[υ₀]. So the move is not along υ|Δ₀ ≡ p ; υ₀ itself, but along the cell it induces at the term u, namely h_u : u[υ|Δ₀] ≡ p ; u[υ₀] for the morphism with h_X := 1_U and the components of υ|Δ₀ ≡ p ; υ₀, with a unit coherence. That is the type program of sheet §6 ("h_u ... in every other case nat_u(h)"). It terminates, so the type of m is a function of the displayed data. **Repair:** say this in the rule.
- *The conclusions.* [κ, m] ; υ_r is a whiskering, so its type is the operation-case type with the faces [κ, m] ; p ; … and u[υ|Δ₀], and not ∂(κ, r). So "[κ, m] ; υ_r ≡ m" is ill-typed as an expression. In the same way λ ; υ_r in (unit) is not of type ∂(λ ; p, r). **Repair:** write mv([κ, m] ; υ_r; …) ≡ m and [λ ; p, mv(λ ; υ_r; …)] ≡ λ. The move goes along the cell [κ, m] ; p ≡ κ (resp. none) and the same h_u cells, and is a fixed term. `cells-of-structures.md` §5.1 already says "moved along the first one" for the conclusion, but the sheet does not.
- The side conditions are scans: r is the last entry, its source is X, the shapes of κ and r stand together (the gap of a shape input is part of the type), there is no `grpd_k` datum on the carrier, and W is a list only for a cone whose linear sources are X.

**P10. Other sources.** The sheet says that a cell entry r with another source "is an operation S(X) → [⟦Dʲ⟧, T] with its ends given by entries of type ≡". The two signatures have different limits, and the checker does not convert one into the other. **Repair (wording):** such an entry is written in the operation form, or the clause for arrows does not apply to it. Arrows into its limit are then given by (lift) for maps at (W, ⟦D¹⟧). Both readings are decidable. The first one is what the text means.

**P11. Maps of fibrations in the new form.**
- *Fib(X) itself.* L and Q are last structures whose linear sources are W, and P is the lift of σ with σ_a := (π_t ◃ ℓ) ; π_v. This has the type π_t ; pr → π_e literally. σ_k := |π_t ◃ o|⁻¹ ; (π_v ▹ p) has its type literally too. σ_r, "the cell from c", is a coherence, then π_t ◃ c, then a coherence. **It has to be written as that formula,** so that j : Inv(P) has one type. With it, Fib(X) is a context of typing judgments.
- *c_h, as stated, is not literal.* "The cell that j′ gives from the point (ℓ ▹ h, k, r) of Q′" has two problems.
  - It applies the inverse of P′ that the Inv datum provides, and then projects. The components t and e of that point of L′ are only ≡ to T h and α ; h, through the cell |c_{j′}⁻¹| ; P′ ≡ 1 and the lift cells of P′. So c_h has the type T h ; α′ → α ; h only after a move along three cells.
  - The point itself needs a move, since T h ; pr′ ≡ pr ; h holds only by a lift cell.

  **Repair: use the lift form,** which `fibrations-by-lifts.md` §1 already calls "the one to encode": ℓ ▹ h is a lift of φ := |pr ◃ s| ; (uni ▹ b), with its own displayed Inv(P_h). Every type in it is literal (ℓ ▹ h : pr ; h → α ; h, g := pr ; h, f := cod ; b), and no inverse is applied.
- *(Superseded by S126: the primitive source is a lax pullback with no data, and N ×_P X is derived by (ext).)* *Sources N ×_P X* display a Fib datum, which now includes j. The data of A → ⊤ and of D → ℕ ("every map to a groupoid is a fibration") are fixed library terms in the new form. **They have to be written once in that form;** the old (α, o, a, t, i) terms no longer typecheck. The checker searches for nothing.

**P12. Descent.** The arities are fixed. Fib^v(S) is a displayed telescope, and L_≡(h), L_→(h) and the map to S are fixed μ-terms. The vertical arrows of E₀ are [⟦D¹⟧, E₀] ×_{[⟦D¹⟧, A]} A, and "Inv of the square of m" is the `mix` label. But the types of the two symbols mention three maps that the sheet calls canonical:
1. L_T(t) → E in (universal);
2. E_B → ι_B*L_T(h) and the other ends in (effective);
3. the vertical comparison tr_c ⇒ h in (effective) at →.

For a symbol, A_h must be a definite expression, and the checker substitutes into it. **Repair:** write each one as a term. One part of map 1 is not a coherence. The structure on E for rec needs, at the Inv entry of L_→, that the naturality squares of λ := ⟨s, ĉ⟩ ◃ ℓ at vertical arrows are invertible. Their inverses come from j, by applying the inverse of P at a point. So they are a fixed but long formula, with the moves of P11. This is construction, not search. It should be written once in the spec or in a library file that the spec names.

*What does not change.* (DESC) and (DESC-maps) are now defined terms (sheet §11), and the checker never sees them as rules. "Fib(X) is a property" is a theorem, so the checker never compares two fibration data. v and T are displayed indices of the symbols.

## 4.6 Descent as one rule (sheet §7 after PR 3387)

> **Read 2026-12-23, right** (`reviews/decidability-one-descent-rule-reading-2026-12-23.md`). It relies on P11 and P13 for the terms inside Fib(S).

*2026-12-23, at the coordinator's request. Read against the sheet's §7 "Descent: one rule", `descent-is-effectivity.md` §§5, 7, `descent-one-rule.md` §2 and its check `reviews/descent-one-rule-s2-check-2026-12-23.md` (right, not circular). **Verdict: decidable with unique types, and simpler than P12.** No new repair.*

The symbol (effective) has the displayed index T ∈ {≡, →} and no sign. Its arity is the row T of the sheet's table: at ≡ the span j, k with F_B, F_C and h with Inv(h); at → the object A, F₀, F₁ : Fib(A) and any h : E₀ → E₁ over A. Every entry is an ordinary type: a Fib telescope, a map over A, an element of Inv.

- **The glued object is a fixed term.** At ≡, G_≡(h) is the pseudo pushout E_B ⊔_{j*E_B} E_C, a μ-term of §6. At →, G_→(h) is the μ-term of the pushout of the ∀-term (A ⊗ I) ×_A E₀ along E₀ → E₁, glued at the end 1. The projection q : A ⊗ I → A is rec of the tensor at the multimap (A, I ▸ A) given by the identity arrow of 1_A at the shape input (sheet §5, *Gaps*). So it is a term, and nothing is searched.
- **What P12 asked for, now.** P12 listed three maps that the types mentioned.
  1. *L_T(t) → E in (universal).* **Gone.** (universal) is derived (sheet §11), so the checker sees it only as a defined term.
  2. *The ends E_B → ι_B*G_T(h) and the others.* **Stay**, as the definite terms ⟨m₀, p₀, β₀⟩ and ⟨i₁, p₁, β₁⟩ that the sheet writes. m₀ is now the leg of the pullback piece at the end 0. It is a lift into the ∀-term followed by a leg of the μ-term, which is shorter than before. The two terms and their cells β₀, β₁ are written out in `reviews/decidability-one-descent-rule-reading-2026-12-23.md` *(corrected there: this said "a projection of a ∀-term")*.
  3. *The clause "the arrows e → h(e) are lifts", Inv(P_m).* **Goes with the clause.** `descent-one-rule.md` §2 derives it from the other two clauses, and that derivation has been read. The comparison h ≅ t it gives is a derived term. Its parts are the map out of G_→(h) by [–] of the pushout, the lifts Λ of the fibration structure on G_→(h), and v⁻¹ := β⁻¹(1), where β⁻¹ is again a map out of the pushout. This is construction, not search.
- **No labels, no vertical arrows.** The rule no longer mentions the object of vertical arrows [⟦D¹⟧, E₀] ×_{[⟦D¹⟧, A]} A, the `mix` label on the square of m, or N_F(sq). Those were P12's only non-literal parts. The rule now has no entry that the checker reads through a label.
- **Unique types.** The type is a fibration telescope on G_T(h) → S followed by two Inv entries, each a definite expression in the arity. Two instances with the same arguments have the same type syntactically, so uniqueness is the uniqueness for operation symbols (§4).
- **The derived forms.** (effective⁻), (DESC), (DESC-maps) and Proposition B are defined terms of §11. The checker never meets them as rules, and their types are those of their definitions.

*What this changes in the tables.* §0 and §8: P12 is superseded by this section, with map 1 gone, map 3 gone with the clause, and map 2 as the sheet writes it. P13 is unchanged.

## 4.7 (removed)

*A check of h_u := nat_u(h) over the prefix stood here. That form was withdrawn as circular, and the section is superseded by §4.8 and removed. It is in the history of PR 3430.*

## 4.8 Morphisms by contraction (`morphisms-by-contraction.md`), in place of §4.7

*2026-12-23, at the coordinator's request. §4.7 checked h_u := nat_u(h). That version is withdrawn as circular (`morphisms-by-contraction.md` §1), so §4.7 no longer matters. The new proposal states (nat) in the form of the coherence rule: a cell given at 1_σ gives one at every h : σ → τ. Read against that note §§2–3 (unread) and the sheet on main. Argument level.*

**Verdict: decidable, with unique types and no program for the type of a morphism, under three conditions on the text (N1–N3). All three are on the sheet since PR 3515: C is displayed, S(1) is the literal substitution, and the polarity rule is the grammar F with carriers only in sources of first entries and targets of last ones, never in a base (checked against every former in `reviews/polarity-of-formers-2026-12-23.md`).** Fib(X)'s Q types, and so does every type that used the program. Only structures in multimaps still use it, as the note says (§6 there).

**The rule as the checker sees it.** The rule gives the term nat_{Δ,σ,C}(p; τ, h). From Δ and σ the checker forms the context Δ^σ = (B, τ : Δ[B], h : σ → τ). It then checks four things:
1. C is a well-formed type over Γ, Δ^σ;
2. no source of C mentions B, τ or h (a free-variable scan);
3. the target of C is covariant in B (a scan of the grammar);
4. p : C[σ, 1_σ], by substituting and comparing syntactically.
The conclusion's type is C[τ, h]. (nat-β) is nat_{Δ,σ,C}(p; σ, 1_σ) ≡ p, with the same data.

**Termination.** Δ^σ and 1_σ are defined together by recursion on the length of Δ.
- The type of h_e is (S⃗(1) ; σ_e)⟨h⟩ ≡ S⃗(h) ; τ_e. It is an instance of the rule at the prefix Δ_{<e}, with h|<e and with C_e a fixed formula in the entry: (S⃗(A) ▸ T(B)) at an operation, and S⃗(h) ; u[τ] → S⃗(h) ; v[τ] (or ≡) at a cell.
- S(h) := 1_{S(A)}⟨h⟩ is also an instance at a prefix, with h_X at a carrier.
- 1_σ at e is (nat-β) at Δ_{<e}.
So every call is at a strictly shorter signature. There is no recursion on u, v, S or T, and no case split on the form of a term. **The program of §4.7 and of the sheet's h_u clause is gone, and with it mv, the recursion for T(h) and the recursion for the unit cell.**

**Uniqueness of types.** Given the displayed (Δ, σ, C), the type is C[τ, h], a function of the term. Three conditions make this literal:
- **N1. C is displayed in the term,** as coh displays its type and (ind) its motive. From p's type C[σ, 1_σ] alone the checker cannot recover C. It cannot tell which occurrences of A and σ are to become B and τ. So the term has to carry C. In the morphism's own entries C is the fixed C_e above, so nothing is written there.
- **N2. "S⃗(1)" means the literal substitution S⃗(h)[1_σ] = 1_{S(A)}⟨1_σ⟩, not the identity.** Only then is S⃗(1) ; σ_r of type C_r[σ, 1_σ] on the nose. At a carrier S(h) is h_X, so S(1) is 1_A, and the two readings agree there. Elsewhere 1⟨1_σ⟩ is ≡ to 1 only by (nat-β). The premise has to use the substituted term.
- **N3. The covariance test in condition 3 is stated syntactically,** including whether the target T may mention τ (earlier entries, as in based or fibred targets) or h. The note's model argument (C is a functor on the coslice σ/Str_Δ) covers a target built covariantly from B and τ. The checker needs the grammar: B occurs only positively, as in sheet §6's covariant expressions, with parameters over Γ, Δ^σ. If T may not mention τ or h, say so. Either way the test is a scan.

*Prefixes.* An instance at Δ_{<e} weakened to Δ, and the same instance taken at Δ, are two terms with the same type. They are joined by determination (§3.2 there), which is one instance of the rule at the type t ≡ t′. So no restriction lemma is owed. This is the difference from §4.7, where the same question needed an extra lemma. The text should still say that h_e uses the rule at Δ_{<e}, as the note does ("the rule for the entries before e").

**Fib(X)'s Q.** Q := ∀(W; t, e, a, k, r : p ▹ a ≡ k · (t ◃ uni)) is a cone, with every source the carrier and every target over Γ.
- At t, e and k, C is (A ▸ T E), (A ▸ E) or a cell type over Γ with source A. C does not mention B at all, so condition 3 holds trivially.
- At r it is h_X ; (p ▹ τ_a) ≡ h_X ; (τ_k · (τ_t ◃ uni)), with source A and target X. The premise 1_A ; σ_r has type C_r[σ, 1_σ] literally, by N2 at a carrier.
- No end is moved, and the dimension-2 ends that blocked stage 2b need nothing.
- P : L → Q is still a lift [σ], and its type is unchanged.

**The other types that used the program.**

| Type | Now |
|---|---|
| Morphisms of structures (sheet §6) | the fixed formula above, recursion on length |
| (nat), (nat-β) at maps and cells | instances, by the note's §3.1, with C displayed |
| Arrows into a limit: the faces of ∂(κ, r) | f ; υ_r⟨p⟩ and f′ ; υ_r⟨p⟩ for the forgetful morphism p (note §3.4). These are definite terms, which settles P9's move h_u |
| Maps of fibrations (P11, lift form) | unchanged: ℓ ▹ h is a lift, with its own Inv(P_h). It never used h_u |
| Descent's ends ⟨m₀, p₀, β₀⟩ | unchanged: no morphism type in them |
| Opaque definitions, §4.5 transports ϑ | not needed (note §3.3). The type no longer reads u, so unfolding commutes literally |
| **Structures in multimaps** | **still the old move** at composites (note §6). Until it is replaced or derived by currying, the checker keeps the pasting clause there, and in dimension 2 it has the defect found in stage 2b. Owner: "Make the kernel uniform in CaTT style" |

**What the checker compares.** As in §4: the computed type, now C[τ, h] or a fixed C_e, syntactically. Determination, nat_d(h) ≡ h_d and the old pasting are derived cells. The checker never needs them.

## 4.9 (unit) by contraction (`morphisms-by-contraction.md` §8 "(unit) by contraction", ledger S117)

*2026-12-23, at the request of "Make the kernel uniform in CaTT style". Argument level.*

**Verdict: decidable, with unique types and no condition on C.** The checker forms the generic morphism h between υ and τ by the sheet's §6 type, which recurses on the length of Δ. It substitutes [τ] for h in the displayed C, and compares the result with p's type syntactically. Two points of text:
- **U-1.** [τ] has to be literally a morphism in the sheet's sense: (lift)'s cells at e have the type (S⃗(1) ; υ_e)⟨[τ]⟩ ≡ S⃗([τ]) ; τ_e, with ⟨–⟩ the rule (nat). The sheet's (lift) says "[σ] : υ → σ", so this holds once the morphism type is the one above. Otherwise C[[τ]] would not be a substitution instance.
- **U-2.** In a based first Δ the generic h is a morphism *over t*, with its cell to !. Without t, morphisms υ → τ do not form a contractible space, and the rule is false (sheet §6's example (X, z, p : X → A)). The sheet says "morphisms are over t", and the rule should cite it.

*No variance condition.* τ is fixed, and there is no generic object, only the generic morphism h. So C is a family over the space of morphisms, which is contractible. p⟦h⟧ is transport along a cell of type ≡, as in (coh′), and every type former respects that. This is why "any C" is harmless here and not in (nat), where B is generic.

*Unique types.* C is displayed, and the type is C[h] at the given h. (unit-β) is p⟦[τ]⟧ ≡ p with the same data.

## 4.10 The sheet after PRs 3626, 3632 and 3634 (one table of places, (arrow), Fib(X) by a cocartesian arrow)

*2026-12-23 night, at the coordinator's request. Argument level.*

**Verdict.** Checking stays decidable and types stay unique under all three changes, with two displays added, A-1 and A-2. Both are now on the sheet. A-3 is wording only.

### The table of places (S122)

The table is decided by looking at the types of the entries, and only at them. For each entry the checker does the following:
1. It reads the shape (S₁, …, Sₙ ▸ T) from the entry's type. For a cell r : u → v or u ≡ v, it reads the shape from the type of u, which is unique.
2. **First entry:** T is literally a carrier of Δ.
3. **Last entry:** exactly one Sᵢ is a carrier Y of Δ, or the extension Y.N.
   - Y.N is N ↓ Y or Y ↓ N, with the map n : N → P over Γ and the entry q : Y → P named. It is a fixed last structure, so no data is displayed and nothing is searched (S126, PR 3679). A source N ×_P Y is the derived rule (ext) of sheet §11, which the checker sees only expanded.
   - Every other Sⱼ is fixed. "Fixed" means that no carrier of Δ occurs free in it, and no carrier of a signature that encloses Δ.
4. **Open places:** each holds an F of the grammar. For μΔ′ and ∀Δ′ the same test runs again on Δ′, with the outer carriers allowed only in Δ′'s open places. This is recursion on the size of the expression.
5. **Generated entries:** the entries p and o_d of a carrier "over B" are not written by the user. They come from the notation `d : S⃗ → X over w`. The checker generates them, with o_r as a fixed formula ("moved along the cells o" is a recursion on u). The table applies to what is written. So "p and o are the only parts that end in an object over Γ" is a fact about this generation, not a test.
6. **Targets that are limits:** these are expanded by recursion on T, and the expansion terminates. "d invertible" adds four entries, which the same table then tests.

**A-1. A source that is a tensor.** Two last signatures on the sheet have an entry whose literal source is a tensor:
- the cell `can ; k′ ≡ 1` of Core(Y), between maps X ⊗ I → X ⊗ I;
- the cell c′ of Fib(G, G′), between maps W ⊗ T E → E′.

Read literally, the table refuses both, because X ⊗ I is neither a carrier nor Y.N. `signature-places.md` §3.1 reads the first as having the sources (X, I). That reading is right, but the sheet had no sentence that lets the checker make it.

*Repair (now on the sheet, §6):* this is the dual of "Targets that are limits". In a last signature, a map or cell out of K⃗ ⊗ Y ⊗ K⃗′, with Y a carrier or an extension X.N, is notation for the same map or cell after the universal multimap m, so it is an entry from the list (K⃗, Y, K⃗′). For example, (N ×_P X) ⊗ K is read as the list (X.N, K). The table is applied after this replacement, so no new signature is allowed (`reviews/tensor-sources-and-arrow-display-check-2026-12-23.md`). The two forms are the same data. For maps this is (lift) and (unit) of the tensor. For cells it is the same with (arrow), through (shape).

Because the expansion is syntactic, the table is still decided by the entries alone.

### (arrow) (S123)

**What is read from the display.** In `[p, q, r]` the checker reads:
- j, from the dimension of p;
- A, X⃗ and Y⃗, from the type of p;
- the gap, from the type of r or of s. Cell types carry their gap, `→_g` (sheet §8).

At j ≥ 1 it reads s and t from p : s[0] → t[0]. `–[0]` is a term former, so s is a subterm of the type, and the reading is unique.

The coherence cell c[i] is a coherence of the operation case. Like every coherence it displays its type, and SC checks it at the generic c (`free-arrow-check` F-3, already on the sheet). So the answer to "is the type of the coherence cell displayed?" is yes.

**A-2. ∂ᵢ as a family, in the terms.** The last cell of (lift), and κᵢ in (unit), are moved along the cells at their arguments p and q. So the checker needs ∂ᵢ(s, t; –, –) as a family in p and q, not only its instance in the type of r.

Can it be recovered from r's type, by abstracting p and q? That is a finite search, so it is decidable. Is it unique? I can't show that it is: p may also occur as part of an expression in s and t, for example p = 1_{s[0]} when s = t.

Two different families give two different terms for the cell [p, q, r][i] ≡ r, of different types. That would break uniqueness of types.

*Repair (now on the sheet):* ∂ᵢ is written in the terms [p, q, r] and c[i], as a coherence carries its type. In CaTT style this is the display of a coherence's type, not a new rule. With it, every premise of (arrow) is checked by typing and by one SC test.

**Contraction in (unit) at (arrow).** The set C = {κ₀, κ₁, κᵢ} is displayed. Its graph has three trees, {c[0], p}, {c[1], q} and {mv(c[i]; κ₀, κ₁), r}, each with one non-variable vertex. So by `reviews/contraction-order-independence-2026-12-23.md` every order succeeds, with the same κ.

The move is one coherence that lists κ₀ and κ₁ as arguments, so hypothesis (H) holds.

**A-3 (wording).** At κ := refl, contraction puts r := mv(c[i]; refl, refl), not c[i]. The two are joined by the coherence mv(m; refl, refl) ≡ m. So the sheet's "[c[0], c[1], c[i]] ≡ c" is that coherence followed by the cell that contraction gives. Nothing in checking depends on this.

**The derived (tensor) and (shape)** are no longer rules, so they put no burden on the checker. The two multimap lines of §0 become (arrow) and the residuals. U2 of `reviews/multimap-structures-contraction-check-2026-12-23.md`, the fixed move in the Dᵏ line, now applies only to the derived (shape).

### Fib(X) by a cocartesian arrow (S124)

Fib(X) is still notation for a context. Its entries are as follows:
- **E, p, α, o, ℓ and c** are as before.
- **j : Inv(χ(ℓ)).**
  - L(v) and R(a) are last signatures. Each entry starts from the apex W, with T and E fixed. They pass the table.
  - χ(a) is Λ of a fixed triple. Its third component is one coherence of type p ▹ (w · (t ◃ a)) ≡ (p ▹ w) · (t ◃ (p ▹ a)), of the ≡ case, written once.
  - So the type of j is a fixed formula in (E, p, α, o, ℓ, c), with no search.
- **`move`**, between the two forms of a factorisation, is a fixed term built from o and c. It is used inside (tr-lift), c_h and Fib(G, G′), and it is displayed there.
- **Fib(G, G′)** has the cell c′ out of W ⊗ T E. It needs A-1.

So types are unique and every premise is decidable. The (effective) row of §0 does not change: P(h) and the glued object do not mention j.

## 5. (full)

```
(full)  L, X : ⋆,  p : X → L with Inv(c_p),  G : ⋆ grpd_1,  g : G → L with Inv(G → G ×_{Core L} G),
        k : G → Core(X) with Core(p) ∘ k ≡ ⟨g⟩;   h : Img(g) → X its map by initiality     ⟹   Inv(k) ⟺ Inv(h)
```

**The answer to the question asked: the data are given in the term, and the checker finds nothing.** (full) is two operation symbols (sheet §10) with this arity. Each premise is an entry of the arity context:
- "p fully faithful" is an element of Inv(c_p). c_p is the canonical comparison [⟦D¹⟧, X] → (X × X) ×_{L×L} [⟦D¹⟧, L], a fixed limit term built from p.
- "g monic on cores" is an element of Inv of the diagonal G → G ×_{Core L} G, a fixed term.
- The cell Core(p) ∘ k ≡ ⟨g⟩ is displayed.
- h is rec of Img(g) at the model built from p, k and the Inv of c_p. It is a fixed term, so it is computed, not found.

Each direction maps an element of Inv(k) to one of Inv(h), or back. Its type is determined by the arity. The instances (img) and (gen) are the operation applied to fixed arguments. For (gen) the monicity of ι : Core(B) → B is needed as an argument. It is a derived term (sheet §8, "The core"), which the elaborator writes once.

- **P6 (wording).** "G : ⋆ grpd_1" must mean that the `grpd_1` datum of G is in the arity, as entries s_G, ε_G. Img(g)'s signature needs it too. That is the reading of sheet §6's table. It should be written into the arity so that no reader takes `grpd_1` for a judgment.
- *Locus.* "A property of objects is given by its locus, a monic family". This is a definition. A user who forms a locus gives the monic family and its Inv. Nothing is searched.

### 5.1 Set B: (img) and (cells) (`ad-hoc-primitives.md` §2.4)

*2026-12-23. If set B is adopted, (full) and (gen) become theorems, and these two operation symbols replace them.*
```
(img)    g : G → L,  G a groupoid,  i : Inv(G → G ×_{Core(L)} G)      ⟹  Inv( G → Core(Img(g)) )
(cells)  f : X → Y,  i : Inv(Cell(f))                                 ⟹  Inv(f)
```
- *Arities.* Both are fixed finite contexts. "G a groupoid" is the `grpd_1` datum (s_G, ε_G), which goes into the arity, as P6 says for (full). Inv(…) is a pair of displayed elements.
- *The terms in the premises are fixed.* The diagonal, Core, Img(g), Cell(f) and the map G → Core(Img(g)) are built by fixed formulas from the arguments. D := first(X over ℕ; a, s, t, c) is one closed signature with four entries. Cell(X) := last(W; q : |W| → ℕ, e : |W| ×_ℕ D → X) is last: its one entry has the linear source |W| ×_ℕ D. That is N ×_P S with N := D over P := ℕ, so P7 applies, and here D → ℕ has a fixed fibration datum: ℕ is a groupoid, so [⟦D¹⟧, ℕ] ≃ ℕ, T D ≃ D, and α is that equivalence, with o given by the inverse of the path. The same holds for every map into a groupoid (sheet §6: every map to a groupoid is a fibration). Cell(f) is the lift of e ; f, determined by f.
- *Types unique.* Each conclusion is Inv of a determined map. Each rule is one operation symbol for each component of Inv.
- *Nothing is found.* Neither rule has an existential premise. (cells) needs no numeral and no scheme, so it is one rule, not a family.
- **(fill)** (assumption 10 since S137, in place of (cells) and (cubes)): f : X → Y, i : Inv(Im(gap(Cube f)) → Lifts(Cube f)) ⟹ Inv(f). *Arity:* fixed, X, Y, f and the two components of Inv. *Premise term:* built by a fixed formula from f. The pieces are S (a first signature over ℕ with four entries), Lifts (a last structure whose source S ↓ W is X.N at the groupoid ℕ), Cube, gap (a map into a limit) and Im (a first signature with two entries). *Nothing is found:* "merely" is in the type, as Im, and the checker does not search for a lift. One rule, one operation symbol per component of Inv. So it is decidable with unique types, as (cells) was.

So the verdict is the same with set B: decidable, types unique. The derived (gen) and (full) are terms built by fixed formulas (`one-comparison-principle.md` §1), so the elaborator writes them once.

## 6. (removed)

*The operations (DESC-po) and (DESC-lax) are no longer rules. Descent is one rule, (effective), in §4.6, and (DESC), (DESC-maps) are defined terms of sheet §11.*

## 7. Termination of the programs

| Program | Terminates because |
|---|---|
| substitution | structural |
| contraction of Δ (and of Θ after P1) | one pass over the displayed list, then Γ₀ ⊢ |
| ⟦–⟧ and the planar SC | structural on the term; the tree and the word are linear in the context; chapter 2's 𝔉 test terminates (Agda) |
| the type program of sheet §10 | lexicographic on (position of the entry, size of its target), since Lemma N adds an entry (C2); with (nat), the same pair |
| canonical comparison terms (c_p, ρ, tr_c, the comparison of a map of fibrations) | fixed formulas in displayed entries |

## 8. Repairs, in one list

| # | Where | Repair |
|---|---|---|
| P1 | patterns of (coh′) | display the contraction list and orientation of Θ (no canonical choice works, C1; the display is harmless, Proposition 1 of the check). Also require Γ₀ ⊢ in the inherited order for Δ, as the forward-reference remark shows |
| P2 | the type program for model morphisms, both forms of universal objects | **withdrawn (C2): no repair needed with the binder or with (nat).** As first written: restrict the arrows inside limits in `lim` expressions to variables, entries, coherences and limit formers; or display their naturality cells in the signature. *With the naturality clause (nat) neither is needed:* the cell is an instance of the rule, and the program is total (`ad-hoc-primitives.md` §2.3, 2026-12-23, unread) |
| P3 | sources A ×_K – over a groupoid K | display the `grpd_1` datum of K, or restrict K to Core(–) and |–| |
| P4 | relative `grpd_k` | display the datum; the four cases become derived constructions of it |
| P5 | inverse entries of form (iii) | say that monicity is displayed, or name the maps with a fixed monicity proof (today d_C) |
| P6 | (full) | write the `grpd_1` datum of G into the arity |
| P7 | linear sources N ×_P S of the first-or-last rule | **withdrawn (S126)**: X.N is a lax pullback along any map, and N ×_P X is derived by (ext), whose term takes the fibration as an argument |
| P8 | (lift) when Σ is both first and last | write the direction, μΣ or ∀Σ |
| P9 | (lift), (unit) for arrows into a limit | **settled**: the clause is now derived in sheet §11, and the faces are definite terms f ; υ_r⟨p⟩ by (nat) by contraction (§4.8) |
| P10 | cell entries at another source | written as operations S(X) → [⟦Dʲ⟧, T]; the checker does not convert |
| P11 | maps of fibrations, new Fib(X) | the lift form (ℓ ▹ h a lift of \|pr ◃ s\| ; (uni ▹ b)) in place of c_h; "the cell from c" in P written out; library fibration data in the new form (**done**: `fibrations-by-lifts.md` §4, triv(φ̄, h), checked in `reviews/library-fibrations-check-2026-12-23.md`) |
| P12 | (effective). (Now the only descent symbol, with two clauses, so only the maps of the ends are in its type. They are written on sheet §7.) | the three canonical maps written as terms in the symbols' types. **Done** in `descent-comparison-form.md` §1a, with three wordings (`reviews/contraction-and-descent-terms-check-2026-12-23.md` §B). **Superseded 2026-12-23 by §4.6** (descent as one rule with the pullback): map 1 is gone, map 3 goes with the clause, map 2 stays as the sheet writes it |
| P13 | (coh′) | display the **set** of contracted cells only; order, ends and the listing of Γ₀ are computed. No canonical set works (same review, §A) |

With these, the Agda proof of decidability for CaTT with operation symbols and a binder (`CaTTExp.Binder.CheckWith`, `Completeness`) has the same structure for the new set. What it lacks is:
- the planar SC, which reduces to chapter 2's Agda-checked test by currying, with nested coherences keeping their vertices without cells (C3);
- the morphism type as a function, by recursion on the length of Δ (§4.8);
- substitution laws for (nat) and (unit) by contraction, which are about substitution, not decidability.

## 9. Open

| Item | Owner |
|---|---|
| P7, P8 written into the sheet | **done**: §6 has the fibration data in N ×_P –; §1's grammar κ ::= μ(Δ; t) \| ∀(Δ) puts the direction in every term |
| P1–P6 written into the sheet and chapters | "Rewrite the kernel summary sheet" (sheet); "Make the kernel uniform in CaTT style" (P1, P2 in chapters 1 and 6); "Settle the kernel mark judgment" (P6, with §7) |
| An Agda or Rocq statement of decidability for the new set | "Move the formalization to Rocq", after P1–P6 |
| An independent reading of this note | **done**: `reviews/decidability-new-kernel-check-2026-12-23.md` (C1–C3, now in the text) |
| C3 in `one-pasting-rule.md` §1, and the order of the list in chapter 8 | "Settle chapter 8's multimap judgment" |
| Machine checks of P1, C1 and Proposition 1 | "Verify coherence for homwise Steiner diagrams" |
| Machine checks of the planar row, the type program | "Move the formalization to Rocq" |
| P9, P10 in sheet §6; P11 in sheet §7 and `fibrations-by-lifts.md`; P12 in sheet §7 | "Make the kernel uniform in CaTT style" (sheet §§6–7, `cells-of-structures.md`); "Decide whether the kernel needs marks" (P11, the library fibration data); "Find what was smuggled into the kernel" (P12, the canonical maps of `descent-comparison-form.md`) |
