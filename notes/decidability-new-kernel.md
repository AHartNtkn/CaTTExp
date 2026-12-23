# Decidability of checking, for the kernel as it now stands

*2026-12-23, thread "Check kernel derivations and decidability", at the coordinator's request. Argument level, unchecked. Read against `spec/kernel-summary.md` as of main after PR 2993, `one-pasting-rule.md` §§1, 4, `rules-from-wanted-results.md` §§4.2, 6–6.3, and `descent-and-what-it-gives.md` §1. The old argument (spec ch. 1 §1.5, the certified checker `CaTTExp.CheckWith` with `Completeness`, and the binder kernel `CaTTExp.Binder.CheckWith`) covers CaTT with operation symbols and INIT's binder. It does not cover the rules changed on 2026-12-23. Ledger S110.*

## 0. Verdict

**Checking is decidable and types are unique, for every rule below, with six repairs to how premises are displayed.** Each repair is the same: something the rule now says the checker "knows" has to be an argument of the term. None needs a new idea. One premise needs a finite search as stated (P1). *Corrected after the check* (`reviews/decidability-new-kernel-check-2026-12-23.md`, C1–C3): P1 is repaired only by displaying the list; P2 needs no repair; and the planar test needs nested coherences to keep vertices without cells.

| Rule | Types unique | Premises decidable from what is displayed | Flag |
|---|---|---|---|
| Coherence over planar pasting contexts, with contraction, (coh-β) | yes | yes for Δ. For the pattern Θ, the contraction is not displayed and its result can depend on the order | **P1** |
| The unit: (A1) stays an operation, so no inputs are deleted | yes | yes | — |
| (eqv), in every gap | yes | yes | — |
| Universal objects, binder form (BREP) | yes | yes, given the type program of §10 | **P3** (P2 withdrawn, C2) |
| Universal objects, first-or-last form (§6) | yes | yes, given the same program with (nat). The sign conditions are syntactic | — (C2) |
| Signature abbreviations: relative `grpd_k`, object data, and inverse entries of form (iii) | yes | **no, as worded**: "has a relative datum if … invertible … or a composite of such maps", and "already known to be monic" | **P4**, **P5** |
| (full) | yes | **yes**: monic and fully faithful are given as elements of Inv in the arity. The checker finds nothing | **P6** (one wording) |
| The first-or-last rule, final form, with (nat) and (nat-β) (§4.3) | yes | yes, once the fibration datum in N ×_P S is displayed and the direction is written when Σ is both | **P7**, **P8** |
| Set B: (img) and (cells) (§5.1) | yes | yes: fixed arities, every premise term built by a fixed formula | — |
| (DESC-po), (DESC-lax), their levels, their cartesian images | yes | yes: fixed finite arities, all comparison maps are terms built by fixed formulas | — |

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
- *Composite as a coherence.* f ∘ ⟪L, g, R⟫ is the operation case over a two-vertex tree. Its type is (L, X⃗, R ▸ Z), read off the displayed tree. So the planar substitution former and (SLOT-coh) of sheet §8 become instances, and nothing else needs checking.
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

### 4.1 With the binder (BREP, sheet §6) (superseded by §4.3: the binder is leaving the spec)

The terms are ∀(β; Φ), π_g(β; Φ; A, σ), Λ(β; Φ; W, c), β_σ, cone_h, u(θ) and Λ_Δ θ of (higher). The binder β = X₁ … X_m. Δ is displayed with its base model.

- *The signature.* Checking SORT, OP and CELL entries, and that each Sᵢ and T is a `lim` expression in which sorts occur covariantly, is syntactic. So is "no entry S ≡ T between objects". The base model's values t_d, t_r are displayed and type-checked.
- *Its comparison cells* d° : d ; T(!) ≡ S(!) ; t_d need the action T(!) of a `lim` expression on a map. This is the program of sheet §10, whose case analysis follows the grammar of T. At a sort it is h_X. At an object over Γ it is 1. At a cotensor it is composition with F(h). At a limit ∀().Φ it is Λ of the cone with legs e_i ; T_i(h) and "the cells of the limit applied to h, whose ends are moved by the naturality of the terms over Δ along h. That naturality is derived."
- *Correction (C2 of the check): P2 is withdrawn.* Lemma N (`brep-without-higher-cells.md` §6) uses a term t : S → T only through its values t[ρ] at models, and for an opaque h[–] the value at ρ is h[ρ] by substitution. So an opaque definition is no obstacle with the binder, and with (nat) the cell is one instance of the rule. The program terminates by the pair (position of the entry, size of its target), not by the length of Δ alone, since Lemma N adds an entry s : W → S. What is still only argued for the binder form is a formula for T(f) ; T(h) ≡ T(f ; h) at every level (`reviews/lemma-n-check-2026-12-23.md`, N1). The text below is kept as written.
- **P2 (withdrawn). The type program needs naturality cells of terms over Δ, and they are "derived".** The arrows inside a limit in a `lim` expression are terms over Δ. To compute T(h) the program must *build* a cell u[σ] ; h ≡ u[τ] for each such term u. That is decidable only if "derived" means a total algorithm on the term: structural recursion over u, with cone_h for binder sub-terms, coherence naturality for coherences, and the entries for entries.
  - It is not total as the grammar stands. A term over Δ may contain an **opaque definition** applied to the model, and `rules-from-wanted-results.md` §6.1 points out that its naturality is not available from its type ("the author of sq has to state and export the lemma").
  - In the binder form, BREP-β gives it, but only for a term whose body the checker can see. An opaque body is hidden by design.
  - *Repair,* either: (i) restrict the arrows inside limits in `lim` expressions to terms built from variables, entries, coherences and limit formers, for which the recursion is total; or (ii) display the naturality cell of each such arrow in the signature, as an entry. (i) is what every example uses (commas, Hom, products, cotensors). (ii) is more general and matches the rule's treatment of opaque definitions, whose data are exported as further opaque definitions (sheet §5).
  - Either way the program is a total function, and type uniqueness holds because its output is one expression.
- *π, Λ, β_σ, cone_h, u(θ), (higher).* Their types are read off displayed data and computed by the program.
  - "W over Γ alone" is a syntactic free-variable test.
  - "h : σ → τ a model morphism" is a typing check against the program's output.
  - "θ a k-cell of cones from π ∘ u to π ∘ u′" is a cone at apex (W, ⟦Dᵏ⟧) with displayed cells of type ≡ to the ends, all kind (a).
  - Φ = X_i in (BREP-cone) is syntactic.
- *Cones and sources over the apex.* The entry grammar k, e, r and the natural maps are syntactic. **P3.** "A ×_K – over a groupoid K" asks that K has the `grpd_1` datum. A datum is data (s_K, ε_K). So it has to be displayed: as an entry of the binder's context, or as an argument of the source. Otherwise the checker would have to find a section and a cell. The same holds for "X is a sort over K" inside Δ′. *Repair:* the source μ(X; Δ′) displays the datum of K, or K is restricted to the syntactic groupoids, Core(–) and |–|, whose datum is a fixed term.

### 4.2 The first-or-last form (`rules-from-wanted-results.md` §6) (first draft; the final form is §4.3)

(form) U_Σ, υ; (lift) [σ]; (uniq). The sign is displayed.

- *Sign +:* "X occurs in each target T only through `lim`". This is the grammar test of §4.1.
- *Sign −:* "each source contains X linearly, and each target is over Γ". This is the linearity grammar of sources, a syntactic count of occurrences, and a free-variable test.
- *Coinductive objects* (§6.3, sign − with X in a target) use the same tests.
- The types of [σ] and of (uniq) are model morphisms, given by the same program. *Corrected (C2):* here, without a naturality clause, the cell for an opaque term cannot be built. That is an argument for (nat) in this form, and with (nat) nothing more is needed.
- §6.2, the rule with naturality, takes the naturality cell as a displayed premise. Nothing to find.
- *Types unique:* (form) is determined by Σ, (lift) by σ and the sign, and (uniq) by h, h′.

So the two forms are equally decidable. The first-or-last form has fewer formers to check, and the same dependence on the program.

### 4.3 The first-or-last rule, final form (`reviews/sheet-section-6-draft-check-2026-12-23.md` §4)

*2026-12-23, at the coordinator's request. This replaces §4.1 and §4.2: the binder is leaving the spec. Verdict: **decidable, types unique, with one display (P7) and one direction mark (P8).***

- *Covariant expressions.* F ::= K | X | ⊤ | a limit of F's | A\F | F/A | A\ᵐF | μΣ′. This is a grammar test. The condition on μΣ′ (first, X in its sources only) is the same test applied to Σ′, recursively on its size, plus a free-variable scan.
- *`lim`* is the same grammar without μΣ′. *First* asks that every target is `lim`. It is a scan.
- *Linear* is a grammar: X, S ⊗ K, K ⊗ S, K × S, N ×_P S, |S|, |S|_k, with S linear and K over Γ. *Last* asks that in every entry exactly one source is linear and the others are over Γ. That is a count plus a free-variable test.
  - **P7.** "N → P a fibration over Γ" is a property witnessed by data, Fib(P) of sheet §7. So the source N ×_P S displays the fibration datum (α, o, a, t, i) of N → P, as an argument, or N → P is restricted to terms whose datum is a fixed term: the free fibration cod : T Y → X, a base change, a projection. This is the same repair as P3.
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
| `grpd_k` datum on carriers; linear sources X and N ×_P X only | yes. The datum's entries are compared literally with Inv(ev_k) at the displayed k, or with its vertical form over B. N ×_P X displays the fibration data (P7). A × X uses a fixed datum of A → ⊤ | — |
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
- *Sources N ×_P X* display a Fib datum, which now includes j. The data of A → ⊤ and of D → ℕ ("every map to a groupoid is a fibration") are fixed library terms in the new form. **They have to be written once in that form;** the old (α, o, a, t, i) terms no longer typecheck. The checker searches for nothing.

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

- **The glued object is a fixed term.** At ≡, G_≡(h) is the pseudo pushout E_B ⊔_{j*E_B} E_C, a μ-term of §6. At →, G_→(h) is the μ-term of the pushout of the ∀-term (A ⊗ I) ×_A E₀ along E₀ → E₁, glued at the end 1. The projection q : A ⊗ I → A is rec of the tensor at the multimap (A, I ▸ A) given by the identity arrow of 1_A at the shape input (sheet §8, *Gaps*). So it is a term, and nothing is searched.
- **What P12 asked for, now.** P12 listed three maps that the types mentioned.
  1. *L_T(t) → E in (universal).* **Gone.** (universal) is derived (sheet §11), so the checker sees it only as a defined term.
  2. *The ends E_B → ι_B*G_T(h) and the others.* **Stay**, as the definite terms ⟨m₀, p₀, β₀⟩ and ⟨i₁, p₁, β₁⟩ that the sheet writes. m₀ is now the leg of the pullback piece at the end 0. It is a lift into the ∀-term followed by a leg of the μ-term, which is shorter than before. The two terms and their cells β₀, β₁ are written out in `reviews/decidability-one-descent-rule-reading-2026-12-23.md` *(corrected there: this said "a projection of a ∀-term")*.
  3. *The clause "the arrows e → h(e) are lifts", Inv(P_m).* **Goes with the clause.** `descent-one-rule.md` §2 derives it from the other two clauses, and that derivation has been read. The comparison h ≅ t it gives is a derived term. Its parts are the map out of G_→(h) by [–] of the pushout, the lifts Λ of the fibration structure on G_→(h), and v⁻¹ := β⁻¹(1), where β⁻¹ is again a map out of the pushout. This is construction, not search.
- **No labels, no vertical arrows.** The rule no longer mentions the object of vertical arrows [⟦D¹⟧, E₀] ×_{[⟦D¹⟧, A]} A, the `mix` label on the square of m, or N_F(sq). Those were P12's only non-literal parts. The rule now has no entry that the checker reads through a label.
- **Unique types.** The type is a fibration telescope on G_T(h) → S followed by two Inv entries, each a definite expression in the arity. Two instances with the same arguments have the same type syntactically, so uniqueness is the uniqueness for operation symbols (§4).
- **The derived forms.** (effective⁻), (DESC), (DESC-maps) and Proposition B are defined terms of §11. The checker never meets them as rules, and their types are those of their definitions.

*What this changes in the tables.* §0 and §8: P12 is superseded by this section, with map 1 gone, map 3 gone with the clause, and map 2 as the sheet writes it. P13 is unchanged.

## 4.7 Moving an end by nat over the prefix (proposal (a) of "Prove SUB's binder laws"). *Withdrawn: that proposal is circular; see §4.8.*

*2026-12-23, at the coordinator's request. The proposal: at a coherence end u of dimension ≥ 2 (perhaps in every dimension), h_u := nat_u(h) taken over the prefix of the signature, in place of the sheet's clause "the composite of the cells of the arguments, … each by one coherence that contracts along it" (sheet §6, *Structures and morphisms*). Read against the sheet on main after PR 3420 and that thread's account of the failure in dimension 2. Argument level.*

**Verdict: decidable, no search, and types stay unique, with one condition.** The prefix must be fixed by the rule text. The natural choice is the smallest prefix that u lives over. With "the prefix before the entry being typed", types are still unique, but the same end gets different terms at different uses, and a restriction lemma is owed.

**The program.** Write Δ_{≤i} for the first i entries of Δ, and i(u) for the position of the last entry that occurs in u, found by a scan of u's free variables. Then:
```
h_u  :=  h_d                         if u is an entry d
         1                           if u is a term over Γ
         nat_u(h|Δ_{≤i(u)})          otherwise (dimension ≥ 2, or every dimension if the pasting clause goes)
```
h|Δ_{≤i} is the list of h's components at the carriers and the first i entries. It is a morphism of the structures σ|Δ_{≤i} → τ|Δ_{≤i}, since a prefix of a signature is a signature (based if Δ is, with the restriction of t). (nat) is stated for any signature, and u's context is exactly Γ, Δ_{≤i(u)}, as (nat) requires.

**1. The recursion terminates.** Computing a type calls the program at strictly smaller arguments, ordered lexicographically by (i, dimension, size of the expression):
- *The type of h_r at an entry r* has the shape mv(σ_r ▹ T(h); h_u, h_v) ≡ S(h) ◃ τ_r. Its ends u, v occur before r, so i(u), i(v) < r.
- *The type of nat_u(h|Δ_{≤i})* is (nat)'s conclusion. For a map u it is u[σ] ; T(h) ≡ S(h) ; u[τ], with no move in it: this is the base. For a cell u : a → b it is mv(u[σ] ▹ T(h); h_a, h_b) ≡ S(h) ◃ u[τ]. Here a, b have dimension one lower and i(a), i(b) ≤ i(u). mv contracts along the cells at all lower ends, so it needs h at every lower end of u, each with smaller dimension.
- *Checking that h|Δ_{≤i} is a morphism* means checking the types of its components at entries before i. Each of those already has a type, by the first item at a smaller position.
- *T(h) and S(h)* recurse on the expression. At μΔ′ and ∀Δ′ they move a structure of the nested Δ′, which is a smaller signature.
The order is well-founded, and every step is a syntactic case split.

**2. No search.** The case split is on the syntax of u: an entry, a term over Γ, or other. The dimension of u is read off its type. The prefix index i(u) is a scan. Every term produced is one symbol applied to listed arguments. No pasting is chosen, so the contraction choices that the pasting clause needed are gone. This is what failed in dimension 2: there the composite ends of the lower moves k_f called for interchange and congruence steps that depend on the shape.

**3. The ends of (nat).** (nat)'s second line at a cell c over Δ uses h_a, h_b for the ends of c, now given by the same program. If c's ends are coherences, they are nat terms at smaller dimension. So (nat) and the program are defined together by the order of item 1, with no circle: (nat) at c refers only to strictly lower ends. (nat-β) at h = 1 needs the unit cell at each end. At an end given by nat, that unit cell is (nat-β) itself, one dimension down. So the unit cell is also computed by recursion, as the sheet already says for "the cells T(1) ≡ 1 and S(1) ≡ 1".

**4. Fib(X)'s Q.** Q := ∀(W; t, e, a : pr ∘ t → e, k : cod ∘ t → p ∘ e, r : p ▹ a ≡ k · (t ◃ uni)). The ends of r are coherences of dimension 2, which is exactly the failing case.
- With (a), h_{p▹a} := nat_{p▹a}(h|(t, e, a)) and h_{k·(t◃uni)} := nat_{k·(t◃uni)}(h|(t, e, a, k)).
- Their types need h at p ∘ pr ∘ t, p ∘ e, cod ∘ t, which have dimension 1 and are given by the pasting clause or by nat, depending on the outcome in dimension 1. They also need h_a and h_k, which are entries.
- Q is a cone, so T(h) is absent at its targets, which are over Γ, and nothing is composed there.
- Everything is literal. P : L → Q is a lift [σ], which needs a structure and not a morphism. So morphism types of Q arise only where Q occurs inside an expression, through T(h) at ∀. They are computed there by the same program.

**5. Uniqueness of types.** Each case gives one term, and the type of a term is that of its head. (nat)'s type is a function of (u, prefix, h). So h_u, and with it every morphism type, is a function of the signature and h, provided the prefix is fixed by the text.
- *With i(u), the smallest prefix,* h_u depends only on u. The same end met in the types of two entries, or as an end of c in (nat)'s second line, gets the same term. This is also stable under extending the signature at the end and under substitution in Γ.
- *With "the prefix before the entry r being typed",* each type is still unique. But one end u used by two entries r < r′ gets nat_u(h|Δ_{<r}) and nat_u(h|Δ_{<r′}). Cells built from h_r and h_{r′} then need a lemma nat_u(h|Δ′) ≡ nat_u(h|Δ″) for prefixes Δ′ ⊆ Δ″ before they compose. That lemma holds by the determination lemma, but it is an extra step for the checker's users and for Rocq.
- **So the rule text should say "over the smallest prefix that u lives over".**

**6. What the checker compares.** As before: the computed type A_h, syntactically. nat_u(h) ≡ the pasting is not needed by the checker. It is only needed to compare the new reading with the old one, and that is the determination lemma, not a judgment of the checker.

**Dimension 1.** All of the above holds when the pasting clause also goes in dimension 1, and then it is simpler: the split has three cases and no dimension test. Nothing in items 1–5 uses the pasting clause. If it stays in dimension 1, the split adds the test "dimension ≥ 2", which is read off the type, and item 1's base case is the pasting clause, which stage 2b already computes.

## 4.8 Morphisms by contraction (`morphisms-by-contraction.md`), in place of §4.7

*2026-12-23, at the coordinator's request. §4.7 checked h_u := nat_u(h). That version is withdrawn as circular (`morphisms-by-contraction.md` §1), so §4.7 no longer matters. The new proposal states (nat) in the form of the coherence rule: a cell given at 1_σ gives one at every h : σ → τ. Read against that note §§2–3 (unread) and the sheet on main. Argument level.*

**Verdict: decidable, with unique types and no program for the type of a morphism, under three conditions on the text (N1–N3).** Fib(X)'s Q types, and so does every type that used the program. Only structures in multimaps still use it, as the note says (§6 there).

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

## 5. (full)

```
(full)  L, X : ⋆,  p : X → L with Inv(c_p),  G : ⋆ grpd_1,  g : G → L with Inv(G → G ×_{Core L} G),
        k : G → Core(X) with Core(p) ∘ k ≡ ⟨g⟩;   h : Img(g) → X its map by initiality     ⟹   Inv(k) ⟺ Inv(h)
```

**The answer to the question asked: the data are given in the term, and the checker finds nothing.** (full) is two operation symbols (sheet §5) with this arity. Each premise is an entry of the arity context:
- "p fully faithful" is an element of Inv(c_p). c_p is the canonical comparison [⟦D¹⟧, X] → (X × X) ×_{L×L} [⟦D¹⟧, L], a fixed limit term built from p.
- "g monic on cores" is an element of Inv of the diagonal G → G ×_{Core L} G, a fixed term.
- The cell Core(p) ∘ k ≡ ⟨g⟩ is displayed.
- h is rec of Img(g) at the model built from p, k and the Inv of c_p. It is a fixed term, so it is computed, not found.

Each direction maps an element of Inv(k) to one of Inv(h), or back. Its type is determined by the arity. The instances (img) and (gen) are the operation applied to fixed arguments. For (gen) the monicity of ι : Core(B) → B is needed as an argument. It is a derived term (sheet §6, "The core"), which the elaborator writes once.

- **P6 (wording).** "G : ⋆ grpd_1" must mean that the `grpd_1` datum of G is in the arity, as entries s_G, ε_G. Img(g)'s signature needs it too. That is the reading of sheet §4's table. It should be written into the arity so that no reader takes `grpd_1` for a judgment.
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

So the verdict is the same with set B: decidable, types unique. The derived (gen) and (full) are terms built by fixed formulas (`one-comparison-principle.md` §1), so the elaborator writes them once.

## 6. The two descent operations

(DESC-po), (DESC-lax), their levels k ≥ 1 for any two fibrations, and their cartesian images are operation symbols with **fixed finite arities** (sheet §5, §7; `descent-and-what-it-gives.md` §1).

- *Arities.* They are Fib(–) telescopes (E, p, α, o, a, t, i), maps of fibrations (h, s, j), elements of Inv, and for (DESC-lax) an arbitrary map h with s_h. Every entry is an ordinary type. The cells inside them, ρ, the comparison α′ ∘ T_b h ⇒ h ∘ α, the pullbacks j*F_B and the canonical map c of ζ, are built from displayed entries by fixed formulas (`descent-from-algebras.md` §§1–2.3), so their types are computed.
- *Types.* glue : Fib(B ⊔_A C) or Fib(S ⊗ ⟦D¹⟧), the γ's with their Inv, and ζ are all determined by the arity. B ⊔_A C and S ⊗ ⟦D¹⟧ are fixed μ-terms.
- *Transport* tr_c := α ∘ ⟨pr, ĉ ∘ pr⟩ is a fixed term, so the ζ of (DESC-lax) and the cell σ of the levels have determined types.
- *Levels.* One operation symbol for each k, with k displayed. The symbol set has decidable equality, as `CaTTExp.CheckWith` requires.
- *Cartesian images.* The duality D acts on syntax, so their arities and types are D applied to the above.
- *Valid(h)* is trivially true for each.

Nothing to flag. The only thing the checker could be asked to find, that an arbitrary F is glued, is not a premise. It follows by applying a level to the identity.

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
| P7 | linear sources N ×_P S of the first-or-last rule | display the fibration datum of N → P, or restrict to terms whose datum is a fixed term (as P3) |
| P8 | (lift) when Σ is both first and last | write the direction, μΣ or ∀Σ |
| P9 | (lift), (unit) for arrows into a limit | the move in ∂(κ, r) is h_u for the morphism (1_U, υ\|Δ₀ ≡ p ; υ₀); the conclusion and (unit) carry mv(– ; υ_r) |
| P10 | cell entries at another source | written as operations S(X) → [⟦Dʲ⟧, T]; the checker does not convert |
| P11 | maps of fibrations, new Fib(X) | the lift form (ℓ ▹ h a lift of \|pr ◃ s\| ; (uni ▹ b)) in place of c_h; "the cell from c" in P written out; library fibration data in the new form (**done**: `fibrations-by-lifts.md` §4, triv(φ̄, h), checked in `reviews/library-fibrations-check-2026-12-23.md`) |
| P12 | (effective). (Now the only descent symbol, with two clauses, so only the maps of the ends are in its type. They are written on sheet §7.) | the three canonical maps written as terms in the symbols' types. **Done** in `descent-comparison-form.md` §1a, with three wordings (`reviews/contraction-and-descent-terms-check-2026-12-23.md` §B). **Superseded 2026-12-23 by §4.6** (descent as one rule with the pullback): map 1 is gone, map 3 goes with the clause, map 2 stays as the sheet writes it |
| P13 | (coh′) | display the **set** of contracted cells only; order, ends and the listing of Γ₀ are computed. No canonical set works (same review, §A) |

With these, the Agda proof of decidability for CaTT with operation symbols and a binder (`CaTTExp.Binder.CheckWith`, `Completeness`) has the same structure for the new set. What it lacks is:
- the planar SC, which reduces to chapter 2's Agda-checked test by currying, with nested coherences keeping their vertices without cells (C3);
- the type program as a function, by recursion on (position, size) (C2);
- the binder laws for BREP's interfaces, which are still open (ledger S52(b1)) and are about substitution, not about decidability.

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
