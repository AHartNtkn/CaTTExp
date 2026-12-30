# The surface questions, with their options

> **What the surface does is in `spec/10-surface.md`.** The options for Q3.1 to Q3.3 speak of marks on declarations. These are the entries `Inv`, `Ps`, `Mix`, `Grpd(C, k)` and `Trunc(C, n)` now, and the checker options named there do not exist now.

*Moved out of the chapters on 2026-12-23. `spec/10-surface.md` states what the surface does. This note has, for each question, the options, the comparison and the reason for the decision. The evidence is in `surface-decisions.md`, and the record of what Anthony said is in `stated-preferences.md`.*

## Chapter 0. Principles

**Q0.1. Which composition order does the user write?** The kernel uses diagrammatic order (`f ; g`, first f).
- *Option A: diagrammatic only.* Matches the kernel, Mikhail's rules and the Gray tensor's execution order, so the factor order in a Gray cell reads left to right. Users coming from classical category theory reverse every composite in their head.
- *Option B: classical only* (`g ∘ f`). Familiar, but every Gray cell's factor order is then read right to left, and the lax/oplax naming hazard of `conventions.md` §3.2 becomes a daily hazard.
- *Option C: both, with distinct symbols.* Cheap to support (it is pure notation) but doubles what a reader must recognise.
- *Worked example.* The lax naturality cell of α : F ⇒ G at f : x → y is `α_x ; Gf ⇛ Ff ; α_y` in A and `Gf ∘ α_x ⇛ α_y ∘ Ff` in B.
- **Decision: Option A, diagrammatic only.** General principle behind it: the surface is aligned with the kernel as far as possible, no convention is chosen because it is historically common, and the user is never asked to do translation work in their head that the system does not need. Consequence: functor application is written in the kernel's order too (`x ; F`, §6.6), not as classical `F(x)` sugar.

**Q0.2. Are objects written as types or as terms?** The kernel has objects as terms of sort ⋆ and elements of C as 1-cells ⊤ → C (chapter 6).
- *Option A: as in the kernel* (`x : ⊤ → C`). Nothing to elaborate; every element is visibly a functor, so lax naturality at elements is visible.
- *Option B: elements as variables of type C* (`x : C`), elaborated to `⊤ → C`. Reads like ordinary mathematics; the elaborator must insert ⊤ and whiskerings everywhere, and error messages must translate back.
- **Decision: Option A, as in the kernel** (`x : ⊤ → C`, `f : x ⇒ y`, `x ; F`), by the Q0.1 principle. Abbreviations such as `El(C) := ⊤ → C` are left to users. This requires the surface to support user-defined abbreviations (named definitions; the kernel's input has them already, as named nodes of its shared term tables, §0.5, so they need no unfolding and add no definitional equality).

**Q0.3. How is coherence bureaucracy handled for the user?**
- *Option A: strictness always on.* The surface converts along ≈ (associators, units, whisker distribution, and coherences between strictly equal words), everywhere and without a switch. It needs conservativity of the whole two-tier kernel under ≈, which is open (ledger S66, `notes/conservativity-reduction.md` §9). The pure part is known: R1.222 for associators and units in every finite context, and the wide A,U answer. Strict interchange across objects is excluded (`notes/surface-conservativity.md` Proposition 4.6). *(Corrected 2026-12-22: this option used to read "strictness switches", each opt-in. Opt-in is not an option: see the decision line below.)*
  - **The relation ≈** (from `notes/surface-faithfulness.md` §1, typed since PR 2570). ≈ is the smallest equivalence relation on expressions typed in T_≈ that is stable under substitutions typed in T_≈, contains the clauses below, and is a **typed congruence**: F(a) ≈ F(a′) for every former F, when a and a′ are ≈ in every argument, both sides are typed, and their types are ≈.
    - A *word* is built from variables, arrows |c| of cells c of type ≡ (atoms unless c is itself a word), identities, composition and whiskering of arrows, and the same for cells of type ≡: refl, c · d, and the **mixed whiskers** f ▷ c, c ◁ g of invertible cells by arrows. A coherence is *plain* if its pattern context has no entry of type ≡, and *mixed* otherwise.
    - (i) w ≈ w′ for words, each well typed in T, that are equal by (A) associativity of ∗ₖ, for every k; (U) units, 1 ∗ₖ x = x = x ∗ₖ 1, and a whiskered identity is an identity; and (D₀) f ∗₀ (a ∗ₖ b) = (f ∗₀ a) ∗ₖ (f ∗₀ b), for a 1-cell f and k ≥ 1, and its mirror image. This holds for arrows, for cells of type ≡ and for mixed whiskers alike, so (c · d) · e ≈ c · (d · e), refl · c ≈ c and f ▷ (c · d) ≈ (f ▷ c) · (f ▷ d).
    - (u) |refl_t| ≈ 1_t. (i≡) |c · d| ≈ |c| ; |d|, |f ▷ c| ≈ f ▷ |c|, |c ◁ g| ≈ |c| ◁ g.
    - (ii) coh_{Δ, u ≡ v}[σ] ≈ refl_{u[σ]}, |coh_{Δ, u ≡ v}[σ]| ≈ 1, and coh_{Δ, u → v}[σ] ≈ 1_{u[σ]}, for a coherence whose ends are words, when (1) u ≈ v over Δ, decided on the generic type before σ is applied, and (2) u₀ ≈ v₀ over Θ, for the pattern (Θ, A₀) through which it is accepted. Condition 2 keeps the self-braiding χ(α, |α|) over (x, α : 1ₓ ≡ 1ₓ) from becoming refl: its ends are ≈ over Δ, but not over its pattern.
    - T_≈ is T with the rule "from t : A and A ≈ B, conclude t : B". ≈ and T_≈ are defined together. T has no opaque definitions; they are unfolded first, which adds nothing (`rocq/Kernel/Names.v`, `kernel_conservative`).
    - Congruence holds for **every** former, including bodies of binders, their telescopes, and index contexts. Expressions record the premises of their rules (§1.1).
    - (i′) Two pure terms (variables, words and plain coherences) over a context are ≈ if they have the same value in V_∞. (i) and (ii) give only such pairs. Whether they give all of them is open (point H1), and the proof uses values only. Mixed coherences other than words and those of (ii) are atoms, compared by their heads literally and by congruence in their arguments. (coh-β) is not a clause of ≈.
    - **Exceptions.** A cone is compared **literally**, as a context. The cells [σ] ; h ≡ [τ] and [σ′] ; h′ ≡ [τ′] of two signatures (chapter 9, §9.3) are identified when the signatures are instances Δ₀[a], Δ₀[a′] of one telescope with a ≈ a′, **or differ in the types of entries only by steps (A), (U), and (ii) at coherences that do not use (D₀)**, or by a chain of such steps. Only a step (D₀), or (ii) at a coherence whose ends differ by (D₀), keeps them apart: the cell that moves a term along h is the pasting of its arguments' cells at a composite (chapter 9, §9.3), so f ◃ (α ∗ β) gives one interchanger with h_f and (f ◃ α) ∗ (f ◃ β) two, while reassociating and units only rebracket a pasting of h's cells (`surface-faithfulness.md` §1, point 8; `notes/reviews/surface-faithfulness-rewrite-check-2026-12-23.md` §4). **Where this exception applies, the elaborator inserts the re-indexing itself**: for signatures that differ in an entry by such a step, it puts in the comparison c : ∀Δ.Φ → ∀Δ′.Φ′ of `notes/r222-full-kernel.md` §3.6, with the matching substitution of conjugation type on models and morphisms, built from the one coherence between the two forms of the entry. It is shown on unfolding as re-indexing at that entry, and the user writes nothing. It is not part of ≈. Any two such insertions are joined by a cell, since c is determined up to a contractible choice (§3.6 there, *Coherence*), and the elaborator inserts that cell where two meet, as for two reasons of one arrow.
    - **Indexes in normal form** (`surface-faithfulness.md` §1.1, Lemma N, read twice). An index is closed: there are no index variables, since there are no universes. So the surface puts each written index Θ in a normal form nf Θ once, where it is written. Lemma N says that nf Θ = nf Θ′ whenever Θ ∼ Θ′, i.e. their boundaries are ≈ one by one. This holds for every class that has a literal member: nf Θ is the least such member, and it is computed by the lift L when the heads' ends are words. Whether every index up to ≈ has a literal member is open (S66). Every index with variables of dimension at most 4 has one. Where the elaborator finds none, from dimension 5, it falls back to insertion through F≡: the index is accepted, and is not merged with the indexes ≈ to it (`spec/10-surface.md` §10.2).
      - The surface forms lim_Θ[θ], colim_Θ[θ] and transfors over Θ stand for the kernel forms over nf Θ.
      - A construction that builds an index or signature from Θ is applied to nf Θ.
      - Signatures and the telescopes of universal clauses are **not** indexes, and are not normalised.
      - Lemma N needs a decision procedure for equality of values, item 5 of §6 there.
    - **Normal form of a word, (NF′)** (`conservativity-reduction.md` §11, corrected 2026-12-23). An n-cell that is not an identity is a sequence, composed along dimension n − 1, of blocks. A block is an atom with a 1-cell word on each side, or a cell N with (j+1)-cells θ and θ′ on its two sides, θ ∗ⱼ N ∗ⱼ θ′, where j ≥ 1 and one side may be absent. 1-cell whiskers stand at atoms only, higher whiskers are not distributed, and units are removed. Words over atoms that are equal by (A), (U) and (D₀) have literally the same normal form, in every dimension (machine-checked, `rocq/Surface/NormalForm.v`, `nf_equal`). Conversely, typed words over atoms with the same normal form are equal, so it decides (i) for words over atoms (machine-checked for a typed globular signature, `rocq/Surface/NormalFormSound.v`, `equal_iff_nf`). For clause (ii), the coherences marked as trivial (their faces are equal) are replaced by identities before the normal form is taken, and the result decides (i) and (ii) for words over atoms (machine-checked for a typed globular signature, `rocq/Surface/TrivialCoherences.v`, `equal_iff_clean`). How to compute the marks for the kernel's coherences, the connection to raw terms, and ≈ in the arguments of a coherence, are not yet checked. (i′) is not decided by it.
    - **Written forms** (§1.2 there). Cone entries are typed against the index as written: Λ^Θ c := Λ_{nf Θ}(N_Θ[c]), and the leg ℓ^Θ_τ is the entry at τ of N_Θ⁻¹[ℓ], with N_Θ fixed once per written Θ, and the identity when Θ is normal. The elaborator inserts splitting cells **only** through N_Θ, where the entry's type is the one for the boundary that the user wrote, and these cells are visible on unfolding. With this, the theorem needs nothing of the fillers that the elaborator writes into a cone.
    - **Inverses: what `f⁻¹` means** (elaborator behaviour; `notes/surface-after-coherence-rule.md` §§1, 2, 7). A *reason* for an arrow f is an element (c, d) of Inv(f): a cell c with d : |c| ≡ f. **`f⁻¹` is always |c⁻¹| for a reason c that can be seen in the term.** c⁻¹ is the coherence over (x, y, c) at y ≡ x (chapter 3). Nothing is hidden.
      - *Which reason.* The elaborator computes r(f) by recursion on the derivation of f:
        - at |c|, r gives c;
        - at a composite or whisker, r combines the reasons of the parts, e.g. r(|c| ; |d|) = c · d;
        - at a former F, r gives F's action on r(t), which induction gives as a coherence;
        - at a comparison cell of a former, r gives the cell itself, which has type ≡;
        - at an atom, r gives the reason that the derivation supplied: an entry of the context, or the term a lemma gives.

        r commutes with substitution on the nose.
      - *Priority.* A reason in the syntax of f comes first. A lemma's reason is used only where the user names the lemma, or where f has no reason in its syntax.
      - *Lemma hypotheses.* A hypothesis e : Inv(t) of a lemma is filled with r(t) when t has a reason in its syntax. The lemma's t⁻¹ is then literally |r(t)⁻¹|, and no cell appears.
      - *Where two reasons meet*, the elaborator inserts the joining cell, which is shown on unfolding. Examples: (h ; k)⁻¹ against k⁻¹ ; h⁻¹, or one arrow proved invertible by two lemmas with both inverses in one goal.
        - If both reasons come from syntax, the cell is **one coherence**.
        - Otherwise it is built from the two d's by Lemma E of chapter 3.
        - It is unique up to a contractible choice, so no choice is hidden. In a goal with two such inverses they print as f⁻¹[L₁] and f⁻¹[L₂].
      - *Two named reasons for one f in scope.* A plain `f⁻¹` is **rejected as ambiguous**, with a message that names both.
      - *Never identified.* Two reasons are never identified, and neither are their cancellation cells. Either would join every loop α : 1_x ≡ 1_x to refl (`notes/inverses-for-different-reasons.md` Propositions 1–2). Two inverses |c₁⁻¹|, |c₂⁻¹| of one arrow are not identified either; that question is open and not needed.
      - *Contraction does not decide ≈.* Chapter 3 contracts invertible cells to decide whether a type has a coherence, not which terms are equal. Otherwise interchange with an invertible factor would become strict. The self-braiding of a 2-loop would then be ≈ the identity, which is false in S², where it is η (`notes/surface-after-coherence-rule.md` §2). Inverse laws c · c⁻¹ ≡ refl are coherences that the elaborator inserts, and they are not ≈.
    - **Status of the faithfulness claim** (T_≈ adds no theorems to T, for this ≈): **argued, read by two threads**, stated once in `notes/surface-faithfulness.md`. The proof treats every mixed coherence as an atom and an invertible cell as an arrow, and then needs only the old statement (P) for finite directed computads, with one lemma that turns arrows with an identity value into cells of type ≡ (Lemma 3′, §3.1 there, read). The former restriction on whisker distribution in an index is lifted by the normal form. Higher whisker distribution (D_j) is argued separately (`notes/higher-whisker-distribution.md`) and is **not** part of ≈.
- *Option B: automatic insertion.* The elaborator inserts associators, unitors and other accepted coherences as kernel terms (§0.5). It has no definitional strictness and needs no conservativity theorem.
- *Worked example.* Take functors F₁ : C → D, F₂ : D → E, F₃ : E → F. A lemma proved about (F₁ ; F₂) ; F₃ is used where F₁ ; (F₂ ; F₃) is expected. Under B the elaborator inserts the associator. Under A the two composites are the same term. Asking for the reverse of an interchanger gives an error report naming the gap under either option.
- **Open.** No decision has been taken. The record of what was said, with dates and the kernel in place, is in `notes/stated-preferences.md`. Both options are compared on evidence over two-tier L in `notes/conservativity-reduction.md` §9.
- *Open (S73(a)):* specifying the inserter and formalizing its correctness. Complete insertion in arbitrary contexts over L is computable, by proof enumeration with a total recursive, non-elementary bound (coherence-insertion answer Q1). A practical inserter is the local constructive one.

## Chapter 1. Core syntax

**Q1.1. Names or positions.** The kernel uses de Bruijn levels in Agda; the spec writes names.
- *Option A: names with shadowing forbidden.* Simplest to read and to report errors in. Every context must be written with distinct names.
- *Option B: names elaborated to levels, shadowing allowed.* More convenient in long developments; error messages must reconstruct names.
- **Decision: Option A.** Names are distinct within every context, and a binder's variables are distinct from those of the context around it. In a flat context shadowing only makes variables unreachable (a hidden `x` still occurs in later types and must be printed as `x✝`), contexts are local to one coherence, diagram or binder so names do not accumulate, and the only saving B offers is picking a fresh name for a bound variable. The named layer over the limit rules (`CaTTExp.Lim.Named`, `WfCtx`) already requires distinct names.

**Q1.2. How much of a coherence the user writes.** The kernel term `coh_{Δ, A}[σ]` carries the whole pasting context Δ, the type A and the full substitution σ.
- *Option A: write everything.* No inference; terms are long (the composite of two arrows names five variables of Δ and five terms of σ).
- *Option B: write only σ's top-dimensional terms*, inferring the lower ones from their types (as in the CaTT implementation of Finster–Mimram). Typical terms shrink by a factor of about two to five; the elaborator must solve unification problems in globular types, which are first-order and decidable.
- *Option C: named operations* (`comp`, `id`, `assoc`, `unitor`) defined once as coherences and applied with inference as in B. Most readable; requires a library of names, and what each name denotes depends on the hypotheses of its context (chapter 2, chapter 3).
- *Worked example.* Composing f : x → y and g : y → z: in A, `coh_{(x:⋆, y:⋆, f:x→y, z:⋆, g:y→z), x →_⋆ z}[x, y, f, z, g]`; in B, `coh_{…}[f, g]`; in C, `f ; g`.
- **Decision: B, with names as user-defined abbreviations.** A substitution out of a pasting context is determined by its values on the locally maximal variables, so the entries A adds are always redundant (A stays legal). C is B plus the user-defined abbreviations already required by Q0.2, not a separate option. Whether a standard library of named coherences ships is a later packaging question; any such library must be stated for the kernel's side condition and type ≡ (chapters 2–3), and automatic coherence insertion (§0.5) removes the need to name associators and unitors at use sites.

**Q1.3. How pasting contexts are presented.** The kernel takes a context and checks `⊢ps`.
- *Option A: contexts written out.* Uniform with ordinary contexts; the user must list variables in the canonical order.
- *Option B: Batanin trees or a bracket syntax*, from which the context is generated. Can never produce a non-pasting context, so (ps) never fails; needs a second notation.
- **Decision: Option A′, an ordinary context in any dependency-respecting order.** The elaborator puts Δ in the canonical order, which is unique because a pasting diagram has no nontrivial automorphisms, and reports why a context is not a pasting diagram when it is not. Context syntax is needed anyway for diagrams and hypotheses, so a tree notation would be a second notation for one use; A's fixed order is busywork the system can do.

## Chapter 2. The lax core L

**Q2.2. How a horizontal composite across objects is written.** The kernel has no horizontal composite; there are two layerings, ∂⁻τ (later factor first) and ∂⁺τ (earlier factor first), related by the directed interchanger from ∂⁻ to ∂⁺.
- *Option A: no notation; the user writes the layering they mean.* Nothing hidden; every composite of transformations across objects is written twice as long.
- *Option B: one infix operator elaborating to the ∂⁻-layering.* From ∂⁻, every other layering is reachable by a derivable cell, so a user never needs the other layering's inverse. Proposed in `notes/invertibility-markings.md` §6.2.
- *Option C: one infix operator elaborating to the ∂⁺-layering.* Nothing is reachable from it without a pseudo hypothesis; matches the reading "earlier factor first".
- *Worked example.* For an element arrow f (earlier) and a transformation α (later), A writes `α_x ; Gf` or `Ff ; α_y` explicitly; B's `f ⋆ α` means `α_x ; Gf`, and the naturality cell goes out of it; C's `f ⋆ α` means `Ff ; α_y`, and the naturality cell comes into it.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B (the ∂⁻-layering). From it every other layering is reached by a derivable cell with no hypothesis; under C the same step needs `ps` (`checker/vignettes/10-surface.ktt`). Explicit layerings stay writable.

**Q2.3. How a failed side condition is reported.** The kernel's answer is a boolean.
- *Option A: report "not admissible".* Cheapest; useless to a person.
- *Option B: report the two strict images and their supports.* Useful: supports are readable sets of tuples; Gray supports are integer chains, so a printer can show them directly.
- *Option C: report the nearest accepted type* (for example, "the reverse direction is accepted"). Most helpful for the common error of a reversed interchanger; needs a search over candidate types.
- **Decision (evidence: `notes/surface-decisions.md`):** B and C together, with definitions folded back to the names the author wrote (K6). The checker's report prints the type as written, both supports by their maximal cells, which clause failed, and whether the reversed type is accepted. The general "nearest accepted type" search is not adopted.

## Chapter 3. Invertible cells

**Q3.1. Where marks are written.** *(The surface keeps marks as attributes on declarations. The elaborator turns `inv`, `ps` and `grpd_k` on a declaration into the entries of §3.2 and §3.4, and writes an element of Inv at each use, by the lemmas of §3.3. The user never has to write ≡; `notes/kernel-without-marks-rules.md` §6.)* The kernel has no defaults: every hypothesis of invertibility is an entry of the context, and everything else is derived by §3.3.
- *Option M0: the user writes every mark the rules need,* including `inv` on derived cells. Nothing is inferred; far more annotation (≥ 6 marks for an adjunction).
- *Option M1: marks only on declarations* (`ps`, `inv`, `grpd_k`), everything else derived by §3.3. One mark per pseudo structure cell. Forgetting a mark makes a proof fail to check, which is visible.
- *Option M2: pseudo by default.* Every declared 2-cell is ps* unless written `lax`. Saves one mark per pseudo structure cell and costs one per lax cell. Forgetting `lax` silently proves a weaker theorem, about pseudo transformations only.
- *Counts from `notes/invertibility-markings.md` §6.1* (annotations written by the user):

| Example | P | M0 | M1 | M2 |
|---|---|---|---|---|
| Lax transformation and naturality | ~5 steps | 0 | 0 | 1 |
| Pseudo transformation and naturality | 0 | ≥ 2 | 1 | 0 |
| Composite of 3 pseudo transformations | 0 | ≥ 5 | 3 | 0 |
| Adjunction (η, ε, two triangles) | 2 | ≥ 6 | 4 | 2 |
| Monad (η, μ, three coherences) | 3 | ≥ 8 | 5 | 3 |
| Ring object (+, ·, ~8 witnesses) | 8 | 8+ | 1 | 1 |
| Lax colimit / Grothendieck construction | heavy | 0 | 0 | one per transformation |

- **Decision (evidence: `notes/surface-decisions.md`):** M1. Simulating M2 over the vignettes (`kcheck --pseudo-default`) accepts 6 negative controls and silently turns 15 lax theorems into pseudo ones, to save 11 of 51 marks. M0 would add a mark for 38 of the 44 uses of (DES), which are on derived cells.

**Q3.2. Whether the surface offers a `pseudo` abbreviation.** The kernel has `ps` as data, and ps* is defined from it (§3.4).
- *Option A: offer `pseudo` as notation for ps on a cell and on the cell variables of its iterated boundaries.* Matches the meaning in P and saves writing the boundary marks; elaborates to the entries for `ps`.
- *Option B: no abbreviation; the user writes `ps` on each variable.* Nothing hidden. Worked example: a pseudo modification m : β ⇛ β′ between lax transformations is declared `ps` in either option, and its naturality cells α ⊗ m are derivably invertible (ledger S47). Under A, `pseudo` on m would also mark β and β′, which is a stronger hypothesis and a weaker theorem.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B (no abbreviation). No vignette needs boundary marks beside a top `ps`, and the lemmas read `ps` on the top cell only (S47), so A would only weaken statements.

**Q3.3. How object marks are supplied.** The object marks are `grpd_k` and `trunc n`. Whatever the surface does, the kernel context it produces has the data of every mark as entries, so a mark is always a hypothesis of the statement proved. Files carry no meaning, so no option is a per-file default (chapter 0, §0.1).
- *Option A: per object declaration* (`(C : ⋆)^{grpd_1}`). Precise.
- *Option B: the surface infers the weakest marks a proof needs* (§0.5 allows inferring marks). It writes each inferred mark into the elaborated context, and the user can ask to see it. Nothing is assumed that the proof does not use. Inference has to be decidable; it needs no conservativity proof, since the kernel checks the declaration in the elaborated context with the inferred marks (§0.5). An error appears only when a needed mark contradicts a declared one.
- *Option D: sections.* A delimited block `begin S … end S` declares assumptions (variables with their marks) once. Each declaration inside is elaborated with those assumptions prepended to its context, and after `end S` it is stated with them as ordinary hypotheses. A section is explicit syntax with a visible scope, so it is compatible with files carrying no meaning (§0.1), and its elaboration is context extension, so conservativity is immediate. Design point: whether a declaration receives every section assumption or only those its statement and proof use (the Coq-style choice, more general by §0.4). With used-only scoping, D composes with B, which can further weaken the marks of the variables used.
- *Worked example.* A lemma that a lax transformation into C is pseudo needs C `grpd_2` (by use_k). Under A, the author writes `(C : ⋆)^{grpd_2}` in the lemma. Under B, the surface infers it and shows it in the elaborated statement. Under D, the author writes it once in a section, and a second lemma in the same section that uses no invertibility at C is still discharged with the mark unless D is combined with B.
- *Comparison by generality (§0.4).* A statement is more general the fewer marks its context carries. A is as general as the author's care. B is the most general by construction. D with used-only scoping drops unused assumptions but keeps every declared mark on the ones used, so on its own it sits with A.
- *What B needs.* The object marks form a lattice ordered by the passages of §3.2, and every lemma is monotone in the marks, so the assignments that make a proof check form an up-closed set and its minimal elements are computable, though naively exponential in the number of objects.
- **Decision (evidence: `notes/surface-decisions.md`):** A plus D with used-only scoping, with B used only as a lint and an on-request report, not as inference. Measured with `kcheck --infer-marks`: 15 of the 20 vignette checks that need marks have between 2 and 6 incomparable minimal assignments, so there is no weakest marking for B to infer, and the choice among them would be the author's theorem. `kcheck --lint-marks` finds no written mark in the vignettes that can be dropped or weakened. Sections are implemented in the checker (`section S (…) … end S`).

## Chapter 4. Context checking

**Q4.1. Whether the user sees ⊢hpol.**
- *Option A: never.* The elaborator tries the base rules, and if they fail it builds a resolution silently. Nothing to learn; presentation sizes can jump without explanation.
- *Option B: as an optional annotation* the user can write to assert the fast path, with an error if it does not derive. Lets an author pin presentation size; one more concept.
- *Option C: as a report only.* The elaborator states which path it took for each limit. Explains sizes without adding syntax.
- **Decision (evidence: `notes/surface-decisions.md`):** Option C (report only). By §4.4, ⊢hpol is outside the kernel and never changes what is derivable, so an annotation (B) would assert something no rule reads. Tested with 2-dimensional diagrams in the checker: each such base gets a report line naming the ⊢hpol rule or why none applies, with no verdict change (`checker/vignettes/14-diagrams.ktt`; `notes/kernel-checker.md` K13).

**Q4.2. How bases are written.** The kernel takes any well-formed context.
- *Option A: as contexts.* Uniform with the rest of the kernel; a base such as μ : a · a ⇒ a needs the composite a · a written as a coherence term.
- *Option B: as polygraph presentations* (generators with source and target words), elaborated to contexts. Closer to how ordinary diagrams are drawn; needs a word-to-term elaborator that chooses bracketings, and different bracketings give different (equivalent) contexts.
- **Decision (evidence: `notes/surface-decisions.md`):** Option A (contexts). With named coherences (Q1.2) a context reads as a presentation, the name fixing the bracketing (`10-surface`, the monoid-shaped context), and Q0.3's insertion connects bracketings. Tested with 2-dimensional limit diagrams (`checker/vignettes/14-diagrams.ktt`): the bracketing written in a diagram 2-cell's boundary determines its legs' types, through the cone's extension to paths (chapter 5, §5.4.2).

## Chapter 5. Derived constructions

**Q5.1. Whether derived constructions are visible as names or only as elaborator output.**
- *Option A: named operations* (`nat c Y`, `cone Γ`, `cyl Γ`), elaborated to the algorithms' output. Readable; the user must know which construction exists for which context class.
- *Option B: invisible.* The elaborator fills a missing naturality cell or comparison whenever the user writes a hole whose type it can solve with RC. Least writing; error messages must explain a failed RC call (for example, a context with a loop).
- *Option C: both.*
- **Decision (evidence: `notes/surface-decisions.md`):** Option C (both). Names already exist as user abbreviations (Q1.2), and the filler implements automatic insertion for the coherence fragment, one of Q0.3's two open options. Under S62 a hole-filler is an untrusted producer whose output is re-checked. Built in `checker/` (`notes/surface-producers.md`): a hole `?` is filled by one coherence, by a named one, or by β on paths, and every derivable cell of the checker's vignettes that can have a type fills as a hole.

**Q5.2. How much of the generated term the user sees.** RC terms have no elementary size bound and raw canonical Gray terms are superpolynomial.
- *Option A: show the term.* Honest, but unreadable beyond dimension 3.
- *Option B: show only its type, and store the term* behind a name, as a proof assistant stores a tactic's proof term. Readable; requires the checker to accept stored terms by reference, which is a surface feature (sharing), not a kernel one.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B. Measured by K1 (`notes/kernel-checker.md`): the checker takes definitions by reference at no trust cost.

## Chapter 6. Limits and representables

**Q6.1. Element notation.** Same as Q0.2: `x : ⊤ → C` (kernel) or `x : C` (elaborated). The choice decides whether lax naturality at elements is visible in the notation. **Decision (with Q0.2): kernel form, `x : ⊤ → C`.**

**Q6.2. How diagrams are given to `lim`.**
- *Option A: a base context and a substitution,* as in the kernel. Uniform; the user writes the base context once per diagram shape and reuses it.
- *Option B: named shapes* (`pullback f g`, `equalizer f g`, `comma f g`) elaborated to bases with markings. Familiar; each name hides a marking choice, so the reader must know that `comma` marks one leg.
- **Decision (evidence: `notes/surface-decisions.md`):** Option A, with named shapes as user abbreviations. `04-limits` defines `pb`, `pbmap` and `comma` as `let`s, and each one's marking is visible at its single definition.

**Q6.3. Whether lax is the default marking.** The kernel has no default: an unmarked variable is lax.
- *Option A: lax unless marked* (kernel reading). Most general; every ordinary pullback must mark both legs.
- *Option B: pseudo unless written `lax`.* Ordinary limits need no marks; forgetting `lax` silently computes the pseudo limit, a different object. Parallel to Q3.1's M2.
- **Decision (evidence: `notes/surface-decisions.md`):** Option A (lax unless marked). Pseudo by default flips the vignette's comma negative control and saves 3 marks across the files.

## Chapter 7. Free objects

**Q7.1. How free objects are named.**
- *Option A: by their context*, `⟦x : ⋆, s : x → x⟧`. Exactly the kernel; long names for common objects.
- *Option B: by declarations*, `object N := free (x : ⋆, s : x → x)`, elaborated to ⟦…⟧ and the generic diagram. Readable; the user must know that two declarations of the same context are equivalent but not equal objects.
- **Decision (evidence: `notes/surface-decisions.md`):** A, named by a user abbreviation (`let N := Mu{…}`). Two declarations of the same context, with different variable names, are the same kernel object, not merely equivalent ones (`10-surface`: `id(Nat1) : Nat1 -> Nat2`). So B's stated cost does not arise, and B's readable name is A with `let`.

**Q7.2. How lifts are written.** LIFT₀ produces ⟨σ⟩ and β_σ; higher LIFT produces cells with invertible comparisons.
- *Option A: explicit* `lift σ` and `lift-cell σ`. Nothing hidden; every use of a universal property writes both.
- *Option B: pattern-matching notation* (define a map out of ⟦Γ⟧ by giving its values on generators), elaborated to ⟨σ⟩, with β_σ inserted where a computation needs it. Reads like recursion; every elaborated β_σ is an invertible cell the user did not write, which matters when lax and pseudo comparisons are mixed.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B (pattern matching, with β inserted); explicit `rec`/`beta` stay writable. Every β has type ≡, including β on a lax cell constructor (`10-surface`, the directed loop), so an inserted β never changes a statement, just as with Q0.3's inserted coherences. Built in `checker/` (`notes/surface-producers.md`): `match B { op => value | … }` elaborates to rec, and computation cells are holes filled by β on paths.

## Chapter 8. Closed structure: the Gray biclosed rules

**Q8.1. How multimaps are written.**
- *Option A: as in the kernel,* `t : (X₁, …, Xₙ ▸ Z)`. Exact; unfamiliar.
- *Option B: curried function types* `X₁ → … → Xₙ → Z`, elaborated by the rows. Familiar; hides that the inputs are tensored, not producted, and that the order of inputs is the order of time.
- *Worked example.* A lax transformation between F, G : B → C is `α : (B, ⟦D¹⟧ ▸ C)` in A, and `α : B → ⟦D¹⟧ → C` in B; in B the user must learn that swapping the two arguments gives an oplax transformation.
- **Decision (evidence: `notes/surface-decisions.md`):** Option A (`(X₁, …, Xₙ ▸ Z)`), by Q0.1's principle (align the surface with the kernel). B makes swapping two arguments silently turn lax into oplax. Tested in `checker/vignettes/15-multimaps.ktt`: `(B, D1 |> C)` and `(D1, B |> C)` are distinct types; the rows curry the lax one to `D1 -> B\C` or `B -> C/D1`, and asking for it at `D1 -> C/B` is a type error naming both types (`notes/kernel-checker.md` K14).

**Q8.2. Which residual names the user sees.**
- *Option A: A\C and C/A* (kernel). Short; the side of the slash encodes lax versus oplax, which is easy to misremember (the hazard of `notes/conventions.md` §3.2).
- *Option B: `Fun^lax(A, C)` and `Fun^oplax(A, C)`.* Self-describing; longer.
- **Decision (evidence: `notes/surface-decisions.md`):** Option A (`A\C`, `C/A`). Under Q8.1 A the slash is read off the input list (A leftmost or rightmost), so it encodes position, not orientation. Users may define `Fun^lax(A, C) := A\C`. Tested: the checker prints residuals positionally in every error, so a lax/oplax mix-up shows as `B -> (C/D1) against D1 -> (C/B)` (`15-multimaps`).

**Q8.3. Whether currying is explicit.** `c` and `ε` of the rows are explicit terms.
- *Option A: explicit* `curry`, `uncurry`. Every use is visible.
- *Option B: implicit,* inserted by the elaborator at type mismatches between (Φ ▸ A\C) and (A, Φ ▸ C). Convenient; every inserted ε is an invertible cell the user did not write.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B (implicit), with `curry`/`uncurry` still writable. The inserted cells are invertible: with (LAM-inv) the η/Λ pattern is derivably `inv` (`09-lam-inv`), so this is the same kind of insertion as Q0.3. The insertion point is fixed by the types. Tested: implicit currying runs in the checker as an untrusted producer (c or r(x), several steps when needed, each re-checked) and never moves a shape input past an input (`15-multimaps`, negative controls; `notes/kernel-checker.md` K14).

## Chapter 9. Ordinary mathematics

**Q9.1. Whether `trunc n` is written or inferred.**
- *Option A: declared only* (T-var), everything else derived by the closure rules. Visible; a missing declaration is a type error.
- *Option B: inferred for every object built by limits, homs, coproducts and INIT instances,* with declarations only for variables. Less writing; inference must run the closure rules eagerly on every object.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B (inferred for formers, declared for variables). The checker already runs (T-lim) and (T-init) on every object, in milliseconds per file.

**Q9.2. How INIT instances are introduced.**
- *Option A: as a signature* (`μ(X, z : ⊤ → X, s : X → X)`, with rec and the uniqueness cells of §9.3). No new syntax; the user sees the context that the kernel checks.
- *Option B: a declaration form* (`inductive N | zero | succ N`) elaborated to the signature and INIT's terms. Familiar; the elaborator owns the translation, and errors about the conditions on signatures must refer back to the declaration.
- **Decision (evidence: `notes/surface-decisions.md`):** Option A (a signature, named with `let`). Of the vignettes' four initial models, only ℕ fits `inductive N | zero | succ N`; ℤ, S and S¹ need marks or cell constructors, which is context syntax again.

**Q9.4. Whether the filler tactics run automatically.**
- *Option A: on request* (`fill`). Predictable cost.
- *Option B: at every hole whose type is a parallel pair with the same normal form.* Least writing; a failed fill must be reported in terms of normal forms, which the user may not recognise.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B (automatic at holes whose two ends have the same normal form). The globular filler is certified total on that class (`FillTotal.fill-ok`), so an automatic fill never fails where `fill` would succeed. A failure prints the two normal forms with definitions folded. The marked filler is not pursued (F4c). Built in `checker/` as the hole filler (`notes/surface-producers.md`).
