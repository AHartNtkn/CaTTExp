# Uniform L: the studied alternative to the two-tier kernel

*Archived 2026-12-16 (thread "Switch the kernel to two-tier L"). Until this date the spec took **uniform L** as the kernel: directed interchange at every level, also inside an object, decided in the free object F_V(Δ) of the least admissible theory V, with the object marks `iord`, `split_F` and `ord`. On 2026-12-16 Anthony switched the kernel to **two-tier L**, because the reference model 𝒦 = ∞-Cat_lax has ordinary ω-categories as objects. Each hom Fun^lax(B, C) is an ordinary ω-category, so directed interchange lives only across objects (`pseudo-vs-gray.md` §3). Uniform L is therefore not forced by 𝒦. It describes models outside the intended one, and none of its extra derivability is used by the project (`kernel-uniform-vs-two-tier.md` §1–§8 and the thread's answer of 2026-12-16).*

*Uniform L is kept as mathematics. Its results (V, its admissibility and decidability, the forced lift, the split family, (COH-ord), the mark exactness results) stay true, and the relation to the kernel is exact: two-tier L is uniform L with every object `ord` (`kernel-uniform-vs-two-tier.md` Proposition 1). Below is the spec text as it stood on main at the time of the switch: chapter 2 in full, then chapter 3 §3.6. It is history and is not maintained.*

---

## Chapter 2. The lax core L

The lax core keeps all of chapter 1: the same syntax, the same judgments, the same `coh` rule. It changes **only the side condition** of `coh`.

**What the side condition is.** It is a finite combinatorial test on the coherence's own pasting context Δ and type A. Either t and u name the same cell and each uses every variable of Δ (a coherence), or a cell of the right shape, using every generator of Δ, runs from t to u (an operation). Plain CaTT's test treats interchange as an equation. L's treats it as a directed step.

**Where "strict" enters, and where it does not.** To decide the test, the checker needs a finite description of all the cells a pasting shape has. It uses the free object F_𝕋(Δ) of a strict theory 𝕋 on Δ: finitely many generators with explicit boundaries, in which equality and reachability can be computed. That is the only role of strict structure. It is a **decision device**: nothing in the ambient 𝒦, its objects or the kernel's judgments is strict, and the kernel has no definitional equations (§0.3). The test is trusted because of the soundness theorems in §2.2, which interpret every accepted coherence in weak models (oriented (∞,ω)-categories), not because anything is strict. This is safe only on pasting contexts, which have no loops and no parallel generators, so their free strict and free weak objects agree. General diagrams are never read through a strict object (chapter 4).

**The three versions, on one example.** Take the pasting context Δ of two whiskerable 2-cells: objects x, y, z, 1-cells f, f′ : x → y and g, g′ : y → z, and 2-cells α : f ⇒ f′ and β : g ⇒ g′. In the ambient 𝒦, x, y, z are ω-categories, f, g are functors and α, β are transformations. There are two ways to compose α and β, "β first" (f◁β);(α▷g′) and "α first" (α▷g);(f′◁β). The three versions differ in what the side condition says about a cell between them.

- **Plain CaTT, written P** (chapter 1). The side condition is Finster–Mimram's *variable check*: a coherence of type t → u is accepted if t and u each use every variable of Δ, or if t uses exactly the variables of Δ's source boundary and u those of its target boundary (chapter 1, §1.4). Interchange is an equation here, so the two composites are the same cell, and coherences between them are accepted in both directions and are invertible. In 𝒦 this means α and β commute up to an invertible cell: transformations are pseudo. The device that decides the check is the free strict ω-category ν(λΔ) on Δ.
- **Two-tier L.** The side condition is the *crossing-aware check*. When a cell in the hom 𝒦(x, y) and a cell in 𝒦(y, z) are composed across the object y, swapping their order is a **directed** step, the interchanger χ_{α,β} : (f◁β);(α▷g′) → (α▷g);(f′◁β). So the coherence from "β first" to "α first" is accepted and the reverse is rejected: transformations are lax, and χ is their naturality cell. Inside one hom, where cells compose within a single object's hom, interchange stays an equation, as in P. Hence "two tiers": directed across objects, strict within a hom. Its device is the free Gray-enriched category 𝔉(Δ), whose homs are Gray tensors (§2.5). The implemented checker runs this version with a stronger coherence clause (§2.5).
- **Uniform L.** The crossing-aware check at **every** level, also inside a hom. For two 2-cells a, b composed inside one hom, swapping them is again a directed step, so Eckmann–Hilton becomes a pair of directed cells b ∗ a ⇛ a ∗ b and a ∗ b ⇛ b ∗ a, not inverse to each other (§2.3, example (c)). This is **the kernel**. Its device is the free object F_V(Δ), where V is the least theory in which every interchanger is a directed cell; the split laws are imposed on crossings landing in objects marked `split`, and the inner letters landing in objects marked `ord` are set to identities (§2.3).

| Version | Side condition | Decided in | Role |
|---|---|---|---|
| **uniform L** | crossing-aware at every level | F_V(Δ), with `split` and `ord` marks applied | **the kernel** (§2.3) |
| **two-tier L** | crossing-aware across objects, an equation within a hom | 𝔉(Δ) | the implemented checker, with a stronger coherence clause (§2.5) |
| **plain CaTT (P)** | variable check, interchange an equation | ν(λΔ) | the reference instance of chapter 1 (§2.2) |

Each row's free objects map onto the next row's, so (§2.6) every derivation in a row above is a derivation in the rows below. Uniform L accepts the fewest coherences and has the most models; P accepts the most. That is the precise sense in which uniform L ⊂ two-tier L ⊂ P.

### 2.1 Notation

- Every pasting context decomposes uniquely as a wedge of suspensions Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ, with objects a₀, …, aₙ. Θᵢ is the pasting context of the cells in the hom from aᵢ₋₁ to aᵢ.
- For a strict theory 𝕋 (one of the devices in the table above), **F_𝕋(Γ)** is its free object on Γ, the decision device. Every term t over Γ has a **combinatorial image** ⟦t⟧_𝕋, a cell of F_𝕋(Γ), defined by induction: a variable goes to its generator, and a coherence goes to the cell its side condition provides (§2.3), transported along the map of free objects its substitution induces (requirement 5 below).
- **supp(c)**, for a cell c of ν(λΓ) or 𝔉(Γ), is the downward-closed set of Steiner basis elements used by c and by its iterated boundaries. Support is always measured in these **finite** Steiner bases. It is never measured in the expanded basis of F_{V+S}(Γ), which is infinite already on Σ[2] ∨ Σ[2] (lax r10 (K45)/(K50)).
- **π** is the requirement-4 projection F_{V+S}(Γ) → 𝔉(Γ), which makes every interchanger along a k-cell with k ≥ 1 an identity. For ν and 𝔉 themselves, π is the identity.
- Composition order is diagrammatic, and composition across objects is 𝒦(a, b) ⊗ 𝒦(b, c) → 𝒦(a, c) in execution order (`notes/conventions.md` §1, §4).

### 2.2 The side condition, in one form for every row

**Rule.** The `coh` rule of chapter 1, §1.4, with the following test on (Γ, t →_A u). It has two clauses. The coherence clause has Finster–Mimram's shape: t and u use every variable of Γ, and they name the same cell. The operation clause asks for a cell from t's image to u's image that uses every generator of Γ.

```
SC_𝕋(Γ, t →_A u)   :⟺   (coherence)  ⟦t⟧_𝕋 = ⟦u⟧_𝕋  and  Var(t : A) = Var(u : A) = Var(Γ)
                     or   (operation)  F_𝕋(Γ) has a cell  c : ⟦t⟧_𝕋 → ⟦u⟧_𝕋  whose projection π(c)
                                       has full support:  for 𝕋 = ν, 𝔉, in the whole Steiner basis
                                       (of ν(λΓ), resp. 𝔉(Γ));  for 𝕋 = V (and its quotients, §2.3), generator support,
                                       i.e. supp π(c) contains every generator of Γ.
```

Var is Finster–Mimram's syntactic set of variables used by a term and its type (chapter 1, §1.4). On derivable terms over a pasting context it is the set of variables in the closed support of the projected image π⟦t⟧, and it is a pasting sub-context (`notes/lax-sc-completeness.md` Lemma 4.2). The coherence is in the **coherence case** if the coherence clause holds, and in the **operation case** otherwise. By Lemma 2.2.1, in ν and 𝔉 the operation case is π(c) = τ_Γ. In V + S it is wider: π(c) can be any cell of 𝔉(Γ) that uses every generator, for example the image of the binary join below.

*Why generator support in the V + S row* (`notes/design-decisions.md` §5.9–§5.10, ledger S11). With the whole basis, the V + S row would lose a canonical coherence. On L = ΣD² ∨ ΣD², the binary join h(A, B) : BCA → ABC is a degree-4 cell of F_{V+S}(L), forced on its arity. Its projection uses A and B but not the degree-5 basis element A ⊗ B, so it is neither τ_L nor an identity. No cell built from basis-support heads reaches ABC from BCA (uniform-primitive-generation r1, verified; reachability on the cited six-schedule graph is **Agda-checked**, `Uniform/JoinInterval.agda`, `no-ABC`; the graph, and the supports of its cells (A and B, never A ⊗ B), are cited inputs). So the type BCA → ABC, whose faces are term images, would be uninhabited. With generator support the head is forced, with value h (`GenSupport.h-forced`), and the rule is inhabitation complete: every type between term images that F_{V+S} inhabits is inhabited by a term (`notes/lax-sc-completeness.md` Theorem 6.3, on paper, from forced-inhabitation Q1). The ν row is unchanged, since there generator and basis support agree. The 𝔉 row keeps basis support, because it has no forcedness condition: with generator support, both layerings βα and αβ on ΣD¹ ∨ ΣD¹ would pass as cells f;g → f′;g′.

For 𝕋 = ν the image equality is automatic: two parallel terms that use every variable both have full support in ν(λΓ), so they are equal by support-determines-cells. So the ν row is exactly plain CaTT's variable check. For 𝔉 and F_{V+S} the image equality is a real condition, and it is what keeps interchange directed: "β first" and "α first" use the same variables but have different images (example (a)).

**Interpretation of the coherence (the forced lift).** For ν and 𝔉, c is unique by support-determines-cells, and it is the interpretation. In F_{V+S}(Γ) it need not be unique: distinct cells can share a Gray image and stay unconnected even after every inner letter is inverted (the loop H against 1_w on Σ[2] ∨ Σ[2]; the strip routes u, v of §2.3 (b) without the left split; ledger E13). The rule therefore carries one more condition for 𝕋 = V + S:

```
(forced)  all simple witnesses have the same value.
```

A *witness* is a path of letters ⟦t⟧ → ⟦u⟧ in F_{V+S}(Γ) that satisfies the clause above (its projection has full support, or it is the empty path in the coherence case). It is *simple* if it visits no vertex twice. The head is accepted iff a witness exists and (forced) holds, and the coherence is interpreted by that common value c_{Γ,A}. Every witness yields a simple one by cutting out cycles: a cycle projects to an identity of the loop-free 𝔉(Γ), so it adds no support. For ν and 𝔉, (forced) always holds, so the P and two-tier rows are unchanged.
- In the coherence case the only simple path ⟦t⟧ → ⟦t⟧ is the empty one, so (forced) holds and c is the identity, whatever loops ⟦t⟧ carries.
- In the operation case (forced) is a real condition. Example: the strip head of §2.3 (b) is rejected when C is neither `split` nor `ord`, because u and v are both simple witnesses. Both cells remain terms: u is coh_ι[A₁ ∗ A₂, B], and v is a composite of two coherences.

**One condition for every row** (ledger S49(h), `notes/vestigial-review.md` §7.4). The forced condition is not a special clause of the V row. The side condition of every row is: *a simple full-support witness exists, and all simple full-support witnesses have the same value*, the unique filler of the head's type in the device, which is Finster–Mimram's reading of a coherence. On the ν and 𝔉 rows it is the same as SC in its path form, because there full-support witnesses with the same endpoints have the same value (support determines cells) and the free objects have no loops. The reduction is **Agda-checked** for any layer with those two properties (`Uniform/ForcedUniform.agda`: `sc⇒forced`, `forced⇔sc`; the two properties are hypotheses there, cited from the support facts above). The restriction to *simple* witnesses is what remains specific. Uniqueness over all witnesses would reject every head whose witnesses pass a vertex with a non-identity loop, the identity coherence included (the loop H), and loops are real in F_V (Lemma F is false). A simple path is the canonical loop-free representative, since every witness shortens to one by cutting cycles, which add no support.

Because substitution never changes a coherence's head, ⟦coh_{Γ,A}[σ]⟧ := σ_*(c_{Γ,A}) is stable under substitution (requirement 5). The value is determined by the free object alone, so every letter-preserving isomorphism of free objects (for example the duality of §2.7) respects it.

*Why not a designated lift.* Accepting every head with a witness and interpreting it by the first shortest witness in an enumeration order would make judgments depend on the order, because the coherence clause compares images built from the interpretations of inner coherences. With u designated, coh(h → coh_ι[A₁ ∗ A₂, B]) is accepted for the strip head h; with v, it is rejected. On a forced head every shortest witness has the forced value, so every derivation of the forced rule is a derivation of the designated rule, whatever the order, with the same interpretation. The forced rule derives strictly fewer cells, so it is the more general rule (§0.4). The comparison with the other options (a canonical choice, the lift as part of the term) is `notes/design-decisions.md` §5.

**Why the test is sound.** Acceptance by the test is justified by interpreting every accepted coherence in models: the reference model 𝒦 and the other models below. The chain, by row:
- *Strict Gray models.* For two-tier L, every derivable term over a pasting context is a cell of the free strict Gray-enriched category, and no term has the reverse interchanger's type. The soundness proof uses the coherence clause at exactly one step, that the two sides have equal images, which is the clause itself read through support-determines-cells. That step is **Agda-checked** for the rule above (`Gray/CohCaseVar.cohV-top`). The full soundness theorem is **Agda-checked** for the implemented checker's rule (`Strict/Soundness.sound-tm`, `Strict/ReverseInterchanger.no-reverse-interchanger`, no hypothesis); its typing instance at the rule above is **Agda-checked** too (`Gray/CohCaseVarSound.soundV`, closure-form operation case; ledger S30). For plain CaTT, soundness in every strict ω-category: **Agda-checked** (`Strict/OmegaSound`, chapter 1, §1.4).
- *Oriented (∞,ω)-categories.* Every oriented (∞,ω)-category in Gepner–Heine's sense, in particular ∞Cat with lax transformations, interprets two-tier L. Operation-case coherences go to lifts of the total cell, coherence-case ones to the invertible cells between parallel cells with equal image; the argument uses only the image equality, not which variables are used. **Proved on paper**: `notes/pseudo-vs-gray.md` Theorem 2, and `notes/lax-sc-completeness.md` §4 for the coherence clause above. Its hypotheses (D)–(F) are discharged from the literature (Campion, arXiv 2311.00205, Ex. 3.2, Cor. 3.5; Chanavat, arXiv 2603.22242, Thm 3.29; Gepner–Haugseng §2.5).
- *Uniform L.* Every accepted uniform coherence translates into a two-tier term whose image is the projection of its value (§2.3 *Semantics*; `notes/lax-sc-completeness.md` Theorem 6.4, on paper), so every model of two-tier L is a model of uniform L.
- *Open ends.* Interpreting a dependent type theory with strict substitution in (∞,ω)-categories needs a coherent choice of composites and coherence cells. This gap is shared with plain CaTT; one direction is done and reconstruction is open (`notes/semantics-gaps.md` §2, (S2′)). For V + S, the interpretation is the forced lift, with no choice involved. Whether the forced heads generate every cell between term images (Lemma F) was open. It is **false** from degree 6 on: a raising-recursion bridge on ΣD⁴ ∨ ΣD⁴ has an unforced head and is reachable by no forced term (`notes/design-decisions.md` §5.7). That bridge is not canonical: its type has a second, unconnected filler. Re-derived on that evidence, the forced lift stands (§5.8). What is open is whether every type the rule can form, and that F_{V+S} inhabits, is inhabited by a term (ledger S11; the bridge's own boundary is the first test).

**Lemma 2.2.1 (agreement with the support form).** For 𝕋 = ν (plain CaTT) and 𝕋 = 𝔉 (two-tier L), SC_𝕋 holds iff one of
```
(operation)  ⟦t⟧ = ∂⁻τ_Γ  and  ⟦u⟧ = ∂⁺τ_Γ,  where τ_Γ is the total cell of F_𝕋(Γ)
(coherence)  ⟦t⟧ = ⟦u⟧  and  Var(t : A) = Var(u : A) = Var(Γ)
```
By support-determines-cells the operation clause is the support condition `supp(t:A) = Supp(∂⁻τ), supp(u:A) = Supp(∂⁺τ)` of `notes/pseudo-vs-gray.md` §3.3, and the coherence clause is `↓supp(t:A) = ↓supp(u:A)` with every variable of Γ occurring in it (`Gray/CohCaseVar.cohCaseV`).

*Proof.* Here π is the identity. The total cell τ_Γ has full support (`Gray/FullSupp.agda`). If c has full support it contains the top generator, so dim c ≥ dim τ_Γ. If dim c = dim τ_Γ then c = τ_Γ by support-determines-cells (`Strict/Recon.b-supp`), which is the operation clause. If dim c > dim τ_Γ then c has no generator in its own dimension, so it is an identity on a full-support cell; then ⟦t⟧ = ⟦u⟧ and both use every variable, which is the coherence clause. Conversely τ_Γ is a cell of the required kind. ∎

**Fullness.** On pasting contexts the rule names every cell. In two-tier L, every cell of 𝔉(Δ) between the images of two derivable terms is the image of a derivable term of exactly that type, so no further side condition on pasting contexts adds a type that is sound in 𝔉 (`notes/lax-sc-completeness.md` Theorem 1, **proved on paper**; its inputs are Lemma 4.2 there, strengthening, and Steiner's generation by atoms). For uniform L, naming every cell of F_{V+S} is impossible for a forced rule (F_{V+S} has proper loops), and the right statement is inhabitation completeness: every type between term images that F_{V+S} inhabits is inhabited by a term. It holds for the (D-gen) rule (`notes/lax-sc-completeness.md` Theorem 6.3, **proved on paper** from forced-inhabitation Q1; the two inputs of its Lemma 6.2 that were argued are proved in §6.2 there).

**Status.** The single form SC_𝕋 is **stated here**. The coherence clause in Finster–Mimram's shape is chosen on the evidence of `notes/lax-sc-completeness.md` §4: it accepts every coherence the full-support form accepted (full support uses every variable), it is sound, and it is complete on pasting contexts, whereas the full-support form rejects a single coherence between two layerings of the same cell (§2.5 example) and reaches that type only through composites. It is how `notes/design-decisions.md` §1.1 describes the rule ("read off the free object F_T(Γ)"), but no note writes it out (ledger S1). Support is read through the projection π because the expanded basis of F_{V+S}(Γ) is infinite on Σ[2] ∨ Σ[2]: measured there, the rule would reject even the composite interchanger (ledger S1). The forced-lift condition is the decision of `notes/design-decisions.md` §5 (ledger S11). Its general properties are **Agda-checked** over any free-object layer (`Uniform/ForcedLift.agda`): uniqueness of the value, the coherence case forced at the identity, agreement with every shortest witness (under the hypothesis CutFull, that cutting a cycle out of a witness leaves a witness, argued on paper for F_{V+S}), and decidability over a finite closed universe of vertices, given decidable equality of values. Lemma F is false from degree 6 on (`notes/design-decisions.md` §5.7), and the forced lift stands on that evidence (§5.8). If a type the rule can form turns out to be inhabited in F_{V+S} but not by a term, the replacement is forced heads plus native letter heads, option (E) there, whose properties are Agda-checked (`LetterHeads`). Lemma 2.2.1 is **stated here** with the proof above, whose two inputs are Agda-checked. On a single hom (n = 1), the 𝔉 instance equals Finster–Mimram's Var condition: **Agda-checked** (`Gray/SingleHom.agda` for the rule level, `Gray/SuppVars.agda` and `Strict/SuppFV.agda` for the term level; ledger E1).

**Source.** `notes/design-decisions.md` §1.1, §5 (forced lift), §5.10 (generator support, on the evidence of `notes/conjectures/answered/uniform-primitive-generation-2026-11-27.md` and `forced-inhabitation-2026-11-27.md`); `notes/pseudo-vs-gray.md` §3.2–3.3, §3.6 (Theorem 2); `notes/lax-sc-completeness.md` §3–4, Theorem 6.3; `notes/semantics-gaps.md` §2; ledger E1, S11, S29, S30.

### 2.3 The kernel: the side condition computed in V, with the marks `split` and `ord`

Throughout, V + S for a set S of laws is V with the laws of S added. The kernel's acceptance reads V and the two **equational** object marks of the coherence's own context, `split` and `ord`, nothing else (below).

#### The theory V

An **admissible** theory is a strict theory on the T₁₂ signature (strict associative and unital composition, an elementary interchanger χ for every pair k < l, naturality cells per varying argument with Leibniz-signed orientation, higher cells between routes) whose free objects on finite pasting diagrams satisfy:

1. an explicit combinatorial description by generators with explicit boundaries;
2. two cells of the same dimension using the same generators, in the expanded basis, are equal;
3. every elementary interchanger exists and its reverse does not;
4. making every interchanger with k ≥ 1 an identity gives the free Gray-enriched category 𝔉(Γ), and making every interchanger an identity gives the free strict ω-category ν(λΓ);
5. closure under substitution of cells for generators.

**V** is the forced base B together with the guarded round-5 equations. On every finite pasting diagram Γ, F_V(Γ) maps generator-preservingly into F_E(Γ) for every admissible E. So a directed cell or an equality exists in F_V(Γ) **iff** it exists in every admissible theory. V is the least admissible theory on pasting diagrams.

#### The split mark

**The laws.** For k ≥ 1, the *left split* at cut k says that the interchanger of a composite left input is the paste of the interchangers of its factors: ι_k(F₁ ∗ F₂, G) equals the paste of ι_k(F₁, G) and ι_k(F₂, G). The *right split* is the mirror statement for a composite right input. **Split** is the family of all of them, left and right, at every inner cut k ≥ 1 and in every degree, for every substitution instance, composites of loops included. (At cut 0 both splits are axioms of the base B, so they are in V.) Both sides of each law are built from inner letters, identities, composition and whiskering only (at degree 4 **Agda-checked**, `Join/SwitchLaws.law-inner`, `Uniform/SplitMarks.Degree4.law-trivial`), so every law of Split holds wherever inner letters are trivial.

**The theory V + Split** (verified researcher answer, `notes/conjectures/answered/inner-split-family-2026-12-14.md`):
- it is admissible in every dimension. The proof is a simultaneous grading in which an inner square I_d(U, V) has charge μ(U)·μ(V), which is additive in each argument, so both splits preserve it;
- equality and reachability in F_{V+Split}(Γ) are decidable, uniformly in Γ and the degree;
- its algebras are exactly the V-algebras whose interchangers are **functorial in each variable at every cut**: composition and the elementary interchangers extend to strict sesquifunctors out of the universal square sesquicategory (answer §9). This is how the interchanger of a Gray category behaves, and how the outer interchanger of V behaves already.

On the suspended 2 × 3 interval F_V has 49 cells and F_{V+Split} has 2. With only the degree-4 left split (right split) there would be 29 (14).

**The marks (a parametric family; ledger S55).** A **schema** of Split is a triple (side, cut k ≥ 1, degree d) together with all its substitution instances. A **selection** F is a set of schemas given by a decidable predicate on triples. Split itself is the full selection.
```
(C : ⋆)^{split_F}    every law of every schema in F holds for the inner crossings in the homs 𝒦(X, C)
split := split_Split
```
The semantics is the reading of chapter 3, §3.6 (ParObsSplit_F), which implies this and is closed under every genuine finite lax limit with any marking, for **every** selection F (`notes/no-go-reexamined.md` §4.4: the observed pairs are all observation words on F-pairs, which are closed under the entry operations for every F).
Entailments: `ord` ⇒ `split_F` for every F (both sides of each law are identities where inner letters are trivial), and `split_F` ⇒ `split_G` for G ⊆ F (decided by comparing the predicates, which the kernel does only for the finite descriptions it is given). A substitution may send a `split_F` variable to any object term on which `split_F` is derivable (chapter 3, §3.2). An unmarked object assumes no split law.

**V + Split(Δ).** For a pasting context Δ with objects a₀, …, aₙ, V + Split(Δ) is the theory generated by V and, for each j, the instances of the schemas of F_j whose crossing lands in aⱼ, where aⱼ is marked `split_{F_j}` (an `ord` object counts as `split`, and an object with several split marks takes the union of their selections). The hom of the crossing is 𝒦(aᵢ, aⱼ). The generated theory also derives the whiskerings of these instances out of their hom, which is sound because composition preserves equalities. When every object a₁, …, aₙ is `split`, V + Split(Δ) = V + Split on Δ.
- *Admissible:* its equations are a set of whole Split schemas restricted by landing object, and the answer's invariant covers every subfamily of Split (answer §10). Substitution closure (requirement 5) needs the selections to be sets of whole schemas, which they are by definition (`notes/no-go-reexamined.md` §4.4).
- *Decidable:* the answer's procedure (§7–8), with each split schema instance I_d(U, V) kept iff its own crossing lands in an object whose selection contains the instance's schema (an instance determines its side, cut and degree, so this is decidable when the selections are; `notes/no-go-reexamined.md` §4.4). The landing object is part of the instance's data (the 0-boundary of its operands), so the filter is decidable at every degree. The whiskerings out of the hom need no separate test, because the procedure's edge set already applies every listed instance under all fixed actions and prefixes and suffixes (answer §7.3 step 5). Argued in house and independently checked, on paper (`notes/design-decisions.md` §12, ledger S48(d)). This covers V + Split(Δ) alone, not V + Split(Δ) together with the inner identities at `ord` objects (the exact mixed row below, E15(a)): those identities break the charge invariant.

**Why a family of split marks, and no other laws** (`notes/no-go-reexamined.md` §3, independent check §4.4; ledger S55). Arbitrary laws cannot be marks. Admissibility of a single Horn law over T₁₂ is co-r.e.-hard (r8), so it is neither decidable nor certifiable by a sound and complete positive certificate system, and admissible law sets are not closed under unions (r9 Response 4). Both obstructions are about arbitrary laws. Inside Split they vanish: one charge invariant proves every selection admissible (answer §10), and a union of selections is a selection. So the split marks are the whole lattice of selections, with `split` as its top. This is the most general version (chapter 0, §0.4). The two degree-4 splits of T₁₂ are not singled out. They are two schemas among the rest (r9 Responses 2–3). Split has a structural description (interchange functorial in each variable) and is self-dual under the duality D_all (§2.7), and D_all sends a selection to its mirror selection. The comparison of options that led to one family is `notes/split-marks-review.md` and `notes/design-decisions.md` §11–12.

**Rule (one rule, U2 of `notes/unified-engine.md` §3; ledger S38).** The kernel's `coh` rule is the rule of §2.2 computed in one free object, read off the coherence's own (possibly marked) pasting context Δ:

```
Δ ⊢ps     Δ ⊢ t →_A u     SC_{F(Δ, μ_Δ^eq)}(Δ, t →_A u)     Γ ⊢ σ : Δ
────────────────────────────────────────────────────────────────────────── (coh)
              Γ ⊢ coh_{Δ, t →_A u}[σ] : (t →_A u)[σ]
```

μ_Δ^eq keeps only the **equational** object marks of a₁, …, aₙ, `split_F` and `ord` (also when entailed, §3.2). F(Δ, μ_Δ^eq) is F_{V+Split(Δ)}(Δ) with the inner letters whose hom lands in an `ord` object set equal to identities. Invertibility marks (`inv`, `iord`, `grpd_k`) never enter acceptance; they act only on the mark judgment (chapter 3), because inverting a generator of a pasting diagram can create loops. The cases:

| Marks on a₁, …, aₙ | F(Δ, μ_Δ^eq) | Decision procedure |
|---|---|---|
| none | F_V(Δ) | below |
| `split_F` on some, no `ord` | F_{V+Split(Δ)}(Δ) | below, with the filtered instances |
| every aᵢ `ord`, or joined to an `ord` aⱼ by 1-generators sent to `inv` cells | 𝔉(Δ) (requirement 4) | the 𝔉 row of §2.2; this is (COH-ord⁺), chapter 3, §3.6, now an instance; exact in the saturated reading (free-model r4 answer, Parts A, B: its Corollary needs every component of the marked-edge graph to meet an `ord` object; a component {a₀} without one is harmless, since no non-identity cell of the free algebra lands in a₀; `notes/ord-recovers-two-tier.md` §7) |
| some but not all aᵢ `ord` (after the closure along `inv` 1-generators) | F_m(Δ): F_{V+Split(Δ)}(Δ) with the inner letters into the `ord` objects set to identities (ledger E15) | **sound sub-procedure:** accept when SC holds in F_{V+Split(Δ)}(Δ), with `ord` counting as `split`; an exact procedure for F_m is ledger E15(a); it combines the split instances with `ord`'s inner identities, which the S48(d) argument does not cover; the split instances at `ord` objects follow from those identities, so F_m = F_{V+Split(O_split)}(Δ)/O_ord (`notes/design-decisions.md` §12) |

The mixed row is not a separate rule. It is the one (coh) rule, decided with each `ord` object read through its entailed mark `split` wherever the exact quotient F_m is not known to be decidable (ledger S49(h)). It becomes exact when E15(a) is settled, and (COH-ord⁺) already makes it exact on every component that meets an `ord` object. The mixed row's sub-procedure is sound for the rule's semantics: every model of the marks factors through F_{V+Split(Δ)}(Δ), so a head accepted there is valid. It may accept fewer heads than the exact F_m test would. The nesting of per-object split-law relations between none and all is Agda-checked on untyped raw degree-4 terms, without V's own equations (`Uniform/SplitMarksPerObject.agda`). σ must respect Δ's marks. With no marked object in Δ, the side condition computes in V, the least admissible theory. There is no setting, no file header and no default: every assumption a coherence uses is a mark in its own context (chapter 0, §0.1).

**Why not a law as a hypothesis.** A declared cell κ : u ≅ v is not seen by the side condition, so its two uses in a three-fold composite are unrelated until the user declares a 6-cell, then a 7-cell, without end (`notes/design-decisions.md` §1.4(c)). A mark acts through the side condition, as `split` and `ord` do, so all of a law's higher coherences come from the oracle.

**Substitution only strengthens.** If every object of Δ goes to an object with at least its equational marks, every selected instance of V + Split(Δ) goes to a selected instance, the identity on letters maps F(Δ, μ_Δ^eq) to the free object of the substituted head and sends cells to cells, so a coherence accepted over Δ stays accepted (for re-marking one context, `SplitMarksPerObject.mark-mono`; for a substitution, on paper). The step from a map of free objects to SC is Agda-checked for any map that sends letters to letters and full supports to full supports (`Uniform/Rule.agda`, `Transport.sc-map`). On the grid layer the comparison maps are checked (`Grid.nf-compare`).

**Side condition and decision procedure.** SC_{V+S}(Δ, t →_A u) is decided as follows.
1. Compute ⟦t⟧ and ⟦u⟧ in F_{V+S}(Δ) (normal forms by rank increments; r9 (K65), r10 Response 1).
2. Decide whether ⟦t⟧ = ⟦u⟧. If so, check Var(t : A) = Var(u : A) = Var(Δ); if that holds, this is the coherence case.
3. Otherwise search for a path ⟦t⟧ → ⟦u⟧ in F_{V+S}(Δ) whose projection π(c) has generator support in 𝔉(Δ) (every generator of Δ in supp π(c)).
   - **No length bound is used.** Paths in F_{V+S}(Δ) are not bounded by their endpoints: some free objects have loops. Examples are the loop H of V at degree 4 on Γ_{2,2}, which has pairwise distinct powers, and a positional self-loop at degree 5 on the 2 × 2 grid in T₁₂ (ledger S14). Both are whiskered binary interchangers (the second is the suspension of H), not elementary interchangers, so neither contradicts requirement 3 or the directedness theorem (K49) (`design-decisions.md` §1.7).
   - **What is finite** is the set of vertices. At fixed lower faces and weight there are finitely many vertex normal forms (K58), and the native generating steps between them are finitely many and listable (r10 Response 3).
   - The support of a composite path is the union of its steps' supports. So search breadth-first over pairs (vertex, support accumulated so far in 𝔉(Δ)). This state space is finite, since supports are subsets of the finite Steiner basis of 𝔉(Δ). Accept when the target ⟦u⟧ is reached with full accumulated support.
   - Reachability in a finite closed universe is decidable without a length hypothesis: loop removal plus pigeonhole, with breadth-first saturation proved exact. It is Agda-checked in `Uniform/FiniteGraph.agda` (PR #380). The search over pairs is Agda-checked for any layer with finite closed universes (`Uniform/RuleFin.agda`, `DecideFin.sc?`), and `Uniform/KernelDec.agda` runs the kernel over it.
   - **Forced-lift check.** Paths of length at most the number of vertices are enumerated, the simple witnesses among them are kept, and their values are compared in F_{V+S}(Δ) (equality is decidable). The head is accepted iff that list is nonempty and all its values are equal. A simple path has no more steps than there are vertices, so the enumeration is complete. This is Agda-checked for any layer with a finite closed universe and decidable equality of values (`Uniform/ForcedLift.agda`, `DecideForced.forced?`).

Equality and reachability in F_{V+S}(Γ) are decidable for every law set S, in every dimension, uniformly in Γ, the degree and S, and the comparison maps between law sets are computable (r10 Response 3, by breadth-first search over the finite vertex list). No bound on path length is used, since some free objects have loops (ledger S14). The abstract step is `Uniform/FiniteGraph.agda`, reachability in a finite closed universe. `Join/BoundedReach.agda` (`Reach.Bounded.reach?`) applies only to loop-free layers.

**Cost.** Decidable is not cheap. The problem is P-hard; shared reachability is coNP-complete already on a fixed grid; a uniform 2-EXPSPACE bound holds; equality is polynomial for structural terms, on two-row grids in each fixed degree, and for exponential-width schedules (r10 Responses 3–21). A polynomial algorithm on arbitrary shared terms is open (ledger E9, E12). None of this changes the rule.

**Example (a): the interchanger, with any marks.** Δ = ΣD¹ ∨ ΣD¹: α : f ⇒ f′ : x → y and β : g ⇒ g′ : y → z.
- `coh_{Δ, (f◁β);(α▷g′) → (α▷g);(f′◁β)}` is accepted whatever the marks. Its cell is the elementary interchanger χ_{α,β}, which is the lax naturality cell when β is a transformation and α an arrow of an element.
- The reverse, `coh_{Δ, (α▷g);(f′◁β) → (f◁β);(α▷g′)}`, is rejected whatever the marks: requirement 3 for every admissible theory, and in the Gray quotient no term at all has that type (below).
- There is no horizontal composite: a cell from f ; g to f′ ; g′ has hom-dimension 1, so it cannot use the generator α ⊗ β, which has hom-dimension 2, and no such cell has full support.

**Example (b): the strip, where the marks matter.** Inside a hom, take composable inner cells A₁, A₂ and a cell B in interchange position (the strip C_{2,1}). Let u = ι(A₁ ∗ A₂, B), the direct inner crossing, and v the paste of ι(A₁, B) and ι(A₂, B). (This is the inner strip, not the outer W-strip: W is the outer lift, and the W-strip stays distinct under every mark short of `ord`, ledger E13.) Let C be the object the strip's hom lands in.
- C neither `split` nor `ord`: ⟦u⟧ ≠ ⟦v⟧ in F_V and neither reaches the other, so neither `coh(u → v)` nor `coh(v → u)` is accepted. In the tagged model of (K44) they really differ. Marking C `iord` does not change this, because `iord` never enters acceptance.
- C `split` (or `ord`): u = v is an instance of Split landing in C, so ⟦u⟧ = ⟦v⟧, and both use every variable, so `coh(u → v)` and `coh(v → u)` are both accepted, in the coherence case, and are invertible.
- The law cannot be added as a declared cell instead: a declared cell κ : u ≅ v is not seen by the side condition, so its two uses in a three-fold composite are unrelated until the user declares a 6-cell, then a 7-cell, without end (`notes/design-decisions.md` §1.4(c)).

**Example (c): inside an object.** In one object C, take two 2-cells of C composable along a 1-cell (the context Σ(ΣD¹ ∨ ΣD¹) placed in the hom 𝒦(X, C)). Uniform L gives a directed interchanger one dimension up, as for transformations across objects; two-tier L and P make it invertible. Directed Eckmann–Hilton is therefore a pair of directed cells b ∗ a ⇛ a ∗ b and a ∗ b ⇛ b ∗ a, not inverse to each other, and it is invertible only with C marked `iord` or `ord`, or with C marked `split` and one input `inv` (chapter 3, §3.6 Example (a)). The rule-level computation is checked by evaluation (`Uniform/NoSplitMarks.agda`, `ehK-iord`, `ehK-ord`, `ehK-both-inv`; with the split mark, `Uniform/SplitMark.agda`, `ehS-a`, `ehS-b`). The run on the actual F_V waits for the uniform checker (ledger S3).

**Semantics.**
- **Admissible theories.** A coherence over Δ holds in every algebra of an admissible theory in which the objects assigned to Δ's `split` objects satisfy Split in the homs into them and those assigned to `ord` objects have trivial inner letters: each selected instance lands in a marked object, where it holds, and the inner letters into `ord` objects are killed, so the algebra's map out of F_V(Δ) factors through F(Δ, μ_Δ^eq) and through the mixed-row device. This is the factorization argument of (COH-ord), proved on paper (`notes/design-decisions.md` §1.9). In particular a coherence over an unmarked context is valid in every admissible theory.
- **Gray-enriched models.** By requirement 4 every cell of F_{V+S}(Γ) projects to a cell of 𝔉(Γ). An accepted head need not project to an accepted two-tier head: π(h) for the binary join is neither τ_Γ nor an identity. Instead each accepted head with value c is **translated** into a derivable two-tier term (of L^V) of the translated type whose 𝔉-image is π(c), which exists by two-tier fullness (`notes/lax-sc-completeness.md` Theorem 1). By induction every uniform term then translates into a two-tier term with the projected image. So every model of two-tier L (in particular strict ω-Cat with lax transformations, and every oriented (∞,ω)-category) is a model of uniform L, interpreting each coherence through its translation (`notes/lax-sc-completeness.md` Theorem 6.4, **on paper**). In the coherence case the translation is the same head, as before.
- **What uniform L adds.** It is the most general row of the ordering, which is why it is the kernel. A consequence for models: objects need not be ordinary ω-categories, since their own compositions may interchange directedly (Gepner–Heine's oriented categories are examples of such objects).

**Status.**
- V exists, is least on pasting diagrams, and decides equality and reachability: **proved** (verified researcher answers r8, r9, r10; ledger E6, E12).
- The four law sets V + S are admissible and distinct: **proved** (r9 Responses 2–5, K73) and computed (`scripts/e6/interchange_fibre_decorations.py`).
- Reachability in a finite closed universe, with no length bound: **Agda-checked** (`Uniform/FiniteGraph.agda`, PR #380). The bounded-path version (`Join/BoundedReach.agda`) applies only to loop-free layers (S14).
- The comparison maps between law sets extend functorially to the cospan completions, and the split laws keep seed lists: **Agda-checked** (`Join/SwitchCospan.agda`, `Join/SwitchLaws.agda`), with the link between raw syntax and the completion by inspection only (ledger E12 items (a)–(c)).
- The rule (coh) as a single condition on F(Δ, μ_Δ^eq), read from the `split` and `ord` marks: **stated here** (ledger S38, S48); V + Split admissible and decidable: **proved** (verified answer inner-split-family); per-object selection admissible (subfamily) and decidable (filter), **argued** (S48(d)); the mark rules with one split mark: **Agda-checked** (`Uniform/SplitMark.agda`); the per-object split laws between none and all: **Agda-checked** on raw degree-4 split-law relations (`Uniform/SplitMarksPerObject.agda`, `meet→perObject`, `perObject→all`, `mark-mono`), with substitution itself on paper; the split laws hold at `ord` objects, justified by: at degree 4 both sides of each law are pure-inner (**Agda-checked**, `law-inner`, `Degree4.law-trivial`), and their equality under `ord` (parallel identities) is on paper, in the projected form recommended by the independent check (ledger S1), with the forced-lift condition (§2.2; ledger S11). Lemma F (forced heads generate every cell between term images): **false** from degree 6 on (`notes/design-decisions.md` §5.7, S11); the rule stands after re-derivation (§5.8), and inhabitation of formable types is open (S11).
- **The checker for (coh), relative to the free objects: Agda-checked** (`Uniform/Kernel.agda`, `Uniform/Rule.agda`; `notes/uniform-checker.md`). For any family of free-object layers with a grading bound, SC is decidable, the judgments are those of `TypingWith` at that side condition, and the checker is sound and complete. The layers of F_{V+S} in every degree are not yet constructed in Agda, so this is the kernel checker relative to them (ledger S3a).
- **The law-set layer: Agda-checked** (`Uniform/Grid.agda`, `Uniform/GridExamples.agda`). For every law set, equality of 4-cells on suspended m × n grids is decided, with normal forms and computable comparison maps. The counts 2, 1, 2, 1 (1 × 2), 2, 2, 1, 1 (2 × 1) and 49, 14, 29, 2 (2 × 3) are computed, and so is example (b) as an equality statement. Directed 5-cells between these 4-cells are not modelled (ledger S3b).
- The implemented checker for actual developments is still two-tier L (§2.5).

**Source.** `notes/design-decisions.md` §1.2, §1.7, Lemma V-dec; `notes/joining-completion.md` §8; `notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md`, `-r9-`, `-r10-`; ledger E6, E12.

### 2.4 Which coherences are invertible

| Cell | Invertible? | Reason |
|---|---|---|
| coherence case (⟦t⟧ = ⟦u⟧) | yes | the reversed coherence satisfies the same side condition; Benjamin–Markakis's argument goes through unchanged |
| operation case on a single hom, in the Gray quotient | no, as in CaTT | |
| elementary interchanger, any marks | **no** | requirement 3; in the Gray quotient the reverse type is uninhabited (Agda-checked, below) |
| a crossing of a composite against the paste of crossings | if the hom's target object is `split` or `ord`: yes, as a coherence case; otherwise there is no cell either way | §2.3 example (b) |
| interchanger with an invertible or pseudo factor | only through the marks of chapter 3 | chapter 3 |

**Status.** For two-tier L, non-degeneracy (no term of the reverse interchanger's type) is **Agda-checked** with no hypothesis (`Strict/ReverseInterchanger.agda`, `no-reverse-interchanger`, from strict-model soundness `Strict/Soundness.agda`; ledger E3). For V + S it is requirement 3 (**proved**, r8).

### 2.5 The two-tier fragment and the implemented checker

Two-tier L computes the side condition in the free Gray-enriched category 𝔉(Γ), whose homs are Gray tensors of Steiner complexes:

```
𝔉(Γ)(aᵢ, aⱼ)  =  ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ)      (factors in execution order)
```

Generators are tuples θᵢ₊₁ ⊗ … ⊗ θⱼ with dimension the sum and boundary by the Leibniz formula. The total cell τ_Γ is the tensor of the composites ⟨Θᵢ⟩. Supports are Steiner chains, so the side condition of Lemma 2.2.1 is integer linear algebra.

This is not the kernel's default theory. Marking every object `ord` in uniform L gives exactly two-tier L, through the rule (COH-ord), which computes the side condition of an all-`ord` head in 𝔉 (chapter 3, §3.6; ledger S16(b)). Merely inverting inner letters would not suffice: relative coherence of V + S over 𝔉 fails even after every inner letter is inverted (ledger E13). It is the theory the checker currently implements, with one difference in the coherence clause, described next.

**Two-tier L as a fragment of the kernel** (`notes/kernel-uniform-vs-two-tier.md` §1, §4). Two-tier L is uniform L plus the global rule "every object term is `ord`": the two derive the same types and marks, up to the translation of partial heads, and have the same models (Proposition 1 there, assembled from the results cited in this section and §3.6). So the certified checker below decides the kernel's side condition and `inv` judgment exactly on every head whose objects are all `ord`. For objects built from `ord` inputs, `ord` is derivable for limits, homs and cotensors (T-lim, T-hom), for μΔ, ⟦Γ⟧ and colimits with X declared `ord` (BREP-mark), and for internal homs with `ord` codomain (argued there). It is open for ⊗ and for the DESC total spaces (ledger S61).

**The implemented checker.** `graySide` (`Gray/Pure.agda`) decides the operation clause as stated. Its coherence clause is stronger than §2.2's: it asks that t and u each have full Gray support, not merely use every variable. So it accepts fewer coherence heads, and it is the rule with a full machine-checked soundness proof (`Strict/Soundness`). The rule of §2.2 is `graySideV` (`Gray/CohCaseVar.agda`). The two derive **the same types**: every cell of 𝔉(Δ) between term images is named under either rule (relative-coherence r9 Response 1 for `graySide`, verified, non-constructive; `notes/lax-sc-completeness.md` §3.3). The difference is how: under §2.2's rule one explicit coherence names it (Theorem 1), under `graySide` sometimes only a composite does (example below).

**Decision procedure.** Symbolic supports and an exact cover check (`Gray/Cover.agda`, `Gray/Fast.agda`), proved equal to the explicit support computation (`fastSide ≡ graySide`). Measured growth on n-fold wedges is about n⁶ up to n = 28. Explicit supports are exponential (a term of size O(n) has support of size 3ⁿ), so the symbolic form is required.

**Example (two layerings of one cell).** Δ = ΣD¹ ∨ ΣD¹ as in §2.3 example (a). Let βα = (f◁β);(α▷g′) and βα₂ = (1_{f;g};(f◁β));(α▷g′), the same composite padded with an identity. Both have type f;g → f′;g′, the same image in 𝔉(Δ), and use every variable. So `coh_{Δ, βα → βα₂}` and its reverse are accepted in the coherence case, and they are invertible. Their image is the identity, which does not contain the generator α ⊗ β, so the full-support form rejects them: `graySide` rejects both directions, and no single coherence over Δ has this type (`Gray/CohCaseGap.agda`, `gap`, `no-single`), though a composite of two does (`CohCaseGap.e`). `graySideV` accepts both directions, still accepts the interchanger βα → αβ, and still rejects the reverse and the horizontal composite (`Gray/CohCaseVar.agda`, by evaluation).

**Example (the Gray cube).** Δ = ΣD¹ ∨ ΣD¹ ∨ ΣD¹. The total cell is the top cell of the 3-cube, a 4-cell of 𝒦 between the two hexagons of whiskered interchangers. `hex⁻ ⇛ hex⁺` is accepted as one operation-case coherence over a pasting context, and the reverse is rejected (`Gray/Cube.agda`). No coherence over a non-pasting context is needed; the Gray molecules appear only inside the side-condition computation.

**Semantics.** Every strict Gray-enriched category models two-tier L (Theorem 1 of `notes/pseudo-vs-gray.md` §3.6), and every oriented (∞,ω)-category does (Theorem 2 there, whose hypotheses (D)–(F) are discharged by Campion, arXiv 2311.00205, and Chanavat, arXiv 2603.22242). The coherent-choice gap for interpreting a dependent type theory in an (∞,ω)-category is shared with CaTT (`notes/semantics-gaps.md`).

**Status.** Rule, checker and decidability: **Agda-checked** (`Gray/Support.agda`, `Gray/Typing.agda`, `Gray/Fast.agda`). Soundness of every derivable term in the strict model: **Agda-checked** with no hypothesis (`Strict/Soundness.agda`; (B) and the total-cell fact are theorems, `Strict/Recon.agda`, `Strict/Bridge.agda`). Conservativity over CaTT on a single hom: **Agda-checked** (ledger E1). (∞,ω) soundness: **proved** from the literature. **Source:** `notes/pseudo-vs-gray.md` §3; `notes/agda-gray-findings.md`; ledger E1–E3, E9.

### 2.6 The generality ordering

**Statement.** Every uniform-L derivation translates into a two-tier derivation whose terms have the projected images: a head accepted by SC_{V+S} becomes a two-tier term (possibly a composite of heads) with image π(c). If SC_𝔉(Γ, A) then SC_ν(Γ, A′) for the image A′ of A under the collapse. So every two-tier derivation is a CaTT derivation, up to the collapse of Gray molecules to cartesian composites. The ordering is stated for derivations, not single heads: "if SC_{V+S}(Γ, A) then SC_𝔉(Γ, A)" is false under generator support, for example for the binary join.

**Status.**
- Every model of P is a model of two-tier L (change of base along X ⊗ Y → X × Y): **proved** (`notes/pseudo-vs-gray.md` §2.4).
- Uniform to two-tier: by translation through two-tier fullness (§2.3 *Semantics*; `notes/lax-sc-completeness.md` Theorem 6.4), **proved on paper**.
- The converse directions (P = two-tier L + "every interchanger invertible", two-tier = uniform + `ord`) are the subject of chapter 3. The second holds exactly with `ord` on every object and the rule (COH-ord) (§3.6). Without (COH-ord) it would fail for coherences even with both split laws added: the loop H and 1_w, and the outer W-strip, have equal Gray images and stay unconnected after every inner letter is inverted (ledger E13). For the first, the relative coherence lemma for 𝔉 → ν now holds, and the syntactic half (Theorem 3.5.2: CaTT ≃ L⁺ through a translation) holds given SSC, verified and independently reviewed line by line (ledger E5; `notes/conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md`). So P = two-tier L + markings holds in both halves, given SSC.

### 2.7 Dualities

CaTT has a duality D_J for every J ⊆ {1, 2, …}: reverse the cells whose dimension is in J (Benjamin–Markakis). Two-tier L keeps four of them as symmetries (`notes/closed-structure.md` §D.2, including op). The uniform core keeps one.

**Statement (Theorem D4).** For every law set S:
- D_J sends every uniform-L derivation to a uniform-L derivation iff **J = ∅**;
- D_J sends uniform L to the oplax core (every elementary interchanger reversed) iff **J = all**. The image of V + S is the oplax core with mirror(S), which exchanges the left split and R: V + {left} goes to V^∘ + {R}, and V + {R} to V^∘ + {left}. V + Split goes to V^∘ + Split, so D_all preserves the `split` mark (on paper, from Theorem D4; on the setting abstraction, `Uniform/SplitMark.agda`, `diag-self-dual`);
- every other J maps some accepted coherence to a rejected type. Its image is a mixed core D_J(V + S), which can be checked by running the V + S checker on the dualised input.

**Why.** D_J sends the elementary interchanger of two (l+1)-cells juxtaposed along a k-cell to the reverse type iff a_{k+1} + a_{l+1} + a_{l+2} is odd, where a_m = [m ∈ J]. Two necessary conditions follow:
- the Gray interchanger at every level n, over Σⁿ(ΣD¹ ∨ ΣD¹), must keep its orientation;
- J must pass the two-tier test.

Together these force J = ∅. Neither alone does: J = {1,2,4,5,7,…} passes the first and fails the second, while op passes the second and fails the first.

**Example.** op = D_odd reverses 3-cells and keeps 2-cells and 4-cells. Over Σ(ΣD¹ ∨ ΣD¹) (§2.3 example (c)), it sends the accepted interchanger of two 2-cells of an object to the reversed interchanger, which is rejected whatever the marks. In two-tier L that interchanger is an identity, which is why op is a two-tier symmetry. So in uniform L the "prove once, get the op-dual free" rule holds only in the `ord` fragment (chapter 3).

**Status.**
- Sign arithmetic, the orientation lemma (the three flips taken as the definition of the action), the classification and the split exchange: **Agda-checked** (`src/CaTTExp/GrayDualityUniform.agda`: `dual-canonical`, `kernel-theorem`, `J124-gray-rows`, `op-gray-rows`, `dual-has`, `total-mirror`, `level-uniform`; no postulates).
- That the action is the three flips, and that the two-tier witnesses live on contexts ΣD¹ ∨ ΣD^q, where F_{V+S} = 𝔉: **argued** (`notes/closed-structure.md` §D.4.1).

**Source.** `notes/closed-structure.md` §D.4; ledger D8.

### 2.8 Open surface questions

**Q2.2. How a horizontal composite across objects is written.** The kernel has no horizontal composite; there are two layerings, ∂⁻τ (later factor first) and ∂⁺τ (earlier factor first), related by the directed interchanger from ∂⁻ to ∂⁺.
- *Option A: no notation; the user writes the layering they mean.* Nothing hidden; every composite of transformations across objects is written twice as long.
- *Option B: one infix operator elaborating to the ∂⁻-layering.* From ∂⁻, every other layering is reachable by a derivable cell, so a user never needs the other layering's inverse. Proposed in `notes/invertibility-markings.md` §6.2.
- *Option C: one infix operator elaborating to the ∂⁺-layering.* Nothing is reachable from it without a pseudo mark; matches the reading "earlier factor first".
- *Worked example.* For an element arrow f (earlier) and a transformation α (later), A writes `α_x ; Gf` or `Ff ; α_y` explicitly; B's `f ⋆ α` means `α_x ; Gf`, and the naturality cell goes out of it; C's `f ⋆ α` means `Ff ; α_y`, and the naturality cell comes into it.

**Q2.3. How a failed side condition is reported.** The kernel's answer is a boolean.
- *Option A: report "not admissible".* Cheapest; useless to a person.
- *Option B: report the two strict images and their supports.* Useful in the Gray fragment, where supports are readable sets of tuples; in V + S the cells are decorated normal words and need their own printer.
- *Option C: report the nearest accepted type* (for example, "the reverse direction is accepted"). Most helpful for the common error of a reversed interchanger; needs a search over candidate types.

---

### 3.6 Marks over the uniform core

The rules of §3.3 are stated over U(Γ). Over F_V(Γ) (chapter 2, §2.3) they are restated by reading the **forced lift** c of a coherence (its interpretation, §2.2) through the Gray projection π. Every letter of c is **outer** (π sends it to a whiskered Gray generator) or **inner** (π sends it to an identity). The cases are:
- the **Gray operation case**, π(c) = τ_Γ;
- the **Gray coherence case**, π(c) an identity, which is either the coherence case (⟦t⟧ = ⟦u⟧ in F_{V+S}(Γ)) or an **inner coherence** (⟦t⟧ ≠ ⟦u⟧, as for an inner interchanger).
- with generator support in the V + S operation clause (chapter 2, §2.2), a third case: the **Gray partial case**, π(c) a cell that is neither τ_Γ nor an identity, such as the binary join h(A, B) : BCA → ABC on ΣD² ∨ ΣD², with π(h) = (A ⊗ β₁) whiskered. It is read as the operation case with TopGray(Γ) replaced by the whiskered Gray generators of the path π(c): (OP-inv_S′) and (OP-ps_S′) apply to the top letters of c, and with every object `ord` the rule (PART-ord) below applies (ledger S11 (j), `notes/uniform-marks.md` §9).

TopGray(Γ) is the set of top generators of U(Γ). inner-top(Γ, A) holds iff some lift of the head has an inner letter of top dimension; both are computed by the procedure of §2.3. ord-tgt means that Δ ⊢ γ(aₙ) iord (§3.2; `ord` entails `iord`). split-all means that Δ ⊢ γ(aᵢ) split_F for every object a₁, …, aₙ, with F containing the Split schemas (both sides) at the cut and degree of the letter the rule reads (`ord` entails every `split_F`; ledger S55).

**Rule.**
```
(C : ⋆)^iord       every inner letter whose hom lands in a hom 𝒦(X, C) is invertible
(C : ⋆)^ord        every inner letter whose hom lands in a hom 𝒦(X, C) is trivial
                   (an identity in strict models; so in particular invertible)
(C : ⋆)^{split_F}  every law of the selection F of composite-crossing schemas (chapter 2, §2.3)
                   holds for the inner crossings in a hom 𝒦(X, C) (the reading of §3.6, Semantics);
                   `ord` implies every `split_F`; split := split_Split
(COH-ord)    Γ^ord ⊢ps (objects a₁, …, aₙ of Γ marked ord), SC_𝔉(Γ, t → u),
             Δ ⊢ γ(aᵢ) ord for i = 1, …, n                   ⊢  coh^ord_{Γ, t → u}[γ];
             (a₀ is the target of no hom of Γ, so its mark is irrelevant)
             its marks are the two-tier rules of §3.3
             (this is the all-`ord` instance of the one (coh) rule of
             chapter 2, §2.3, not a separate rule; ledger S38)
(COH-ord⁺)   as (COH-ord), with "aᵢ marked ord" weakened to "aᵢ joined to an `ord`
             object of Γ by 1-generators of Γ sent to `inv` cells"
             (`notes/ord-recovers-two-tier.md` §7; Agda `Uniform/OrdClosure.agda`);
             (COH-ord) is the case with no such generators

(COH-inv)    coherence case                                                   ⇒  inv
(OP-inv_S′)  Gray operation or partial case, forced lift c; every outer top letter ℓ
             of c has generators of Γ as operands and is one of
               (i)   a whiskered Gray cell G(x₁, …, xₙ), with g[γ] inv,
               (ii)  an outer cylinder whose moving input x has x[γ] inv,
               (iii) h(A, B) with A[γ] inv and (ord-tgt or split-all);
             and (inner-top(Γ, A) ⇒ ord-tgt)                                   ⇒  inv
(OP-ps_S′)   the premises of (OP-inv_S′), and hd ≥ 1                         ⇒  ps
             (there is no ps* branch: it is unsound in every setting)
(INV-fac_V)  g[γ] a Gray cell, lifted by the planar binary bracketing of its
             factors that its forced value uses, each node labelled by the sum
             of the hom-dimensions below it; some factor i with dᵢ ≥ 1 and
             xᵢ[γ] inv, and (1) no node on the path from leaf i to the root
             has two children of dimension ≥ 2                                ⇒  g[γ] inv
(PS-fac_V)   g has exactly two factors, d₁, d₂ ≥ 1, and x₂[γ] ps             ⇒  g[γ] inv
(PART-ord)   Gray partial case, Δ ⊢ γ(aᵢ) ord for i = 1, …, n, and every
             whiskered Gray generator g of π(c) has g[γ] inv by the
             two-tier rules of §3.3                                            ⇒  inv
(ORD)        inner coherence, ord-tgt                                          ⇒  inv
(INN-fac_S)  inner coherence whose head is the elementary inner interchanger,
             split-all, and its left input inv or its right input inv          ⇒  inv
(INN-fac_χ)  inner coherence whose head is the elementary inner interchanger,
             with its right input a literal cut-0 crossing χ(a, b) and its left
             input inv, or its left input a literal cut-0 crossing and its right
             input inv ((20)/(21) are in the base B)    ⇒  inv
(COH-cert)   any case; the judgment is given a certificate as a premise (data of
             the mark derivation, not of the term; ledger S49(b)): a path u over Δ ∪ M⁻ and
             finite derivations of c ∗ u = 1 and u ∗ c = 1 in the presentation
             of F(Δ, μ_γ) (unified-engine.md §2.1), each step an instance of
             the relation table of chapter 2 with its guards checked          ⇒  inv
```
**Exactness (`notes/design-decisions.md` §6).** For heads read through 𝔉 (accepted by (COH-ord), and all of two-tier L) the two-tier rules plus (PART-ord) decide `inv` exactly: they are the top-row test of the verified r2 answer (Proposition 6.1 there). Over V + S without `ord` the clause list is sound and **provably incomplete**: invertibility is not letterwise there (a cell h(A, B) · e₁ on a 3-dimensional pasting diagram becomes invertible while every representing path contains the non-invertible letter h(A, B); `notes/conjectures/answered/free-model-invertibility-r2-2026-12-03.md`). (COH-cert) restores completeness: every true instance has a certificate, and checking one is finite. Certificates are found by the elaborator's bounded search, never by the kernel. Whether U1 is decidable in V + S is open (ledger S37(a)). (INN-fac_χ) is **Agda-checked** from the unit and split laws at the fixed crossing input (`Uniform/InnerInv.agda`, `LeftAt.left-inv-at`, `RightAt.right-inv-at`; independent honesty review passed); that (20)/(21) supply those laws for a literal crossing is read off the relation table, not encoded; (COH-cert) is sound by definition of F(Δ, μ); its certificate checker is **Agda-checked** for any presentation with a sound and complete step test (`Uniform/CohCert.agda`: `check-sound`, `check-complete`, so the clause is exactly invertibility in the presented quotient), with the relation table of chapter 2 as the instance not encoded.

**Kernel form (ledger S49(b); `notes/design-decisions.md` §6.7, option B in part).** For a coherence head, (COH-cert) is the kernel's `inv` rule. The following clauses are **derived rules**, admissible from it: (COH-inv), (OP-inv_S′) without the `ps` branch of case (i), (INV-fac_V), (INV-obj), (ORD), (INN-fac_S) and (INN-fac_χ). For each, the value is invertible in the presented quotient F(Δ, μ_γ) itself, by the per-clause lemma of `notes/unified-engine.md` §2.2, so each instance has a certificate (completeness of the checker). The following **stay kernel rules** beside (COH-cert):
- the clauses that read a `ps` premise: (PS-fac_V), the two-tier (PS-fac), and the `ps` branch of (OP-inv_S′)(i). F(Δ, μ) has no relations for `ps`. On ΣD¹ ∨ ΣD¹ with β `ps` and not `inv`, (PS-fac_V) makes α ⊗ β `inv`, but α ⊗ β is not invertible in the quotient, so it has no certificate.
- (PART-ord) and the two-tier rules for heads accepted by (COH-ord). Their soundness is proved in models that factor through 𝔉. The quotient F(Δ, μ_γ) inverts or kills only the inner letters of F(Δ), not those on inverse-generated cells, and it is not 𝔉 from degree 5 on (free-model r3/r4 answers). So they are not known to be admissible.
- (OP-ps_S′), which concludes `ps`.

The kernel with these rules derives the same judgments as before. The elaborator turns each derived-clause instance into a certificate, by a per-clause builder or by unbounded enumeration, which terminates because the instance holds in the quotient. The bounded search used for bare (COH-cert) does not suffice for this. Every `inv` coherence that a derived clause gives now carries a kernel-checked certificate, including ones that were syntax-directed before. That is the cost. **Agda** `Uniform/OptionB.agda` (`clause⇒cert`, `union⇒cert`, `cert⇒union`) works over the abstract presentation of `CohCert.agda`, with each clause's invertibility in the quotient as a per-clause hypothesis. Two routes would derive the remaining clauses too (ledger S49(b)):
- `ps` relations in F(Δ, μ), which would derive the `ps`-reading clauses;
- the saturated quotient as the (COH-cert) presentation, which would derive the `ord` clauses.
If U1 turns out decidable (option C), a decision procedure replaces the certificate premise.

The Gray cells g[γ] are the operation-case coherences over wedges of disks, as in §3.1. Over F_V they are judged by (INV-fac_V), (INV-obj) and (PS-fac_V), which replace (INV-fac) and (PS-fac) of §3.3; the two-tier rules stay in force for heads accepted by (COH-ord), whose models factor through 𝔉. Read as clauses of (COH), the list is a **union**: a head that is accepted both over F_V(Δ) and by (COH-ord) may use either set, since both are sound for it (Agda `Uniform/MarksRepairedClauses.agda`: the encoded rule, which branched on "all objects `ord`", is contained in the positive union invV ∨ (allOrd ∧ invT), which is monotone in the argument marks; `Gray/MarksClauses.agda`: the two-tier coherence rules are positive bodies; ledger S37(c)). (INV⇒PS), (OBJ-k), (DES) and the mark rule are unchanged. Examples of (1): a cell with one positive factor always passes; (1, p) and (p, 1) pass from either factor; (2, 2) fails (W(A, B)); on (2, 1, 1) with the first factor invertible the left bracketing passes and the right bracketing W(A, χ(b, c)) fails, although both have the same Gray atom. (PS-fac_V) is the definition of ps (§3.2), so it is sound by definition. A variable marked `iord`, `ord` or `split`, like one marked `grpd_k`, may be sent by a substitution to any object term with the mark derivable (§3.2; ledger S36).

**Side condition and decision procedure.** Finite, given the side-condition procedure of §2.3. That procedure is not yet implemented (ledger S3), so the Agda encoding takes its output as a parameter.

**Example (a): directed Eckmann–Hilton inside an object.** The inner interchanger head over Σ(ΣD¹ ∨ ΣD¹), substituted with identity 1-cells and 2-cells a, b : 1_x ⇒ 1_x of the hom 𝒦(X, C), gives EH₁ : b ∗ a ⇛ a ∗ b; swapping a and b gives EH₂ : a ∗ b ⇛ b ∗ a. These are two directed cells, not inverse to each other. With `(C : ⋆)^iord` (in particular with `ord`) both are invertible by (ORD). With `(C : ⋆)^split` and either a or b marked `inv`, (INN-fac_S) makes them invertible. With C unmarked, nothing makes them invertible, not even a and b both marked `inv` (`Uniform/NoSplitMarks.agda`: `ehK-iord`, `ehK-ord`, `ehK-a-inv`, `ehK-both-inv`; `Uniform/SplitMark.agda`: `ehS-a`, `ehS-b`, `ehS-none`, `ehS-src`). In two-tier L the same head is one coherence in the coherence case, and EH is invertible with no marks.

**Example (b): why `ord` is needed in the Gray operation case.** For hom-1 cells α, β of 𝒦(X, C) composable along a hom-0 cell, the strict composite is the Gray operation case, but a lift from one layering to the other has the inner interchanger ι(α, β) as a top letter. So a composite of invertible cells inside an object is invertible only when C is `ord` (`iord` suffices here, through ord-tgt).

**Semantics.** Soundness is checked in algebras of admissible theories in which each `iord` (`ord`) object has invertible (trivial) inner letters, with strict inverses. `C ord` quantifies over all inner letters, not only elementary interchangers. `C split_F` means ParObsSplit_F (`notes/object-marks.md` §10, with F-pairs for Split pairs; `notes/no-go-reexamined.md` §4.4): F-pairs observed at C by finite words of postwhiskerings and cut-0 principals are equal whenever the observed values are parallel. The kernel uses only the instances landing in C, which this implies. `ord` implies it, every object of an algebra of V + Split satisfies it, it depends only on cells into C, and it is closed under every genuine finite lax limit (verified researcher answer).
- **Sound in every model:** (COH-inv), (ORD), (INN-fac_S) (from the split law at the target and the unit law ι(1, G) = 1), (INN-fac_χ), and (INV-fac)/(INV-obj) for Gray cells with one positive factor (from the outer unary subdivisions of V's base B).
- **Also sound in every model:** (OP-inv_S′) (`notes/uniform-marks.md` Theorem 8.1). Each top letter of the lift is invertible: in case (i) by closure under substitution, in case (ii) by the cylinder result, in case (iii) by r̄₁ = h(A, B) · ῑ₋, and inner top letters by `ord`.
- **The factor rules are exact** (`notes/uniform-marks.md` §8.6, verified researcher answer r2). For a Gray cell lifted by a bracketing tree, invertibility of factor i propagates in every algebra of V + S, in all four settings, iff (1) holds; the answer is the same when every inner letter is also invertible. So (INV-fac_V) is sound and cannot be extended along the bracketing. The ps* factor rule with three or more factors is false in every setting ((2, 2, 2) with the middle input ps*, for either bracketing), which is why the ps* branch of (OP-ps_S′) and the general (PS-fac) are not rules of uniform L. Both old forms remain sound in the class 𝓜_S (strict Gray-enriched categories, strict ω-categories), which contains no free algebra of V + S.
- **The letter kinds are exact.** K and J do not propagate from any positive position; W on composite operands does not; the outer join h(A, B) propagates from A exactly when ῑ₋ is invertible, as in case (iii), and never from B; shifted joins have no one-input rule. For letters on composite operands, propagation is undecidable (a single letter W(ewZ, B) encodes the word problem), so operand purity cannot be replaced by a decidable test. Further positive instances are r.e. and are certified one at a time.
- **Why the operands must be generators of Γ.** A premise read only on the Gray generator g[γ] would not be sound, because (IL) is false on free algebras, with or without the split laws. The letter E(Z, b), with Z an inner square composed with a generator x, has Gray cell G(x, b). A substitution contracting x makes that Gray cell an identity, while the letter becomes E(I, b), which is not invertible. Requiring the operands of the letter to be generators of Γ removes the gap.
- **An invertible input is not enough.** In V an inner interchanger with an invertible input need not be invertible (it is exactly when the matching split law holds, `notes/uniform-marks.md` §8.6, verified; hence (INN-fac_S) under `split`). Invertible elementary inner interchangers do not make the other inner letters invertible. So `iord` and `ord` have to quantify over all inner letters.

**`ord` everywhere is two-tier L** (`notes/ord-recovers-two-tier.md`, ledger S16(b)). With every object variable marked `ord`, (COH-ord) accepts the two-tier heads, and the uniform rule set derives exactly two-tier L's types and marks, with terms corresponding up to the translation of `notes/lax-sc-completeness.md` Theorem 6.4 (there, Corollary 3.2 and §3.1, **proved on paper**). Under generator support uniform L also accepts partial heads such as the join h, which two-tier L rejects as single heads but inhabits by composites; on them (PART-ord) gives exactly the marks of the canonical composite (`uniform-marks.md` Theorem 9.2, **Agda-checked** unfolding `PartialComplete.can-iff` over paper clause shapes; other translations: ledger S11 (j′)). **Agda** `OrdCoh.Rules′` (`recovers′`, `beyond`): all-`ord` acceptance is two-tier acceptance on non-partial heads, and every extra head is partial. **Agda-checked** (`Uniform/OrdCoh.agda`, `recovers`, `conservative`): only the Boolean form of the acceptance rule, on abstract side conditions, assuming the inclusion SC_{V+S} ⇒ SC_𝔉 of S2. S2 is closed under the S1 reading of the side condition. (COH-ord) is sound in every strict model whose `ord` objects have trivial inner letters: such a model kills every inner letter of the head, so its map out of F_{V+S}(Γ) factors through the quotient 𝔉(Γ) (requirement 4). The path-level form of that factorization is **Agda-checked** (`OrdCoh.Erase.factor`); the algebra-level step is proved on paper. With no `ord` marks, nothing changes.

**Why `ord` must change the side condition.** A mark that only made inner letters invertible would not give two-tier L's coherences, **even with both split laws added**. With such a mark on every object, the uniform rule set would derive `inv` and `ps` only for forced lifts whose outer top letters have generator operands and are of kinds (i)–(iii).
- **The loop.** The loop H : w ⇛ w on Σ[2] ∨ Σ[2] (a whiskered inner interchanger) and 1_w have the same Gray image. In a V + S algebra in which every inner letter is invertible they still differ, and no higher cell joins them. Inverting the inner letters therefore creates no cell H ⇛ 1_w.
- **The outer strip.** The outer W-strip on C_{2,1} is a second witness, and it survives both split laws.
- **The inner strip.** It is equal exactly when the left split holds. Without it it stays unconnected after localization.

So invertibility alone does not make an object an ordinary ω-category up to coherence. Any mark that recovers two-tier coherences must force inner letters to be trivial, and therefore has to act through the side condition, because the kernel has no definitional equality. **Both readings are kept** (`notes/ord-recovers-two-tier.md` §6):
- `iord` (inner letters invertible) is enough for (ORD) and (OP-inv_S′). It is sound in strictly more strict models, for example the E13 loop model, where the inner letters are invertible but not identities.
- `ord` (inner letters trivial) adds (COH-ord) and gives two-tier L.

This is the lax / pseudo / strict pattern of §0.4 applied to interchange inside an object: unmarked, `iord`, `ord`. Across it sits `split` (interchange functorial in each variable, chapter 2, §2.3), which is independent of `iord`. `ord` implies both. An `iord` variable may be sent to an `iord` or `ord` variable, and an `ord` variable only to an `ord` variable. Source: `notes/uniform-marks.md` §8; `notes/conjectures/answered/invertibility-in-directed-interchange-2026-11-21.md`.

**One family of object marks** (ledger S49(h), `notes/vestigial-review.md` §7.3). `iord`, `split` and `ord` are each a quotient of the inner letters landing in the object. `iord` inverts them, so it acts on the mark judgment through F(Δ, μ) (U1). `split` imposes the Split laws and `ord` sets them to identities, so both act on acceptance through F(Δ, μ_Δ^eq) (U2). There is one (coh) rule and one mark rule; the three marks are three choices of quotient, and their entailments (`ord` ⇒ `split`, `ord` ⇒ `iord`) are inclusions of the quotients. `split` is a parametric family `split_F` over selections F of Split's schemas (chapter 2, §2.3, ledger S55). It cannot be widened to "any quotient of the inner letters": admissibility of an arbitrary law is co-r.e.-hard and not closed under unions. Inside Split both obstructions vanish, which is why the family stops at Split. Inverting inner letters cannot act through the side condition, because it creates loops.

**Status.**
- Rules: **stated here**, following `notes/uniform-marks.md` §3.
- (ORD) and (COH-inv): **proved** (§4.3 there).
- The rule set with one split mark: `MarksRepaired` at the setting read from the marks (`ord` counts as `split`), **Agda-checked** (`Uniform/SplitMark.agda`: `diag-setting`, every head's setting is ∅ or both, and it is both exactly when every object a₁, …, aₙ is `split` or `ord`, by computation; `invK-⊆-invS`, `invS-mono`; EH examples). Without split marks: `Uniform/NoSplitMarks.agda` (`innFac-dead`, `join-needs-iord`, `invK-⊆`, `psK-⊆`). (INN-fac_S) itself: **Agda-checked** (`Uniform/InnerInv.agda`, `left-inv`, `right-inv`, from the sesquicategory axioms, the unit law and the split, as record fields).
- Outer cylinders: **proved**.
- (OP-inv_S′): **proved** in every model (`notes/uniform-marks.md` Theorem 8.1). (INV-fac_V): **proved**, exactly, by the verified r2 answer (§8.6 there); (PS-fac_V): by the definition of ps (relaxed from ps*, ledger S47). The ps* branch and (PS-fac) with three or more factors: **refuted** in every setting, and removed.
- **Agda-checked, factor rules** (`Uniform/MarksRepaired.agda`): criterion (1) is a Boolean `crit` on bracketing trees, proved equivalent to the per-leaf statement (`crit-sound`, `crit-complete`); case (i) uses `grayInvU` = (INV-fac_V) ∨ (INV-obj) ∨ (PS-fac_V), with (PS-fac_V) reading ps (`new-accepts-ps-bin`; the ps* version `psBin*` rejects that pair, and `psBin*⇒psBin`); `psV` has no ps* branch. By evaluation, a rule without criterion (1) would accept (2, 2), right-bracketed (2, 1, 1) and the (2, 2, 2) ps* shape, and the rule rejects all three; (2, 1), (1, 2), left-bracketed (2, 1, 1) and a binary pair with ps* last are accepted. Soundness of (1) itself is the r2 theorem, a paper input to the `letter` field.
- **Agda-checked, repaired rules** (`Uniform/MarksRepaired.agda`): (OP-inv_S′)/(OP-ps_S′) per top letter, `iord`/`ord`, (COH-ord). A premise read on g[γ] alone would accept the E13 shape; the rule rejects it (`old-accepts`, `new-rejects`, by evaluation). Also checked: uniform ⇒ two-tier given the projection data as a hypothesis; `iord` suffices for (ORD); all-`ord` heads use the two-tier rules; setting monotonicity (with split marks: `Uniform/SplitMarks.agda`, `invM-mono`). `sound′` reduces soundness to the paper theorems given as fields of `Sem′` (4.3, 4.4, 8.1, 2.2/2.3, and `compose` = decomposition of the coherence image into the letters of its lift plus Lemma 4.1); `iso-path` and `join-iso` are proved separately. In the operation case `sound-op` connects `iso-path`: invertibility is IsIso of the path composite, and two inputs remain unchecked: (1) that the coherence's image is `pcomp p` for the lift's letter images (`p` is a free field, not tied to `liftTops h`, so `OpModel` can be inhabited with `p = nil`), and (2) `letters`, the per-letter step. None of those fields is (IL).

**Source.** `notes/uniform-marks.md`; `notes/invertibility-markings.md` §1.5.

