# Reifying strong-cylinder tracks in a Gray-shaped CaTT with inverse destructors (round 5)

*A self-contained problem in the type theory of weak higher categories. §1 fixes the type theory, §2 the cylinder contexts and the statement, §3 what is known, §4 the questions.*

**What we are asking for.** Take a CaTT-style theory whose side condition is read in the free strict Gray-enriched category, and which has explicit inverse destructors for cells judged invertible. Every coherence head should be natural along strong morphisms, coherently. We ask for that statement in every dimension, together with the specific relative-fullness theorem on cylinder contexts that it reduces to. Pointwise tracks are known up to dimension 3. The general fullness statement is false for arbitrary marked gluings, so the question is what holds for cylinder contexts specifically.

## 1. The type theory L

**Base: the Gray variant of CaTT.** Contexts, types (`⋆`, `u →_A v`) and coherence terms `coh_{Δ,B}[σ]`, with Δ a globular pasting context, are those of CaTT (Finster–Mimram, LICS 2017, arXiv 1706.02866), with one change. The side condition on `coh` is read in the free strict Gray-enriched category 𝔉(Δ) instead of the free strict ω-category.
- For Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ, the homs of 𝔉(Δ) are ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ), using Steiner's λ, ν and tensor.
- `coh_{Δ, t → u}` is allowed in two cases. In the **coherence case**, ⟦t⟧ = ⟦u⟧ in 𝔉(Δ) and t, u use every variable of Δ. In the **operation case**, ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ for the total cell τ_Δ.
- Interchange is therefore a directed cell, and its reverse is not derivable from `coh` alone. On a single hom this is CaTT's rule.
- There are no definitional equalities other than substitution. Every equation is witnessed by a cell.

Composition, identities, whiskerings, associators, unitors and interchangers are all coherence heads over globular pasting contexts.

**Marks and the invertibility judgment.** A context declaration may carry the mark `inv`. The judgment Γ ⊢ t inv is the least one closed under the rules below. Notation:
- For Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ, a *generator* is g = x₁ ⊗ … ⊗ xₙ, with xᵢ a cell of Θᵢ of dimension dᵢ.
- The *Gray cell* g[γ] is the operation-case head over ΣD^{d₁} ∨ … ∨ ΣD^{dₙ}, applied to (x₁[γ], …, xₙ[γ]). It is a whiskering when one dᵢ is positive, and an interchanger when two or more are.

The rules:
- (mark) A variable declared `inv` is inv.
- (COH-inv) Every coherence-case head is inv.
- (OP-inv) An operation-case head coh_{Γ,A}[γ] is inv if g[γ] is inv for every top-dimensional generator g of Γ's Gray unfolding.
- (INV-fac) g[γ] is inv if some xᵢ with dᵢ ≥ 1 has xᵢ[γ] inv.
- (INV-obj) g[γ] is inv if every dᵢ = 0 and every xᵢ[γ] is inv.
- **(DES), the inverse destructors.** From Γ ⊢ t inv and Γ ⊢ t : u → v, there are terms
  ```
  t⁻ˡ : v → u        t⁻ʳ : v → u
  λ_t : t⁻ˡ ; t → id_v        ρ_t : t ; t⁻ʳ → id_u
  ```
  and λ_t, ρ_t are inv.
- **(DES-inv)** t⁻ˡ and t⁻ʳ are inv.

There is no β or η for the destructors. The terms of L are variables, coherence heads, and destructor terms. An L term is **invertible** if it has an L term in the opposite direction and L terms of the two cancellation types, recursively in every dimension (the coinductive notion of weakly invertible cell, built from L terms). By (DES), (DES-inv) and the marks on λ_t, ρ_t, every inv term is invertible in this sense.

**Intended model.** 𝒦 = Cat_(∞,ω), viewed as an oriented category in the sense of Gepner–Heine (*Oriented category theory*, arXiv 2510.10504). Its objects are (∞,ω)-categories, with functors, lax transformations and their higher cells, composed through Campion's Gray tensor (arXiv 2311.00205). The operation case gives the lax interchanger in the Gray orientation. `inv` means invertibility of the cell, and the destructors are interpreted by a chosen inverse. The rules above are sound there.

## 2. Strong cylinders and the reification statement

Let Δ be a globular pasting context. The **generic strong cylinder context** C_str(Δ) consists of:
- two copies Δ⁻ and Δ⁺ of Δ;
- for each 0-dimensional variable x of Δ, a 1-cell variable h_x : x⁻ → x⁺, not marked;
- for each positive-dimensional variable y of Δ, a **track** variable ŷ marked `inv`. Its type is the cylinder type obtained by pasting the tracks of the boundary of y. In low dimensions, for f : x → x′ and α : f ⇒ g:
  ```
  f̂ : h_{x′} ∘ f⁻ ⇒ f⁺ ∘ h_x
  α̂ : ĝ · (h_{x′} α⁻)  ⇛  (α⁺ h_x) · f̂
  ```
  In higher dimensions, the track type of y is defined recursively by pasting the tracks of the globular source and target of y, with one fixed bracketing convention. Any two conventions differ by invertible coherences.

C_str(Δ) is a finite context, but in general not a pasting context. The two inclusions of Δ are substitutions Δ⁻, Δ⁺ : C_str(Δ) → Δ. For an L term t over Δ, the **track type** T(t) over C_str(Δ) is the type of the same shape as ŷ above, with t[Δ⁻] and t[Δ⁺] in place of y⁻ and y⁺, and with the already constructed tracks of the boundary of t in place of the boundary tracks.

**Head-local reification statement (HR).** Let c = coh_{Δ,B} be an admitted head, in either the operation case or the coherence case. Once tracks have been constructed for the proper boundary subterms of c, T(c) is inhabited by an invertible L term over C_str(Δ). These choices commute with substitution. For two composable strong cylinders, the direct track and the pasted track are joined by invertible L terms, coherently in every dimension.

## 3. What is known

The previous round, with proofs, is at <https://github.com/AHartNtkn/CaTTExp/blob/0d391ef6129b6c019c3938c1dc602ec74c58686c/notes/conjectures/answered/diagram-parametricity-r4-2026-12-14.md> (the problem statement, then Researcher Response 1 and its Appendices A–J). Notation: ELidₙ is the statement that parallel n-terms with equal strict image are joined by an inv identity-image (n+1)-term. FULLₙ is the statement that every strict n-cell between prescribed parallel boundaries lifts to an L term.

- **The destructors are necessary.** Without (DES), (HR) fails already at the unary composition head on D¹. Mark erasure preserves derivations, and a finite 2-category has p ⇒ q but no q ⇒ p.
- **Low dimensions** [R4, Appendices A–C, G–H, J]:
  - ELid₁ and FULL₂ hold on arbitrary marked contexts.
  - ELid₂, ELid₃, FULL₃ and FULL₄ hold on contexts with no marked 1-variable.
  - Every head of dimension ≤ 3 has an invertible track, with substitution compatibility at generic instances.
  - Every point-arity head has complete (HR) in every dimension [R4, §4].
  - Path heads with fixed 0-variables have coherent tracks [R4, Appendix F].
- **General relative fullness is false** [R4, §3]. In C = (A, B, f, g : A → B, p, q : f ⇒ g [inv], α, β : p ⇛ q [inv]), two marked 3-globes are glued along both marked 2-faces, and the result is unital and strongly loop-free. Let z = (ρ_p⁻ˡ ; ((α;β⁻ʳ) ▷ p⁻ʳ)) ; ρ_p : 1_f ⇛ 1_f, and let E_z : z;z ⇒ z;z be its Eckmann–Hilton term. Then t = E_z;E_z and w = 1_{z;z} have the same image in the strict localization 𝔉(C)[inv⁻¹], since inverting p, q, α, β adds no inner 3-generators. But they are separated in the doubly degenerate Gray 3-category of the strict braided groupoid on ℤ/3 with braiding label ab (double braiding 2 ≠ 0). So ELid₄ and FULL₅ fail in general, even without marked 1-variables. C is not a retract of any generic strong cylinder [R4, Appendix I], so (HR) is not refuted.
- **Shortcuts that fail.** No choice of representatives depending only on the strict image commutes with substitution [R4, §6]. Coinductive invertibility does not imply the inv judgment [R4, §7], so tracks to be substituted for marked variables need inv derivations. Benjamin–Markakis–Offord–Sarti–Vicary's naturality theorem (arXiv 2501.11620) requires depth ≤ 1, and a head of dimension n ≥ 2 has depth n.
- **Where the induction stalls** [R4, §§8, 11]. For a head c of dimension ≥ 2, transferring a track from an exact-boundary normal form N(c) needs boundary corrections of the same dimension as c, so assuming their tracks is circular. For path arities, sorting a grid of marked squares needs compatible refinements of weak boundaries whose substitutions are composites. For a dimension-3 head, the first composition comparison is a 5-cell at prescribed 4-boundaries, beyond FULL₄.
- **Why (HR) matters.** (HR) is exactly what is needed for every L term to have an admissible translation into spans and finite spines of models with strong transition maps. It is necessary (restrict the translation of Δ ⊢ c : B to one edge) and sufficient (induct on derivations).
- **Semantically the cell exists.** In every strict Gray-enriched category, the free Gray cylinder on Δ with the tracks inverted contains a cell between the images of c[Δ⁻] and c[Δ⁺].

## 4. Questions

**Q1 (main).** Prove (HR) for every head of L, with (DES) and (DES-inv), in every dimension, including the substitution compatibility and the coherence for composable cylinders. Otherwise give a head c and a proof that T(c) has no invertible inhabitant in the generic strong cylinder context.

**Q2 (main, the reduction).** Let 𝒞 be the class of contexts consisting of the generic strong cylinders C_str(Δ), for Δ a globular pasting context, together with the contexts of composites of finitely many such cylinders. Prove that L with (DES) satisfies ELidₙ and FULLₙ for every n on every context of 𝒞, relative to the strict localization at the track variables, with inv derivations for the identity-image connectors. Or find a context of 𝒞 where they fail, together with the braiding or other invariant that separates. If they fail, is there a weak replacement for the strict localization (for example, a target remembering the Eckmann–Hilton data) against which fullness on 𝒞 holds and still yields (HR)?

**Q3 (fallback, only if Q1 and Q2 are out of reach).** A structural characterization of the marked gluings for which ELidₙ holds in every dimension. For example: is it exactly those with no two marked cells of the same dimension glued along more than one common face?

## 5. What counts as a solution

A proof or disproof of Q1 in every dimension. Or a proof of Q2 on 𝒞 in every dimension, together with the derivation of Q1 from it. Otherwise Q3. A result for one further dimension is not a solution.

# Researcher Response 1

## Diagram parametricity R5: all-dimensional marking and cylinder homs

Date: 2026-12-14.

### Status

**R5 is not fully resolved.** The continuation proves two all-dimensional results on the exact cylinder class in the question: an invertibility criterion for raw terms, and an explicit presentation and contraction of every strict hom of every finite cylinder stack. The outstanding requirement is still the construction of terms at prescribed weak boundaries, together with their substitution and composition coherences.

Let C be a strong cylinder or finite stack on the unmarked pasting arity Δ. There is an actual typed diagonal substitution r from the term algebra of C to that of Δ. For every term u of ambient dimension at least two,

\[
C\vdash u\;\mathrm{inv}
\quad\Longleftrightarrow\quad
\llbracket u[r]\rrbracket\text{ is an identity}.
\]

For a well-typed u:s→t of ambient dimension at least two, this is also equivalent to equality of the two diagonal boundary images. Thus all inhabitants of that literal type have the same inv status. In every positive ambient dimension, the least inv judgment, coinductive L-invertibility, and strict invertibility of the localized image agree on terms over C. Object legs remain unmarked: in dimension one the criterion is the empty native path word, not the diagonal image. In particular, every inhabitant of a correctly formed HR track type is automatically inv, and the same holds for every existing higher connector between parallel inv tracks. This settles the marking obligation without asserting the existence of those inhabitants.

The strict homs are the strong Steiner complexes of tensor basis elements whose time intervals are ordered along the spatial factors. An explicit signed chain contraction and an explicit sequence of elementary basis-pair collapses reduce each nonempty hom to the original tensor hom. Every upper basis element removed by those collapses is marked. Strict localization at the tracks preserves the underlying augmented hom chain complexes. These are strict and chain-level statements; the compatible raw L realization of the collapses remains unproved.

| R5 obligation | Result of this investigation |
|---|---|
| Q1: HR for every head, with substitution and all composition coherences | Not proved or disproved. |
| Q2: ELid and FULL in every dimension on the cylinder class 𝒞 | Not proved or disproved; no counterexample in 𝒞 is established. |
| Q2: a weak replacement target yielding HR if strict lifting fails | No such comparison is constructed. |
| Q3: a complete structural characterization | Not obtained. |
| Q3's proposed condition on pairs of native marked cells | Disproved by Part III, including arbitrarily many stellar subdivisions. |

The new marking and strict-presentation results are in Parts I–II. The counterexamples retained in Part III disprove the specific proposed structural criterion, including an unbounded family of stellar subdivisions. They are not counterexamples in the cylinder class. None of these partial results meets R5 §5's requirement of a complete answer to Q1, Q2, or the full characterization in Q3.

### Assumptions and notation

The calculus, the least inv judgment, DES and DES-inv, and the sound braided model are exactly those stipulated in the supplied R5 file. Coinductive invertibility is identified with inv only on the cylinder class, by the proof in Part I; no such identification is asserted on arbitrary marked contexts.

Part I uses the all-dimensional fullness theorem on unmarked pasting contexts explicitly stated in R4 §3. Part III uses the fixed Eckmann–Hilton term and sound model already stated in R5 §3. The source attachment is preserved in the evidence archive as source/diagram-parametricity-r5.md. R5's accepted R4 proof source is [the pinned R4 report](https://github.com/AHartNtkn/CaTTExp/blob/0d391ef6129b6c019c3938c1dc602ec74c58686c/notes/conjectures/answered/diagram-parametricity-r4-2026-12-14.md).

No ordinary CaTT fullness theorem for arbitrary strong Steiner computads is added to R5's premises.

---

### Part I. Marking and invertibility on every strong cylinder and finite stack

#### Scope

This note proves marking results in every dimension for the exact rules of R5. It also adapts the controlled tensor-composition cylinder of Proof L in `r5-continuation-references/mixed-followup-v1.md` to those marking rules.

The related reference is written for L-plus, where all mixed cells are inverted. R5 has a different rule: a tensor atom is inv when one positive-hom-dimensional input is inv. Consequently the reference's argument that a mixed atom is marked merely because its Cartesian image is an identity cannot be imported into R5. The proofs below use the Gray image and the R5 rules instead.

No fullness theorem on arbitrary strong-cylinder contexts is asserted. The new criterion removes a marking obligation once a term with the required image has been constructed; it does not construct that term. The pasting-context FULL input is the explicit item “Fullness on pasting contexts” in R4 Section 3, preserved in the previous round linked by R5 Section 3; it is not a separate explicit bullet in R5's abbreviated known-results list.

Substitution notation is explicit throughout: \(\Delta\vdash r:\Gamma\) assigns each declared variable of \(\Gamma\) a term over \(\Delta\). It induces the map \(u\mapsto u[r]\) from terms over \(\Gamma\) to terms over \(\Delta\), and a strict semantic functor in that same direction. As an arrow in the usual category of contexts, this substitution instead has direction \(\Delta\to\Gamma\). These two directions are not identified.

#### 1. Identity-image criterion on an unmarked pasting context

Let

\[
\Delta=\Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_m
\]

be an unmarked globular pasting context. Write its consecutive 0-variables as a_0,...,a_m. Its strict Gray hom from a_i to a_j is

\[
\nu K_{ij},\qquad
K_{ij}=\lambda\Theta_{i+1}\otimes\cdots\otimes\lambda\Theta_j.
\tag{1}
\]

The empty interval is the Gray unit. Reverse nonempty intervals have no 1-cells. The complexes in (1) have positive free bases and strongly loop-free incidence orders. These are the stipulated pasting semantics, together with Steiner's tensor construction.

**Theorem 1.** If t is an L term over Delta of ambient dimension at least 2, then

\[
\Delta\vdash t\;\mathrm{inv}
\quad\Longleftrightarrow\quad
\llbracket t\rrbracket\text{ is an identity in its strict Gray hom}.
\tag{2}
\]

For a cell of positive hom dimension, the condition on the right is equivalently that its highest chain is zero.

##### Proof: inv implies identity

Induct on the inv derivation. There are no marked native variables. A coherence-case head has identity image. An INV-fac conclusion has a positive-dimensional tensor input whose image is an identity; its highest chain is zero, so the tensor atom has zero highest chain. An INV-obj conclusion is an identity because every degree-zero input is an ambient identity 1-cell. OP-inv then composes identity images. DES-inv sends an identity to its identity inverse, and the cancellation constructors have identity images. This simultaneously gives the corresponding implication for inv terms of ambient dimension 1.

##### Proof: identity implies inv

Use lexicographic induction on ambient dimension and the size of the raw term. A same-dimensional substitution argument is a proper subterm. An argument of smaller dimension is handled by the first part of the induction parameter.

A native variable has a nonzero basis chain, so it cannot satisfy the hypothesis. A coherence-case head is inv directly. Every well-typed destructor term is inv by DES or DES-inv, independently of the identity-image hypothesis. It remains to consider an operation-case head application H[sigma].

Decompose the generic arity of H into its consecutive suspended factors. Under sigma, its 0-variables form a nondecreasing sequence of the a_i: a decreasing step would require a strict 1-cell in a reverse nonempty interval of Delta. Each generic factor therefore maps into a consecutive target interval, and the nonempty intervals of distinct factors are disjoint and consecutive.

For a generic top tensor atom

\[
g=x_1\otimes\cdots\otimes x_r,
\]

its substituted highest chain is the tensor product of the corresponding highest chains of x_i[sigma], followed by concatenation of these disjoint target intervals. Concatenation only reassociates the tensor factors. It does not identify or cancel basis monomials. The highest chain of the total operation is a positive sum of these substituted atom chains.

By hypothesis this sum is zero. Positivity implies that each substituted atom product is zero. A degree-zero factor has augmentation 1 and is nonzero. A tensor product of nonnegative chains in free bases is zero only if one factor is zero. Thus each generic top atom has a positive-degree input x_i[sigma] with zero highest chain.

That input has ambient dimension at least 2 and no larger than the output dimension. The induction gives x_i[sigma] inv. INV-fac marks the atom g[sigma]. This holds for every top atom, so OP-inv marks H[sigma]. This proves (2). ∎

The argument permits destructor terms in substitution arguments. Their legality provides their inv judgments, and the first implication proves that their images in the unmarked pasting target are identities. No strict localization of a marked target is used in the positivity step.

#### 2. Reflection through a pruning substitution

The following syntactic observation is useful independently of Theorem 1.

**Lemma 2.** Let \(\Delta\vdash r:\Gamma\) be a well-typed L substitution, where Delta has no marked variables. Assume that every native variable of Gamma of ambient dimension at least 2 is either marked in Gamma or is sent by r to an unmarked native variable of Delta. Then for every term u over Gamma of ambient dimension at least 2,

\[
\Delta\vdash u[r]\;\mathrm{inv}
\quad\Longrightarrow\quad
\Gamma\vdash u\;\mathrm{inv}.
\tag{3}
\]

The unmarked ambient 1-variables of Gamma may be sent to arbitrary well-typed terms, including identities.

##### Proof

Induct on a derivation of u[r] inv, splitting first on the outer constructor of u.

If u is a variable, either it is marked in Gamma, or its image is an unmarked native variable of Delta. The latter cannot conclude an inv derivation: the only rule with a variable as its conclusion is the mark rule. Hence u is marked.

If u is a destructor term, its own source typing derivation already supplies u inv by DES or DES-inv. No reflection of a possibly ambient-1 destructor operand is necessary.

Otherwise u is a head application. Ordinary substitution retains that head and its arity. Reflect a COH-inv conclusion directly. For an OP-inv conclusion, reflect each premise on its generic top atom using the shorter inv derivation. In an INV-fac premise, the chosen argument has positive hom dimension and hence ambient dimension at least 2; apply the induction to that argument and then the same INV-fac rule. INV-obj cannot be the final rule for a positive-hom-dimensional atom. There are no remaining constructor cases. ∎

The dimension restriction is essential. An unmarked ambient 1-variable can map to an identity, whose inv judgment need not reflect to that variable.

#### 3. An exact marking criterion on strong cylinders and finite stacks

Let C be C_str(Delta), or a finite stack of strong cylinders on the unmarked pasting context Delta.

**Lemma 3.** There is a well-typed substitution

\[
\Delta\vdash r:C
\tag{4}
\]

with the following values:

- every row copy of a native variable y is sent to y;
- every ambient 1-leg is sent to the chosen identity 1-term;
- every positive track is sent to an inv term with identity strict Gray image.

##### Proof

Assign the row variables and 1-legs as stated. Process positive track declarations in increasing dimension. Their lower tracks have already been assigned identity-image values. Consequently the two strict images of the assigned track boundary agree: the row copies agree, and every lower cylinder comparison becomes an identity.

The actual two boundary terms are parallel because the previously assigned entries constitute a typed substitution on the earlier declarations. Apply the supplied prescribed-boundary FULL theorem over Delta to the strict identity between their images. The resulting track value has identity Gray image and is inv by Theorem 1. This makes the assignment to the marked track legal. Repeat through the finite context. The same procedure applies to each row transition of a finite stack. ∎

**Theorem 4.** For any term u over C of ambient dimension at least 2,

\[
C\vdash u\;\mathrm{inv}
\quad\Longleftrightarrow\quad
\llbracket u[r]\rrbracket\text{ is an identity}.
\tag{5}
\]

##### Proof

The forward direction is substitution preservation of inv followed by Theorem 1. For the converse, Theorem 1 marks u[r]. Apply Lemma 2: the unmarked positive-dimensional row variables map to unmarked native variables, and all positive track variables are marked. The unmarked 1-legs do not obstruct the dimension-restricted reflection. ∎

##### Consequences

1. If an eventual ELid connector over C has identity image in the strict localization at the track variables, it automatically has an inv derivation. Indeed, (4) sends every track to an identity and hence induces a functor out of that localization. Its value on the connector is an identity, so (5) applies.

2. More generally, any candidate HR track whose strict image collapses to an identity under (4) is inv. Thus proving only coinductive invertibility is unnecessary for such a candidate: its exact collapse image is a sufficient syntactic marking certificate.

3. These statements hold in every dimension and on every finite stack. They do not establish ELid or FULL: they test and mark a term after its existence has been established.

#### 3.1 Coinductive invertibility and the least inv judgment agree on the cylinder class

The distinction between coinductive invertibility and the inv judgment remains valid in arbitrary marked contexts. On the particular class C of R5 it can be removed.

**Lemma 5.** In the free strict Gray interpretation of an unmarked finite pasting context, every coinductively invertible positive-dimensional cell is an identity.

##### Proof

At ambient dimension 1, the outer graph is directed along the ordered pasting vertices. An invertible 1-cell must admit a 1-cell in the opposite direction. Both can exist only at one vertex, where the only 1-cell is the identity.

Fix an outer hom for the remaining dimensions. It is nu(K) for a finite-dimensional strong Steiner complex K as in (1). Above the dimension of K every cell is an identity. Descend on hom dimension. If an n-cell f is coinductively invertible, its cancellation witnesses are invertible (n+1)-cells. By the descending induction these witnesses are identities. Thus its composites with inverse cells are strict identities. Highest chains of top composites add and have nonnegative coefficients. Their sum can be zero only when the highest chain of f is zero. Therefore f is an identity. ∎

**Lemma 6.** In any well-typed context with no marked ambient 1-variable, an ambient 1-term with empty strict word has an inv derivation, provided its strict 1-dimensional interpretation is the free path category on its native 1-graph.

##### Proof

Use induction on the raw term. A native 1-variable has a nonempty one-edge word. A coherence-case 1-head is inv. A well-typed DES term is inv already. An operation-case 1-head has a path arity, and its output word is the concatenation of the words of its 1-dimensional arguments. If this concatenation is empty, every argument word is empty. The induction marks every argument, so INV-obj marks its degree-zero tensor atom and OP-inv marks the operation. ∎

For cylinder stacks the condition on the strict 1-dimensional interpretation holds. No native 1-variable is marked, and every inv 1-term has empty word by the converse structural induction on its inv derivation. DES therefore introduces no inverse of a nonempty native path. Higher tracks and their inverse constructors do not alter the strict 1-dimensional boundary paths.

**Theorem 7.** On every context C in R5's cylinder class, an L term of positive ambient dimension is coinductively invertible if and only if it is judged inv. Using the strict-localization interpretation of R5 Q2, these are also equivalent to strict invertibility of its image in the localization at the track variables.

##### Proof

The inv-to-coinductive implication is supplied by DES and DES-inv.

For ambient dimension at least 2, transport an entire coinductive inverse family along the substitution (4). Its strict interpretation is a coinductive inverse family in the free Gray interpretation of Delta. Lemma 5 makes the image of u[r] an identity. Theorem 4 then gives u inv.

For ambient dimension 1, the native 1-graph of a finite cylinder stack is acyclic. Label a vertex by its row and its original outer pasting-vertex index. Every horizontal native arrow increases the original vertex index, and every cylinder leg increases the row. A positive linear combination of these two indices gives a strictly increasing rank along every native edge. A nonempty native path therefore has distinct endpoints and has no reverse path.

A coinductively invertible 1-term has an opposite 1-term. Its strict word must consequently be empty. Lemma 6 gives its inv derivation. ∎

For the strict semantic clause, Ara–Lucas, Proposition 6.4, proves that a Gray tensor cell is strictly invertible when one positive-dimensional factor is strictly invertible; their Section 6.3 specifies strict inverses. Apply the proposition repeatedly to the factors of a tensor atom. A degree-zero atom is an outer composite of ambient 1-cells, so it is strictly invertible when all those factors are. These are the strict inverse laws interpreting INV-fac and INV-obj. Together with identity images of COH, composition of strict inverses for OP, and strict inverse/identity-cancellation interpretations for DES, they make every inv term's localized image strictly invertible. This justifies the strict-Gray soundness property required by Q2's interpretation; it is not inferred merely from soundness in an arbitrary weak oriented category.

Conversely, the strict semantic version of (4) sends every track to an identity and therefore factors through the strict localization. A strict inverse in the localization maps to a strict inverse in the unmarked pasting model. In ambient dimension at least 2, Lemma 5 makes the diagonal image an identity, and Theorem 4 gives inv. In ambient dimension 1, localization at tracks of dimension at least 2 adds no ambient 1-generators. A strict inverse would provide paths in both directions in the same acyclic native 1-graph, so the path is empty and Lemma 6 applies.

The forward diagonal argument in fact needs only a semantic weak inverse: its image is coinductively invertible and hence an identity by Lemma 5. Thus whenever the localized strict model interprets the rules as above, all three notions agree on the terms of C, and for ambient dimension at least 2 they are equivalent to the identity test in (5).

The theorem is an existence statement about inv derivations. For dimensions at least 2, Theorem 4 supplies the stronger explicit certificate given by the collapse image. For dimension 1 the certificate is the empty native path word. The collapse image alone is not a dimension-1 criterion, because each unmarked cylinder leg collapses to an identity.

#### 3.2 HR reduces to inhabitation on these contexts

A strong Steiner complex has no nonzero positive cycle in positive degree. To verify this, choose an incidence-maximal basis vector b with positive coefficient in a proposed positive cycle. Unitality makes its positive boundary nonempty. A basis vector in that positive boundary must be cancelled by the negative boundary of another supported basis vector c. The strong incidence order then gives b<c, contradicting maximality. Consequently every positive-dimensional endomorphism in nu(K) is an identity: its highest chain is a positive cycle.

**Corollary 8.** Fix a head c over a generic cylinder or stack. Allow the arbitrary object legs required by R5. Suppose that tracks for its positive-dimensional proper-boundary terms have already been constructed and are coinductively invertible. Every L inhabitant of its specified track type T(c) is inv.

##### Proof

Theorem 7 marks the given tracks of positive-dimensional proper-boundary terms. Under (4) their strict images are identities. Each object leg is sent directly to an identity by Lemma 3; no invertibility of that leg is required. Both copies of c become the same strict cell, and every cylinder pad becomes an identity. The two strict boundaries of any inhabitant u[r] of the collapsed track type are therefore equal. It is an endomorphism in a strong Steiner hom, so the positive-cycle observation makes it an identity. Theorem 4 marks u. ∎

In particular, an actual lift of the canonical semantic HR prism is automatically inv. For the existence part of HR on the given cylinder class it is enough to construct a term of the required literal type. This reduction does not say that such a term always exists.

**Corollary 8a (criterion from the boundary type).** Let \(u:s\to_A t\) be any well-typed term over C of ambient dimension at least 2. Then

\[
C\vdash u\;\mathrm{inv}
\quad\Longleftrightarrow\quad
\llbracket s[r]\rrbracket=\llbracket t[r]\rrbracket.
\tag{6}
\]

Indeed, the forward implication follows from Theorem 4. Conversely, the displayed equality makes the strict image of u[r] a positive-hom-dimensional endomorphism in the appropriate strong Steiner hom. The no-positive-cycle argument above makes that image an identity, and Theorem 4 gives inv.

Consequently, inv is constant on literally parallel terms of ambient dimension at least 2. Moreover, if two parallel positive-dimensional terms are inv and a connecting term exists, that connector is inv: their diagonal images are equal identities, so (6) applies to the connector. This removes the marking obligation for higher comparisons between constructed tracks as well as for the initial HR track itself. It does not produce any missing connector.

#### 4. The controlled tensor-composition cylinder in R5

Fix hom dimensions p≥1 and q≥0. Let Theta consist of two top-composable p-globes

\[
g:u\to v,\qquad t:v\to w,
\]

and work over the unmarked pasting arity

\[
P=\Sigma\Theta\vee\Sigma D^q.
\]

Let y be the top generator of D^q. Proof L of the related continuation constructs, using positive chain maps and raw pasting-context FULL, an actual weak oplax cylinder from G(g,y) to G(g;t,y). It has the following strictly specified images:

- its top comparison has zero highest chain;
- its highest source pad has zero highest chain;
- its highest target pad has highest chain t⊗y;
- every other nonzero pad has highest chain a positive sum of t⊗b, with b a proper face generator of y.

The chain construction itself is independent of L-plus marking. It uses the collapse c(t)=0, c(w)=v and H(w)=t, with

\[
\partial H+H\partial=1-ic,
\]

then tensors with D^q. Exact weak faces are selected inductively over the single allowed pasting arity P. No SSC hypothesis is used for that raw lifting.

**Theorem 9.** Every comparison in this controlled cylinder is inv in R5 after any well-typed substitution sending t to an inv term. Neither g nor the second-factor inputs need be inv.

##### Proof

First mark only t in the source arity. Let

\[
P_0\vdash r_0:P
\]

be the literal pruning substitution to the first p-globe and D^q. Send t to the chosen identity on v, send w to v, and retain every other native variable. Since the two p-globes have globular attaching boundaries, these entries are literally well typed.

For every controlled comparison a, the highest chain of a[r_0] is zero: every nonzero summand of the original highest chain uses t, which the pruning kills. Theorem 1 marks a[r_0] in the unmarked pasting context P_0.

Apply Lemma 2 to reflect this judgment to the source with t marked. Every native variable of ambient dimension at least 2 other than t maps to an unmarked native variable; this includes w when w has ambient dimension at least 2. The degree-zero case for w causes no problem because Lemma 2 imposes no condition on ambient 1-variables. Therefore a is inv with t marked.

Finally substitute the actual inv term for t. Substitution preserves the inv derivation. ∎

The right-package version uses the first-cell collapse from Proof L: c(t)=0 and c(u)=v. Its highest source pad, rather than its highest target pad, has chain t⊗y. The same pruning argument marks every pad.

#### 5. What this changes in the main induction

Theorems 1 and 4 settle two previously separate marking checks: identity-image witnesses over an unmarked pasting arity are inv, and identity-image connectors on the actual cylinder class are inv whenever they exist. Theorem 7 identifies coinductive invertibility with the least inv judgment on that class in every positive dimension. Corollary 8 reduces HR there to literal inhabitation. Theorem 9 transfers the controlled primitive tensor-composition construction to the exact R5 marking rules.

The controlled construction still supplies one fixed family of proper-face comparisons. It does not show that this family can be replaced by an arbitrary already assigned family, retaining every comparison literally. Nor does it turn an arbitrary raw head application into a primitive tensor expression at a prescribed weak boundary. Those are existence and compatibility questions; the marking criteria do not fill them.

In particular, this note does not import the SSC-dependent relative tensor-grid horn theorem, the L-plus assertion that native coinductive invertibility equals marking, or the local mates theorem's unproved global typed-template hypothesis.

#### 6. Why retaining subterms as opaque inputs does not supply boundary repair

There is a precise limitation on a proposed normalization by structural induction: retaining every proper input term as an opaque parameter does not by itself provide the comparisons needed to repair a weak boundary.

Take the unmarked context

\[
\Gamma=(A:\star,B:\star,u:A\to B,v:A\to B).
\]

Its free strict Gray interpretation has two distinct 1-generators u and v and no nonidentity 2-cells. Therefore no L term u⇒v can exist over Gamma. This follows by interpretation in that strict category, and applies in particular to any proposed expression built from primitive composition, identity, whiskering, tensor, and structural operations.

Now let h(f) be a noncanonical unary 1-head over the arrow arity D¹. Its strict image equals the image of f. A boundary repair f⇒h(f) does exist over D¹, for example by its admitted coherence-case head. However it cannot be obtained from a uniform expression that treats f and h(f) merely as two opaque parallel 1-parameters: such an expression would give the impossible generic term u⇒v above. The repair must use the relation supplied by h's own syntax or an h-specific comparison.

Pasting FULL supplies that comparison, and Theorem 1 now gives its inv derivation. This solves its marking requirement. It does not provide its track. For an n-dimensional head, normalizers of the (n−1)-dimensional boundary terms have dimension n. Their tracks are therefore not supplied by an induction assuming HR only below n. They are also not raw proper subterms of the original head merely because they normalize such subterms.

This is not a nonderivability result for HR, and does not exclude a simultaneous construction that reserves tracks for distinguished normalizers. Such a construction must prove the required substitution fusion and compatibility with the already assigned boundary tracks. The generic opaque-parameter argument shows only that those obligations cannot be replaced by the assertion that all original input subterms were retained.

#### References

- R5, Section 1: the head rules and inv rules. R4, Section 3, the explicit item “Fullness on pasting contexts,” in the previous-round document linked by R5: <https://github.com/AHartNtkn/CaTTExp/blob/0d391ef6129b6c019c3938c1dc602ec74c58686c/notes/conjectures/answered/diagram-parametricity-r4-2026-12-14.md>.
- `r5-continuation-references/mixed-followup-v1.md`, Proof L, Sections 1–3 and 6: the positive controlled tensor cylinder, its exact weak lift, and the right-package orientation.
- R. Steiner, *Omega-categories and chain complexes*, tensor complexes and the tableau functor. <https://arxiv.org/pdf/math/0403237>.
- D. Ara and G. Maltsiniotis, *Joint et tranches pour les infinity-categories strictes*, Appendix B.4: positive chain homotopies and oplax transformations. <https://arxiv.org/pdf/1607.00668>.
- D. Ara and M. Lucas, *The folk model category structure on strict omega-categories is monoidal*, Section 6.3 and Proposition 6.4: strict invertibility of tensor cells. <https://arxiv.org/pdf/1909.13564>.

---

### Part II. Ordered-time homs, marked collapses, and strict localization

#### Status and scope

This note gives an all-dimensional presentation of the **strict, unlocalized**
Gray-enriched model of every finite stack of generic cylinders. It also gives
an explicit integral chain deformation retraction of each hom onto the
corresponding original tensor hom. The proof does not assert relative
fullness for raw L terms, or replace literal weak boundaries by their strict
images.

The construction applies to the standard recursive Gray cylinder types in
R5 §2. Their weak parenthesization is irrelevant to the strict model: the
strict boundaries are the interval-tensor tableaux described below. Marks
are retained, but the strict presentation is formed before localization.

The accompanying complete program `verify_r5_ordered_time_homs.py` checks
face closure, the differential, both signs in the contraction, its marked
support, and the chain identity on finite examples. The universal argument,
rather than the finite checks, proves the theorem for all dimensions.

#### 1. Dimensions and notation

Write the non-point pasting arity as

\[
\Delta=\Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_n,
\qquad T_i=\lambda\Theta_i.
\]

Its outer vertices are \(x_0,\ldots,x_n\). A basis element \(z\in T_i\)
of **hom dimension** \(d\) is a native variable of **ambient dimension**
\(d+1\), from \(x_{i-1}\) to \(x_i\).

Take a stack of \(m\) generic cylinders. Its outer vertices are
\(x_i^k\), where \(0\leq i\leq n\) and \(0\leq k\leq m\). The
unmarked ambient one-cells are the original endpoint one-cells at each
time and the vertical legs

\[
h_i^k:x_i^k\longrightarrow x_i^{k+1}.
\]

For each native \(z\in T_i\) of hom degree \(d\), the track
\(\widehat z^{\,k}\) has hom degree \(d+1\), ambient degree \(d+2\),
and is marked. In particular, tracking an original ambient one-cell
produces a marked ambient two-cell. No vertical leg is marked.

For integers \(a\leq b\), let \(I_{[a,b]}\) be the directed chain
complex of the path from \(a\) to \(b\). Its basis is

\[
v_a,\ldots,v_b\quad (\text{degree }0),\qquad
e_a,\ldots,e_{b-1}\quad (\text{degree }1),
\qquad \partial e_k=v_{k+1}-v_k.
\]

Set \(\ell(v_k)=r(v_k)=k\) and \(\ell(e_k)=k\),
\(r(e_k)=k+1\). These are the left and right time endpoints, not
globular source and target operators on the whole tensor.

#### 2. The ordered-time basis

Fix \(a\leq b\) and \(r<s\). Form the interleaved tensor

\[
Q_{a,b;r,s}
=\bigotimes_{i=r+1}^{s}\bigl(I_{[a,b]}\otimes T_i\bigr).
\tag{2.1}
\]

Define \(K_{a,b;r,s}\) to be the basis subcomplex generated by exactly
the tensors

\[
(u_{r+1}\otimes z_{r+1})\otimes\cdots\otimes(u_s\otimes z_s)
\tag{2.2}
\]

such that

\[
r(u_i)\leq\ell(u_{i+1})\qquad(r+1\leq i<s).
\tag{2.3}
\]

Each \(u_i\) is a time vertex or one adjacent time edge. Each \(z_i\)
is a basis element of \(T_i\). Its hom degree is

\[
\sum_{i=r+1}^{s}(|u_i|+|z_i|).
\tag{2.4}
\]

Condition (2.3) permits several time edges, provided their interiors do
not overlap and their order agrees with the outer spatial order. This
distinguishes a genuine stack from a single cylinder.

**Face closure.** Replacing a time edge by either endpoint can only shrink
its time interval. Replacing a \(T_i\)-basis element by a differential
face leaves all time intervals unchanged. Every term in the tensor
differential of (2.2) therefore satisfies (2.3). This proves that the
displayed basis generates a subcomplex.

The \(T_i\) are strong Steiner complexes. The path intervals and their
tensor products are also strong Steiner. Thus \(K_{a,b;r,s}\), as a
face-closed basis subcomplex of (2.1), inherits a unital strongly
loop-free basis. This uses Steiner's tensor-basis result and atomic
presentation theorem, [Steiner 2004, Example 3.10 and Theorems 5.6,
6.1, 7.1–7.3](https://arxiv.org/pdf/math/0403237).

For \(r=s\), define \(K_{a,b;r,r}=\mathbb Z[0]\): it represents the
unique vertical path \(h_r^a;\cdots;h_r^{b-1}\), including its identity
when \(a=b\). If either \(a>b\) or \(r>s\), the relevant hom is empty.

#### 3. Strict presentation theorem

**Theorem.** Before inverting the track variables, the free strict
Gray-enriched model of the \(m\)-stack has

\[
\mathfrak F(C_m(\Delta))(x_r^a,x_s^b)
\cong\nu K_{a,b;r,s}
\tag{3.1}
\]

in the nonempty cases above. These identifications preserve every native
endpoint generator and track generator, and are compatible with enriched
composition.

##### 3.1 The local cylinder boundary is the interval tensor boundary

Consider one spatial interval and one time edge. The endpoint variable
\(z^k\) is the atom \(v_k\otimes z\), and its track is the atom
\(e_k\otimes z\). The exact differential is

\[
\partial(e_k\otimes z)
=v_{k+1}\otimes z-v_k\otimes z-e_k\otimes\partial z.
\tag{3.2}
\]

For \(|z|=0\), this is the arrow from the old one-cell followed by the
right leg to the left leg followed by the new one-cell. For
\(z=\alpha:f\to g\) of hom degree one, its negative and positive top
rows are, respectively,

\[
(\alpha^k\triangleright h_i^k);\widehat g^{\,k},
\qquad
\widehat f^{\,k};(h_{i-1}^k\triangleleft\alpha^{k+1}).
\tag{3.3}
\]

These are R5's displayed two-cell cylinder boundaries in left-to-right
composition notation. In all dimensions the tensor atom is constructed
recursively by splitting the positive and negative parts of (3.2), then
doing the same for their common lower boundary. That is the standard
recursive oplax cylinder tableau. Consequently the iterated globular
faces agree, not only the top boundary chain. A chosen weak bracketing
has this same tableau after strict interpretation.

For several consecutive time edges, glue these local presentations
along the endpoint copies of \(T_i\). Freeness on the interval-tensor
atoms identifies the result with \(\nu(I_{[a,b]}\otimes T_i)\).

##### 3.2 Define the proposed enriched category

Use the grid vertices \(x_i^k\) as outer objects and (3.1) as homs.
Composition is induced by concatenating the tensor factors. More
explicitly, for

\[
a\leq b\leq c,\qquad r\leq s\leq t,
\]

the basis map

\[
K_{a,b;r,s}\otimes K_{b,c;s,t}
\longrightarrow K_{a,c;r,t}
\tag{3.4}
\]

concatenates the two lists (2.2). The last interval in the first list
ends at or before \(b\); the first interval in the second starts at or
after \(b\). Thus the new middle inequality (2.3) holds. Empty spatial
lists represent vertical paths and give the corresponding inclusions
with a larger time interval. Concatenation is associative and has the
empty tensor as unit. Steiner's tensor comparison turns (3.4) into the
required enriched composition functor.

##### 3.3 Its free enriched universal property

Assign the native variables of \(C_m(\Delta)\), with their prescribed
strict boundaries, to any strict Gray-enriched category \(D\). We must
show that this assignment extends uniquely to the category just defined.

A basis tensor (2.2) specifies, for each spatial factor, either an
endpoint-native atom at a time vertex or a track-native atom across a
time edge. Put each gap of vertical legs at the intervening spatial
vertex **before the next factor**. There is a unique such vertical
path, since its times form a consecutive subpath of the time chain.
The temporal inequalities are exactly the condition that these gap
paths run forward. Compose the factor atoms and those gap paths through
the Gray tensor in \(D\).

For a formal version of this assignment, cover \(K\) by the tensor
subcomplexes

\[
\bigotimes_i(\overline u_i\otimes T_i),
\]

where \(\overline u_i\) is the closure of one time vertex or one time
edge and the intervals satisfy (2.3). Each such tensor is interpreted
by composing the one-spatial-interval functors of §3.1, with the unique
gap paths. On the face of a time edge, the interpretation is its
specified endpoint diagram followed or preceded by the specified leg.
Thus intersections of these tensors have identical interpretations.
Moving the bracketing of a fixed gap path uses strict enriched
associativity and unit equalities. It introduces no equation between
different positive-dimensional factor cells.

The atomic presentation of the face-closed union now gives a unique
functor from \(\nu K\) to the relevant hom of \(D\). The constructed
functors commute with (3.4). Conversely, all their atom values were
forced by the native assignment and enriched composition. This proves
existence and uniqueness, hence (3.1).

##### 3.4 One layer as a sequence of tensor slabs

For \(a=0,b=1\), condition (2.3) permits at most one time edge. The
same complex is therefore the successive union of

\[
E_i=(T_{r+1}^{-}\otimes\cdots\otimes T_{i-1}^{-})
\otimes(I\otimes T_i)
\otimes(T_{i+1}^{+}\otimes\cdots\otimes T_s^{+}).
\tag{3.5}
\]

Its adjacent interfaces are

\[
C_i=T_{r+1}^{-}\otimes\cdots\otimes T_i^{-}
\otimes T_{i+1}^{+}\otimes\cdots\otimes T_s^{+}.
\]

This is the proposed serial-slab formula, now obtained as a special case
of the all-stack presentation.

#### 4. Which basis atoms have an inv derivation

Every atom in (2.2) with at least one temporal edge is the Gray composite
of endpoint-native factors, vertical one-cell paths, and at least one
track-native factor. That track factor has positive hom degree and is
marked. INV-fac therefore gives an inv derivation for the corresponding
tensor operation term. This conclusion includes atoms with several
temporal edges.

This is a positive marking statement. It does not infer an inv judgment
from arbitrary semantic invertibility. It also does not assert that
distinct such atoms have a connecting term.

#### 5. Explicit signed contraction

Let

\[
T=T_{r+1}\otimes\cdots\otimes T_s.
\]

There are positive augmented chain maps

\[
p:K_{a,b;r,s}\to T,\qquad i:T\to K_{a,b;r,s},
\]

where \(p\) sends every time vertex to the unit, every time edge to zero,
and \(i\) inserts \(v_a\) at every temporal position. Then \(pi=1\).

For clarity reindex the factors by \(1,\ldots,N\). Let \(R_j\) replace
the first \(j\) time coordinates by \(v_a\), killing a basis tensor if
one of those coordinates is an edge. Thus

\[
R_0=1,\qquad R_N=ip.
\]

All \(R_j\) preserve the ordered-time condition. On the path interval
define

\[
h(v_k)=\sum_{\ell=a}^{k-1}e_\ell,\qquad h(e_k)=0.
\tag{5.1}
\]

This has \(\partial h+h\partial=1-v_a\epsilon\). Define the
degree-one map \(H_j\) on a basis tensor by zero if some earlier time
factor is an edge; otherwise put

\[
\begin{split}
H_j\left(\bigotimes_{i=1}^{N}(u_i\otimes z_i)\right)
={}&(-1)^{\sum_{i<j}|z_i|}
\bigotimes_{i<j}(v_a\otimes z_i)\\
&\otimes(h(u_j)\otimes z_j)
\otimes\bigotimes_{i>j}(u_i\otimes z_i).
\end{split}
\tag{5.2}
\]

Every summand remains in \(K\). Indeed, if \(u_j=v_k\), a new edge
\(e_\ell\) in (5.1) ends at or before \(k\), while the next unchanged
time factor starts at or after \(k\). Its previous time coordinates
are all \(a\).

The tensor differential and (5.1) give

\[
\partial H_j+H_j\partial=R_{j-1}-R_j.
\tag{5.3}
\]

The sign in (5.2) is necessary: all preceding time factors have degree
zero after applying \(R_{j-1}\), but the preceding \(z_i\) need not.
Summing (5.3),

\[
H=\sum_jH_j,\qquad \partial H+H\partial=1-ip.
\tag{5.4}
\]

Hence every cross-hom chain complex is chain homotopy equivalent to its
original tensor hom. Each \(\Theta_i\) is a globular pasting diagram;
its underlying integral chain complex is connected and acyclic in
positive degree. The same is true of their finite tensor and therefore
of \(K\).

Here is an elementary-pair proof of the assertion about a pasting
diagram. Its context starts with one point and is built by elementary
pasting extensions. Such an extension adjoins a new \((d-1)\)-basis
element \(y\) parallel to an existing \(x\), and a new \(d\)-basis
element \(f\) with \(\partial f=y-x\). Parallelism gives
\(\partial y=\partial x\). Replace the basis vector \(y\) by
\(y'=y-x\). The new summand is exactly the contractible two-term
complex \(\mathbb Z f\xrightarrow{1}\mathbb Z y'\), with all old
chain groups and differentials unchanged. Reversing the finite sequence
of extensions leaves one augmented point. Tensoring the resulting chain
contractions gives the assertion for a finite tensor of the \(T_i\);
all chain groups are finite free abelian.

Every nonzero summand of \(H\) has a temporal edge. Section 4 therefore
marks every atom used by the contraction, including the atoms with a
negative coefficient. This is the exact algebraic reason the inverse
destructors are relevant to a possible weak realization.

##### 5.1 An explicit sequence of marked basis-pair collapses

The contraction has a finite cellular version. Suppose the first
\(j-1\) temporal coordinates have already been fixed at \(a\). For
\(k=b,b-1,\ldots,a+1\), pair each remaining basis element whose
\(j\)-th temporal factor is \(v_k\) with the basis element obtained by
replacing that factor by \(e_{k-1}\), leaving every other factor
unchanged. Both are admissible: the next temporal interval starts at or
after \(k\), and the preceding ones are at \(a\). Process these pairs
in decreasing total degree of all other factors. Here “other factors”
includes \(z_j\); only the designated temporal factor is excluded.

At its processing time the vertex-factor element is a free basis face
of the edge-factor element, with coefficient
\((-1)^{\sum_{i<j}|z_i|}\). A coface involving another factor has larger
other-factor degree and has already been removed. The other temporal
coface, using \(e_k\), belongs to the already processed time \(k+1\).
The edge-factor element has no remaining coface for the same reason.
Consequently each removal is an elementary integral basis-pair collapse.
Repeating for \(j=1,\ldots,N\) leaves precisely \(iT\).

Every upper element in these pairs has a temporal edge and therefore an
inv term by §4. The lower element can be unmarked. In the boundary of an
upper element, the two faces obtained by replacing its designated edge
by endpoints are the old and new endpoint tensors. Every other basis
face retains that edge and is marked. This is the precise support
property available for a proposed weak collar-elimination argument.
It does not identify the literal raw attaching terms with a chosen
native tensor presentation.

#### 6. Strict localization preserves the underlying hom chain complexes

This conclusion is about ordinary augmented chain complexes. It does
not say that positive cones, strict cells, or weak homotopy types are
unchanged.

**Lemma.** Let \(D\) be a strict Gray-enriched category and let \(S\)
be any collection of cells of positive **hom** dimension. Let
\(D[S^{-1}]\) be the enriched strict localization at those cells. Then
the canonical map induces an isomorphism

```math
U\lambda D(x,y)\ \xrightarrow{\cong}\
U\lambda\bigl(D[S^{-1}](x,y)\bigr)
\tag{6.1}
```

for every pair of outer objects. Here \(U\) forgets the positive cones.

**Proof.** Write \(A=U\lambda\). Steiner's monoidal comparison for
strong Steiner objects extends to arbitrary strict omega-categories by
separate colimits: every such category is a colimit of strong Steiner
objects, both tensors preserve colimits, and \(\lambda\) is a left
adjoint. Thus \(A\) is strong monoidal. The functor \(U\) is left
adjoint to giving an augmented chain complex its maximal positive cones.
Hence \(A\) is left adjoint to

\[
R(K)=\nu(K,\text{maximal cones}).
\]

Every positive-dimensional cell in \(R(K)\) is strictly invertible.
For an \(n\)-cell, exchange its two immediate \((n-1)\)-rows, negate
its top \(n\)-chain, and retain all lower common rows. These operations
give its inverse tableau. Its two top composites have top chain zero
and are exactly the required identity cells.

The monoidal adjunction induces the enriched change-of-base adjunction
\(A_*\dashv R_*\). Every enriched functor \(D\to R_*E\) sends the
cells of \(S\) to strict inverses. The defining universal property of
localization and then adjunction therefore identify, naturally in the
augmented-chain-enriched category \(E\),

\[
\operatorname{Fun}(A_*D[S^{-1}],E)
\cong\operatorname{Fun}(D[S^{-1}],R_*E)
\cong\operatorname{Fun}(D,R_*E)
\cong\operatorname{Fun}(A_*D,E).
\]

Yoneda proves \(A_*D\cong A_*D[S^{-1}]\), with the same outer objects
and composition maps, giving (6.1). The change-of-base adjunction can
also be read directly: adjoint the map on each hom and use the strong
monoidal comparison for \(A\) to translate the composition and unit
equations. This proves the claimed enriched adjunction without a
restriction to a fixed set of outer objects. ∎

All track variables of a cylinder stack have positive hom dimension.
Consequently its localized strict hom has the same underlying chain
complex \(K_{a,b;r,s}\), and the same positive-degree homology zero.
This rules out a separator that factors through a nonzero positive
homology class of the localized strict hom. It does not show that an
arbitrary weak-model invariant factors through that chain complex. In
particular, interpreting raw L coherence operations in a weak Gray
category requires that factorization to be proved separately.

##### 6.1 The known marked spheres are not strict retracts after localization

Let \(S_r\) be any of the marked tetrahedral contexts, including its
stellar subdivisions, constructed in
`r5-tetrahedral-gluing-obstruction.md`. Its sole nonidentity outer hom
has integral homology \(H_2\cong\mathbb Z\). All its marked variables
have positive hom dimension, so (6.1) gives the same homology after their
strict localization.

Suppose this localized model were a strict Gray-enriched retract of the
localized model of some cylinder stack. Let \(F\) be the inclusion
functor of the proposed retract and \(G\) its retraction, with
\(GF=1\). Restricting to the hom from the two outer vertices of
\(S_r\), applying \(U\lambda\), and then applying \(H_2\) would
give a retraction of \(\mathbb Z\) through the zero group, since every
nonempty localized cylinder-stack hom has \(H_2=0\). This is
impossible.

Thus these marked-sphere counterexamples do not become strict retracts
of the cylinder class after localization either. This statement does not
exclude a substitution carrying particular derived sphere terms into a
cylinder, and does not exclude other nonlinear weak-model invariants.

#### 7. What is not supplied by the contraction

The maps \(p\) and \(i\) are positive. The homotopy \(H\) generally
is not. If \(\sum_{i<j}|z_i|\) is odd, (5.2) has a negative
coefficient. Thus (5.4) does not give a positive map
\(I\otimes K\to K\), and cannot simply be read through \(\nu\) as
an oplax transformation in the unlocalized strict category.

Replacing negative coefficients by inverse terms also requires more
than linear algebra. It requires a compatible family of actual lower
comparison terms, followed by the top comparison with those literal
boundaries. The R5 continuation's controlled tensor-composition cylinder
provides such a family for one fixed generic two-globe comparison, but
does not promise compatibility with an independently prescribed lower
grid. It therefore cannot by itself turn (5.4) into raw L coherence.

A sufficient further theorem would realize the ordered-time contraction
by finite marked tensor-collar eliminations, **relative to every retained
lower-face term**, and show that nonnative raw heads with DES arguments
respect those eliminations. Neither statement is proved in this note.
They are precisely stronger than a chain contraction or homwise strong
Steiner presentation.

Consequently the presentation supplies a structured target for Q2, but
does not settle Q1, Q2, or the general characterization in Q3.

---

### Part III. A subdividable marked sphere refutes the pairwise-face criterion

The following construction concerns native codimension-one faces, and also maximal geometric faces after expanding composite boundaries. Its precise scope is stated in §4 below.

#### 1. The exact marked context


Take two 0-variables A,B and four unmarked parallel 1-variables

\[
f_0,f_1,f_2,f_3:A\to B.
\]

For every \(0\le i<j\le3\), declare a marked 2-variable

\[
e_{ij}:f_i\Rightarrow f_j.
\]

For every \(0\le i<j<k\le3\), declare a marked 3-variable

\[
a_{ijk}:(e_{ij};e_{jk})\Longrightarrow e_{ik}.
\tag{1.1}
\]

The semicolon in (1.1) is one fixed native binary composition of 2-cells within the hom A→B. The context has 16 native variables: two 0-variables, four 1-variables, six 2-variables and four 3-variables. Its maximum dimension is 3. No marked 1-variable is present.

Its sole nontrivial proper outer hom is the directed triangular presentation of the boundary of a tetrahedron. All 1- and 2-cells of this **hom** that are designated generators are marked; these are the global 2- and 3-variables above.

#### 2. Exact parallel 3-terms

Fix

\[
P=((e_{01};e_{12});e_{23}),\qquad Q=e_{03}.
\]

Let the chosen associator be

\[
b:(e_{01};e_{12});e_{23}
\Longrightarrow e_{01};(e_{12};e_{23}).
\]

Define

\[
U=(a_{012}\triangleright_1e_{23});a_{023},
\tag{2.1}
\]

\[
V=(b;(e_{01}\triangleleft_1a_{123}));a_{013}.
\tag{2.2}
\]

Here \(\triangleright_1,\triangleleft_1\) whisker a 3-cell by a 2-cell under vertical composition of 2-cells. Both terms have the literal type

\[
U,V:P\Longrightarrow Q.
\]

Every edge e_ij is marked, so P and Q have inv derivations. Every a_ijk is marked, and b is coherence-case. Composition and whiskering therefore give inv derivations for U and V.

Now form

\[
d=U;V^{-r}:P\Longrightarrow P,
\qquad r=P^{-r},\qquad k=P;r,
\]

and

\[
z=(\rho_P^{-l};(d\triangleright_1r));\rho_P
 :1_{f_0}\Longrightarrow1_{f_0}.
\tag{2.3}
\]

The cell z has global dimension 3 and is inv. This is the literal substitution

\[
f\mapsto f_0,\quad g\mapsto f_3,\quad
p\mapsto P,\quad q\mapsto Q,\quad
\alpha\mapsto U,\quad\beta\mapsto V
\]

into the R5 Section 3 counterexample. In particular, no new formula for the Eckmann–Hilton operation is needed.

Let

\[
E_z:z;z\Longrightarrow z;z
\]

be the same suspended Eckmann–Hilton 4-term, and put

\[
t=E_z;E_z,\qquad w=1_{z;z}.
\tag{2.4}
\]

These are parallel raw 4-terms.

#### 3. Strict equality and finite separation

The free strict localization has one relevant strict ω-hom. It is generated in hom dimensions 0, 1 and 2 by the displayed f_i, e_ij and a_ijk, with the designated generators strictly inverted. It has no nonidentity generator in hom dimension 3 or above. Strict inversion adds no such generator. Every global 4-cell is therefore an identity, so

\[
\llbracket t\rrbracket=\llbracket w\rrbracket.
\]

Use the finite braided categorical group from R5 Section 3: its objects and automorphism labels are ℤ/3; tensor and composition add labels; its braiding has label c(a,b)=ab. Use its doubly degenerate Gray 3-category as the nontrivial hom in the stated suspension model.

Interpret all f_i at its unique object and all e_ij at its identity 1-cell. Assign

\[
a_{012}\mapsto1,
\qquad a_{013},a_{023},a_{123}\mapsto0.
\tag{3.1}
\]

All assigned positive-dimensional generators are invertible, as their marks require. Use the standard semistrict interpretation of the elementary associator and cancellation heads. Their labels are zero. Consequently

\[
U\mapsto1,\quad V\mapsto0,\quad z\mapsto1,
\quad E_z\mapsto1,
\quad t\mapsto2,\quad w\mapsto0.
\]

There is no global 5-cell between the last two values. Soundness excludes any L 5-term t→w. Thus ELid₄ and FULL₅ fail on this context.

This argument uses the same fixed sound model and elementary structural choices as the stipulated R5 obstruction. It does not assert that an arbitrary interpretation of a structural head has label zero.

#### 4. Exactly which face condition is satisfied

There are three different readings of “common face”; they should not be conflated.

##### 4.1 Native codimension-one globular faces

The faces of a marked edge e_ij are the two variables f_i,f_j. Two distinct edges share at most one such face.

The two immediate globular faces of a marked triangle a_ijk are the raw 2-terms

\[
e_{ij};e_{jk}\quad\text{and}\quad e_{ik}.
\]

Two distinct triangles share at most one of these literal raw faces. For example, a_013 and a_023 have the common target e_03. Their source composites are distinct.

Therefore no two distinct native marked cells of the same dimension have more than one common immediate globular face.

##### 4.2 Maximal geometric faces after expanding the composite boundary

View a triangle as the three-edge disk with boundary edges e_ij,e_jk,e_ik. The four triangles have edge sets

\[
\{01,12,02\},\quad\{01,13,03\},\quad
\{02,23,03\},\quad\{12,23,13\}.
\]

Every pair intersects in exactly one edge. Thus the counterexample also satisfies the restriction using maximal geometric common faces.

Counting **all** lower-dimensional faces would be a different rule: two edges can share the lower 0-boundaries A,B after suspension even when they share no 1-face. Such a count does not express the proposed “one common face” condition for adjacent globes. This note uses either of the two precise codimension-one readings above.

##### 4.3 All marked composite terms, or an attachment-history restriction

The condition fails if it quantifies over all marked **terms**: P,Q are parallel marked 2-terms, and U,V are parallel marked 3-terms. Those pairs are exactly the sphere isolated by the proof.

It also does not assert that every attachment uses only one disk of an existing boundary. The last triangular face closes a sphere. A condition forbidding that entire attachment is stronger than a condition inspecting pairwise intersections of native cells in the final context.

Therefore the result refutes the native-cell pairwise criterion. It does not refute a separately specified global condition on all composite attachments.

#### 5. Membership in the composite-face gluing class

Start from the suspended three-edge path

\[
f_0\xRightarrow{e_{01}}f_1
\xRightarrow{e_{12}}f_2
\xRightarrow{e_{23}}f_3,
\]

a globular pasting context, with its three 2-edges marked.

Attach a 3-globe along its marked source face, substituting e_01;e_12 for that face; its new target is e_02 and its new top cell is a_012. Attach another similarly along e_12;e_23, creating e_13 and a_123. Attach a third along e_01;e_13, creating e_03 and a_013. Finally attach the fourth 3-globe with its two marked 2-faces assigned to e_02;e_23 and e_03, creating a_023.

All substituted composite faces are inv by the displayed derivations. No step identifies two distinct existing native variables. This is a finite gluing construction using marked faces and ordinary term substitutions, including composite attaching faces of the kind already needed in the cylinder problem.

If “gluing” is instead restricted to inclusions of variable faces only, this particular presentation is outside that narrower class. The original R5 question would then need a separate definition showing how its composite-boundary cylinder contexts enter that class. This note does not silently replace variable-face inclusions by arbitrary substitutions.

#### 6. The global incidence invariant

In hom dimensions, write

\[
\partial e_{ij}=f_j-f_i,
\qquad
\partial a_{ijk}=e_{ik}-e_{ij}-e_{jk}.
\]

The signed 2-chain

\[
\omega=a_{012}+a_{023}-a_{013}-a_{123}
\tag{6.1}
\]

is a nonzero cycle. Its support uses all four triangles; pairwise face intersections do not detect it. The chain is primitive and spans H₂≅ℤ. H₁ is zero. The cochain assigning 1 to a_012 and 0 to the other faces evaluates ω to 1 modulo 3, which is the value of z in the model.

The underlying directed based complex is still unital and strongly loop-free. One compatible total basis order is

\[
A<f_0<e_{01}<f_1<e_{12}<a_{012}<e_{02}<f_2<e_{23}
<a_{123}<e_{13}<a_{013}<a_{023}<e_{03}<f_3<B.
\]

Thus neither that incidence property nor the stated pairwise face condition removes this marked obstruction.

The accompanying program `verify_r5_tetrahedral_gluing.py` checks exact raw route types, every relevant native face intersection, the chain complex and primitive cycle, the displayed strong order and unitality, and the finite braided model calculations. It does not claim to decide all-dimensional ELid for a general context.

#### 7. An explicit family under stellar face subdivision

The obstruction survives the following finite refinement without an appeal to an unspecified subdivision theorem. Subdivide one triangle a_ijk by a new largest vertex v. Keep its three old boundary edges and add marked edges e_iv,e_jv,e_kv and marked triangles a_ijv,a_jkv,a_ikv.

Put u=e_ij;e_jk, q=e_ik and w=e_kv. The finite 3-paste

\[
A=a_{e_{ij},e_{jk},w};
(e_{ij}\triangleleft_1a_{jkv});a_{ijv};a_{ikv}^{-l}
 :(u;w)\Longrightarrow(q;w)
\]

uses the fixed associator in its first position. Cancel the marked right edge w using the following seven-step paste, where r_x:x;1→x denotes the chosen right unitor for a 2-cell x:

\[
\begin{aligned}
u&\xRightarrow{r_u^{-l}}u;1\\
 &\xRightarrow{u\triangleleft_1\rho_w^{-l}}u;(w;w^{-r})\\
 &\xRightarrow{a^{-l}}(u;w);w^{-r}\\
 &\xRightarrow{A\triangleright_1w^{-r}}(q;w);w^{-r}\\
 &\xRightarrow{a}q;(w;w^{-r})\\
 &\xRightarrow{q\triangleleft_1\rho_w}q;1\\
 &\xRightarrow{r_q}q.
\end{aligned}
\tag{7.1}
\]

Call the result R. Every step is inv, and R has exactly the former type of a_ijk. Substituting R for that native triangle therefore maps the old counterexample terms to terms over the subdivided context.

In the finite model, assign a_ijv the former label of a_ijk and assign the other two new triangles label zero. Formula (7.1) has the old label. The double-braid separation consequently persists. The strict target still has no inner generator above dimension 2.

Each stellar subdivision replaces one triangular disk by three triangular disks, retaining its boundary and introducing no identification. Pairwise intersections remain at most one edge. Iterating this explicit operation gives counterexamples with arbitrarily many top-dimensional generators satisfying the same pairwise condition. This does not by itself exclude every bounded-neighborhood criterion: such an assertion would also need suitable contexts known to satisfy all-dimensional ELid with matching neighborhoods.

The refined family remains unital and strongly loop-free. Here is a basis-order construction valid for any finite ordered 2-dimensional simplicial complex with the orientation (1.1). Put A first. Process the vertices k in increasing order. Before placing f_k, process its incident edges e_ik with i<k in decreasing order of i. Immediately before e_ik, place every triangle a_ijk with i<j<k, in any fixed order. Then place e_ik. After all such edges, place f_k; put B last.

For each edge, f_i precedes e_ik and f_k follows it. For a triangle a_ijk, its negative face e_ij was processed at the earlier vertex j; its other negative face e_jk was processed earlier in the current decreasing-i loop; and its positive face e_ik is placed immediately afterward. Thus every required strong incidence inequality holds. Its iterated source and target faces are f_i,f_k and then A,B, each with coefficient one, proving unitality. This order construction applies after every finite stellar refinement above.

Homology preservation also has a direct integral chain calculation. Set

\[
\begin{aligned}
f'_v&=f_v-f_k,\\
e'_{jv}&=e_{jv}-e_{jk}-e_{kv},\\
e'_{iv}&=e_{iv}-e_{ik}-e_{kv},\\
a'&=a_{ijv}+a_{jkv}-a_{ikv}.
\end{aligned}
\]

These are unimodular basis changes. Their differentials satisfy

\[
de_{kv}=f'_v,\quad da_{jkv}=e'_{jv},\quad
da_{ikv}=e'_{iv},\quad
da'=e_{ik}-e_{ij}-e_{jk}.
\]

Thus the refined chain complex is the old one, with a_ijk replaced by a', plus three contractible two-term complexes. Its global H₃ remains ℤ. After r refinements the context has 16+6r native variables and 4+2r triangles. Every member of the family therefore remains outside the cylinder class for the reason proved in Section 8.

The checker verifies one complete raw stellar-subdivision paste, its model value, and the refined incidence order in addition to the original tetrahedral instance.

#### 8. This context is not a generic cylinder or a finite stack

The preceding hom-dimensional cycle becomes a global degree-3 cycle after suspension. The global based chain complex of this context has

\[
H_3(C_{\mathrm{tet}})\cong\mathbb Z,
\]

generated by the shifted chain ω. There is no degree-4 generator that could make it a boundary.

By the cylinder incidence calculation in R4 Appendix I, the chain complex of a stack of m generic strong cylinders on Δ is

\[
I_m\otimes K_\Delta,
\]

where K_Δ is the incidence complex of the globular pasting context and I_m is the cellular interval with m edges. The complex K_Δ has zero homology in positive degrees. The projection of I_m to its initial vertex is a chain homotopy equivalence: for vertices v_i and edges e_i:v_(i-1)→v_i, the explicit homotopy is

\[
h(v_i)=e_1+\cdots+e_i,\qquad h(e_i)=0,
\qquad dh+hd=1-jq.
\]

Tensoring this homotopy with K_Δ shows that every such stack has zero positive homology. Therefore C_tet is not isomorphic to any context in 𝒞. It also cannot be a strict retract of one, or a retract up to a homotopy inducing the stated chain homotopy: its nonzero H₃ would have to be a direct summand of zero.

This excludes a retract of the whole tetrahedral context. It does not prove that every individual derived sphere in a cylinder stack is trivial. An attempted transfer of the braided obstruction by derived terms must be analyzed separately.

#### 9. Limits of a homology-based replacement

The example shows that a global cycle invariant is necessary for this particular obstruction. It does not prove that vanishing H₂, or vanishing all cellular homology, characterizes all-dimensional ELid. A cellular homology class need not be represented by a sphere when the fundamental group is nontrivial, and higher operations can distinguish homotopy types with the same chain complex.

To promote a homotopy criterion to a complete answer for L, one would need an independently established comparison from this marked L syntax, including nonnative heads applied to destructor terms, to the relevant weak homotopy realization. The related ordinary-CaTT inverse-neutrality theorem is conditional on SSC and does not supply that unrestricted L comparison. Neither the tetrahedral refutation nor an undecidability assertion replaces that missing theorem.

---

### Part IV. A proposed cartesian lifting argument is false

The following proposed inference is false: a cartesian or polynomial free-term monad preserves globular maps that lift every prescribed globular boundary. The failure already appears for the free-category monad on directed graphs.

#### Proposition

There is a graph map p having the right lifting property against both graph globe-boundary inclusions such that the free-category graph map T(p) does not have that property. The monad T is cartesian.

#### Proof

Let X have two vertices 0 and 1 and exactly one edge e_ij:i→j for each ordered pair i,j in {0,1}. Let Y have one vertex * and one loop edge e. Let p send both vertices to * and every edge to e.

The 0-boundary lifting condition is surjectivity on vertices, which holds. A 1-boundary lifting problem specifies two vertices i,j of X and the edge e of Y. The edge e_ij is a lift. Thus p has both required lifting properties.

The graph T(Y) underlying the free category has one arrow e^n for every integer n≥0. Its identity arrow is e^0, the empty path. Every arrow of T(X) from 0 to 1 is a nonempty path. Under T(p), a path of length n maps to e^n, and the length is unchanged. Consequently no arrow from 0 to 1 maps to e^0.

The boundary consisting of the two distinct source vertices 0 and 1, together with the identity arrow e^0 in the target, is therefore an unfillable 1-boundary lifting problem for T(p).

For completeness, the free-category monad is cartesian because a path is its ordered list of edges and vertices. A pullback of graph maps lifts two paths with the same image by pairing their edges position by position. The unit's naturality square has unique lifting because its image consists of one-edge paths. For multiplication, a lift of a target path-of-paths uniquely partitions the lifted flat path at the same specified positions. These give the pullback properties of the functor, unit, and multiplication. ∎

The example also comes from an algebra map: X is the underlying graph of the indiscrete category on {0,1}, Y is the underlying graph of the terminal category, and p is the underlying map of their unique functor. Once algebra evaluation is applied, all loop paths in the terminal category become the identity. The free-term functor does not perform that evaluation.

If the finite graphs X and Y are instead regarded as globular sets with no cells above dimension 1, p already lifts every globular boundary: in dimension at least 2 there is no target cell and hence no lifting problem. Thus the counterexample to preservation also uses finite globular generator contexts.

The same example is all-dimensional. Regard the thin indiscrete groupoid K on {0,1} as a strict omega-category by adding only identity cells above dimension 1, and let p:UK→U1 be its underlying globular map. It lifts 0-boundaries and 1-boundaries as above. Any parallel pair of 1-cells in K is equal, because there is one arrow for each ordered pair of vertices. Every higher cell is an identity, so every parallel pair of higher cells is again equal and has its identity filler. Thus p lifts every globular boundary. The free strict omega-category map T_omega(p) nevertheless fails the same 1-boundary lifting problem: its 1-dimensional part is the free category on the underlying graph, so a nonempty path still maps to a nonempty path in the target loop generator.

There is also a direct version for the raw L free-term functor. Let I(x) be the fixed identity head over the one-point arity, applied to x. The target term I(*) has both endpoints *. A preimage under raw relabelling by p must retain the same head and its one-point arity, because substitution does not change the raw head constructor. It must therefore be I(i) for i=0 or i=1, and its two endpoints are equal. A variable maps to a variable, a different head retains that different head, and a destructor retains its destructor constructor, so none supplies another preimage of I(*). Hence the raw L free-term map also fails to lift I(*) between the distinct vertices 0 and 1. This argument uses exactly R5's absence of computation equations beyond substitution.

The complete checker `r5_cartesian_trivial_fibration_counterexample.py` verifies the graph lifting conditions and length preservation for every path of length at most 8. The proof for arbitrary length is the preceding length argument; the enumeration is only an implementation check.

This proposition does not refute HR or the relative algebra-extension statement discussed in Part V. It refutes the suggested proof that uses cartesianity or polynomiality alone. Algebra evaluation is essential to that proposed argument.

This does not invalidate a proof that pulls back a boundary-trivial fibration along a cartesian naturality square. Pullbacks preserve that lifting property. The false step is applying a cartesian free-term functor to an arbitrary boundary-trivial fibration and assuming the result still has the property.

---

### Part V. The exact unresolved step in the cylinder proof

Here is a local statement sufficient for the first nontrivial step of a contraction proof.

Let Γ be a context, let Γ ⊢ u:A, and adjoin

\[
 E=\bigl(\Gamma,\ v:A,\ e:u\to_A v\ [\mathrm{inv}]\bigr).
\]

At the level of term algebras, there is an evaluation map r:Term(E)→Term(Γ) that fixes Γ, replaces v by u and replaces e by an identity, with the induced DES interpretation. The inclusion j:Term(Γ)→Term(E) satisfies rj=1. These are term-algebra directions; the corresponding syntactic substitutions have the opposite context directions. A contraction of E relative to Γ requires comparisons between every term t over E and j(r(t)), with the comparisons of the literal boundary terms already fixed.

For a head application t=H[σ], the required new step is

\[
 \text{a term of the exact cylinder type between }
 H[\sigma]\quad\text{and}\quad H[(jr)\circ\sigma].
 \tag{3.1}
\]

The data for (3.1) include the previously chosen comparisons for every proper boundary subterm of H[σ]. The comparison must have the prescribed strict contraction image. It must be inv when it will be substituted for a marked track. The construction must respect generic instances, so that the comparison chosen for H is subsequently substituted, rather than independently chosen for each semantic value. At the next dimension it must compare the actual choices produced by two successive extensions, and repeat this requirement in every higher dimension.

Call this the **relative elementary-extension action statement**. This name specifies the displayed assertion; it is not an additional rule of R5.

Two weaker statements do not establish it:

1. A strict cell between the images of the two terms in (3.1) does not give an L inhabitant at their literal weak boundaries.
2. A comparison between two chosen inverse/cancellation packages does not give an action of H on the package comparison.

The statement is already an action theorem for a single varying positive-dimensional parameter. It is narrower than full HR, but an all-dimensional version is not among the R5 premises. A proof that the strict cylinder hom collapses through elementary pairs must therefore also prove this statement for the actual weak attaching terms of those pairs, or supply a different exact-boundary argument.

There is one further issue for applying an elementary-collapse theorem to cylinders: a native cylinder pair is generally not literally of the displayed form. For example, the track for f has boundary

\[
 f^-;h_y\ \Longrightarrow\ h_x;f^+.
\]

The unmarked leg h_x cannot be cancelled to replace f^+ by an old term. A homwise collapse instead contracts a value such as h_x;f^+, together with the operations that produce and use that value. Its proof must include those operations; an argument that only adds or removes a native variable v:A does not automatically apply.

#### Why the available theorems do not supply that step

The distinction is between constructing a cell with prescribed globular faces and making the chosen cell agree with a prescribed composite expression in previously transported faces.

Fujii–Hoshino–Maehara's fixed-whiskering results supply the former. Their padding construction compares instructions on a fixed globular pasting diagram. They do not assert an action of every raw L head on a cylinder with arbitrary composite attaching terms. See [FHM, Lemmas 3.2.7 and 3.2.10; Theorem 3.2.14](https://arxiv.org/pdf/2406.13240).

For structural terms over a graph, R4 constructs an ordinary weak category K_w for each fixed directed word w. Its vertices are raw 1-terms of that word, and every parallel structural boundary has an inv filler. The proposed grid proof must retain this filling property after adjoining arrows and higher cells with specified composite boundaries. Those attachments are algebraic pushouts. They evaluate the operations already present in K_w and therefore are not mere relabellings of a globular set. Part IV rules out using cartesianity alone for that inference.

The relevant multitensor theorem also retains a freeness hypothesis: [Batanin–Cisinski–Weber, Proposition 8.5 and Corollary 8.6](https://arxiv.org/pdf/0909.4715) assert their lifted contraction at sequences of free unary algebras, respectively free strict n-categories. They do not assert the required preservation for arbitrary contractible structural coefficient algebras and the subsequent computadic attachments.

The related reports have the following exact scopes.

| Result inspected | What it supplies | Missing application to R5 |
|---|---|---|
| Relative-coherence report, Part IV | All-dimensional fullness on unmarked globular contexts, from the stipulated pasting-context theorem and cartesian arities | A cylinder track is attached to composite boundary terms; its marks and DES are additional data. |
| Same report, Part VII | An exact ordinary-CaTT-to-L interpretation for the stated single-cut contexts | Its fullness application assumes ordinary CaTT fullness for strong Steiner computads with their actual weak attaching terms. |
| Mixed-cell continuation, Proof H | All-dimensional filling for the globular family of actual one-sided inverse/cancellation pairs | This does not give an action of every head on changes of those pairs, or compatibility with all composite attachments. |
| Same continuation, Proofs A–D | Ordinary reversible-cylinder action and subsequent inverse-extension comparisons, conditional on SSC fullness | SSC is used at the generic head-track construction. R5 does not assume it. |

The ordinary naturality construction in [Benjamin–Markakis–Offord–Sarti–Vicary](https://arxiv.org/pdf/2501.11620), pp. 3–4, explicitly restricts the relevant depths to at most one. The general arbitrary-depth head step is not one of its stated conclusions.

#### Countermodel search

The attempted central-label model does not give a cylinder counterexample. If an interchanger is assigned the scalar label

\[
I(a,b)=\phi(a)b,
\]

its subdivision comparison must contribute

\[
C(a_1,a_2;b)
=\bigl(\phi(a_1+a_2)-\phi(a_1)-\phi(a_2)\bigr)b.
\]

Including that forced contribution gives

\[
I(a,b)+I(-a,b)+C(a,-a;b)=I(0,b).
\]

The remaining unit contribution removes the proposed inverse-mate defect. Omitting the subdivision contribution violates an admitted L head. Moreover, a transport of every operation by bijective changes of coordinates gives an isomorphic model and cannot create noninhabitation. The detailed calculation and its restricted scope are in the evidence note r5-central-model-audit.md.

Neither this failed countermodel search nor the failed preservation argument proves HR. The missing exact-boundary action remains a mathematical obligation.

#### A concrete comparison still missing from the marked-collar argument

Fixed invertible pads do permit an unknown endpoint to be chosen. In one ordinary raw hom, let u:A→A′ and v:B→B′ be inv, and let p:A→B. Put

\[
q=u^{-r};(p;v):A'\to B'.
\]

Associativity, the actual right cancellation ρ_u, and the unitor give an inv term

\[
\nu:u;(u^{-r};(p;v))
\longrightarrow(u;u^{-r});(p;v)
\longrightarrow1_A;(p;v)
\longrightarrow p;v.
\]

Then ν^{-r}:p;v→u;q is the desired square. The construction retains the actual right inverse and right cancellation; it does not replace them by the independent left package. FHM's prescribed-boundary division supplies the corresponding iterated fixed-pad lifting statement.

The retained-grid problem has two already fixed endpoints. In Proof L, take t of hom dimension p and y of hom dimension one. A proper comparison γ can have highest chain t⊗b₀ for a zero-dimensional face b₀ of y. Suppose that after substitution the retained grid has already assigned β at that face. Even when their literal boundaries agree, the data and the required connector are

\[
\gamma,\beta:S\to T,
\qquad\llbracket\gamma\rrbracket=\llbracket\beta\rrbracket,
\qquad
\delta:\gamma\to_{S\to T}\beta,
\quad\llbracket\delta\rrbracket=1_{\llbracket\gamma\rrbracket}.
\]

For p=3, γ and β have ambient dimension four and δ has ambient dimension five. This is an instance of ELid₄, beyond the supplied low-dimensional bounds. Unmarked-pasting FULL constructs γ generically, but applying it to δ would also require a lift of the retained β and its literal boundary to that same pasting arity. The temporal-factor marking property does not give such a lift. Removing the invertible pads by division leaves the equivalent residual-loop nullhomotopy obligation; it does not construct that nullhomotopy.

This exhibits the precise boundary where the attempted induction stops. It is not a counterexample: no such incompatible pair in a genuine strong-cylinder context has been established, and coordinated choices of the proper comparisons might avoid an arbitrary reassignment. Part I proves that a connector with the required image is automatically inv if it exists.

---

### Part VI. The missing ordinary-CaTT comparison and the induction obstruction

#### Result

The separate attachment `r5-continuation-references/gray-steiner-r2.md` stipulates, in §2(1), all-dimensional relative coherence for ordinary CaTT on strong Steiner computads with the context variables as basis. The current R5 problem does not list that statement as a premise. I have not located a primary proof establishing the required version for the actual weak attaching terms of a CaTT context.

Campion's and Chanavat's pasting theorems establish the corresponding semantic freeness statements in their models of (∞,n)-categories. Applying those statements to the native CaTT term algebra requires an additional comparison theorem. The primary sources checked here do not supply that comparison.

This is not a disproof of the stipulated CaTT statement. It records the missing implication when that statement is used to solve R5 without an additional hypothesis.

#### 1. Exact version required

Let Γ be a finite ordinary CaTT context. Its declarations have their actual raw source and target terms. Suppose its strict interpretation is νK for a finite unital, strongly loop-free augmented directed complex K, with basis precisely the declared variables.

The needed statement is:

> For every pair of literally parallel CaTT terms u,v over Γ and every strict cell c:πu→πv in νK, there is a CaTT term w:u→v with πw=c.

In particular, when πu=πv the chosen cell c is the strict identity. This is prescribed-boundary fullness, not only existence of some weak presentation equivalent to νK. The weak attaching terms of Γ must be retained. A theorem allowing a different presentation or unrelated choices of lower boundary representatives is insufficient for the generic-cylinder application.

#### 2. Primary-source comparison

##### Campion

Campion's *An (∞,n)-Categorical Pasting Theorem* proves contractibility of the subdivision poset in Theorem 4.21 and proves semantic freeness and pushout preservation for torsion-free complexes in Theorem 5.11 and Corollary 5.12. Its ambient weak categories are the flagged/complete (∞,n)-categorical models specified in §2. The theorem does not identify a native CaTT free term algebra with that free semantic presentation.

Primary text: <https://arxiv.org/html/2311.00200v1>.

##### Chanavat

Chanavat's *A strengthened (∞,n)-categorical pasting theorem* extends the semantic pasting theorem to directed complexes with frame-acyclic molecules. Theorem 3.17 is a statement that the corresponding strict presentation is a homotopy polygraph; §3 specifies the ambient (∞,n)-categorical meaning. This enlarges the class of semantic presentations for which the result holds. It does not add a comparison with the native CaTT term algebra or a prescribed-raw-boundary reification theorem.

Primary text: <https://arxiv.org/html/2603.22242v2>.

##### The current native-CaTT status

Benjamin–Champin–Markakis, *A type theory for invertibility in weak ω-categories*, version 2 dated 19 November 2026, states in its introduction that construction of reversible cylinders over CaTT contexts is the missing ingredient for the proposed native semimodel structure. The introduction then describes comparison with homotopical models of (∞,∞)-categories as a subsequent objective. Its cited existing directed-cylinder construction is partial. These statements do not prove that the particular SSC premise is false, but they prevent treating the native comparison as an already supplied consequence of Campion's semantic theorem.

Primary text, introduction, pp. 1–2: <https://arxiv.org/pdf/2602.16602>.

Benjamin–Markakis–Offord–Sarti–Vicary's naturality construction has the depth restrictions already recorded in R5. It provides particular cylinder-composition terms, not the complete arbitrary-head action needed to convert a semantic pasting theorem into the displayed CaTT fullness statement.

Primary text: <https://arxiv.org/abs/2501.11620>.

#### 3. The attempted support induction

A possible direct approach would first prove that an unmarked strong-Steiner interpretation cannot erase a native generator from the dependency-closed support of a raw term. A strict cell μ could then be decomposed into smaller positive supports. Contractibility of its subdivision poset would suggest assembling the corresponding weak composites.

The proper nonidentity pieces do admit a strict support decrease. The same decrease does not hold for the higher identity-image corrections required to assemble their actual weak boundaries.

Here is the exact obstruction to that induction measure. Let f be a native 1-cell, and let n≥3. Take parallel (n−1)-terms u,v with

\[
 \pi u=\pi v=1_f^{(n-2)}.
\]

A coherence head c:u→v has dimension n. Suppose u and v have been compared to the same chosen (n−1)-term u₀ by

\[
 \eta_u:u\to u_0,
 \qquad
 \eta_v:v\to u_0.
\]

Both correction terms have dimension n, the same as c. Their strict images are iterated identities on f. All three strict supports are the dependency closure of f. The candidate normalized value for c is the paste of η_u with a chosen reverse of η_v.

Now substitute a diagram σ into the generic arity. A generic correction η_u[σ] need not be the correction selected separately for u[σ]. Even in the favorable case where both have the same literal target, comparing them requires an (n+1)-cell between parallel n-terms with the same strict image. Their support remains the support of f[σ]. Thus neither the output dimension nor the proposed positive-support measure decreases at this comparison.

Over the original globular pasting arity, the supplied fullness theorem supplies the comparison. After substitution into a context with composite attaching boundaries, appealing to the desired relative fullness for that comparison is circular. Retaining the generic correction as part of the data avoids an arbitrary reselection, but a complete proof must then construct the action of later operations on that retained correction. The subdivision poset alone does not construct that action.

This example demonstrates failure of the proposed induction measure. It is not a counterexample to relative coherence: the point/path cases are already covered by stronger supplied results.

#### 4. What a direct subdivision proof must add

To obtain the required CaTT theorem from a contractible subdivision poset, a direct proof would have to provide a syntactic realization with all of the following properties:

1. Every raw term and its complete weak boundary determine compatible data over the subdivision indexing construction.
2. Refinements have CaTT realizations retaining the exact weak attaching terms, not merely their strict images.
3. Every relation and every higher relation in the chosen subdivision contraction has a CaTT realization compatible with the realizations already assigned to its faces.
4. Substituting composite labels into a refinement does not require replacing a retained correction by an unrelated correction of the same dimension.

The pasting-context theorem gives local fillers when the entire comparison is already a substitution instance of one globular pasting arity. It does not itself establish that the comparisons in items 2–4 have that form. This exact realization statement, or a native comparison theorem implying it, is the remaining step in this route.

#### 5. A slab hom is not an identification of raw presentations

The strict category ν(I⊗λΘ) occurs as a hom of the genuine globular pasting arity

\[
 \Sigma I\vee\Sigma\Theta.
\]

It can also occur as a hom of a strong cylinder. These two facts do not identify their raw variable declarations. In the first presentation, the endpoint values arise from the two vertices of I tensored with the same Θ data; the mixed values are tensor operations. In the cylinder presentation, the two endpoint diagrams are independent declarations and their tracks are additional declarations with the specified composite boundaries.

There may be substitutions between the presentations, or maps inducing an isomorphism of the selected strict homs. The issue is whether their composites retain the original raw terms, with coherent comparisons at all their weak boundaries. The strict hom isomorphism does not assert this.

A global retract through a globular pasting presentation is already impossible for C_str(D¹). In the underlying directed graph its four vertices form a square. The vertices x⁺ and y⁻ are incomparable: there is no 1-cell in either direction between them. Every globular pasting context P has its 0-vertices in a linear order, with a directed 1-path from each earlier vertex to each later vertex. If strict functors

\[
 \mathfrak F(C_{\rm str}(D^1))\xrightarrow{i}\mathfrak F(P)
 \xrightarrow{r}\mathfrak F(C_{\rm str}(D^1))
 \quad\text{satisfied}\quad ri=1,
\]

then i(x⁺) and i(y⁻) would be comparable in that order. Applying r to the resulting 1-path would give a forbidden 1-cell between x⁺ and y⁻. The same argument applies after strict localization at the tracks, because those tracks have positive hom dimension and do not create new outer 1-paths.

This excludes that particular global-retract proof. It does not exclude a homwise weak comparison or a cylinder-specific normalization theorem. To use the slab description for R5, that remaining comparison must still retain the actual native track declarations and the weak boundaries of substituted L heads.


---

### Part VII. The actual groupoidal fibres and the remaining comparison

#### Result

The diagonal marking criterion proves that the relevant raw fibres are ordinary weak ω-groupoids. Their ordinary-CaTT computad presentations can also be described exactly. Every nonempty fibre has infinitely many distinct generator labels, including the raw term labels described below. These are not the finite ordered-time tensor presentations of the strict cylinder homs.

Two further implications are needed to apply the downloaded Grothendieck homotopy-hypothesis argument: an action of the required Grothendieck groupoid coherator on these actual fibres, and a computation of the realization of their actual presentations. Neither follows from the diagonal marking criterion or from the contraction of the finite strict hom chain complex.

#### 1. The fibre and its ordinary CaTT structure

Let C be a generic strong cylinder or a finite stack, let r be its diagonal-collapse substitution, and write

\[
 q:T_L(C)\longrightarrow\mathfrak F(\Delta)
\]

for strict interpretation after r.

First select an ordinary native hom X of the raw L model, by fixing its actual outer source and target. More generally, select an iterated native hom by fixing actual parallel lower boundary terms. The ordinary CaTT operations on X are given by literal suspension of ordinary CaTT heads, repeated for an iterated hom. The map q induces a strict ordinary-CaTT map

\[
 q_X:X\longrightarrow Z,
\]

where Z is the corresponding strict hom or iterated hom of \(\mathfrak F(\Delta)\).

Fix a **0-cell μ of Z**. Define X_μ by

\[
 (X_\mu)_0=\{x\in X_0:q_Xx=\mu\},
\]

and, in positive degree j, take the j-cells with image the j-fold identity on μ. This formulation also describes a fibre over a higher-dimensional strict cell: that cell must first be made a 0-cell by selecting its actual lower boundaries and passing to the corresponding iterated native hom.

The strong-Steiner target has no nonidentity positive-dimensional endocells. It also has no positive directed cycle through distinct cells. For the latter assertion, the chain of a composite is the sum of the chains of its factors. If the composite is an identity, its top chain is zero. Positivity makes every factor chain zero, so every factor is an identity.

Consequently X_μ is the full native subcategory on the displayed set of 0-cells. It is closed under all native CaTT operations. Indeed, the 0-vertices of a globular pasting arity form a directed string. If the output of its interpreted operation has both 0-faces μ, the images of that string give a directed cycle beginning and ending at μ. Every vertex image is therefore μ. Every positive argument then has identity image as well.

Every positive-dimensional cell of X_μ has ambient L dimension at least two and identity collapsed image. By the diagonal criterion it has an inv derivation. Its inverse and cancellation terms remain in X_μ, since their images are again iterated identities on μ. Thus X_μ is a Batanin–Leinster weak ω-groupoid under its ordinary CaTT action. The standard vertical compositions and identities can be chosen as the literal suspended native ones; if a different standard L head is used in the notation, its comparison with the native head is an invertible pasting coherence.

#### 2. Its exact free ordinary-CaTT computad

The fixed-hom root-parse construction gives a free ordinary-CaTT computad R_X with

\[
 F_W(R_X)\cong X.
\]

Here W is the ordinary CaTT monad. Every 0-cell is a generator. In positive degree a raw term is a generator precisely when its root is not an exact native suspended CaTT constructor. Such generators include variable roots, nonnative L-head roots and DES roots. The complete raw expression is its generator label. Source and target declarations are obtained by parsing its actual lower boundaries.

Let R_μ consist of those generators whose image has 0-boundary μ. Their boundaries belong to the same set. The closure argument in §1 also works in reverse for a native constructor: if its value belongs to X_μ, all its proper arguments belong to X_μ. Hence the raw root-parse proof restricts and gives

\[
 F_W(R_\mu)\cong X_\mu.
 \tag{2.1}
\]

This is an actual ordinary-CaTT computad presentation, not merely a generating map. Injectivity follows from literal constructor injectivity; surjectivity follows by parsing a native root recursively and otherwise taking its generator. The restriction is valid because every recursive argument stays in the fibre.

Every nonempty fibre has infinitely many 0-generators, even for a finite C. Starting with an ambient term a in the fibre, repeatedly form its top composite with the chosen identity on its literal target. The results have the same actual lower source and target as a and the same strict image μ. They are distinct raw terms because the language has no identity or associativity computation equations and their constructor counts strictly increase. Each is a 0-generator of R_μ. In positive degree, R_μ has one generator for every nonnative head instance H[σ] in the fibre, with the entire substitution written in its label, and for the DES roots in the fibre. Those labels are distinct unless their raw expressions are literally equal.

The finite ordered-time complex K describes the strict cylinder hom on its native tensor basis. Equation (2.1) instead describes the native CaTT algebra of **all raw L terms** in a selected fibre. A nonnative head H[σ] can give a new generator of R_μ even when its strict value is an identity and even when its label uses terms outside the fibre. Its attaching boundaries belong to the fibre; its internal label is not another native CaTT equation. This explains why R_μ cannot be replaced by the tensor basis of K.

#### 3. The Grothendieck-coherator interface remains substantive

The downloaded GHH argument concerns models of a Grothendieck **groupoid coherator**. Such a coherator provides operations for all of its admissible parallel pairs on globular sums. Its elementary-expansion theorem is an assertion about free extensions in that model category.

Equation (2.1) and the inv criterion give an ordinary CaTT algebra all of whose positive cells are weakly invertible. They do not specify the additional groupoid-coherator operations or verify their compatibility with the existing native operations. The two assertions must not be identified.

This distinction is explicit in Lanari's primary work. The discussion following Theorem 4.10, on pp. 15–16 of *A semi-model structure for Grothendieck weak 3-groupoids*, identifies a compatible path-object construction as sufficient to upgrade Batanin groupoids to Grothendieck groupoids. It does not assert that the upgrade follows solely from invertibility of every cell. Its recognition theorem is Theorem 3.1.

Primary text: <https://arxiv.org/pdf/1809.07923>.

Even if the appropriate coherator action on X_μ were supplied, the expansion theorem would still have to be applied to the actual presentation R_μ. The marked basis-pair contractions of the finite strict complex K are not yet elementary expansions of R_μ. They do not account for its generators indexed by arbitrary nonnative heads and by their actual inverse data.

#### 4. The proposed chain-matching shortcut

There is a concrete algebraic version of the remaining issue. Strictify the native free CaTT algebra in (2.1) and form its underlying augmented chain complex. Its chain groups are freely generated by the generators of R_μ, and its differential is determined by their actual parsed attaching terms.

Suppose an exact generic normalizer gives a generator κ_e with source e and target N_e. In that chain complex,

\[
 d[\kappa_e]=[N_e]-[e],
 \tag{4.1}
\]

where [N_e] means the native chain of the full target expression. Equation (4.1) can provide an algebraic matching pivot if the coefficient of [e] is −1 and [e] does not reappear in [N_e]. The source map makes e↦κ_e injective whenever these chosen normalizers are distinct raw generators with source exactly e.

To obtain an acyclicity proof, one still needs a matching that covers every extra generator, handles the generators already chosen as upper partners, and has no cycles or infinite descending paths. In particular, the targets N_e can involve atomic mixed-head instances and same-dimensional boundary-normalization generators. Formula (4.1) alone gives no decreasing order on those instances. The finite tensor matching on K does not define this larger matching.

At chain level, treating a designated boundary normalizer as an already paired upper generator may simplify the ordering problem. This is a possible route that is weaker than a full operation-preserving term contraction. It is not yet a matching or an acyclicity theorem for R_μ.

There are two additional conditions before a homology computation would imply the desired fillers:

1. The computed chain complex must compute the homology of the realization of the actual groupoidal fibre, with its chosen coherator structure. The homology of the strict localized cylinder's linearization does not establish this identification.
2. A Hurewicz argument needs the relevant connectedness and fundamental-group hypotheses for that fibre. The existing global ELid bounds apply to equality in the localized cylinder interpretation, whereas distinct localized cells can have the same collapsed image. They therefore do not by themselves supply those hypotheses. For higher μ, passage to an iterated hom also shifts the ambient dimensions of the required statements.

#### 5. Exact remaining implications

The route now has a proved starting point: X_μ is a free ordinary-CaTT algebra on the explicit computad R_μ, and every positive cell of X_μ is invertible.

The missing implications are:

\[
 \begin{gathered}
 \text{this actual native weak groupoid}
 \ \longrightarrow\
 \text{a model of the required Grothendieck coherator},\\
 \text{the marked contractions of the strict tensor basis}
 \ \longrightarrow\
 \text{a contraction or acyclic realization of }R_\mu.
 \end{gathered}
\]

Neither implication is supplied by chain contractibility of K. This audit has not constructed them. Thus the groupoidal-fibre route does not yet establish Q1 or Q2, although the diagonal marking theorem removes the separate invertibility obligation from any fillers that such a construction would produce.


---

### Part VIII. Verification and sources

#### Runnable verification

The evidence archive provides three complete Python programs. They use only the Python standard library.

```sh
python3 verify_r5_ordered_time_homs.py
python3 verify_r5_tetrahedral_gluing.py
python3 r5_cartesian_trivial_fibration_counterexample.py
```

The ordered-time checker verifies 4,583 basis vectors in seven tensor examples, including 945 with at least two time edges. It checks face closure, the differential, every partial and total signed contraction, the marked support of the homotopy, the explicit free-pair collapse order, the interval-track sign, and the enriched concatenation differential. The mathematical proof in Part II is universal; these finite calculations check its formulas and orientation conventions.

The tetrahedral checker verifies the literal bracketed boundaries of U,V,z, every required marking in its explicit term grammar, the seven-step subdivision replacement, both face-intersection tests, the chain differential, unitality and the strong order, the integral homology calculation, and the finite braided-model equations. It also checks the refined 22-variable example.

The cartesian-functor checker checks all prescribed graph edge boundaries and length preservation on 1,022 paths through length eight. The proof of nonlifting for arbitrary path length is the length-preservation argument in Part IV, not an inference from a finite search.

These programs are not full L proof assistants. The new marking theorem is proved by induction in Part I. The soundness assumption and the Eckmann–Hilton interpretation are the accepted inputs from R5; their use in the counterexample is explained in Part III. No executable result is presented as a proof of all-dimensional raw fullness.

Actual stdout, exit codes, and input hashes are recorded in r5-verification.json. The archive also includes the proof notes, the assembly program, and a SHA-256 manifest.

#### Related reports inspected

- [Gray–CaTT relative-coherence report, version 1](https://chatgpt.com/library?file_id=libfile_fde3_f-b2a00306f1308191b10accf356545efe_0229381dbd588191a49f76569cbe5ff1&account_id=personal), especially Parts IV and VII.
- [Mixed-cell continuation, version 0](https://chatgpt.com/library?file_id=libfile_fde3_f-571df0afde808191b48ce83c3b05786a_0229381dbd588191a49f76569cbe5ff1&account_id=personal), especially Proofs A–D and H.

The later continuation was also read: the complete version-1 snapshot, including Proof L's controlled tensor cylinders, is in r5-continuation-references/mixed-followup-v1.md. The relevant version-2 audit excerpt is retained separately. The separate Gray–Steiner problem's SSC premise is recorded in gray-steiner-premise.md and gray-steiner-r2.md. Its stated premise is not used as an unproved theorem in the new results.

Their read snapshots are included in the archive for the scope comparisons above. Results depending on SSC are retained as conditional results.

#### Primary references

- E. Cheng and N. Gurski, *The periodic table of n-categories II: degenerate tricategories*, especially the braided/Gray construction used by the R5 obstruction: <https://cahierstgdc.com/wp-content/uploads/2017/03/ChengGurski.pdf>.
- S. Fujii, K. Hoshino and Y. Maehara, *ω-weak equivalences between weak ω-categories*, arXiv:2406.13240v3: <https://arxiv.org/pdf/2406.13240>.
- M. Batanin, D.-C. Cisinski and M. Weber, *Algebras of higher operads as enriched categories II*, Proposition 8.5 and Corollary 8.6: <https://arxiv.org/pdf/0909.4715>.
- T. Benjamin, I. Markakis, W. Offord, C. Sarti and J. Vicary, *Naturality for Higher-Dimensional Path Types*, arXiv:2501.11620v3: <https://arxiv.org/pdf/2501.11620>.
- R. Steiner, *Omega-categories and chain complexes*, especially Example 3.10 and §§5–7: <https://arxiv.org/pdf/math/0403237>.
- D. Ara and G. Maltsiniotis, *Joint et tranches pour les infinity-categories strictes*, Appendix B.4: <https://arxiv.org/pdf/1607.00668>.
- D. Ara and M. Lucas, *The folk model category structure on strict omega-categories is monoidal*, Proposition 6.4: <https://arxiv.org/pdf/1909.13564>.
- T. Benjamin, C. Champin and I. Markakis, *A type theory for invertibility in weak omega-categories*, v2, introduction: <https://arxiv.org/pdf/2602.16602>.
- E. Lanari, *A semi-model structure for Grothendieck weak 3-groupoids*, Remark 4.11: <https://arxiv.org/pdf/1809.07923>.

### Remaining obligations

The unresolved statements are exactly the all-dimensional generic-cylinder head action, its substitution and composition coherences, cylinder-relative equality lifting/fullness, and a complete structural characterization of marked gluings. The marking obligation on the cylinder class is now discharged: an HR inhabitant automatically has an inv derivation. The missing existence proof must realize the strict tensor operations and marked collar eliminations with the prescribed actual weak faces, and must do so compatibly for nonnative head applications with DES arguments. The elementary chain collapse alone does not provide that realization. The counterexample family refutes the proposed pairwise native-face test without resolving the general characterization.

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: accepted, partial. Q1 and Q2 are unresolved; the Q3 example criterion is refuted; two all-dimensional results on the cylinder class are new.**

- *Scripts.* The evidence zip is in `tools/researcher-checks/diagram-parametricity-r5-evidence.zip`. I copied it to a separate run directory and ran the three checkers with `python3 -B` from there; all exit 0.
  - `verify_r5_ordered_time_homs.py`: 4,583 basis vectors in seven tensor examples (945 with at least two time edges): face closure, differential, the signed contraction and its marked support, the elementary collapse order, the interval-track sign.
  - `verify_r5_tetrahedral_gluing.py`: the Part III marked sphere (literal boundaries, markings, the seven-step subdivision, H₁ = 0, H₂ = ℤ, the ℤ/3 braided separation 2 ≠ 0) and the 22-variable refinement.
  - `r5_cartesian_trivial_fibration_counterexample.py`: Part IV, length preservation on 1,022 paths; the general proof is the length argument.
  The all-dimensional theorems are paper proofs.
- *Part I (new, checked at argument level).* On every generic strong cylinder and finite stack C over an unmarked pasting arity Δ, with the diagonal substitution r into Δ: for u of ambient dimension ≥ 2, C ⊢ u inv iff ⟦u[r]⟧ is an identity. Both directions are inductions over the inv rules (inv ⇒ identity) and over dimension and term size (identity ⇒ inv, using Theorem 1 on pasting contexts, where an identity Gray image forces some positive-dimensional tensor input to have zero top chain, so INV-fac applies). Consequences: inv, coinductive invertibility and strict invertibility after localization agree on the cylinder class in positive dimension, and **every inhabitant of an HR track type is automatically inv**. So the marking obligation of (HR) is discharged; only existence remains.
- *Part II (new).* Each strict hom of a finite cylinder stack is the strong Steiner complex of tensor basis elements with time intervals ordered along the spatial factors; an explicit signed contraction and an explicit sequence of elementary basis-pair collapses, each removed upper element marked, reduce it to the original tensor hom; strict localization at the tracks preserves the hom chain complexes. These are strict, chain-level statements.
- *Part III.* The pairwise-face criterion proposed in Q3 is false: a marked sphere glued from tetrahedra (no two marked cells share more than one face) has H₂ = ℤ and a ℤ/3 braided separation, also after any number of stellar subdivisions. It is not in the cylinder class.
- *Exact remaining step (Part V).* The "relative elementary-extension action statement": for an adjoined marked edge e : u → v, every head application H[σ] over the extended context is joined to H[(jr)∘σ] by a term of the exact cylinder type, built from the already chosen comparisons of its boundary subterms, generically in H, coherently in every dimension. Strict cells between images do not give it.
- *The SSC premise (Part VI).* The researcher could not find a proof of prescribed-boundary fullness for ordinary CaTT on finite strong-Steiner contexts (with the actual weak attaching terms) and does not use it. **That theorem is a verified project result:** `answered/relative-coherence-all-dimensions-r10-2026-11-21.md`, "What is known" item 55 (every finite strong-Steiner context satisfies RC_id(∞), and if the d-skeleton is relatively coherent every strict (d+1)-cell lifts at prescribed raw faces), with item 56 (RC_id(∞) iff homotopical for every finite CaTT context), verified in the r8 and r9 conversations. The researcher's Part VI.3 shows a naive support induction for it fails; that does not affect the verified proof. The follow-up states it as known.
- *Assessment (rule 12).* Five rounds; the reduction is now sharp (marking is automatic; the strict homs collapse; the missing piece is the relative elementary-extension action, equivalently prescribed-boundary fullness on cylinder contexts). The SSC theorem was not available to the researcher and may supply the comparison Part VI says is missing. Follow-up `outbox/diagram-parametricity-r6.md`: general questions only, with SSC and the Part I–II results as known.
