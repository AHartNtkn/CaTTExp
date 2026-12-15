# Reifying strong-cylinder tracks in a Gray-shaped CaTT with inverse destructors (round 6)

*A self-contained problem in the type theory of weak higher categories. §1 fixes the type theory, §2 the cylinder contexts and the statement, §3 what is known, §4 the questions.*

**What we are asking for.** Take a CaTT-style theory whose side condition is read in the free strict Gray-enriched category, and which has explicit inverse destructors for cells judged invertible. Every coherence head should be natural along strong morphisms, coherently. We ask for that statement in every dimension. It is now known that any inhabitant of the required track types is automatically invertible, that the strict homs of cylinder contexts collapse onto the original tensor homs by marked elementary collapses, and that ordinary CaTT has prescribed-boundary fullness on every finite strong-Steiner context. What is missing is the construction of the terms at prescribed weak boundaries, and its coherence.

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

Earlier rounds, with proofs: round 4 at <https://github.com/AHartNtkn/CaTTExp/blob/0d391ef6129b6c019c3938c1dc602ec74c58686c/notes/conjectures/answered/diagram-parametricity-r4-2026-12-14.md> [R4]; round 5 at <https://github.com/AHartNtkn/CaTTExp/blob/3b783324befa02352ce34aa49bfe069ae00c96f8/notes/conjectures/answered/diagram-parametricity-r5-2026-12-14.md> [R5] (each file is the problem statement followed by the researcher's response). Notation: ELidₙ is the statement that parallel n-terms with equal strict image are joined by an inv identity-image (n+1)-term. FULLₙ is the statement that every strict n-cell between prescribed parallel boundaries lifts to an L term.

- **The destructors are necessary.** Without (DES), (HR) fails already at the unary composition head on D¹ (mark erasure preserves derivations, and a finite 2-category has p ⇒ q but no q ⇒ p).
- **Low dimensions** [R4]. ELid₁ and FULL₂ hold on arbitrary marked contexts; ELid₂, ELid₃, FULL₃, FULL₄ on contexts with no marked 1-variable. Every head of dimension ≤ 3 has an invertible track, with substitution compatibility at generic instances. Every point-arity head has complete (HR) in every dimension. Path heads with fixed 0-variables have coherent tracks. FULL holds in every dimension on unmarked globular pasting contexts.
- **Marking is automatic on cylinders** [R5, Part I]. Let C be a generic strong cylinder or a finite stack of them over Δ, and r the diagonal substitution into Δ. For every term u of ambient dimension ≥ 2, C ⊢ u inv iff ⟦u[r]⟧ is an identity. Hence the inv judgment, coinductive invertibility and strict invertibility after localization agree on these contexts in positive dimension, and **every inhabitant of a track type T(c), and every connector between parallel inv tracks, is automatically inv.** (HR) reduces to inhabitation.
- **The strict homs collapse** [R5, Part II]. Each strict hom of a finite cylinder stack is the strong Steiner complex of tensor basis elements whose time intervals are ordered along the spatial factors. An explicit signed chain contraction, and an explicit sequence of elementary basis-pair collapses in which every removed upper element is a marked track, reduce it to the original tensor hom. Strict localization at the tracks preserves the hom chain complexes.
- **Ordinary CaTT has prescribed-boundary fullness on strong-Steiner contexts** (<https://github.com/AHartNtkn/CaTTExp/blob/3b783324befa02352ce34aa49bfe069ae00c96f8/notes/conjectures/answered/relative-coherence-all-dimensions-r10-2026-11-21.md>, "What is known", items 55–56; proved in that line's earlier rounds). For a finite ordinary CaTT context Γ, with its actual declared boundary terms, whose free strict ω-category is νK for a finite unital, strongly loop-free Steiner complex K with basis the variables: for all literally parallel CaTT terms u, v over Γ and every strict cell c : ⟦u⟧ → ⟦v⟧, there is a CaTT term w : u → v with ⟦w⟧ = c. More generally this relative coherence holds in all degrees exactly on the homotopical finite contexts.
- **General relative fullness is false** [R4, §3]. In (A, B, f, g : A → B, p, q : f ⇒ g [inv], α, β : p ⇛ q [inv]), two marked 3-globes glued along both marked 2-faces, the Eckmann–Hilton term of z = (ρ_p⁻ˡ ; ((α;β⁻ʳ) ▷ p⁻ʳ)) ; ρ_p squared and the identity have the same image in the strict localization but are separated in the doubly degenerate Gray 3-category of the strict braided groupoid on ℤ/3 (double braiding 2 ≠ 0). So ELid₄ and FULL₅ fail in general. This context is not a retract of a generic strong cylinder. A marked sphere glued from tetrahedra, in which no two marked cells share more than one face, gives the same kind of separation after any number of stellar subdivisions [R5, Part III]; it is not a cylinder context either.
- **Shortcuts that fail.** No choice of representatives depending only on the strict image commutes with substitution [R4, §6]. Benjamin–Markakis–Offord–Sarti–Vicary's naturality theorem (arXiv 2501.11620) requires depth ≤ 1, and a head of dimension n ≥ 2 has depth n. A cartesian trivial-fibration lifting argument fails (path length is preserved) [R5, Part IV]. C_str(D¹) is not a retract of any globular pasting context (x⁺ and y⁻ are incomparable) [R5, Part VI.5]. A support-decreasing induction for strong-Steiner fullness fails at identity-image corrections after substitution [R5, Part VI.3].
- **The exact missing step** [R5, Part V]. *Relative elementary-extension action:* for a context Γ, a term u : A, and E = (Γ, v : A, e : u → v [inv]), with j : Term(Γ) → Term(E) the inclusion and r : Term(E) → Term(Γ) sending v ↦ u and e ↦ identity, every head application H[σ] over E is joined to H[(jr)∘σ] by a term of the exact cylinder type, built from the already chosen comparisons for the proper boundary subterms, chosen generically in H (so that it is substituted, not reselected), with the same requirement for the comparisons between successive choices in every higher dimension. A native cylinder pair is not literally of this form (the track f̂ : f⁻;h_y ⇒ h_x;f⁺ cannot cancel the unmarked leg h_x), so the statement is needed for the composite values the collapses actually contract.
- **Why (HR) matters.** (HR) is exactly what is needed for every L term to have an admissible translation into spans and finite spines of models with strong transition maps.
- **Semantically the cell exists.** In every strict Gray-enriched category, the free Gray cylinder on Δ with the tracks inverted contains a cell between the images of c[Δ⁻] and c[Δ⁺].

## 4. Questions

**Q1 (main).** Prove (HR) for every head of L, with (DES) and (DES-inv), in every dimension, including the substitution compatibility and the coherence for composable cylinders. Otherwise give a head c and a proof that T(c) has no inhabitant in the generic strong cylinder context.

**Q2 (main, the reduction).** Prove FULLₙ for every n on every finite stack of generic strong cylinders, relative to the strict localization at the tracks, with the actual weak attaching terms retained (by the marking criterion, ELid and the inv derivations then follow). A natural route: realize the marked elementary collapses of the strict homs by L terms with prescribed weak faces, using the ordinary CaTT strong-Steiner fullness theorem homwise. Or give a cylinder stack and parallel terms with equal strict image that are not joined, with the separating invariant.

**Q3 (fallback, only if Q1 and Q2 are out of reach).** Prove the relative elementary-extension action statement above in every dimension, for every context Γ (or for every Γ in the cylinder class), or give a head H and a context where no generic comparison exists.

## 5. What counts as a solution

A proof or disproof of Q1 in every dimension. Or a proof of Q2 in every dimension, together with the derivation of Q1 from it. Otherwise Q3 in every dimension. A result for one further dimension, or for one further family of heads, is not a solution.

# Researcher Response 1

## Strong-cylinder reification in Gray-shaped CaTT: R6

**Resolution: Q1 holds in every dimension. Q3 also holds for arbitrary
well-formed marked base contexts.** The hypotheses are the results
expressly supplied in §3 of the R6 problem. The constructions and their
relative boundary lemmas are proved in the appendices below.

**Date:** 14 December 2026.

## 1. Result and scope

Under the premises stated in §3 of the supplied R6 problem, every admitted
L head has a strong-cylinder track in every dimension. The track has the
**actual prescribed weak type**, including the previously selected proper
tracks. The selected records commute with generic substitution and have
unit and composition comparisons, with coherent comparisons in every
finite higher degree.

The proof establishes Q1 by constructing a controlled auxiliary calculus
and a literal retraction back to L. It does not use Q2 as an assumption.
It does not claim prescribed-boundary fullness for all finite strong
cylinder stacks relative to their entire strict localization. Q2 remains
unasserted. Section 5 of the supplied problem expressly counts a proof of
Q1 in every dimension as a solution.

The elementary-extension consequence gives Q3 for arbitrary well-formed
marked Gamma. Its proof includes action of the actual ambient-one DES
packages. That case needs a separate argument: the inverse of a 1-cell
lies in the opposite outer hom. Section 9 gives the argument and the
elementary-extension construction; the appendices give their full
relative forms.

| R6 question | Result |
|---|---|
| Q1: coherent head-local reification in all dimensions | Proved, with the actual weak boundary tracks retained |
| Q2: full lifting of every localized strict cell on every finite cylinder stack | Neither proved nor disproved here; not used in the Q1 proof |
| Q3: relative elementary-extension action | Proved for every well-formed marked base context |

Thus this resolves the task by the first success condition in R6 §5.
It does not turn the stronger Q2 statement into an asserted theorem.

Every inverse, cancellation witness, and comparison in the construction
is an actual term. The two inverse candidates remain distinct. No beta
or eta law for DES, strict identity-cylinder algebra section, Gray
symmetry, or substitution-natural choice based only on strict images is
assumed.

## 2. Premises and notation

The following are used as premises because they are given in R6:

* prescribed-boundary ordinary CaTT fullness on finite strong-Steiner
  computads, with the declared weak attaching terms retained;
* L fullness on unmarked original globular pasting arities in every
  dimension;
* the cylinder/stack marking criterion in ambient dimensions at least
  two;
* the stated point-arity result and strict tensor description.

The native theory W is ordinary CaTT in a fixed outer hom. A raw L hom
is a free W-computad algebra: its nonnative raw head applications and
DES roots are distinct native generators, with their actual lower
types. This follows from the raw parse and the absence of additional
definitional equations.

R(Y) denotes the native algebra of full reversible cylinders in Y.
Its endpoint maps are d_0,d_1. An n-cell of R(Y) is a full n-cylinder;
reversing its time direction is distinct from taking an inverse in
native dimension n. The proof retains the full cylinder fields.

For a finite tensor complex K, K^w denotes the chosen weak native basis
presentation. In a one-factor interval its basis variables are the
original variables. A unary G coherence is a native operation and is
not used as a replacement basis variable. In an interval with at least
two factors, the designated basis values are the mixed atomic G heads.

## 3. The native lifting machinery

For every native equifibration p:C->D, the source map

\[
 q_p=(d_0,Rp):R(C)\longrightarrow
 C\times_{D,d_0}R(D)
\tag{3.1}
\]

is a globular trivial fibration. It lifts an exact target cylinder with
its proper records. The relative endpoint map

\[
 r_p:R(C)\longrightarrow
 (C\times C)\times_{D\times D}R(D)
\tag{3.2}
\]

is an equifibration. If p is a globular trivial fibration, r_p is one
as well. The latter hypothesis is essential when both actual endpoints
of a record are prescribed.

Native tensor templates P[n,q] supply the grid algebras

\[
 H_q(Y)_n=\operatorname{Hom}_W(W(P[n,q]),Y).
\]

Native SSC supplies their head operations and all actual weak faces.
There are corresponding left-parameter grids, finite pasting-parameter
grids, relative matching maps, and native left adjoints T_q and S_p.
They preserve the required relative collar lifting properties. Left
time transposition is proved by an explicit relative lift; it is not
obtained by exchanging Gray factors.

A completed native collar adjoins a new value together with an
invertible full normalization record to an old value. Its proper
invertible pads and its two separate inverse packages are retained.
It has the left lifting property against equifibrations and a strict
native retraction. A well-ordered completion of such collars over
W(K^w) remains full over nu K. The strict category nu K has only
identity invertible positive cells, so its weak comparison from the
completed native presentation is also an equifibration, hence a
globular trivial fibration.

The proofs use the native equivalence, division, and actual flat-package
lifting results of Fujii--Hoshino--Maehara, together with the explicit
SSC constructions in the appendices. Their flat package keeps the two
inverse choices separate; identifying them would change the argument.
See [omega-equifibrations, §4.4](https://arxiv.org/pdf/2511.09849) and
[omega-weak equivalences, §§3--4](https://arxiv.org/pdf/2406.13240).

## 4. Why opposite polydisc faces cause no inconsistency

For a strict tableau x in nu K, define S_K(x) by taking the basis
support of **all** tableau rows and closing under basis differentials.
Then

\[
 S_K(x\mathbin{\#_m}y)=S_K(x)\cup S_K(y).
\tag{4.1}
\]

The only row omitted by a composite is its internal matching m-face.
It is recovered from

\[
 x_m^+=x_m^-+\partial x_{m+1}^-.
\]

Positivity of the retained higher chains gives (4.1).

If p_i augments every tensor factor except the i-th, Steiner's atom
formula gives

\[
 \nu p_i\langle b_1\otimes\cdots\otimes b_k\rangle
 =\langle b_i\rangle.
\tag{4.2}
\]

This statement uses the full tableau, even when augmentation erases
the highest mixed chain. Atomic generation and (4.1) extend it to all
cells. The tensor formula and atomic generation are in
[Steiner, Example 3.10 and Theorem 5.6](https://arxiv.org/pdf/math/0403237).

For the unmarked ordered contexts used here, raw dependency support
equals the semantic variable support obtained from these factor
projections. The proof is induction on raw formation. OP totality uses
all arity variables; COH uses its full-support boundary; strict
substitution maps consecutive source intervals to consecutive target
interval blocks; and an unmarked inv term has identity strict image.
Both actual inverse terms and both actual cancellations preserve the
operand's dependency support.

A strict cell in a globe-boundary sphere is an iterated identity on
one globular generator. It cannot use the two competing top faces.
Therefore each raw term in an intersection of opposite polydisc
faces factors through one common lower polydisc, with its entire
written type. Previously selected retractions and full normalizers
agree there literally. This proves the consistency required to choose

\[
 r_{\mathbf d}:U_{\mathbf d}\to W(K_{\mathbf d}^w),
 \quad r_{\mathbf d}j_{\mathbf d}=1,
 \quad a_{\mathbf d}:j_{\mathbf d}r_{\mathbf d}\rightsquigarrow1
\]

compatibly with every parameter face. No fullness on a sphere context
is used, and arbitrary-substitution naturality of r is not asserted.

## 5. Native slot action and the unmarked outer legs

Select the native-H compatibility records of the atomic G families
generically over unmarked pasting arities. Native rectification gives
a strict native F and full anchors eta:F=>G. The transported action on
a given native cylinder gamma is the full paste

\[
 \operatorname{rev}(\eta_{d_0\gamma});R(F)(\gamma);
 \eta_{d_1\gamma}.
\tag{5.1}
\]

Its native-H compatibility is proved by expanding this formula and
cancelling the same retained eta records. Comparison of two
rectifications uses the same weak-family compatibility system and
retains both actual choices. Several active slots are handled by
induction on their number, simultaneously in all finite record
degrees. The native-H compatibility family in the last slot uses
only the previously handled active slots.

Strong cylinders also move the outer 0-cells. For each spatial input,
its given track is a reversible native cylinder

\[
 G(x_i^-,h_i)\rightsquigarrow G(h_{i-1},x_i^+).
\tag{5.2}
\]

Sweep from the last input to the first. Apply native slot action to
(5.2), and use the fixed polydisc balancing records to move the next
leg to the preceding cut. The final endpoints are exactly

\[
 G(F(\mathbf x^-),h_m),\qquad G(h_0,F(\mathbf x^+)).
\]

Balancing inserts a degree-zero tensor-unit parameter in an unmarked
pasting arity. It never reverses an unmarked h_i. For successive
strong cylinders, first whisker the two slabs into the same native
hom, then apply native time fusion. Full matching and retyping retain
the prescribed proper tracks and the actual balancing fields.

The same construction applies to one-native-pasting-parameter
compatibility records. At a balancing junction use the native-H
compatibility of the polydisc balancing family. Its value and native
action suffice; its strong action is not a premise of the sweep.

## 6. Normalization without an action circularity

The standard calculus is a typed auxiliary syntax. It retains named
fields for complete normalizers, compatibility records, actual
packages, and full q-lifts. A field name is not replaced by the raw L
expression interpreting it.

For native input words, construct one common normalization system

\[
 \eta_{\mathbf t}:N_{\mathbf t}\rightsquigarrow G(\mathbf t).
\]

The source values lie in the native tensor-basis algebra. Expanding a
native head decreases the lexicographic measure

\[
 \left(\sum_i\dim(t_i),\ \sum_i
             \#\operatorname{nativeHeadNodes}(t_i)\right).
\tag{6.1}
\]

The degree entry handles longer written boundaries in a lower
dimension. A head in a nonpreferred slot is commuted past the
preferred expansion using the fixed generic mixed comparison value.
All routes use the same stored G values and eta fields. Native
source corrections and full q-lifts retain every proper face.

The mixed comparison values are not assumed to have action. First
construct the entire diagram of eta and its native-H squares k_H as
values. Then view eta itself as a weak-native family into R(Y).
Its k_H values are precisely its native-H compatibility input.
Relative rectification constructs eta's action while preserving the
chosen N and G endpoint actions. Applying the native gauge theorem
to this comparison family gives action of k_H in its own native
pasting parameter. A final relative lift makes its projected endpoint
records literally the previously selected delta actions.

Balancing values for this whole diagram are prepared before the
action phase. Start with the flat-atom junction: for N(a,b)=G(a,b),
retain the actual B_G between G(G(a,b),h) and G(a,G(b,h)), both actual
endpoint normalization routes, and its prior full polydisc normalizer.
Relative polydisc comparison aligns that diagram with any previously
selected endpoint records and actions. Extend the one-input
whiskering presentation relative to that entire diagram. The actual
compositional balancing of a native word N is then a native paste of
these retained atomic junctions, the one-pasting-block compatibility
records, and native fusion. It is retained in the full native source
presentation before the new balancing normalizer of eta is constructed.
New same-image source paths do not replace it.
At each closure stage, all native input words of the preceding stage
are already available. This permits weak postcomposition to use a
larger old word without a decreasing-size claim. The union of these
finite stages is formed first; native slot action is then constructed
simultaneously, and the strong sweep uses only native actions of the
balancing records. It does not call a later stage's strong action.

## 7. Typed blocks and ordinary substitution

Normalization of a supplied argument cylinder uses its entire native
collar under T_q or the relative product construction. It does not
recursively normalize G applied to a higher-dimensional principal
normalizer field by the measure (6.1).

Every new native source field F(g) is retained as a formal standard
field with its exact native attaching word. Its action comes from
its complete q-record. The designation into the native control
presentation sends that field to its named native generator, so its
source type is literal before raw L evaluation.

An overlap is handled before extending an input collar. Saturate
the entire current input computad D with its G, delta, eta and higher
native-word families. Rectify this old family inside the old native
output control algebra C, then extend along the next approved
completed collar D->B relative to those records. Thus an old formal
G value and its records remain old native C expressions. A genuinely
new input field cannot occur in a previously installed G application,
because arguments were registered before that application. No new
unanchored path between two old aliases is adjoined.

For a later paired constructor z with actual full anchor e:b=>z,
normalize the literal older expression b[sigma] using the supplied
argument records. If its normalizer is chi_b, install z[sigma] with
the composite chi_b;e[sigma]. Retain the original e[sigma] separately,
with the actual cancellation/fusion comparison to
rev(chi_b);eta_z. This second collar is necessary: retaining only
eta_z would omit an actual constructor.

Whole-record substitution preserves these declarations and anchors.
The native completion remains full over nu K. Consequently the
standard calculus has prescribed-boundary fullness on every
unmarked original pasting arity, at the actual standard boundary.

## 8. Adding all original heads

Order original head labels by their finite formation dependencies.
Keep the already controlled native and atomic G names. When the
proper boundary of a remaining head h is already in the controlled
calculus T, fullness supplies an older term b_h of its **exact same
written type** and strict image. Generic unmarked L FULL supplies
a full anchor b_h=>h with the specified proper unit records.

The head-and-anchor transfer constructs the action of the new h and
of this entire anchor simultaneously. In one native hom Y use
p=d_0:R(Y)->Y. Since p is a globular trivial fibration, r_p is one
as well. Its lifting target fixes both whiskered endpoint anchors
and the known b_h track. A lift Phi_h retains their entire proper
boundary, and

\[
 \widehat h=R(d_1)(\Phi_h)
\]

has precisely the required track type. Iterated relative endpoint
maps give the unit, composition, and higher comparisons with both
actual previous records fixed.

Contextual paired extension preserves the fullness needed for the
next head. The limit uses only finite terms and finite requested
coherences. This yields an auxiliary calculus A and typed maps

\[
 L\xrightarrow{\alpha}A\xrightarrow{\beta}L,
 \qquad\beta\alpha=1_L
\]

literally on original terms, types, marks and substitution. Original
DES constructors evaluate to their original actual expressions. The
cylinder convention is chosen as the literal alpha-image of the
original convention. Applying beta to the auxiliary tracks proves
Q1 with the original weak faces.

An ambient-one-dimensional inv term over an unmarked original arity
has strict identity and, by support reflection, depends only on its
single endpoint 0-cell. It is a point-arity term. Its DES case is
covered by the point-arity construction: a point cylinder and its
finite stacks are unmarked paths, where the given unmarked FULL
theorem fills the actual track and higher comparison types. Higher ambient
DES cases are positive-dimensional in a fixed native hom and use
the actual native package theorem.

## 9. Ambient-one destructors and the arbitrary-context Q3 consequence

Let t:x->y be inv. Keep its actual two inverse candidates and actual
cancellation cells:

\[
 l=t^{-l},\quad r=t^{-r},\quad
 \lambda:l;t\Rightarrow I_y,\quad
 \rho:t;r\Rightarrow I_x.
\]

Here a;b means first a, then b. The actual paste

\[
 r\ \Rightarrow\ (l;t);r\ \Rightarrow\ l;(t;r)
   \ \Rightarrow\ l
\]

uses the inverse of lambda, association, and rho. It gives c:r=>l.
Consequently l also has a right cancellation, using t;c^{-1} followed
by rho. This auxiliary choice does not change lambda or rho and does
not impose a triangle identity.

Postwhiskering by t is a weak equivalence of native homs, with weak
inverse postwhiskering by l. Its unit and counit are built from these
actual cancellations. For weak inverse maps P,Q with actual unit
u:Id=>QP and counit e:PQ=>Id, and a given inv theta:P(a)=>P(b), define

\[
 d_a=P(u_a);e_{P(a)},\qquad d_b=P(u_b);e_{P(b)},
\]
\[
 \theta'=\operatorname{rev}(d_a);\theta;d_b,\qquad
 \beta=u_a;Q(\theta');\operatorname{rev}(u_b).
\tag{9.1}
\]

Native compatibility and the actual cancellation fields give
P(beta)=>theta. The two d terms explicitly correct the triangle
defects. This gives a mate with its actual comparison, not merely an
inverse up to an unspecified cell.

For all higher relative comparisons, rectify P to a strict native weak
equivalence F:X->Y and use

\[
 E_F=X\times_{Y,d_0}R(Y),\qquad p=d_1:E_F\longrightarrow Y.
\tag{9.2}
\]

The projection E_F->X is a globular trivial fibration. The endpoint
map makes p an equifibration; its cylinder projection H has
d_0H=F a and d_1H=p. Two-out-of-three makes H and then p weak
equivalences. Hence p is a globular trivial fibration. An endpoint is
stored with the actual gauge Fa=>Pa, so p has the raw P endpoint
literally. Relative lifts retain the entire earlier mate and comparison
records. No strict identity-cylinder section is needed.

Given the forward track alpha:t^-;h_y=>h_x;t^+, apply (9.1)--(9.2)
to the following actual pastes:

\[
 l^-;h_x;t^+\ \Rightarrow\ l^-;t^-;h_y
 \ \xRightarrow{\lambda^-}\ h_y
 \ \xRightarrow{(\lambda^+)^{-1}}\ h_y;l^+;t^+,
\tag{9.3}
\]
\[
 t^-;r^-;h_x\ \xRightarrow{\rho^-}\ h_x
 \ \xRightarrow{(\rho^+)^{-1}}\ h_x;t^+;r^+
 \ \Rightarrow\ t^-;h_y;r^+.
\tag{9.4}
\]

The unlabelled nonstructural steps use alpha^{-1}. Formula (9.3)
gives the track of l together with the track of the actual lambda;
(9.4) independently gives the track of r and the actual rho. Native
unitors and associators supply every written bracket and endpoint.
Before comparing a direct mate with a composite mate, both are
converted to records for the same final postwhiskering, or initial
prewhiskering. The relative lifts in (9.2) then give all higher
comparisons with their previous fields fixed.

Least-inv derivations are obtained syntactically. Work first in the
free formal record context in which every variable of ambient degree
at least two is marked. Every term in those degrees is inv by induction:
a positive-degree OP top atom has a positive native-degree factor;
the induction hypothesis and INV-fac apply, then OP-inv. The variable,
COH, and DES cases follow their rules. Thus the native higher lifts
are actual inv terms in that context. Admissible substitution transfers
their derivations to the original context. No converse from coinductive
invertibility to inv is assumed on an arbitrary marked context.

Now take E=(Gamma,v:A,e:u->v inv), with r(v)=u, r(e)=I_u and q=jr.
Construct the coherent identity comparison on Gamma using the unit
records of the proved head and DES actions. Its proper fields are
retained under extension. If v has positive dimension, native endpoint
lifting extends the track of u to tracks of v and e. In unpadded
notation their principal terms are e^{-r};C_u and the paste using the
actual rho_e:e;e^{-r}=>I_u. The full native lift supplies their exact
padded types. If v has dimension zero, its leg is e^{-r}:v->u, and
the track of e is rho_e followed by the actual unit comparison
I_u=>I_u;I_u. Old zero-dimensional legs remain identities.

For every head application, use its already selected generic track:

\[
 C(H[\sigma])=\widehat H[\sigma,q\sigma,C\sigma].
\tag{9.5}
\]

This is literal substitution and has the prescribed proper tracks.
The generic higher records give all successive comparisons. Destructor
substitution stays literal: for example q(e^{-l})=(I_u)^{-l} and
q(lambda_e)=lambda_{I_u}; these targets are not replaced by identities.
This proves Q3 for arbitrary marked Gamma without asserting FULL for
that Gamma.

## 10. Verification and proof status

The proof is mathematical; the accompanying programs are finite
checks of its chain and tableau formulas. They are not a CaTT or L
type checker and do not independently certify Q1.

| Program | Completed checks |
|---|---|
| `verify_r6_tensor_prisms.py` | 42 dimension pairs; 2,940 basis vectors; 17,640 prism atoms; 93,618 tableau rows |
| `verify_r6_grid_contractions.py` | 192 cases; 19,968 basis vectors; 59,904 prism atoms; 48 two-atom cuts |
| `verify_r6_face_support.py` | 100 tensor shapes; 5,392 atoms; 55,056 projected rows; 1,886 composable pairs/cuts; 2,172 sphere-factor checks |

All recorded checks passed. The third program uses the first program's
chain definitions; keep the scripts together. The evidence archive
includes the exact verification record and a SHA-256 manifest.

The appendices provide the complete native lemmas, relative action
constructions, typed normalization and overlap proofs, and the final
head extension. Their local scope statements distinguish the theorem
of each note from the combined theorem proved above. The superseded
term-only normalization candidate is retained only in the evidence
archive and is not a premise of this proof.

## 11. The separate exact-image requirement in Q2

Write pi:U(C)->D(C) for the interpretation of one raw native hom of
a finite cylinder stack into its full strict localization. Q2 requires
pi to lift every specified strict cell with the given literal weak
boundary. This is its globular trivial-fibration property. The native
criterion is weak equivalence together with equifibration; see
[Fujii--Hoshino--Maehara, Proposition 4.1.5](https://arxiv.org/pdf/2511.09849).

A comparison with the unmarked tensor hom could establish weak
equivalence without establishing that additional exact lifting property.
The localized hom retains nonidentity invertible cells, so the
gaunt-target argument used in the proof's native source presentations
does not apply to it. Nor does strictness of a target force arbitrary
chosen higher cancellation witnesses to be identities.

The separate scope appendix states a sufficient strict-compatible
normalization theorem and identifies its unproved hypotheses. Those
hypotheses are not used in Q1 or Q3. Their relative lifts retain actual
native records and their inv derivations; they do not additionally
prescribe the strict-localization image of each lifted action record.
No proof or counterexample for Q2 is asserted in this report.

## Proof appendix map

The full proofs follow. Local statements written as implications retain their hypotheses; the main argument above identifies where those hypotheses are discharged. References to another R6 filename refer to the corresponding appendix in this table. The earlier term-only draft and exploratory countermodel notes are excluded from the proof and retained only as historical material in the evidence archive.

| Appendix | Proof | Source note |
|---|---|---|
| [A01](#appendix-a01) | Native homwise fullness | `r6-homwise-fullness-notes.md` |
| [A02](#appendix-a02) | Actual native inverse packages and elementary action | `r6-elementary-action-notes.md` |
| [A03](#appendix-a03) | Relative grid fibrations | `r6-relative-grid-fibration.md` |
| [A04](#appendix-a04) | Native twisted-pair neutrality | `r6-native-twisted-pair-neutrality.md` |
| [A05](#appendix-a05) | Exact native retyping | `r6-native-retyping-audit.md` |
| [A06](#appendix-a06) | Native grid transport | `r6-native-grid-transport.md` |
| [A07](#appendix-a07) | Native cylinder fusion | `r6-native-cylinder-fusion.md` |
| [A08](#appendix-a08) | Cylinder reversal and Reedy extension | `r6-cylinder-reversal-and-reedy.md` |
| [A09](#appendix-a09) | Native tensor computads and flattening | `r6-native-tensor-computads-and-flattening.md` |
| [A10](#appendix-a10) | Structural record transport | `r6-structural-record-transport.md` |
| [A11](#appendix-a11) | Rectification comparison and genericity | `r6-rectification-comparison-and-genericity.md` |
| [A12](#appendix-a12) | Left grids and exact local slabs | `r6-left-grid-and-slab-audit.md` |
| [A13](#appendix-a13) | Pasting-parameter grid action | `r6-pasting-parameter-grid-action.md` |
| [A14](#appendix-a14) | Cubical matching fibrations | `r6-cubical-matching-fibrations.md` |
| [A15](#appendix-a15) | Cubical family rectification | `r6-cubical-family-rectification.md` |
| [A16](#appendix-a16) | Uniform-family slot induction | `r6-uniform-family-slot-induction.md` |
| [A17](#appendix-a17) | Controlled alias collars | `r6-controlled-alias-collars.md` |
| [A18](#appendix-a18) | Polydisc face intersections | `r6-polydisc-face-intersections.md` |
| [A19](#appendix-a19) | Face-compatible polydisc normalizers | `r6-polydisc-normalizers.md` |
| [A20](#appendix-a20) | Uniform strong slabs | `r6-uniform-strong-slabs.md` |
| [A21](#appendix-a21) | One-pasting-block transport | `r6-one-pasting-block-transport.md` |
| [A22](#appendix-a22) | Common G normalization values | `r6-common-g-normalization-block.md` |
| [A23](#appendix-a23) | Action on the complete normalizer diagram | `r6-normalizer-record-action.md` |
| [A24](#appendix-a24) | Typed native blocks | `r6-typed-native-block-interface.md` |
| [A25](#appendix-a25) | Registration and block overlap | `r6-registered-block-overlap-audit.md` |
| [A26](#appendix-a26) | Contextual paired extension | `r6-contextual-paired-extension-audit.md` |
| [A27](#appendix-a27) | Paired-record standard normalization | `r6-paired-standard-normalization.md` |
| [A28](#appendix-a28) | Head-and-anchor transfer | `r6-head-and-anchor-transfer.md` |
| [A29](#appendix-a29) | Completion by all original heads | `r6-raw-head-completion.md` |
| [A30](#appendix-a30) | Actual ambient-one destructor transport | `r6-ambient-one-des-transport.md` |
| [A31](#appendix-a31) | Elementary-extension action | `r6-hr-implies-elementary-extension-action.md` |
| [A32](#appendix-a32) | Scope of the stronger exact-image question Q2 | `r6-q2-exact-image-scope.md` |
| [A33](#appendix-a33) | Supplied R6 problem and premises | `upload/diagram-parametricity-r6.md` |
| [A34](#appendix-a34) | Finite verification record | `r6-verification.json` |

---

## Appendix A01

**Source note:** `r6-homwise-fullness-notes.md`.

### R6: native tensor-grid operations from the stated SSC premise

#### Scope

R6 explicitly assumes prescribed-boundary fullness for ordinary CaTT on finite
strong-Steiner contexts, with the chosen weak attaching terms retained. This
note uses that assumption. It proves that the literal tensor-grid sets used in
the R5 relative horn theorem have ordinary CaTT algebra structures, including
all ordinary coherence-head labels. It does not identify an arbitrary raw L
head with a native tensor-grid operation.

Write W for ordinary CaTT. The construction below is entirely native: A is
an arbitrary W-algebra. In particular it can be a fixed native hom of an
L-algebra, but no nonnative L operation acts on the constructed grids unless
an additional argument is given.

#### 1. Fixed weak tensor presentations

Let D^p be the strict p-globe, also denoting its augmented directed complex.
For every p,q >= 0, fix a finite ordinary CaTT context P[p,q] with one
variable for each basis element of D^p tensor D^q, whose strictification is
nu(D^p tensor D^q). Choose these contexts so that all globe face maps are
literal inclusions of declarations. Such a choice follows from SSC by
induction on p+q, as in R5's relative tensor-grid horn proof:

1. For the proper atoms use their already chosen weak attaching terms,
   renamed along the canonical inclusions of their globe closures.
2. The proper-atom subcomplex is face-closed and strong Steiner. Select its
   required weak common globular faces in increasing dimension by SSC.
3. Select the two parallel weak faces of the top atom with those common
   faces, then declare the top variable.

All intersections of globe face inclusions agree literally because the
attaching term for an atom is selected on its own two-globe closure and then
renamed. No equality of independently selected weak terms is used.

If Theta is an ordinary globular pasting context, each variable of Theta
has a globe as its dependency closure. The same choices therefore give a
context P[Theta,q] presenting lambda(Theta) tensor D^q. Its variable indexed
by a tensor b uses the chosen type for the two-globe closure of b. All face
inclusions in either direction remain literal.

#### 2. The grid globular set

For a W-algebra A define

\[
  H_q(A)_n = \operatorname{Hom}_W(W(P[n,q]),A).
\]

The source and target maps are restriction along the two first-factor globe
faces. The two maps from H_q(A) to H_{q-1}(A), for q > 0, are restriction
along the two second-factor faces. Here a map assigns **every** tensor-basis
variable an actual A-cell of its declared weak type. It is not a list whose
entries merely have the required strict images.

Pasting-diagram-shaped collections of n-grids, with their first-factor
faces literally identified as required by Theta, are the same as native
maps

\[
  W(P[\Theta,q])\longrightarrow A.
\]

Indeed, the declarations of P[Theta,q] are the union of the tensor-globe
declarations for the variables of Theta. The overlaps are exactly their
first-factor face declarations, and those weak attaching types were chosen
literally compatibly in Section 1.

#### 3. Native head action on all grids

**Theorem.** Each H_q(A) admits an ordinary CaTT algebra structure. These
structures can be chosen simultaneously for all q so that second-factor
face restrictions are strict W-algebra maps. A strict W-map A -> B induces
a strict W-map H_q(A) -> H_q(B) by postcomposition.

**Proof.** A primitive ordinary CaTT head c over Theta has an output
dimension n >= 1 and an actual declared type s -> t. We define its grid
value by a fixed native map

\[
  F_{c,q}:W(P[n,q])\longrightarrow W(P[\Theta,q]).
  \tag{3.1}
\]

Its first-factor source and target restrictions are required to be the
grid evaluations of the actual terms s and t. Its second-factor
restrictions are required to be the maps F_{c,r} already selected for the
proper r-faces of D^q. Its strict interpretation is the tensor of the
strict globe map classified by c with 1_{D^q}.

Construct these maps by induction on n+q. Any primitive head used by s or
t has output dimension at most n-1. Thus their H_q evaluations were
constructed at a smaller induction index. The proper second-factor face
maps use r < q and are also already constructed. The prescribed maps
agree on their intersections: first-factor agreement is literal typing
of s and t; second-factor agreement is the previously imposed
restriction compatibility. This assigns every proper tensor atom of
P[n,q] an actual term of its declared weak type.

Only the variable indexed by the top basis element of D^n tensor D^q
remains. Applying the assigned proper-face map to its fixed weak
attaching type produces a **literally parallel** pair of terms in
P[Theta,q]. Their strict images are the source and target of the strict
cell

\[
 (\pi(c)\otimes1)(\langle a_n\otimes b_q\rangle).
 \tag{3.2}
\]

This follows from the induction hypothesis for every proper tensor row.
The complex lambda(Theta) tensor D^q is finite strong Steiner, and
P[Theta,q] has exactly its basis declarations with their chosen weak
attaching terms. SSC therefore supplies a term of that exact type with
strict image (3.2). Assign it to the final variable. This completes
(3.1).

Given a Theta-shaped collection of input grids in A, identify it with
z:W(P[Theta,q]) -> A by Section 2. Define the output c-grid to be
z F_{c,q}. Its type is exactly the evaluation of c's original type,
because the first-factor restrictions of (3.1) were fixed before the top
entry was chosen. Fix these choices once for every primitive head label;
evaluate arbitrary terms by substitution.

Ordinary CaTT has no extra computation equations between its distinct
coherence-head labels. Consequently a collection of operations of the
prescribed types extends to a W-algebra by the syntax recursion. The
substitution equations are satisfied because all evaluations use the
same fixed maps (3.1), followed by ordinary substitution. This applies to
noncanonical native heads as well as a selected composition, identity,
associator, or unitor.

For a second-factor face, the value of each primitive head is the
previously assigned restriction by construction; syntax induction gives
the same equality for every term. Postcomposition with A -> B commutes
with evaluation of every native term used in (3.1), so it is a strict
W-map. This proves the theorem. QED.

The base q=0 can be chosen as the literal native algebra A, since
P[n,0] is the ordinary n-globe. The induction begins with these choices
and includes all q>0 by the same construction.

#### 4. Two consequences whose scope is exact

First, H_{partial D^q}(A), formed by the usual pullback of the two
proper-face grid algebras, is a W-algebra, and the restriction

\[
 H_q(A)\longrightarrow H_{\partial D^q}(A)
 \tag{4.1}
\]

is a strict W-map. The relative tensor-grid horn theorem in R5 therefore
now applies to an actual native algebra map, rather than merely a
globular family of entries. To conclude that (4.1) is an omega-
equifibration by that route, one must still establish the component
invertibility criterion for positive-dimensional grids. This note does
not infer that criterion from strict tensor semantics.

Second, if f:A -> B is a globular trivial fibration of W-algebras, then
H_q(f) is a globular trivial fibration. A lifting square for its
n-dimensional boundary is the same as a native lifting square for f
along

\[
 W(P[\partial D^n,q])\longrightarrow W(P[n,q]).
\]

The latter is a finite native computad inclusion: order the omitted
tensor-basis variables by degree and adjoin each with its actual weak
type. The globular lifting property of f fills these declarations in
that order. Every preassigned boundary-grid value is retained. No claim
that the free native monad preserves arbitrary trivial fibrations is
needed.

#### 5. What must still connect this theorem to L

A fixed native hom of L is a W-algebra, so all constructions above can
be performed in it. This does not provide an action of an arbitrary
nonnative head

\[
 H=\operatorname{coh}_{\Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_k,B}
 \quad (k>1)
\]

on those grids. The source and target expressions B can themselves use
nonnative heads. Treating their equal strict images as literal native
grid expressions would bypass the required comparison.

A potentially useful reduction is a substitution-preserving translation
N from L into a tensor subtheory S with an already established coherent
grid action. It must be a *twisted* translation: N_H has literal type
N(B), not B. A generic comparison from H to N_H then has the lower
comparisons from B to N(B) as its cylinder boundary. This avoids
inserting same-dimensional lower normalizers into N_H itself.

For a composite H[sigma], the proposed comparison is then the paste of
the generic comparison for H, substituted by sigma, with the S-action
of N_H on the already built argument comparisons. Every compatibility
cell must be made with this same retained data. This is a correct
structural plan **if** S has both prescribed-boundary completeness on
the original unmarked pasting arities and the required coherent action.
The native H_q construction proves neither assertion for nonnative S
heads by itself.

The issue is visible even before localization. Native tensor-basis
variables have chosen weak attaching types. An atomic L head can be
chosen to have those types over its generic two-globe arity, because
the native boundary terms evaluate to the required strict atomic faces.
But applying that atomic head to arbitrary already-composite L
arguments does not literally give the native tensor of their chosen
normal forms. Comparing these two actual terms is a nonnative
functoriality obligation. It cannot be replaced by the equality of
their strict tensor images.

Thus the theorem above completes the native-algebra part of the tensor
grid construction. It does not yet prove Q1, Q2, or the elementary-
extension action in Q3.

---

## Appendix A02

**Source note:** `r6-elementary-action-notes.md`.

### R6: retained inverse data for native tensor grids

#### Status

This note uses the ordinary-CaTT prescribed-boundary strong-Steiner fullness theorem explicitly assumed in R6. Sections 1--4 prove a relative construction of separate inverse candidates and cancellation cells for tensor grids whose entries in the highest first-factor row are invertible. The construction retains the actual assigned values on every proper second-factor face. Sections 5--7 give the additional component criterion and relative comparison argument. The native constructions are independent of an action of the nonnative L heads.

The full nonnative elementary-extension action in R6 Q3 does not follow merely by renaming this result. The last section records the additional transport interface.

#### 1. Native tensor grids and fixed conventions

Write W for the ordinary CaTT term monad. For a finite unital strong-Steiner complex K, K^w denotes a fixed finite native computad with those generators and their actual weak attaching terms, whose strict interpretation is nu K. Face-closed subcomplexes use the literal restricted computad. The notation W(K^w) denotes its free ordinary weak omega-category.

Let A be an ordinary weak omega-category. Fix the compatible native weak categories H_q(A) with

\[
 H_q(A)_n=\operatorname{Hom}_W
       (W((D^n\otimes D^q)^w),A).
\]

Their source and target maps restrict along the first-factor globe faces. The ordinary CaTT operations are selected by SSC in the complexes lambda(Delta) tensor D^q, once for each primitive head, in increasing head-output dimension and second-factor dimension. All second-factor face restrictions are strict native maps. In particular, the chosen composition and identity of H_q(A) need not be the simplest formal pastings; their actual choices are retained below.

For an n-grid f, n>0, call its highest first-factor row invertible when

\[
  f(x_n\otimes b)\text{ is invertible in }A
\]

for every basis element b of D^q, including its top element. This condition concerns the positive-dimensional A-cells of dimensions n+dim(b). It puts no invertibility condition on the lower first-factor rows.

Two native facts are used:

1. A native d-term over a positive free basis whose strict degree-d chain is zero has no dimension-d free variable. If that chain is a single basis element a, a is its only possible dimension-d free variable. This follows by induction on ordinary CaTT terms, because top chains add with nonnegative coefficients.
2. If every free variable in the output dimension of a native term is interpreted by an invertible cell, its value is invertible. This is ordinary weak-categorical invertibility closure, including the coherence case.

The first statement applies to actual raw terms, including their dependency-closed supports. Lower-dimensional free variables are unrestricted in the second statement.

#### 2. A positive contraction for the actual composition operation

Fix n>0 and q>=0. Let S_n be the globular pasting complex of two top-composable n-globes

\[
 f:a\longrightarrow b,
 \qquad g:b\longrightarrow c,
\]

where a,b,c have dimension n-1, and put

\[
 T=S_n\otimes D^q.
\]

Let D^n have top h:a->c. Define positive augmented chain maps

\[
 r:S_n\longrightarrow D^n,
 \qquad i:D^n\longrightarrow S_n
\]

by

\[
 r(b)=a,\quad r(f)=0,\quad r(g)=h,
 \qquad i(h)=f+g,
\]

and by the named identities on a,c and every lower globe face. Then ri=1. Define a degree-one positive homotopy J by

\[
 J(b)=f,\qquad J(z)=0\quad\text{for every other basis element }z.
\]

The chain homotopy identity is

\[
 dJ+Jd=1-ir.                                      \tag{2.1}
\]

It can be checked on the only nontrivial basis elements:

\[
\begin{array}{c|c|c}
z&(dJ+Jd)(z)&z-ir(z)\\\hline
b&b-a&b-a\\
f&f&f\\
g&-f&-f.
\end{array}
\]

For lower faces both sides vanish. Tensoring gives

\[
 d(J\otimes1)+(J\otimes1)d=(1-ir)\otimes1.          \tag{2.2}
\]

There is no additional Koszul sign in J tensor 1. For a homogeneous first-factor input z, the two cross terms are (-1)^(|z|+1)Jz tensor dv and (-1)^|z|Jz tensor dv and cancel.

Consequently the assignments

\[
 e_-\otimes z\mapsto(ir\otimes1)(z),\quad
 e_+\otimes z\mapsto z,\quad
 e\otimes z\mapsto(J\otimes1)(z)
\]

define a positive augmented chain map

\[
 \Phi:I\otimes T\longrightarrow T.                \tag{2.3}
\]

Its full tableau, obtained by applying nu, is a strict directed prism. This is stronger than an assertion about its highest chain: all its rows are fixed by the single chain map (2.3). In particular, nu(i)(h) is the actual strict composite f;g: its highest row is f+g and its lower rows are the exterior globular faces a,c.

Now work in the free native category B=W(T^w). Its two designated n-grids are again f,g. There is a strict native endomap

\[
 F:B\longrightarrow B
\]

with the following values on the three (n-1)-grids and two n-grids:

\[
 a\mapsto a,
 \quad b\mapsto a,
 \quad c\mapsto c,
 \quad f\mapsto\operatorname{id}_{H_q}(a),
 \quad g\mapsto f;_{H_q}g.                         \tag{2.4}
\]

It fixes all lower first-factor faces. These assignments are literally compatible because they use the actual native H_q identity and composition. The face-compatible tensor-computad presentation extends them to F. Its strict interpretation is exactly (ir) tensor 1, including all tableau rows.

Let O(B) be the native directed-cylinder weak category constructed from SSC, with its fixed strict prism images. Construct a native map

\[
  \Xi:B\longrightarrow O(B),
  \qquad d_0\Xi=F,\quad d_1\Xi=1_B,              \tag{2.5}
\]

whose strict prism is nu Phi. Process the generators of T^w in increasing dimension. The endpoints and the already assigned cylinders of the actual attaching terms give a literal parallel pair. Their strict boundary is that of the corresponding nu Phi prism, since O operations have the fixed strict prism images. SSC in T^w supplies its top cell. The free native universal property extends those generator values to (2.5).

Every generator-prism top has highest chain either zero or

\[
  f\otimes v,                                    \tag{2.6}
\]

the latter case occurring precisely for the generator b tensor v. By the native support fact in Section 1, every generator-prism top evaluates to an invertible cell whenever every f-row entry evaluates to an invertible cell. Thus (2.5), after such an evaluation, takes its values in the reversible native cylinder weak category R(A).

##### Independence from the new top value

Put N=n+q. The prism over g tensor b_q compares

\[
   (f;_{H_q}g)(x_n\otimes b_q)
   \quad\text{and}\quad
   g(x_n\otimes b_q).                             \tag{2.7}
\]

Its top has dimension N+1 and strict highest chain zero; it is invertible under every evaluation. Every lower pad in this comparison is independent of the variable g tensor b_q. For a pad of dimension less than N this follows from dimension. A dimension-N pad has highest chain zero or f tensor b_q, so native positivity excludes the dimension-N variable g tensor b_q from it. The same exclusion holds for any native composite of those pads by substitution preservation.

Hence, after f and all proper second-factor faces of g have been assigned, (2.7) supplies a comparison between the actual H_q composite and the unknown top g-value, padded only by fixed cells. Every such pad is invertible if the f-row is invertible. No change of the already selected H_q composition is made.

The mirror construction collapses the second composable cell and gives the corresponding statement for composition on the other side. Explicitly, one sends b to c, g to zero, f to h. The positive homotopy J(b)=g then satisfies dJ+Jd=ir-1, so its prism has the opposite endpoint direction. Invertible padding permits reversal after evaluation. All other arguments are unchanged.

#### 3. Exact grid frames and prescribed-boundary division

The following use of a standard tensor-top frame is needed whenever a prospective (n+1)-grid has already assigned proper q-faces.

Compress I tensor D^n to D^(n+1) by

\[
 e_\epsilon\otimes a_n\mapsto x_n^\epsilon,
 \quad e\otimes a_n\mapsto x_{n+1},
\]

with the two endpoint copies of every proper first-factor face mapped to that face and every lower prism mapped to zero. Tensor this map with D^q. Its atom tableaux agree row by row with the relevant tensor atoms. Native SSC lifts the compressed cylinder on the proper boundary of D^n tensor D^q. Native positivity excludes the two prospective endpoint top entries from its pads: the only maximal-dimensional nonzero pad images are already assigned proper-q entries of the (n+1)-row.

Thus, if those proper-q entries are invertible, filling the final tensor-top variable is equivalent to filling a padded cylinder with two specified endpoint tops and fixed invertible pads. The padding may differ syntactically from the canonical top-generator attaching type. In that case use the following exact retyping step.

Keep the entire lower computad (D^(n+1) tensor D^q)^w. Replace only its top variable w by a variable gamma of the padded type just constructed. The compressed-prism tableau says that gamma has exactly the same strict attaching type as w. Hence the modified finite computad still has strict category nu(D^(n+1) tensor D^q), with the same basis. SSC in that modified context supplies a term of the original canonical w-type with strict image w. Gamma is the only variable in the output dimension. Its invertibility therefore implies invertibility of this retyped value. No existing lower assignment changes.

This is the prescribed-boundary retyping from the relative tensor-grid horn argument, with its weak attaching terms retained. It is not a use of equality of only the highest chains.

**Division consequence.** Suppose f is an n-grid with invertible highest first-factor row. Suppose all proper q-faces of a proposed right inverse grid g and of a proposed cancellation grid

\[
 \rho:f;_{H_q}g\longrightarrow\operatorname{id}_{H_q}(s f)
                                                               \tag{3.1}
\]

have already been assigned compatibly, and those assigned highest-row entries are invertible. Then the top g-entry and top rho-entry can be chosen, both invertible, without changing any previously assigned entry.

To see this, write mu(z) for the actual top of f;g when the missing top of g is z. Section 2 gives an invertible comparison

\[
 P(\mu(z))\longrightarrow Q(z),                   \tag{3.2}
\]

where P,Q are fixed finite sequences of left and right whiskerings by invertible pads, independent of z. Section 3's compressed frame gives fixed invertible-padding operators P' and Q' for the required cancellation, so the desired padded cancellation has type

\[
 P'(\mu(z))\longrightarrow Q'(\iota),             \tag{3.3}
\]

where iota is the actual top entry of the H_q identity grid. The latter is invertible: its generic context has dimension at most N-1, while its output has dimension N.

Use prescribed-boundary essential surjectivity of P' to choose a value w of the literal mu(z)-type with an invertible comparison P'(w)->Q'(iota). Use essential surjectivity of Q to choose z with Q(z) invertibly connected to P(w), retaining its prescribed literal faces. Combining this comparison with (3.2), and using essential injectivity of P, gives an invertible comparison mu(z)->w. Whisker it by P' and compose with the chosen P'(w)->Q'(iota). This yields (3.3). The compressed-frame retyping then produces the canonical top entry of rho.

Every use of surjectivity or injectivity is a successive use of whiskering by a specified invertible cell, in an appropriate iterated hom. Fujii--Hoshino--Maehara's essential omega-surjectivity includes the given parallel boundary preimages; it therefore gives the literal prescribed type rather than an unspecified parallel representative. The same results preserve and reflect invertibility. Since iota and all pads are invertible, w and z can be chosen invertible. The retyped rho entry is invertible by the output-variable argument above.

Use the mirrored composition prism for a separate left inverse g^l and cancellation lambda. The two candidates need not agree, and no agreement is imposed.

#### 4. Relative separate inverse-package theorem

**Theorem.** Let f be a positive-dimensional n-grid of H_q(A) whose highest first-factor row is invertible. Suppose that, on every proper face of D^q, actual compatible separate left/right inverse candidates and invertible cancellation grids have already been specified. Assume all highest first-factor rows of those specified grids are invertible. Then these data extend to actual inverse candidates and cancellation grids for f. All the newly selected highest-row entries are invertible, and every proper-q assignment is retained literally.

**Proof.** The proper-q data fix all entries except the top entries of the two inverse grids and their cancellation grids. Apply Section 3's right division and its left-handed version. Their new cancellation entries use their original canonical tensor-generator attaching types after the retyping step. Consequently all assignments define literal maps from the original tensor-grid computads. No prescribed value is overwritten. The two division problems are independent because the left and right candidates are separate. This proves the finite extension. ∎

The theorem applies recursively to every marked new inverse or cancellation cell. Given a whole compatible flat inverse-package tree on each proper q-face, enumerate the unassigned package nodes in increasing distance from the root. Every finite stage uses Section 3 on a grid already known to have invertible highest row. This constructs a whole flat package for f, extending the actual proper-face packages, whose every grid has invertible highest row. Each assigned cell is an ordinary finite term: only its finitely many predecessors are used.

**Corollary.** Every positive H_q(A)-grid with invertible highest first-factor row is invertible in the coinductive native sense.

Indeed, take the class of all such grids. The theorem, beginning with q=0 and proceeding over the second-factor faces, assigns separate inverse candidates and cancellations in the same class. That class is post-fixed for the flat invertibility operator. Flat and usual coinductive invertibility agree by Fujii--Hoshino--Maehara, Proposition 3.3.1.

No use of the converse implication is made in this proof. That implication is treated separately in the next section.

#### 5. Two-atom decomposition and the converse component criterion

The following generic decomposition is needed to read an arbitrary inverse package; unlike Section 2, it does not assume invertibility of either of the two top entries.

Let N=n+q and epsilon=(-1)^n. For q>0, abbreviate the two top tensor atoms by

\[
 F=f\otimes y_q,\qquad G=g\otimes y_q.
\]

Steiner's tensor-atom formula gives their degree-(N-1) boundary rows:

\[
\begin{array}{c|cc}
 &\text{source row}&\text{target row}\\\hline
F&a\otimes y_q+f\otimes y_{q-1}^{-\epsilon}
 &b\otimes y_q+f\otimes y_{q-1}^{\epsilon}\\
G&b\otimes y_q+g\otimes y_{q-1}^{-\epsilon}
 &c\otimes y_q+g\otimes y_{q-1}^{\epsilon}.
\end{array}                                                    \tag{5.1}
\]

The composite tensor cell has source and target rows

\[
 R^-=a\otimes y_q+(f+g)\otimes y_{q-1}^{-\epsilon},\qquad
 R^+=c\otimes y_q+(f+g)\otimes y_{q-1}^{\epsilon}.
\]

Its intermediate row can be chosen as

\[
 M=b\otimes y_q+f\otimes y_{q-1}^{\epsilon}
                  +g\otimes y_{q-1}^{-\epsilon}.                 \tag{5.2}
\]

Indeed M-R^-=dF and R^+-M=dG. Give M the lower tableau rows of the composite tensor cell. The same equations imply that these rows satisfy the tableau identities. Thus there are two strict N-cells with top chains F and G, respectively, from R^- to M and from M to R^+. Their top composition is the desired full strict composite, including all lower rows.

The middle endpoint b tensor y_q is the common interface, not a whiskering cell which must be inverted. The tensor formula used below is

\[
 \langle x\otimes y\rangle_k^\alpha
  =\sum_{i=0}^k\langle x\rangle_i^\alpha
       \otimes\langle y\rangle_{k-i}^{(-1)^i\alpha}.
                                                               \tag{5.3}
\]

Here is a direct native realization that does not infer weak factorization merely from the chain equalities. SSC first chooses a middle term lifting M with the actual common lower boundary of the designated H_q composite. SSC then chooses two N-terms E_F,E_G with that literal middle boundary and the two full strict tableaux just constructed. Finally it compares E_F;E_G to the designated composite. That comparison has dimension N+1 over the N-dimensional generic context and is therefore invertible independently of F,G.

Compare E_F to the bare atom F by collapsing the last peak: send c to b, g to zero and retain f, with positive homotopy J(c)=g. The collapsed full tableau of E_F is exactly that of F. Neither of E_F's highest boundary rows R^- and M has a c tensor y_q term. Consequently the top comparison and its two highest pads have zero top chain. Every other nonzero pad chain is a sum of g tensor proper-q-face chains; its second-factor degree is strictly less than q by total dimension. Lift this entire prescribed prism over the same native T^w, starting from the actual endpoints F and E_F, in increasing face dimension by SSC. Native support and invertibility closure prove that all its pads are invertible when the proper-q g-row entries are invertible.

For E_G, collapse the first peak in the opposite direction: send a to b and f to zero, retain g, and use J(a)=f with dJ+Jd=ic-1. The collapsed tableau is exactly the bare atom G. Neither M nor R^+ has an a tensor y_q term. Again the highest two pads and the top comparison have zero chain; every other nonzero pad uses only f tensor a proper-q face. Lift it with the actual endpoints G,E_G by SSC. Its pads are invertible under precisely the corresponding proper-q f-row hypothesis.

These two native padded cylinders preserve and reflect invertibility, and transport one-sided inverse witnesses, by prescribed-boundary division with their invertible pads. Their top comparisons have zero chain and are already invertible, even when F and G are not. For q=0 the factors are the original top-composable n-cells and no nonzero lower pad is needed. This proves the precise two-factor consequence:

> If the proper-q rows of f and g are invertible, the actual top entry of f;g is, up to an invertible comparison at its retained weak boundary, a highest-dimensional composite of a padded f-top and a padded g-top. All pads are invertible. This assertion does not assume invertibility of the f-top or g-top.

**Theorem (component criterion).** A positive-dimensional grid in H_q(A) is invertible if and only if its highest first-factor row is pointwise invertible in A.

The reverse implication is Section 4. For the forward implication, induct on q, simultaneously in every first-factor dimension. For q=0 the assertion is the ordinary native case. For q>0, take an entire coinductive separate-inverse tree of an invertible H_q-grid. Every grid in this tree is invertible. Strict restriction to a proper q-face preserves invertibility, so the induction hypothesis makes all its proper-q highest-row entries invertible in A.

Let S be the set of the q-top entries of all grids in this chosen tree, together with the already invertible cells of A. Use (5.1)--(5.3) on each composition in each displayed cancellation. The cancellation grid's q-top entry belongs to S. Its proper-q pads are already invertible by the induction hypothesis. The generic comparison between the chosen composition and the two-factor form is already invertible. Hence the displayed cancellation supplies an A-cell from a padded composite of the two corresponding q-top entries to a padded identity. Cancel the invertible lower pads using their actual inverse packages. This retypes the q-top entry of the inverse candidate to the literal opposite type of the original q-top entry, and retypes the cancellation top to an actual cancellation at that type. No inverse of an unknown S-cell is used in this retyping; the only inverted cells are the already invertible pads. Do this separately for the left and right candidates.

For completeness, close S under native pasting and under these retypings by already invertible pads. The preceding construction gives separate inverse candidates and cancellation witnesses in that closure for every original q-top entry. An already invertible A-cell has such data in the closure as well. The ordinary proof that pasting composites of invertible cells are invertible is a coinductive proof on their top-dimensional inputs; apply the same construction to the assigned candidate/cancellation data rather than assuming those inputs invertible. It extends the assigned data to every finite pasting or retyping in the closure. Thus the closure is post-fixed for the flat invertibility operator. Flat coinduction makes every member invertible in A, including every original q-top entry. This completes the induction on q without any induction on the unbounded dimensions of the inverse tree. ∎

The coinduction is essential here. One cannot first assume that the q-top of a higher cancellation grid is invertible in order to prove the corresponding assertion for its source grid. The entire inverse tree is handled as one post-fixed family.

#### 6. Boundary equifibration and actual package lifts

The exact native tensor-grid horn theorem gives the following companion result. Suppose a positive first-factor cell on the proper q-boundary has all its highest-row entries invertible. Give its actual source (n-1)-grid upstairs. The source tensor horn has a filler whose new highest-row entry is invertible, retaining all assigned horn entries. Together with the previous section this gives a lift which is invertible as an H_q(A)-cell. The target version holds as well.

By the component criterion, every equivalence in the boundary weak category has the pointwise property needed by the horn theorem. This proves the unrestricted equivalence-lifting property of

\[
 H_q(A)\longrightarrow H_{\partial D^q}(A)
\]

in every positive dimension: it is an omega-equifibration. The target lifting condition follows from the target horn. Fujii--Hoshino--Maehara Proposition 4.4.2 therefore applies to lift actual separate inverse candidates and their actual cancellation witnesses, retaining the original base assignments. Iterating their flat generator attachment gives actual full DES-package lifts.

#### 7. Comparisons between two already specified packages

There is a strengthened form of Section 2's contraction. Replace the second n-globe by an m-globe, m>=n, attached along its (n-1)-source:

\[
 S_{n,m}=D^n\mathbin{\#}_{n-1}D^m.
\]

Collapse the first n-cell f, send its target b to its source a, and retain the second-globe variables in the collapsed globe. The inclusion sends each degree-n second-globe face z to f;z; in degree greater than n its highest chain is z. The same positive homotopy J(b)=f, J=0 on every other first-factor basis element, still satisfies dJ+Jd=1-ir. Tensor with D^q. The native endomap uses the actual heterogeneous H_q whiskering by f. The proof of Section 2 applies unchanged: its generic comparison has invertible pads whenever the f-row is invertible, and every pad is independent of the missing top of the m-grid.

Thus whiskering by an invertible f has essential full division in every higher dimension **relative to the already specified proper-q faces**. Both endpoints of the unknown m-grid may already be fixed. The unknown top and the comparison top are filled together, and the compressed-frame retyping retains the original tensor-grid attaching terms. This is the relative, literal version of the essential omega-surjectivity used in the following package comparison.

For example, fix two actual right packages for f:

\[
 (v_0,\rho_0),\qquad(v_1,\rho_1),\qquad
 \rho_i:f;v_i\longrightarrow1.
\]

A comparison consists of an invertible cell theta:v_0->v_1 together with an invertible cell

\[
  (f\mathbin{\triangleright}\theta);\rho_1
       \longrightarrow\rho_0,                    \tag{7.1}
\]

with the chosen associativity and unit pads. To construct it, solve the essential-fullness problem for whiskering by f with target rho_0 followed by the actual left inverse rho_1^-l. After composing the result on the right with rho_1, use its actual left cancellation lambda_(rho_1); no identification with the separately chosen right inverse is made. The relative division just proved chooses theta's top with its two original endpoints. Apply the same padding calculation to obtain (7.1), retaining every previously specified proper-q theta and (7.1) entry. Every chosen value is invertible because the target, the fixed pads, and rho_0,rho_1 are invertible, and division reflects invertibility.

The same argument fills every higher globular comparison between such comparisons. At the next stage the fixed boundary comparisons determine a target cell between the images under whiskering by f; essential fullness in one higher dimension supplies the missing cell with those two literal boundary values and its comparison to that target. Repeating this statement is exactly the globular boundary-filling property of the one-sided inverse fibre. All higher target cells are formed from the already assigned lower comparisons and cancellations, with fixed heterogeneous pads. Therefore the relative version retains their actual proper-q values at every stage. There is no appeal to uniqueness of arbitrary cells between fixed endpoints: the fibre includes the displayed compatibility (7.1), and its higher analogues, as part of the data.

Left packages are treated independently with the right-whiskering version. For the full flat DES trees, process the inverse-package declarations in their dependency order and apply the same one-sided-fibre comparison to each new marked cell. At any specified finite comparison dimension, only finitely many such declarations are used. This constructs comparisons, and their higher comparisons, between two already assigned complete separate packages, relative to an already assigned compatible comparison on every proper q-face **over the same fixed forward-globe cylinder**. In the one-sided fibre calculation above the forward cell f is fixed, so that forward cylinder is the chosen globular identity cylinder. More generally an actual upstairs forward cylinder must be supplied whose proper-q restriction is the given one. An arbitrary downstairs cylinder from the image of f to itself need not lift with both upstairs endpoints fixed; the package theorem does not supply that missing forward lift.

This argument is stronger than merely lifting one unspecified inverse package. It keeps both endpoint packages fixed and constructs only the comparison fields.

#### 8. Genericity and the remaining nonnative interface

All SSC terms used in Sections 2--3 are selected over finite generic native tensor contexts. They are selected once with the actual chosen H_q operations in their boundary terms. The inverse-package extension can be carried out in the free native weak category with the input variables and their actual separate inverse packages adjoined. Every output is a finite term there. Subsequent evaluation is substitution of those selected terms, so the construction does not reselect a filler after applying a substitution.

For L, the inverse and cancellation terms used by these native constructions are available from DES on the specified inv inputs. Native coherence and composition steps preserve the indicated inv derivations. In particular, if a grid is obtained from an L tensor operation G(x,b) and x has positive hom dimension and is inv, all its highest-row values have INV-fac derivations. This is the exact pointwise hypothesis used above.

The theorem does not identify every nonnative L head application with a native H_q operation, or every raw L generator with a redundant native elementary extension. Those remain syntax/presentation assertions requiring a separate proof.

The positive contraction removes the division obstruction for the actual H_q composition and supplies all-dimensional retained inverse-package extension. The two-atom decomposition and its coinductive use supply the component criterion, and heterogeneous division supplies the relative package comparisons. A complete L elementary-extension action must still transport these native constructions through the actual nonnative head syntax.

#### References

- R6, Section 3: the ordinary-CaTT strong-Steiner fullness premise with actual weak attaching terms.
- The related continuation, Proof A: directed and reversible native cylinder algebras O(A), R(A), with fixed strict prism images.
- The related continuation, Proof K, Sections 4--6: positive compression, support exclusion, and replacement of only the final weak attaching type.
- `r6-references/gray-catt-invertible-mixed-cells-r5-results.md`, Part A Section 3, gives the same two-peak normalization used in Section 5; Parts A--B independently prove the native component criterion and relative package comparison, including the necessary fixed-forward-cylinder condition.
- R. Steiner, *Omega-categories and chain complexes*, Example 3.10 and the atomic-presentation theorems. <https://arxiv.org/pdf/math/0403237>.
- S. Fujii, K. Hoshino, Y. Maehara, *omega-weak equivalences between weak omega-categories*, Lemma 3.2.7 and Theorem 3.2.14. <https://arxiv.org/pdf/2406.13240>.
- The same authors, *omega-equifibrations between strict and weak omega-categories*, Proposition 2.3.1 (prescribed-boundary division, with invertibility reflection), Proposition 3.3.1 (flat versus usual invertibility), and Proposition 4.4.2 (lifting actual inverse/cancellation data along an established equifibration). <https://arxiv.org/pdf/2511.09849v1>.

---

## Appendix A03

**Source note:** `r6-relative-grid-fibration.md`.

### R6: relative tensor-grid lifting over a native equifibration

#### Statement and dependencies

Assume ordinary-CaTT prescribed-boundary fullness on finite strong-Steiner contexts with their actual weak attaching terms, as stipulated in R6. Use the resulting native directed and reversible cylinder weak categories O(A), R(A), and the native tensor mapping categories H_q(A). All their head choices are fixed generically, so strict native functors commute literally with the displayed operations.

The component criterion and exact tensor source-horn theorem are the native results proved in `r6-elementary-action-notes.md` and independently in Part A of `r6-references/gray-catt-invertible-mixed-cells-r5-results.md`.

This note strengthens the horn theorem: it retains an actual specified target grid through an arbitrary native omega-equifibration. It consequently proves

\[
 H_q(A)\longrightarrow
 H_q(B)\times_{H_{\partial D^q}(B)}H_{\partial D^q}(A)
                                                               \tag{0.1}
\]

is an omega-equifibration whenever p:A->B is an omega-equifibration. It does not assume that raw L tensor application preserves the native H_q operations.

#### 1. Relative source lifting for reversible cylinders

Let p:A->B be a strict native omega-equifibration. Form the pullback native category

\[
 V=A\times_{B,d_0}R(B).
\]

There is a strict native map

\[
 q_p=(d_0,R(p)):R(A)\longrightarrow V.             \tag{1.1}
\]

**Lemma.** The map q_p is a globular trivial fibration.

##### Proof

Fix a globular boundary lifting problem in dimension n. Its data are:

- an actual boundary of an n-cylinder upstairs;
- an n-cell x in A with the source endpoint boundary prescribed by those cylinders;
- an actual n-cylinder psi in B whose source endpoint is p(x), and whose lower cylinder faces are the images of the prescribed upstairs faces.

Write the target endpoint of psi as y_B and its invertible top as

\[
 \gamma_B:P_B(p x)\longrightarrow Q_B(y_B).         \tag{1.2}
\]

The operators P_B,Q_B use exactly the prescribed lower cylinder data. They are finite heterogeneous whiskerings by invertible cells.

The endpoint map d_0:R(A)->A is a globular trivial fibration. First lift only x and the prescribed upstairs boundary through it. This supplies a cylinder chi_0, with target endpoint y_0 and invertible top

\[
 \gamma_0:P_A(x)\longrightarrow Q_A(y_0).          \tag{1.3}
\]

Strict native functoriality gives pP_A=P_Bp and pQ_A=Q_Bp, including the corresponding operators at connector dimension. Choose an actual right inverse gamma_0^-r with its right cancellation rho_0:gamma_0;gamma_0^-r->1 in A. Put

\[
 z=p(\gamma_0^{-r});\gamma_B:
 Q_B(p y_0)\longrightarrow Q_B(y_B).              \tag{1.4}
\]

Apply prescribed-boundary essential fullness of the fixed invertible-padding operator Q_B. It supplies an invertible cell

\[
 \delta:p y_0\longrightarrow y_B
\]

and an invertible comparison

\[
 \epsilon:Q_B(\delta)\longrightarrow z.            \tag{1.5}
\]

The literal endpoints p y_0 and y_B are retained. Invertibility of delta follows from the invertibility-reflection clause of the same division theorem, because z is invertible.

Lift delta through the omega-equifibration p from the specified source y_0. Thus

\[
 d:y_0\longrightarrow y_1,
 \quad p(d)=\delta,
 \quad p(y_1)=y_B,                                \tag{1.6}
\]

with d invertible. Define

\[
 \gamma_1=\gamma_0;Q_A(d):P_A(x)\longrightarrow Q_A(y_1).
                                                               \tag{1.7}
\]

There is an invertible comparison xi:p(gamma_1)->gamma_B. Its explicit construction is the following sequence, with the fixed native associators and unitors:

\[
\begin{aligned}
 p(\gamma_0);Q_B(\delta)
 &\longrightarrow p(\gamma_0);(p(\gamma_0^{-r});\gamma_B)
      &&\text{using }\epsilon,\\
 &\longrightarrow(p(\gamma_0);p(\gamma_0^{-r}));\gamma_B
      &&\text{by reassociation},\\
 &\longrightarrow1;\gamma_B
      &&\text{using the actual }p(\rho_0),\\
 &\longrightarrow\gamma_B
      &&\text{by the unit comparison}.
\end{aligned}                                                     \tag{1.8}
\]

No image of an inverse is identified with an independently chosen inverse in B.

Lift xi once more through p, now with specified source gamma_1. Its target gamma has p(gamma)=gamma_B and the same literal boundary as gamma_1. Gamma is invertible because gamma_1 and the lifting connector are invertible. The cylinder with source x, target y_1, the original lower faces, and top gamma is the required lift of psi through (1.1).

For n=0 there are no lower faces or nontrivial padding operators; the same argument starts with the identity cylinder on x. Thus every globular boundary lifting problem is solved. ∎

This argument uses prescribed-boundary division only in the native weak category B. It does not compare arbitrary same-image L cells.

#### 2. Exact lifting of the tensor source horn

Fix n>=1 and q>=0. Let

\[
 T=D^n\otimes D^q,
\]

and let H be the face-closed basis subcomplex obtained by deleting exactly

\[
 g=x_{n-1}^+\otimes y_q,
 \qquad w=x_n\otimes y_q.                         \tag{2.1}
\]

Suppose that:

- z_A:W(H^w)->A is an actual strict native horn map;
- z_B:W(T^w)->B is an actual strict native grid map;
- p z_A=z_B restricted to H, literally;
- z_A(x_n tensor y_j^epsilon) is invertible for every j<q;
- z_B(w) is invertible.

All the proper n-row values of z_B are then invertible, since they are images of the prescribed invertible A-values.

**Theorem.** There is a strict native map bar z_A:W(T^w)->A extending z_A, with p bar z_A=z_B literally. Its new w-value is invertible.

##### Proof: compression and the entire target prism

Put X=D^(n-1) tensor D^q and let X_0 be its basis subcomplex obtained by deleting its top element. Use the positive compression

\[
 I\otimes D^{n-1}\longrightarrow D^n
\]

and tensor with D^q. The exact source-horn construction fixes a generic cylinder on W(X_0), whose endpoints are the two first-factor faces of T. Every generic term in this boundary cylinder belongs to H^w. Its nonzero top images are precisely the proper-q n-row atoms, so evaluation by z_A gives a strict map

\[
 h_A:W(X_0^w)\longrightarrow R(A).                 \tag{2.2}
\]

The source endpoint extends to the actual native map

\[
 a_A:W(X^w)\longrightarrow A
\]

obtained by restricting z_A to the complete source face of T.

Before evaluation, extend the generic compressed cylinder over the one remaining top of X by SSC in T^w. Its strict top is exactly the atom w, not only a cell with the same highest chain; this follows from the compression's full tableau calculation. Its value is a native term C(w) of the padded cylinder-top type. The only possible variable in its output dimension is w. Evaluation by z_B therefore supplies a full reversible cylinder map

\[
 h_B:W(X^w)\longrightarrow R(B),                  \tag{2.3}
\]

whose source is p a_A and whose restriction to X_0 equals R(p)h_A. Here all selected lower cylinder terms are the same generic ones as in (2.2).

Use the globular trivial fibration q_p of Section 1 and the free-computad inclusion W(X_0^w)->W(X^w). It gives a strict native lift

\[
 h:W(X^w)\longrightarrow R(A),
 \quad d_0h=a_A,
 \quad R(p)h=h_B,
 \quad h|_{X_0}=h_A.                             \tag{2.4}
\]

The target endpoint of its top generator gives an A-value g_A for the missing g, with its canonical literal weak boundary and with p(g_A)=z_B(g). The top cylinder value gamma_A is invertible and satisfies

\[
 p(\gamma_A)=C(z_B(w)).                           \tag{2.5}
\]

##### Proof: canonical retyping and the actual prescribed top

Replace only the top variable w of T^w by a variable gamma having the compressed padded type. The full compression tableau makes the resulting finite native computad another presentation of nu T, with gamma designated by w. SSC gives a native retyping term R(gamma) of the original canonical w-type. Its only possible variable in the output dimension is gamma.

Evaluate it at gamma_A. This yields an invertible canonical top w_0 in A. Its image is

\[
 p(w_0)=R(C(z_B(w))).                             \tag{2.6}
\]

The two generic native terms R(C(w)) and w in T^w are literally parallel and have the same strict cell. SSC supplies an invertible comparison

\[
 \chi:R(C(w))\longrightarrow w.                   \tag{2.7}
\]

Its invertibility is automatic: it has dimension n+q+1 over a generic context of dimension n+q. Substitute z_B in (2.7), and lift that actual invertible cell through p from the specified source w_0. Its target w_A has exactly the original canonical boundary of w_0, is invertible, and satisfies

\[
 p(w_A)=z_B(w).                                   \tag{2.8}
\]

Assign g to g_A and w to w_A. All other entries remain z_A. This proves the theorem, including literal agreement with the originally prescribed target top. ∎

The final correction (2.7)--(2.8) is necessary. The operations C and R are not assumed to be definitionally inverse, and it would be incorrect to stop with (2.6).

The target-horn version follows from the corresponding target compression and the relative target-endpoint analogue of Section 1.

#### 3. Mapping equifibrations

Let p:A->B be a native omega-equifibration. Consider the strict native map (0.1). To lift a prescribed equivalence n-cell through it from a specified (n-1)-grid, read the data as a tensor source-horn in A together with a complete prescribed n-grid in B.

The projections of that equivalence in the pullback are native equivalences. The component criterion therefore makes all its proper-q A-row entries and all its B-row entries pointwise invertible. Section 2 fills the exact horn, retaining the entire B-grid and the existing A-boundary. The resulting A-grid has an invertible highest first-factor row and hence is a native equivalence. This is precisely the omega-equifibration lifting condition. It proves (0.1).

Only preservation of equivalences by the pullback projections is used here. No converse assertion that arbitrary componentwise equivalences automatically form an equivalence in a pullback is needed.

FHM's exact flat-package lifting now applies to (0.1). Consequently it can retain an actual prescribed full target inverse package and an actual prescribed full proper-q-face package simultaneously, once their common image agrees literally. The same relative endpoint comparison construction applies to compare such packages with a specified forward-cylinder lift.

#### 4. Relative native elementary attachments

Complete the proper n-row entries of H^w by actual free flat inverse packages. Freely add the missing g,w of (2.1), mark w, and adjoin its free flat inverse package as well. There are no equations. Any map from these completions into a native weak category sends each completed marked cell to an actual equivalence.

The underlying inclusion has the left lifting property against every native omega-equifibration: Section 2 lifts g and the actual w, and FHM's flat-package lifting retains the target's actual inverse and cancellation data at all subsequent stages. The existing horn packages remain fixed.

With cofibrant source this is a native trivial cofibration in the native left semimodel structure derived from SSC. Thus the marked tensor free-pair attachment can be performed with the actual weak attaching terms and actual target evaluations retained. This is stronger than an unparametrized existence statement for a horn filler.

It applies to tensoring an already presented native elementary equivalence pair. It does not establish that all raw L head applications admit such a native presentation, or that independently assigned raw aliases have compatible native attaching terms. Those are separate hypotheses in an application to R6 Q1--Q3.

#### References

- R6 Section 3: prescribed-boundary ordinary-CaTT SSC.
- `r6-elementary-action-notes.md`: componentwise/native invertibility, the fixed tensor horn, and exact retyping.
- `r6-references/gray-catt-invertible-mixed-cells-r5-results.md`, Parts A and B: native tensor mapping algebras, the component criterion, and relative package comparison.
- S. Fujii, K. Hoshino, Y. Maehara, *omega-weak equivalences between weak omega-categories*, Theorem 3.2.14 and Lemma 3.2.7. <https://arxiv.org/pdf/2406.13240>.
- The same authors, *omega-equifibrations between strict and weak omega-categories*, Proposition 2.3.1 for exact boundary division with invertibility reflection, Proposition 4.4.2 for actual flat-package lifting. <https://arxiv.org/pdf/2511.09849v1>.

---

## Appendix A04

**Source note:** `r6-native-twisted-pair-neutrality.md`.

### Native twisted-pair neutrality under SSC

#### Statement

Work with ordinary Batanin–Leinster weak ω-categories, presented by CaTT
computads, and strict weak functors. Assume the ordinary-CaTT
strong-Steiner prescribed-boundary fullness premise of R6.

Let A be cofibrant. Fix actual parallel boundary terms for a new n-cell v.
Let P(-) be a finite succession of standard heterogeneous left or right
whiskerings by **already specified invertible cells of A**. At connector
dimension, P uses the same fixed pads. Fix a cell b of A with the source
and target required for a comparison from P(v).

Form the free extension B of A by:

\[
v,\qquad \gamma:P(v)\longrightarrow b\quad[\mathrm{inv}],
\tag{1}
\]

and a full equationless flat package of separate left and right inverse
candidates and invertible cancellations for γ and for the subsequently
marked new cells. All attaching terms and all bracketing choices in (1)
are retained. There are no equations identifying the two inverse
candidates or replacing the specified cancellations.

**Theorem.** The inclusion i:A→B is an ω-weak equivalence. More precisely,
i has a strict retraction and has the left lifting property against every
ω-equifibration.

The same statement applies to a collar written P(v)→Q(u), when u and all
the pads in Q(u) are already given in A: set b=Q(u).

This is a theorem about a **native CaTT attachment**. To apply it to the
raw L term algebra, one must still identify the actual new raw terms with
the generators of such an attachment or a composition of such
attachments. It does not identify that presentation automatically.

#### Inputs

The proof uses the following supplied native results.

1. Whiskering by an invertible cell is essentially ω-surjective, with
   prescribed literal lower boundaries, and reflects invertible
   connectivity. The same holds for a finite succession of such
   whiskerings. See Fujii–Hoshino–Maehara, *ω-weak equivalences between weak
   ω-categories*, Theorem 3.2.14 and Lemma 3.2.7:
   <https://arxiv.org/pdf/2406.13240>.
2. Whiskering preserves invertibility, and whiskering by invertible cells
   reflects invertibility. The first assertion is the invertibility
   closure theorem in the same paper. For reflection, lift an inverse
   through the essentially ω-surjective whiskering, lift the cancellation
   comparisons, and reflect their invertible connectivity by Lemma
   3.2.7.
3. An ω-equifibration lifts a prescribed invertible cell starting at a
   specified preimage. Its naturally marked map lifts every prescribed
   flat inverse package. See Fujii–Hoshino–Maehara,
   *ω-equifibrations between strict and weak ω-categories*, Definition
   4.1.1 and Proposition 4.4.2:
   <https://arxiv.org/pdf/2511.09849>.
4. SSC provides the native reversible-cylinder functor R, strict trivial
   fibrations d0,d1:R(X)→X, and an equifibration
   (d0,d1):R(X)→X×X. Consequently, if a map with cofibrant source has a
   strict retraction and the left lifting property against all
   equifibrations, it is an ω-weak equivalence. A proof of this last
   implication is reproduced below.

Only actual inverse candidates and their actual cancellation cells are
used. When the notation f^−l occurs in the proof, it denotes a selected
left inverse with a selected invertible cell f^−l;f→id. No equation
f^−l;f=id is used.

#### 1. Retraction

Essential zero-surjectivity of P, with the already fixed boundary
preimages, supplies an n-cell v0 in A and an invertible cell

\[
c_0:P(v_0)\longrightarrow b.
\tag{2}
\]

Interpret v by v0 and γ by c0. Choose actual separate inverse candidates
and invertible cancellations in A for c0; repeat for every new marked
cell in the flat package. The free universal property gives a strict weak
functor r:B→A with ri=1_A.

#### 2. Exact lifting against an equifibration

Let p:X→Y be an ω-equifibration and consider a commuting square from i to
p. The given interpretation of A in X fixes the pads and b. The given
interpretation of B in Y specifies cells

\[
v_Y,\qquad c_Y:P_Y(v_Y)\longrightarrow b_Y
\tag{3}
\]

and the entire chosen flat package. The subscripts only identify the weak
category in which the expressions are evaluated. Strictness of p gives
pP_X=P_Yp, with the fixed native operation and bracketing choices.

##### 2.1 Produce a provisional endpoint and comparison

Apply division inside X to obtain v0,c0 as in (2). Let l_Y be the **actual
left inverse candidate in the specified package of cY**, with its actual
invertible cancellation

\[
\lambda_Y:l_Y;c_Y\longrightarrow 1_{b_Y}.
\]

Form the invertible cell

\[
\beta=p(c_0);l_Y:
 P_Y(pv_0)\longrightarrow P_Y(v_Y).
\tag{4}
\]

Essential one-surjectivity of P_Y at the prescribed boundary gives a cell

\[
a:pv_0\longrightarrow v_Y
\]

and an invertible comparison

\[
\delta:P_Y(a)\longrightarrow\beta.
\tag{5}
\]

The cell P_Y(a) is invertible because it is invertibly connected to β.
Whiskering by the fixed invertible pads reflects invertibility, so a is
invertible.

The equifibration p lifts this actual a starting at v0. It yields an
invertible cell

\[
\widetilde a:v_0\longrightarrow v_1,
\qquad p(v_1)=v_Y,\qquad p(\widetilde a)=a.
\tag{6}
\]

##### 2.2 Produce a provisional collar over the exact endpoint

Put A*=P_X(ã). It is invertible. Choose a left inverse L* and its actual
invertible cancellation

\[
\Lambda:L^*;A^*\longrightarrow1_{P_X(v_1)}.
\]

Define

\[
c_1=L^*;c_0:P_X(v_1)\longrightarrow b_X.
\tag{7}
\]

This already has the correct literal boundary and the correct endpoint
image. Its image is not asserted to be cY.

Whisker (5) with cY and use associativity and the actual λY to form an
invertible comparison

\[
\kappa:P_Y(a);c_Y\longrightarrow p(c_0).
\tag{8}
\]

Explicitly, its successive values are

\[
\begin{aligned}
P_Y(a);c_Y
&\longrightarrow (p(c_0);l_Y);c_Y\\
&\longrightarrow p(c_0);(l_Y;c_Y)\\
&\longrightarrow p(c_0);1_{b_Y}\\
&\longrightarrow p(c_0).
\end{aligned}
\]

Every arrow is an invertible native cell. Reverse (8), left-whisker it
by p(L*), and then use associativity, p(Λ), and a unitor. This gives an
invertible cell

\[
\chi:p(c_1)\longrightarrow c_Y.
\tag{9}
\]

Its values are

\[
\begin{aligned}
p(L^*);p(c_0)
&\longrightarrow p(L^*);(P_Y(a);c_Y)\\
&\longrightarrow (p(L^*);P_Y(a));c_Y\\
&\longrightarrow 1_{P_Y(v_Y)};c_Y\\
&\longrightarrow c_Y.
\end{aligned}
\]

Here p(A*)=P_Y(a) by (6), so p(Λ) has exactly the required type.

##### 2.3 Lift the actual collar and all actual inverse data

Apply the equifibration property to (9), starting at c1. It supplies an
invertible cell χ̃:c1→c2 with

\[
p(c_2)=c_Y.
\tag{10}
\]

The cell c2 has the same literal lower boundary as c1. It is invertible
because c1 and χ̃ are invertible. Set

\[
v\longmapsto v_1,
\qquad\gamma\longmapsto c_2.
\]

Equations (6) and (10) make these **exact** lifts of the prescribed Y
values. Finally apply the marked equifibration lifting theorem to every
successive flat-package attachment. It lifts the prescribed left and
right inverse candidates, their prescribed cancellations, and all the
further packages without changing the already assigned generators.

This constructs the diagonal in the original square. Therefore i has the
left lifting property against every ω-equifibration.

#### 3. Why retraction and lifting imply weak equivalence under SSC

For completeness, let i:A→B have cofibrant source, retraction r, and the
lifting property just proved. Cofibrancy and the trivial fibration
d0:R(A)→A give h:A→R(A) with d0h=1_A. Put u=d1h. Both h and u are weak
equivalences by two-out-of-three.

The square with left side i, right side

\[
(d_0,d_1):R(B)\longrightarrow B\times B,
\]

top map R(i)h, and bottom map (1_B,iur), commutes. The right side is an
equifibration. Hence it admits a lift H:B→R(B) with

\[
d_0H=1_B,\qquad d_1H=iur.
\]

Again two-out-of-three shows that iur is a weak equivalence. The arrow
iu:A→B is a retract of iur:B→B in the arrow category: use i and r on the
domains and identities on the codomains. Thus iu is a weak equivalence.
Since u is a weak equivalence, i is one as well.

No strict identity-cylinder algebra map A→R(A) is required.

#### 4. Limits of the conclusion

The theorem solves the native prescribed-face lifting issue for a single
twisted marked collar. It remains valid when the prescribed pads are
composite cells or selected actual inverse/cancellation terms: only their
invertibility and their literal typing enter the proof.

##### Finite and transfinite collar sequences

Suppose a native relative computad admits an ordinal-indexed presentation
in which each successor stage has precisely the form (1), with all its
fixed pads already present and invertible at that stage, together with
redundant flat-package extensions. Suppose also that the initial algebra
is cofibrant. Every successor inclusion has the left lifting property
against equifibrations by Section 2, and the property is preserved by
composition and transfinite composition. The composite has a strict
retraction whenever the chosen division interpretations can be made into
the initial algebra in the stated generator order; the section-3 argument
then proves it weak directly. Alternatively, the SSC-native left
semimodel structure implies that a transfinite composition of these
trivial cofibrations, with cofibrant stages, is a trivial cofibration.

This corollary is useful for an already specified product-collar block.
For example, a first-active-coordinate collapse supplies such a sequence
if, at each matched pair, the actual upper attaching type has the form
P(v)→b, its only new lower endpoint is v, and every pad in P is one of the
previously assigned marked faces. Those are conditions on the **actual
native attaching terms**. A basis-pair collapse of the strict chain
complex does not by itself verify them.

It does not prove that an arbitrary family of raw L heads is a sequence of
these native attachments. For such an application, an exhaustive ordering
of the raw generators and their retained faces is still necessary. A
signed chain pivot or a strict tensor-basis collapse does not establish
that ordering.

---

## Appendix A05

**Source note:** `r6-native-retyping-audit.md`.

### Native retyping with exact endpoints and retained faces

#### 1. The correct lifting map

Assume the SSC-native reversible-cylinder construction. For every strict
native equifibration p:C→D, the relative path-source map

\[
q_p=(d_0,Rp):R(C)\longrightarrow C\times_{D,d_0}R(D)
\tag{1}
\]

is a **globular trivial fibration**. Its constructive proof is Section 1
of `r6-relative-grid-fibration.md`: first lift the source and the given
boundary, then use prescribed-boundary division and two exact
equifibration lifts to match the actual downstairs endpoint and actual
downstairs cylinder top. The proof uses the actual image of a chosen
inverse and its cancellation; it never identifies it with an
independently chosen inverse downstairs.

The distinction between a trivial fibration and an equifibration matters
here. Equation (1) lifts an arbitrary prescribed globular boundary.

#### 2. Retyping an entire cylinder

Let Y be a native weak ω-category, set C=R(Y), and let

\[
p=(d_0,d_1):C\longrightarrow Y\times Y.
\]

This p is an equifibration. Fix an n-cell c of C; thus c is a reversible
n-cylinder in Y. Suppose the following data have been specified:

1. A globular boundary in R(C), whose source endpoint boundary is the
   boundary of c. Its target endpoint boundary is the retained boundary
   desired for the replacement cylinder.
2. An actual n-cylinder ψ in Y×Y, whose source endpoint is p(c), and whose
   lower faces are the images of the boundary in item 1.

Apply (1) to this exact boundary lifting problem. It gives an n-cylinder
Ω in C with

\[
d_0\Omega=c,
\qquad R(p)\Omega=\psi,
\]

and with the entire prescribed boundary. Set c'=d1Ω. Then

\[
p(c')=d_1\psi
\tag{2}
\]

literally, and c' has exactly the retained lower cylinder faces.

This is the desired retyping. When ψ is the specified endpoint-identity
cylinder, (2) fixes both endpoint n-cells exactly. More generally ψ can
be the already specified native unitor/association cylinder needed by
the construction.

This formulation does not require the old and new lower cylinders to be
parallel cells of R(Y). In the general recursion they need not be:
their own lower faces can differ. The supplied data in item 1 are
reversible cylinders between those lower cylinders. A formula that only
composes parallel arrows A;c;B addresses a special case and is not a
replacement for (1).

#### 3. Higher comparisons of the recorded retypings

Retain Ω as part of the retyping record, rather than retaining only c'.
Suppose two such records have the same value under q_p and have a
prescribed parallel boundary. Lift the chosen identity higher cell of
their common q_p value using the globular trivial fibration (1). This
produces a comparison between the two records with that exact boundary.
It is invertible because q_p reflects invertibility.

The same argument lifts every further prescribed higher comparison. If
the two base records differ but a particular comparison of those records
has already been given in the pullback target of (1), lift that comparison
instead. Thus native pasting coherences and previously selected generic
coherences can be transported through the retyping construction with
their actual lower fields retained.

This does not say that the fibre of p over fixed endpoints is
contractible. The lifted data include the comparison Ω from a prescribed
old candidate, and the map whose lifting property is used is q_p, not p.

#### 4. Simultaneous retention of tensor-face data

Suppose Y=H_q(Z), D=H_{∂Dq}(Z), and f:Y→D is the strict tensor-face
restriction. The native tensor-grid theorem makes f an equifibration.
The relative endpoint theorem makes

\[
r_f:R(Y)\longrightarrow
 (Y\times Y)\times_{D\times D}R(D)
\tag{3}
\]

an equifibration. Apply (1) with C=R(Y) and p=r_f.

Its target record now retains both endpoint grids and the entire
prescribed proper-q cylinder. Consequently the same retyping procedure
can fix all three simultaneously. A proposed application must supply
the compatible downstairs record, including its actual lower faces;
the lifting theorem does not manufacture compatibility of independently
specified data.

#### 5. Audit of the native-expression substitution recursion

Consider the proposed transport recursion for the raw grid map
G_y:X→H_q(Z), with X a free native computad. Let δ_H be the generic
comparison for a native CaTT head H. Let η denote the recursively chosen
normalization cylinders. The candidate for H[σ] is the paste

\[
 R_H(\eta_\sigma);\delta_H[\sigma].
\tag{4}
\]

Its lower faces can be retyped by Section 2 using the previously chosen
substitution comparisons. This yields η_(H[σ]) with its retained actual
boundary, and records the retyping cylinder Ω.

The useful induction has two phases in each output dimension n.

* First construct η for all n-terms, using substitution comparison data
  for their proper boundaries, of dimension less than n.
* Then construct the n-dimensional substitution comparisons, by
  structural induction on a native expression t over a globular pasting
  arity Θ. For t=H[τ], expand (4), use the comparisons for the proper
  expression trees τ, apply native R-pasting coherence, and undo the
  recorded generic retyping defining δ_(H[τ]).

There is no step in this expansion in which δ_H acts on η_σ. The
operations acting on η and its comparison data are native R operations
and native cylinder pasting. δ_H is evaluated at the actual unmodified
argument tuple σ.

The quantifier on t is essential. The intermediate τ are native terms
over the same generic pasting arity Θ. Therefore all generic expressions
δ_(H[τ]), δ_H[τ], and their recorded generic retypings are L terms over

\[
\Sigma\Theta\vee\Sigma D^q.
\]

The unmarked-pasting L fullness premise can supply their exact generic
comparisons, including prescribed endpoint identity data, before any
actual σ is applied. The actual σ may consist of arbitrary L terms with
composite attaching boundaries. It is substituted into the already
chosen generic comparisons; it need not be flattened into a new
globular-pasting presentation.

Higher comparison bookkeeping must use the recorded retypings from
Section 3. Invertibility alone is not a justification for comparing two
arbitrary chosen cells between fixed endpoints. With a compatible base
coherence, however, (1) supplies exactly the required relative higher
lift.

#### 6. Scope for a density argument

This verifies the local native retyping mechanism and the absence of a
δ_H-on-η circularity in the stated two-phase recursion. It does not by
itself prove a global L density theorem.

In particular, a strictification constructed by lifting through
d1:R(H_q Z)→H_q Z chooses the source value on a free computad generator.
That chosen source is not automatically a term in a previously specified
native cover. An application to relative grid closure must additionally
construct the action on an already given input normalization cylinder,
or prove that the required generator sources lie in the cover with their
specified literal boundaries.

---

## Appendix A06

**Source note:** `r6-native-grid-transport.md`.

### Native tensor-grid transport with retained cylinder faces

#### Status and notation

This note develops the direct native transport construction requested in R6.
Its source is a **free ordinary CaTT computad algebra**. The construction
uses native cylinder algebras supplied by the R6 strong-Steiner fullness
premise. It does not use a tensor product of globular-operad bimodules or
assert that such a tensor preserves input pushouts.

Write W for ordinary CaTT. For a W-algebra Y, RY denotes the native algebra
of reversible cylinders, with strict endpoint maps d0,d1:RY -> Y. A
cylinder is a full record, including all lower cylinder fields. A cylinder
between two n-cells is itself an n-cell of RY; its principal cell in Y has
dimension n+1. An invertible comparison between cylinder records may itself
be a reversible cylinder in RY. It need not be a globular cell between
literally parallel principal cells of Y.

Reversing a reversible cylinder below means reversing its **time
direction**, using the inverse packages of its padding cells and its
principal cell. It does not mean taking an inverse of the n-cell that
the cylinder defines in RY. That n-cell need not be invertible: its
d0-image can be a noninvertible n-cell of Y.

The fixed native tensor templates P[p,q] and the native mapping algebras
H_q(Y) are those constructed in `r6-homwise-fullness-notes.md`. The
component-invertibility theorem and the proper-face restriction
equifibration are proved in the related mixed-cells report, Part A, and in
`r6-elementary-action-notes.md`. In particular,

\[
 p_q:H_q(Y)\longrightarrow H_{\partial D^q}(Y)
 \tag{0.1}
\]

is a native omega-equifibration. The same constructions respect the
already chosen weak tensor attaching terms literally.

#### 1. The native relative retyping tool

The following fact is stronger than equivalence lifting for the pair
endpoint map. It is the tool needed when a proposed track has the correct
endpoints but its full lower cylinder record must be replaced.

**Lemma 1 (relative path-source lifting).** If p:C -> D is a native
omega-equifibration, then

\[
 q_p=(d_0,Rp):RC\longrightarrow C\times_{D,d_0}RD
 \tag{1.1}
\]

is a globular trivial fibration. There is the analogous target version.

The proof is given in `r6-relative-grid-fibration.md`. Equivalently, factor
(1.1) through

\[
 r_p:RC\longrightarrow(C\times C)\times_{D\times D}RD.
\]

The map r_p is an equifibration by the relative endpoint theorem (related
mixed-cells report, Part B, Section 1). Forgetting the second C endpoint is
a pullback of p, hence an equifibration. The projection of the target of
(1.1) to C is a pullback of d0:RD -> D and is a globular trivial fibration.
Its composite with q_p is d0:RC -> C, also a globular trivial fibration.
Thus q_p is weak by two-out-of-three, and is both weak and an
equifibration, which makes it a globular trivial fibration.

Apply this with

\[
 C=RY,\qquad D=Y\times Y,\qquad p=(d_0,d_1).
 \tag{1.2}
\]

Fix a globular family of native identity cylinders in Y and in Y x Y.
It is obtained over each free globe by the native pasting fullness theorem,
with its lower identity cylinders fixed, then evaluated at the given
cell. This is a globular choice natural under strict native maps; it is
not asserted to be a strict algebra map Y -> RY.

Suppose chi is a candidate n-cylinder with endpoints a,b. Suppose a
different lower cylinder boundary has already been retained, and suppose
full reversible comparison cylinders from the boundary of chi to that
retained boundary are given. Require their images under p to be the
previously selected identity cylinders on the endpoint boundary.

The pair

\[
 (\chi,\operatorname{ic}(a,b))
\]

is an n-cell in the target of (1.1). Lift it with those prescribed lower
comparison records. Its lift is a full reversible cylinder

\[
 \kappa:\chi\rightsquigarrow\eta
 \quad\text{in }RY.
 \tag{1.3}
\]

The target eta has exactly the retained lower boundary, and its endpoint
pair is literally (a,b), because Rp(kappa)=ic(a,b). Thus neither endpoint
n-cell changes. This is not the weaker operation which chooses an
unrestricted target endpoint.

The lifting also controls higher choices. Two specified lifts with the
same prescribed boundary and the same image under q_p are joined by a
lift of the identity higher cell. That comparison is invertible because
globular trivial fibrations reflect invertibility. The same assertion
holds with any specified higher boundary, in every dimension. When the
two base records are related by a specified native pasting coherence,
lift that coherence instead. Consequently retyping is available with
full retained comparison records and with all their higher comparisons.
This statement does not assert that a fibre of the mere pair endpoint
equifibration p is contractible.

There is a relative version over (0.1). Apply Lemma 1 to p_q and to its
induced relative endpoint maps. It retains a prescribed family on every
proper q-face, including the comparison fields, while choosing the
remaining top entries.

#### 2. The actual primitive tensor as a globular grid map

Choose the standard atomic L heads G[p,q] so that their actual weak
boundaries are the evaluations of P[p,q]'s native tensor boundaries.
This choice is possible inductively: proper atom values have already
been assigned, and their native weak boundary expressions have the
strict boundary of the tensor atom. The operation-case L rule therefore
admits a head with exactly that written type over

\[
 \Sigma D^p\vee\Sigma D^q.
\]

This selects an admitted head; it does not identify different admitted
heads by a definitional equality.

Fix an actual cell y of native dimension q in the second hom. For each
cell x of native dimension n in the first hom, assign all entries of the
globe tensor D^n tensor D^q by the corresponding G[r,s] applied to the
actual faces of x and y. The template types make this a literal grid
map. It gives a globular map

\[
  G_y:X\longrightarrow H_q(Z),
 \tag{2.1}
\]

where X and Z are the relevant native hom algebras of the L model.
In general (2.1) is not a strict W-map. In particular the raw term
G[H[sigma],y] is not definitionally the H_q evaluation of H on the
individual G[sigma_i,y] grids.

#### 3. Generic native-head comparison records

Put Y=H_q(Z). For each native head H of output dimension n, with original
globular pasting arity Theta, choose a reversible cylinder

\[
 \delta_H:
 H_Y(G_y(\boldsymbol x))\rightsquigarrow
 G_y(H_X(\boldsymbol x)).
 \tag{3.1}
\]

The proper first-factor boundary records in (3.1) are the records
already constructed for H's actual boundary terms. The proper q-face
records are the choices already made for those parameter faces.

These records can be selected as L terms in the original, unmarked
globular pasting context

\[
  \Sigma\Theta\vee\Sigma D^q.
 \tag{3.2}
\]

To construct them, induct on n+q. The boundary terms of H have native
dimension at most n-1; their records are therefore available. Every
proper q-face has smaller q. The source and target of the remaining
principal grid entry are literally parallel by those previously
assigned records. Their strict images agree: both evaluate to the same
tensor of the strict native value of H with the designated parameter
face. The lower comparison records have the prescribed identity strict
images. Unmarked-pasting FULL in L, which R6 supplies, fills the final
entry with that strict identity image. The unmarked-pasting marking
criterion makes it inv. Repeating on the proper tensor faces gives
(3.1); the H_q component criterion makes the resulting cylinder
reversible.

Every term in (3.1) is fixed once for its generic head, original arity,
and parameter globe. It is subsequently evaluated by the literal L
substitution. No native computad substituted for Theta is presumed to
remain a globular pasting context.

For a native term t over a globular pasting arity, its comparison record
is assembled recursively from (3.1), native cylinder actions, and native
cylinder composition. Whenever its written lower boundary differs from
the already retained record, use Lemma 1 and retain the resulting
comparison (1.3). The construction is organized in Section 4, so this
sentence does not assume strict compatibility of independently chosen
records.

#### 4. One-sided transport on a free native computad

The useful orientation is from a strict native evaluation F towards
the actual globular map G. In this orientation a primitive delta record
is always evaluated at G-values. It is never asked to act on an
argument-normalization cylinder.

Let X=W(Gamma) be a free native computad algebra, finite or infinite.
The following construction produces a strict native map F:X -> Y and
a globular family of reversible cylinders

\[
  \eta_t:F(t)\rightsquigarrow G_y(t).
 \tag{4.1}
\]

It also produces the substitution-comparison records used below. For a
native term t in its original pasting arity and an actual native
substitution sigma, the record compares eta_(t[sigma]) with

\[
 R_t(\boldsymbol\eta_\sigma)\ ;\ \delta_t[\sigma].
 \tag{4.2}
\]

Here R_t is the strict native evaluation of the term t in RY, and the
semicolon is the chosen native pasting of reversible cylinders. The
comparison is a full reversible cylinder in RY, relative to the
retained lower comparisons and the specified endpoint identity
cylinders. Expression (4.2) is not asserted to equal eta_(t[sigma]).

##### 4.1 The two-phase induction

Induct on native input dimension n. At each dimension perform two
phases. All finite coherence levels are included at the lower input
dimensions before advancing to n. The separate structural recursions
below are on finite native term trees.

**Phase A: define all eta records in dimension n.**

For a declared computad generator a of dimension n, its attaching terms
have smaller dimension. Their F values and eta records are therefore
already fixed. Lift the actual cell G_y(a) along the endpoint trivial
fibration d1:RY -> Y with that prescribed cylinder boundary. This
selects eta_a and F(a), keeping G_y(a) as the literal target endpoint.
The selected generator values extend to a strict native map F on the
n-skeleton. With prescribed proper q-face data, use the relative target
version of Lemma 1 for p_q; its target value and all its proper-face
records are then retained.

For a native head application t=H[sigma], first construct

\[
 \widetilde\eta_t
 =R_H(\boldsymbol\eta_\sigma)\ ;\ \delta_H[\sigma].
 \tag{4.3}
\]

The argument records in (4.3) either have smaller dimension or are
records for proper term subexpressions of t. Thus structural recursion
within dimension n suffices. Its two endpoints are literally F(t) and
G_y(t).

The lower cylinder fields of (4.3) are the corresponding expressions
(4.2) for the proper boundary terms of H. Phase B in dimension n-1
already supplied their full comparison records to the retained eta
fields. Apply Lemma 1 to retype (4.3), with those records as its written
boundary. Call the target eta_t and retain the entire reversible
comparison

\[
 k_t:\widetilde\eta_t\rightsquigarrow\eta_t.
 \tag{4.4}
\]

The endpoints F(t),G_y(t) remain literal and every lower eta field
remains its previously selected value. This constructs all n-dimensional
term records. There is no induction hypothesis asserting that the
same-dimensional retyping cell (4.4) was already available.

**Phase B: substitution comparisons in dimension n.**

Construct the comparison between (4.1) and (4.2) by structural recursion
on the native term t in its original pasting arity. For a variable it
is native identity/unitor comparison. For t=H[tau], begin with the
recorded retyping for the actual term H[tau[sigma]]. Before retyping,
its record is

\[
 R_H(\boldsymbol\eta_{\tau[\sigma]})\ ;\
 \delta_H[\tau[\sigma]].
 \tag{4.5}
\]

Apply the induction comparisons for the strictly smaller terms tau_i
under the native R_H action. Then apply the native coherence comparing
evaluation of pasted cylinders with pasting their evaluations. This
changes (4.5), by a specified invertible comparison, into

\[
 R_{H[\tau]}(\boldsymbol\eta_\sigma)\ ;\
 \bigl(R_H(\boldsymbol\delta_\tau[\sigma])\ ;\
             \delta_H[\tau[\sigma]]\bigr).
 \tag{4.6}
\]

The parenthesis is the unretyped recursive record for delta_(H[tau]),
evaluated by sigma. Apply its **already selected generic retyping**
after that substitution. This is the required comparison to (4.2).
The equality delta_H[tau][sigma]=delta_H[tau[sigma]] used here is the
ordinary, literal substitution equation of L.

Only the native R action is applied to argument comparison records.
The delta_H term is evaluated at the actual G-images of tau[sigma]
throughout. No step of this calculation requires a naturality cell
obtained by applying the nonnative delta_H operation to eta_sigma.

##### 4.2 Retaining full boundaries and higher records

The comparisons in (4.5)--(4.6) initially have the lower comparison
fields induced by their pasting expressions. At dimension n these
lower fields are exactly the lower-dimension substitution diagrams
already considered. Use the relative path-source lift of Lemma 1 to
retain their previously chosen comparison records. This is done for
the full records, rather than just their principal cells.

For a further finite coherence diagram, expand each occurrence of an
eta record using (4.4), and each substitution comparison using
(4.5)--(4.6). After these expansions its remaining base diagram consists
of native cylinder-pasting coherences and the same substituted generic
delta records. Native SSC on stacked prism presentations supplies the
former with their retained faces. Comparison of distinct recorded
retyping lifts is supplied by the globular trivial fibration (1.1),
with the displayed lower records prescribed. Its higher fillers are
invertible because their base comparisons are invertible. Repeating
the same boundary lifting in every finite dimension supplies the
higher substitution and pasting comparisons.

The well-founded order is as follows: a boundary record decreases
native input dimension; within the fixed dimension, (4.5)--(4.6)
decreases the term tree to tau_i. Increasing a coherence dimension is
handled by a globular-boundary lift, not by claiming that its raw term
has smaller output dimension. Each individual term constructed by
this procedure is finite.

The same construction is relative to (0.1): retain the proper q-face
records at every lifting step. It therefore gives F and eta with
literal restriction to the already selected proper parameter faces.

#### 5. Action on an already specified reversible cylinder

The preceding construction can be used without changing the endpoints
of a given cylinder in X. Let gamma be an actual reversible n-cylinder
from x to x'. Its image under the strict native map F is the actual
cylinder R(F)(gamma). Define the transported cylinder by the fixed
paste

\[
 \mathcal G_y(\gamma)
 =\operatorname{rev}(\eta_x)\ ;\ R(F)(\gamma)\ ;\ \eta_{x'}.
 \tag{5.1}
\]

Here rev is reversal in the time direction. It uses the actual inverse
packages of the cylinder's invertible fields; left and right choices
are kept separate whenever a cancellation is used. Its
endpoints are exactly G_y(x) and G_y(x'). Because eta is a globular
family and inverse/pasting of native cylinders preserve their written
globular boundaries, the lower fields of (5.1) are the previously
constructed applications of (5.1) to the lower fields of gamma. Proper
q-face values also restrict literally by Section 4.

Thus (5.1) acts on the **given** forward cylinder. It does not replace x'
by the endpoint of an unrelated lift. All endpoint and lower-face
compatibilities are carried by the records already retained in
Section 4.

There is an equivalent direct description of its principal value. Apply
the actual primitive G to gamma's principal cell. Its source and target
are G applied to the two native padding expressions of gamma. Use the
delta records for those finite native expressions to compare them to
the padding expressions formed from the transported lower fields.
The substitution comparisons from Section 4 align these records with
the already retained fields, and Lemma 1 makes the final retyping
literal. Formula (5.1) specifies the coherent choice of the resulting
record; the native comparison machinery compares the two descriptions.

For two composable actual cylinders, the comparison from (5.1) on
their composite to the composite of their (5.1) values is obtained by
inserting the actual time-reversal cancellation of the middle eta
record, together
with native cylinder-pasting coherence. Higher comparisons use the
retained inverse packages and the higher records from Section 4. This
keeps the actual endpoint cells fixed.

#### 6. Limits of the theorem as currently written

The construction is a native weak transport theorem for the actual
primitive tensor grid map (2.1). It does not state that G is a strict
native map, that H_q is the raw L internal hom, or that the raw BCW
multitensor preserves ordinary pushouts.

To use it for the full R6 head theorem, one still has to write the
multi-factor assembly on a strong cylinder's ordered-time tensor basis,
and then extend from that native basis to the entire generic raw L hom.
The generic native-basis inclusion is a native trivial cofibration by
SSC and unmarked L fullness. Its lifting against the pair endpoint
equifibration is a possible final extension step once the native basis
action and its relative multi-factor faces have been specified.

In particular no arbitrary raw L context has been declared full merely
because its strict hom complex is strong Steiner. The remaining
application must retain the concrete local track records and the
outer-leg whiskerings when forming the map on the native tensor basis.

---

## Appendix A07

**Source note:** `r6-native-cylinder-fusion.md`.

### Native cylinder pasting and head-distribution coherences

#### Scope and hypotheses

Assume the ordinary-CaTT prescribed-boundary strong-Steiner fullness premise of R6, with the actual weak attaching terms retained. Write W for the native ordinary-CaTT theory. Use the native directed and reversible cylinder algebras O(A), R(A) constructed from that premise. The endpoint maps d0,d1:R(A) -> A are globular trivial fibrations, and (d0,d1) is an omega-equifibration.

This note establishes the native pasting comparison used in the two-phase construction in `r6-native-grid-transport.md`. It does not give an action of a nonnative L head. A cylinder identity or a cylinder concatenation below is a globular operation; neither is asserted to be a strict W-algebra map.

A full reversible n-cylinder in A is an n-cell of R(A). A reversible comparison between two such records is an n-cell of R(R(A)). Its two endpoint records need not be parallel n-cells of R(A): its lower cylinder records provide the required changes of their faces.

#### 1. A single generic presentation for a finite cylinder string

Let J_r be the directed interval subdivided into r edges, and let Theta be a finite ordinary globular pasting context. The integral complex

\[
  \lambda J_r\otimes\lambda\Theta
  \tag{1.1}
\]

is finite strong Steiner. Fix its native weak presentation C_r(Theta) as follows. At each time vertex, use the actual renamed copy of Theta. At each adjacent time edge, declare the prism of each variable with the standard cylinder type formed from the previously declared prisms of its proper faces. Thus maps from the free native algebra on C_r(Theta) to A are exactly Theta-shaped strings of r composable directed cylinders, with the indicated actual weak attaching terms. Requiring the prism values to be invertible gives strings of reversible cylinders.

There is a strict augmented directed-complex map

\[
  c_r:I\longrightarrow J_r,
  \qquad c_r(e)=e_1+\cdots+e_r,
  \tag{1.2}
\]

which sends the two vertices to the two extreme vertices. Its tensor with the identity of lambda Theta specifies the strict image of cylinder concatenation. In particular this specifies the entire strict cell, including every atom-tableau row, rather than only the highest chain. Faces of a globe in Theta restrict this map literally.

Native SSC applied to C_r(D^n), inductively on n with the already selected lower concatenations retained, gives a concatenation operation

\[
  m_r:R(A)\times_A\cdots\times_A R(A)\longrightarrow R(A)
  \tag{1.3}
\]

on the underlying globular sets. Its endpoints are the two extreme endpoint cells. Its principal top has the strict image specified by (1.2). The generic presentation has dimension at most n+1; every variable in dimension n+1 is a prism of an n-variable. These values are invertible on a reversible-cylinder assignment, so the native invertibility closure theorem makes the output principal top invertible. The same applies to every proper cylinder field.

The operations in (1.3) commute literally with strict native functors, because each output field is a fixed native term. They need not preserve native head evaluation strictly. Fix m_2 as binary concatenation; the other m_r can either be chosen directly or used as comparison targets for binary bracketings.

Likewise, collapsing I onto a vertex supplies the strict image for a globular identity-cylinder family ic_A(a). Native SSC on the ordinary globe selects its actual fields, by induction on the input dimension. This choice commutes with strict native functors. It is not a strict algebra section A -> R(A).

#### 2. Distribution of native head evaluation over concatenation

Let H be a native primitive head of output dimension n and original pasting arity Theta. Let alpha and beta be composable Theta-shaped reversible-cylinder assignments. The following are actual n-cylinders with the same endpoint n-cells:

\[
 L_H=R_H(m_2(\boldsymbol\alpha,\boldsymbol\beta)),
 \qquad
 U_H=m_2(R_H(\boldsymbol\alpha),R_H(\boldsymbol\beta)).
 \tag{2.1}
\]

Their lower cylinder fields need not be equal. Inductively retain the full distribution comparisons for the actual proper boundary terms of H. Those comparisons supply the boundary of a proposed reversible comparison

\[
 D_H:L_H\rightsquigarrow U_H
 \quad\text{in }R(A).
 \tag{2.2}
\]

Prescribe its image under (d0,d1):R(A) -> A x A to be the already selected identity cylinders on the two common endpoint n-cells. These endpoint identity cylinders have exactly the required lower faces by the globular construction in Section 1.

All of these expressions are native terms over the one context C_2(Theta). Both strict interpretations in (2.1) are the image of the same prism under

\[
 c_2\otimes |H|:I\otimes D^n\longrightarrow J_2\otimes\lambda\Theta.
 \tag{2.3}
\]

Here |H| is the strict globe map classified by H. Tensor functoriality gives equality of the full strict maps, including their restrictions to all proper faces. The already prescribed lower distribution fields and endpoint identity fields have the strict identity images on these equal faces. Consequently the proposed final principal field in (2.2) has literally parallel native endpoints and has the strict identity between their common strict value. SSC supplies that field in C_2(Theta).

The final field in A has dimension n+2, whereas C_2(Theta) has dimension at most n+1. It is therefore invertible by native coherence invertibility. The other new comparison fields are obtained by the same dimension induction. To regard the result as a reversible cylinder in R(A), use the trivial fibration d0:R(A) -> A: it reflects invertibility, and the relevant endpoint fields are the chosen invertible identity fields. Thus (2.2) is a full reversible comparison, with the retained lower records and the prescribed endpoint identity records.

The same construction works for m_r. For a composite native term t, use structural evaluation and these head comparisons; no additional head is introduced. In particular, the substitution equation R_(H[tau])=R_H R_tau is literal, while the distribution comparison is recorded data.

#### 3. Association, units, and finite native fusion diagrams

Every binary bracketing of an r-fold concatenation has the strict image (1.2). Hence any two such bracketings can be compared in C_r(D^n), with their already selected proper-dimensional comparison records and the chosen endpoint identity records. SSC fills the final field exactly as in Section 2. Unit comparisons use a time edge collapsed to a vertex. Inserting this collapse is a strict map of the same generic prism presentations; no strict identity-cylinder section is required.

For a finite diagram built from native head evaluation, concatenation, these associators, unitors, and the comparisons D_H, use the single generic context C_r(Theta) containing its original inputs. Expand composite native terms by literal native substitution. Each vertex of the resulting diagram has the same prescribed strict prism image. Each comparison arrow has the strict identity image on that value. If an already retained higher boundary is specified and is literally well typed, its next strict filler is the identity. SSC therefore gives the next native higher comparison with that exact boundary. Continue by coherence dimension. Each requested finite field is a finite term over the fixed finite context.

The statement is relative to the lower records: it does not select fresh lower comparisons when filling a higher field. It also does not infer that arbitrary inverse-package data form a strong-Steiner context. When an application introduces actual inverse candidates or cancellation fields, their retained comparisons are supplied by the native relative package theorem, not by replacing the package presentation with (1.1).

Every strict native functor commutes literally with the chosen generic terms. In particular, if A=H_q(Z), restriction to a proper q-face retains these native comparisons exactly. Further full-cylinder retypings relative to the endpoint map or to the tensor-face map are provided by the relative path-source trivial fibration proved in `r6-relative-grid-fibration.md`.

#### 4. Exact use in the two-phase recurrence

For the actual primitive tensor globular map G_y:X -> H_q(Z), let delta_H be the fixed generic native-head compatibility cylinder. Suppose the recursively retained record is obtained by retyping

\[
  R_H(\eta_\sigma);\delta_H[\sigma].
  \tag{4.1}
\]

At a substitution t=H[tau], the induction comparisons replace each eta_(tau_i[sigma]) by the retained comparison to R_(tau_i)(eta_sigma);delta_(tau_i)[sigma]. Section 2 distributes R_H across those pasted cylinders. Native substitution then identifies the first factor literally with R_(H[tau])(eta_sigma). The remaining factor is

\[
  R_H(\boldsymbol\delta_\tau[\sigma]);
       \delta_H[\tau[\sigma]].
  \tag{4.2}
\]

Literal L substitution identifies the final term here with delta_H[tau][sigma]. The previously selected generic retyping of (4.2), made over the original arity of t, gives delta_t[sigma]. Association and the endpoint identity comparisons are the native fields fixed in Section 3. Full retyping is performed through the relative path-source trivial fibration, retaining those fields rather than replacing them with mere invertibility assertions.

Thus the distribution step does not apply the nonnative delta_H term to eta_sigma. It evaluates native operations on cylinders and substitutes the actual argument tuple into an already selected generic delta_H. This resolves the local fusion obligation in the direct two-phase recursion. It does not establish the subsequent multi-factor density or raw L head extension theorem.

---

## Appendix A08

**Source note:** `r6-cylinder-reversal-and-reedy.md`.

### Full-record cylinder reversal and finite Reedy lifting

This note audits the conjugation formula in Section 5 of `r6-native-grid-transport.md` and proves the finite Reedy step needed to pass from relative tensor-grid mapping fibrations to H_q(p) itself. The hypotheses and the native tensor-grid constructions are those of `r6-relative-grid-fibration.md`.

#### 1. A cylinder is a time-direction equivalence of grids

Choose the coherent auxiliary weak tensor presentations P[p,n] so that

\[
 P[0,n]=D^n,
 \qquad P[1,n]=C(D^n),
 \tag{1.1}
\]

where C(D^n) is the actual native cylinder presentation used to define R(A): its variables are the two endpoint copies of every globe variable and its time-prism variable, whose attaching type is the standard padded cylinder type. These choices agree on every proper n-face. They extend to all P[p,n] by the same strong-Steiner induction used for the general tensor templates. No independently chosen weak attaching terms are identified.

An n-cylinder c in R(A) is consequently the same literal assignment of variables as a 1-cell

\[
 \widetilde c\in H_n(A)_1.
 \tag{1.2}
\]

Its source and target as a 1-cell of H_n(A) are the complete n-globes classified by the two endpoint n-cells of c. The positive time-row values of this grid are exactly the principal prism fields of c and of all its proper globular faces. They are invertible by the definition of R(A). The tensor-grid component criterion therefore proves that (1.2) is an invertible 1-cell of H_n(A).

This is the relevant invertibility. The n-cell c of R(A) need not be invertible in the native n-direction: its endpoint n-cells in A need not be invertible. Reversing time must not be described as applying an n-dimensional inverse operation of R(A) to c.

Native composition of 1-cells in H_n(A) defines concatenation of n-cylinders. Restriction to a proper n-face is a strict native map H_n(A) -> H_(n-1)(A). Consequently this concatenation preserves all globular cylinder faces literally. The identity 1-cell of H_n(A) defines a globular identity n-cylinder. These operations are the choices m_2 and ic in `r6-native-cylinder-fusion.md`; they are not asserted to be strict algebra maps in the native n-direction.

#### 2. Reversing a specified globular family

Let eta be a globular family of reversible cylinders, indexed by the cells of a globular set X. Thus eta_x is an n-cylinder whenever x is an n-cell, and

\[
 \partial^\epsilon\eta_x=\eta_{\partial^\epsilon x}
 \quad(\epsilon\in\{-,+\})
 \tag{2.1}
\]

literally. The symbols partial here denote globular cylinder source and target, not time endpoints.

Choose time-direction inverse data by induction on n. For n=0, choose separate actual left and right inverse candidates for the 1-cell eta_x in H_0(A)=A, with their actual cancellations and further flat packages. At n>0 the packages already selected for the proper faces of eta_x give an actual package over the proper n-faces of the 1-grid (1.2). The exact relative separate-package theorem extends this package over the entire D^n while retaining the forward grid eta_x and every proper-face package. It supplies left and right inverse 1-grids

\[
 \ell_x,r_x\in H_n(A)_1,
\]

and actual cancellations

\[
 \lambda_x:\ell_x;\eta_x\longrightarrow1,
 \qquad
 \rho_x:\eta_x;r_x\longrightarrow1,
 \tag{2.2}
\]

with all their proper n-face values already fixed. Their time-row entries are invertible by the same component theorem, so they define reversible n-cylinders. In particular the chosen right reversal

\[
 \nu_x:=r_x
 \tag{2.3}
\]

satisfies

\[
 \partial^\epsilon\nu_x=\nu_{\partial^\epsilon x}
 \tag{2.4}
\]

literally. It has the reversed time endpoints.

This construction concerns the specified family eta. It does not assert a canonical natural inverse-selection operation on the category of all unstructured weak categories. In a syntactic application the actual flat packages and the finite terms selecting their lifts are retained as data and then substituted.

##### Keeping the two actual inverse candidates distinct

The reversal in (2.3) uses the actual right inverse. It does not identify ell_x with r_x. If a left cancellation for the same r_x is required, construct it from the two actual packages. For a time equivalence f:a -> b, with l,r:b -> a and actual lambda:l;f -> id_b and rho:f;r -> id_a, there is a specified invertible comparison l -> r given by

\[
 l\longrightarrow l;1_a
 \longrightarrow l;(f;r)
 \longrightarrow(l;f);r
 \longrightarrow1_b;r
 \longrightarrow r.
 \tag{2.5}
\]

The second step uses an actual inverse of rho; the fourth uses lambda. Native unitors and associators give the other steps. Reverse (2.5), whisker by f, and then apply lambda. This gives an actual left cancellation r;f -> id_b. Formula (2.5) is a fixed native expression in the retained package fields and therefore respects the proper-face restrictions literally. Further package comparisons are supplied by the relative package theorem with the same fixed forward family.

#### 3. The conjugation formula preserves the full cylinder boundary

Let F:X -> Y be a strict native map between free native computad algebras, let G:X -> Y be a globular map, and let

\[
 \eta_x:F(x)\rightsquigarrow G(x)
\]

be the full globular family furnished by the native transport construction. Choose the globular time reversal nu of Section 2.

For an actual n-cylinder gamma in R(X), put

\[
 x=d_0\gamma,
 \qquad x'=d_1\gamma.
\]

Define, with a fixed binary bracketing,

\[
 T(\gamma)=
   \nu_x\ ;\ R(F)(\gamma)\ ;\ \eta_{x'}.
 \tag{3.1}
\]

These three n-cylinders have consecutive, literally equal time endpoints:

\[
 G(x)\rightsquigarrow F(x)
 \rightsquigarrow F(x')
 \rightsquigarrow G(x').
\]

Thus (3.1) has exactly the desired endpoint n-cells G(x) and G(x'). It uses the given forward cylinder gamma; it does not choose a new target endpoint.

Now let gamma_epsilon=partial^epsilon gamma be its actual globular source or target cylinder. Time endpoints commute with globular faces, so

\[
 d_0\gamma_\epsilon=\partial^\epsilon x,
 \qquad
 d_1\gamma_\epsilon=\partial^\epsilon x'.
 \tag{3.2}
\]

Since eta and nu are globular, R(F) is a globular map, and the chosen concatenation restricts literally along parameter-globe faces, taking the face of (3.1) gives

\[
\begin{aligned}
 \partial^\epsilon T(\gamma)
 &=\nu_{\partial^\epsilon x}\ ;\
      R(F)(\partial^\epsilon\gamma)\ ;\
      \eta_{\partial^\epsilon x'}\\
 &=\nu_{d_0\gamma_\epsilon}\ ;\
      R(F)(\gamma_\epsilon)\ ;\
      \eta_{d_1\gamma_\epsilon}\\
 &=T(\gamma_\epsilon).
\end{aligned}
 \tag{3.3}
\]

Equation (3.3) compares the complete lower cylinder records. It does not replace gamma_epsilon by one of its endpoint cells. Repetition proves equality for every iterated proper globular face. Thus T is a well-defined globular operation on actual reversible cylinders.

For two time-composable cylinders gamma:x -> x' and delta:x' -> x'', the pasted expression T(gamma);T(delta) has the middle adjacent factor eta_(x');nu_(x'). Its actual right cancellation is rho_(x') from (2.2). Native association and head-distribution coherences therefore provide the comparison to T(gamma;delta). The identity comparison additionally uses the derived left cancellation for nu_x;eta_x from (2.5). These are actual comparisons, not strict composition or unit laws.

A cancellation 2-grid in H_n(Y) can be read as a full comparison of n-cylinders using the standard positive compression I tensor I -> D^2, tensored with D^n. The native SSC compression/retyping construction retains the already selected proper n-faces and the prescribed endpoint identity cylinders. Thus the package fields used above have the required full-record cylinder types. Higher comparisons retain the same package fields and use native prism fusion plus the relative package and path-source lifting theorems.

#### 4. Retention of an additional parameter boundary

Suppose Y=H_q(Z), and all proper q-face values of F, eta, and the requested reversal data have already been fixed compatibly. Put p_q:Y -> H_(partial D^q)(Z). This is a native equifibration.

At native input dimension n, the relative mapping map

\[
 H_n(Y)\longrightarrow
 H_n(H_{\partial D^q}(Z))
 \times_{H_{\partial D^n}(H_{\partial D^q}(Z))}
 H_{\partial D^n}(Y)
 \tag{4.1}
\]

is an equifibration by the theorem in `r6-relative-grid-fibration.md`. The proper-q package and the previously fixed proper-n package agree on their intersection. Therefore their actual fields form a complete flat package in the pullback target of (4.1). A complete flat package itself witnesses its marked fields' invertibility; no assertion that arbitrary pullbacks create invertibility is being used.

The actual-package lifting theorem for an equifibration lifts that target package with the existing forward grid eta_x fixed. Thus nu_x and its cancellation fields retain both families of faces simultaneously. Concatenation and R(F) commute with the q-face restrictions because those maps are strict native maps. Formula (3.3) consequently remains a literal equality relative to all the prescribed proper-q records.

#### 5. Finite Reedy factorization of a parameter-boundary map

Let p:A -> B be a native equifibration. Assume, as proved in `r6-relative-grid-fibration.md`, that every relative matching map

\[
 M_d(p):H_d(A)\longrightarrow
 H_d(B)\times_{H_{\partial D^d}(B)}H_{\partial D^d}(A)
 \tag{5.1}
\]

is an equifibration. For d=0 the boundary is empty, and this says H_0(p)=p is an equifibration.

Let K be any finite face-closed globular subcomplex of a globe. Enumerate its globe cells b_1,...,b_N in nondecreasing dimension, so every proper face of b_i is among b_1,...,b_(i-1). Put K_i={b_1,...,b_i}, with all those faces, and K_0 empty. Define H_(K_i)(A) by the finite pullbacks of the corresponding H_d(A) along their already assigned proper globe faces. This is a strict native algebra; no preservation claim about arbitrary limits of fibrations is needed.

For the fixed final K set

\[
 Z_i=H_{K_i}(A)\times_{H_{K_i}(B)}H_K(B).
 \tag{5.2}
\]

Then Z_0=H_K(B) and Z_N is canonically H_K(A). At step i, let d=dim(b_i). A point of Z_(i-1) has an actual B-grid on the entire K and an actual A-grid on all earlier cells, with literal agreement after p. Restricting these records to b_i and its boundary gives a strict map

\[
 Z_{i-1}\longrightarrow
 H_d(B)\times_{H_{\partial D^d}(B)}H_{\partial D^d}(A).
 \tag{5.3}
\]

Adjoining the A-grid on b_i identifies Z_i with the pullback of (5.1) along (5.3). Hence Z_i -> Z_(i-1) is an equifibration. Equifibrations are closed under pullback and finite composition, so

\[
 H_K(p):H_K(A)\longrightarrow H_K(B)
 \tag{5.4}
\]

is an equifibration. This is the required finite Reedy induction.

Take K=partial D^q. It proves H_(partial D^q)(p) is an equifibration. Finally factor H_q(p) as

\[
 H_q(A)
 \xrightarrow{M_q(p)}
 H_q(B)\times_{H_{\partial D^q}(B)}H_{\partial D^q}(A)
 \longrightarrow H_q(B).
 \tag{5.5}
\]

The second arrow is the pullback of H_(partial D^q)(p). Both arrows are equifibrations, so H_q(p) is an equifibration. The proof neither invokes arbitrary-limit closure nor presumes that an arbitrary pair of invertible projections is invertible in a pullback.

---

## Appendix A09

**Source note:** `r6-native-tensor-computads-and-flattening.md`.

### Native tensoring of computads and full-cylinder flattening

#### Scope

Assume the R6 ordinary-CaTT strong-Steiner prescribed-boundary fullness premise and the fixed native tensor mapping algebras H_q(A). This note extends their finite-template interface from globular pasting arities to finite native computads. It then turns a full n-cylinder in R(H_q(A)) into a diagram of full cylinders indexed by the native tensor template P[n,q]. This is an auxiliary native construction. It does not assert a nonnative L-head action or arbitrary L fullness.

Write P[n,q] for the fixed weak presentation of D^n tensor D^q. Its first-factor face inclusions and second-factor face inclusions are literal maps of declarations. Its strict native head maps have strict image equal to the corresponding strict head map tensored with D^q.

#### 1. Tensoring a finite native computad

Let Gamma be a finite native CaTT computad, with its actual weak attaching terms. We construct a finite native computad T_q(Gamma), together with a strict native unit map

\[
 u_\Gamma:W(\Gamma)\longrightarrow H_q(W(T_q\Gamma)).
 \tag{1.1}
\]

Start with the empty computad. Suppose Gamma' extends Gamma by an n-generator a with actual globular attaching terms in W(Gamma). Evaluate those terms under (1.1). Since H_q is a native algebra, this gives a strict map

\[
 W(P[\partial D^n,q])\longrightarrow W(T_q\Gamma).
 \tag{1.2}
\]

Define W(T_q Gamma') by adjoining P[n,q] along (1.2). Concretely, adjoin just the variables a tensor b indexed by the basis cells b of D^q, in nondecreasing dimension of b. Their proper second-factor faces were adjoined earlier in this block. Their proper first-factor faces are the terms fixed by (1.2). These data assign each variable a literal native weak type, so the pushout is a finite free computad extension. Its canonical complete P[n,q]-grid is the value u_(Gamma')(a). This extends (1.1) to Gamma'.

The elementary universal property is

\[
 \operatorname{Hom}_W(W(T_q\Gamma),A)
 \cong
 \operatorname{Hom}_W(W(\Gamma),H_q(A)).
 \tag{1.3}
\]

Indeed, at the step adjoining a, a map on the left extends exactly by a P[n,q]-grid having the prescribed first-factor boundary; that is precisely the choice of the n-cell assigned to a on the right. Induction over the declarations proves (1.3). It also proves functoriality for strict maps between free native computad algebras: evaluate the actual attaching terms and use the same universal property. No assertion that a raw L multitensor preserves pushouts is involved.

##### Strict strong-Steiner image

Suppose Gamma presents nu K, where K is a finite strong-Steiner complex with basis the declared variables of Gamma. Then T_q(Gamma) presents

\[
 \nu(K\otimes D^q),
 \tag{1.4}
\]

with basis its variables a tensor b.

To verify the actual attaching maps, use induction over the same declarations. On a generator a, the strict unit map in (1.1) is the tensor of the strict globe map of a with D^q. On a native head application it has this property because the defining H_q head map was chosen with exactly that strict tensor image. Literal substitution preserves the property. Hence the two first-factor boundary maps in (1.2) are exactly the strict attaching maps of a tensored with D^q. The proper second-factor maps are the fixed globe-face tensor maps. They determine all rows of the standard tensor atom. Thus every variable a tensor b has the full strict atom boundary of K tensor D^q, not merely its highest chain boundary. Since the strong-Steiner category is freely generated by its atoms, this identifies the presented free strict category with (1.4).

The weak attaching terms in T_q(Gamma) are retained as constructed. This is precisely the situation covered by R6 native SSC, even when Gamma was not a globular pasting context.

#### 2. Cylindering a finite native computad

The same declaration induction constructs C(Gamma), representing maps from W(Gamma) to the native directed-cylinder algebra O(A):

\[
 \operatorname{Hom}_W(W(C\Gamma),A)
 \cong
 \operatorname{Hom}_W(W(\Gamma),O(A)).
 \tag{2.1}
\]

For each generator a, adjoin its two endpoint copies and its time-prism variable. Its actual attaching type is obtained by evaluating the already assigned lower-cylinder records on the actual native attaching terms of a. Native O(A)-head evaluation makes these literal parallel faces. The resulting context has no equations identifying head labels.

If Gamma presents nu K with the stipulated basis, then C(Gamma) presents nu(I tensor K), with its endpoint and time-prism variables as the tensor basis. The proof is the same as for (1.4), using the prescribed strict prism image of each native O-head map. On a map satisfying invertibility of every time-prism field, (2.1) takes values in R(A).

Both constructions retain the literal maps of their complete endpoint or face subcontexts. In particular T_q(D^n)=P[n,q].

#### 3. Two presentations of the same three-factor prism

Consider the two finite native computads

\[
 U_{n,q}=T_q(C(D^n)),
 \qquad
 V_{n,q}=C(P[n,q]).
 \tag{3.1}
\]

By Sections 1 and 2, both present

\[
 \nu(I\otimes D^n\otimes D^q)
 \tag{3.2}
\]

with the same indexed basis. Their actual weak attaching terms can differ. The endpoint copies in both are literally P[n,q]. Their proper n- and q-face presentations were fixed already. Do not identify U and V merely because their strict categories agree.

Choose native maps

\[
 b_{n,q}:W(V_{n,q})\longrightarrow W(U_{n,q})
 \tag{3.3}
\]

as follows. They are the identity on the two endpoint P[n,q] copies. Their proper n- and q-face restrictions are the maps already chosen in lower total degree. For each remaining time-prism variable, the images of its lower faces are already assigned and have the required common weak boundary. Their strict values are the full boundary of its designated atom in (3.2). SSC in U_(r,s), on that atom's own I tensor D^r tensor D^s closure, supplies a native term of exactly that written type and with exactly that atom image. Substitute this fixed term into U_(n,q).

Choosing each field on its own two-globe closure makes all proper n- and q-face restrictions literal. It also makes the invertibility check precise. On the closure I tensor D^r tensor D^s, the output prism has dimension r+s+1; its only variables in that dimension are time-prism variables. If those variables are evaluated invertibly, the native invertibility closure theorem makes its value invertible. No endpoint variable of that dimension can supply a noninvertible top factor, because every endpoint variable has dimension at most r+s.

Thus (3.3) fixes the endpoint grids, retains every previously chosen proper-face map, has strict image the identity of (3.2), and preserves reversible time-prism assignments. It is a specified native comparison between the weak presentations, not a definitional equality between them.

#### 4. Flattening a full cylinder of grids

A full n-cylinder in R(H_q(A)) is a native directed-cylinder diagram

\[
 W(C(D^n))\longrightarrow H_q(A)
\]

whose time-prism H_q(A)-cells are invertible. By (1.3) it is an actual native map

\[
 z:W(U_{n,q})\longrightarrow A.
 \tag{4.1}
\]

Its values on every time-prism variable of U_(n,q) are invertible: a time-prism generator of C(D^n) is a positive-dimensional invertible H_q(A)-cell, and the grid component criterion gives invertibility of its entire q-row. Thus z is a reversible time-prism assignment in the sense of Section 3.

Precomposing (4.1) with (3.3) gives

\[
 W(C(P[n,q]))\longrightarrow A.
\]

This defines, by (2.1), a strict native map

\[
 W(P[n,q])\longrightarrow R(A).
 \tag{4.2}
\]

Its two endpoint native maps are exactly the two original P[n,q]-grids: b_(n,q) fixed their entire endpoint copies. Its restriction to every proper n- or q-face is exactly the previously chosen flattening. In particular its value on the top tensor generator is a full reversible (n+q)-cylinder at the actual fixed weak tensor-atom boundary. It is not merely a cell having the desired top chain or desired endpoint strict images.

This is the required typed interface for transporting a local native cylinder through a fixed tensor parameter. Applying it successively to several fixed factors retains all proper factor faces by the same construction.

#### 5. Comparisons for concatenations and successive flattenings

For a finite string of cylinders, replace I by J_r throughout Sections 2–4. The two presentations are then finite native computads for J_r tensor D^n tensor D^q. Native SSC constructs the relative comparison between flattening the native concatenation and concatenating the flattened diagrams, using the chosen time-concatenation strict map I -> J_r and retaining all proper tensor faces. The resulting full comparisons are invertible: the comparison fields have strict identity image and, on their own generic closures, lie one dimension above the designated prism variables. Native cylinder retyping retains the actual endpoint-identity records when the initially pasted boundaries require adjustment.

For successive flattenings through several parameter globes, all orders have the same strict image on I tensor D^n tensor D^(q1) tensor ... tensor D^(qk). Choose one order. At each comparison stage the finite tensor of strong-Steiner complexes is again strong Steiner, and the two complete weak presentations retain the same endpoint maps and the prescribed proper-face comparison maps. The declaration induction in Section 3 and native SSC give the comparison with those literal faces. Iterating in coherence dimension gives the higher native comparison records.

This paragraph concerns the specified finite native presentations. It does not turn an arbitrary raw L hom into such a presentation. A full R6 proof must still explain how its native basis maps and the raw L-head extension are assembled.

---

## Appendix A10

**Source note:** `r6-structural-record-transport.md`.

### Structural comparison transport by gauge and anchored lifting

#### Scope

This note proves two closure lemmas for the native tensor transport
construction. It works with the native ordinary-CaTT algebra structure,
the full reversible-cylinder records, and the fixed weak tensor
presentations from `r6-native-grid-transport.md`. It does not identify
two raw L terms that have the same strict image.

The first lemma supplies transport for the **actual chosen** native-head
compatibility record of the primitive Gray grid. The second supplies
transport for comparison records constructed by a trivial-fibration
lift. Neither lemma asserts that a fibre of the pair endpoint
equifibration is contractible.

Write R for the native reversible-cylinder functor. Time concatenation
and time reversal are the full-record operations constructed in
`r6-cylinder-reversal-and-reedy.md`. Time reversal uses the actual
separate inverse packages; it does not invert an n-cell of R(A) in
the native n-direction.

#### 1. The fixed native-head comparison is natural for transported G

Let X be a free native computad algebra, Y a native weak category, and
G:X->Y the globular grid map under consideration. Suppose the native
transport construction has supplied a strict native map F:X->Y,
a globular family of full reversible cylinders

\[
  \eta_x:F(x)\rightsquigarrow G(x),
\]

and the complete retained records

\[
 k_{H,\sigma}:
 R_H(\eta_\sigma);\delta_H[\sigma]
 \rightsquigarrow \eta_{H[\sigma]}.
 \tag{1.1}
\]

Here H is a native head, sigma its actual argument tuple, and delta_H
is the fixed generic native-head compatibility cylinder. A comparison
in (1.1) is a cylinder between full cylinders, with its prescribed
endpoint identity cylinders and lower comparison records.

Choose a globular family of time reversals nu_x of eta_x, retaining
both actual inverse candidates and their actual cancellation data.
The transported action is

\[
 T(\gamma)=\nu_{d_0\gamma};R(F)(\gamma);\eta_{d_1\gamma}.
 \tag{1.2}
\]

Let gamma be a Theta-shaped compatible tuple of actual reversible
cylinders in X, for the original native pasting arity Theta of H.
Put sigma_0=d0(gamma) and sigma_1=d1(gamma). There is a full reversible
comparison

\[
 R_H(T\gamma);\delta_H[\sigma_1]
 \rightsquigarrow
 \delta_H[\sigma_0];T(R_H\gamma),
 \tag{1.3}
\]

retaining the already selected proper-variable, proper-parameter, and
endpoint identity fields. Thus the *selected* delta_H is natural for
the transported G action. It need not be replaced by a fresh raw
comparison term with the same endpoints.

##### Proof

First solve (1.1) for its delta factor using time reversal, the actual
cancellations, and native fusion. This gives the full-record gauge
comparison

\[
 \delta_H[\sigma]
 \rightsquigarrow
 \operatorname{rev}(R_H\eta_\sigma);\eta_{H[\sigma]}.
 \tag{1.4}
\]

All its lower fields are obtained by the same pasting of the retained
lower fields of (1.1). The record retyping theorem retains those lower
fields and the specified endpoint identity fields literally. There is
no assertion that the two sides of (1.4) are definitionally equal.

Expand the left side of (1.3) using (1.2). Native head-distribution over
time concatenation, its compatibility with the selected time reversals,
and then (1.1) at sigma_1 compare it to

\[
 \operatorname{rev}(R_H\eta_{\sigma_0});
 R_H(R(F)\gamma);
 \eta_{H[\sigma_1]}.
 \tag{1.5}
\]

Strictness of F gives the literal equality

\[
 R_H(R(F)\gamma)=R(F)(R_H\gamma).
 \tag{1.6}
\]

Expand the right side of (1.3), and apply (1.4) at sigma_0. The result is
compared by native association to

\[
 \operatorname{rev}(R_H\eta_{\sigma_0});
 \eta_{H[\sigma_0]};\nu_{H[\sigma_0]};
 R(F)(R_H\gamma);
 \eta_{H[\sigma_1]}.
\]

Use the actual right cancellation for
eta_(H[sigma_0]);nu_(H[sigma_0]). This gives (1.5), with (1.6).
Reverse one of the displayed comparison pastes to obtain (1.3).
Every step is a native cylinder paste, a retained k record, or an actual
inverse-package field. The full-record fusion and relative retyping
theorems therefore retain the required lower fields. This proves the
claim.

For time-composition of input cylinders, expand (1.3) by this same
formula. Both composite comparisons reduce to the native fusion and
the actual time-reversal cancellation records on the same eta family.
The native higher fusion and relative package comparison theorems
supply their higher comparisons with the retained lower records.
This establishes the coherence of the naturality family generated by
(1.3). It does not assert coherence for independently specified raw
higher records which were not part of the retained system. Those are
covered only when they satisfy the anchored hypothesis below.

#### 2. Relative cylinders over a globular trivial fibration

Let q:C->B be a strict native **globular trivial fibration**. Then

\[
 r_q:R(C)\longrightarrow
 (C\times C)\times_{B\times B}R(B)
 \tag{2.1}
\]

is a globular trivial fibration.

In particular, (2.1) lifts a prescribed downstairs reversible cylinder
between the images of **both specified upstairs endpoints**, retaining
its entire already assigned lower cylinder boundary.

##### Proof

Consider a dimension-n globular boundary lifting problem for (2.1).
It specifies two actual n-cells u_0,u_1 of C, a full reversible
n-cylinder beta between q(u_0) and q(u_1) in B, and the two proper
(n-1)-cylinders in C whose images are the corresponding proper fields
of beta. These fields have the required literal common boundary by
the given lifting problem.

The sole missing principal field in C has the native padded type

\[
 P(u_0)\longrightarrow Q(u_1),
 \tag{2.2}
\]

where P and Q are formed from those actual assigned lower cylinders.
Strictness of q sends (2.2) literally to the type of the principal
field beta_top. Apply the dimension-(n+1) globular-boundary lifting
property of q, with both endpoints of (2.2) prescribed, to beta_top.
The resulting principal field has exactly (2.2), has image beta_top,
and is invertible because q reflects invertibility. Together with the
already assigned proper fields this is the desired reversible
n-cylinder. The case n=0 is the same argument with P and Q empty:
lift the prescribed invertible one-cell between the two fixed
zero-cells. Thus (2.1) has all globular-boundary lifts.

This proof uses that q is trivial, not only an equifibration. For a
general equifibration the endpoint-pair map need not have this stronger
lifting property.

#### 3. Closure under complete anchored lift records

Suppose a structural construction selects a cell u of C as a lift
through a fixed strict native globular trivial fibration q:C->B.
Its complete record specifies:

1. its actual lower globular boundary in C;
2. its actual base value b in B, with q(u)=b literally;
3. the comparisons and higher records already retained for those data.

Assume transport has already been constructed for the base values b
and their retained records, together with transport for the proper
boundary data in C, and that the resulting downstairs data satisfy
the literal compatibility conditions. Then transport of the selected
actual lift records u exists, retaining both endpoint choices and
every prescribed proper field. It is coherent for every prescribed
finite higher diagram whose downstairs diagram has already been
specified coherently.

##### Proof

For an input cylinder, its two endpoint evaluations give the two
actual records u_0,u_1. Their base values are b_0,b_1. The previously
constructed base transport and boundary transport are exactly the
data of a lifting problem for (2.1). Its lift gives the required
transport between u_0 and u_1.

For a higher comparison, use the same argument with its already
assigned full lower cylinder boundary and its actual specified base
comparison. Apply (2.1) again, or its iterated reversible-cylinder
version. The latter is obtained by repeating Section 2; it is not an
assumption about arbitrary limits of fibrations. Continue in the
coherence dimension. Every individual requested field uses a finite
number of globular-boundary lifts.

Consequently the class of controlled structural data is closed under
native operations, full-record time pasting and inverse packages, and
these complete anchored lift constructors. The recursion order is the
construction order of a record: its base candidate is already
controlled before its lift record is adjoined. Increasing a coherence
dimension uses Section 2 with its prescribed base coherence, rather
than an induction hypothesis about the dimension of a raw L head.

The principal instance needed for native tensor transport is

\[
 q_p=(d_0,Rp):R(C)\longrightarrow C\times_{D,d_0}R(D),
\]

which is a globular trivial fibration when p:C->D is a native
equifibration. The retyping cell must be retained as the complete
q_p-lift record. Keeping only its new target would lose the anchor
that makes Section 2 applicable.

#### 4. What this closes, and the remaining application

The actual delta_H records from the native tensor construction have
the gauge action of Section 1. Native fusion records have their
generic SSC action, and all the retyping/substitution records built
as complete q_p lifts are controlled by Section 3 once their base
candidate is controlled. Thus the same-span structural comparison
terms introduced when expanding G of a native composite do not need
to be processed again as unrelated raw L heads.

For the full R6 theorem one must still exhibit a standard tensor
presentation whose constructors all fall under these clauses, and
prove its multi-input and arity-substitution compatibility. In
particular, simultaneous transport in both tensor inputs must give
the actual prescribed mixed comparison, and a normalizer for every
raw head must have the already translated weak boundary. These
statements are not inferred from (2.1) without their downstairs
coherent data. Section 3 explicitly requires that data.

---

## Appendix A11

**Source note:** `r6-rectification-comparison-and-genericity.md`.

### Comparing native rectifications and retaining substitution data

#### 0. Scope

This note proves a relative comparison theorem for the native transport
construction in `r6-native-grid-transport.md`. It concerns ordinary CaTT
algebras, denoted by W, and free W-computad algebras. It does not assert
that every raw L operation already belongs to a controlled tensor
calculus. In particular the theorem below is a tool for that remaining
step, rather than a proof of R6 Q1 by itself.

We assume the native constructions already derived from the R6 SSC
premise:

* the reversible-cylinder functor R, with strict native endpoint maps;
* the equifibration `(d0,d1):R(C) -> C x C`;
* for every native equifibration p:C->D, the globular trivial fibrations
  `q_p=(d0,Rp)` and its target-endpoint counterpart;
* the relative endpoint equifibration

  \[
  r_p:R(C)\longrightarrow(C\times C)\times_{D\times D}R(D);
  \tag{0.1}
  \]

* native cylinder fusion, time reversal with actual separate inverse
  packages, and the full-record prism flattenings;
* the two-phase native transport construction, including its retained
  retyping and native-substitution comparison records.

The distinction between globular faces and time endpoints is maintained
throughout. An n-cell of R(C) is a full n-cylinder in C. Its time
reversal is not its inverse as an n-cell of R(C).

#### 1. A relative endpoint map over a trivial fibration is trivial

**Lemma 1.** If p:C->D is a native globular trivial fibration, then
the map (0.1) is a native globular trivial fibration.

**Proof.** It is an equifibration by the native relative endpoint
theorem. Write

\[
E_p=(C\times C)\times_{D\times D}R(D).
\]

The projection `E_p -> R(D)` is a pullback of `p x p`, hence a
globular trivial fibration. Native globular trivial fibrations are
closed under products and pullbacks because their lifting problems
are globular-boundary lifting problems.

The equation

\[
d_0R(p)=p\,d_0
\]

and the fact that both endpoint maps d0 are globular trivial
fibrations imply, by two-out-of-three, that R(p) is a native weak
equivalence. The factorization

\[
R(C)\xrightarrow{r_p}E_p\longrightarrow R(D)
\]

therefore makes r_p a weak equivalence. An equifibration that is a
weak equivalence is a globular trivial fibration. This proves the
lemma. ∎

The lemma is stronger than unrestricted endpoint lifting for a general
equifibration. If a constructor is retained as an **entire lift record**
of a globular trivial fibration p, a cylinder between two specified
actual record values can be lifted from its specified p-image while
retaining both record endpoints and every prescribed proper face.
Iterating Lemma 1 retains higher such comparisons. It does not assert
contractibility of the fixed-endpoint fibres of an arbitrary
equifibration.

#### 2. Relative native strictification of a comparison family

We use a relative form of the native two-phase construction. Let X be
a free native computad algebra. Let p:C->D be an equifibration and
b:X->D a strict native map. Suppose a:X->C is a globular map with
pa=b. Assume the following data have been retained:

1. For each native head H and actual input tuple sigma, a full
   reversible comparison from `R_H(a_sigma)` to `a_(H[sigma])`.
2. The native-substitution and native-pasting comparison records for
   these comparisons, at every finite coherence degree.
3. Their p-images are the specified native identity, unitor and fusion
   records on b. These base records have their prescribed literal
   lower fields.

**Lemma 2.** These data admit a strict native map A:X->C with
`pA=b` literally, together with a globular family of reversible
comparisons

\[
\xi_t:A(t)\rightsquigarrow a(t),
\tag{2.1}
\]

retaining the given base identity records and the native substitution
comparisons. The construction can retain additional compatible data
through a further equifibration.

##### Construction on declared native generators

Proceed in native input dimension. For a declared n-generator x, the
actual attaching terms have smaller dimension. The strict values A on
those terms, and their comparison records (2.1), are already fixed.
The proposed target is the actual a(x); its p-image is the fixed b(x).
Use the target version of q_p, with the actual identity cylinder on
b(x) and the previously fixed lower comparison records. It selects
the source A(x) and the full record xi_x, without changing a(x), b(x),
or any lower comparison. In particular `pA(x)=b(x)` literally.

The free-computad universal property extends these generator values
to a strict native map on the n-skeleton. It also makes `pA=b` a
literal equality there, because b is strict and equality holds on
the declared generators.

##### Construction on native composites

For t=H[sigma], A(t) is already the strict native evaluation of the
chosen generator values. Form the candidate record

\[
\widetilde\xi_t
 = R_H(\boldsymbol\xi_\sigma)\ ;\ a_H[\sigma],
\tag{2.2}
\]

where a_H is the comparison in item 1. Its endpoints are A(t) and
a(t). Its lower records may be the pasting expressions for those
faces rather than their previously retained values. Their comparisons
are supplied by the lower-dimensional substitution records.

The p-image of (2.2) can likewise be a native evaluation or a paste of
identity cylinders instead of the selected identity cylinder on b(t).
The native unit and fusion records in item 3 compare these actual
base expressions. Apply the relative full-record retyping theorem to
the equifibration r_p in (0.1). Its q-map is a globular trivial
fibration. This fixes the two C-endpoints, the requested p-image, and
all prescribed lower comparison records simultaneously. Retain the
entire retyping record, not only its new principal value.

##### Substitution and higher records

The second phase at input dimension n constructs the substitution
comparison by structural induction on a native expression t in its
original arity. At t=H[tau], expand (2.2), apply the already constructed
comparisons for the proper expression trees tau, distribute native
evaluation over cylinder pasting, and apply the retained generic
comparison for the composite native expression. This is the same
two-phase recurrence as in `r6-native-grid-transport.md`; the additional
base record is the fixed strict map b and its native unit/fusion
coherences. No action of a nonnative comparison on an argument
comparison occurs.

Each further comparison of the retyping records is lifted through the
relevant q-map over its already specified native base comparison.
Lemma 1 allows comparisons of such lift records with both actual
record endpoints fixed. This retains all proper faces at every finite
coherence degree. The induction is on input dimension, then on the
finite native expression tree; higher record degree is handled by
globular-boundary lifting. This proves Lemma 2. ∎

#### 3. Comparing two rectifications of the same primitive grid map

Let G:X->Y be the actual primitive tensor grid map, with X free native.
Fix its generic native-head compatibility data delta, including the
chosen native-expression substitution records. Suppose two native
rectifications have been constructed:

\[
(F_0,\eta^0),\qquad(F_1,\eta^1),
\qquad
\eta^i_t:F_i(t)\rightsquigarrow G(t).
\tag{3.1}
\]

Each retains its full comparison

\[
k^i_{H,\sigma}:
R_H(\boldsymbol\eta^i_\sigma);\delta_H[\sigma]
\rightsquigarrow\eta^i_{H[\sigma]}.
\tag{3.2}
\]

Choose time reversals of the eta families, with actual separate inverse
packages and all proper faces fixed. Define the globular family

\[
a_t=\eta^0_t;\operatorname{rev}(\eta^1_t):
F_0(t)\rightsquigarrow F_1(t).
\tag{3.3}
\]

This is a globular map `a:X -> R(Y)` over the strict native map
`b=(F0,F1):X -> Y x Y`.

##### Its native-head comparison

Substitute the retained records (3.2) for the two eta values in (3.3).
Reverse the second time paste, keeping the actual packages. Native
fusion and the actual cancellation for the two adjacent delta factors
give the following sequence of full comparisons:

\[
\begin{aligned}
a_{H[\sigma]}
&\simeq
\bigl(R_H(\eta^0_\sigma);\delta_H[\sigma]\bigr)
;\operatorname{rev}\bigl(R_H(\eta^1_\sigma);\delta_H[\sigma]\bigr)\\
&\simeq
R_H(\eta^0_\sigma);\delta_H[\sigma];
\operatorname{rev}(\delta_H[\sigma]);
\operatorname{rev}(R_H(\eta^1_\sigma))\\
&\simeq
R_H(\eta^0_\sigma);
\operatorname{rev}(R_H(\eta^1_\sigma))\\
&\simeq R_H(\boldsymbol a_\sigma).
\end{aligned}
\tag{3.4}
\]

The endpoints under `(d0,d1):RY -> Y x Y` are the native identity
and fusion records for the strict maps F0,F1. Full-record retyping
retains those records exactly. The higher native-substitution records
for (3.4) are obtained from the two retained systems (3.2), native
fusion, and the same actual delta inverse packages. In this argument
the equality of the two generic delta systems is essential. Arbitrary
unrelated weak-head data would require an additional comparison.

Apply Lemma 2 with `C=RY`, `D=Y x Y`, and `p=(d0,d1)`. It gives a
**strict native map**

\[
A_{01}:X\longrightarrow R(Y),
\qquad d_0A_{01}=F_0,\quad d_1A_{01}=F_1,
\tag{3.5}
\]

and full retained comparisons

\[
\xi_t:A_{01}(t)\rightsquigarrow a_t.
\tag{3.6}
\]

Thus one does not have to treat an arbitrary pointwise family (3.3)
as if it were already a strict native map. The relative rectification
is the step that makes (3.5) valid while retaining the endpoints.

#### 4. Comparing the induced action on a specified cylinder

For a given full cylinder gamma in X, let its time endpoints be x,x'.
The two transported G-cylinders are

\[
T_i(\gamma)=
\operatorname{rev}(\eta^i_x);R(F_i)(\gamma);\eta^i_{x'}.
\tag{4.1}
\]

Strict native functoriality permits applying R to (3.5). The value
`R(A01)(gamma)` is a full square of cylinders. Its two time-direction
boundaries are `R(F0)(gamma)` and `R(F1)(gamma)`; its other two
boundaries are `A01(x)` and `A01(x')`. The standard native square-prism
flattening supplies the comparison

\[
R(F_0)(\gamma);A_{01}(x')
\rightsquigarrow
A_{01}(x);R(F_1)(\gamma),
\tag{4.2}
\]

with the retained lower cylinder records. This is the diagonal-pasting
comparison of the complete square; it is not a comparison inferred
only from equality of the four strict images. In a generic
presentation it is constructed over `I tensor I tensor D^n` by native
SSC. The relevant square values are invertible: the prism fields of
gamma are invertible, strict native A01 preserves their invertibility,
and the endpoint trivial fibration reflects it in R(Y).

Replace the two A01 boundaries in (4.2) by their actual comparison
records (3.6), then whisker with the time reversals in (4.1). The eta
factors cancel using their actual packages. The result is a full
reversible comparison

\[
T_0(\gamma)\rightsquigarrow T_1(\gamma)
\tag{4.3}
\]

with the literal endpoint cells G(x),G(x') and all previously selected
proper fields. The same construction is relative to proper tensor
parameter faces: use the relative endpoint/retyping maps throughout
Lemmas 1–2.

#### 5. Coherence of comparisons between several rectifications

The higher comparisons have a concrete native source. For a finite
family of rectifications, at one input degree n regard each eta_i(t)
as an invertible time-direction 1-cell of H_n(Y), with common target
G(t). Begin with a native context with a vertex g. Successively adjoin
fresh vertices f_i and marked arrows `e_i:f_i -> g`, with the full
separate flat inverse and cancellation packages. This is a sequence
of native twisted collars. By `r6-native-twisted-pair-neutrality.md`
its free completion is weakly equivalent to the one-vertex native
algebra. The native free algebra on one vertex maps by a globular
trivial fibration to the terminal algebra: this is native SSC for the
point complex. Every native algebra maps to the terminal algebra by
an equifibration, since the requested identity equivalence lifts by
the identity on the specified source cell. Two-out-of-three therefore
makes the completed star's terminal map a weak equivalence, and the
equifibration criterion makes it a globular trivial fibration.

It follows that every well-typed higher boundary of native expressions
in the e_i and their actual packages has a native filler. In particular
this gives units, the comparison of

\[
(e_i;\operatorname{rev}e_j);(e_j;\operatorname{rev}e_k)
\quad\text{with}\quad e_i;\operatorname{rev}e_k,
\tag{5.1}
\]

and all higher coherences among these comparisons. The universal
context is evaluated by sending e_i to the actual eta_i(t) and every
package field to its actual chosen value. No distinct inverse
candidates are identified.

The anchored values A_ij(t), with records xi_ij comparing them to the
gauge words (3.3), can also be retained. Here is the precise native-grid
reading of the full records. Choose `P[1,n]=C(D^n)`, as in
`r6-cylinder-reversal-and-reedy.md`. An n-cylinder is then a
time-direction 1-cell in H_n(Y). A full comparison between parallel
n-cylinders, whose two endpoint records are the selected identity
cylinders, is a square on `I tensor I tensor D^n`. Its two side
1-cells in H_n(Y) are the actual native identity terms. The native
square compression and unit-retyping on this finite strong-Steiner
presentation convert its principal square field to a 2-cell of H_n(Y)
between the two specified 1-cells. The conversion uses the actual
unitors to remove those side identity terms, so no definitional unit
law is assumed. It retains the complete endpoint grids and all proper
n-face fields. Higher full comparison records admit the corresponding
iterated prism reading. The inverse conversion is the same native
compression/retyping construction in the opposite direction, with
its fixed generic comparison records.

Thus xi_ij supplies precisely an actual invertible native 2-cell from
A_ij(t) to the gauge word, with the stated proper-face data. Introduce
each such value as
a fresh native cell with its exact boundary, together with its
invertible comparison to the already written gauge word. Each is
another twisted collar. Consequently every finite collection of the
anchored native comparison records admits its required higher native
coherences at prescribed boundaries. Equivalently, once a record is
retained as a q-lift, Lemma 1 transfers its already specified base
coherences while fixing both actual endpoint records.

Proper n-face values are retained by choosing the native generic
gauge expressions once and using the strict face maps of H_n(Y).
When a full-record flattening requires replacement of a lower record,
the relative version of Lemma 1 retains that value and its supplied
comparison. Thus the conclusion concerns the complete cylinder
records, not only their highest-dimensional entries.

This proves coherent comparison of any finite diagram of
rectifications of the same G and delta data. It does not prove that
arbitrary same-endpoint paths of Y admit comparisons: the gauge paths
and the added values are accompanied by the specified anchors above.

#### 6. Application to arbitrary L substitutions

Let an L substitution induce strict native maps

\[
f:X\to X',\qquad g:Y\to Y'
\]

between the relevant native hom and tensor-grid algebras. Suppose the
parameter globes are mapped with their complete face tuples. Since
G and delta were selected as literal generic L expressions,

\[
gG=G'f,
\qquad g\delta=\delta' f
\tag{6.1}
\]

as actual substituted records. The two pairs

\[
(gF,\;g\eta),
\qquad(F'f,\;\eta' f)
\tag{6.2}
\]

are therefore rectifications of the same map on the free native
source X, with the same delta data. Lemmas 2–3 compare them with
literal endpoint functors retained. Section 4 compares their actions
on every specified input cylinder. Section 5 supplies the comparisons
for compositions of substitutions and all higher compatibility
diagrams, by pulling the relevant finite family of rectifications to
the same source and target before applying the gauge construction.

This does **not** say that the choices F_X commute strictly with L
substitution. They need not. It supplies the full comparison records
needed to align an arity-local G-action with the action obtained by
substituting a previously fixed generic G-track. After this alignment,
the chosen generic track itself is substituted literally; it is not
reselected from its strict image.

The remaining full-R6 obligation is to construct an actual standard
calculus containing all normal forms and all required tensor
subdivision/association records, and to transfer the coherent action
to every raw L head with its previously fixed lower tracks. The present
note removes the independent-rectification ambiguity for the primitive
native G transport. It does not replace that standard-calculus
construction with a whole-arity lifting assertion.

#### References and dependence

The native weak-equivalence, equifibration, prescribed-boundary division,
and flat-package facts are Fujii–Hoshino–Maehara,
<https://arxiv.org/pdf/2406.13240> and
<https://arxiv.org/pdf/2511.09849>.

The extra native cylinder, tensor, and retyping constructions in this
note are derived under the R6 ordinary-CaTT strong-Steiner fullness
premise. Their complete local proofs are in the R6 notes cited above.
The full unary Q rectification theorem used in a separate proposed
outer-span induction has the additional one-directed-cut L FULL
dependency stated in Part X of the related R2 report; it is not used
in Lemmas 1–3 here.

---

## Appendix A12

**Source note:** `r6-left-grid-and-slab-audit.md`.

### Left tensor grids, native time transposition, and the slab interface

#### 0. Scope

Assume the ordinary-CaTT strong-Steiner prescribed-boundary fullness premise of R6. Write `W` for the ordinary CaTT theory. All weak tensor presentations, native head maps, inverse candidates, and cancellation fields below are actual selected terms. In particular, a reversal of a cylinder is a reversal of its time direction, not inversion of the cell that the cylinder defines in `R(A)`.

The right tensor-grid functors are

\[
 H_q(A)_n=\operatorname{Hom}_W(W(P[n,q]),A).
\]

Their construction, component criterion, exact relative matching fibrations, and full-record comparison machinery are in the R6 native notes. This note supplies the corresponding left tensor interface without treating the Gray tensor as symmetric. It also gives a fully typed way to move a reversible time direction past a fixed left parameter. The final section records exactly what this provides for an ordered strong-cylinder slab, and what still belongs to the whole-head argument.

#### 1. The left grid algebras

For the same actual weak presentations `P[p,n]`, define

\[
 L_p(A)_n=\operatorname{Hom}_W(W(P[p,n]),A).
 \tag{1.1}
\]

The globular direction now varies the second tensor factor. A face of the fixed first parameter gives a map `L_p(A) -> L_(p-1)(A)`.

For an ordinary CaTT head `c` over a pasting arity `Theta`, with native output dimension `n`, choose a native map

\[
 E_{p,c}:W(P[p,n])\longrightarrow W(P[p,\Theta]).
 \tag{1.2}
\]

Its second-factor faces are the evaluations of the actual source and target of `c`; its proper first-factor faces are the already selected maps for those parameter faces. Its strict interpretation is `1_(D^p) tensor |c|`.

The construction is the same induction on `p+n` used for the right grid algebras. All proper tensor variables have already been assigned. Their assignments make the last written attaching type literally parallel. SSC in the finite strong-Steiner context `P[p,Theta]` supplies the remaining entry with the full strict tensor-cell image. This defines every native head label, and ordinary substitution defines every native term. Consequently (1.1) is a W-algebra, proper parameter restrictions are strict W-maps, and postcomposition by a strict W-map is strict.

No compatibility between the independently chosen native head actions in the two varying directions is asserted as a definitional equality. They have the specified strict images, and their comparisons are native SSC constructions when needed.

#### 2. The parity calculation

For an augmented directed complex `K`, use the odd dual `K^dagger`, with unchanged basis and positive monoids and with

\[
 d_k^{\dagger}=(-1)^k d_k \qquad (k>0).
 \tag{2.1}
\]

On globular cells this reverses the odd-dimensional directions. Ordinary CaTT admits the same duality: dualize every declared type and coherence head, renaming the dual pasting context. Strict native equality and support are preserved, so both native head rules remain admitted. Dualizing twice is the identity after the fixed renaming. Actual left and right inverse data are dualized as separate fields; they are not equated.

There is a positive basis-preserving chain isomorphism

\[
 (K\otimes M)^{\dagger}\longrightarrow
 M^{\dagger}\otimes K^{\dagger},
 \qquad x\otimes y\longmapsto y\otimes x.
 \tag{2.2}
\]

For `|x|=a`, `|y|=b`, the coefficient of `y tensor dx` on both sides is `(-1)^(a+b)`, and the coefficient of `dy tensor x` is `(-1)^b`:

\[
\begin{aligned}
 \operatorname{swap}\,d^{\dagger}(x\otimes y)
 &=(-1)^{a+b}y\otimes dx+(-1)^bdy\otimes x,\\
 d(y\otimes x)
 &=(-1)^bdy\otimes x+(-1)^b(-1)^ay\otimes dx.
\end{aligned}
\]

Thus the swap is positive only after the displayed dualities. It is not a positive symmetry `K tensor M -> M tensor K` of the original Gray tensor.

For a globe, the dual is another globe with its proper even-dimensional face labels exchanged. These exchanges are retained in every face restriction. Duals of the globe, composable-globe, and tensor presentations used by the native grid proofs are again the indicated finite strong-Steiner presentations, by (2.2) and the corresponding dual pasting diagrams.

The right grid proofs are uniform in the actual compatible weak presentations and native head maps having the stipulated strict tensor images. Apply those proofs to the odd duals of the presentations and head maps in Section 1. After (2.2), and the stated relabelling of proper globe faces, they are right grid presentations with the varying second factor moved to the first position. Their conclusions therefore translate back to the left grid algebras.

In particular, for a positive-dimensional cell of `L_p(A)`, invertibility is equivalent to invertibility of every entry in its highest **second-factor** row. All the actual relative inverse-package and cancellation-package conclusions translate as well. Odd duality exchanges source and target versions of some lifting problems; both versions are available in the native relative grid theorem. It preserves globular trivial fibrations, and it preserves omega-equifibrations because their exact equivalence-lifting property is available with either endpoint prescribed.

This proves the left component and package theorems with the actual weak presentations retained. It does not identify a left grid with a right grid merely by swapping their two indices.

#### 3. Relative left matching fibrations and adjoints

For every native equifibration `f:A -> B`, the strict native map

\[
 M_p^L(f):L_p(A)\longrightarrow
 L_p(B)\times_{L_{\partial D^p}(B)}L_{\partial D^p}(A)
 \tag{3.1}
\]

is an equifibration. This is the dual of the exact relative matching theorem, including its correction from a retyped target top to the **original prescribed** target top. The statement retains every proper first-factor value and the entire target grid.

The finite Reedy argument in `r6-cylinder-reversal-and-reedy.md`, now in the first parameter, proves that `L_(partial D^p)(f)` and `L_p(f)` are equifibrations. The argument factors the boundary map into finitely many pullbacks of the matching maps (3.1); it does not assume arbitrary-limit closure of equifibrations. The same declaration-order argument as for `H_q` proves that `L_p` preserves native globular trivial fibrations.

Both `H_q` and `L_p` have left adjoints. Here is an explicit construction, avoiding an assumption about the raw L multitensor. On a free native computad, replace each generator attachment by its actual tensor-grid attachment. Thus the left adjoint `S_p` to `L_p` adjoins `P[p,n]` along `P[p,partial D^n]` when the input computad adjoins an `n`-generator. The attaching map is obtained by evaluating the actual old boundary terms in `L_p`. This gives

\[
 \operatorname{Hom}_W(S_pW(\Gamma),A)
 \cong\operatorname{Hom}_W(W(\Gamma),L_pA).
 \tag{3.2}
\]

The analogous right-parameter construction is `T_q` from `r6-native-tensor-computads-and-flattening.md`. Extend either construction to an arbitrary W-algebra using its canonical coequalizer presentation by free native algebras; (3.2) verifies the adjunction. Equivalently, the grid functors are accessible and limit preserving, since their underlying sorts are maps from the fixed finite native computads and their head actions are fixed terms.

In the native left semimodel structure derived from SSC, these are Quillen adjunctions. Indeed, a left adjoint preserves cofibrations exactly when its right adjoint preserves trivial fibrations, by adjunction of the lifting squares; the same argument with equifibrations proves preservation of trivial cofibrations with cofibrant source. Sections 1–3 verify precisely those preservation properties. This conclusion concerns the auxiliary native functors `S_p,T_q`. It does not identify them with the raw lifted Gray multitensor.

If `Gamma` presents `nu K` with basis its declared variables, the actual computads underlying `S_p W(Gamma)` and `T_q W(Gamma)` present respectively

\[
 \nu(D^p\otimes K),\qquad \nu(K\otimes D^q).
 \tag{3.3}
\]

The proof follows the generator attachment order. On each native head, the chosen grid map has the corresponding full strict tensor image; hence literal evaluation of an attaching term has its entire strict tensor tableau. This determines the attaching maps of each tensor atom, not just its highest chain.

#### 4. Native fullness on completed rectangular time grids

The adjoints in Section 3 give an additional useful statement. It provides the higher coherence fields for native time transposition over one fixed generic native presentation.

Let `B_(r,n)` be the free native completion of the ordinary stacked cylinder context `C_r(D^n)`: each time-prism variable is marked, and every marked variable is given its complete separate flat inverse package. The forward declaration types are the actual cylinder types; there are no equations. This is a possibly infinite free native computad, although every term uses finitely many declarations. Let

\[
 i:D^n_W\longrightarrow B_{r,n}
 \tag{4.1}
\]

be the inclusion of its first endpoint, where `D^n_W=W(D^n)`.

**Lemma 4.1.** The map (4.1) is a native trivial cofibration, and it has a strict native retraction `s:B_(r,n) -> D^n_W`.

**Proof.** Against a native equifibration `f:X -> Y`, the specified first endpoint in `X` and the first complete cylinder in `Y` give a map

\[
 D^n_W\longrightarrow X\times_{Y,d_0}R(Y).
\]

The globular trivial fibration `q_f` lifts this map. The resulting full cylinder in `X` retains the prescribed source and maps to the entire actual `Y` cylinder. Repeat for the successive time intervals, always using the target just constructed as the source of the next lift. Finally lift the actual prescribed separate inverse packages through the naturally marked equifibration `f`, in their dependency order, with the forward values already fixed. This constructs an exact diagonal in every lifting square against (4.1). Since (4.1) is a free native computad inclusion with cofibrant source, it is a trivial cofibration in the SSC-native left semimodel structure. Equivalently, use the retraction below and the elementary native retraction/lifting criterion.

For the retraction, send every time-vertex copy of the globe to its original copy. The prescribed weak type of each time prism then has the strict identity filler. Native SSC on the globe, retaining the previously selected proper faces, supplies its actual value. On the own globe closure of a `d`-variable this value has dimension `d+1`, hence is invertible. Choose actual separate inverse packages for these values and then recursively for all further marked package fields. The resulting strict native map fixes the first endpoint literally. ∎

Let `F` be any finite composite of auxiliary native functors `S_p` and `T_q`. Put

\[
 A_F=F(D^n_W),\qquad B_F=F(B_{r,n}).
\]

The finite native computad `A_F` presents `nu K_F`, where `K_F` is the tensor of the indicated parameter globes with `D^n`, in exactly their stated order. Thus native SSC makes

\[
 \pi_F:A_F\longrightarrow\nu K_F
\]

a globular trivial fibration. The functor `F` preserves the trivial cofibration `i`, by Section 3. Since `F(s)F(i)=1`, the map `F(s)` is a weak equivalence by two-out-of-three. Consequently

\[
 \Pi_F=\pi_FF(s):B_F\longrightarrow\nu K_F
 \tag{4.2}
\]

is a weak equivalence.

**Lemma 4.2.** The map (4.2) is a globular trivial fibration.

**Proof.** A finite positive-basis complex has no nonidentity coinductively invertible positive-dimensional cells in its `nu` category. To see this, start above its finite maximum degree, where all cells are identities, and descend in dimension. If all invertible `(d+1)`-cells are identities, the two cancellation witnesses for an invertible `d`-cell are strict identity cells. Its composite with a strict inverse therefore has zero top chain. Both top chains are nonnegative, so both are zero; a `d`-cell of `nu K_F` with zero top chain is an identity. This completes the descending induction.

Every strict native map into `nu K_F` is therefore an equifibration: an invertible target cell is an identity, and the identity on the given source lift is an exact lift of it. In particular (4.2) is an equifibration. It is already a weak equivalence, so it is a globular trivial fibration. ∎

This proves prescribed-boundary native fullness on the completed rectangular time presentation `B_F`, relative to the stated time-collapse map. It also gives actual separate inverse packages for each cell whose (4.2)-image is an identity: lift the opposite identity cell with the reversed written boundary, then lift the two cancellation identities, and repeat for the new fields. Every output is a finite native term.

The theorem retains the **whole** chosen package of each input cylinder. A map from `B_F` to a native algebra is obtained by adjunction from a cylinder in the iterated grid algebra, with its actual complete packages. It is not enough merely to assign the forward tensor-basis variables and omit those data.

The same construction is compatible with the proper parameter-globe and input-globe faces. The retraction is chosen on the own globe closures, and the tensor head maps have literal proper-face restrictions. When filling a comparison, keep those already assigned lower fields and use the globular lifting property of (4.2). It supplies exactly the remaining field. Thus every finite native diagram built from the selected time transpositions, native concatenations, and their actual package fields has all its required higher comparison fields once its collapsed strict boundary is the identity. This is a fullness theorem for the explicitly displayed native computads `B_F`; it is not a fullness theorem for an arbitrary raw L context.

**Finite strong-Steiner base variant.** The same result holds with `D^n_W` replaced by `W(Gamma)`, for any finite ordinary CaTT context `Gamma` satisfying the stated SSC hypothesis. Construct `C_r(Gamma)` by evaluating the actual attaching terms in the native cylinder algebra. Its completed first-endpoint inclusion has the same lifting proof: use the globular trivial fibration `q_f` against the free-computad cofibration `empty -> W(Gamma)`. To construct its strict retraction, use the globular trivial fibration `W(Gamma) -> nu K` to select the identity-collapse values with their actual prescribed boundaries and then their actual inverse packages. After applying `F`, the finite base strictifies to the indicated tensor of `K` with the parameter globes, and the proof of Lemma 4.2 is unchanged. In particular the base may itself be a finite tensor-basis native computad with composite attaching terms. It need not be a globular pasting context.

**Iterated completed-cylinder variant.** Suppose more generally that `A` is a free native computad algebra, possibly infinite, with a specified globular trivial fibration `Pi:A -> nu K` to a finite positive-basis strict category. Form the free native cylinder on its actual computad declarations, mark every time-prism variable, and adjoin complete separate flat packages. The first-endpoint inclusion again has the lifting proof of Lemma 4.1. Its strict retraction is obtained by lifting the strict identity-collapse values through `Pi`, retaining the actual previously assigned weak boundaries. The same lifting recursively supplies the inverse packages. Thus the retraction is weak, and its composite with `Pi` is a globular trivial fibration by the finite-gaunt-target argument of Lemma 4.2.

This construction can be iterated through any finite number of independent native time directions. It gives a single completed native cube presentation whose collapse to the original `nu K` is a globular trivial fibration. A finite expression uses only finitely many of its declarations. This is a whole product-collar presentation: no mixed upper generator is assigned separately to two competing one-direction collar pairs. Once a complete proper cube boundary has been assigned in this presentation with the required collapsed image, its next comparison is selected using the already proved fullness of the presentation, rather than by freely adjoining an unanchored cell with both endpoints old.

#### 5. Why left time transposition requires a separate argument

A full `n`-cylinder in `R(L_p(A))` evaluates the native presentation

\[
 D^p\otimes I\otimes D^n.
\]

A grid of full cylinders on `P[p,n]` instead evaluates

\[
 I\otimes D^p\otimes D^n.
\]

These are different oriented tensor presentations. The unsigned swap of the first two factors is not a directed chain map. In particular its degree-`p` time-prism term would require the sign `(-1)^p`. The native flattening for a fixed **right** parameter therefore cannot simply be reused for a fixed left parameter.

The following construction moves time by reversible-cell lifting. It retains the complete endpoints and proper faces, and so deals with this sign without replacing actual inverse data by equations.

#### 6. A prescribed identity grid

For each `p,n`, there is a fixed native map

\[
 J_{p,n}:W(P[p,n])\longrightarrow R(W(P[p,n]))
 \tag{5.1}
\]

whose two endpoint maps are both literally the identity, and whose proper tensor-face restrictions are the already selected maps of the same kind.

To construct it, process the tensor-basis variables by dimension. For a variable of dimension `d`, the cylinder fields on its actual boundary terms have already been assigned by native `R`-evaluation. They have strict identity images by the induction hypothesis and the specified strict prism image of each native `R` head. The proposed principal cylinder type is therefore a literally parallel type with the strict identity filler. Select that filler by SSC on the variable's own two-globe closure. This closure has dimension `d`, whereas the new principal value has dimension `d+1`; the new value is therefore invertible by the native coherence closure theorem. Use its actual inverse data when further package fields are required.

The free-computad property extends the generator assignments to (5.1). Choosing each assignment on its own two-globe closure makes all proper tensor-face restrictions literal. This is a strict identity-cylinder map on these specified finite strong-Steiner free algebras. It does not assert a strict identity-cylinder section on every native weak category.

For an actual grid `x:W(P[p,n]) -> A`, evaluation of (5.1) gives an `n`-cell

\[
 j(x)\in L_p(RA),\qquad
 L_p(d_0,d_1)(j(x))=(x,x).
 \tag{5.2}
\]

It is a full grid of selected identity cylinders, with exactly the prescribed tensor-face restrictions.

#### 7. Exact left time transposition

**Theorem.** Given an actual full reversible `n`-cylinder

\[
 \gamma:x\rightsquigarrow x'\quad\text{in }L_p(A),
\]

there is a strict native map

\[
 \operatorname{Flat}^L_{p,n}(\gamma):W(P[p,n])\longrightarrow R(A)
 \tag{6.1}
\]

whose endpoint maps are exactly `x,x'`. The construction retains the already assigned transpositions on all proper first-parameter and varying-globe faces. It also retains a full lift record, described below. All inverse and cancellation choices in the construction are actual package fields.

**Proof.** Put `d=(d0,d1):R(A) -> A x A` and

\[
 C=L_p(RA),\qquad
 D=L_p(A\times A)\times_{L_{\partial D^p}(A\times A)}
                  L_{\partial D^p}(RA),\qquad
 M=M_p^L(d):C\longrightarrow D.
 \tag{6.2}
\]

By (3.1), `M` is an equifibration. Therefore

\[
 q_M=(d_0,R M):R(C)\longrightarrow C\times_{D,d_0}R(D)
 \tag{6.3}
\]

is a globular trivial fibration.

Induct on `p+n`. The selected source lift is the actual `j(x)` of (5.2). In `R(L_p(A x A))`, prescribe the cylinder

\[
 (\operatorname{ic}_{L_p(A)}(x),\gamma):
 (x,x)\rightsquigarrow(x,x'),
 \tag{6.4}
\]

where `ic` is the fixed globular native identity-cylinder family. This is not an assumption that `ic` is a strict algebra map.

On every proper first-parameter face, the induction has already provided a whole lift record

\[
 \Lambda_{\partial p}:j(x)|_{\partial p}
       \rightsquigarrow
       \operatorname{Flat}^L_{\partial p,n}(\gamma|_{\partial p})
 \quad\text{in }L_{\partial D^p}(RA).
 \tag{6.5}
\]

Its image under `L_(partial D^p)(d)` is exactly the restriction of (6.4). Thus (6.4) and (6.5) prescribe a cylinder `psi` in the pullback `D` from `M j(x)` to

\[
 \bigl((x,x'),
       \operatorname{Flat}^L_{\partial p,n}(\gamma|_{\partial p})\bigr).
 \tag{6.6}
\]

Here the claim that this is a **reversible** pullback cylinder has a precise justification. The map `L_(partial D^p)(d)` is an equifibration by the finite Reedy theorem. In a pullback along an equifibration, a compatible pair of invertible cells is invertible: take the actual flat package on the other projection and lift it through the naturally marked equifibration with the existing forward cell fixed. This supplies compatible inverse and cancellation values in the pullback. Apply this argument to each prism field of (6.4)–(6.5). It does not assert componentwise invertibility for arbitrary pullbacks.

The pair `(j(x),psi)` is now an actual `n`-cell in the target of (6.3). Its proper varying-globe boundary is the already retained family of lower lift records. The globular trivial-fibration property supplies

\[
 \Lambda_{p,n}:j(x)\rightsquigarrow z\quad\text{in }C,
 \qquad R(M)(\Lambda_{p,n})=\psi,
 \tag{6.7}
\]

with that exact boundary. Taking its time target and using (6.6) gives

\[
 L_p(d_0,d_1)(z)=(x,x'),\qquad
 z|_{\partial p}=\operatorname{Flat}^L_{\partial p,n}(\gamma|_{\partial p}).
 \tag{6.8}
\]

An `n`-cell `z` of `L_p(RA)` is precisely the strict native map in (6.1). Its proper varying-globe faces are fixed by the boundary of (6.7). Thus both kinds of proper face and both complete endpoint grids are retained. The induction starts at `p=n=0`, where the same lifting problem has empty proper boundary. This proves the theorem. ∎

The construction keeps the entire record (6.7). Two choices with the same prescribed base record can therefore be compared through the relative endpoint map of the globular trivial fibration `q_M`. That relative endpoint map is itself a globular trivial fibration, by Lemma 1 of `r6-rectification-comparison-and-genericity.md`. This fixes both actual lift records and every requested proper comparison, rather than assuming that a fibre of `M` is contractible.

The procedure can be performed once in the free native syntax with the forward grid fields and their actual inverse packages. Every selected output uses finitely many prior fields. Subsequent evaluations are literal substitutions of these terms. Comparisons under a change of native rectification use the relative comparison theorem in that same note.

There is also a direct way to obtain the complete concatenation coherences without treating a bare fixed-endpoint fibre as contractible. Apply Section 4 with `F=S_p`. The universal `n`-cylinder in `L_p` is evaluated by a map from `S_p B_(1,n)`; a string of `r` such cylinders, with its actual packages, is evaluated by a map from `S_p B_(r,n)`. The two endpoint grid maps have the same image under (4.2). Construct their full native cylinder by lifting the strict identity with its already fixed proper fields. For a concatenation, both the directly selected transposition and the paste of the previously selected transpositions are actual native expressions over `S_p B_(r,n)`. Their collapsed strict images agree. The globular trivial fibration (4.2) fills their exact higher comparison type. The same argument applies to every further finite comparison diagram, in increasing comparison dimension. This selects time transposition and all of its native concatenation coherences generically, with all proper parameter faces retained.

The explicit lift (6.7) and this latter generic choice can be compared by retaining their full lift records or by applying (4.2) to their generic native expressions. One may fix either coherent system. No raw L associativity or subdivision term is inserted into this native argument.

#### 8. Consequence for a fixed prefix or suffix

Let `G[p,q]` be the actual atomic L heads whose weak boundaries are the fixed tensor-template boundaries. Fix a first-factor cell `a` of native dimension `p`. The tuple of actual `G[p,n](a,b)` values is a globular map

\[
 G_a:X\longrightarrow L_p(Z)
\]

from the second native hom to the target native hom-grid algebra. Generic native-head compatibility records are selected over the unmarked L arity `Sigma D^p wedge Sigma Theta`, by the same prescribed-boundary FULL induction as for the right-parameter map. Their proper first-parameter restrictions are retained. The native transport and rectification-comparison theorems therefore give a coherent action of this map on a **specified** reversible native input cylinder.

Apply Section 7 to the resulting cylinder in `L_p(Z)`. The result is a full native cylinder at the actual weak type of the left-whiskered tensor atom, with its complete endpoints and proper factor faces retained. The right-parameter case uses `H_q` and the flattening in `r6-native-tensor-computads-and-flattening.md`.

Iterating these two constructions transports a specified native cylinder through any fixed binary tensor expression whose other input cells are fixed. Each iteration retains the actual weak boundaries of its tensor template. A right suffix and a left prefix are handled by their respective constructions; no interchange of tensor factors is used.

#### 9. What the ordered strong-cylinder slabs now provide

For a globular variable `x_i` in one spatial factor, its strong track and its proper-face tracks give an actual native cylinder between the complete whiskered globes

\[
 G(x_i^-,h_i)\rightsquigarrow G(h_{i-1},x_i^+).
 \tag{8.1}
\]

Choose the native cylinder bracketing and the `P[d,0],P[0,d]` conventions to match the fixed whiskering heads. Any prescribed alternative weak convention must first be compared by its retained native retyping fields; it is not silently identified with this one.

Section 8 transports (8.1) through a fixed prefix and suffix, giving the corresponding **whole slab** of native cylinders. Its top field is at the written weak type, and its proper factor faces are the slabs already chosen for those faces. This resolves the time-position/parity problem in an ordered slab.

At a junction between spatial slabs, raw expressions such as

\[
 G(G(a,b),c),\qquad G(a,G(b,c)),\qquad G_3(a,b,c)
\]

are not definitionally equal. A single generic unmarked pasting arity supplies full native-grid comparisons between chosen rectified grid maps with these strict tensor images. These comparisons can be fixed on all proper parameter faces by prescribed-boundary FULL. Their endpoint evaluations can be used to rebracket a single slab paste.

For the complete HR theorem, however, the junction comparison records must belong to one coherent controlled calculus: their action under substitution and under subsequent native cylinders must be the action already retained for those records. Section 8 and the rectification-comparison theorem supply the primitive native transport used in that calculus. They do not, by themselves, identify every independently selected raw associativity/subdivision head with its controlled version. That identification is the standard-fragment/normalization step being developed separately.

In particular, this note proves the missing **native left-slot and time-transposition interface** and the exact local slab construction. It does not claim Q1 merely from the fact that the strict ordered-time chain complex collapses.

#### Dependencies

* R6 Section 3: native SSC with actual weak attaching terms.
* `r6-homwise-fullness-notes.md`: all native head labels on tensor grids.
* `r6-elementary-action-notes.md`: actual relative packages and component criterion.
* `r6-relative-grid-fibration.md`: exact relative matching and `q_p` lifting.
* `r6-cylinder-reversal-and-reedy.md`: proper-face inverse packages and finite Reedy factorization.
* `r6-native-tensor-computads-and-flattening.md`: actual computad tensor adjunction and right-parameter flattening.
* `r6-rectification-comparison-and-genericity.md`: comparisons with both actual lift records retained and substitution-compatible native rectification comparison.
* The native equivalence/division and package-lifting facts are those of Fujii–Hoshino–Maehara, <https://arxiv.org/pdf/2406.13240> and <https://arxiv.org/pdf/2511.09849>.

---

## Appendix A13

**Source note:** `r6-pasting-parameter-grid-action.md`.

### Native tensor grids with a fixed pasting parameter

#### 0. Statement

Assume native CaTT prescribed-boundary fullness on finite strong-Steiner
computads with their actual weak attaching terms. Let Psi be a finite
ordinary globular pasting context. Its declared generator faces are
variables; this hypothesis is used below. Write W for ordinary CaTT.

The native grid functors H_q of the R6 notes extend to a native algebra

\[
H_\Psi(A)_n
 =\operatorname{Hom}_W(W(P[n,\Psi]),A),
\tag{0.1}
\]

where P[n,Psi] is a fixed actual weak presentation of
`D^n tensor lambda(Psi)`. For every native term K of degree q over
Psi there is a globular parameter-evaluation map

\[
K^\otimes:H_\Psi(A)\longrightarrow H_q(A).
\tag{0.2}
\]

It has coherent action on full reversible native cylinders, retaining
the actual endpoint grids and every proper face. This does not require
H_Psi(A) to be a free native algebra. The action is built directly on
finite native prism presentations by SSC.

The result gives a precise interface for the second-slot subdivision
comparison of primitive L tensor heads. It does not assert native
strictness of (0.2), nor a raw L tensor pushout theorem.

#### 1. Construction by literal parameter faces

The finite globular set of declared variables of Psi is obtained by
adjoining its globes in increasing dimension along their declared
globular boundaries. For each parameter variable z of degree q, take
H_q(A). Impose agreement on the already assigned proper z-faces by the
literal parameter-face maps of H_q. The resulting finite pullback is
H_Psi(A).

Its n-cells are precisely compatible native maps from P[n,q] for all
declared parameter variables z. Glue their actual weak contexts along
the common parameter-face subcontexts. This produces P[n,Psi]. The
variables are pairs `a tensor z`, with a a globe variable of D^n and
z a variable of Psi. The strict hom category is

\[
\nu(D^n\otimes\lambda\Psi).
\tag{1.1}
\]

All proper globe-face and parameter-face maps are literal maps of
these declarations. Since the parameter faces in Psi are variables,
there is no extra native term equation imposed by this gluing.

Finite limits of native algebras are computed on the underlying
globular sets, so H_Psi(A) is a native algebra. Its head action is
exactly the compatible family of the H_q head actions. In particular
a native head c over an ordinary pasting arity Theta is interpreted by
a fixed map

\[
W(P[n,\Psi])\longrightarrow W(P[\Theta,\Psi])
\tag{1.2}
\]

with strict image `|c| tensor 1_(lambda Psi)`.

##### Relative matching maps

Let K be a face-closed subcontext of the finite globular set underlying
Psi. For an equifibration f:A->B, enumerate the remaining parameter
variables by increasing degree. Adjoining one q-variable is a pullback
of the relative H_q matching map

\[
H_q(A)\to
H_q(B)\times_{H_{\partial D^q}(B)}H_{\partial D^q}(A).
\]

The finite Reedy argument therefore proves that

\[
H_\Psi(A)\to H_\Psi(B)\times_{H_K(B)}H_K(A)
\tag{1.3}
\]

is an equifibration. The same declaration argument proves preservation
of globular trivial fibrations. No arbitrary-limit preservation of
equifibrations is asserted.

#### 2. Native parameter evaluation

For a primitive native head K over Psi, of output degree q, choose
native maps

\[
E_{n,K}:W(P[n,q])\longrightarrow W(P[n,\Psi])
\tag{2.1}
\]

with strict image `1_(D^n) tensor |K|`. The proper first-globe faces
are the E maps already selected in smaller first degree. The proper
second-globe faces are the native evaluations of the actual boundary
terms of K. Native SSC supplies each remaining tensor entry with its
actual written type and full strict tensor image. This is the left
grid head construction of `r6-left-grid-and-slab-audit.md`.

For a composite native term, define E by native substitution of these
primitive maps. Thus no independent representative of its strict
value is selected. Precomposition with (2.1) gives (0.2), and the
first-globe face equalities make (0.2) a globular map.

It need not be a strict native map. For a first-slot native head c,
the two resulting composites of (1.2) and (2.1) have the same full
strict map `|c| tensor |K|`. Native SSC on the actual finite presentation
P[Theta,Psi] gives their full comparison records, retaining the
previously selected lower comparisons. Higher compatibility records
are constructed in the same native context with their actual
boundaries fixed.

##### Support convention

Every primitive native head of degree s has arity dimension at most s.
Its actual boundary expressions consequently use only parameter
variables of degree at most s-1. A native term of degree s uses no
parameter variable of degree greater than s. All maps in (2.1) are
chosen with this degree support, and composite evaluations preserve it.

More precisely, for an r-dimensional first-factor face and an
s-dimensional native parameter term, the needed map is selected on
the subcomplex generated by that D^r face and the degree-at-most-s
parameter variables that enter the term and its faces. This is a
face-closed basis subcomplex of the strong-Steiner parameter complex.
It remains unital and strongly loop free, and its actual weak
presentation is the corresponding subcontext of P[r,Psi]. This
convention prevents an unused higher parameter variable from entering
a later invertibility argument.

#### 3. Direct action on a full reversible cylinder

The declaration construction of the native left adjoint T_Psi to
H_Psi is the same as for a globe parameter: an n-generator is replaced
by its P[n,Psi] tensor grid, with the old actual attaching terms
evaluated in H_Psi. On a finite strong-Steiner native computad Gamma
with strict complex K it presents

\[
\nu(K\otimes\lambda\Psi).
\tag{3.1}
\]

Therefore an n-cylinder gamma in H_Psi(A) is an actual native map
from the finite weak presentation

\[
U_{n,\Psi}=T_\Psi(C(D^n)),
\qquad |U_{n,\Psi}|=I\otimes D^n\otimes\lambda\Psi.
\tag{3.2}
\]

For a reversible gamma, every time-prism variable of this presentation
is evaluated invertibly. Indeed, a time-prism field of gamma is an
invertible positive-dimensional H_Psi(A)-cell. Its projections to H_s
are invertible, and the H_s component theorem makes all of their
parameter-row entries invertible.

The desired output n-cylinder in H_q(A) is represented by

\[
U_{n,q}=T_q(C(D^n)),
\qquad |U_{n,q}|=I\otimes D^n\otimes D^q.
\]

Choose a native map

\[
\widehat E_{n,K}:W(U_{n,q})\longrightarrow W(U_{n,\Psi})
\tag{3.3}
\]

as follows. Its two complete endpoint grid maps are the specified
E_(n,K). Its proper first-globe and output-globe faces are the maps
already chosen for those faces and for the actual boundary terms of
K. For each remaining time-prism variable, those choices determine
its full literal boundary. The desired strict image is the prism
of the full map

\[
1_I\otimes1_{D^n}\otimes|K|.
\tag{3.4}
\]

Native SSC in U_(n,Psi) supplies the entry with that exact boundary.
Select the entry on its own r,s support from Section 2. Its output
degree is r+s+1. The endpoint variables of this support have degree
at most r+s; only time-prism variables can have degree r+s+1. Their
values are invertible. Native invertible-pasting closure therefore
makes the selected entry invertible on a reversible assignment.

Precomposing the actual map (3.2) with (3.3) is the required full
reversible cylinder. Its endpoints are exactly K^tensor applied to
the two original complete grids. Its proper faces are exactly the
previously selected faces. This proves the action assertion without
using a freeness hypothesis on H_Psi(A).

#### 4. Coherent composition and native evaluation

For a string of cylinders, replace I by the subdivided interval J_r
in (3.2). The two prescriptions for applying K^tensor before or
after time concatenation have the same full strict map induced by
`I -> J_r` and (3.4). Native SSC on that finite prism presentation
gives the comparison with its actual retained lower records. The
comparison is invertible on its support: its principal value has
degree one above the supported prism variables. The same method
gives every further finite coherence.

For first-slot native evaluation, use the prism presentation
`I tensor lambda(Theta) tensor lambda(Psi)`. For a finite native
substitution tree in the parameter, use the original native parameter
arity and the actual composite E maps of Section 2. In both cases
the strict maps being compared are literal composites of tensor
maps. Native SSC therefore supplies the compatibility records,
including their prescribed proper fields. No raw L naturality is
used in these native constructions.

All of the output fields are fixed native terms in their finite
presentations. They commute literally with strict native evaluation.
This is the controlled parameter-evaluation structure needed below.

#### 5. The second-slot primitive L comparison as a first-slot family

Let sigma be a native Psi-shaped diagram in the second input hom of
L, and let x vary in its first input hom X. The actual primitive
G-values on each parameter variable and its faces form a globular
map

\[
G_\sigma:X\longrightarrow H_\Psi(Z).
\]

Its native-head comparison is assembled on the same parameter globes.
Reversibility of this assembled record is checked with actual packages,
not merely from its projections: enumerate the parameter variables by
dimension and extend the inverse and cancellation package through each
relative H_q matching equifibration, retaining the already selected
face packages. The resulting compatible package is a package in
H_Psi(Z). This supplies the full reversible comparison needed for
native transport on G_sigma.

There are two globular maps into H_q(Z):

\[
x\longmapsto G(x,K[\sigma]),
\qquad
x\longmapsto K^\otimes(G_\sigma(x)).
\tag{5.1}
\]

Their full strict tensor images agree. Their generic comparison
delta_K, at first degree p, is selected over the unmarked L pasting
arity

\[
\Sigma D^p\vee\Sigma\Psi.
\tag{5.2}
\]

The lower first-degree comparisons and the comparisons for the actual
boundary terms of K are fixed before its principal field. Unmarked
L FULL supplies the latter at its exact weak boundary. Repeating
this with those proper records retained gives a globular family of
full reversible comparisons between (5.1).

For a first-slot native head c over Theta, the compatibility of this
family with c is selected before substitution over

\[
\Sigma\Theta\vee\Sigma\Psi.
\tag{5.3}
\]

Every expression in that compatibility uses the already controlled
native evaluation maps E, the already selected primitive G-head
comparisons, and the actual generic delta_K records. Their complete
strict images agree. Once their lower records are fixed, unmarked
L FULL supplies the required next comparison. The same construction
selects all higher native-substitution records in this one original
pasting arity. Actual sigma is substituted only afterwards.

The comparison-family version of native relative rectification now
applies. For clarity, if F0,F1 rectify the two maps in (5.1), with
eta_i:F_i=>G_i, the pointwise family

\[
\eta_0;\delta_K;\operatorname{rev}(\eta_1)
\]

has native-head compatibility supplied by (5.3). Lemma 2 of
`r6-rectification-comparison-and-genericity.md` makes it a strict
native homotopy between F0,F1, with its full anchor records retained.
Its action on a specified native input cylinder follows by applying
R and flattening the resulting complete square. Changing the source
rectification or applying an L substitution is compared by the same
relative record theorem. Thus delta_K has controlled action in the
first variable, rather than being treated as an arbitrary same-span
raw head requiring a new parametricity assumption.

This resolves the cross-distribution interface for a fixed ordinary
pasting parameter Psi and native K. The construction does not claim
the same finite-limit description for a parameter computad with
composite attaching terms. Nor does it, by itself, give the complete
standard-fragment normalization or the action of every raw L head.

#### Dependencies

* R6 ordinary-CaTT SSC and unmarked-pasting L FULL, exactly as stated.
* Native H_q construction and component theorem in the R6 notes.
* Native matching, finite Reedy, and actual package lifting in the R6
  relative-grid notes.
* `r6-native-tensor-computads-and-flattening.md` for actual T_q/C
  presentations.
* `r6-left-grid-and-slab-audit.md` for E_(n,K), without swapping Gray
  factors.
* `r6-rectification-comparison-and-genericity.md` for comparison-family
  rectification and changes of actual rectification choices.

---

## Appendix A14

**Source note:** `r6-cubical-matching-fibrations.md`.

### Exact cubical matching maps for native reversible cylinders

#### 0. Hypotheses and notation

Work in ordinary CaTT weak omega-categories and strict native maps. Assume the native reversible-cylinder functor `R` derived under the R6 SSC premise, with natural strict endpoint maps

\[
 d_0,d_1:R(A)\longrightarrow A.
\]

For every native omega-equifibration `p:A -> B`, the relative endpoint map

\[
 r_p:R(A)\longrightarrow
 (A\times A)\times_{B\times B}R(B)
 \tag{0.1}
\]

is an equifibration. If `p` is a globular trivial fibration, then `r_p` is a globular trivial fibration; the proof is Lemma 1 of `r6-rectification-comparison-and-genericity.md`. Also retain the exact lifting of actual separate flat inverse packages through an equifibration, with the forward cell fixed.

Every `n`-cell of `R(A)` is the complete record of a reversible `n`-cylinder in `A`. Its time endpoints must be distinguished from its native globular source and target.

#### 1. Invertibility in a fibrational pullback

**Lemma 1.** Let `p:X -> Z` be a native equifibration and `f:Y -> Z` any strict native map. In

\[
 P=X\times_ZY,
\]

a positive-dimensional cell `(u,v)` is invertible if and only if `u` and `v` are invertible.

**Proof.** Necessity follows because the two pullback projections are strict native maps. For sufficiency, fix a full actual separate flat inverse package for `v` in `Y`. Its `f`-image is a package for the common forward value `p(u)=f(v)`. Exact package lifting through the naturally marked equifibration `p`, with forward cell `u` fixed, supplies a package for `u` whose image is exactly that package in `Z`. Pair the two packages field by field. Their actual inverse candidates and cancellation values agree after mapping to `Z`, so each pair is a cell of the pullback with its required literal boundary. The paired package witnesses invertibility of `(u,v)`. No two inverse candidates are identified. ∎

This proof uses the equifibration hypothesis. It is not a componentwise-invertibility assertion about arbitrary limits.

#### 2. The precise pullbacks preserved by R

**Lemma 2.** For the pullback in Lemma 1, the canonical map

\[
 R(X\times_ZY)\longrightarrow R(X)\times_{R(Z)}R(Y)
 \tag{2.1}
\]

is an isomorphism of native weak omega-categories. The functor `R` also preserves finite products and the terminal native algebra.

**Proof.** A pair of complete cylinder records in `X,Y` with equal image in `Z` determines, field by field, a unique cylinder record in the underlying globular pullback. The written incidence and type equations are exactly the pullback equations on those fields. Each principal reversible field is invertible in the pullback by Lemma 1. Thus this record is a cell of `R(P)`, in every native dimension. Conversely, every reversible cylinder in `P` projects to such a pair.

The native operations of `R` are fixed generic native terms. Evaluation of those terms commutes with the strict pullback projections, so the inverse bijections on complete records preserve every native head operation. They therefore give the native isomorphism (2.1). For a product, compatible actual inverse packages can be paired directly, with no matching restriction; the same proof applies. The terminal assertion is immediate from its unique records. ∎

The functor `R` preserves equifibrations. Indeed, factor `R(p)` as (0.1), followed by the projection to `R(B)`. The latter is a pullback of `p x p`, so both factors are equifibrations. If `p` is a globular trivial fibration, both factors are globular trivial fibrations instead. This uses only products and pullbacks of the stated lifting classes.

#### 3. Actual proper-face matching algebras

Write `R^k(A)` for the `k`-fold iterated reversible-cylinder algebra, with `R^0(A)=A`. Its `k` time directions have the natural strict face maps obtained by inserting `d_0` or `d_1` in one of the `k` positions. The cubical face equations are literal consequences of naturality of the endpoint maps.

Let `M_k(A)` be the native limit of all **proper time faces** of `R^k(A)`. For `k=0`, put `M_0(A)=1`, the terminal native algebra. Let

\[
 b_k(A):R^k(A)\longrightarrow M_k(A)
 \tag{3.1}
\]

be the full boundary map. In particular,

\[
 M_1(A)=A\times A,
 \qquad b_1(A)=(d_0,d_1).
\]

**Lemma 3.** For every `k >= 0`, the map `b_k(A)` is an equifibration. There is a canonical native isomorphism

\[
 M_{k+1}(A)\cong
 (R^k(A)\times R^k(A))
 \times_{M_k(A)\times M_k(A)}R(M_k(A)),
 \tag{3.2}
\]

under which

\[
 b_{k+1}(A)=r_{b_k(A)}.
 \tag{3.3}
\]

**Proof.** The initial map `b_0:A -> 1` is an equifibration: every invertible target cell is an identity and has the identity lift on the specified source cell.

Suppose the claim is established through dimension `k`. A finite proper cubical face diagram can be assembled in nondecreasing face dimension. When a `j`-face is added, all its proper faces have already been assigned. The new compatibility condition is a pullback along `b_j(A)`. These maps are equifibrations by the induction hypothesis. Hence its native limit is built from finite products and pullbacks along equifibrations, and Lemma 2 allows `R` to commute with this construction.

Separate the proper faces of a `(k+1)`-cube into its two endpoint `k`-faces in the last time direction and its remaining side faces. The latter are a full cylinder in `M_k(A)`, by the preceding limit calculation. Its two endpoints must equal the `M_k(A)` boundaries of the two selected `k`-faces. These are exactly the data in the right side of (3.2). This identifies the actual proper-face limit, not a replacement matching shape.

The map from a complete `(k+1)`-cube sends it to its two `k`-endpoints and to its cylinder of side boundaries. Under (3.2), this is precisely (0.1) for `p=b_k(A)`. It is an equifibration, proving (3.3) and the induction step. ∎

For example, `M_2(A)` records both complete endpoint cylinders, both complete side cylinders, and their four literal endpoint equalities. It does not discard any one of the four faces.

#### 4. Relative cubical matching

For a strict native map `p:X -> Y`, define

\[
 E_k(p)=R^k(Y)\times_{M_k(Y)}M_k(X),
\]

and

\[
 m_k(p):R^k(X)\longrightarrow E_k(p),
 \qquad m_k(p)=(R^k(p),b_k(X)).
 \tag{4.1}
\]

Thus a value in the target is an entire prescribed target cube, together with its entire prescribed upstairs boundary, agreeing after `p`. For `k=0`, the map is `p` itself.

**Theorem.** If `p` is an equifibration, every `m_k(p)` is an equifibration. If `p` is a globular trivial fibration, every `m_k(p)` is a globular trivial fibration.

**Proof.** There is a canonical native isomorphism under which

\[
 m_{k+1}(p)\cong r_{m_k(p)}.
 \tag{4.2}
\]

To verify the target of this identity, first use Lemma 3: `b_k(Y)` is an equifibration. Therefore the pullback defining `E_k(p)` is one of the pullbacks preserved by `R`, and

\[
 R(E_k(p))\cong
 R^{k+1}(Y)\times_{R(M_k(Y))}R(M_k(X)).
 \tag{4.3}
\]

The target of `r_(m_k(p))` is

\[
 (R^k(X))^2\times_{E_k(p)^2}R(E_k(p)).
 \tag{4.4}
\]

Using (4.3), an actual record in (4.4) consists of:

* a complete `(k+1)`-cube `y` in `Y`;
* two endpoint `k`-cubes `x_0,x_1` in `X`;
* a complete cylinder `u` in `M_k(X)`.

Its equations are

\[
\begin{aligned}
 d_\epsilon y&=R^k(p)(x_\epsilon),\\
 d_\epsilon u&=b_k(X)(x_\epsilon),\\
 R(M_k(p))(u)&=R(b_k(Y))(y),
 \qquad \epsilon=0,1.
\end{aligned}
 \tag{4.5}
\]

By (3.2), the pair `((x_0,x_1),u)` is precisely a full value of `M_(k+1)(X)`. The first and third equations in (4.5) state that its `M_(k+1)(p)` image is the full boundary of `y`. Consequently (4.4) is exactly

\[
 R^{k+1}(Y)\times_{M_{k+1}(Y)}M_{k+1}(X)=E_{k+1}(p).
\]

On a complete upstairs cube, the relative endpoint map sends it to its two endpoint cubes and its mapped side-cylinder record. These are the fields of (4.1) at `k+1`, establishing (4.2) on the maps as well as their targets.

Starting with `m_0(p)=p`, apply (0.1) inductively. This proves the equifibration assertion. If `p` is trivial, the corresponding relative endpoint map is trivial at each stage by the hypothesis recalled in Section 0, which proves the second assertion. ∎

The boundary map `M_k(p)` is also an equifibration when `p` is one. One can prove this by the same finite face-attachment argument: keep the complete target boundary, and adjoin each compatible upstairs face using a pullback of the relevant `m_j(p)`. Every step is an equifibration. This is a finite Reedy factorization, not closure of fibrations under arbitrary limits.

#### 5. Combining cube faces with tensor parameter faces

Let `P:A -> D` be one of the already proved relative tensor-grid matching equifibrations, for example

\[
 H_q(Z)\longrightarrow H_{\partial D^q}(Z),
\]

or its relative-target version, or the left-grid counterpart. Apply Theorem 4 to this actual native map. The resulting equifibration

\[
 m_k(P):R^k(A)\longrightarrow
 R^k(D)\times_{M_k(D)}M_k(A)
 \tag{5.1}
\]

retains simultaneously:

* every proper time-cube face in `A`;
* the complete prescribed `D`-cube, which specifies all proper tensor parameter faces or the complete prescribed target data;
* every literal equality on intersections of those faces.

Its relative source-cylinder map

\[
 q_{m_k(P)}:R(R^k(A))\longrightarrow
 R^k(A)\times_{E_k(P)}R(E_k(P))
 \tag{5.2}
\]

is a globular trivial fibration. This is the exact lifting map available when a construction adds another active cylinder direction while keeping all earlier directions fixed. When a construction retains the whole lift record of (5.2), the relative endpoint map of that trivial fibration compares two prescribed actual choices over the prescribed base comparison, with every lower face retained.

The theorem supplies lifting maps and their exact boundary targets. A particular application must still provide its compatible base cube. It does not turn arbitrary parallel inv terms into a comparison without that datum.

#### References and dependence

The only additional fact about invertibility used in the pullback argument is exact lifting of actual flat inverse packages with a fixed forward cell: Fujii–Hoshino–Maehara, *omega-equifibrations between strict and weak omega-categories*, Proposition 4.4.2, <https://arxiv.org/pdf/2511.09849>.

The native reversible-cylinder, relative endpoint, and relative source lifting constructions are those proved under the R6 SSC premise in `r6-relative-grid-fibration.md` and `r6-rectification-comparison-and-genericity.md`. The theorem here specifies their finite cubical matching objects explicitly; it uses no raw L-head action.

---

## Appendix A15

**Source note:** `r6-cubical-family-rectification.md`.

### Relative rectification of finite cubical families

#### 0. Scope and inputs

This note supplies the finite-family step used in the simultaneous-slot
induction. It is a native ordinary-CaTT theorem, under the SSC premise of
R6. It does not assert that an arbitrary cube boundary has a filler.

Let W denote the native theory. Use its reversible-cylinder functor R,
the relative endpoint equifibration

\[
r_p:R(C)\longrightarrow C^2\times_{D^2}R(D)
\]

for a native equifibration p:C→D, and the globular trivial fibration

\[
q_p=(d_0,Rp):R(C)\longrightarrow C\times_{D,d_0}R(D).
\]

The target-endpoint version of q_p is available as well. The exact
relative native strictification theorem is Lemma 2 of
`r6-rectification-comparison-and-genericity.md`. Its hypotheses include
the complete native-head comparison records and their substitution
coherences. They are data, not consequences of a bare globular map.

The finite cube matching maps are equifibrations. Concretely, put

\[
C_r(Y)=R^r(Y),\qquad
M_1(Y)=Y^2,\qquad p_1=(d_0,d_1).
\]

Inductively,

\[
M_{r+1}(Y)=C_r(Y)^2\times_{M_r(Y)^2}R(M_r(Y)),
\qquad p_{r+1}=r_{p_r}.
\tag{0.1}
\]

These are the actual compatible proper-cube boundaries. This
identification uses only products and pullbacks along equifibrations.
For such a pullback, compatible invertible prism values have compatible
full inverse packages: choose the package in one factor and lift its
image through the equifibration with the forward cell fixed. Hence R
preserves precisely these pullbacks. No preservation of arbitrary
pullbacks or arbitrary limits of fibrations is assumed.

#### 1. Statement with all hypotheses displayed

Let X be a free native computad algebra. Consider a finite cubical
diagram of globular maps from X into the algebras C_r(Y) and their
specified faces. For each such map retain:

1. its native-head compatibility cylinders;
2. their native-substitution and native-pasting comparison records;
3. every further finite coherence record required in the diagram;
4. literal agreement of these data under the designated face maps.

Then the diagram admits a simultaneous replacement by strict native
maps with literal face agreement, together with full comparison
cylinders to the original globular maps. The comparison cylinders
also agree literally on faces. The construction can retain previously
specified compatible rectifications and comparison records on a
face-closed part of the diagram.

This is rectification of an **already given cubical family**. A new
interior value is not inferred from its boundary alone. The original
interior family supplies the target of the relative path lift below.

#### 2. The relative step over one matching map

Write p:C→D for one of the matching equifibrations. Suppose the
original interior family is a globular map a:X→C. Rectification of
its proper faces has already supplied a strict native map

\[
b:X\longrightarrow D
\]

and a globular family of full reversible comparison cylinders

\[
\beta_t:b(t)\rightsquigarrow p(a(t)).
\tag{2.1}
\]

The beta family is an actual family in R(D), rather than a collection
of uncoordinated facewise witnesses. Its literal compatibility follows
from the previous relative rectifications; reversibility in the
matching pullbacks follows from the package-lifting argument in
Section 0. Its native-head comparison records have already been
retained by the proper-face induction.

##### 2.1 Put the original interior over the strict base

Use the target-endpoint version of q_p. For every cell t of X it
lifts the pair (a(t),beta_t) to a full cylinder

\[
\gamma_t:a'(t)\rightsquigarrow a(t),
\qquad p(a'(t))=b(t),\qquad R(p)(\gamma_t)=\beta_t.
\tag{2.2}
\]

Choose these lifts in globular dimension order, prescribing the
previously chosen lifts of both proper globular faces. The globular
trivial-fibration property of q_p makes a' and gamma globular
families. In particular this step fixes the actual a(t), the actual
beta_t, and all already assigned lower records.

The family a' is not yet asserted to preserve native operations.
Its native-head comparison is obtained by conjugating the given
comparison for a by the actual gamma records. For a native head H
and argument tuple sigma, its unretyped comparison is the paste

\[
R_H(a'_\sigma)
\xRightarrow{R_H(\gamma_\sigma)} R_H(a_\sigma)
\xRightarrow{a_H[\sigma]} a_{H[\sigma]}
\xRightarrow{\operatorname{rev}(\gamma_{H[\sigma]})}
a'_{H[\sigma]}.
\tag{2.3}
\]

All arrows here denote full reversible cylinders. Their time
reversals use their actual separate inverse packages. Under p, the
paste (2.3) is the corresponding paste in beta and the given base
comparison. The retained compatibility records of beta compare it
to the native identity comparison on the strict value b(H[sigma]).
Full-record retyping through q_(r_p) makes that base record and the
already retained lower records literal, while retaining both C
endpoints of (2.3).

The same conjugation construction supplies its substitution records.
It uses only the previously retained records for a and beta, native
fusion, and the gamma packages. Complete gamma records are q_p lifts,
so their higher comparisons over these specified base diagrams lift
through the relative endpoint map of q_p. That map is a globular
trivial fibration. This is the anchored-record theorem of
`r6-structural-record-transport.md`; no comparison between arbitrary
same-endpoint paths is claimed.

##### 2.2 Strictify relative to the base

Now a' has exactly the hypotheses of relative native strictification,
with p a'=b and b strict. That theorem supplies a strict native map

\[
A:X\longrightarrow C,\qquad pA=b,
\]

and a full comparison family theta:A⇒a' whose p-image is the chosen
native identity-cylinder family on b. The literal pA=b equality is
first imposed on the declared generators of the free computad X
and then holds on all native terms by strict evaluation.

Paste theta with gamma to obtain an initial anchor A⇒a. Its p-image
is the actual paste of an identity cylinder with beta. Native unit
coherence compares that image with the **specified** beta; these two
records must not be identified definitionally.

Apply the full-record retyping construction to r_p, retaining the
two C endpoints A(t),a(t), the previously selected lower anchors,
and that native base unit comparison. The resulting anchor xi has

\[
\xi_t:A(t)\rightsquigarrow a(t),
\qquad R(p)(\xi_t)=\beta_t
\tag{2.4}
\]

literally. Its entire retyping record is retained. Thus the new
interior anchor restricts to exactly the anchors already fixed on
its proper faces, not merely to pointwise equivalent ones.

#### 3. Finite face induction and higher compatibility

At cube vertices the matching algebra is terminal; ordinary native
strictification starts the construction. Process higher cube cells
in increasing cube dimension. Their matching maps are the
equifibrations (0.1), their already strictified faces define b, and
their original interior families provide a. Section 2 gives their
strict interior maps and exact face-compatible anchors. A prescribed
face-closed part is kept fixed throughout.

For comparison of two such choices, use the retained anchors and
the relative comparison theorem for rectifications. The choices must
rectify the same original weak-family compatibility system. Any
previously prescribed comparison on a face must also retain its anchor
to the corresponding gauge or base comparison; an arbitrary additional
coherence value is not inferred to have such an anchor. A finite family
of comparison choices is controlled by native gauge words in those
anchors and their actual packages. The free native common-target
marked-star completion is contractible by the twisted-collar
theorem. The relative endpoint maps of the retained trivial-
fibration records then lift the prescribed gauge coherences while
fixing both actual records and every lower comparison. This is the
finite-family comparison construction of
`r6-rectification-comparison-and-genericity.md`.

Consequently the replacement is compatible, up to these complete
retained higher records, with composition of substitutions, native
time concatenation, and the supplied coherence diagrams. Its strict
maps themselves need not be natural under substitution. The final
generic terms are selected once and subsequently substituted; their
comparison with any auxiliary re-selection is supplied by the
rectification comparison theorem.

#### 4. Adding one active input slot

Suppose a uniform tensor family has already been evaluated on
cylinders in r specified slots. Fix those actual input cylinders and
allow the next slot to vary over a free native hom algebra X. The
previous action, including all its proper time faces, is a globular
cubical family

\[
a:X\longrightarrow C_r(Y)
\]

in the chosen layout of its time and parameter directions. Native
time transpositions retain the alternative layouts and their full
comparison records.

For each native head H in the new slot, its compatibility record is
obtained by applying the already constructed r-slot action to the
generic H-compatibility family of the original uniform tensor family.
The new slot is then a **fixed ordinary pasting parameter**, namely
the arity of H. The H_Psi construction supplies precisely that
parameter interface. Thus constructing this compatibility uses only
r active slots, even if the compatibility record has larger cell
dimension. The same assertion applies simultaneously to all higher
native-substitution record families.

Sections 1–3 rectify this cubical family, relative to all of its
previously fixed faces, to a strict native map A:X→C_r(Y). Applying
R(A) to the specified cylinder in the new input slot gives a full
(r+1)-time cube. The retained anchors transfer it back to the original
endpoint families and their previously fixed lower time faces.

For r=1 this is explicit. If a:X→R(Y) has endpoint families G0,G1,
rectify them to F0,F1 and form the gauge family
eta0;a;rev(eta1) over the strict pair (F0,F1). Its relative strict
rectification A:X→R(Y) sends a new input cylinder to a square. The
four sides, after the retained gauge comparisons, are exactly the
two previous-slot actions at the new cylinder's endpoints and the
two new-slot actions at the previous cylinder's endpoints. Thus the
comparison between the two orders of varying the inputs is the
principal field of this square. It is not an unrelated filler
inferred from equality of strict images.

This establishes the relative cubical step needed for induction on
the number of active slots. The full standard-calculus theorem must
still specify a family class closed under these compatibility
constructions and prove its normalization property. This note does
not silently add those hypotheses.

---

## Appendix A16

**Source note:** `r6-uniform-family-slot-induction.md`.

### Uniform tensor families: induction on the number of active slots

#### 1. Purpose and exact input

The output dimension of a structural comparison can increase when it is
retyped. It is therefore not a valid sole induction parameter for the
multi-input tensor action. The useful parameter is the **number of
input slots which are being varied by reversible cylinders**.

This note gives that induction for uniform tensor families. A uniform
family has the following concrete data.

* Its generic parameter context is a finite sequence of suspended
  ordinary pasting arities. Some arities are parameter globes D^n;
  an inactive parameter may instead be a fixed ordinary pasting arity
  Psi together with an actual native assignment to its variables.
* Its value is a full rectangular record: a tensor grid, a reversible
  cylinder of such grids, or a finite further iteration of these
  records with specified endpoint and proper-face restrictions. These
  are encoded in native algebras formed from H_Psi, R, products, and
  the relative endpoint pullbacks used in the native lifting theorems.
* The family is globular in every globe parameter. Its strict value is
  the stated tensor map, or the strict identity comparison between
  the stated tensor maps. Proper parameter faces are fixed literally.
* For every native head H substituted into one parameter, a generic
  full compatibility record is selected. Its proper-variable faces
  are the previously selected records for H's actual boundary terms.
  Native substitution, finite pasting, and changes of the order of
  native parameter evaluations have generic higher records, with
  their actual boundaries retained.

The last clause is about **native substitutions before any parameter
cylinder is substituted**. It is not an assumed action on arbitrary
input cylinders. Each of its generic records is a term over a context

\[
 \Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_s
 \tag{1.1}
\]

with each Theta_i an ordinary pasting arity. Thus (1.1) is an unmarked
L pasting context. When the displayed strict maps agree, R6 unmarked
pasting FULL chooses the next record with its actual prescribed weak
boundary. Subsequent actual arguments are substituted into that
already selected record. They are not required to constitute a new
pasting context.

The class of families is closed under taking these compatibility
records and their finite higher records. The closure is selected
generically by globular record degree. In particular, when the
compatibility delta_H^F for F is used below, delta_H^F is itself one
of the uniform record families, with H's arity a fixed pasting
parameter. Its own compatibility in another slot is again selected
over (1.1).

Examples are the primitive n-ary G grids; fixed-parenthesization
association, unit, and subdivision records between those grids;
native-head compatibility of those records; and their finite
coherence records. Native parameter evaluation K^tensor and the
H_Psi encoding are constructed in
`r6-pasting-parameter-grid-action.md`. These assertions do not apply
to an arbitrary raw head whose arity is being varied without the
specified uniform record data.

#### 2. One active slot

Fix every parameter except one native input X, which is a free native
computad algebra. Regard the family F as a globular map

\[
 F:X\longrightarrow M,
 \tag{2.1}
\]

where M is the native algebra encoding the other parameter grids and
the record directions. Its generic native-H compatibility is part of
Section 1. The two-phase native transport theorem therefore applies
to (2.1), not only to primitive G. Its proof used precisely a
globular map, native-head compatibility records, and their generic
substitution records.

It gives a strict native rectification, its retained comparison to F,
and an action on each **given** reversible cylinder in X. The full
endpoint cells, lower cylinder records, and fixed parameter faces
are retained. The rectification-comparison theorem makes this action
coherent under a change of the free computad and under arbitrary
actual substitution.

If F is a comparison family between previously controlled endpoint
families, use the relative rectification theorem and then the
comparison of endpoint rectifications. It retains those endpoint
actions. This is the comparison-family version of the theorem, not
an arbitrary comparison between cells with equal strict image.

#### 3. The simultaneous induction

For k>=0, assert the following simultaneously for **all** uniform
families of Section 1 and all finite record degrees:

> Actions in k specified input-cylinder slots have been constructed,
> with their full endpoint records, proper faces, native substitution
> comparisons, and the retained finite higher comparison records.

The assertion for k=0 is exactly the selected generic family data,
followed by ordinary substitution. Section 2 establishes k=1.

Suppose it holds for k-1. Let F be a family, choose an order of k
active slots, and first apply the already constructed action in the
first k-1 slots. Keep their **actual cylinders** fixed. As the final
input x varies, the result is a globular map

\[
 F_{\boldsymbol\gamma}:X\longrightarrow M_{k-1},
 \tag{3.1}
\]

where M_(k-1) records the first k-1 cylinder directions. Globularity
follows from the literal proper-parameter-face equations in the
induction hypothesis.

For a native head H in this last input, take the generic family
delta_H^F. Apply the induction hypothesis to **that family** in the
first k-1 active slots. Its resulting full record is exactly the
native-H compatibility required by (3.1). The native substitution
records for (3.1) are obtained in the same way from the corresponding
generic higher families for delta_H^F.

This invocation of the induction hypothesis is well founded. The
family delta_H^F can have a larger record degree than F, but it has
only k-1 active input-cylinder slots. H's entire ordinary pasting
arity is an inactive parameter at this point, encoded by H_Theta.
No action of a same-k raw comparison head is being assumed.

Apply the one-slot transport theorem of Section 2 to (3.1). It adds
the last actual input cylinder. Use the relative version at the
proper rectangular record boundary, retaining the previously
constructed endpoint and proper-time-face actions. Rectification
comparison aligns the endpoint rectifications with their already
selected values. The full q_p lift records retain these alignments.
This constructs the k-slot action.

The required matching maps are the finite iterates of the native
relative endpoint equifibrations and the H_Psi matching maps. Their
formation is finite Reedy gluing along already specified proper
faces. The retyping steps use the corresponding relative q_p map,
which is a globular trivial fibration. Thus this step does not use
closure of fibrations under arbitrary limits.

The same construction is performed for every finite record degree
before advancing the number k of active slots. Each requested
individual output is nevertheless a finite term and uses a finite
number of the retained records.

##### 3.1 Explicit two-slot endpoint retention

For two slots, after fixing the first actual cylinder the first-slot
action is a globular comparison family

\[
 a:X_2\longrightarrow R(Y)
\]

with endpoint globular families G_0,G_1:X_2->Y. The preceding argument
has supplied its native-head compatibility. Choose strict native
rectifications F_0,F_1 and retained cylinders
eta_i:F_i=>G_i for the two endpoints. Form the full family

\[
 a'_x=\eta_{0,x};a_x;\operatorname{rev}(\eta_{1,x}).
\]

It lies over the **strict** endpoint map (F_0,F_1). Relative native
rectification therefore gives a strict native A:X_2->R(Y) over
(F_0,F_1), with a retained full comparison from A to a'. Applying
R(A) to the specified second input cylinder gives the complete
square before gauging. Gauge it back by eta_0, eta_1 and the retained
comparison to a'. Its two first-direction faces are the originally
selected a-values. Its two second-direction faces are aligned with
the originally selected one-slot actions by comparison of
rectifications. Relative record lifting retains all four faces and
their common lower fields literally.

Thus an arbitrary weak endpoint map is not incorrectly used as the
base of the relative strictification lemma. The endpoint families
are first rectified, the comparison family is rectified **over those
strict maps**, and the retained gauge records return to the actual
selected endpoints.

For more slots the same argument first rectifies the finite proper
cube boundary, and then rectifies the interior family relative to
its strict matching map. The matching equifibrations can be defined
recursively by

\[
 p_1=(d_0,d_1):R(Y)\to Y^2,
 \qquad
 p_k=r_{p_{k-1}}:R^k(Y)\to
 (R^{k-1}Y)^2\times_{D_{k-1}^2}R(D_{k-1})=:D_k.
\]

Each is an equifibration by the native relative endpoint theorem.
At this step the complete compatible inverse packages are retained
on the matching records. One may also identify D_k with the actual
proper-cube-face matching algebra: R preserves products and the
particular pullbacks along equifibrations in this construction.
For the pullback claim, choose an actual flat inverse package on
one projection and lift its image through the other equifibration
with the given forward cell fixed. The paired package witnesses
invertibility in the pullback. This argument does not assert
preservation of arbitrary pullbacks by R.

#### 4. Cross-distribution is an instance of the induction

For a binary tensor and a native head K: Psi->D^q in the second
input, the generic second-slot comparison delta_K is viewed as a
first-slot globular comparison family. Its first-slot native-H
compatibility lies over

\[
 \Sigma\Theta\vee\Sigma\Psi.
\]

The k=1 assertion gives its action on the first actual input
cylinder. That action is precisely the native-K compatibility of
the first-slot tensor action, regarded as a function of the second
input. Section 3 then applies native transport to that function and
to the second cylinder. This constructs the two-input comparison;
it does not infer it from two unrelated one-input actions.

The same pattern treats association/distribution: the associator is
the uniform comparison family F, its native-H compatibility is a
generic record over a native pasting parameter, and the induction
transports that compatibility through the other active slots.

#### 5. Coherence bookkeeping and limitation

At a fixed k, a new higher comparison is retained as a complete
anchored q_p lift record over its already specified base diagram.
The stronger relative-cylinder trivial-fibration lemma in
`r6-structural-record-transport.md` transports such records with both
actual endpoint records fixed. Iteration gives their higher
comparisons. Native full rectangular presentations, including the
actual separate inverse packages, supply the time-pasting and
time-transposition comparisons. No symmetry of the directed Gray
tensor is used.

This provides the uniform structural-family action needed in a
standard tensor calculus. It does not alone prove that the standard
calculus has prescribed-boundary fullness. A normalization proof
must still specify how its structural generators, including the
normalizer records themselves, reduce to the native tensor-basis
presentation. In particular a deterministic reduction of only the
object-level G expressions would not suffice if additional structural
records were left as uncontrolled generators.

---

## Appendix A17

**Source note:** `r6-controlled-alias-collars.md`.

### Native control by aliases with retained normalization records

#### 1. A precise completion lemma

Let `C_0` be a free native CaTT computad algebra and let

\[
 \Pi_0:C_0\longrightarrow\nu K
\]

be a globular trivial fibration, where `K` is a finite positive-basis complex. Let `U` be a native hom of an actual L algebra. Fix a strict native evaluation `J_0:C_0 -> U`.

Suppose a well-ordered sequence of records is to be installed. At one stage the new record has:

1. a new native `n`-cell alias `z`, with its **actual selected weak attaching terms** already written in the preceding computad;
2. a fixed old native value `b`;
3. a full reversible cylinder from `b` to `z`, whose proper fields are already installed and whose principal field is a new variable `kappa`;
4. a specified actual L value `u` for `z` and an actual full cylinder from `J(b)` to `u`, with exactly the `J`-images of those proper fields.

The last item is an actual term-construction requirement. Equality of strict images alone does not supply it.

The type of `kappa` has the form

\[
 P(b)\longrightarrow Q(z),
\]

where `P,Q` use the fixed invertible lower cylinder fields. Complete `kappa` by its separate flat inverse packages. By the target-oriented native twisted-collar theorem, adjoining `(z,kappa)` is a native trivial cofibration. Its evaluation extends `J` by the actual values in item 4. The source-oriented version is equivalent and keeps the separate package fields.

**Completion lemma.** Any such well-ordered completion `C_0 -> C` is a native trivial cofibration. It has a strict retraction to `C_0`, and its composite collapse

\[
 \Pi:C\longrightarrow\nu K
 \tag{1.1}
\]

is a globular trivial fibration. The evaluation `J:C -> U` is a strict native map. No injectivity of `J` is required.

**Proof.** Each successor inclusion has the left lifting property against native equifibrations by the actual twisted-collar theorem, including exact lifting of the specified separate packages. That property is preserved by compositions and transfinite compositions. Every stage remains a free native computad algebra.

To construct a retraction, suppose the previous stage has already been interpreted in `C_0`. Its pads remain invertible after that strict interpretation. Native prescribed-boundary division supplies a value for `z` and its principal normalization field with the already interpreted weak boundary. Choose its actual separate packages. This extends the interpretation without changing any previous generator. At a limit stage take the union of the compatible interpretations. Each term depends on finitely many generators, so the union is well defined.

The inclusion is weak, and the strict retraction is weak by two-out-of-three. Compose it with `Pi_0`. The resulting map (1.1) is weak. The finite positive-basis category `nu K` has only identity coinductively invertible positive cells, as proved in `r6-left-grid-and-slab-audit.md`, Lemma 4.2. Hence every strict native map into `nu K` is an equifibration, and (1.1) is a globular trivial fibration. Evaluation extends at each successor by item 4 and by the free-computad property; the same finite-dependency argument treats the limit. ∎

The conclusion includes prescribed-boundary fullness of the entire native control computad. If a requested cell must have identity collapse, (1.1) supplies the cell and, by further lifting, its actual separate inverse and cancellation packages.

#### 2. The exact role of a typed section

Let `S` be a selected formal syntax whose fixed native hom is a free W-computad. Suppose the completion above assigns a designated alias to every nonnative generator of `S`, and the alias has literally the type obtained by translating that generator's actual weak attaching terms. Then the free-computad property gives a strict native map

\[
 N:S\longrightarrow C.
 \tag{2.1}
\]

If each designated alias evaluates to the original selected L expression, then

\[
 JN=\operatorname{ev}_S
 \tag{2.2}
\]

literally. A filler in `C` at the translated boundary therefore evaluates to a filler at the original written L boundary.

The condition on attaching terms is essential. It cannot be replaced by the assertion that the generators have the right strict tensor images. Nor does it follow merely because every raw expression has at least one inverse image under `J`.

Distinct stored aliases may evaluate to the same actual L term. For example, a retained normalization record and the alias assigned to its raw L parse can be distinct native cells of `C`. This causes no problem for (2.2), provided the chosen alias for the raw parse is installed at the literal translated boundary required by (2.1). It does not entitle one to identify the two aliases or to infer a comparison with arbitrary prescribed lower records. The required comparison is precisely item 4 of Section 1.

Thus the completion lemma isolates the useful flexibility: a noninjective evaluation is harmless **after** a typed section or a typed translation of the selected syntax has been supplied.

#### 3. A verified one-parameter control completion

Let `A` be a free native computad algebra with an actual interpretation in one L hom, let `y` be a fixed native `q`-cell in the next hom, and let

\[
 G_y:A\longrightarrow H_q(U)
\]

be the actual atomic tensor-grid globular map. Fix its generic native-head compatibility records. The native rectification theorem gives a strict native map

\[
 F:A\longrightarrow H_q(U)
\]

and full retained cylinders `eta_t:F(t) => G_y(t)` for every native term `t`. By the native adjunction, `F` evaluates `T_q(A)` in `U`.

The right-parameter flattening turns each `eta_t` into a full native grid of cylinders on `P[n,q]`, with source the actual `F(t)` grid and target the actual `G_y(t)` grid. Its proper tensor-face records are the already selected flattened records.

For every native term `t` and every parameter-globe basis face `b`, adjoin a fresh alias for the actual `G(t,b)` value. Its attaching type uses the aliases already assigned to the proper tensor faces. Adjoin as its normalization record the principal field of the flattened `eta_t` at that face. The lower fields of that cylinder are already installed. This is exactly a collar of Section 1, with canonical endpoint the corresponding cell in `T_q(A)`. The actual `eta_t` supplies item 4.

The assignments can be ordered first by the total dimension of the tensor alias, and then by the finite term dependencies where the native rectification construction requires them. All proper tensor faces decrease total dimension. The source values `F(t)` are already native terms in the base `T_q(A)`; they are not new raw aliases. Within a fixed native input degree, the comparison records for composites follow the two-phase structural recursion already proved for native transport.

This gives a control completion of `T_q(A)` in which every actual raw value `G(t,b)` has a designated typed alias and the actual rectification cylinder has a designated normalization record. Repeated actual L values need not be stored only once; the selected syntax distinguishes its formal input records.

##### Retaining the actual native-H compatibility records

For a native head application `t=H[sigma]`, the retained record

\[
 k_{H,\sigma}:R_H(\eta_\sigma);\delta_H[\sigma]
       \rightsquigarrow\eta_t
 \tag{3.1}
\]

compares the actual `delta_H[sigma]` with the native gauge word obtained from `eta_sigma` and `eta_t`, after the stated inverse, fusion, and full-record retyping steps. Consequently the actual `delta_H[sigma]` can also be installed as an alias with that gauge word as its old endpoint and the retained (3.1) data as its normalization anchor. Its proper records are installed first in lower native input dimension and lower parameter degree. The anchor is retained as a whole record, so further prescribed comparisons use the relative endpoint map of its `q`-lifting trivial fibration.

This installs the actual compatibility records as paired data. It does not add an unanchored higher cell with two old endpoints. The stronger comparison theorem for native rectifications makes the construction coherent under changing the ambient free computad or applying an actual L substitution to all its generic terms.

The same construction works with a fixed ordinary **pasting** parameter `Theta` in place of the parameter globe. Glue the compatible `T_q` constructions over the globe declarations of `Theta`, or use the native adjoint to `H_Theta`. The parameter-face declarations agree literally. This statement does not assert an unrestricted tensor of two arbitrary native computads without a specified gluing construction.

#### 4. Whole product-collar blocks

There is an exact relative tensor-attachment form for a fixed parameter globe. Let `i:A -> B` be a native cofibration, and let `T_(partial D^q)` denote the colimit of the native left adjoints for the proper globe faces. Form

\[
 i\,\widehat\otimes\,\partial D^q:
 T_q(A)\amalg_{T_{\partial D^q}(A)}T_{\partial D^q}(B)
 \longrightarrow T_q(B).
 \tag{4.1}
\]

Its lifting problems against `p:X -> Y` are, by the two native adjunctions and the displayed pushout, exactly the lifting problems of `i` against the relative grid matching map

\[
 H_q(X)\longrightarrow
 H_q(Y)\times_{H_{\partial D^q}(Y)}H_{\partial D^q}(X).
\]

If `p` is a globular trivial fibration, this matching map is a globular trivial fibration: fill the finite grid-computad inclusion consisting of the proper first-factor boundary together with the proper parameter faces. Hence (4.1) is a cofibration. If `i` is a trivial cofibration with cofibrant source and `p` is an equifibration, the matching map is an equifibration by the native relative grid theorem, so (4.1) has the corresponding left lifting property and is a trivial cofibration. The left-parameter version follows from the proved left matching maps. These statements retain every actual preassigned parameter-face value.

By finite face attachment, the same conclusion holds for an inclusion of fixed ordinary globular-pasting parameter shapes. It is not an assertion of a tensor bifunctor preserving arbitrary pushouts in two arbitrary native computad variables.

For several active normalization directions, the correct native control presentation is the completed iterated-cylinder presentation, or the corresponding finite tensor of it with fixed parameter globes. Its exact fullness is proved in `r6-left-grid-and-slab-audit.md`, Section 4. All actual inverse packages are part of the input record.

A mixed upper value is declared once in this whole block. It is not independently used as the upper mate of two different lower aliases. This avoids the double-upper collision of separate one-direction pairings.

To evaluate such a block in L with prescribed earlier faces, one needs a coherent multi-slot action of the selected uniform tensor family. The finite matching maps that retain all those faces are proved in `r6-cubical-matching-fibrations.md`. Once the multi-slot family supplies the compatible base cube, the relative source maps lift it with the prior faces retained. This is an explicit interface between the family-action proof and the native control-completion proof; the block's chain contraction alone does not provide its L evaluation.

#### 5. Remaining checks for a complete standard calculus

The preceding sections verify native control of one-parameter G expressions and their retained native-head compatibility data. A full standard calculus additionally requires all of the following.

1. A definite choice of the canonical tensor-basis computad at every original unmarked pasting arity, retaining its actual weak types.
2. A normalization order for nested tensor expressions. A useful order first re-associates towards the last original spatial factor, then uses the one-parameter completion there; recursive products span a strictly shorter original outer interval.
3. Association, unit, and subdivision records installed either as the upper fields of those normalization collars or as actual native fillers in the resulting control computad. They must not remain isolated, uncontrolled raw generators.
4. The multi-slot action of those record families, retaining the actual normalizer anchors. This supplies item 4 of Section 1 for product-collar installations after substitution.
5. A typed translation (2.1) of every selected S expression and of every attaching term. A choice of preimage only after strictification does not suffice.

An arbitrary filler chosen by unmarked L FULL over a fixed native-pasting parameter is not automatically natural in the whole diagram assigned to that parameter. For the native-H compatibility data above, that naturality follows from the retained rectification and gauge records. A different structural record needs the corresponding action or an explicit expression in already controlled records.

The completion lemma therefore proves that **once these typed record installations are supplied**, their native full coherence and all higher comparison fillings follow. It does not declare the remaining installations automatic.

---

## Appendix A18

**Source note:** `r6-polydisc-face-intersections.md`.

### Polydisc face intersections and exact normalization compatibility

#### 1. Result and notation

This note repairs the intersection argument in
`r6-polydisc-normalizers.md`. It does not use fullness on a sphere
context.

Let

\[
 \Delta_{\mathbf d}
 =\Sigma D^{d_1}\vee\cdots\vee\Sigma D^{d_k},
 \qquad
 K_{\mathbf d}=D^{d_1}\otimes\cdots\otimes D^{d_k}.
\]

The outer objects are the fixed ordered list
\(a_0,\ldots,a_k\). A parameter face replaces one or more parameter
globes by literal globular faces, retaining these outer objects.
Write \(U_{\mathbf d}\) for the native algebra of all raw L terms
from \(a_0\) to \(a_k\).

**Intersection theorem.** If a raw term belongs to the images of two
parameter-face homs, it factors, with its entire actual type, through
one polydisc which is a literal globular face of both parameter faces.
The same assertion holds for a finite intersection of parameter faces.

Consequently a system of native maps already compatible with proper
polydisc faces agrees on all overlaps of proper-face homs. This applies
both to native retractions and to full native cylinder maps.

The nontrivial case is an opposite-face intersection. For a globe
\(D^d\), its two codimension-one faces intersect in
\(\partial D^{d-1}\), not in a globe. The theorem says that each
individual raw term on this sphere factors through one of its globe
faces. It does not identify the whole sphere with one of those faces.

#### 2. Support of a strict tableau

Let \(K\) be a based augmented directed complex with a unital,
strongly loop-free basis. For a basis subset \(E\), write
\(\operatorname{cl}_K(E)\) for the least basis subset including
\(E\) and every basis element with nonzero coefficient in the
differential of an element already selected. For a cell
\(x\in\nu K\), put

\[
 S_K(x)=\operatorname{cl}_K
 \left(\bigcup_{n,\epsilon}
       \operatorname{supp}(x_n^\epsilon)\right).
 \tag{2.1}
\]

Thus support uses all rows of the tableau and their basis boundaries.
It is not support of the highest chain alone. Identities have the
support of their underlying cell, and sources and targets have support
included in the support of the cell.

##### 2.1 Strict composition takes supports to unions

For a defined composite \(z=x\mathbin{\#_m}y\), the rows below
\(m\) agree with the common rows of \(x,y\), the two rows in
degree \(m\) are \(x_m^-\) and \(y_m^+\), and rows above
\(m\) are sums of the corresponding nonnegative chains. The only
row not explicitly retained is

\[
 q=x_m^+=y_m^-.
\]

The tableau identity gives

\[
 q=x_m^-+\partial x_{m+1}^-.
 \tag{2.2}
\]

If a basis element has positive coefficient in \(q\) and zero
coefficient in \(x_m^-\), it has nonzero coefficient in the
differential of at least one basis element of
\(\operatorname{supp}(x_{m+1}^-)\). Both retained chains on the
right of (2.2) have support included in \(S_K(z)\), after boundary
closure. Therefore the omitted row also has support included in
\(S_K(z)\). The other inclusion follows from the displayed
composition rows. Hence

\[
 S_K(x\mathbin{\#_m}y)=S_K(x)\cup S_K(y).
 \tag{2.3}
\]

This argument permits zero higher rows, so it also applies when either
operand is an identity in the stated dimension.

##### 2.2 Factor projections retain factor support

Let \(K=K_1\otimes\cdots\otimes K_k\), with every factor
unital and strongly loop-free. Let

\[
 p_i:K\longrightarrow K_i
\]

augment every other factor to the tensor unit. For a strict cell
\(x\), let \(S_i(x)\) be the boundary-closed set of basis
elements of \(K_i\) which appear as the \(i\)-th factor of a
tensor basis element in \(S_K(x)\). Then

\[
 S_i(x)=S_{K_i}(\nu p_i(x)).
 \tag{2.4}
\]

To prove this, first consider a tensor basis atom. The tensor atom
formula is

\[
 \langle a\otimes b\rangle_n^\epsilon
 =\sum_{r=0}^n
   \langle a\rangle_r^\epsilon
   \otimes
   \langle b\rangle_{n-r}^{(-1)^r\epsilon}.
 \tag{2.5}
\]

Augmenting the second factor kills all terms except \(r=n\).
Its degree-zero atom row has augmentation one, leaving exactly
\(\langle a\rangle_n^\epsilon\). Augmenting the first factor
similarly leaves exactly \(\langle b\rangle_n^\epsilon\).
Iterating shows

\[
 \nu p_i\langle b_1\otimes\cdots\otimes b_k\rangle
 =\langle b_i\rangle,
 \tag{2.6}
\]

viewed as an iterated identity if a larger cell dimension is specified.
The differential closure of a tensor basis element projects to the
differential closure of its factor. Thus (2.4) holds for every atom.
The category \(\nu K\) is composition-generated by these atoms;
(2.3) and functoriality of \(\nu p_i\) now prove (2.4) for every
cell.

In particular, augmentation can erase the highest chain of a mixed
atom without erasing its factor support from the full projected
tableau. Equation (2.6) is the point needed for sphere intersections.

Formula (2.5), tensor preservation of unital strong loop-freeness, and
atomic generation are the standard directed-complex facts used here:
Steiner, *Omega-categories and chain complexes*, Example 3.10 and
Theorem 5.6, <https://arxiv.org/pdf/math/0403237>. The support assertions
(2.2)--(2.4) are proved above.

#### 3. Semantic substitution support

Consider an unmarked globular context

\[
 \Gamma=\Sigma X_1\vee\cdots\vee\Sigma X_l
 \tag{3.1}
\]

with distinct ordered outer objects, where the \(X_i\) are finite
globular contexts whose variable complexes are unital and strongly
loop-free. Pasting contexts, globes, and globe boundary spheres are
included. The declarations have literal globular variable faces. A
hom from outer object \(a_r\) to \(a_s\), with \(r<s\), has
strict complex

\[
 K_{rs}=\lambda X_{r+1}\otimes\cdots\otimes\lambda X_s.
\]

There are no strict cells in a backward outer hom; an endohom has only
the iterated identities of the empty path.

For a strict cell in a nonempty outer hom, its **context support** is
the union of its factor supports (2.4), interpreted as the original
globular variables of \(\Gamma\), with their declared globular
faces and outer endpoint variables. For an empty-path cell at \(a\),
the context support is \(\{a\}\).

Let \(P\) be an unmarked globular pasting context and let \(\sigma\)
be a well-typed assignment of its variables to L terms over \(\Gamma\).
For a strict cell \(c\) of \(\mathfrak F(P)\), write
\(\mathfrak F(\sigma)c\) for evaluation using the strict images of
those terms. Then

\[
 \operatorname{supp}_{\Gamma}(\mathfrak F(\sigma)c)
 =\bigcup_{v\in\operatorname{supp}_P(c)}
       \operatorname{supp}_{\Gamma}(\llbracket\sigma(v)\rrbracket).
 \tag{3.2}
\]

Here (3.2) is a statement about this free Gray evaluation and these
ordered globular contexts. It is not a support-reflection assertion for
an arbitrary strict functor.

**Proof.** Write \(P=\Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_m\).
The images of its outer objects are nondecreasing: each consecutive
pair is joined by a declared one-variable, and a reverse target hom is
empty. Thus every source suspension interval maps to a consecutive
block of target intervals. Different such blocks have disjoint
interiors; some blocks can be empty.

For each block the assignment determines a strict native functor

\[
 f_j:\nu\lambda\Theta_j\longrightarrow\nu K_{\text{block }j}.
\]

On a declared generator this functor has value
\(\llbracket\sigma(v)\rrbracket\). The strict Gray evaluation on
the whole crossing hom is the tensor of these functors followed by
the literal concatenation of the consecutive blocks. Empty blocks
are tensor-unit factors.

For a tensor atom \(e=\langle b_1\otimes\cdots\otimes b_m\rangle\),
project its image to the \(j\)-th target block. Tensor naturality
and (2.6) identify this projection with
\(f_j\langle b_j\rangle\). By (2.4), the support of the image of
\(e\) is exactly the union of the supports of these values. This is
(3.2) for \(e\), including the declared faces of the \(b_j\).
Indeed \(f_j\) sends every declared globular face of \(b_j\) to
the corresponding strict face of \(f_j\langle b_j\rangle\);
the support of such a face is already included in the support of
that value. Adding all the variables in the source globular closure
therefore does not enlarge the right-hand union in (3.2).
For an empty block the value is an identity at its outer object; that
object is already retained at the adjacent block boundary, or is the
sole object if all blocks are empty.

An arbitrary \(c\) is a finite native composite of tensor atoms.
Apply (2.3) in source and target and use preservation of composition.
This proves (3.2). The same argument applies to a subinterval of the
outer object lists and to their endohoms. ∎

#### 4. Raw L dependency support is reflected

Let \(\operatorname{dep}_\Gamma(t)\) be the set of context variables
in the actual raw expression for \(t\), closed under variables in
their declared types. A head application retains its entire actual
substitution tuple. No quotient by a semantic equation is taken.

**Support-reflection theorem.** For every raw L term in a context (3.1),

\[
 \operatorname{dep}_\Gamma(t)
 =\operatorname{supp}_\Gamma(\llbracket t\rrbracket).
 \tag{4.1}
\]

This includes the actual inverse and cancellation constructors.

Use simultaneous induction on the finite formation derivations of
heads, terms, and invertibility judgments.

* A variable has its globular variable closure on both sides of (4.1).
  A zero-term is a zero-variable and satisfies the same statement.
* For an operation head, its strict value is the total Gray cell of
  its arity. This cell has all the arity variables in its context
  support. Indeed each ordinary pasting factor's total cell is a
  composite of all its declared atoms, and (2.3) gives its full
  support. Projection of the total Gray cell to a factor is that
  factor's total cell, so (2.4) gives the assertion for the full arity.
* For a coherence head, either boundary term uses every arity variable
  by the head rule. Its already established instance of (4.1) says
  that the common strict boundary has full arity support. The strict
  identity on that boundary has the same support. Therefore every
  admitted head has full strict support in its own arity. This also
  implies that its outer endpoints are the first and last objects of
  the arity: a strict cell in a proper outer subinterval cannot have
  all outer objects in its support.
* For an application \(H[\sigma]\), apply (3.2) to the strict value
  of its generic head. Its full support gives the union over every
  argument of \(\sigma\). The inductive hypothesis on these proper
  arguments identifies this union with their raw dependencies. That
  is exactly the dependency set of the written application and its
  actual type.
* An inv term in an unmarked context has a strict identity as its
  image. This follows simultaneously from the inv rules. COH gives
  an identity. For INV-fac, the positive-degree identity factor has
  zero highest chain, so the mixed cell has zero chain in its stated
  dimension. For OP-inv the highest chain is a positive sum of the
  images of the top atoms, all zero by the premises. For INV-obj the
  underlying one-cell path is a composite of identity paths. The
  destructor rules then take an identity to its identity inverse and
  identity cancellation. There is no marked-variable case.
* Consequently the strict images of \(t^{-l}\), \(t^{-r}\),
  \(\lambda_t\), and \(\rho_t\) all have the context support of
  the strict identity underlying \(t\). Their raw dependencies are
  the dependencies of the actual operand \(t\) and its type.
  These agree by the induction hypothesis. The left and right
  inverse terms remain distinct raw terms; no destructor equation
  is used.

The simultaneous induction is on derivations, rather than only on
output dimension: a coherence head's boundary terms and an inv rule's
premises are already formed. Thus neither a generic head with an
identity image nor a destructor introduces an exception to (4.1). ∎

**Strengthening consequence.** If the dependencies of a term are in a
globular variable subcontext, its same raw expression and actual type
are derivable over that subcontext. Replay the constructor derivation;
all substitution arguments and all inv premises still have their
variables available. In particular, the restriction preserves each
actual destructor operand and the separate left/right package.

#### 5. Sphere factors force one-face factorization

Write \(S^m=\partial D^{m+1}\), with \(S^{-1}\) empty. For
\(m\geq0\), every cell of \(\nu\lambda S^m\) is an iterated
identity on one of its globular generators. To check this directly,
the only nonidentity generators in degree \(j\) are the two parallel
globular generators in that degree. The \(i\)-target and
\(i\)-source of any two generators of dimension greater than \(i\)
are the distinct positive and negative \(i\)-generators. Therefore
no composition of two nonidentity generators at dimension \(i\) is
defined. All defined compositions reduce to units. Atomic generation
proves the assertion.

It follows that the support of a strict cell of \(\nu\lambda S^m\)
lies in the globular closure of one generator. In particular, it lies
in one of the two top globe faces \(D^m\hookrightarrow S^m\).
For \(m=0\), this means one of the two zero-generators.

Now let each parameter factor \(X_i\) be a globe or a sphere, and
let \(t\) be a raw L term from the first to the last outer object of
\(\Sigma X_1\vee\cdots\vee\Sigma X_k\). Project its strict image
to each sphere factor. By (2.4), the variables of that factor in the
strict support of \(t\) lie in one top globe face. By (4.1), its raw
dependencies lie in that same face. Select such a face independently
for every sphere factor, retaining the globe factors. Strengthening
then factors \(t\), with its actual type, through the resulting
polydisc.

If one factor is \(S^{-1}\), the crossing strict hom is empty.
Soundness then implies that there is no raw term in this hom. This
handles the disjoint zero-face intersection of \(D^1\).

#### 6. Intersections and the native induction

A finite intersection of literal globe faces is a globe, a globe
boundary sphere, or empty. Intersections of polydisc parameter faces
are formed coordinatewise. Literal variable inclusions are injective
on raw terms, including full head labels, substitution tuples, and
destructor constructors. Therefore a term in an intersection of face
homs has its dependencies in their common variable subcontext.
Section 5 factors it through one common lower polydisc. This proves
the intersection theorem of Section 1.

Suppose \(r_E,a_E\) have already been chosen on all proper parameter
faces \(E\) of \(\Delta_{\mathbf d}\), compatibly with their
proper polydisc faces. For a raw term \(t\) in two face homs
\(U_E,U_F\), choose the common lower polydisc \(G\) supplied by
the theorem, and write \(t=\iota_{G,E}(t_G)=\iota_{G,F}(t_G)\).
Then, with the displayed inclusions into the full polydisc understood,

\[
 r_E(t)=r_G(t_G)=r_F(t),\qquad
 a_E(t)=a_G(t_G)=a_F(t).
 \tag{6.1}
\]

The second equality is equality of full native cylinder records,
because the earlier face compatibility was equality of native maps
to \(R(U)\). It does not assert equality only of their principal
fields.

The union of the face homs is a native subcomputad: a nonnative raw
root, or a destructor root, in that union has all of its native
attaching terms in the same face hom. The accepted free native-root
parse gives this statement generator by generator. Equation (6.1)
provides a single well-defined native map on this union.

The designated tensor-basis subcomputad meets a face hom in exactly
the basis subcomputad of that face. Each selected basis generator is
a fixed mixed atomic raw head applied to its literal factor variables
when there are at least two factors. For one factor it is the
original declared variable itself; a unary native G head is not used
as a substitute basis generator. For an empty tuple use the chosen
point identity basis. In each case its
dependency closure is the product of those factor closures. Thus it
lies in the face precisely when those variables do. The retractions
agree with the identity on these intersections. A face-compatible
native identity-cylinder map on the basis is selected once, by SSC
on each tensor atom's own polydisc closure. Its proper-face data were
already selected in lower total parameter degree.

The union of the proper-face subcomputads and the designated basis
therefore has consistent prescribed maps. The two relative extension
arguments in `r6-polydisc-normalizers.md` now apply:

1. Lift through \(W(K_{\mathbf d}^{w})\to\nu K_{\mathbf d}\)
   to extend the retraction, fixing that entire union.
2. Extend the full cylinder map on each remaining native computad
   generator, retaining its actual lower cylinder records, using
   unmarked-pasting FULL in \(\Delta_{\mathbf d}\). Equivalently,
   use the relative endpoint trivial fibration for
   \(U_{\mathbf d}\to\nu K_{\mathbf d}\).

The induction is on total parameter dimension for the face data, then
on native generator dimension for each extension. Each lower
polydisc in (6.1) has already been treated. No filler is chosen over a
sphere context, and no arbitrary-substitution naturality of the
retraction is asserted.

This proves the face-compatible polydisc normalization statement,
subject exactly to the native parsing, SSC, unmarked-pasting FULL,
and native cylinder lifting premises used in the surrounding R6 work.
It does not by itself prove the global controlled-syntax normalization
or HR.

---

## Appendix A19

**Source note:** `r6-polydisc-normalizers.md`.

### Face-compatible normalization on the polydisc family

#### 1. Statement and scope

For a finite ordered tuple of nonnegative dimensions d, let

\[
 \Delta_d=\Sigma D^{d_1}\vee\cdots\vee\Sigma D^{d_k},
 \qquad K_d=D^{d_1}\otimes\cdots\otimes D^{d_k}.
\]

Fix the two extreme ambient endpoints. Let U_d be the native weak
category of all raw L terms in that hom. It is a free native computad
algebra, and its strict interpretation

\[
 \pi_d:U_d\longrightarrow\nu K_d
\]

is a globular trivial fibration by R6 unmarked-pasting FULL. Choose
the compatible weak tensor-basis presentations K_d^w and their
literal native inclusions j_d:W(K_d^w)->U_d using the selected atomic
G heads with their actual native tensor boundaries.
Here a one-factor tensor uses the original declared globe variables
as its basis generators, not a unary native operation head applied to
those variables. With two or more factors the selected mixed atomic
G instances are nonnative raw roots and are native computad
generators. If the empty tuple is included, its basis is the chosen
point identity term. These conventions are necessary for j_d to be
a literal native-computad inclusion and for the equation r_d j_d=1.

There are choices of native maps

\[
 r_d:U_d\longrightarrow W(K_d^w),
 \qquad r_dj_d=1,
\]

and full native reversible-cylinder maps

\[
 a_d:U_d\longrightarrow R(U_d),
 \qquad d_0a_d=j_dr_d,\quad d_1a_d=1,
\]

compatible with all literal proper parameter-globe face inclusions.
Their strict cylinder image is the identity cylinder of pi_d.

This is only face compatibility at this stage. It is **not** an
assertion that r_d commutes strictly with arbitrary L substitution.

#### 2. The relative native-computad construction

Construct the system in increasing sum of the parameter dimensions,
retaining the already chosen maps on every proper parameter face.
For dimension-zero factors, use the chosen strict tensor-unit
inclusions and the corresponding face-free base choices; the tuple
length and actual outer endpoints remain part of the index.

Literal parameter-face relabelling is injective on raw L terms.
For two such face subcontexts, their images intersect in the terms
whose variable substitutions lie in their common face subcontext.
An opposite-face intersection can have a sphere parameter factor;
it need not itself be a polydisc. The intersection theorem proved in
`r6-polydisc-face-intersections.md` shows that every individual raw
term on that intersection, with its actual type and destructor data,
factors through one common lower polydisc. The proof uses full-tableau
support reflection and factor augmentations, and uses no fullness on
sphere contexts. Thus the old face maps agree on every intersection
by their already imposed compatibility with lower polydisc faces.
The native raw-root parse then shows that the union of the face homs
is a native subcomputad of U_d.
Its union with the designated tensor-basis generators is again a
native subcomputad: each basis generator has its actual native
boundary in the previously chosen basis generators.

On this union prescribe r_d to be the old r on a proper parameter
face, and the identity on the designated basis. These prescriptions
agree at their intersections. The target map

\[
 W(K_d^w)\longrightarrow\nu K_d
\]

is a globular trivial fibration by native SSC. The relative native
computad lifting property extends r_d to all of U_d, with the
specified strict image. This gives the displayed retraction.

Next construct a_d on the native computad generators, in their
output dimension. On the proper parameter-face subcomputads use
the already chosen cylinder maps. On the basis computad choose a
native cylinder map from j_d to itself, recursively on its basis
variables: its lower cylinder records are the actual native
evaluations of the previously selected basis records. Native SSC
supplies the remaining identity-image principal field. This is a
strict native map out of the free basis computad; it does not assume
that the globular identity-cylinder operation is a strict algebra
map on an arbitrary native algebra.

For each remaining raw native-computad generator t, its two endpoint
terms j_dr_d(t) and t have the same strict cell. All its lower
cylinder fields have already been specified, including any proper
parameter-face requirements. Their strict images are the prescribed
identity-cylinder fields. Unmarked-pasting FULL in Delta_d fills
the remaining principal field with its actual weak type. The
identity-image marking criterion makes it invertible. The native
free universal property extends the assignment to a_d.

No normalizer cell is recursively normalized while it is being
chosen. The map r_d was defined on every raw term first. The later
principal cells of a_d are therefore already in the domain of r_d.
All individual choices are finite terms.

#### 3. Consequence for uniform polydisc structural families

Let F_d be a globular family of actual selected L polydisc records,
with strict images the stated tensor maps or their stated identity
comparisons. Then

\[
 j_dr_d(F_d)\rightsquigarrow F_d
\]

is its selected native-basis normalization, with the full proper
parameter and lower cylinder fields retained. Since a_d is a native
map and the maps are parameter-face compatible, this is again a
uniform polydisc record family. Its principal cells themselves have
normalizers obtained by applying the same already chosen r_d and
a_d; choosing those normalizers does not change the previous ones.

The uniform-family slot theorem can therefore control F, its
normalizer, and all the retained higher polydisc records
simultaneously. It supplies their action on actual input cylinders
and their coherence with native input substitutions. The output of
r_d is an actual finite native W-word in the tensor-basis variables.

This applies to polydisc association, unit, and subdivision records,
including their polydisc higher coherence and normalization records.
It does **not** declare an arbitrary filler over a fixed non-globe
native arity Theta controlled in that Theta-shaped input. The
native delta_H records use the gauge and anchored-record theorems
for that direction.

---

## Appendix A20

**Source note:** `r6-uniform-strong-slabs.md`.

### From controlled native slot action to strong-cylinder action

#### 0. Scope and marking

This note supplies the outer-leg step for the controlled standard
calculus. Its inputs are the native uniform-family slot theorem, the
actual left and right grid transports, and the face-compatible uniform
polydisc record system. It does not identify native slot action in a
fixed hom with a strong transformation between different outer objects.

Every identity-image term u of ambient degree at least two over an
unmarked original pasting arity Delta has an inv derivation. Indeed,
include it as u^- in C_str(Delta). Its image under the given diagonal
substitution r is u. The R6 cylinder marking criterion therefore gives
u^- inv, and substitution by r gives u inv. This argument applies to
the generic normalization, balancing, and higher comparison fields
below. The ambient one-dimensional point identities are chosen
coherence-case identity heads and are inv directly.

#### 1. The uniform record data

Let F be a uniform family on the ordered polydisc arities

\[
 \Sigma D^{d_1}\vee\cdots\vee\Sigma D^{d_m}.
\]

Its value may be a tensor grid or a finite rectangular record between
such grids. Its actual globular and parameter faces are specified. All
native-head compatibility records and their higher diagrams are the
ones retained by the uniform-family theorem. The following construction
is simultaneous for these families; it does not invoke strong action
of a higher comparison family in order to construct strong action of F.

For each cut between consecutive inputs, choose a full balancing record
between the two actual families

\[
\begin{split}
 F(\ldots,G(a,h),b,\ldots),\\
 F(\ldots,a,G(h,b),\ldots),
\end{split}
\tag{1.1}
\]

where h has native degree zero. At the two ends choose the analogous
records comparing

\[
 G(F(\mathbf x),h)\quad\hbox{with}\quad
 F(x_1,\ldots,G(x_m,h))
\tag{1.2}
\]

and

\[
 F(G(h,x_1),x_2,\ldots,x_m)\quad\hbox{with}\quad
 G(h,F(\mathbf x)).
\tag{1.3}
\]

For record-valued F, these equations specify full records, including
the action of G on all their fields; they do not specify only a top
cell. Left whiskering uses the proved left-time transposition, and
right whiskering uses the right grid flattening.

The generic context for (1.1) inserts a suspended D^0 at the selected
cut. It is still an unmarked globular pasting context. In its strict
hom, D^0 is the tensor unit. Both substitutions into F induce the
same strict functor after the fixed associative identifications of the
ordered tensor factors. This is an equality of ordered maps and uses
no Gray symmetry. Thus the two strict values agree. The same argument
applies to (1.2) and (1.3).

Unmarked L FULL selects the next principal comparison at its actual
weak boundary. Induction on parameter-face degree and record degree
retains all previously selected faces. The polydisc face-intersection
theorem ensures that two prescriptions on opposite parameter faces
agree on their intersection. The selected balancing record is inv by
Section 0. Add its native-head compatibility and finite higher records
to the same uniform family system. Those generic contexts replace
parameter globes by ordinary native pasting arities and remain
unmarked L pasting contexts.

Consequently the uniform-family slot theorem supplies native cylinder
action on all these balancing families. No naturality of an arbitrary
unannotated filler over a nonpasting context is assumed.

#### 2. The ordered paste

Take a generic strong cylinder for the polydisc input. Write its outer
legs as h_0,...,h_m. The leg h_i is not assumed invertible. The track
of the i-th positive-dimensional input, together with its proper
tracks, is a full reversible native cylinder

\[
 \gamma_i:G(x_i^-,h_i)
       \rightsquigarrow G(h_{i-1},x_i^+)
\tag{2.1}
\]

in the hom from the (i-1)-st minus object to the i-th plus object.
The inverse and cancellation fields in this cylinder are the actual
separate fields furnished by DES. The fixed bracketing convention is
retained through the native retyping records from the slab theorem.

Start at the full right-whiskered record

\[
 G(F(x_1^-,\ldots,x_m^-),h_m).
\]

Use (1.2) to reach F with its last input G(x_m^-,h_m). Apply the
native slot action of F to the **given** cylinder gamma_m, leaving
all other inputs fixed. This yields F with last input
G(h_{m-1},x_m^+). Use the balancing record (1.1) to move h_(m-1)
to the end of the preceding input. Continue with gamma_(m-1), and
then with the remaining inputs in decreasing index order. At every
stage the minus inputs are a prefix, the plus inputs are a suffix,
and the intervening leg is at their common cut.

After gamma_1, use (1.3). The resulting full reversible native
cylinder has the actual endpoints

\[
 G(F(\mathbf x^-),h_m)
 \rightsquigarrow
 G(h_0,F(\mathbf x^+)).
\tag{2.2}
\]

This is the required outer-leg geometry. In particular, the proof
has not reversed h_i, cancelled h_i, or permuted h_i past another
Gray factor. Only the positive-dimensional tracks (2.1) and the
identity-image balancing records are reversed when the chosen
orientation requires it.

For primitive atomic G, (1.1)--(1.3) are its actual associativity,
unit, and subdivision comparisons. The same paste applies to a
selected polydisc normalization family and to its complete higher
records because their native slot action was constructed with the
endpoint families retained.

#### 3. Exact proper tracks

Construct the system by globular record degree. A lower field of the
paste in Section 2 is the same ordered paste on the corresponding
proper parameter or globular field, followed by the explicitly
written native evaluations of its boundary words. The uniform
family's native-head compatibility compares those evaluations with
the already selected action on the written native boundary terms.
The balancing system has the corresponding lower compatibility
records by construction in Section 1.

Retain these comparisons, including their lower fields, and apply
the native full-record retyping theorem. Its q-map fixes both actual
endpoint terms while replacing the lower cylinder fields by the
prescribed compatible lower fields. Keep the entire q-lift record.
Thus the final principal field of (2.2) has the stipulated written
track type, whose proper tracks are precisely the earlier chosen
tracks. Merely identifying the strict images of the two boundary
pastes would not justify this step.

The relative version applies when an endpoint or a proper record
already has action: use the relative uniform-family theorem at that
specified matching boundary before the retyping. It retains that
action. An already controlled G expression is therefore not assigned
a new action merely because it receives an additional auxiliary name.

#### 4. Composition, units, and higher records

For two composable strong cylinders, expand their directly selected
track and the paste of their separately selected tracks by Section 2.
The two original i-th slabs do not initially lie in the same native
hom. Right-whisker gamma_i^(01) by h_i^(12), and left-whisker
gamma_i^(12) by h_(i-1)^(01), using the proved right and left grid
transport. The balancing records align their actual middle endpoints.
Their native paste now lies in the hom from the (i-1)-st time-zero
object to the i-th time-two object. Compare it with the direct slab
whose outer legs are the written composites h^(01);h^(12), using the
selected two-degree-zero-parameter diagrams and their full native
retyping. This places every use of native time fusion in a single
actual hom; the original slabs are not directly concatenated.

Their comparison is built from the following specified records:

1. native slot-action composition at each spatial input;
2. native cylinder fusion, with its actual brackets;
3. the native slot action of a balancing record when its inputs change;
4. the chosen generic associativity and unit diagrams of the balancing
   records, selected over the unmarked context with the corresponding
   consecutive degree-zero leg parameters.

All four records have literal endpoint restrictions. Proper fields of
their paste are the comparisons already constructed in lower record
degree. The cubical matching and full retyping maps then retain the
previous direct and pasted tracks as their actual endpoints. This
constructs the desired comparison without asserting that arbitrary
parallel reversible paths are comparable.

Repeat at each finite comparison degree. A new generic balancing
diagram has equal strict images by the same ordered tensor-unit
calculation as in Section 1, so unmarked FULL supplies its prescribed
generic value. The uniform slot theorem controls its substitutions.
Native rectangular fullness supplies the time-fusion diagrams, and
the relative endpoint map of the retained q-lift supplies the next
comparison of actual retyping records. No step calls a same-degree
strong-action assertion for a new family. The simultaneous data are
the already established native actions on all uniform families.

The empty string and identity input cylinders give the unit
comparison by the identical construction using the selected native
unit records. Thus composition coherence includes coherent units;
it does not assume a strict identity-cylinder algebra section.

#### 5. Substitution and conclusion

The balancing families, native slot operations, and retyping records
are fixed at their generic arities. An actual use substitutes the
entire record. If a local native rectification was recomputed on a
different free input computad, its comparison with the substituted
generic rectification is the established same-family comparison,
with both actual endpoint records retained.

This proves strong-cylinder action for the selected primitive G and
uniform structural families, including their complete anchored
records, as actual L records with generic substitution. This construction
does not depend on fullness of the later standard calculus. To use
these records as formal constructors in that calculus, their paired
annotations must also be retained under ordinary substitution. The
contextual paired-extension and common-alias normalization results
address that additional syntactic closure requirement. This note
supplies the outer-leg assembly and does not substitute it for that
requirement.

#### Dependencies

* `r6-uniform-family-slot-induction.md` and
  `r6-pasting-parameter-grid-action.md`: native slot action with the
  specified native compatibility system.
* `r6-left-grid-and-slab-audit.md`: left and right transport of the
  actual slab (2.1), without Gray symmetry.
* `r6-polydisc-face-intersections.md` and
  `r6-polydisc-normalizers.md`: compatible parameter faces.
* `r6-native-retyping-audit.md`,
  `r6-cubical-matching-fibrations.md`, and
  `r6-cubical-family-rectification.md`: full prescribed-face retention.
* `r6-native-cylinder-fusion.md` and
  `r6-rectification-comparison-and-genericity.md`: coherent native
  fusion and comparison of actual rectifications.

---

## Appendix A21

**Source note:** `r6-one-pasting-block-transport.md`.

### Transport of one native-pasting compatibility block

#### 0. Exact scope

Let F be one of the selected uniform polydisc families. F may be
record-valued; all its actual endpoint, globular, parameter, and finite
rectangular fields are retained. Fix a native head

\[
 H:\Theta\longrightarrow D^n
\]

in one parameter position i, where Theta is its original ordinary
globular pasting arity. Write

\[
 \delta_H^F:
 H_{\mathrm{grid}}(F(\boldsymbol\sigma,-))
 \rightsquigarrow F(H[\boldsymbol\sigma],-)
 \tag{0.1}
\]

for the selected native-H compatibility, including its complete proper
records. The arguments of sigma form a Theta-shaped native diagram.
The other arguments of F are globe parameters.

**Theorem.** The actual selected record (0.1) has:

1. joint native cylinder action on the entire Theta-shaped argument
   diagram and on any finite selection of the other globe inputs;
2. strong-cylinder action with arbitrary unmarked outer object legs,
   retaining the preselected actions of both endpoint families of
   (0.1), and coherent with composition, units, substitution, and the
   retained proper records.

This theorem uses no strong action of
\(\delta_H^{B_F}\), where \(B_F\) is a balancing family. It uses
that record's values and native actions, which are supplied by the
native part of this theorem applied to the polydisc family \(B_F\).

The theorem concerns **one native-pasting input block**. It does not
assert action of an independently selected record with two native
pasting blocks, such as an arbitrary mixed \(\kappa_{H,K}\), unless
that record has an additional previously established anchor.

#### 1. Inputs fixed before the construction

Use the following established data.

* Uniform polydisc families have native slot actions, their selected
  native-head compatibility systems, and all retained native
  substitution diagrams. A fixed ordinary pasting parameter is
  permitted as an inactive parameter. The relative cubical version
  retains prescribed endpoint and proper-face actions.
* Every such F has the actual polydisc balancing families used by its
  ordered strong-cylinder sweep: the two end balancing records and
  each internal cut balancing record. Their endpoint families are
  the specific composite expressions in F and primitive G.
* The native-H compatibility of a balancing family is selected **at
  those endpoint systems**. The endpoint compatibilities of a
  composite expression are the pastes of the previously specified
  F and G compatibilities and native fusion records. They are not
  independently reselected equal-image fillers.
* Native rectification, its gauge action on the actual selected
  compatibility, full-record retyping, and relative finite cubical
  rectification are available.
* Primitive left and right whiskering grids, their native-head
  compatibilities, native time transpositions, and their full fusion
  records are fixed.

The balancing family and its native-H compatibility can be selected
with these endpoint systems by unmarked-pasting FULL in their generic
arities. The arity of the latter replaces the relevant globe by
Theta and retains the inserted degree-zero leg factor. Its proper
record fields are fixed first. The equality of its strict maps is
the ordered tensor-unit calculation in
`r6-uniform-strong-slabs.md`. This selection gives a value and native
compatibility data; it does not presuppose the strong action being
proved here.

The closure includes the polydisc higher diagrams of the balancing
families. For each such diagram its native-H compatibility is likewise
selected at its actual previously fixed endpoint systems.

#### 2. Native action in the whole Theta assignment

First fix actual reversible native cylinders in k of the other globe
inputs. The uniform slot theorem has already applied those k
cylinders to F and to (0.1), with Theta inactive. As the i-th input x
varies in a free native input algebra X, the result is a globular map

\[
 F_{\boldsymbol\gamma}:X\longrightarrow M,
 \tag{2.1}
\]

where M is the native algebra encoding the original record directions
and the k new time directions. Its actual native-H compatibility is
the already selected k-slot action on \(\delta_H^F\). Denote this
complete compatibility record by \(\Delta_H\).

Rectify (2.1), relative to the existing proper cube and parameter
faces. This gives a strict native map Q and full records

\[
 \eta_x:Q(x)\rightsquigarrow F_{\boldsymbol\gamma}(x),
\]

\[
 k_{H,\sigma}:
 R_H(\boldsymbol\eta_\sigma);\Delta_H[\sigma]
 \rightsquigarrow\eta_{H[\sigma]}.
 \tag{2.2}
\]

All records in (2.2) have the same actual Delta system supplied by
the k-slot construction. The relative finite cubical theorem retains
the already selected endpoint and proper-time-face rectifications
and their anchors.

For a Theta-shaped compatible tuple of reversible cylinders
\(\boldsymbol\alpha\) in X, with endpoint diagrams
\(\sigma_0,\sigma_1\), set

\[
 T(\alpha)=\operatorname{rev}(\eta_{d_0\alpha});
             R(Q)(\alpha);\eta_{d_1\alpha}.
 \tag{2.3}
\]

Solving (2.2) for its actual Delta field, using the selected inverse
and cancellation records, gives

\[
 \Delta_H[\sigma]
 \rightsquigarrow
 \operatorname{rev}(R_H\boldsymbol\eta_\sigma);
 \eta_{H[\sigma]}.
 \tag{2.4}
\]

Substitute (2.3)--(2.4), distribute native head evaluation over time
pasting, and cancel the adjacent actual eta/reverse-eta pair. Strict
native functoriality gives

\[
 R_H(R(Q)\boldsymbol\alpha)
 =R(Q)(R_H\boldsymbol\alpha).
\]

The resulting full comparison is

\[
 R_H(T\boldsymbol\alpha);\Delta_H[\sigma_1]
 \rightsquigarrow
 \Delta_H[\sigma_0];T(R_H\boldsymbol\alpha).
 \tag{2.5}
\]

This is the action of the **actual** compatibility record on the
whole Theta assignment. It is the gauge proof of
`r6-structural-record-transport.md`, Section 1, in the native target M.
In particular, Theta is no longer being treated merely as an inactive
parameter: equation (2.5) explicitly varies all its assigned variables
through their compatible cylinders.

Every proper Theta-variable field of (2.5) is the corresponding
already retained field of (2.2), native fusion, and the actual
cancellation package. The full-record retyping keeps these fields
and the endpoint identity records literally. Applying the construction
relative to the proper cube matching map retains the k-slot actions
already chosen at the two Theta endpoints and the lower-slot actions
on every proper time face. Thus it gives joint action, not a collection
of unrelated one-variable actions.

Higher composition and substitution comparisons follow by expanding
the same gauge words. The remaining diagrams are native fusion and
actual package diagrams, or comparisons of retained lifts over their
specified base diagrams. Their full relative lifting theorems retain
both actual endpoint records. Changes of rectification use the
comparison theorem for the same original F and Delta system.

This proves item 1 of the theorem simultaneously for every polydisc
family F, including every balancing family and every selected
polydisc higher balancing diagram. No strong action has entered the
argument.

#### 3. The native-H slab at the distinguished spatial position

Consider a strong cylinder on the actual input arity

\[
 \Sigma D^{d_1}\vee\cdots\vee\Sigma\Theta
 \vee\cdots\vee\Sigma D^{d_m},
 \tag{3.1}
\]

with outer legs \(h_0,\ldots,h_m\). At position i, put

\[
 R_i(x)=G(x,h_i),\qquad L_i(x)=G(h_{i-1},x).
\]

The given tracks of the Theta variables form a full Theta-shaped
tuple of reversible native cylinders

\[
 \boldsymbol\alpha:
 R_i(\boldsymbol\sigma^-)
 \rightsquigarrow
 L_i(\boldsymbol\sigma^+)
 \tag{3.2}
\]

in one actual native hom. Every component includes its complete
proper-variable fields and its actual separate DES package.

The designated native-H strong slab is the following full paste,
with the fixed native frame retyping:

\[
\begin{aligned}
 R_i(H[\sigma^-])
 &\xrightsquigarrow{\operatorname{rev}\delta_H^{R_i}}
 H_{\mathrm{grid}}(R_i\boldsymbol\sigma^-)\\
 &\xrightsquigarrow{R_H(\boldsymbol\alpha)}
 H_{\mathrm{grid}}(L_i\boldsymbol\sigma^+)\\
 &\xrightsquigarrow{\delta_H^{L_i}}
 L_i(H[\sigma^+]).
\end{aligned}
 \tag{3.3}
\]

This formula may be chosen as the native-head strong action when
fixing the base conventions. If another already selected convention
is used, its full retained comparison to (3.3) is part of the native
frame data and is inserted here. In either case the actual prescribed
proper tracks are retained by the native relative retyping.

No \(h_j\) is inverted in (3.3). The only reversed record is the
invertible native-head compatibility of right whiskering.

#### 4. Commute H past the ordered F sweep

Let \(A_H=H_{\mathrm{grid}}(F(\boldsymbol\sigma,-))\) and
\(B_H=F(H[\boldsymbol\sigma],-)\) be the actual endpoint
families of (0.1). Their strong actions are fixed: use the native-H
action and the given strong action of F for \(A_H\), and the
ordered F sweep with the slab (3.3) for \(B_H\).

Expand these two strong tracks using the right-to-left sweep of
`r6-uniform-strong-slabs.md`. Compare the expansions by moving the
H evaluation past each successive step. The required local record
is determined as follows.

| Step of the F sweep | Full comparison used when H is moved past it |
| --- | --- |
| A native slot action at position j different from i | The native action of \(\delta_H^F\) in the j-th globe input, with the entire Theta assignment retained. |
| An internal cut balancing record \(B_F\) | Its selected compatibility \(\delta_H^{B_F}\), evaluated with its specified composite endpoint compatibility records. |
| Either end balancing record | The same native-H compatibility of that polydisc end family, including the specified left/right G compatibility fields. |
| The action in position i | The whole-Theta gauge square (2.5), applied to (3.2), together with the native composition comparisons for the three pieces of (3.3). |
| A native reassociation, unit, time transposition, or frame correction | Its fixed full native comparison, followed by the corresponding anchored retyping record. |

The balancing row is the key typing condition. If the leg is moved
through position i, one endpoint of \(B_F\) is an expression such
as \(F(\ldots,G(x,h),\ldots)\). Its specified native-H
compatibility is the composite of the selected G compatibility and
the selected F compatibility. Thus the boundary of
\(\delta_H^{B_F}\) includes exactly the
\(\delta_H^{R_i}\) or \(\delta_H^{L_i}\) field appearing in
(3.3). When the local squares are pasted, these are their common
actual edges. Equality of strict images is not used to identify
them.

The comparison at position i is a native comparison in the one hom
of (3.2). All other slots at that point are fixed actual input cells:
a minus prefix and a plus suffix. Equation (2.5) therefore has the
required argument type. Before and after this position, the first
row of the table transports the actual Delta record through the
other slot changes. At each balancing junction the second or third
row changes the written grouping while retaining that record's
actual endpoints.

Pasting these finitely many full local records gives a candidate
strong track of (0.1). Its two comparison endpoints are exactly the
chosen strong tracks of \(A_H\) and \(B_H\), after inserting the
specified native fusion records; its opposite edges are the full
right- and left-whiskerings of the actual endpoint instances of
\(\delta_H^F\). It therefore has the required outer-leg
orientation.

All records \(\delta_H^{B_F}\) in this paste are used as actual
values. When another input-cylinder direction is present, use their
native action from Section 2. Their strong action is not used.

#### 5. Literal proper fields

Construct the strong comparison by globular record degree, retaining
the previously selected proper comparisons. A restriction of the
candidate in Section 4 is the same finite local comparison diagram
on the corresponding lower Theta term, globe face, or record face,
with its written native evaluations. The native substitution records
and the endpoint-fixed compatibility records in Section 1 give the
full comparison from that restriction to the selected lower field.

These comparisons are assigned once on the complete proper matching
diagram. Their intersections are the restrictions of the same earlier
full records. For the Theta-shaped assignment, use its finite gluing
along declared globular-variable faces; this is precisely the
H_Theta matching construction. For independent time and record
directions use the actual finite cube matching maps.

Let p be the resulting native matching equifibration. The concrete
candidate c and the just described full base comparison beta give
an actual target point of

\[
 q_p:R(C)\longrightarrow C\times_{D,d_0}R(D).
 \tag{5.1}
\]

The globular trivial-fibration lift replaces the candidate's lower
fields by the prescribed ones and retains both actual endpoint
records. Keep the complete lift, including c and beta. This is the
full-record retyping theorem; it is not an attempt to fill a cube
from an arbitrary boundary.

Thus the chosen strong track of \(\delta_H^F\) has exactly the
previously prescribed proper tracks and the preselected strong
actions of its two endpoint families.

#### 6. Strong composition and higher coherence

For composable strong cylinders, their variable slabs initially lie
in different native homs. First left- or right-whisker them by the
other cylinder's outer legs to put them in one common hom. The
intermediate values at position i are, with the written grouping,

\[
\begin{aligned}
G(G(x^0,h_i^{01}),h_i^{12})
&\rightsquigarrow G(G(h_{i-1}^{01},x^1),h_i^{12})\\
&\rightsquigarrow G(h_{i-1}^{01},G(x^1,h_i^{12}))\\
&\rightsquigarrow
G(h_{i-1}^{01},G(h_{i-1}^{12},x^2)).
\end{aligned}
 \tag{6.1}
\]

The middle arrow is the fixed balancing record. Only after this
whiskering and rebracketing do native time fusion and (3.3) apply.
This avoids treating slabs in different homs as literally composable.

Expand both proposed strong-composition comparisons by the local
table in Section 4. Their comparison uses:

* the full native gauge coherences of Section 2;
* the native composition and substitution records of the other-slot
  actions;
* native fusion and the actual separate package comparisons;
* the native-H compatibility of the polydisc associativity, unit, and
  higher diagrams of the balancing system;
* the relative endpoint lifts of the retained retyping records.

If a balancing diagram is itself being varied in a whole Theta
assignment, Section 2 applies to that diagram as a polydisc family.
This is still native action. No strong action of its native-H
compatibility is required to construct the next strong comparison.

The same description applies at every finite higher record degree.
The local generic diagrams were fixed before the strong construction;
lower strong comparison records are retained by (5.1), and the next
comparison of full q-lifts is supplied by the relative endpoint map
of that globular trivial fibration. The time-empty and degenerate
versions use the specified native unit records. This proves coherent
strong composition, units, and higher comparison records.

Every generic term and every complete record is fixed at its generic
arity. An actual use is its literal substitution. Comparison with a
recomputed native rectification is the existing same-family
rectification comparison. On the generic strong cylinder, the R6
marking criterion supplies inv derivations for the resulting track
and comparison fields; admissible substitution preserves them.

#### 7. Dependency order

The order used above is:

1. Fix the values and native compatibility data of all selected
   polydisc families, their balancing families, and their finite
   higher balancing diagrams.
2. Construct native slot actions for all those families, with any
   fixed ordinary pasting parameter inactive.
3. Prove Section 2 for all polydisc families simultaneously. This adds
   native action in the whole distinguished Theta assignment using
   the already established native rectification and gauge theorem.
4. Construct their ordered strong sweeps.
5. Construct the strong action of each one-Theta compatibility by
   Sections 3--6, using the native actions from step 3 and the values
   from step 1.

In particular, step 5 for F uses
\(\delta_H^{B_F}\) from steps 1 and 3, not step 5 for \(B_F\).
Increasing a record degree does not introduce a same-stage strong
action assumption. This closes the one-pasting-block scope gap.

#### 8. Interface for the preferred G normalizer

Here is the precise consequence needed by the preferred-expansion
normalization recipe. At a fixed total native input degree, suppose
the entire normalization and compatibility records at lower total
input degree have already been assigned **with their actions**. At
the current degree process the finite preferred native expression
trees in their well-founded order.

For \(t_i=H[\sigma]\), the preferred eta candidate is a native
paste of the smaller eta records with the actual selected
\(\delta_i^G(H)[\sigma]\), preceded by the native source
correction in the output tensor-basis algebra. The theorem above
supplies the action of that actual one-Theta Delta record; it does
not change its preselected action. Native evaluation and fusion
control the other pieces. The proper comparisons required to retype
the candidate are the already fixed lower-total-degree records.
Those can include off-slot compatibility fields, but their actions
are available from that earlier degree.

Consequently the entire base candidate and base comparison of the
preferred q-lift are controlled. The complete anchored-lift transport
theorem controls its actual new eta value **and its whole retyping
record**, retaining the previously chosen proper fields. No action
on a current mixed two-Theta value is needed for this step.

This consequence does not settle a later off-slot upper anchor whose
candidate uses a new mixed \(\kappa_{H,K}\). Nor does it permit a
fresh paired transfer to replace an already fixed one-Theta Delta
action. An anchor to such an already controlled Delta must retain
that target action, as required by clause 2 of the contextual
paired-extension theorem. Any remaining current-degree mixed record
must be installed and controlled by an additional justified paired or
relative construction.

#### Dependencies

* `r6-uniform-family-slot-induction.md`.
* `r6-structural-record-transport.md`, especially the actual-Delta gauge
  theorem and the complete anchored-lift theorem.
* `r6-cubical-family-rectification.md` and
  `r6-rectification-comparison-and-genericity.md`.
* `r6-pasting-parameter-grid-action.md` for H_Theta matching.
* `r6-uniform-strong-slabs.md` and
  `r6-left-grid-and-slab-audit.md` for the ordered sweep and the actual
  left/right whiskering records.

---

## Appendix A22

**Source note:** `r6-common-g-normalization-block.md`.

### One normalization system for all native inputs of G

#### 0. Statement and the records used

**Scope.** Sections 1–6 construct common normalization VALUES and their
exact native compatibility records.  They do not assume joint action
of mixed generic FULL recipes.  The companion
`r6-normalizer-record-action.md` constructs action on the completed
normalizer diagram, including the fixed endpoint actions required by
Section 7 below.  It first closes the VALUE diagram under balancing,
then constructs native action, then performs the strong sweep.  The
common-G value theorem and that companion together supply the controlled
base interface; neither theorem should be cited with the other's step
silently omitted.

Fix an unmarked original pasting arity Delta, an outer interval, and the
finite native tensor-basis algebra

`A = W(K_out^w)`.

Let `J:A -> U` be its native interpretation in the corresponding raw L
hom.  The projection `pi_A:A -> nu K_out` is a globular trivial fibration
by native SSC.  For one spatial factor the basis variables are the
original variables; a unary G head is an ordinary native W head.  For
at least two factors the flat atomic G heads are the designated mixed
basis generators.  The zero interval is handled by the point-arity
result.

The actual n-ary G grid has a fixed generic native-head compatibility
system.  Besides each `delta_i(H)`, this system retains the generic
mixed squares and finite higher native-evaluation diagrams.  For
example, a square for native H in slot i and native K in slot j is
selected over

`Sigma Theta_H wedge Sigma Theta_K wedge (the other suspended globes)`

in the spatial order of those factors.  It has the previously selected
delta records as its actual faces.  It is not selected again after
substitution.  These are precisely the native-evaluation VALUES in the uniform-family
data.  The uniform active-slot theorem controls the other globe slots
while the native pasting parameters remain fixed.  It does not by itself
give joint action in two such native parameters.  A higher field used
in the value recursion refers to this retained generic system; no action
of that higher field is used there.

The theorem below supplies a single family of full records

`eta_t : J(N_t) => G(t_1,...,t_r)`

for native input tuples t.  Every `N_t` is a native term of A.  For every
slot i and native head H it supplies a full square

`R_H(eta_sigma) ; delta_i^G(H)[sigma]`

versus

`delta_i^N(H)[sigma] ; eta_(H[sigma])`.

Both appearances of eta use this same stored family.  The square
retains every proper tensor and native face.  The source comparison
`delta_i^N(H)` and every higher source comparison are native records in
A.  No assertion that N preserves native operations strictly in every
slot is made.  The theorem also supplies the finite higher comparisons
of these squares, their actual packages, and their full anchored
retyping records.

The input needed from the preceding notes is:

* face-compatible polydisc normalizers, now established by
  `r6-polydisc-face-intersections.md`;
* one-slot native rectification with its two-phase substitution records;
* the uniform-family native compatibility data and active-slot theorem;
* native cube/tensor matching maps and full-record retyping;
* the relative finite cubical-family rectification theorem.

There is no invocation below of raw L FULL over the whole original
Delta to obtain a new controlled normalization field.

#### 1. The native source is fixed independently of expansion order

For all native argument tuples choose source terms `N_t` in A in
increasing total input native degree, retaining the choices on all
proper tensor faces.  On a tuple of basis arguments use its own
expanded polydisc closure and the selected polydisc native retraction.
The resulting native word is then included in A.

For any other tuple, its required source and target in A have already
been chosen.  Its strict image is the tensor of the specified strict
input cells.  Native SSC supplies `N_t` at that actual boundary.  This
choice does not refer to a normalization of the raw L term G(t).

Select the canonical native-H comparisons of N in the same way, with
all proper source records fixed.  Continue at each finite coherence
degree.  Every missing source field is a native prescribed-boundary
lifting problem for `pi_A`.  Thus every chosen source comparison is a
finite native expression in A, and is controlled by native action on
the actual basis values.  These choices need not commute literally with
substitution; their native comparison records will be retained.

One can equivalently perform this source selection as finite Reedy
lifting.  For r reversible record directions use

`m_r(pi_A): R^r(A) -> R^r(nu K_out) x_(M_r(nu K_out)) M_r(A)`.

This is a globular trivial fibration.  The target consists of the
specified strict record and the **entire** already selected native
proper boundary, with literal agreement after pi_A.  These are the
actual fields of the lifting problem.  This formulation simultaneously
retains native globular and record-face equations.

#### 2. The common eta family

After inactive point factors have been removed, choose the first input
position whose native argument is not a basis variable.  Write that
argument as `H[sigma]`.  A primitive expansion gives the actual record

`delta_i^G(H): H_grid(G(sigma,-)) => G(H[sigma],-)`.

Use the eta records for its proper native argument tuples and evaluate
the native grid head on them.  Pasting with delta gives a candidate
normalizer whose source is a native expression `Q_t` in A.  In general
`Q_t` is not the previously selected `N_t`.

The already retained lower normalization comparisons specify the full
native source-face comparison from the boundary of `N_t` to that of
`Q_t`.  Its fields belong to A by induction.  Native SSC supplies a full
source correction `rho_t : N_t => Q_t` with those fields.  Paste rho_t
with the candidate.  The target is the actual G(t), and the source is
literally `J(N_t)`.  Full-record retyping retains the already selected
proper eta fields.  Keep the whole retyping record.  The resulting
record is the unique stored choice called eta_t in this construction.

At a basis tuple the normalizer is the face-compatible polydisc record
from Section 1, including its full lower fields.  At an inactive point
factor it is the given point-arity normalizer and the selected unit
record.  Complete point HR, as well as point FULL, is used here.

The recursion measure is the lexicographically ordered pair

`(sum of input native degrees, sum of native head-node counts)`.

A proper tensor face decreases the first entry.  A same-degree
recursive argument of the expanded native head decreases the second.
Finite branching does not affect well-foundedness.  Lower-dimensional
native boundary expressions may have more head nodes, which is why the
first entry is necessary.

This is the two-weak-family form of the one-slot two-phase construction.
Its unretyped formula is

`eta_(H[sigma]) = rev(delta_H^N[sigma]);R_H(eta_sigma);delta_H^G[sigma]`,

with the displayed equality naming the candidate, not a definitional
equality of its final retyped record.  The source weak family N has all
its compatibility diagrams in A; the target weak family G has its fixed
generic diagrams.  In Phase B both systems are retained: the source
side uses the native diagrams in A and the target side the given G
diagrams.  Thus the argument does not apply a theorem requiring strict
F directly to the non-strict N.  Equivalently one can strictly rectify N
inside A in the selected slot, compose its comparison with eta, apply
the established strict-source construction, and retype back to N with
both endpoint records fixed.  At a fixed input degree the eta values
are fixed before their native-substitution comparisons are constructed.
Each required individual record is a finite expression.

#### 3. A native-H square in the preferred slot

If H occupies the first nonvariable slot, its normalizer was constructed
from that very delta_i(H).  The retained source correction and retyping
therefore give the square

`R_H(eta_sigma);delta_i^G(H) => delta_i^N(H);eta_(H[sigma])`.

If the source face produced by the displayed construction is a native
comparison different from the selected `delta_i^N(H)`, compare those
two full source records inside A by native SSC, retaining their proper
faces.  Insert that source comparison before the full-record retyping.
Thus the chosen canonical source record is kept literally.  Neither G
endpoint nor any already stored eta field is changed.

Native substitution within that same slot is the second phase of the
one-slot theorem.  It uses structural induction on the native term in
its original pasting arity, with the generic delta system fixed.

#### 4. A native-H square in a nonpreferred slot

Suppose H is in slot j, while the preferred expansion is a native K in
an earlier slot i.  There are two finite pastes to compare:

1. expand K, apply the already constructed eta records to K's argument
   tuples, and then use the H comparison;
2. use the H comparison first, then expand K and normalize its argument
   tuples.

The generic cross-slot square for `delta_i(K)` and `delta_j(H)` supplies
the middle comparison of these pastes.  Its two native arities are the
original arities of K and H; its later evaluation is literal
substitution.  For every proper K argument, the required H square of
eta is already available: its native input tuple is smaller in the
measure of Section 2.  Apply the native K grid evaluation to those full
squares, paste with the generic cross-slot square, and use native
cylinder fusion.  Insert the retained source corrections rho at the
ends.

This gives a concrete candidate whose two eta edges are exactly the
previously constructed eta values.  The candidate's native source edge
is a finite expression in A.  Native SSC compares it with the selected
canonical source edge `delta_j^N(H)`, at the prescribed proper source
records.  Pasting that comparison and applying the relative retyping
of Section 5 gives the required H square.

No new copy of G(t) has been selected in this step.  Every G(t) entry is
the stored forward alias of Section 2; every eta edge is the stored
normalization record of Section 2.  The generic cross-slot square is
used as a term with those endpoint values substituted.  The retyping
changes only the proposed full comparison record, retaining its
specified endpoint records.

Repeated application moves H past the finite preferred expansion tree.
The recursion follows a proper K argument each time; the total
out-of-order slot count decreases when an expansion is exchanged.
It terminates by the measure already given.  This proves native-H
compatibility in every slot for the same eta system.

#### 5. Exact finite matching and retyping

Here is the precise matching map used in Sections 2–4 and at higher
record degrees.  Let Y be the native algebra of the complete fixed
parameter grid.  Let

`P : Y -> D`

be its proper-parameter matching equifibration; if there are no retained
parameter directions, take `D = 1`.  For s record directions put

`C_s = R^s(Y)`

and

`B_s = R^s(D) x_(M_s(D)) M_s(Y)`.

The map

`p_s = m_s(P) : C_s -> B_s`

is an equifibration.  The map

`q_(p_s) : R(C_s) -> C_s x_(B_s) R(B_s)`

is a globular trivial fibration.  These are the maps proved in
`r6-cubical-matching-fibrations.md`, Sections 4–5.  Their target retains
all proper parameter faces and every proper time face, including both
actual endpoint records.

Let `c` be the concrete candidate just constructed by native pasting,
the generic mixed comparison, and the smaller eta comparisons.  Let b
be the required actual proper record boundary.  The retyping input is

`(c,beta)`

where beta is the complete cylinder from `p_s(c)` to b.  Its fields are
the already retained lower normalization comparisons, the native
source corrections, and the native unit/fusion records for the chosen
pasting.  On an intersection of two proper faces they are the *same
stored lower field*: a face restriction is applied to the same earlier
full record.  The finite face equations are therefore literal.  The
actual-package pullback lemma makes this a reversible record in
`R(B_s)`.  This verifies membership in the target of q_(p_s); it is not
an appeal to equality of strict images.

Lift this specified target with its already retained lower globular
boundary.  The other endpoint `c'` of the lift satisfies

`p_s(c') = b`

literally.  Thus all designated eta edges and all G endpoints are fixed.
Retain the whole lift.  Two actual such lifts are compared through the
relative endpoint map of q_(p_s), which is again a globular trivial
fibration.  That comparison keeps both lift records and the specified
base comparison fixed.

The original interior candidate c is essential.  The argument never
uses p_s to fill a cube from an arbitrary prescribed boundary.

#### 6. Higher native-evaluation diagrams

Carry out the preceding construction simultaneously for all finite
higher records at smaller input measure.  At a fixed input measure,
proceed in finite record dimension.  A proper record face has already
been fixed; the complete retyping that created it remains available.

For a higher comparison involving the preferred root K, apply the
native K evaluation to the smaller-input higher diagrams and paste the
corresponding generic higher native-evaluation diagram of delta_K.
Those original higher diagrams were selected with the same generic
compatibility system.  They supply the interior candidate, just as the
mixed square did in Section 4.  The source part is corrected within A
using m_s(pi_A).  The target and common eta faces are retained using the
q_(p_s) map of Section 5.

This is a finite Reedy induction: first the proper faces, then the
interior candidate and its full lift.  Equivalently it is the relative
finite cubical-family rectification theorem applied to this explicitly
supplied finite family diagram.  The face-closed part is the collection
of already stored eta and comparison records.  The theorem permits
retaining that part exactly.  It does not manufacture the interior
from those faces; the native-evaluation diagram and the smaller-input
pastes just described provide it.

The preceding construction establishes the full values and their
anchors.  It does not yet establish strong action for an independently
selected mixed generic diagram.  The action phase must distinguish the
preselected one-native-arity compatibility action from a new auxiliary
name for a higher mixed diagram.  A native q-lift has action only after
its actual base and proper records have the required compatible action.  For comparison of two orders, first strictly rectify each source weak
family N inside A in the selected slot, relative to the already fixed
proper diagram.  Compose that retained source anchor with its eta
record.  These are now two strict-source rectifications of the same G
with the same fixed G compatibility system, so the proved
rectification-comparison theorem applies.  Gauge back through the two
retained native source anchors.  The finite cubical relative theorem
keeps all proper records fixed during this construction.  A comparison
of unrelated weak-family systems is not used.

#### 7. The actual native control installation

For the CONTROLLED installation, use the following interface proved in
`r6-normalizer-record-action.md`: the stored preferred eta records have action with their
fixed N/G endpoint actions, and every off-slot k_H used as a proper
retyping record has action retaining the preselected one-native-arity
delta_H action.  A fresh auxiliary mixed-cell action is not a replacement
for this fixed-action assertion.  The ordinary native computad
installation below is valid for the values independently of that action
assertion.  The companion supplies the action assertion; controlled S
fullness uses both, together with the typed whole-block interface.

First adjoin one designated alias z_t for each actual G(t), together
with the complete eta_t collar.  Its source N_t lies in A.  Proper
values and proper normalizer fields precede the principal field.  The
native collar attachment uses only that written type; it does not
parse the raw L expression interpreting eta_t.

After these value collars, adjoin the selected native-H compatibility
as a fresh alias.  Section 3 or 4 supplies its upper mate k_H, with old
endpoint the native gauge expression in the already stored eta fields
and canonical `delta_H^N`.  The same procedure installs the higher
compatibility fields with their retained anchors.  A full rectangular
block is attached once, with all intersections prescribed as in
Section 5.  No mixed upper field is declared as the upper mate of two
different lower aliases.

Native product-collar matching preserves the left lifting property
against equifibrations for these whole blocks.  The control presentation
therefore retracts to A and remains a globular trivial fibration over
nu K_out.  Its evaluation sends every designated z_t to the actual
G(t), every eta_t field to its selected actual record, and every
compatibility alias to the specified generic record under the actual
substitution.

The same alias z_t is used on every common face because Sections 2–6
never reselected it.  This is the needed common-alias conclusion.
Neither noninjective evaluation nor equality of strict images is used
to identify stored cells.

#### 8. Consequence for paired standard normalization

The VALUE and common-alias part of the G interface required in Section 8
of `r6-paired-standard-normalization.md` is supplied by Sections 1–7:

* every canonical source and source comparison is in W(K_out^w);
* every actual G value has one stored eta system;
* every slot's compatibility is anchored to that same system;
* all proper grid and record faces are fixed by the displayed finite
  matching maps;
* all higher comparisons remain complete anchored records.

The polydisc face theorem supplies the basis-face premise.  The fixed-
action interface in Section 7 is proved by the normalizer-record-action
companion, using the one-pasting-block theorem and the prescribed
source-record completion.  The typed native block theorem retains
formal source fields under arbitrary supplied-argument substitutions.
The contextual paired-extension theorem then retains each original
upper record by its second collar and proves prescribed-boundary
fullness.  These are separate stated steps; none is inferred merely
from equality of raw L values or from the native value presentation.

---

## Appendix A23

**Source note:** `r6-normalizer-record-action.md`.

### Action on the complete normalizer diagram

#### 0. Purpose and value/action separation

This note addresses the fixed-action issue identified in
`r6-common-g-normalization-block.md`.  A selected mixed square over two
native pasting parameters is not declared controlled merely because
unmarked FULL produced its value.  First construct the complete
normalizer diagram as VALUES.  Then apply native transport to that
entire diagram.  Native transport uses native-head compatibility values;
it does not assume their action.

The input is the value system of the common-G construction:

* the actual globular G family and its fixed native compatibility system;
* a source weak family N, whose values and every source comparison are
  native terms in the designated tensor-basis algebra;
* eta:N=>G, including its full native-H square k_H in every input slot;
* every finite further native-evaluation and face comparison of those
  records, with literal proper-face agreement.

All of those values have been constructed before the action phase.
No mixed k action is an input.

#### 1. Native transport of a two-endpoint weak-family diagram

Fix one free native input algebra X, all other arguments being fixed.
Then N,G:X->Y are weak-native globular families and eta:X->R(Y) is a
globular family.  The native-H compatibility of eta is the complete
square k_H.  Its d0 and d1 images are respectively the specified
compatibilities of N and G.  They need not be identity records.

Choose the source rectification in the native tensor-basis algebra A,
then evaluate it in Y.  Choose the target rectification to be the
already retained G rectification.  Denote their strict native maps by
F_N,F_G, and their full anchors by a_N,a_G.  The family

`a_N ; eta ; rev(a_G)`

is a globular family of cylinders over the strict pair (F_N,F_G).
Its native-H compatibility is obtained by pasting k_H with the already
retained endpoint rectification records.  Its image under the endpoint
map is the specified native identity/fusion record on (F_N,F_G).

Apply relative native strictification to that full comparison family.
It gives a strict native map

`E:X -> R(Y)`,

with endpoints F_N,F_G, and a retained full anchor to the displayed
gauge family.  Apply R(E) to the given input cylinder and gauge back.
The relative retyping retains the two actual endpoint actions of N,G,
all proper fields of eta, and the given endpoint gauge records.

Thus eta has native cylinder action with the **preselected** G endpoint
action.  A new action of a fresh copy of G is not substituted for it.
The native-H square k_H was used only as a value in this construction.
Its action was not a hypothesis.

The finite cubical-family rectification theorem applies to the same
construction for a finite collection of eta and higher records.  It
retains a face-closed family of endpoint actions.  The original interior
is the already constructed value family; no arbitrary cube boundary is
filled without such an interior.

#### 2. Several active cell-cylinder slots

Perform the preceding construction simultaneously for all record
families in the value system and all finite record degrees.  Induct on
the number r of active input-cell-cylinder slots.

At r=0 only the selected values and literal substitutions are used.
At the inductive step fix the first r actual input cylinders.  Their
already constructed action is a globular family in the remaining free
native input X.  Its native-H compatibility is the r-slot action of the
corresponding generic native-H compatibility VALUE family.  That family
has only r active slots: H's original native pasting arity is fixed.
The same statement applies to every higher compatibility record.

Use Section 1 and the finite cubical relative theorem to add the last
input cylinder, retaining the whole proper cube boundary.  In the
notation of `r6-cubical-matching-fibrations.md`, this step uses the actual
matching equifibration m_r(P), and its globular trivial source map
q_(m_r(P)), where P retains the fixed grid parameter faces.  Proper-face
compatibility is literal because all fields are restrictions of the
same earlier full records.  Invertibility in the matching pullbacks is
witnessed by the compatible actual packages.

This is the uniform-family active-slot argument applied to the WHOLE
normalizer diagram.  Its proof requires globularity, fixed generic
native-head compatibility VALUES, their higher face records, and
coherent reindexing.  It does not require that the value family be an
independently chosen raw L head over a polydisc.  The parameter-arity
condition in the original formulation was the mechanism used to select
those values.  Here that selection has already been supplied by the
common-G value construction.

The endpoint part of the diagram is the retained N/G action diagram.
Relative cubical rectification keeps it fixed.  If an auxiliary
rectification was chosen differently while constructing an endpoint,
strictify the relevant source N first and use comparison of strict-source
rectifications of the same G with the same delta system.  The resulting
complete comparison is retained before the next matching lift.  No
strict substitution-naturality of the choices is asserted.

#### 3. Coherent reindexing of the normalizer choices

Let an actual L substitution induce native maps between the input and
output hom algebras.  G and its generic delta system are literal
substituted terms.  A chosen N family need not be preserved by that
substitution.

The finite tensor-basis condition on N is imposed at the original
unmarked arity, where it is needed for normalization.  After substitution
into a marked context or a native cylinder presentation, the auxiliary
rectification used for comparison may take its source values anywhere
in the new native target hom.  Native rectification supplies that
auxiliary choice from the actual G and delta data.  No new basis-valued
normalizer and no FULL assertion for the marked target are assumed.

In each varying input slot, strictly rectify N, compose that source
anchor with eta, and regard the result as a strict-source rectification
of G.  The substituted old choice and the new choice are now two
rectifications of the same G and the same actual delta system.  The
rectification-comparison theorem compares them, retaining both strict
source maps and their gauges.  Gauge back to the two N choices.  Its
finite-family version supplies every composition-of-substitutions
comparison with the same proper records.

For a finite multi-slot diagram perform this operation relative to its
already retained proper cube faces.  The finite cubical rectification
and matching maps are exactly the relative versions needed here.  Thus
all reindexing comparisons used in Section 2 are complete anchored
records of the same weak-family system, not comparisons of unrelated
same-image choices.

When a comparison is needed with a NEW preferred basis normalization,
first supply the actual argument normalizers.  The VALUE part of the
typed native product-block construction places the old and new choices
on a common free native source with all argument fields retained.
Only the formal fields, native attachments, and actual evaluations of
that block are used at this point.  Its later action theorem is not an
input to this value-level placement.  The comparisons just constructed
subsequently supply the fixed-action data required by that theorem.
Without such supplied normalizers, retain the literal substituted old
record and compare only with an unrestricted auxiliary rectification;
do not write an undefined new basis normalizer on arbitrary raw inputs.

After a generic operation or record has been selected in its original
arity, its later occurrence is its literal substitution.  The preceding
comparison aligns any auxiliary recomputation with that actual generic
choice; it does not replace ordinary substitution by re-selection.

#### 4. Native action in a compatibility record's own pasting arity

Fix H and its original native pasting arity Theta.  After all other
active cell-cylinder slots have been treated, eta is a globular weak
family into the appropriate native cube algebra M.  Its native-H
compatibility is the actual retained k_H family in M.  Apply the native
gauge theorem to THIS comparison family, with its retained relative
endpoint rectification from Section 1.

For a Theta-shaped compatible tuple gamma of input cylinders, the
native gauge proof compares

`R_H(T_eta(gamma)); k_H[sigma_1]`

and

`k_H[sigma_0]; T_eta(R_H(gamma))`.

The equality used in its middle is strict native preservation by the
rectified E; all other steps are the actual eta/gauge packages and native
fusion.  There is one further literal-endpoint step.  Project this
candidate to N and G.  Its projections are the gauge naturality
constructions for the SAME endpoint rectifications F_N,F_G and their
retained anchors and native-H comparisons used in Section 1.  The
projection of the relative interior anchor is its specified native
identity record.  Expanding the projected gauge therefore leaves the
preselected endpoint naturality record with only native identity,
unit, association, and cancellation pastes inserted.  The retained
native higher fusion and actual-package records compare these pastes
with the already selected endpoint naturality records.  This is not
inferred merely from equality of the endpoint functors.

Keep those full endpoint comparison records and their common lower
fields.  At the relevant record degree, let p denote the endpoint and
proper-face matching equifibration.  Its relative endpoint map r_p
records both actual k_H endpoint records together with the projected
N/G comparison; q_(r_p) is a globular trivial fibration.  Apply this
full-record retyping map to the concrete gauge candidate and the
specified endpoint alignment.  It retains both actual k_H endpoints,
their prescribed proper fields, and makes the projected N/G naturality
records literally the preselected ones.  Retain the entire lift.
In particular the one-Theta delta_H^G action is retained; a fresh action
of a duplicate delta_H is not silently substituted.

The same construction in the native cube algebra M includes every
previous active slot.  Its proper time faces are the previously fixed
ones.  Hence this is joint action in the one Theta block and the other
active globe slots, rather than separate one-slot actions without a
matching square.  Higher comparisons are the retained native gauge and
relative-lift comparisons of the same full rectification system.

This establishes the fixed-action native interface for k_H used as a
proper retyping field in the preferred eta construction.  It does not
yet assert independent strong action for an arbitrary higher raw mixed
Theta-by-Psi filler.  Those fillers were used as values in constructing
the normalizer diagram; their standalone names require a later paired
installation or an independently anchored argument.

#### 5. Closing the value diagram under balancing

The normalizer diagram must include balancing VALUES before the action
phase.  The following construction does that without assuming strong
action of eta and without comparing an arbitrary native source path
with an unanchored raw L path.

##### 5.1 Weak postcomposition of a retained normalizer

Let O:Y->Z be a selected weak native output family, such as left or
right whiskering by a fixed outer leg.  Rectify O to a strict native Q
with its full gauge `a_y:Q(y)=>O(y)`.  For an actual eta record use

`O_*(eta) = rev(a_N); R(Q)(eta); a_G`.

This is transport of a GIVEN native cylinder.  It does not apply the
unknown strong action of eta.  Its native-H compatibility values are
obtained by pasting the retained eta compatibility with the full
rectification records of O.  The same construction works at every
finite record degree.  The proper records are the corresponding fixed
faces; the relative grid matching retains them literally.

If a balancing formula replaces an input t by an actual G-whiskering
of t, first use a STRICT native one-parameter source rectification

`R_h^N:X -> A'`,

with its complete anchor to the actual map `t |-> G(t,h)` (or the left
version).  It is chosen on the input basis by the own-polydisc source
construction and extended strictly.  If one starts with a weak
basis-valued source N_h, strictly rectify it inside A' and compose that
native source anchor with the actual G normalizer.  Only native values
and the existing one-parameter records enter this step.

Evaluate the stored eta family after R_h^N.  Because R_h^N is strict,
its native-H compatibility is the literal precomposition of eta's
retained k values.  Precomposition by an arbitrary weak N_h would
incorrectly require the not-yet-constructed action of eta on N_h's
compatibility records.  Finally apply the already proved G action to
the GIVEN argument normalization cylinder to reach the actual shifted
input.  An actual mixed G term is not silently treated as a native
input-basis word.

The value O(N) is normalized first by the already constructed
one-parameter G value block on the native word N.  Its canonical source
is a native word in the expanded output basis A.  If that word differs
from the selected source of the endpoint composite family, a full
source correction is chosen inside A with its prescribed proper fields.
This use of the G block is at the VALUE level after all native input
measures have been constructed; it is not a recursive request for
strong action at a larger input tree.

This supplies the two endpoint NORMALIZATION routes at each fixed
polydisc balancing family B_G.  Their canonical source endpoints are
therefore in A, and the actual target edge is the selected B_G value.
All source corrections and all proper records are retained.

##### 5.2 Preserve the actual source balancing diagram

The N endpoint is the already controlled native S word.  Its actual
compositional strong action, including its actual balancing path, is
prescribed source data.  A newly chosen same-image native path is not
substituted for it.

If that balancing path is already a native A expression, retain it in A.
Otherwise retain its typed alias in the current full native source
control presentation C, with `Pi:C->nu K` a globular trivial fibration.
First install the flat-atom junction diagram on its own polydisc.
For example, for the basis atom N(a,b)=G(a,b), retain the ACTUAL B_G
between G(G(a,b),h) and G(a,G(b,h)), both actual nested endpoint routes,
and its full polydisc native-basis normalizer a_d(B_G).  The endpoint
normalizers are the already retained actual records.  If a basis
presentation initially writes another polydisc normalizer, use its
full a_d record, a native source comparison, and the retained polydisc
full-record comparison to align it with those actual endpoint records.
The relative uniform-family action retains the endpoint actions during
that alignment.  Equality of strict images alone is not used.  The
established face-compatible polydisc record construction supplies this
whole basis diagram, and the uniform-polydisc theorem already controls
it.  The
one-parameter source completion is chosen relative to these basis
records.  This is an old polydisc B_G block; it is distinct from the
new B_eta balancing normalizer constructed below.

The remaining extension from A to C is one-sided: the source word is
native, and the added spatial factors are the degree-zero outer legs.
Apply the proved left/right one-parameter native completion to that
native word and each successive leg, including its actual native-H
compatibility and complete product records.  The one-pasting-block
theorem supplies their action with the old endpoint actions retained.
Native product-collar matching preserves Pi's trivial-fibration
property.  A native word N has its compositional balancing as the native paste of
these retained flat-atom B_G values, the one-pasting-block whiskering
compatibilities, and native fusion.  Thus the actual source balancing
expression and its whole record have a typed designated alias in C.  This use of a one-parameter
block does not assume the full multi-input standard-calculus theorem.

All further source corrections below are made in this C and retain the
prescribed actual balancing alias.  If a presentation initially uses an
A-native normal form of that alias, its full normalization anchor is
retained and the endpoint record is retyped back to the actual alias.
No equality of the two source paths is asserted.

##### 5.3 Relative extension for a record-valued polydisc family

The preferred-tree value construction applies to a record-valued
uniform polydisc family F as well as to its zero-record-degree value G.
The exact relative version is as follows.

Suppose the actual normalizers of a face-closed part of F's finite
record diagram have been prescribed, with their complete native-H
compatibility VALUES.  Suppose these fields agree on intersections.
On basis argument tuples they lie on the tuple's own expanded
polydisc closure.  Perform the one-parameter source completion of
Section 5.2 on that closure first, and then include it in the ambient C.
Choose any remaining source fields there by the relative matching
trivial fibration m_s(Pi), keeping the prescribed actual source balancing
record and every already designated source face.  Unmarked FULL
on that OWN polydisc closure supplies the remaining basis normalizer
with the prescribed actual endpoint and proper records.

Extend to native input words by the preferred-tree recurrence.  At a
root H its candidate is the full record paste

`rev(delta_H^(N_F)); R_H(eta_(F,sigma)); delta_H^F`.

All of these are values.  Its proper record faces are compared with
the prescribed endpoint normalizers by their already retained
native-H squares.  The map q_(m_s(P)) replaces those faces by the
specified actual records.  It retains the complete original candidate
and the full base comparison.  The native source corrections are
performed by m_s(Pi), so they remain in the same full native control
presentation and retain the actual source balancing record.

For a head in a nonpreferred slot, repeat the preferred-root recursion
using the generic cross-slot native-evaluation diagram of F.  Its two
endpoint systems are the specified ones.  For higher records use the
corresponding generic higher diagram.  The lexicographic input-degree
and native-tree measure decreases just as in the G value proof.  The
proper record faces precede the interior.  Thus the same finite Reedy
argument supplies the entire weak-native normalizer diagram, relative
to the prescribed face-closed part.

This statement is a VALUE extension.  It does not assume an action of
an independently selected mixed compatibility field.  Its concrete
interior candidate is the displayed native paste; its base comparisons
are the given endpoint native-H records.  It does not fill an arbitrary
cube from a bare boundary.

##### 5.4 Apply the relative extension to B_G

Take F to be the already selected polydisc balancing family B_G.  Use
Section 5.1 for the two prescribed endpoint normalization routes.
At a basis tuple all values in those routes are terms on the tuple's
own expanded polydisc closure, including the inserted leg factor.
Their proper fields agree by the native G transport and the retained
polydisc face system.  Section 5.3 therefore gives a full balancing
normalizer B_eta with those endpoint routes fixed.

Its source balancing record is the ACTUAL prescribed N balancing
record from Section 5.2, with its typed alias and proper records in C.
An explicit interior candidate has already been constructed before its
source face is corrected.  Native fullness of C compares that candidate
source face with the prescribed source record, retaining all proper
comparisons.  It is not asserting that an arbitrarily chosen A path
agrees with an unrelated eta gauge word in U.

The native-H compatibility of B_G is selected at its actual composite
endpoint systems.  Accordingly, the root-H step in Section 5.3 uses
`delta_H^(B_G)` with precisely the endpoint G compatibility records
that appear in the two whiskered eta routes.  This is the
normalizer-valued version of differentiating the balancing family.

Do this for end balancing, internal cuts, units, association, and
every finite higher balancing diagram.  A proper diagram face was
already retained before its interior is installed.  The value system
is therefore closed under all balancing records required by the
ordered sweep, with their full native-H compatibility values.

##### 5.5 The well-founded closure stages

The balancing closure is not ordered by a single native word-size
measure.  Weak postcomposition can evaluate an old eta record at a
larger native word.  Use the following stages instead.

Stage 0 completes all native input measures and all finite native
compatibility degrees for the original selected uniform families and
their normalization records.  At stage j+1, form all required balancing
endpoint routes from completed stage-j records.  Their weak
postcompositions and shifted-input normalizers are therefore already
given values, even when their native word trees are larger.  Introduce
FRESH balancing-normalizer names relative to those endpoint routes, and
apply Section 5.3 in all input measures and record degrees.  Do not alter
an earlier independently selected normalizer of the same raw balancing
term.  Distinct formal names with the same L value remain distinct.

Take the union over finite j.  Every requested record is finite and
appears at a finite stage.  The closure supplies balancing data for
every family in the union; its balancing may be in the next stage.
There is no request for the strong action of a later stage in this
value construction.

##### 5.6 Native action is constructed after this value closure

Apply Sections 1–4 simultaneously to ALL finite closure stages of the
enlarged value diagram, including B_eta, the actual prescribed N
balancing records, their higher diagrams, and their native-H
compatibility records.  The induction is still on the number of
active cell-cylinder slots, simultaneously in all record degrees.
A balancing family is not required to have strong action in order
to construct its native action.

In particular, every balancing entry that will be evaluated on an
actual variable slab has its full native joint action and the stated
proper fields.  A fixed native pasting block is acted on by the
relative gauge construction of Section 4.  Reindexing uses the same
relative typed-argument interface and unrestricted auxiliary
rectifications described in Section 3.

##### 5.7 Strong action of the normalizer diagram

Now apply the ordered strong-cylinder sweep to the WHOLE diagram
(N,G,eta).  At a spatial position, use its native action on the actual
reversible variable slab.  At a cut, use the selected B_eta value and
its native action when earlier slab directions are still active.
At the two ends use the corresponding endpoint balancing normalizers.
The N and G endpoint diagrams are the prescribed native source and G
balancing diagrams, so their already retained endpoint actions remain
the faces of this sweep.

When a native head H is moved past the sweep, use the differentiated
balancing record supplied in Section 5.4.  The proof is the local table
and finite matching construction of
`r6-one-pasting-block-transport.md`, applied to this full comparison
diagram.  It needs the balancing VALUES and their NATIVE actions from
Sections 5.4–5.6, not their strong actions.  All endpoint compatibility
systems were fixed before that construction.

For composition of strong cylinders, first whisker the two successive
slabs into a common native hom, then use native fusion and the selected
higher balancing diagrams.  The relative endpoint maps of the full
q-lifts retain the prescribed previous comparison fields.  Repeating
this procedure gives every finite higher coherence.  Every output is
an actual finite term.

Thus eta and its own-Theta k_H records acquire strong action with
the preselected endpoint actions retained.  This is the fixed-action
interface needed in Section 7 of the common-G note.  An arbitrary
independently selected mixed raw filler is still not declared
controlled merely from its generic existence.  A later auxiliary
name for such a value must be installed with its actual normalization
anchor under the paired-extension theorem.

---

## Appendix A24

**Source note:** `r6-typed-native-block-interface.md`.

### Typed native blocks for normalization of supplied argument records

#### 1. Why a value-level pushout is insufficient

Let A_in -> B_in be a completed native collar for an actual input
normalizer. A whole tensor-block construction introduces native cells
F(g) for the declared generators g of B_in. A selected L expression
interpreting F(g) can mention the later actual G(g,y). Therefore
expanding that expression in the formal standard syntax would not
justify an equation between its syntactic translation and the native
generator F(g). A native evaluation need not be injective or have a
section obtained by expanding its values.

The construction instead retains each such field as a formal name.
The name and its declared type, not the expanded L expression, govern
the translation into the control presentation.

#### 2. The formal whole-record schema

##### Registration and saturation invariant

Before installing a formal G application, register every argument term
in its input control presentation, including the native generators
used by its designated native expression and every attaching word of
those generators. The formal-field designation is literal: its native
evaluation uses the same field name, and designating that name again
returns that generator. A genuinely new input field name therefore
cannot occur in a previously installed formal G application.

At an input extension D_old -> B_in, let D_old be the ENTIRE current
input control computad, including the complete older collars and their
packages. The next inclusion is an approved completed collar (or its
proved whole relative product block). It is not an arbitrary inclusion
of a face-closed subset, which need not have the required lifting
property. Maintain the ENTIRE G family on W(D_old), its
native-H compatibility, and its full retained higher records in the
old output control presentation C. Maintaining only isolated old G
values is insufficient. This saturation is made before the next input
extension by the one-slot native-tree construction with the already
installed generator normalizers, retaining all proper parameter-grid
faces; it does not invoke the final multi-input theorem. Individual
records use finite native terms. Genuine mixed
G arguments lie on strictly shorter outer intervals, so the input
presentations and their registrations precede the output interval.

Rectify this old weak-native family INSIDE C. Its values and
compatibility records are native C terms, so native relative
rectification gives a strict native F_old and full eta_old^C records
at the actual old G aliases. These are native expressions in C, with
their existing formal S evaluation. They do not introduce an
independent new arrow between old aliases. Use F_old as the assigned
map on the old tensor block. Extend the new rectification relative to
this whole subcomputad and these complete old records.

The originally stored normalizers remain fields of C. If eta_old^C
differs from one of them, both full records and both source values
are now NATIVE C terms. Their same-family comparison, including its
source edge, is constructed inside C; equivalently the full relative
matching map of Pi lifts the identity strict diagram with those actual
records prescribed. Its source-comparison field is therefore a typed
native C term. Retain this comparison when aligning the relative
extension with the originally stored system. This is the step that
would fail if the old family were known only as unrelated L values.

This is the overlap rule for the block construction. If a G application
is already installed, its arguments use only D_old; it is handled by
the relative old rectification. New input fields are named separately,
and a G application using one of them is a new formal application.
Alternative normalization records for an already registered forward
term add their new record fields and their paired upper anchors; they
do not re-adjoin that forward term. The argument does not identify
different input fields with equal L evaluations.

Fix a native block computad D, with its already installed boundary
subcomputad D_0. In the application D is T_q(B_in), or the relative
product block

\[
 T_q(A_{\mathrm{in}})
 \amalg_{T_{\partial D^q}(A_{\mathrm{in}})}
 T_{\partial D^q}(B_{\mathrm{in}})
 \longrightarrow T_q(B_{\mathrm{in}}).
\tag{2.1}
\]

Its actual native attaching terms are part of the block data. The
native product theorem proves that (2.1) has the left lifting property
against equifibrations when A_in -> B_in is the completed collar
inclusion. The relative matching retains the assigned proper q-faces.

For every new native generator d of D introduce a formal standard
field f_d. Its declared type is **exactly** the written native boundary
word of d, with each earlier generator d' replaced by its designated
field f_(d'). For marked fields retain the whole separate actual flat
package. At a limit of package stages use their union; any individual
field has a finite dependency derivation.

These f_d are formal fields of the complete selected native record.
They are not abbreviations for their later L interpretations. Native
heads act on them as the ordinary native W heads.

The record also names its complete q-lifts: the source candidate,
target candidate, base record, proper records, endpoint fields, and
the equations defining the appropriate pullback. A source F(g)
selected by the target-version q-map is one of these named fields.
Its declaration retains its literal native D boundary. The target
of its full normalization is the actual formal term G(g,y).

#### 3. The typed maps

Push out (2.1) along the already assigned strict native map from its
left side to the current control presentation C. Denote the result
by C'. Its generators have the types specified in Section 2, with
the prescribed old-face identifications.

The full strict target grid is supplied at this pushout, including
its entire matching boundary. Its restriction agrees literally with
the old collapse Pi:C->nu K. Thus the induced collapse on C' extends
Pi; equality of only the principal strict images would not define
that map. The product-block lifting property and retraction then
preserve the globular-trivial-fibration conclusion for this collapse.

Evaluate those generators in the formal standard syntax by

\[
 J(d)=f_d.
\]

This extends to a strict native map because the declared type of f_d
is the native boundary word of d with earlier generators evaluated
by J. The converse designation sends each retained f_d to d. Thus
these two assignments agree literally on every named native field
and every native expression in them.

Next adjoin an alias z_(g,y) for the actual formal term G(g,y), with
its full eta_(g,y) collar from the already installed field F(g).
The source in this declaration is f_(F(g)), not the expanded L
recipe interpreting it. Designate

\[
 G(g,y)\longmapsto z_{(g,y)},\qquad
 f_{F(g)}\longmapsto F(g),\qquad
 \eta_{(g,y)}\longmapsto\text{its whole native collar record}.
\]

Every source and target equation is now the written declaration of
that field. The original upper records and their package fields are
retained by the paired-extension construction. Consequently the
translation is typed before any raw L evaluation is performed.

If the same formal G(g,y) already has a designated alias, the
registration invariant places its arguments in D_old. Retain the
old alias and the C-native relative rectification just specified.
No additional eta arrow between two already installed endpoints is
adjoined. Such an arrow without its typed upper normalization could
create a new loop, so it is not an allowed block operation.

Only after these formal maps are defined is the interpretation into
L applied. It sends f_d to the selected actual L field and sends
G(g,y) to the original G application. It need not be injective. No
literal identity involving the expansion of that L field is used in
the typed section argument.

#### 4. Action of the new formal source fields

The source-field names need action in their own right. The complete
target-version q-record provides it. Its downstairs data are the
actual G(g,y) value, the supplied input normalizer records, the
assigned proper tensor faces, and their retained base comparisons.
Primitive G action on a supplied input cylinder is already available
independently of G normalization. The input records and proper fields
have their assigned actions.

Apply complete anchored-record transport to this stated q-lifting
problem. The relative endpoint map of q is a globular trivial
fibration. It retains the two actual endpoint evaluations of the
whole q-record and its prescribed base action. In particular, its
source fields are precisely the two evaluations of the formal
f_(F(g)). Projection therefore supplies the action at that formal
name, as well as the action of the actual eta record and its fields.

The resulting action is not imported from an expanded L recipe for
F(g). It is the action of the selected complete q-record. Higher
records are lifted through the iterated relative endpoint maps,
retaining the same formal endpoints and the supplied base diagrams.
Any off-slot normalization comparisons needed by those base diagrams
must be the fixed-action records proved in the normalizer-diagram
action theorem; this block argument does not supply that separate
theorem by itself.

The entire native product attachment is an approved block. Its source
fields need not individually be added as pairs with an expression in
an earlier standard constructor stage. The native product lifting
property, its retraction, the typed formal designation above, and the
complete anchored action replace that individual-pair requirement.

#### 5. Supplied normalizers and the recursion boundary

When a G argument is an actual term t, first supply its already built
normalizer collar A_in -> B_in. Apply the native product block to the
**whole** collar, with its proper faces. Its principal normalizer may
have degree higher than t. The construction does not recursively
normalize the raw expression G(eta_t,y) by an input-degree induction.
It installs its native product value F(eta_t), its actual G value,
and the full comparison as fields of this same block.

This distinction is necessary: recursion on the degree of the new
principal field would increase the supposed induction measure. The
native left-adjoint/product construction operates on the supplied
completed collar as a whole and preserves its relative lifting
property. Finite cell attachment and the matching maps retain all
already assigned boundary fields. Several supplied argument records
are processed in a fixed order with their common full matching
records retained.

Thus an older standard expression can be evaluated on arbitrary
arguments once their normalizers are supplied. The construction
does not expand those arguments again as unnormalized raw syntax.
This is the relative interface needed by contextual paired extension.

#### 6. Ordinary substitution

A schema instance substitutes the entire formal block at once:
its argument tuple, each source-field name, each native attaching
word, every q-base equation, and every actual package field. The
designation in Section 3 is repeated for that full instance. A field
is indexed by its formal schema and actual substitution; equality of
its L evaluation with another field does not identify the two names.

The designated field in the new control presentation therefore has
exactly the substituted written type. If the substituted input
normalization differs from a newly preferred one, retain their
same-family rectification comparison and the complete relative
matching records. No equality of the two local normalizers is
asserted.

This proves the typed whole-block interface, conditional only on the
specified controlled base records and fixed-action normalizer
comparisons. It closes the source-type problem caused by expanding
the L interpretation of F(g). It does not bypass the separate proof
that the required base comparison records have action.

#### Dependencies

* `r6-controlled-alias-collars.md`, Section 4: native relative product
  blocks and their lifting property.
* `r6-structural-record-transport.md`: action of complete q-lift
  records, with both actual endpoints retained.
* `r6-contextual-paired-extension-audit.md`: the relative normalization
  interface and retention of the original upper record.
* `r6-normalizer-record-action.md`: the fixed-action comparison
  records required as downstairs data.

---

## Appendix A25

**Source note:** `r6-registered-block-overlap-audit.md`.

### Registering whole input families before a native block extension

#### 1. The overlap that must be excluded

Suppose an output control presentation already has an alias z for the
formal term G(g,y), and a normalizer eta_old:N_old -> z. A later product
block can introduce a source field F(g). Adjoining a bare new
eta_new:F(g) -> z is not a collar: both endpoints have already been
declared. Nor does a comparison through a raw L source path suffice
unless that path has a typed native assignment. A free extra path
between old endpoints can change the native homotopy type.

The correct construction retains the **whole old weak family** before
extending the input computad. It does not try to repair this overlap
after adjoining an unrestricted new source F(g).

#### 2. The registration invariant

Fix the actual formal parameters other than one native input. In the
other parameters retain their already selected proper face records.
Let D be the ENTIRE current native input control presentation,
including every previously installed collar and actual package field,
and let W(D) be its free native algebra. Store all the following data
before advancing to the next approved collar or product-block extension
D -> E. A face-closed registration subset alone is not assumed to have
a trivial-cofibration inclusion into the next presentation.

1. For every native word t in W(D), the designated alias for the formal
   G(t,y), with its actual written translated type.
2. Every selected native-head compatibility, its complete inverse
   packages, and every finite higher native-evaluation record on W(D).
3. The complete chosen normalizer records for those values and the
   actual comparisons already used in their construction.
4. Literal agreement with all previously stored parameter-face
   families.

This data defines a coherent weak native family

\[
 G_D:W(D)\longrightarrow C
\]

in the **old native output control algebra C**. It is not just a list
of raw L values: its values and every compatibility field are native
C terms with their literal matching faces.

Every native generator of C is interpreted by its retained formal S
field or its unique designated formal G term. The designation back to
C sends that formal value to the same generator. Consequently

\[
 N J=1_C
\]

on native expressions in those fields. This is a statement about the
formal S evaluation J, not the later evaluation into raw L. The latter
can be noninjective.

**Registration rule.** Before an actual formal G(t,y) receives its first
alias, register the entire native generator dependency closure of t in
the input computad and complete items 1--4 on the WHOLE current W(D),
not only on the newly registered subset. The designation of a later
occurrence of the same formal term reuses that alias. Registration is
never performed on the image of a substitution as though a noninjective
image were a subcomputad.

For substitutions, first install the already normalized formal argument
fields in the target input control presentation. Their generator
dependency closure is a literal subcomputad there. The normalizer
comparison interface supplies the actual reindexing records; the
substitution image itself is not used as a purported inclusion.

#### 3. Saturation does not require a new mixed-input theorem

After generator values and their proper records have been installed,
completion on every native word is the one-input two-phase native
construction. Choose its strict source map into C on the declared
generators. For a native composite H[sigma], the source is the native
H evaluation of the earlier source values. The actual G(H[sigma],y)
is installed with its complete normalizer. Its selected delta_H is
then retained with the k anchor to the already installed eta gauge.
Native expression-tree recursion supplies the substitution fields;
the retained generic higher values and the native relative lifting
construction supply all finite further record degrees.

If a value on W(D) already existed, it existed under this same
registration invariant, so it is part of the retained old family.
It is not installed a second time during saturation. At the first
registration of new generator dependencies, the extension is the
relative construction of Section 4, not a new independent choice on
the already registered part.

The one-input construction is performed relative to proper parameter
faces using the stated native grid matching maps. Different parameter
face assignments agree by items 3--4 of the invariant. No assertion of
a tensor bifunctor preserving arbitrary pushouts of arbitrary native
computads is used.

#### 4. Rectify inside C, then extend relative to D

Apply native rectification to the complete weak family G_D with target
the old native algebra C. It gives a strict native map

\[
 F_D:W(D)\longrightarrow H_q(C)
\]

and full normalizers eta_D in C to the actual stored G values. These
normalizers, their source values, and their packages are native C
expressions. The actual parameter matching version is used when the
proper q faces are fixed.

This is the decisive difference from selecting a source comparison
only in raw L. For example, F_D(g) and eta_D(g) already have typed S
evaluations through J, and their designation back to C is exactly the
same native expression by N J=1_C. They can therefore be retained
without adding any new native arrow.

Now extend the ENTIRE current input by a native collar or approved
whole block

\[
 W(D)\longrightarrow W(E).
\]

This is the known trivial-cofibration step in the input presentation.
No claim is made that an arbitrary face-closed registration inclusion
has that lifting property.

Use the relative native tensor-block construction, together with
native rectification relative to the subcomputad D. On D retain the
entire strict map F_D, the C-native eta_D, their actual packages and
their proper parameter fields. Only genuinely new generators of E
receive new source fields and their new q-records. Native adjunction
gives the old-face map into C; the product block is pushed out along
that map.

For a new g in E, the term G(g,y) has no old alias: if it did, the
registration rule would already have placed every native generator
dependency of g in D and completed its whole G family there. Its
new source field F(g) and the new forward G alias can therefore be
installed in the order prescribed by the typed native block theorem.

For g in W(D), no such new pair is adjoined. The old G alias and the
C-native full record eta_D(g) are used literally. In particular there
is no step that first makes F(g) old and then adjoins an unanchored
eta_new between F(g) and an old z.

Complete the entire weak G family on W(E), with all record degrees,
before making E the next registered domain. The native retraction,
left lifting property, and finite-gaunt-target argument preserve the
output comparison C -> nu K throughout.

#### 5. New normalizers at an old forward value

An additional normalization or comparison record for an already
registered formal input g is not represented by another fresh copy
of g. The forward value remains the old generator or native word.
The new record is its own new formal field, paired with the actual
upper normalization anchor supplied by its constructor.

Consequently the extension of the input control presentation adds
that record field and its whole anchor/package block. It does not
re-adjoin the old forward value. Its application under G is handled
when that genuinely new input field is registered. Its proper input
faces are already in D, so the relative construction retains their
old G values and their full native C records.

This distinction is necessary for substitutions of old normalizers.
The substituted whole record can be a new formal field even when
its forward term is old. Equality of raw L evaluations does not merge
two field names, and a previously registered formal forward term is
never duplicated.

#### 6. Well-foundedness and limits

For a genuinely mixed G application, every active argument has a
strictly shorter outer interval than the output interval. Complete
the native input presentations at those shorter intervals before
their use as output-block inputs. Inactive point factors are handled
by the given point-arity calculus and the retained unit families.

Inside a fixed interval use the constructor/record order of contextual
paired extension. Complete all native word and finite record degrees
on a registered input domain before advancing to the next input
domain. This saturation can be infinite, but it is a set of finite
expressions; each individual expression and each requested field
has a finite dependency construction. A transfinite union preserves
the compatible native maps and their left lifting properties.

There is no need to normalize G applied to the principal field of an
input normalizer by a decreasing input-degree argument. The whole
registered input collar or product block is processed at once. This
is the purpose of the relative block construction.

#### 7. Audit conclusion

The registration invariant and the inside-C relative rectification
remove the old-G overlap without introducing an untyped source edge.
The invariant must be part of the construction, not inferred from
having previously stored a few G aliases. Under it, every overlap is
either an old native expression retained literally or a genuinely new
field with its prescribed paired/whole-block attachment. There is no
unanchored arrow added between two old endpoints.

This completes the overlap condition for the typed native block
interface, subject to the previously proved one-input relative
rectification, complete weak-family record construction, and typed
formal field-designation theorems.

---

## Appendix A26

**Source note:** `r6-contextual-paired-extension-audit.md`.

### Contextual paired extensions: independent audit

#### 0. Status

This note isolates a sufficient substitution-closure theorem for the
standard calculus. It does not infer its hypotheses merely from equality
of strict images. In particular, the primitive mixed G case still needs
the relative native normalization interface stated in Section 1.

The advantage of the theorem is that, after that interface has been
established, one need not prove a new critical-pair theorem for every
later structural operation. An operation and its **whole actual anchor**
are installed together. The actual upper anchor is retained and
normalized in the same native control presentation.

#### 1. The required relative interface

Fix an unmarked original pasting arity Delta and one of its outer homs,
with tensor complex K. Let W(K^w) be the chosen native weak basis
presentation, evaluated in that L hom. A control presentation consists of

* a free native computad algebra C and a globular trivial fibration
  Pi:C -> nu K;
* a strict native evaluation J:C -> Term_T(Delta), where T is the typed
  auxiliary calculus being considered;
* a designated alias for every nonnative term currently being used,
  at the **literal translation of its actual declared type**;
* the actual full normalizer records and separate inverse packages used
  to install those aliases.

All normalizer fields in this definition are terms of T after evaluation
by J. A presentation whose evaluation exists only in the larger raw L
syntax is insufficient for proving prescribed-boundary fullness of T.

The relative normalization interface for T is the following statement.

> Given a finite typed collection of actual arguments, their control
> presentation, and their retained full normalizers, evaluating any
> fixed T expression on those arguments extends the control presentation
> by the approved native collar and anchored-lift constructions. The
> extension retains the argument aliases, every attaching term, every
> actual earlier normalizer field, and the specified controlled action
> of the expression. Its evaluation is the literal substituted T term.

The arguments need not be terms of the earlier constructor stage. They
are treated by their supplied, already established normalizer records.
This relative clause is what permits older operations to be applied to
arguments involving newly adjoined operations.

The approved constructions are those in
`r6-controlled-alias-collars.md`, including whole product blocks when
several input-cylinder directions vary, and the relative endpoint maps
of globular trivial fibrations from
`r6-structural-record-transport.md`. A complete lift record is required:
the chosen source candidate and its specified base comparison are part
of the record.

Since Pi is a globular trivial fibration, a full normalization in C of
an installed alias to a chosen native basis value can be selected with
any previously fixed compatible lower records. This also normalizes
the actual installed upper anchors and their package fields. No new
raw-head normalization call is made to do this.

#### 2. The paired-extension theorem

Suppose T has the interface in Section 1 and coherent strong action on
its operations and retained records. Adjoin a new operation symbol z
with a finite typed generic arity over T, together with the complete
record

\[
 e:b\rightsquigarrow z,
 \tag{2.1}
\]

where b is an older T expression. The two sides may have different
written lower terms, but all lower fields of the full cylinder (2.1)
are specified before its principal field. Its principal field is
marked invertible and is accompanied by the actual separate left and
right packages. The generic actual L values of z and (2.1) are given.

Assume one of the following two action hypotheses.

1. z is a genuinely new auxiliary operation. The head-and-anchor
   transfer theorem constructs the action of z and of the whole e
   simultaneously, from the known action of b and the retained lower
   fields.
2. z names an already controlled expression, whose action is fixed in
   advance. Then the action of e with **that actual target action** is
   supplied. The head-transfer theorem alone cannot impose both that
   target action and the source action.

The second clause matters for a polydisc flattening between two existing
G expressions. Such a comparison must use the relative uniform-family
action with its endpoint actions retained.

Then the free typed extension T' by these paired records and their
actual packages has the same relative normalization interface.
Consequently, if T has prescribed-boundary fullness at unmarked
original arities, T' has it as well. The conclusion is also valid for a
well-ordered collection of such pairs, provided each source expression
b uses earlier operation symbols and the stated lower-record
dependencies are well founded.

##### 2.1 Normalizing an instance of the new value

Let sigma be an actual argument tuple. First normalize its finitely
many entries, retaining their types and all literal common faces.
The older relative interface then normalizes the **literal** term
b[sigma]. Write its full retained normalizer as

\[
 \chi_b:w_b\rightsquigarrow b[\sigma],
 \tag{2.2}
\]

where w_b is an already installed native value. Form the full paste

\[
 \widetilde\eta_z=\chi_b;e[\sigma].
 \tag{2.3}
\]

Its lower records can initially be pasted versions of the required
ones. The retained lower comparisons and the relevant q-map make
them literal. Denote the resulting record by eta_z, and retain the
complete retyping comparison from (2.3) to eta_z.

Adjoin a fresh native alias z_sigma with the literal translated type of
z[sigma], paired with the principal field of eta_z. All lower fields
are already assigned. This is exactly the target-oriented twisted
collar of `r6-controlled-alias-collars.md`, Section 1. Its evaluation is
z[sigma] and the actual (2.3) with its actual retyping. The native
completion remains a globular trivial fibration over nu K.

The alias is a distinct stored native generator. Its attaching type
uses the designated aliases of the actual lower terms. Equality of
strict images is not substituted for that type equation.

##### 2.2 Retaining the original upper record

The upper field of eta_z need not be the original principal field of
e[sigma]. Therefore retaining only eta_z would omit an actual
constructor of T'. The missing field is installed by a second paired
attachment.

The retained equality witness for (2.3), native time fusion, and the
actual cancellation packages of chi_b give the full comparison

\[
 e[\sigma]\rightsquigarrow
 \operatorname{rev}(\chi_b);\eta_z.
 \tag{2.4}
\]

Here the right side is already a native expression in installed
records. The statement is a full-cylinder comparison, with all its
proper records retained. The inverse candidates in the cancellation
are the actual selected left or right candidates; they are not
identified.

Install a fresh alias for the actual e[sigma], with (2.4) as its upper
anchor to the old gauge expression. Its lower fields are installed
first. This is another native twisted collar. If several record
directions are present, perform the corresponding whole product-block
installation rather than assigning one upper field independently to
two lower pairs.

Thus both the actual z[sigma] and the actual e[sigma] have typed
aliases. The actual retained retyping and higher comparison records
are full lifts through the stated trivial fibrations. Their base
values have just been installed; the relative anchored-record theorem
handles them in construction order.

The comparison (2.4) may depend semantically on e[sigma]: for example,
the L expression assigned to eta_z was constructed using e[sigma].
That is not a native attaching-type cycle. The type of the alias for
eta_z uses z_sigma and previously declared lower fields; after eta_z
is installed, the type of the alias for e[sigma] uses only old gauge
terms and that new alias. Native generator order is determined by
these written types, not by expanding the later L evaluation map.

##### 2.3 Termination

There are two dependencies, and they must not be conflated.

* The supplied arguments are processed by their proper finite raw
  expression trees. Every substitution argument is a proper subtree
  of the application currently being processed.
* After those arguments have normalizers, the expression b is
  processed by the already proved relative interface of the earlier
  constructor stage. Its arguments are treated by their existing
  records, rather than expanded again as unnormalized raw syntax.

Equivalently, a recursive path order places the new paired constructor
above all constructor labels in its source expression b and places a
term above each proper argument subtree. Replication of an argument
in b does not introduce a new unprocessed argument.

The upper record is processed by Section 2.2, followed by native
fullness of the installed collar. It is never sent back to the raw
operation case. A higher record degree therefore does not create a
cycle. Proper full-record faces are processed before a principal
field; this is a separate dimension order on the finite record being
installed.

##### 2.4 Ordinary substitution and the two choices of normalizer

Ordinary substitution preserves the operation name z, the anchor name
e, and every field of their paired annotation. A substituted record
does not become an independently selected same-image filler.

If two earlier normalization choices for b give chi_b^0 and chi_b^1,
their induced records satisfy, with the actual retained retypings,

\[
 \eta_z^i\simeq\chi_b^i;e[\sigma].
 \tag{2.5}
\]

The comparison of the two new normalizers uses the **same** actual
e[sigma]. Expand (2.5), use its actual inverse and cancellation, and
reduce to the already retained comparison between chi_b^0 and
chi_b^1. This is the same gauge cancellation used in comparison of
two native rectifications with the same delta system. It does not
compare unrelated endpoint-fibre choices.

All higher compatibility diagrams are native pastings in those known
base comparisons and the fixed actual package of e[sigma], followed
by complete relative endpoint lifts. Both actual record endpoints and
all previously assigned proper fields are retained. This supplies the
relative interface after substitution without making the chosen local
native retraction strictly substitution-natural.

##### 2.5 Prescribed-boundary fullness

Given literally parallel T' terms u,v over Delta, install their finite
typed dependency closure in one control presentation C. Their aliases
are literally parallel in C by the typed translation. For a strict
cell c:|u| -> |v| in nu K, the globular trivial fibration Pi gives a
native cell between those exact aliases with image c. Its evaluation
under J is a T' term with exact written type u -> v and strict image
c.

This argument needs a typed evaluation J:C -> Term_T'(Delta), as
required in Section 1. A surjective evaluation only into raw L, or a
collection of untyped preimages of the generators, would not prove
the conclusion.

#### 3. Minimal base still requiring verification

A sufficient base consists of the following data.

1. Native W operations and their native record operations.
2. Genuine n-ary G operations, with their actual complete weak tensor
   templates. Flat n-ary basis atoms are primitive here; they are not
   silently identified with bracketed binary values.
3. Native G rectification records: first the aliases for all actual
   G(t,parameter) values with their eta_t collars; then the actual
   delta_H records with their k anchors to the old gauge words. The
   strictification source on each input tensor-basis generator must
   be chosen in the output native basis algebra, on that generator's
   own expanded polydisc closure.
4. Polydisc flattening and unit pairs, with their actual native-basis
   normalizers and the uniform-family action that retains both
   preselected endpoint actions.
5. The whole product-block and anchored-lift interface for applying G
   and the retained record families to supplied input normalizers.

The non-older G call in item 3 is confined to native distribution.
Its recursion must use the lexicographic pair

\[
 \left(\sum_i \dim(u_i),\ \sum_i \#\operatorname{nativeHeads}(u_i)\right),
 \tag{3.1}
\]

with proper output faces dealt with in the first coordinate. The
native node count alone does not control lower faces of a native
head. Once all inputs are basis atoms, the prescribed polydisc
flattening pair connects the nested value to a native flat value.

No additional non-older operation is needed **if** item 5 retains the
same designated G aliases when several slots or normalization orders
meet. Independent one-slot rectifications with equal L evaluations
do not establish this. The combined cubical matching/relative
rectification construction is the needed justification: it retains
the actual proper-cube actions and their anchors, not merely their
strict images. This exact interface is the remaining base audit; it
cannot be replaced by an informal exhaustive list of rewrite overlaps.

#### 4. Application to original raw heads, conditional on the base

Once the base satisfies Section 1, the raw-head induction can avoid a
global normalization map L -> S on arbitrary marked contexts.

Suppose all original heads of degree less than d have been adjoined
to a controlled calculus T, and T has prescribed-boundary fullness
at unmarked original pasting arities. An original d-dimensional head
h has a literal boundary built from those earlier heads. T fullness
selects a term b of that **exact** written type and with the required
strict image. Generic unmarked L fullness supplies an actual full
anchor b -> h, retaining the proper unit records. Add h and that
anchor as the paired extension above. Head-and-anchor transfer gives
their action together; the paired-extension theorem preserves the
fullness needed for the next head degree.

Substitution arguments of h may have degree d, but their finite raw
parse is processed first as in Section 2.3. The head label appearing
in a proper boundary has smaller output degree. These are distinct
well-founded dependencies.

To return to the original syntax, use a typed auxiliary theory A with
maps alpha:L -> A and beta:A -> L. Alpha copies each original raw
head and destructor; beta evaluates that copy by the same original
operation and evaluates every auxiliary anchor by its selected actual
L term. Induction on head boundaries gives

\[
 \beta\alpha=1_L
\]

literally, including ordinary substitution and actual written types.
Applying beta to the coherent auxiliary tracks therefore gives the
required original L tracks. Injectivity of beta is unnecessary.

For original native heads and the selected actual atomic G heads,
alpha uses their existing base names. The fixed cylinder-bracketing
operations are chosen among those names, or the auxiliary cylinder
definition is literally their alpha-image. Thus alpha sends the
original generic cylinder context to the auxiliary generic cylinder
context with the same designated track variables, and beta sends its
written track type back to the original written track type. The same
statement holds for each finite stack. This type preservation must not
be replaced by equality of strict cylinder images.

DES action is the native actual-package action with its given forward
cylinder. This argument does not assert that a hypothetical global
normalization functor preserves the least inv judgment on every
marked context. Transported coinductive invertibility alone would not
justify that stronger syntactic assertion. At unmarked generic head
arities, the needed inv terms and their actual packages are the given
generic terms, and substitution retains their inv derivations.
The copied destructor names evaluate to the original actual DES
terms; they do not evaluate to independently reselected inverse
candidates. This is required for the displayed literal beta-alpha
identity.

#### 5. The one-native-pasting-parameter action needed by the base

There is a useful scope distinction in the mixed native comparison
data. A generic mixed square can have two native pasting parameters
Theta_H and Theta_K. Merely selecting its value by FULL over their
unmarked suspended concatenation does not establish coherent action
when both entire pasting assignments vary. The uniform-family theorem
keeps a fixed non-globe parameter inactive, and an independent gauge
argument in each parameter does not by itself compare the two actions.

The preferred normalization recipes need a smaller action theorem.
They use a primitive compatibility delta_H^F with **one** native
pasting parameter Theta_H, while its other parameters are individual
globes. Its joint native action follows from the existing theorems as
follows.

First apply the uniform-family theorem in any selected other globe
slots, with their actual cylinders fixed. The result is a globular
family F_gamma:X -> M, where M records those cylinder directions.
The action of delta_H^F in those slots is exactly the native-H
compatibility of F_gamma. Apply the native gauge theorem to a
Theta_H-shaped tuple of reversible cylinders in X. This gives the
remaining Theta_H-direction action of that actual compatibility.

For exact retention of the previously chosen cube faces, rectify the
finite F_gamma family relative to those faces before applying the
gauge formula. The endpoint and matching maps are the established
finite cubical matching equifibrations. The relative rectification
retains their actual anchors. Since the gauge formula is a native
expression in these same anchors, its restrictions are the prescribed
gauge formulas on every proper face. Native package and fusion records
give the composition comparisons. No strictification of the whole
diagram algebra H_Theta(X) is being assumed: the gauge theorem accepts
the actual Theta-shaped tuple directly.

The corresponding strong outer-leg action can be obtained by
differentiating the ordered slab sweep. If B_F is one of F's uniform
**polydisc** balancing families, the junction for delta_H^F is its
native-H compatibility delta_H^(B_F). The latter still has only one
native pasting parameter. The sweep uses its actual value and the
native action just established; it does not call its strong action.
Perform this construction simultaneously for all F and their
one-parameter compatibilities. This is the additional scope argument
needed when applying `r6-uniform-strong-slabs.md` to the preferred
normalization recipes.

Consequently those recipes may use native source corrections, the
one-parameter delta_H^G operations, their given argument normalizers,
and complete anchored q-lifts. Their strong action is compositional
and retains the previously selected G endpoint actions.

Mixed squares with two or more native pasting parameters can then be
used only as **actual values** while constructing the finite higher
normalization records. When such a value is needed as an auxiliary
operation, give it a fresh name paired with the constructed full anchor
to an older native gauge expression. Head-and-anchor transfer defines
the action of the fresh pair. It does not assert that the raw FULL
recipe already had that action. Distinct auxiliary names with the same
L evaluation remain distinct, as required in Section 2.

This scope distinction is essential. If a formal construction instead
retains an independently chosen mixed square as an older operation
with a preassigned joint action, the paired-extension theorem does not
retroactively prove that action. An explicit comparison with the new
paired action would then be required.

#### 6. Audit conclusion

The paired-extension mechanism explains why actual upper records and
their packages need not trigger an infinite raw-head normalization
recursion. The subsequent notes supply the relative base interface
required here:

* `r6-common-g-normalization-block.md` constructs one compatible VALUE
  diagram, including all source corrections and all actual proper
  records.
* `r6-normalizer-record-action.md` constructs its actions after closing
  the value diagram under balancing. Its source control algebra
  retains the actual compositional N balancing, and its finite-stage
  closure avoids recursion on a larger weak-postcomposition word.
* `r6-typed-native-block-interface.md` retains native source fields as
  formal names, before interpreting them into L. The source fields
  and every full q-record therefore have literal typed designations.
* `r6-registered-block-overlap-audit.md` supplies the whole-input
  registration invariant. It saturates the entire current input
  control before an approved collar extension, rectifies old weak
  families INSIDE the old native output control, and prevents adding
  an unanchored new path between two old G values.

With these interfaces, the paired-extension theorem applies to every
substituted formal schema. Actual raw L recipes with several native
pasting parameters are not declared controlled merely from FULL;
their later formal names are installed with retained anchors.

The raw-head induction in `r6-raw-head-completion.md` consequently
establishes Q1 under the R6 native premises. Its unmarked generic
ambient-one-dimensional inv terms have strict identity and, by the
support-reflection theorem, depend only on their one ambient object.
Their actual destructor expressions are therefore covered by the
supplied point-arity result. Ambient dimensions at least two use the
positive native-hom package theorem.

This audit does not claim Q2. The ambient-one-dimensional case needed
for Q3 is supplied separately by `r6-ambient-one-des-transport.md`.
An invertible ambient one-cell is a native zero-cell, so positive
native-hom package transport alone would not have supplied it. The
separate proof uses the actual left and right cancellation fields to
make post/prewhiskering native weak equivalences, corrects both
triangle defects in its explicit mate, and compares the resulting
actual mates through a mapping-path globular trivial fibration.

Its least-inv conclusion is syntactic: in the free formal mate context
every declared ambient cell of degree at least two is marked. Every
ambient-degree-at-least-two raw term is then inv by induction on its
derivation, using a positive hom-degree factor in each OP top Gray
atom. The native lifts are actual terms in that context, and admissible
substitution sends them to the arbitrary original context. No converse
from coinductive invertibility to the least inv judgment is assumed
there. Actual lambda and rho values are never reselected.

With that additional case, `r6-hr-implies-elementary-extension-action.md`
establishes Q3 for every well-formed marked base context Gamma. Its
base reflexive comparison uses the written unit-padded endpoints,
its positive-dimensional new value is handled by the native endpoint
equifibration, and its new-object case uses the actual right inverse
and rho cancellation. Thus the audited conclusions are Q1 and Q3;
Q2 remains outside the asserted conclusions.

#### 7. Final Q2 scope check

Let U be a native raw-term hom of a cylinder stack, S its full strict
localized hom, and T the corresponding unmarked tensor hom. Write
pi:U->S for strict interpretation and p:S->T for diagonal collapse.
The known signed chain contraction and basis collapses do not by
themselves prove prescribed-boundary lifting for pi. A coherent
prefix comparison on raw terms would not by itself do so either.

Even if further work made both p and p pi native weak equivalences,
two-out-of-three would give only that pi is a weak equivalence.
To conclude that pi is a globular trivial fibration one still needs
its equifibration property: the exact lifting of reversible target
cells with the already specified source data. The gaunt-target
argument used for a collapse to T does not apply to S, which retains
nonidentity invertible cells. Strict generation of S supplies values
at some representing boundaries; it does not supply the required
literal raw boundaries.

One proposed strengthening was to make the strict image of a prefix
comparison depend only on the strict image of the raw term. The
current native record lemmas do not establish that strengthening.
Their q/r/grid lifts retain actual endpoint terms, package fields,
and specified native base records. They do not additionally prescribe
the images of all new fields in S. In particular, an arbitrary actual
coinductive inverse package in a strict omega-category can have
nonidentity cancellation witnesses. Strictness of the target is not
an argument that those witnesses are identities. A dimension bound
on the forward parameters would need a separate simultaneous theorem
that every relevant higher package field has the required identity
image; the existing lifting statements do not include that theorem.

This limitation concerns only the proposed extra deduction of Q2.
The head transfer in `r6-head-and-anchor-transfer.md`, Sections 3--4,
requires actual relative native lifts and their invertibility. Its
generic normalizers have their prescribed images by unmarked-pasting
FULL, but the lifted action squares need not have any additional
prescribed image in S. The arbitrary-context destructor proof in
`r6-ambient-one-des-transport.md`, Sections 7--8, likewise requires
actual witnesses and derives least-inv syntactically. Neither proof
uses the unproved strict-image invariant. The additional Q2 audit
therefore leaves the Q1 and Q3 conclusions unchanged.

---

## Appendix A27

**Source note:** `r6-paired-standard-normalization.md`.

### Paired-record normalization for the standard calculus

#### 0. Status and the stronger induction invariant

This note replaces the term-only normalization argument in
`r6-standard-normalization-candidate.md`.  Its former interfaces now
have separate proofs:

* `r6-polydisc-face-intersections.md`: exact compatibility on all
  polydisc face intersections;
* `r6-common-g-normalization-block.md`: one common G/eta VALUE system;
* `r6-normalizer-record-action.md`: action of that complete system with
  the preselected endpoint records retained;
* `r6-typed-native-block-interface.md`: formal source fields and typed
  whole blocks under supplied-argument substitution;
* `r6-contextual-paired-extension-audit.md`: contextual pair closure,
  including the actual original upper record.

Generic mixed FULL recipes are used as values before their action is
proved.  A bare same-image filler is never declared controlled.  The
normalizer action theorem is the fixed-action step; a fresh auxiliary
mixed record uses the separately stated paired-extension step.

The normalization datum of a family is not just a pointwise cylinder
`eta_F : N_F => F`.  It is the following complete record:

1. a native tensor-basis expression family `N_F`;
2. a full reversible cylinder `eta_F : N_F => F`, with the specified proper
   records;
3. for every native head `H` in every eligible parameter position, a full
   square with the *specified* endpoint compatibilities
   `delta_H^(N_F)` and `delta_H^F`;
4. the finite higher native-substitution and face comparisons of those
   squares, retained as complete anchored records.

The compatibility of `N_F` in item 3 is computed from native evaluation,
the selected primitive G compatibility, and native SSC fusion.  It is not
an independent choice of a FULL filler.  In particular, the normal-form
family can have a formal name different from a polydisc name whose L
interpretation is the same finite raw term.

The induction below constructs all finite record degrees simultaneously
at a smaller family code.  Thus the square in item 3 for `eta_F` is
available when processing `Compat(H,F)`.  Invoking only the cylinder
action of `eta_F`, without that square and its specified endpoint systems,
would leave a gap.

#### 1. Typed pairs and their instances

A **paired schema** has a distinguished forward field `z`, a full
normalization cylinder from an old expression `b` to `z`, and the separate
actual inverse and cancellation fields of its principal marked fields.
The proper fields of the cylinder are part of its declaration.  The
native attachment is a twisted collar: after the proper fields have been
assigned, its principal type is `P(b) -> Q(z)`, where the pads in `P,Q`
are the assigned invertible proper fields.

A schema is admissible only when both of the following statements hold.

* Its attaching expressions use earlier schemas, its formal arguments,
  and proper fields of its own declared record.  The forward field and
  its upper normalization field are installed in one attachment; the
  upper field is not installed later as an unrelated cell between two
  old terms.
* Its interpretation is an actual finite L record at that written type.
  The action of the complete record is supplied by a uniform-family,
  gauge, native-package, or complete-anchored-lift theorem.  Equality of
  strict images is not a substitute for this actual interpretation.

Every field is a formal term of the auxiliary calculus S, and the native
evaluation of each installed alias is its declared S recipe before it is
interpreted in raw L.  Evaluation only into raw L would not prove S
fullness.

An instance replaces every formal argument and every field of the record
by one typed substitution.  Its source expression, its target expression,
its proper records, and its inverse-package fields are all substituted.

For a contextual instance whose old source is b[sigma], first normalize
that literal expression using its supplied argument normalizers.  If
chi_b:w_b=>b[sigma] is the result, the new value is paired with the
retyped paste chi_b;e[sigma].  The original upper record e[sigma] is
then retained by a second collar, anchored to the old gauge word
rev(chi_b);eta_z.  Keeping only the composite eta_z would omit the
actual original upper constructor.  This two-collar installation is
proved in `r6-contextual-paired-extension-audit.md`, Section 2.
There is no operation that changes only the principal entry of a stored
record.

##### Lemma 1 (instance order)

Suppose the schemas have a well-founded construction order, and the old
expressions of a schema use smaller schemas.  Arbitrarily nested typed
instances of the schemas admit a well-founded native attachment order.
The order can retain their actual substituted attaching terms.

**Proof.** Regard a complete paired record as one constructor label.
Its finite argument expressions are its children.  Treat native CaTT
expressions as finite syntax built from these labels.  A dependency is
one of the following:

1. a proper argument subtree;
2. an expression obtained by replacing the root label by smaller labels,
   with the old arguments substituted for their formal variables;
3. a proper globular or proper parameter-face field of the same record;
4. an earlier field of the complete flat-package, anchored-record, or
   typed native product-block attachment.

For cases 1 and 2 use the recursive path order with the schema order as
precedence.  This order is well founded: replacing a label by finitely
many smaller labels, with arbitrary duplication of proper arguments,
does not create an infinite descending path.  For case 3 refine the
label by its finite face degree.  Proper faces decrease this degree even
when a written native boundary expression has more head nodes.  Case 4
is the internal attachment order of the complete record, proved in the
native flat-package and whole-grid lemmas.  For a native product block
its formal source fields use exactly the typed computad order in
`r6-typed-native-block-interface.md`; their expanded raw L recipes are
not part of that order.  Its forward field and upper
mate are treated as a single collar block rather than ordered as two
independent cells.

A given finite expression has finitely many argument subexpressions and
uses finitely many schemas.  The preceding orders therefore give a
well-founded dependency relation on its required attachment blocks.
Well-order the set of blocks by a linear extension of this relation.
At each block the actual type is obtained by substituting already
assigned expressions in its declaration, so it is literally the
translated type, not merely a type with the same strict image.  This
proves the claim.  The same construction on the set of all finite
expressions gives the possibly transfinite presentation.  Every finite
term uses a finite initial portion of its dependencies. ∎

This lemma concerns the formal constructor code.  The finite L expression
interpreting an upper field can mention the raw L expression interpreting
a later formal alias.  Such semantic dependence is not an edge in the
native attaching-type relation.  The interpretation is a map from the
free native presentation, not a claim that its image is a native
subcomputad of the raw L syntax.

##### Lemma 2 (paired-instance fullness)

Fix an unmarked original pasting arity
`Delta = Sigma Theta_1 wedge ... wedge Sigma Theta_m` and one outer
interval `[a,b]`.  Let `K` be the tensor of its original native pasting
complexes.  Start with the chosen finite native weak tensor-basis
presentation `C_0 = W(K^w)`.  Suppose every nonnative constructor instance
of a typed syntax S has an admissible installation as in Lemma 1, with
old source expressions in the current control presentation.  Then every
literal S boundary over Delta has prescribed-boundary fullness at its
strict K image.

**Proof.** Native SSC makes `C_0 -> nu K` a globular trivial fibration.
The attachment order of Lemma 1 constructs a free native control
presentation `C_Delta`.  Each successor block is a completed native
collar, or a completed relative product of such collars.  The native
collar and rectangular-grid theorems give a retraction and the left
lifting property against native equifibrations.  Transfinite composition
preserves that left lifting property.  Consequently
`C_Delta -> nu K` is a globular trivial fibration, by the completion lemma
in `r6-controlled-alias-collars.md`.

Translate a formal S application to its designated forward alias, every
retained field to the designated field of its installation, and a native
head to the same native head on translated arguments.  Lemma 1 makes
this a typed native map, because every alias was declared at precisely
the translated attaching type.  Its evaluation in L is the original S
interpretation.  No injectivity of evaluation is required.

For literally parallel S terms `u,v`, translate their actual written
boundary and lift the requested strict cell through
`C_Delta -> nu K`.  The resulting native term is a finite expression in
the aliases and their retained record fields.  Interpreting those fields
as their formal S recipes gives an S term at exactly `u -> v`; interpreting
again in L gives the same written L type.  This argument also lifts every
further prescribed higher boundary. ∎

#### 2. The finite code grammar

The relevant code grammar is

```
Family
  = NativeExpression
  | AtomicG
  | PolydiscRecord name
  | Compatibility slot nativeHead Family
  | AnchoredLift mapCode baseRecord properRecords
  | ActualPackage Family
```

A name in `PolydiscRecord` denotes a selected uniform family and its
complete actual parameter and globular records.  All selected polydisc
normalizers are admitted names.  The term interpreting a name is not
reparsed into this grammar.  Two names can interpret as the same L term
and still have distinct declared records.

`Compatibility` includes the native compatibility and rectification
records of every eligible uniform family, including a normalizer family.
Restricting it to the primitive G family would not be closed under the
normalization construction.

`AnchoredLift` denotes an entire selected lift of a stated native
globular trivial fibration.  Its base, proper boundary, endpoint records,
and the equations making the lifting problem well typed are fields of
the constructor.  There is no constructor for a bare same-image filler.

The code order is its construction order.  In the Compatibility case,
its family argument is a proper subcode.  In the AnchoredLift case, its
base candidate and its proper records precede the lift.  ActualPackage
uses the given forward record.  Higher record degree does not increase
the number of active parameter slots in the uniform-family action
induction.

#### 3. The verified G base and the relative block interface

Use actual n-ary atomic G heads with their written native tensor
boundaries.  For a single spatial factor the basis is the ORIGINAL
variable context; unary G is a native W head, not a substitute basis
variable.  For at least two factors the mixed flat G atoms are the
native tensor-basis generators.  The zero interval uses complete
point-arity HR and point FULL.

The common-G value theorem chooses sources in W(K_out^w), constructs
one eta family, and compares every native input slot against that SAME
family.  Its induction is on

`(sum of input native degrees, sum of native head-node counts)`.

Proper faces may increase the written head-node count, so the first
coordinate is essential.  A genuinely mixed argument lies on a shorter
original outer interval; that outer-interval induction supplies its
input normalizer before the native distribution recursion starts.
Basis starts and their source values are selected on each generator's
own expanded polydisc closure.

The value theorem uses the selected generic mixed diagrams as values,
not as independently controlled operations.  The normalizer-record-
action theorem then completes the balancing value diagram in finite
stages, constructs native slot action simultaneously for that union,
and performs the strong sweep.  Its source-record presentation extends
the native basis by already controlled ONE-input whiskering blocks for
the degree-zero outer legs.  It therefore retains the ACTUAL
compositional action and balancing records of the native source word;
it does not replace them by an arbitrary same-image native path.
This supplies the fixed-action eta and k records required by the base.

For an arbitrary actual argument, apply the G interface to its SUPPLIED
normalizer collar as a whole.  The native tensor product block installs
its source fields, G values, full eta records, and actual packages.
One does not recursively process the raw expression of the new
higher-dimensional normalization field by the input-degree measure.
The relative product and cube matching maps retain all earlier faces.

Each native source field F(g) of this block has a formal standard name
with exactly its native attaching word.  Its designation into the
control presentation uses that name, not the expansion of its later
raw L interpretation.  The complete q-record supplies its action.
If a G term already has a designated alias, retain it and use the fixed-
action comparison with its existing normalizer.  No two generators are
identified because their L evaluations happen to agree.

These statements are the typed whole-block theorem, Sections 2–6.
Together with the common value and fixed-action theorems they give the
relative normalization interface for G: old operations accept arbitrary
arguments once the actual argument normalizers have been supplied.
The value portion of a block can be used before its action portion;
the later action portion uses the completed fixed-action comparison
system.  This is the value/action order used in the reindexing proof.

#### 4. Polydisc records

For a selected uniform polydisc family F, the face-compatible native
retraction gives a native tensor-basis word family `N_F` and its full
actual normalizer `eta_F`.  The generic inputs of `N_F` are the same
polydisc inputs as those of F; it uses only native expressions and
atomic G.

Select the native-H compatibility of the normalizer at the specified
endpoint systems `delta_H^(N_F)` and `delta_H^F`.  This square is chosen
in the generic unmarked context obtained by replacing the relevant
globe parameter by H's original native pasting arity.  All remaining
parameters are unchanged.  Unmarked L FULL applies to that context and
to the actual boundary of the square.  Its strict image is the stated
identity square.  Repeat in the higher record degree, retaining all
proper faces.  These are initially VALUES.  The normalizer-record-action
theorem applies to their complete weak-family diagram, retaining the
fixed endpoint compatibility systems.  Its one-pasting-block gauge and
differentiated sweep control the actual normalizer with that endpoint
action.  This is not an assertion that an arbitrary filler over a fixed
native pasting parameter is natural.

For an arbitrary S substitution sigma, first normalize its finite
argument records.  The controlled action of F compares `F[sigma]` with
F evaluated on the normalized arguments.  The substituted polydisc
normalizer then compares that value to `N_F` evaluated on those
arguments.  Section 3 normalizes the latter expression to the original
Delta tensor basis.  Compose these full records and retain the native
fusion and retyping fields.  The complete normalized weak-family
record, rather than only its principal cylinder field, is retained.

Declare `F[sigma]` together with that full normalizer as one paired
instance.  The source is already a native expression on old aliases;
proper values and proper normalizers precede the principal value in
face degree.  Its formal anchor remains an installed field.  If the
same raw L term is also named by another PolydiscRecord constant, that
other name receives its own typed installation; the two aliases are not
identified.

#### 5. Compatibility of a general family

Let a family code F already have the complete normalization record of
Section 0.  Consider `D = Compatibility(j,H,F)`.

The normalized family `N_F` has its canonical compatibility
`delta_H^(N_F)`.  The corresponding square of the already constructed
eta_F record has the exact two boundary paths

`R_H(eta_(F,sigma)) ; delta_H^F[sigma]`

and

`delta_H^(N_F)[sigma] ; eta_(F,H[sigma])`,

with the appropriate grid evaluation in the inactive parameters.
The full record includes all proper face comparisons and actual unit
and fusion retypings.  Solving this square for its delta_H^F edge uses
only native time reversal, its actual packages, and native pasting.
It gives an actual full normalization of D to an old native expression
in `delta_H^(N_F)` and the eta_F fields.

Adjoin D as the new value and that square as its upper collar.  Its
attaching type uses the old F and eta_F instances and the proper D
fields.  The higher compatibility fields of D are installed by the
same argument at the next finite record degree.  They use the
corresponding higher fields already retained for eta_F.  The induction
parameter is the proper code F, not the cell dimension of the square.
There is no recursive call to normalize `Compatibility(H,eta_F)` while
constructing this collar.

For a compatibility name whose endpoint action has already been fixed,
the upper square uses the fixed-action normalizer-diagram theorem; the
preselected action is retained.  A genuinely new auxiliary higher mixed
name is installed as a paired extension from its old native gauge
expression.  Head-and-anchor transfer then constructs its action and
its upper anchor together.  That second procedure is not used to replace
the action of an already controlled one-pasting-block compatibility.
These are the two distinct action clauses of the contextual paired-
extension theorem.

#### 6. Native expressions, full lifts, and actual packages

Native expressions preserve typed normalization records by native
cylinder evaluation and fusion.  Their normal forms are the same native
expressions evaluated on normalized inputs.

For a complete selected q-lift record u, first normalize its full base
record and proper records.  In the current native control presentation,
choose a native record `u_0` over that normalized base using the stated
native globular trivial fibration q.  Evaluation sends it to an actual
L record over exactly that base.  The map

`r_q : R(C) -> (C x C) x_(B x B) R(B)`

is a globular trivial fibration.  Apply it to the base normalizer with
both actual record endpoints `u_0,u` fixed.  It produces the whole
normalizer of u at the already assigned proper fields.  Iterating this
relative endpoint construction supplies the higher anchored records.
This is an admissible paired installation; it does not treat the fibre
of a mere endpoint equifibration as contractible.

For ActualPackage, retain the given forward record.  The relative
flat-package theorem supplies the two actual inverse candidates and
both actual cancellations, with their already prescribed proper fields.
The native package attachment and its comparisons are a whole block.
No equality between the left and right candidates, or between a
cancellation and an identity, is imposed.

The output of each construction is a finite expression in previous
record fields and a complete new anchored record.  A transport output
is not inserted as an unanchored generic head.  If it is used later as
an S term, its designated name refers to that retained record field.

#### 7. Ordinary substitution and generic choices

Ordinary substitution preserves the constructor code.  It changes the
actual argument expressions and substitutes every field of each
retained record together.  The declaration of a paired instance
therefore remains a native twisted-collar declaration with exactly the
substituted weak attaching terms.  Lemma 1 applies again in the target
arity.  The preferred order used to normalize those target arguments
need not agree with the order obtained by substituting an earlier
normalization.

When a rectification is recomputed on the target free native source,
the substituted old rectification and the new one rectify the same
actual family with the same generic compatibility records.  The
rectification-comparison theorem retains both endpoint functors and
compares their actions.  The complete comparison is installed as an
anchored record.  Multiple substitutions use the finite-family
coherence theorem for these same gauges.  Consequently no normalization
choice depending only on the strict image is claimed to be natural.

For a newly chosen raw-head normal form, choose one actual S term
`N_h` over the generic original arity, at its already translated literal
boundary.  Every later instance is `N_h[N(sigma)]`.  This is a syntax
substitution, not a claim that locally selected native retractions
commute with sigma.

#### 8. Standard fullness and exact-boundary head extension

**Standard fullness theorem.** Under the R6 premises and the native
lifting theorems cited above, the typed standard calculus S has coherent
strong-cylinder action and all-dimensional prescribed-boundary fullness
on every unmarked original pasting arity.

**Proof.** The common-G value theorem and normalizer-record-action theorem
supply the common typed value/action system.  The typed native block
theorem supplies its relative argument interface.  Polydisc records,
complete compatible native-H records, packages, and full lifts have the
paired installations in Sections 4–6.  The contextual paired-extension
theorem preserves that interface and retains the original upper fields.
Lemma 1 orders every finite typed dependency closure.  Lemma 2 then
lifts each prescribed boundary through its full native control
presentation and evaluates the resulting native term in S.  All actual
weak attaching terms and actual inverse-package fields are retained. ∎

The extension to original raw heads can avoid a global normalization
map from arbitrary marked L contexts.  At original head degree d,
suppose the proper boundary heads have already been copied into a
controlled calculus T with this fullness property.  The new head h
has a literal written boundary in T.  Fullness at h's original unmarked
arity supplies an old T term b of that EXACT type and with the required
strict image.  Generic unmarked L FULL supplies the actual full anchor
from b to h, with the prescribed proper unit records.

Adjoin a fresh auxiliary copy of h and that complete anchor as a paired
extension.  Head-and-anchor transfer supplies their coherent strong
action simultaneously.  Contextual paired extension preserves the
fullness required by the next head degree, even when substituted
arguments use newly adjoined heads: their finite argument trees are
processed first and their normalizers are supplied to the old relative
interface.  The actual DES terms are handled by the native package
construction with the given forward cylinder; their two inverse
candidates and their cancellations remain distinct.

Let alpha copy every original head and destructor into this auxiliary
theory and let beta evaluate the copies by the SAME original L heads
and actual DES terms.  Auxiliary records are evaluated by their selected
actual L terms.  Ordinary substitution and written types give
`beta alpha = id_L` literally.  The fixed cylinder-bracketing operations
are copied with their designated names, so alpha and beta also preserve
the actual generic cylinder context and its recursive track types.
Applying beta to the auxiliary tracks gives HR for the original head,
with its previously fixed proper tracks, literal generic substitution,
and coherent composition in every dimension.

This is the Q1 route.  The proof does not infer unrestricted FULL on all
marked contexts, and it does not replace a cylinder's actual written
faces by their strict images.  It also does not assert a general
inv-preserving normalization functor on arbitrary marked contexts;
the original inv judgments and DES operations are copied and evaluated
literally.

---

## Appendix A28

**Source note:** `r6-head-and-anchor-transfer.md`.

### Transferring strong action along a full normalization cylinder

#### 0. Exact conditional statement

This note isolates the final transfer step for R6. Its hypothesis is a
controlled standard calculus S with the following specified data:

1. S terms interpret as actual L terms, including their written types.
2. S has coherent strong-cylinder action in every dimension, with
   substitution performed on fixed generic terms.
3. For each raw head h under consideration there is an S normal form
   N_h at the **translated literal boundary**, and a full generic
   normalization cylinder

   \[
   \eta_h:N_h\rightsquigarrow h.
   \tag{0.1}
   \]

   The proper fields of eta_h are the already fixed normalization
   cylinders of the proper boundary terms.

Under these hypotheses, coherent strong action transfers to h and to
its entire normalization record eta_h simultaneously. The transfer
does not require a prior action of the new raw term eta_h. The proof
uses a globular trivial fibration with both record endpoints fixed.

This is a conditional transfer theorem. Establishing the required
standard calculus and its prescribed-boundary normal forms is a
separate obligation. The theorem must not be used to assume that
obligation.

#### 1. The native record map

Work in one native hom algebra Y. Its reversible-cylinder endpoint map

\[
p=d_0:R(Y)\longrightarrow Y
\tag{1.1}
\]

is a native globular trivial fibration. Lemma 1 of
`r6-rectification-comparison-and-genericity.md` therefore makes

\[
r_p:R(R(Y))\longrightarrow
 (R(Y)\times R(Y))\times_{Y\times Y}R(Y)
\tag{1.2}
\]

a globular trivial fibration. On a full cylinder Phi in R(Y), this
map records its two actual time endpoint records and its image under
R(d0). In particular it retains both endpoint normalization cylinders;
neither is freely reselected by the lift.

#### 2. Putting the two endpoint normalizers in the same hom

Let C_str(Delta) be the generic strong cylinder for the arity of h.
Suppose h has ambient degree d>=1, so its native hom degree is
n=d-1. The two endpoint instances of (0.1) initially lie in the
endpoint native homs of Delta^- and Delta^+.

The fixed strong-cylinder convention uses a right outer leg on the
minus side and a left outer leg on the plus side. Apply the controlled
right and left G transport to the two full native cylinders eta_h^-
and eta_h^+, respectively. The left-slot time transposition is the
actual construction in `r6-left-grid-and-slab-audit.md`; it is not an
unsigned Gray-factor swap. The result is a pair of full n-cylinders
in a single native hom Y:

\[
\begin{aligned}
a^- &: N^-_L\rightsquigarrow h^-_L,\\
a^+ &: N^+_R\rightsquigarrow h^+_R.
\end{aligned}
\tag{2.1}
\]

The subscripts L,R name the complete written whiskerings specified by
the cylinder convention. They are not only their strict images. The
G transport theorem retains all proper normalizer fields. Its
rectification-comparison records align the endpoint values with the
already selected generic whiskering operations and their actual
substitutions.

The controlled strong action of N_h supplies a full n-cylinder

\[
\gamma_N:N^-_L\rightsquigarrow N^+_R
\tag{2.2}
\]

in Y. Its proper fields are the already selected actions of the
translated proper boundary terms. Thus

\[
(a^-,a^+,\gamma_N)
\tag{2.3}
\]

is an actual n-cell of the pullback target of (1.2).

#### 3. One lift constructs the head track and the anchor track

Assume the proper boundary heads and their normalization records
already have coherent action. Their retained actions supply a full
globular boundary for a proposed n-cell Phi in R(R(Y)). Its two time
endpoint boundaries are those of a^-,a^+, and its R(d0)-image boundary
is exactly the boundary of gamma_N. This compatibility is part of
the literal translated-boundary hypothesis in Section 0.

Apply the globular-boundary lifting property of (1.2) to that boundary
and to the actual target (2.3). It yields

\[
\Phi_h\in R(R(Y))_n,
\qquad r_p(\Phi_h)=(a^-,a^+,\gamma_N),
\tag{3.1}
\]

with every prescribed proper field retained. Set

\[
\gamma_h=R(d_1)(\Phi_h).
\tag{3.2}
\]

Then gamma_h is a full reversible n-cylinder in Y. Its two endpoint
n-cells are literally h^-_L and h^+_R by (3.1). Its proper globular
fields are literally the previously chosen tracks of the proper
boundary terms of h, because those were the d1-images of the boundary
fixed in the lifting problem. Consequently its principal value has
exactly the required track type T(h).

The complete Phi_h is simultaneously the action on the normalizer
eta_h. It is a square whose controlled side is gamma_N and whose
other side is gamma_h. The usual native square-prism reading, with
the actual unit and padding comparisons retained, gives the track
of every principal field of eta_h. One does not first prove HR for
eta_h as an unrelated raw head. Its track and h's track are selected
by the single relative lift (3.1).

For n=0 the same construction applies with empty proper native
boundary. It produces the ambient two-cell track of an ambient
one-cell head. Ambient degree zero contributes variables only and
requires no coherence-head transfer.

#### 4. Composable cylinders and higher coherence

For two composable strong cylinders, the controlled S action gives
the specified comparison between the direct N_h track and its pasted
track. Controlled G transport supplies the corresponding comparison
for the two whiskered normalization endpoint records. Native cylinder
fusion aligns the actual pasting brackets. These data give the full
base comparison between the direct and pasted triples (2.3).

Both actual lift records (3.1) are retained. Apply the relative
endpoint map of the globular trivial fibration r_p to that known base
comparison, with the already selected proper comparison fields.
Lemma 1 makes this relative endpoint map another globular trivial
fibration. It therefore gives a comparison between the **two fixed
actual lift records**. Applying R(d1), and the fixed native square
flattening, gives the required comparison for gamma_h.

Repeat with the next relative endpoint map for every further finite
coherence diagram. Each step retains both actual previous records,
their prescribed proper fields, and their specified controlled base
coherence. The construction uses no assertion that arbitrary parallel
paths in Y are connected. Only the fibres of the displayed globular
trivial fibrations, with their complete base data, enter the argument.

Every output is an actual finite term when the construction is
performed in the free native syntax with the full forward records and
their separate flat inverse packages. Interpreting those variables
by the already available L terms yields L terms in the original
generic strong-cylinder context. Their inverses and cancellations
remain distinct actual fields. On a cylinder stack the R6 marking
criterion additionally gives their required inv derivations.

#### 5. Generic substitution

Choose (0.1) and the lift (3.1) once for the generic head and its
generic strong-cylinder arity. An actual head application uses their
literal substitution. Substitution preserves every type equation in
the lifting target and the prescribed proper fields.

When an auxiliary native rectification or parameter-grid presentation
is used during construction, its comparison with the substituted
generic choice is the rectification comparison theorem, together with
the retained lift-record comparison of Section 4. Thus no fresh
representative is selected merely because two instantiated terms
have equal strict image.

For the complete recursive term translation, orient the normalizer
from the translated term to the raw term. If h has normal form N_h
and sigma is an actual argument tuple, the unretpyed normalizer is

\[
\operatorname{Act}_{N_h}(\boldsymbol\eta_\sigma)
\ ;\ \eta_h[\sigma].
\tag{5.1}
\]

Its source is N_h[N(sigma)] and its target is h[sigma]. The controlled
S substitution and fusion records compare the written lower fields
with the already selected normalizers of the proper boundary terms.
Relative full-record retyping makes those fields literal and retains
the retyping. The usual two-phase induction supplies native-term and
head-substitution comparison records. Crucially, (5.1) applies only
the already controlled N_h to the argument normalizers; it does not
apply eta_h to them.

#### 6. A well-founded auxiliary head extension

The transfer can be organized in an auxiliary syntax. At original
raw-head degree d, adjoin the d-dimensional head h together with the
entire full normalization record (0.1) and its action supplied by
Sections 1–5. Proper boundary terms have lower original degree, so
their heads and normalization records have already been handled.

Some fields of a lower head's normalization record have degree d or
greater. They are nevertheless earlier data because the induction
index is the degree of the original head being normalized, not the
degree of every auxiliary record field. Sections 3–4 construct the
whole action of each new record as a relative lift; they do not create
a recursive request to normalize it as a fresh arbitrary raw head.

If the standard normal form N_h exists at the translated written
boundary, unmarked-pasting L FULL supplies (0.1) generically with the
already fixed proper normalization fields: its strict image is the
identity comparison between the equal strict values of N_h and h.
This interprets the auxiliary head and anchor in actual L. The
interpretation need not be injective. Distinct auxiliary record names
may evaluate to the same raw expression, and the argument never
requires a native computad inclusion of their image into the raw
term algebra.

Thus raw-alias overlaps do not invalidate this **existence** transfer.
They would still matter for a separate assertion that the raw term
algebra itself is a specified cellular extension. No such assertion
is needed here.

The remaining decisive hypothesis is the existence of the coherent
standard calculus S and of N_h at every translated weak boundary.
The construction above closes the subsequent head/normalizer action
recursion once that hypothesis has been proved.

#### Dependencies

This note uses only the R6 native path and grid results, the controlled
S data explicitly assumed in Section 0, and the stated unmarked L
pasting fullness for selecting the generic normalizers. In particular
it does not import the separate full-unary Q rectification premise.

---

## Appendix A29

**Source note:** `r6-raw-head-completion.md`.

### Completing the controlled calculus by all original heads

#### 1. The base interface

Let T_0 be the typed controlled calculus constructed from native W,
atomic mixed G, the complete polydisc normalization records, and the
native anchored records used to construct them. The following are the
precise inputs to this final step:

1. Every T_0 term has an actual L interpretation at its written type.
2. Its operations and full records have coherent strong-cylinder
   action, including units, substitution, and action on supplied higher
   comparison records.
3. It has the relative normalization interface of
   `r6-contextual-paired-extension-audit.md`, Section 1. In particular,
   older expressions may be applied to arbitrary actual arguments once
   their full normalizers have been supplied.
4. On every unmarked original pasting arity it has prescribed-boundary
   fullness at the strict Gray image, with the actual T_0 boundary
   terms retained.

The common-G normalization block and the contextual paired-extension
theorem establish items 3--4 once their native inputs are accepted.
The uniform native-slot theorem and the ordered strong slabs establish
item 2; native slot action alone would not establish it.

The proof below uses these four interfaces. It does not require a
normalization functor L -> T_0 on arbitrary marked contexts.

#### 2. Which induction is used

An original coherence head is a finite formed expression: its arity
and its boundary terms must be formed before that head is introduced.
Use the resulting well-founded formation order on original head
labels. In the ordinary dimension-stratified presentation this can
be organized by output degree, with the proper terms of a head in
lower degrees. Alternatively, induction on the full finite formation
tree gives the same ordering without a separate dimension convention.

Auxiliary normalization records of an earlier head are treated as the
whole already installed record. Their higher-dimensional fields do
not become later original heads that must be normalized afresh.
Thus a head of output degree d may bring arbitrarily high coherent
auxiliary records without invalidating the induction on original
head labels.

Within an actual head application, normalize finite argument syntax
before using the interface for its head label. A substitution argument
may have the same output degree as the application; it is nevertheless
a proper argument subtree. The contextual paired-extension theorem
separates this syntax recursion from the earlier-label recursion.

#### 3. One new head and its whole anchor

Suppose T already satisfies Section 1 and includes the original heads
used in the boundary of an admitted head

\[
 h=\operatorname{coh}_{\Delta,B}.
\]

Original native heads and the selected atomic G heads already have
their base names and actions. They are retained, rather than copied
again with a new action. The present extension concerns the remaining
original head labels.

Its original arity Delta is an unmarked globular pasting context, and
its written type B is already a T type. By T fullness choose

\[
 b_h:B
\]

with exactly the strict image of h. In the operation case that image
is the total Gray cell; in the coherence case it is the required
strict identity. This choice is made once in the generic arity.

Add a fresh auxiliary copy of h. Unmarked L FULL selects a full
reversible anchor

\[
 e_h:b_h\rightsquigarrow h
\tag{3.1}
\]

with the actual prescribed proper unit records. Here b_h and h have
the same literal boundary B. The full cylinder (3.1), rather than
only a top parallel arrow, is retained so that every later lifting
problem has its specified proper fields.

Its principal and higher identity-image fields have inv derivations.
For ambient degree at least two, include such a field in the minus
endpoint of C_str(Delta), apply the given cylinder marking criterion,
and substitute the admissible diagonal back to Delta. Point identities
use COH-inv directly. Complete the fields by the actual separate DES
packages; no cancellation or inverse is identified with an identity.

Apply the head-and-anchor transfer theorem to (3.1). The action on b_h
is already known. That theorem constructs the action on the new h
and on its whole anchor simultaneously, with the already selected
proper boundary actions retained. It uses the relative endpoint map
of d_0:R(Y)->Y, a globular trivial fibration, and then its iterates.
Thus it does not assume the action of the new raw anchor in advance.

The new h is a fresh auxiliary operation, so no preexisting action on
this auxiliary copy needs to be preserved. When another auxiliary
name has the same L value, it remains a different formal name. The
evaluation map is not asserted to be injective.

The contextual paired-extension theorem now applies to the pair
(h,e_h). It retains the actual original e_h separately from its
composite normalization, and preserves the relative interface and
unmarked-arity fullness. This supplies the induction hypothesis for
the next original head.

#### 4. Actual inverse destructors

There is a dimension distinction. For ambient degree at least two,
the forward cell has positive dimension in one native hom, so the
native package theorem applies directly. For an ambient one-dimensional
inv term over an unmarked original arity, support reflection and its
identity strict image show that it depends only on one outer 0-cell.
It is therefore literally a point-arity term. A point strong cylinder,
and a finite stack of them, is an unmarked path context. Unmarked L
FULL fills the exact track and higher comparison types there, with
their already specified proper records. This includes the actual
point-arity DES expressions, without simplifying any destructor.
Thus the Q1 induction does not assume that a nonidentity marked
ambient 1-cell is a positive-dimensional cell of a fixed native hom.

The formal auxiliary calculus retains each of

\[
 t^{-l},\quad t^{-r},\quad\lambda_t,\quad\rho_t
\]

as its original constructor. Its action is the native actual-package
action, applied to the supplied forward cylinder and to the two actual
endpoint packages. All four target expressions are obtained by
ordinary substitution; even when t specializes to an identity, its
destructor expressions are retained as those expressions.

In the generic unmarked normalizations needed for Section 3, the
required inv judgments have actual derivations as above. In a marked
application, the original inv derivation is copied and substituted.
The argument does not infer the least inv judgment in arbitrary marked
contexts merely from coinductive invertibility.

The inverse and cancellation records are handled by their native
paired-package attachments and their retained relative lifts. They
therefore preserve the normalization interface. They do not require
an independent stronger FULL theorem for marked contexts.

#### 5. Limits and return to the original syntax

At a limit stage take the union of the compatible auxiliary signatures
and their selected records. Every term, type, inverse derivation, and
individual coherence uses finitely many fields. A requested boundary
therefore appears at some earlier stage, where fullness was already
proved. Its filler remains at the same actual written type at the
limit. The same argument retains the coherent action records.

Let A be the resulting auxiliary calculus. There are typed maps

\[
 \alpha:L\longrightarrow A,
 \qquad
 \beta:A\longrightarrow L.
\]

Alpha copies every original variable, head, mark derivation, and
destructor. Beta evaluates each such copy by that very original
constructor and each auxiliary record by its chosen actual L term.
For the original native and selected atomic G heads, alpha uses their
existing base names. Choose the fixed cylinder-bracketing operations
among those names, or define the auxiliary cylinder convention as
their literal alpha-images. Then alpha sends the original generic
cylinder context to its auxiliary cylinder context with the same
designated track variables, and beta returns every written type
literally. This holds for finite stacks as well.
Induction on the original formation and substitution derivations gives

\[
 \beta\alpha=1_L
\tag{5.1}
\]

literally. This is a syntactic identity, including the written types
and substitution tuples. It does not identify two auxiliary names
whose L interpretations happen to agree.

For an original generic head h, apply beta to the constructed strong
track of alpha(h). Equation (5.1) makes its endpoints the original
written whiskerings of h^- and h^+. Its proper fields are exactly the
beta-images of the earlier selected proper tracks. Hence the principal
field has the required type T(h), with no strictification of its weak
attaching terms.

The track is inv by the supplied cylinder marking criterion; the
construction also retains its actual inverse packages. Generic
substitution of the complete auxiliary record followed by beta is
ordinary L substitution. Thus the choices commute with substitution
in the stipulated generic-choice sense.

Units, comparisons for composable cylinders, and all finite higher
coherences are transferred by the same beta. In the head-transfer
step each is a relative lift with both preceding actual records and
its known controlled base diagram fixed. Therefore these comparisons
are not reselected solely from their strict images.

This establishes Q1 once the four base interfaces of Section 1 have
been verified. They are established by the preceding controlled-family,
typed-block, and contextual-pair proofs in the consolidated report.
Together with the arbitrary-context ambient-one DES construction in
`r6-ambient-one-des-transport.md`, the implication proved in
`r6-hr-implies-elementary-extension-action.md` gives Q3 for arbitrary
well-formed marked Gamma using the transferred unit and higher records.
No assertion of Q2 is used in either argument.

---

## Appendix A30

**Source note:** `r6-ambient-one-des-transport.md`.

### Strong transport of the actual ambient-one DES package

#### 0. The missing dimension and the convention

Native package transport handles a forward cell of positive native
hom degree.  An ambient one-cell t:x->y has native degree zero and its
inverse changes the outer hom.  It therefore requires a separate
argument.  This note gives that argument in an arbitrary L context;
no FULL assertion for that context is used.

Composition `a;b` means first a, then b.  Fix actual marked data

`t:x->y`, `l=t^(-l):y->x`, `r=t^(-r):y->x`,

`lambda:l;t=>id_y`, `rho:t;r=>id_x`,

with their actual separate inverse packages.  The construction never
identifies l with r and never replaces lambda or rho by another
cancellation value.

Suppose the forward strong track is the given invertible two-cell

`alpha:t^-;h_y => h_x;t^+`.

All its proper fields and the coherent comparisons of its given system
are retained.  The goal is to construct the tracks of the actual l,r,
lambda,rho and then their further actual DES fields.

#### 1. Either specified inverse is a two-sided weak inverse

The standard native associators and unitors are written implicitly in
this section; every formula denotes the corresponding full bracketed
record with those actual fields retained.

There is an actual invertible two-cell c:r=>l given by the paste

`r => (l;t);r => l;(t;r) => l`.

The first step uses the inverse of the ACTUAL lambda, whiskered by r;
the last uses the ACTUAL rho, whiskered by l.  The middle step is the
specified associator.  Consequently a right cancellation for l is

`nu_l : t;l => t;r => id_x`,

using the actual inverse of c followed by rho.  A left cancellation
for r is

`mu_r : r;t => l;t => id_y`,

using c followed by lambda.  The outer given cancellations lambda and
rho are unchanged.  The newly derived nu_l and mu_r are auxiliary
records; no triangle identity is asserted for either pair.

All these two-cells are inv by the L rules: lambda,rho and their chosen
inverse fields are inv; whiskering an inv positive hom-dimensional
cell is inv by INV-fac; native associators/unitors are COH-inv; native
composition preserves inv by OP-inv.

#### 2. Whiskering by t is a native weak equivalence

For a fixed outer object a, postwhiskering gives the actual weak-native
map

`P_t : U(a,x) -> U(a,y)`, `P_t(v)=G(v,t)`.

Postwhiskering by l gives its weak inverse Q.  The counit
`P_t Q=>Id` is the full natural record obtained from the actual
lambda:l;t=>id_y, native association, and unitors.  The unit
`Id=>Q P_t` is obtained from the inverse of the derived nu_l.
Their native-input actions are primitive G action on these GIVEN
invertible two-cells, plus native fusion.  Their construction does not
ask for the strong track of lambda or nu_l.

Rectify P_t and Q on their free native input homs to strict native maps
F and Q_bar.  The actual unit and counit above, together with their
rectification gauges, give complete comparison families between
Q_bar F and Id, and between F Q_bar and Id.  The relative native
rectification theorem makes these comparison families strict native
maps into the reversible-cylinder algebras, retaining the two strict
endpoint maps.  Thus both composites are weak equivalences: if
H:X->R(X) has one endpoint Id, the fact that both endpoint maps
R(X)->X are globular trivial fibrations and two-out-of-three give
that H and its other endpoint are weak equivalences.  Two-out-of-six
then makes F and Q_bar weak equivalences.

The prewhiskering version is obtained in the same way, using the
actual right inverse r and its derived left cancellation mu_r.
It retains the specified raw G-whiskering values through the full
rectification gauges.  No strict equality between a whiskering map
and its native rectification is used.

The weak-equivalence facts used here are the native theory's
2-out-of-three and 2-out-of-six results: Fujii--Hoshino--Maehara,
*omega-weak equivalences between weak omega-categories*, Theorem 3.3.3
and Corollary 3.3.4, <https://arxiv.org/pdf/2406.13240>.

#### 3. An explicit mate without a triangle assumption

Here is a finite first-level lifting formula.  Write P,Q for the actual
weak whiskering maps, with full unit u:Id=>QP and counit e:PQ=>Id.
Let a,b be actual zero-cells in the source native hom, and let

`theta:P(a)=>P(b)`

be an actual inv native one-cell.  Put

`d_a = P(u_a);e_(P(a))`,
`d_b = P(u_b);e_(P(b))`,

`theta' = rev(d_a);theta;d_b`,

`beta = u_a;Q(theta');rev(u_b)`.

All products are the fixed native bracketed products, and rev uses the
actual inverse packages.  The weak native P/Q composition records and
naturality of e give a full comparison

`P(beta) => d_a;theta';rev(d_b)`.

Substitute the definition of theta'.  Native associators and the
actual d_a/d_b cancellation fields give

`P(beta) => theta`.

The two triangle defects d_a,d_b were explicitly corrected; neither
was declared an identity.  This is why the formula is valid with the
ACTUAL given lambda/rho choices.  It also produces the actual
comparison record needed by a cancellation track, rather than only
an essential-surjectivity assertion.

Every displayed native positive-dimensional ingredient is inv.
In particular Q(theta') is an actual G-whiskering of the inv two-cell
theta', hence inv by INV-fac.  The formula and its comparison therefore
have direct least-inv derivations in L.

#### 4. Exact relative lifting of all higher records

The all-dimensional interface has a useful strict-native formulation.
Let F:X->Y be the strict rectification of either whiskering map in
Section 2.  It is a native weak equivalence.  Form the native pullback

`E_F = X x_(Y,d0) R(Y)`.

Let a:E_F->X be projection and let p:E_F->Y be d1 on the cylinder
coordinate.  Then p is a globular trivial fibration.

**Proof.** The map a is a pullback of d0:R(Y)->Y, hence is a globular
trivial fibration.  The map (a,p):E_F->X x Y is a pullback of the native
endpoint equifibration (d0,d1):R(Y)->Y x Y along F x Id; it is therefore
an equifibration.  Projection X x Y->Y is an equifibration, because
X->1 is one.  Thus p is an equifibration.

The cylinder projection H:E_F->R(Y) is a STRICT native map with
`d0 H=F a` and `d1 H=p`.  Since F and a are weak equivalences, F a is
one.  Since d0 is a weak equivalence, two-out-of-three makes H one;
composition with d1 makes p one.  A native equifibration which is a
weak equivalence is a globular trivial fibration.  This proof does not
use a strict native identity-cylinder section X->R(X). ∎

For the strict map F alone, an endpoint a can be represented by
`(a,ic(Fa))`.  To retain the ACTUAL raw whiskering P, use instead
`(a,a_a)` where the retained rectification gauge is `a_a:Fa=>Pa`.
Then its p-image is literally Pa, as required.  A one-cell of E_F over
theta:Pa=>Pb consists of beta:a=>b and a full cylinder from F(beta)
to theta with the specified gauge fields a_a,a_b.  Paste with the time
reverse of the actual rectification record `a_beta:F(beta)=>P(beta)`.
Native square compression, the actual cancellations of a_a,a_b, and
full-record unit retyping give the comparison `P(beta)=>theta` with
its written endpoint records.  The inverse conversion embeds an
already selected raw mate/comparison record as an actual E_F cell.
Thus later relative lifts retain the ACTUAL previously chosen mates.
If theta is inv, the E_F lift is coinductively inv by reflection; the
least-inv derivation is supplied separately in Section 8.

More generally p lifts a prescribed next-dimensional downstairs
record while retaining the ENTIRE already selected upstairs globular
boundary.  Thus two actual mates and their actual comparison records
can be compared over a specified comparison of their theta records.
Iterating the relative endpoint map of p retains both actual choices
and every previously assigned higher field.  F's rectification gauges
transfer these records back to the actual raw whiskering P.  The full
relative grid/retyping theorem retains both actual endpoint terms.

The equifibration/trivial-fibration criterion is
Fujii--Hoshino--Maehara, *omega-equifibrations between strict and weak
omega-categories*, Section 4.1,
<https://arxiv.org/html/2511.09849v1>.  Exact retention of actual flat
packages uses its Proposition 4.4.2 and the relative native grid
lemmas already proved in the R6 notes.

#### 5. The actual left inverse and its actual cancellation

Work in the native hom from y^- to x^+.  Put

`a_l = l^-;h_x`, `b_l = h_y;l^+`.

Postwhisker these by the ACTUAL t^+.  Construct the inv native one-cell

`theta_l : (l^-;h_x);t^+ => (h_y;l^+);t^+`

by the full paste

`l^-;h_x;t^+`
`  => l^-;t^-;h_y`
`  => h_y`
`  => h_y;l^+;t^+`.

The first step is l^- whiskered with the actual inverse of alpha.
The second is the ACTUAL lambda^- whiskered by h_y.  The third is
h_y whiskered with the actual inverse of lambda^+.  The fixed native
associators and unitors supply the written intermediate brackets.
Every step is inv; no outer leg h_x or h_y is inverted.

Apply Sections 3--4 to postwhiskering by t^+.  It supplies an actual
inv two-cell

`beta_l:l^-;h_x => h_y;l^+`

and an actual inv three-cell comparing its postwhiskering by t^+
with theta_l, retaining the endpoint and lower records.  Rebracket
that comparison using the same native frame terms.  It is exactly the
strong-cylinder track of the ACTUAL lambda_t, with beta_l as the track
of the ACTUAL t^(-l) and alpha as the track of t.

Thus beta_l and the lambda track are selected together.  The latter is
not a track of a reselected cancellation cell.

#### 6. The actual right inverse and its actual cancellation

Work in the native hom from y^- to x^+, with

`a_r = r^-;h_x`, `b_r = h_y;r^+`.

Prewhisker by the ACTUAL t^-.  The required inv one-cell is

`theta_r : t^-;(r^-;h_x) => t^-;(h_y;r^+)`.

Use the full paste

`t^-;r^-;h_x`
`  => h_x`
`  => h_x;t^+;r^+`
`  => t^-;h_y;r^+`.

The first step is the ACTUAL rho^- whiskered by h_x.  The second is
h_x whiskered with the actual inverse of rho^+.  The third is the
actual inverse of alpha whiskered by r^+.  Its brackets are corrected
by the fixed native frame records.

Relative mate lifting for prewhiskering by t^- produces

`beta_r:r^-;h_x => h_y;r^+`

and the actual inv three-cell comparing its prewhiskering to theta_r.
That complete comparison is the strong track of the ACTUAL rho_t.
The beta_r construction is separate from beta_l.  No equality between
the two inverse candidates or between their cancellation records is
asserted.

#### 7. Higher composition, substitution, and further DES fields

For two composable strong cylinders, first whisker their tracks into
one common native hom using the given outer legs.  The direct theta_l
record and the record for the pasted construction are compared by the
native G fusion/association records and the actual cancellations of
the common middle lambda field.  The same argument for theta_r uses
the actual common middle rho field.  These are specified downstairs
comparisons; they are not inferred merely from equal strict images.

Before applying p, convert the pasted mate to a complete record for
the SAME final whiskering used by the direct mate: for the left inverse
it is postwhiskering by the final t, and for the right inverse it is
prewhiskering by the initial t.  The specified G association/fusion and
the actual forward-track comparison provide this conversion and its
full retained fields.  Thus both actual endpoint records lie in one
and the same E_F; no comparison is made between records for different
whiskering maps.

Lift those comparisons through p in Section 4, retaining both actual
mate-plus-comparison records.  Its iterated relative endpoint maps
supply every finite higher coherence with the existing proper fields
fixed.  The downstairs higher diagrams use native fusion and the
actual separate inverse-package comparisons of the fixed lambda/rho
fields.  Their existence is the established native package and full
cylinder theorem.  It requires neither ambient-one DES action nor
FULL on the original marked context.

After the tracks of lambda_t and rho_t are obtained, their further
actual inverse and cancellation fields have positive native degree
in fixed outer homs.  Apply the existing native actual-package theorem,
with these GIVEN forward cylinders.  This treats every further finite
DES field and retains its own actual left/right candidates.

All generic constructions are made once in their finite formal record
context.  Later application is literal substitution of every record
field.  Native rectification changes are compared using the same fixed
whiskering compatibility systems and the complete p-lift records.
Thus the resulting operation is coherent under substitution and strong
composition, with the stated actual weak boundaries.

#### 8. Least inv derivations in arbitrary contexts

The argument does not use the special cylinder marking criterion to
infer inv in an arbitrary context.  The first mates and their principal
comparisons are the explicit pastes of Section 3, whose inv derivations
were given there.

For the higher relative comparisons, perform the construction in the
free formal L record context for the selected mate data.  Its ambient
one-cell variables are the given t,l,r and the unmarked outer legs and
composites.  Every declared variable of ambient dimension at least two
is a marked forward comparison, a unit/counit comparison, or an actual
flat-package field.  When comparing two selected mates, retain their
actual inv records as marked inputs.

Every term of ambient dimension at least two over this PARTICULAR
record context is inv, by structural induction on its derivation.  A
variable is marked.  A coherence head is COH-inv.  For an operation
head of ambient dimension at least two, each top Gray generator has
positive total hom degree, hence at least one positive hom-dimensional
factor.  Its substituted factor has ambient dimension at least two
and is inv by induction, so INV-fac makes that top generator inv;
OP-inv then applies to the operation.  DES-inv handles inverse terms,
and the DES cancellation terms are inv by their rule.  Identities are
coherence terms.  Thus no assertion about arbitrary marked contexts
is being used in this induction.

The native lifting constructions of Section 4, applied in the raw
native hom algebras of this free record context, return actual finite
L terms.  Their ambient degree is at least two, so the preceding
induction supplies least-inv derivations even if a chosen lift uses
raw native generators other than the initially displayed record
fields.  Evaluation by the actual inv comparison/package data is an
admissible L substitution and preserves those derivations.  This
justifies the higher inv conclusions in an arbitrary original context
without identifying the least inv judgment with coinductive
invertibility on that context.

#### 9. Scope

This proves strong action of the actual ambient-one DES package from
the given coherent forward track.  It is the extra destructor step
needed when a relative elementary-extension argument is applied in an
arbitrary marked context containing inv one-cells.

For Q1 over an unmarked original pasting arity, inv one-cells already
factor through the point case, so this additional generality is not
needed to transfer its coherence heads.  It is nevertheless available
when proving the arbitrary-context Q3 corollary.  This note by itself
does not prove Q3 for arbitrary HEADS; it closes the ambient-one
DESTRUCTOR clause once the head action has been established.

---

## Appendix A31

**Source note:** `r6-hr-implies-elementary-extension-action.md`.

### Coherent HR gives elementary-extension action

#### 1. Hypotheses and conclusion

This note proves an implication from the all-dimensional coherent HR
construction and actual DES action. The raw-head completion theorem and
the native and ambient-one DES lemmas discharge those hypotheses in the
consolidated R6 proof. The implication does not assert fullness on an
arbitrary marked context.

Assume the following actual term data have been constructed.

1. Each raw L head has strong-cylinder action at its prescribed literal
   boundary. The action is a fixed term over its generic cylinder
   arity, and instances are its literal substitutions.
2. These actions include their full unit, composition, substitution,
   and higher comparison records, relative to the already selected
   proper records. A unit record compares action on identity input
   cylinders with the canonical reflexive output cylinder. No strict
   identity-cylinder algebra section is assumed.
3. The actual DES constructors have the corresponding action. Its two
   endpoint records are the specified left inverse, right inverse,
   left cancellation, and right cancellation terms, separately. These
   actions include their relative higher comparisons.
4. The native prescribed-face cylinder and package constructions
   established from R6's ordinary-CaTT SSC premise are available. In
   particular, the reversible-cylinder endpoint map is an
   equifibration, its relative path-source map is a globular trivial
   fibration, and the generic native constructions have inv derivations
   when their specified positive-dimensional input tracks have inv
   derivations.

The unit records in item 2 are part of the coherent action needed for
this consequence. The assertion that individual head tracks exist,
without these records, is a weaker hypothesis.

Let \(\Gamma\) be any well-formed L context, with any marks it
already has. Fix \(\Gamma\vdash u:A\), and form

\[
 E=(\Gamma,v:A,e:u\to_A v\ [\mathrm{inv}]).
 \tag{1.1}
\]

Let \(j\) include the terms of \(\Gamma\), and let \(r\) be the
literal substitution

\[
 r|_\Gamma=1,\qquad r(v)=u,\qquad r(e)=I_u,
 \tag{1.2}
\]

where \(I_u:u\to_Au\) is one fixed native identity term. This is a
well-typed marked substitution: \(I_u\) is inv. Set \(q=jr\).
Then \(rj=1\) and \(q^2=q\) as substitutions.

**Conditional theorem.** There is a strong comparison

\[
 C:1_E\Longrightarrow q
 \tag{1.3}
\]

whose positive-dimensional tracks are inv. For every raw head
application \(H[\sigma]\) over \(E\), it induces an L term of the
exact strong-cylinder type from \(H[\sigma]\) to
\(H[q\sigma]\), retaining the already selected proper tracks.
The term is the substitution of the fixed generic action of \(H\).
The comparisons for composition and successive compatible choices
exist in every dimension, by substitution of the full coherent action
records. This is the relative elementary-extension action of Q3.

For positive-dimensional \(v\), every ambient object leg in (1.3)
can be an identity. If \(v:\star\), its new object leg is instead
the actual \(e^{-r}:v\to u\); all old object legs remain identities.
That exception is necessary when \(u\) and \(v\) are distinct
object variables.

#### 2. Native exact extension of a cylinder endpoint

The local construction used below is a property of native weak
categories, independent of HR.

Let \(Y\) be a native weak category and let

\[
 p=(d_0,d_1):R(Y)\longrightarrow Y\times Y
 \tag{2.1}
\]

be its reversible-cylinder endpoint map. Give an \(m\)-cylinder
\(H:x_0\rightsquigarrow x_1\), and an actual invertible
\((m+1)\)-cell

\[
 (f_0,f_1):(x_0,x_1)\longrightarrow(y_0,y_1)
 \quad\text{in }Y\times Y,
 \tag{2.2}
\]

with its actual separate inverse and cancellation data. The endpoint
equifibration lifts (2.2) starting at \(H\). It gives

\[
 \widetilde f:H\longrightarrow K\quad\text{in }R(Y),
 \qquad p\widetilde f=(f_0,f_1),
 \tag{2.3}
\]

with \(K:y_0\rightsquigarrow y_1\). The proper globular faces of
\(K\) are the specified faces of \(H\), since \(\widetilde f\)
is a cell of \(R(Y)\). Its endpoint cells are exactly the two cells
in (2.2).

The principal pasting underlying this lift has the form

\[
 K\simeq f_0^{-r};H;f_1.
 \tag{2.4}
\]

The comparison of its two sides uses the actual right cancellation
of \(f_0\):

\[
 f_0;(f_0^{-r};H;f_1)
 \ \rightsquigarrow\ 
 (f_0;f_0^{-r});H;f_1
 \ \xrightarrow{\rho_{f_0}}\ 
 H;f_1.
 \tag{2.5}
\]

Formula (2.4) describes the pasting before exact frame correction; it
is not a definitional equation. The native source-horn and full-record
retyping construction inserts the chosen associators, unitors, and
proper cylinder pads and retains the actual specified faces. This is
the constructive proof of the endpoint lifting property used in
(2.3). The separate flat-package lifting theorem then retains the
prescribed endpoint packages in all further inverse and cancellation
fields.

For this application it is essential to use the generic syntactic
version of that native construction. It builds the fields from the
given inv tracks, native coherence terms, native composition, and
their actual DES terms. Hence its new tracks have inv derivations.
An abstract claim of coinductive invertibility alone would not justify
substitution for a marked variable of a generic strong cylinder.

The result is relative to existing compatible proper records. It does
not assert that every pair of arbitrary parallel cells is connected.
The native results and their exact typing proofs are recorded in
`r6-relative-grid-fibration.md`, `r6-native-retyping-audit.md`, and
`r6-elementary-action-notes.md`, Sections 6--8. The underlying
equifibration/package results are also stated in Fujii--Hoshino--Maehara,
*ω-equifibrations between strict and weak ω-categories*, Definition
4.1.1 and Proposition 4.4.2,
<https://arxiv.org/pdf/2511.09849>.

#### 3. A coherent identity comparison on an arbitrary base context

First give \(\Gamma\) a strong comparison from its identity
substitution to itself, with identity legs on its object variables.
Its value on a composite term need not be the literal native identity
cylinder. This distinction is required because the theory has no unit
equations for the selected head actions.

There is a canonical **globular** reflexive cylinder family
\(\iota_t\), selected by native coherence on the ordinary globe of
\(t\) together with the fixed controlled unit-padding records.
Here \(\iota_t\) is the strong reflexive cylinder whose actual
endpoints in the common native hom are \(P(t)\) and \(Q(t)\), the
two prescribed whiskerings by the identity object legs. It is not
the unpadded native identity cylinder with endpoints \(t,t\).
Its proper records are the corresponding padded reflexive records
of the proper faces of \(t\). It is a globular operation; it is
not claimed to preserve raw head evaluation strictly.

Construct, simultaneously, a strong self-comparison \(C_\Gamma\)
and full unit comparisons

\[
 U_t:C_\Gamma(t)\rightsquigarrow\iota_t
 \tag{3.1}
\]

for its terms. Process context declarations in their dependency order.
For an object variable \(a\), take the leg \(I_a\). Suppose the
proper terms in the type of the next positive-dimensional variable
\(x\) already have their actual tracks and their comparisons (3.1).
Start with \(\iota_x\). The full-record native retyping theorem
changes its proper cylinder fields to the prescribed fields of
\(C_\Gamma\), keeps its two endpoint terms fixed, and retains the
given proper comparisons. Its output is \(C_\Gamma(x)\) together
with \(U_x\).

Precisely, this is a globular-boundary lift through

\[
 q_p=(d_0,Rp):R(R(Y))
 \longrightarrow
 R(Y)\times_{Y^2,d_0}R(Y^2),
 \qquad p=(d_0,d_1),
 \tag{3.2}
\]

in the relevant native hom. The known record is this padded reflexive
cylinder; the prescribed lower records are the already selected
comparisons (3.1), with their direction reversed if necessary; the
base record fixes both endpoint terms. Since \(q_p\) is a globular
trivial fibration, it supplies the new full record with those fields
unchanged. The identity outer legs give fixed written whiskerings on
the endpoint terms, so they too are retained. This works with actual
composite attaching terms, not only variable faces.

For a head term \(t=H[\sigma]\), define its track by the generic
action on the already selected argument tracks. Apply the higher
action of \(H\) to the comparisons \(U_{\sigma(v)}\), then use
the unit record of \(H\) at the reflexive inputs. Their full native
composite and exact retyping give (3.1) for \(t\). The DES clauses
use the actual-package action and its unit record. This is an
induction on the finite syntax derivation, with the context-extension
step just described whenever a new variable is declared.

All tracks in this construction have inv derivations. No property of
the strict localization of \(\Gamma\) is used. In particular this
does not use the R6 cylinder marking criterion on \(\Gamma\).

The next section also works relative to any already supplied strong
self-comparison of \(\Gamma\) with identity object legs. It retains
that comparison instead of replacing it with the one just selected.
Unit anchors are needed to construct and compare the chosen base
identity comparisons coherently; they are not needed to infer an
unrelated fullness property of the base.

#### 4. Positive-dimensional elementary extension

Suppose \(v\) has ambient dimension \(n\geq1\). Its ambient
zero-source and zero-target are existing objects of \(\Gamma\).
Use their identity legs, and retain the strong comparison on every
declaration of \(\Gamma\).

The induced full track of \(u\) is already known; denote it by
\(C_u\). Since \(u\) and \(v\) have the literal same declared
type \(A\), the proper tracks required for a cylinder from \(v\)
to \(u\) are exactly the proper tracks of \(C_u\).

Let \(P(-)\) and \(Q(-)\) denote the two fixed written outer
whiskerings by the identity object legs in the strong-cylinder
convention. Thus \(C_u\) is a native \((n-1)\)-cylinder in one
hom \(Y\), with endpoints \(P(u)\) and \(Q(u)\). On one higher
cell the same whiskerings give

\[
 P(e):P(u)\longrightarrow P(v),
 \qquad
 Q(I_u):Q(u)\longrightarrow Q(u).
 \tag{4.1}
\]

Both are inv. The positive-dimensional factor in \(P(e)\) is the
specified inv term \(e\); the other cell is a whiskered identity.
Their actual separate packages are obtained from the specified
packages by the native whiskering/package construction. They are
not replaced by equality proofs or by a common inverse candidate.

Apply Section 2 to \(C_u\) and the actual pair
\((P(e),Q(I_u))\). It gives an invertible native cell

\[
 C_e:C_u\longrightarrow C_v\quad\text{in }R(Y)
\]

with

\[
 d_0C_e=P(e),\qquad d_1C_e=Q(I_u),\qquad
 d_0C_v=P(v),\qquad d_1C_v=Q(u).
 \tag{4.2}
\]

Read (4.2) as the strong-cylinder fields of the new declarations.
The record \(C_v\) is the required track from \(v\) to \(q(v)=u\).
The record \(C_e\) is the required track from \(e\) to
\(q(e)=I_u\), with proper fields exactly \(C_u,C_v\). In
unpadded notation the construction is

\[
 C_v\simeq e^{-r};C_u,
 \qquad
 C_e\text{ is induced by }
 e;e^{-r}\xrightarrow{\rho_e}I_u
 \text{ followed by }C_u.
 \tag{4.3}
\]

The exact terms are the full native records of (4.2); equation (4.3)
does not erase the native unit and association fields. Their inv
derivations follow from the syntactic package construction in
Section 2. This completes the strong comparison on all declarations
of \(E\).

#### 5. The new-object case

Suppose \(v:\star\), so \(u\) is an old object variable and
\(e:u\to v\) is a marked one-variable. Set

\[
 h_v=e^{-r}:v\longrightarrow u,
 \qquad h_a=I_a\quad(a\text{ an old object variable}).
 \tag{5.1}
\]

The strong track required for \(e\), in left-to-right composition
notation, has type

\[
 e;e^{-r}\longrightarrow I_u;I_u.
 \tag{5.2}
\]

Let \(\upsilon_u:I_u\to I_u;I_u\) be the fixed inverse-direction
native unit comparison with precisely this written target. Define

\[
 C_e=\rho_e;\upsilon_u.
 \tag{5.3}
\]

If the convention uses a different fixed bracketing, use its fixed
native retyping record; the source and target in (5.2) are retained.
Both factors of (5.3) are inv. No cancellation of the object leg is
postulated: the actual \(\rho_e\) is the cancellation used.

The leg in (5.1) is itself inv, although strong-cylinder object legs
are not required to be. There is no identity one-cell from the new
object variable \(v\) to the distinct old variable \(u\), so an
identity-leg formulation for every object would be false in this
case. This is the only degree-zero change in the construction.

#### 6. The two inverse candidates remain distinct

The principal contraction above selects the actual right inverse
\(e^{-r}\) and the actual cancellation \(\rho_e\). It neither
identifies \(e^{-r}\) with \(e^{-l}\) nor replaces
\(\lambda_e\) with \(\rho_e\). The left package remains part of
the endpoint data supplied to the DES action.

When a comparison between the two candidates is needed, it is a cell
built from their actual cancellations. Writing
\(l=e^{-l}\), \(r=e^{-r}\), its principal pasting is

\[
 \begin{aligned}
 l&\rightsquigarrow l;I_u\\
  &\xrightarrow{\ l\,\rho_e^{-r}\ }l;(e;r)\\
  &\rightsquigarrow(l;e);r\\
  &\xrightarrow{\ \lambda_e\,r\ }I_v;r\\
  &\rightsquigarrow r.
 \end{aligned}
 \tag{6.1}
\]

The unlabelled arrows are the fixed native unit and associativity
comparisons. The term \(\rho_e^{-r}\) is the actual right inverse
destructor applied to the actual cancellation term. Every displayed
arrow is inv. Any use of (6.1) at an already fixed higher boundary
uses the relative package comparison construction and retains its
full compatibility records. There is no definitional inverse equation.

Substitution (1.2) acts literally on all destructor syntax. For
example,

\[
 q(e^{-l})=(I_u)^{-l},\quad
 q(e^{-r})=(I_u)^{-r},\quad
 q(\lambda_e)=\lambda_{I_u},\quad
 q(\rho_e)=\rho_{I_u}.
 \tag{6.2}
\]

None of the terms on the right is silently replaced by an identity.
The assumed actual DES action supplies tracks with these exact target
terms and their complete target packages.

#### 7. Generic action on every head application

Let \(H=\operatorname{coh}_{\Delta,B}\), and let
\(\sigma\) be an actual substitution assigning its arity variables
to terms of \(E\). Recursively evaluate the declaration comparison
constructed above on every argument of \(\sigma\). The resulting
tuple consists of

\[
 \sigma,\qquad q\sigma,\qquad C(\sigma(v))
 \quad(v\text{ a variable of }\Delta).
 \tag{7.1}
\]

Their actual types agree with the defining cylinder types of
\(C_{\mathrm{str}}(\Delta)\). Positive-dimensional argument
tracks have inv derivations, so (7.1) is an admissible substitution
for its marked track declarations. Let \(\widehat H\) be the
fixed generic HR term. Define

\[
 C(H[\sigma])
 =\widehat H[\sigma,q\sigma,C\sigma].
 \tag{7.2}
\]

Its type is exactly the required type from \(H[\sigma]\) to
\(H[q\sigma]\), with the previously selected tracks of its proper
boundary terms. If the term constructor is DES, use the corresponding
fixed generic actual-package action instead. This is a recursion on
the complete finite formation derivation, including the term's
typing data; it is not an induction on strict support.

For a further substitution \(\tau\), applying \(\tau\) to (7.2)
is literally evaluation of the same generic term on the substituted
data. No filler is reselected from the strict image of
\(H[\sigma][\tau]\). If a separately constructed contraction is
used after substitution, its retained unit and package anchors give
the coherent comparison with the substituted contraction. These are
the same higher comparison records used for successive choices.

#### 8. Higher comparisons and arbitrary marks

For two composable strong comparisons, apply the fixed generic
composition record of \(H\) to their actual argument tuples. It
compares the direct track with the pasted track, retaining the
already selected proper records. Every further associativity, unit,
substitution, and higher comparison is obtained in the same way from
the hypothesized coherent action. Thus the statement holds in every
dimension, not only for the first comparison in (7.2).

Changing a chosen right or left package is handled by the native
relative package comparison theorem over the same specified forward
cell and its specified forward comparison. Changing the constructed
base identity comparison is handled by its retained unit anchor
(3.1). These give comparisons between the actual contraction records;
the higher action of every head and DES constructor then gives the
requested comparisons on terms. This concerns the successive
compatible choices made by the construction. It does not claim
contractibility of arbitrary parallel tracks in \(\Gamma\).

An arbitrary marked \(\Gamma\) introduces no additional premise.
The proof uses the least inv judgment only in the following explicit
ways: old marked declarations remain marked under \(r\); the new
marked declaration \(e\) maps to the inv term \(I_u\); inverse and
cancellation terms are obtained through DES; native pasting preserves
the displayed inv derivations; and the fixed generic HR and DES
tracks preserve their inv derivations under admissible substitution.

No equivalence between the least inv judgment and coinductive
invertibility is assumed for \(\Gamma\). Such an equivalence was
only stipulated for the special cylinder contexts in R6. In
particular, the proof never applies a destructor to a term known
only to be coinductively invertible, and never invokes FULL or ELid
for a general marked context.

Therefore the hypothesized coherent HR and actual DES action imply
Q3 for every well-formed base context \(\Gamma\), with its actual
declared types, all retained proper tracks, and its separate inverse
and cancellation terms.

---

## Appendix A32

**Source note:** `r6-q2-exact-image-scope.md`.

### Q2: the exact-image condition not supplied by Q1 and Q3

#### 1. Status

The accepted R6 construction proves Q1 and proves Q3 for arbitrary
well-formed marked base contexts. Q1 meets the success condition in
R6 §5. This note does not prove or disprove Q2.

Q2 asks for a lift of **each specified strict cell** in the localization
of a finite strong-cylinder stack, between the specified literal weak
boundaries. The native and raw-head action theorems do not state that
stronger conclusion. In particular, no assertion below that uses a new
prefix cone or a strict-normalized package system is an established
part of the Q1/Q3 proof.

Write

\[
 \pi:U\longrightarrow D
\]

for the strict interpretation of one raw native hom of a cylinder
stack, where D is its localized strict hom. Write D_0 for the original
tensor hom obtained by collapsing the temporal directions. Q2 requires
pi to be a globular trivial fibration. Fullness only after composition
with a time-collapse map D -> D_0 is a different assertion.

Sources for these formulations are the supplied R6 problem, §§3–5;
`r6-raw-head-completion.md`; and
`r6-hr-implies-elementary-extension-action.md`.

#### 2. What the elementary-extension theorem does establish

Q3 supplies action on every raw term for the literal marked extension

\[
 E=(\Gamma,v:A,e:u\to_Av\ [\mathrm{inv}]),
\]

including the actual separate DES expressions and their higher
comparisons. It retains the prescribed proper tracks and uses literal
instances of generic head actions. It therefore discharges the raw-head
action requirement for an extension already presented in that form.

A cylinder's homwise tensor collapse has a different initial input:
matched strict basis atoms. To use Q3 there one must still supply the
actual weak presentation of each matched pair, its marked pads, and the
translation of every raw head application through that presentation.
The accepted raw-head theorem avoids needing that presentation; it
does not subsequently assert it. The exact native collar hypotheses
are recorded in `r6-native-twisted-pair-neutrality.md`, §§1 and 4, and
the typed-section requirement is in `r6-controlled-alias-collars.md`,
§2.

#### 3. Why equivalence to the collapsed tensor does not give Q2

Even if a new construction proved that U and D are weakly equivalent
to D_0 compatibly with pi, two-out-of-three would at most make pi a
weak equivalence. Essential lifting allows an invertible comparison
between the image of a lift and the requested target cell. Q2 requires
their equality. An additional equifibration or exact-image argument
would still be needed.

The localized target D is not gaunt. This is already visible with two
spatial D^0 factors and temporal levels 0,1,2. The ordered-time basis
has the four vertices

\[
 A=(v_0,v_1),\quad B=(v_1,v_1),\quad
 C=(v_0,v_2),\quad E=(v_1,v_2),
\]

and the four marked edges

\[
 A\xrightarrow{e_0\otimes v_1}B
 \xrightarrow{v_1\otimes e_1}E,
 \qquad
 A\xrightarrow{v_0\otimes e_1}C
 \xrightarrow{e_0\otimes v_2}E.
\]

There is also the marked 2-atom e_0 tensor e_1: its temporal intervals
are ordered because the end of e_0 is the start of e_1. The two edge
paths remain distinct 1-cells after localization, and the 2-atom is an
invertible comparison between them. Inverting a 2-cell does not impose
equality of its 1-boundaries. Composing one path with the strict inverse
of the other gives a nonidentity 1-loop which time collapse sends to
the identity. This follows from the ordered-time tensor-basis
presentation supplied in R6 §3: its one-dimensional localization is
the free groupoid on the displayed marked edges, while the displayed
two-dimensional atom supplies a comparison rather than a relation
equating the one-dimensional paths. It is not a counterexample to Q2.

Thus the gaunt-target argument used for the native control map
Pi:C -> nu K cannot simply be applied to pi:U -> D. Compare
`r6-left-grid-and-slab-audit.md`, Lemma 4.2, where the gaunt target is
an explicit hypothesis verified for nu K.

#### 4. A sufficient additional cone theorem

The following is a **conditional route**, not an assertion that the
new cone or its strict-image properties have been constructed.

Suppose that, for each endpoint time slab, there are actual typed data
q, N, and full reversible normalizers

\[
 \theta_t:N(qt)\rightsquigarrow t
 \tag{4.1}
\]

for every raw term t in its fixed hom. Here q is a marked context
substitution evaluating in an unmarked endpoint pasting context; its
strict interpretation factors through pi. The return construction N
uses the specified forward outer-leg path and preserves its specified
strict interpretation. Require all of the following.

1. The proper fields of (4.1) are one retained system on the actual
   boundary terms; its constructor and DES clauses have their actual
   written types and inv derivations.
2. Its **entire strict record**, including its proper fields, is the
   value of a specified strict cone at pi(t). In particular, equal
   strict values of t give equal strict normalizer records.
3. The composition, inversion, package, and full-record retyping
   operations used with (4.1) preserve these specified strict records.
   In particular, their cancellation fields have strict identity
   images when that is the required image.

These hypotheses suffice for identity-image equalities. For literally
parallel t,u with pi(t)=pi(u), unmarked endpoint FULL gives a filler
between qt and qu with identity strict image. Apply N and compose with
the inverse of theta_t and theta_u, retaining their common proper
records. Clause 3 gives an exact correction at the original written
boundary. Clause 2 makes the two strict normalizers equal, so the
result has strict image

\[
 \overline\theta_{\pi(t)}^{-1};1;
 \overline\theta_{\pi(u)}=1.
\]

This proves ELid in every degree under the displayed hypotheses.
The dimensionwise generator-and-boundary-correction induction then
gives FULL: represent a specified localized strict expression using
the declared generators, native composition, tensor operations, and
the DES inverses of the marked generators; use the already proved
lower-degree ELid fillers to correct its weak boundary to the requested
one. Those corrections have identity images, so they preserve the
specified strict cell. This is the generation implication recalled
in `r6-references/gray-catt-relative-coherence-r2-results.md`, Appendix,
"Supplied R2 problem," §2, item 3; localization adds the displayed
strict inverses, represented by the admitted DES terms.

A prospective prefix cone would send every spatial declaration to its
copy at the slab's initial time, every outer leg to an identity, and
every original track to a chosen reflexive record. Its object legs
would be the existing forward temporal prefixes. Coherent HR would
then act on every raw term **after** the complete declaration cone
had been supplied. The required tracks on the original track
variables, and clauses 2–3 above, must be proved; they are not
consequences of the names of these assignments.

#### 5. Why arbitrary native package choices do not prove clause 3

The fact that a target is a strict omega-category does not force an
actual weak inverse package in it to have identity cancellation
witnesses. For example, take the strict 2-category with one 0-cell,
one 1-cell, and the additive group Z as its 2-endomorphisms, with both
compositions given by addition. Interchange holds because addition is
commutative. The sole 1-cell is its own strict inverse, but the
nonzero 2-cell 1 can be selected as either cancellation witness. It is
invertible and is not the identity 2-cell 0. This is valid separate
equationless inverse data.

Literal L DES cancellations do have identity images in the specified
strict localization. A package selected for a full cylinder, tensor
grid, or relative lift need not have each cancellation literally equal
to such a DES root. The native lifting theorems retain the actual
selected fields; they do not automatically replace them by a system
whose projected cancellations are strict identities.

Consequently, the following proposed shortcut is insufficient:
the forward inputs of an n-cell of R squared Y have degree at most
n+1, therefore its degree-(n+2) field must have identity image. Its
input package may also supply degree-(n+2) cancellation fields.
The conclusion requires a separate invariant proving that those
actual fields have identity images in D. A relative construction of
such strict-normalized packages, compatible with all retained old
faces, would be a new theorem. It is not part of the currently proved
native package interface.

#### 6. Conclusion of the scope check

Q1 and Q3 remove the obstruction of acting on arbitrary raw heads and
their actual DES data. They do not, as presently stated and proved,
supply the exact-image contraction required to infer Q2. The proposed
prefix-cone and strict-normalized-package extension remains
conditional. No cylinder counterexample is obtained by this audit.
The accepted Q1/Q3 result is unchanged.

---

## Appendix A33

**Supplied problem and premises.**

### Reifying strong-cylinder tracks in a Gray-shaped CaTT with inverse destructors (round 6)

*A self-contained problem in the type theory of weak higher categories. §1 fixes the type theory, §2 the cylinder contexts and the statement, §3 what is known, §4 the questions.*

**What we are asking for.** Take a CaTT-style theory whose side condition is read in the free strict Gray-enriched category, and which has explicit inverse destructors for cells judged invertible. Every coherence head should be natural along strong morphisms, coherently. We ask for that statement in every dimension. It is now known that any inhabitant of the required track types is automatically invertible, that the strict homs of cylinder contexts collapse onto the original tensor homs by marked elementary collapses, and that ordinary CaTT has prescribed-boundary fullness on every finite strong-Steiner context. What is missing is the construction of the terms at prescribed weak boundaries, and its coherence.

#### 1. The type theory L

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

#### 2. Strong cylinders and the reification statement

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

#### 3. What is known

Earlier rounds, with proofs: round 4 at <https://github.com/AHartNtkn/CaTTExp/blob/0d391ef6129b6c019c3938c1dc602ec74c58686c/notes/conjectures/answered/diagram-parametricity-r4-2026-12-14.md> [R4]; round 5 at <https://github.com/AHartNtkn/CaTTExp/blob/3b783324befa02352ce34aa49bfe069ae00c96f8/notes/conjectures/answered/diagram-parametricity-r5-2026-12-14.md> [R5] (each file is the problem statement followed by the researcher's response). Notation: ELidₙ is the statement that parallel n-terms with equal strict image are joined by an inv identity-image (n+1)-term. FULLₙ is the statement that every strict n-cell between prescribed parallel boundaries lifts to an L term.

- **The destructors are necessary.** Without (DES), (HR) fails already at the unary composition head on D¹ (mark erasure preserves derivations, and a finite 2-category has p ⇒ q but no q ⇒ p).
- **Low dimensions** [R4]. ELid₁ and FULL₂ hold on arbitrary marked contexts; ELid₂, ELid₃, FULL₃, FULL₄ on contexts with no marked 1-variable. Every head of dimension ≤ 3 has an invertible track, with substitution compatibility at generic instances. Every point-arity head has complete (HR) in every dimension. Path heads with fixed 0-variables have coherent tracks. FULL holds in every dimension on unmarked globular pasting contexts.
- **Marking is automatic on cylinders** [R5, Part I]. Let C be a generic strong cylinder or a finite stack of them over Δ, and r the diagonal substitution into Δ. For every term u of ambient dimension ≥ 2, C ⊢ u inv iff ⟦u[r]⟧ is an identity. Hence the inv judgment, coinductive invertibility and strict invertibility after localization agree on these contexts in positive dimension, and **every inhabitant of a track type T(c), and every connector between parallel inv tracks, is automatically inv.** (HR) reduces to inhabitation.
- **The strict homs collapse** [R5, Part II]. Each strict hom of a finite cylinder stack is the strong Steiner complex of tensor basis elements whose time intervals are ordered along the spatial factors. An explicit signed chain contraction, and an explicit sequence of elementary basis-pair collapses in which every removed upper element is a marked track, reduce it to the original tensor hom. Strict localization at the tracks preserves the hom chain complexes.
- **Ordinary CaTT has prescribed-boundary fullness on strong-Steiner contexts** (<https://github.com/AHartNtkn/CaTTExp/blob/3b783324befa02352ce34aa49bfe069ae00c96f8/notes/conjectures/answered/relative-coherence-all-dimensions-r10-2026-11-21.md>, "What is known", items 55–56; proved in that line's earlier rounds). For a finite ordinary CaTT context Γ, with its actual declared boundary terms, whose free strict ω-category is νK for a finite unital, strongly loop-free Steiner complex K with basis the variables: for all literally parallel CaTT terms u, v over Γ and every strict cell c : ⟦u⟧ → ⟦v⟧, there is a CaTT term w : u → v with ⟦w⟧ = c. More generally this relative coherence holds in all degrees exactly on the homotopical finite contexts.
- **General relative fullness is false** [R4, §3]. In (A, B, f, g : A → B, p, q : f ⇒ g [inv], α, β : p ⇛ q [inv]), two marked 3-globes glued along both marked 2-faces, the Eckmann–Hilton term of z = (ρ_p⁻ˡ ; ((α;β⁻ʳ) ▷ p⁻ʳ)) ; ρ_p squared and the identity have the same image in the strict localization but are separated in the doubly degenerate Gray 3-category of the strict braided groupoid on ℤ/3 (double braiding 2 ≠ 0). So ELid₄ and FULL₅ fail in general. This context is not a retract of a generic strong cylinder. A marked sphere glued from tetrahedra, in which no two marked cells share more than one face, gives the same kind of separation after any number of stellar subdivisions [R5, Part III]; it is not a cylinder context either.
- **Shortcuts that fail.** No choice of representatives depending only on the strict image commutes with substitution [R4, §6]. Benjamin–Markakis–Offord–Sarti–Vicary's naturality theorem (arXiv 2501.11620) requires depth ≤ 1, and a head of dimension n ≥ 2 has depth n. A cartesian trivial-fibration lifting argument fails (path length is preserved) [R5, Part IV]. C_str(D¹) is not a retract of any globular pasting context (x⁺ and y⁻ are incomparable) [R5, Part VI.5]. A support-decreasing induction for strong-Steiner fullness fails at identity-image corrections after substitution [R5, Part VI.3].
- **The exact missing step** [R5, Part V]. *Relative elementary-extension action:* for a context Γ, a term u : A, and E = (Γ, v : A, e : u → v [inv]), with j : Term(Γ) → Term(E) the inclusion and r : Term(E) → Term(Γ) sending v ↦ u and e ↦ identity, every head application H[σ] over E is joined to H[(jr)∘σ] by a term of the exact cylinder type, built from the already chosen comparisons for the proper boundary subterms, chosen generically in H (so that it is substituted, not reselected), with the same requirement for the comparisons between successive choices in every higher dimension. A native cylinder pair is not literally of this form (the track f̂ : f⁻;h_y ⇒ h_x;f⁺ cannot cancel the unmarked leg h_x), so the statement is needed for the composite values the collapses actually contract.
- **Why (HR) matters.** (HR) is exactly what is needed for every L term to have an admissible translation into spans and finite spines of models with strong transition maps.
- **Semantically the cell exists.** In every strict Gray-enriched category, the free Gray cylinder on Δ with the tracks inverted contains a cell between the images of c[Δ⁻] and c[Δ⁺].

#### 4. Questions

**Q1 (main).** Prove (HR) for every head of L, with (DES) and (DES-inv), in every dimension, including the substitution compatibility and the coherence for composable cylinders. Otherwise give a head c and a proof that T(c) has no inhabitant in the generic strong cylinder context.

**Q2 (main, the reduction).** Prove FULLₙ for every n on every finite stack of generic strong cylinders, relative to the strict localization at the tracks, with the actual weak attaching terms retained (by the marking criterion, ELid and the inv derivations then follow). A natural route: realize the marked elementary collapses of the strict homs by L terms with prescribed weak faces, using the ordinary CaTT strong-Steiner fullness theorem homwise. Or give a cylinder stack and parallel terms with equal strict image that are not joined, with the separating invariant.

**Q3 (fallback, only if Q1 and Q2 are out of reach).** Prove the relative elementary-extension action statement above in every dimension, for every context Γ (or for every Γ in the cylinder class), or give a head H and a context where no generic comparison exists.

#### 5. What counts as a solution

A proof or disproof of Q1 in every dimension. Or a proof of Q2 in every dimension, together with the derivation of Q1 from it. Otherwise Q3 in every dimension. A result for one further dimension, or for one further family of heads, is not a solution.

---

## Appendix A34

### Finite verification

These are finite checks of integral chain and tableau formulas. They are not a type checker for CaTT or L and do not certify the entire mathematical proof. The complete Python 3 programs are in the accompanying evidence archive. Keep them in the same directory, then run:

```bash
python3 verify_r6_tensor_prisms.py
python3 verify_r6_grid_contractions.py
python3 verify_r6_face_support.py
```

```json
{
  "status": "passed",
  "scope": "Finite integral chain and full-tableau verification. These checks are not CaTT or L type checking and do not establish Q1, Q2, or Q3.",
  "runs": [
    {
      "script": "verify_r6_tensor_prisms.py",
      "status": "passed",
      "cases": 42,
      "ranges": {
        "n": [
          1,
          6
        ],
        "q": [
          0,
          6
        ]
      },
      "totals": {
        "basis": 2940,
        "prism_atoms": 17640,
        "tableau_rows": 93618
      },
      "checks": [
        "d squared",
        "positive idempotent chain projections",
        "both positive contraction orientations",
        "all prism chain equations",
        "full atom tableaux and their prism images",
        "tensor composite top interface"
      ]
    },
    {
      "script": "verify_r6_grid_contractions.py",
      "status": "passed",
      "cases": 192,
      "basis_vectors": 19968,
      "prism_atoms": 59904,
      "two_atom_cuts": 48,
      "checks": [
        "integer chain maps",
        "positivity",
        "all prism tableau rows",
        "two-atom composite cuts"
      ]
    },
    {
      "script": "verify_r6_face_support.py",
      "status": "passed",
      "tensor_shapes": 100,
      "atoms": 5392,
      "projected_rows": 55056,
      "composable_pairs_and_cuts": 1886,
      "sphere_factor_checks": 2172,
      "checks": [
        "factor augmentation on every atom tableau row",
        "boundary-closed factor support",
        "support union under sampled strict compositions",
        "no competing top faces in sampled sphere-factor cells"
      ]
    }
  ]
}
```

The evidence manifest records the SHA-256 digest of every archived source. The assembly program checks every archive member against that manifest.

## Verification (2026-12-15, thread "Process the two new researcher responses")

**Verdict: accepted at argument level, pending an independent review. Q1 ((HR) in every dimension, with substitution compatibility and coherence for composable cylinders) is proved under the §3 premises. Q3 (the relative elementary-extension action) is proved for every well-formed marked context. Q2 (FULL on cylinder stacks relative to the strict localization) is neither proved nor refuted, and the Q1 proof does not use it.**

- *Scripts.* The evidence zip is in `tools/researcher-checks/diagram-parametricity-r6-evidence.zip`. I copied it to a separate run directory and ran the three checkers with `python3 -B`; all report `passed` and exit 0. `verify_r6_tensor_prisms.py`: 42 dimension pairs, 2,940 basis vectors, 17,640 prism atoms. `verify_r6_grid_contractions.py`: 192 cases, 19,968 basis vectors, 59,904 prism atoms, 48 two-atom cuts. `verify_r6_face_support.py`: 100 tensor shapes, 5,392 atoms, 55,056 projected rows, 1,886 composable pairs and cuts. These check finite chain and tableau identities only (positivity, prism equations, the support formula (4.1)–(4.2)). They are not an L type checker. The theorem is a paper proof.
- *Premises.* The proof uses only the four §3 premises of our prompt: CaTT strong-Steiner prescribed-boundary fullness (SSC, a verified project result), FULL on unmarked pasting arities [R4], the cylinder marking criterion [R5 Part I], and the point-arity and strict tensor results. I found no use of Q2, of a DES β/η law, of a strict identity-cylinder section, or of a choice made from strict images alone (the R4 §6 obstruction).
- *External results.* Fujii–Hoshino–Maehara, arXiv 2511.09849: Prop. 4.1.5 (for a strict ω-functor between weak ω-categories, trivial fibration ⟺ ω-weak equivalence and ω-equifibration) and Prop. 4.4.2 (an equifibration lifts a whole inverse package, both inverse candidates and both cancellations, at prescribed downstairs values). I checked both statements against the paper; they are used as stated.
- *Structure of the Q1 proof (§§3–8, A28–A29; checked at argument level).* An auxiliary typed calculus A extends L by named normalization records. A has prescribed-boundary fullness on unmarked pasting arities (from native SSC and the native completion over the gaunt νK). Original heads are added in formation order. For each head h, fullness gives b_h with h's exact written type and strict image, unmarked L FULL gives an anchor b_h ⇝ h, and h's track is lifted through the relative endpoint map of d₀ : R(Y) → Y, a globular trivial fibration, with both endpoint anchors and the proper tracks fixed. Literal maps α : L → A and β : A → L with βα = 1 return the tracks to L at their exact written types. Substitution compatibility holds because tracks are generic terms that are substituted. Units and composition comparisons are relative lifts with both earlier records fixed. Marking comes from the R5 criterion on C_str(Δ).
- *Ambient-one DES (A29 §4, A30).* Over an unmarked arity, an ambient-one inv term has identity strict image, so by the support criterion it depends on a single 0-cell; point cylinders are unmarked paths where FULL applies. Higher DES uses FHM's package lifting. On arbitrary marked contexts (A30, §9), mates built from the actual cancellations (9.1) carry the tracks of t⁻ˡ, t⁻ʳ, λ_t, ρ_t. Separate inverse candidates are never identified.
- *Q3 (A31; checked).* E = (Γ, v : A, e : u → v [inv]) with r(v) = u and r(e) = I_u. A coherent self-comparison of Γ is built by induction on declarations. If v has positive dimension, its track and e's come from the endpoint equifibration of R(Y) applied to (P(e), Q(I_u)) (principal term e⁻ʳ ; C_u). If v : ⋆, the new leg is e⁻ʳ : v → u and C_e = ρ_e ; υ_u, of type e ; e⁻ʳ → I_u ; I_u, which is the required strong track type. Each head application gets Ĥ[σ, qσ, Cσ] by literal substitution. Inv derivations transfer by substituting inv tracks for marked track variables. The proof needs no FULL on Γ.
- *What was not checked line by line.* The native normalization machinery of A01–A27 (≈ 9,000 lines: polydisc normalizers, slot action, typed blocks, overlap audit). Its interfaces are stated precisely, and the overall deduction is sound given them. Because this closes a long-open line, an independent review of those appendices is requested before downstream notes treat (HR) as settled.
- *Consequences.* (HR) is the hypothesis of round 2's theorem (P_K for finite direct K, with INIT compiled from INIT over bases). So that theorem is now unconditional, given SSC and pending the review. Q2 is no longer on the S46 critical path. §11 explains why the gaunt-target argument does not apply to the strict localization, whose tracks are nonidentity invertible cells. No follow-up prompt is needed for Q2 unless a later design step needs FULL on cylinder stacks.

## Independent review (2026-12-15, thread "Review the parametricity r6 proof")

**Verdict: the claim stands. (HR) holds for every head of L with (DES), (DES-inv) in every dimension, under the §3 premises together with the native cylinder results of the companion E5 r5 response (dependency 1 below), which I also checked. I found no gap. There are four wording points; none changes a conclusion.**

*Scope.* I read the main response (§§1–11) and appendices A01–A29 in full. I checked these against the papers or by hand: the chain-level and sign computations, every lifting argument I list below, and the head-and-anchor transfer. A30–A34 were not re-read; the filing verification covers them.

**The route, as I re-derived it.**

1. *Native layer (A01–A15, W = ordinary CaTT).* SSC gives the tensor-grid algebras H_q(A) with all head labels (A01 §3, induction on n+q with the top entry filled by SSC). It also gives the component criterion: a grid is invertible iff its highest first-factor row is (A02 §§4–5). The cylinder algebra R(A) comes with strict trivial fibrations d₀, d₁. The maps q_p = (d₀, Rp) (A03 §1) and r_p (A11 Lemma 1) are globular trivial fibrations when p is an equifibration, resp. a trivial fibration. On free native sources, rectification gives a strict F with η : F ⇝ G by structural recursion (A06 §4, A11 Lemma 2). The gauge formula rev(η) ; R(F)(γ) ; η acts on given cylinders (A06 §5, A10 §1). Left grids come by odd duality, not by a Gray swap (A12). Finite cubical matching maps and relative rectification are A14 and A15.
2. *Uniform families and strong slabs (A16, A20, A21).* Induction on the number of active slots: the compatibility δ_H^F has one fewer active slot, and H's arity is an inactive parameter. The outer legs are handled by the right-to-left sweep G(F(x⁻), h_m) ⇝ G(h_0, F(x⁺)). It acts by native slot action on the given tracks and uses balancing records with equal strict images (the tensor-unit calculation). No leg h_i is reversed. One-Θ compatibilities get strong action from an explicit interior candidate (the A21 §4 table), so no square is filled from a bare four-sided boundary.
3. *Normalization (A17–A19, A22–A27).* The raw L hom U_d over a polydisc is a free native computad, and U_d → νK_d is a globular trivial fibration by unmarked L FULL. This gives the face-compatible retraction r_d and normalizer a_d (A19). Opposite-face overlaps factor through one polydisc (A18 §5: a strict cell of νλS^m is an iterated identity on one generator). The common G normalizer uses the measure (Σ dim, Σ #native heads) (A22). Action on the whole normalizer diagram is built after its values (A23 §§1–5). Typed blocks, registration and paired extension (A24–A27) give a controlled calculus with prescribed-boundary fullness on unmarked arities (A26 §2.5, A27 Lemma 2).
4. *Transfer (A28–A29).* p = d₀ : R(Y) → Y is a globular trivial fibration, so r_p : R(R(Y)) → (R(Y) × R(Y)) ×_{Y×Y} R(Y) is one too. Its target triple (a⁻, a⁺, γ_N) consists of the two whiskered normalizer endpoints and the track of the controlled normal form. One lift Φ_h gives ĥ = R(d₁)Φ_h with exactly the written track type, because its proper boundary is fixed to the earlier squares. The time and normalization directions are consistent: d₀Φ = a⁻, d₁Φ = a⁺, R(d₀)Φ = γ_N. Every inhabitant of T(h) is inv, because T(h)[r] is a cell ⟦h⟧ → ⟦h⟧ in the loop-free 𝔉(Δ), hence an identity. β∘α = 1 is literal, because α only adds names.

**Spot checks.** Each of the following was recomputed and holds:

- A02 §2: the homotopy table dJ + Jd = 1 − ir on b, f, g.
- A02 §3 and A04 §2: the division chains (3.2)–(3.3) and (4)–(10).
- A04 §3: the retract argument iu ≼ iur.
- A03 §1: the five-step lift through q_p, (1.2)–(1.8).
- A11 Lemma 1: two-out-of-three, then FHM Prop. 4.1.5.
- A12 §2: the odd-dual swap. Both sides of the Koszul sign check give (−1)^{a+b} y ⊗ dx + (−1)^b dy ⊗ x.
- A12 Lemma 4.2: the gaunt-target argument.
- A14 Lemmas 1–3 and (4.2): m_{k+1}(p) ≅ r_{m_k(p)}.
- A18 (2.2)–(2.6) and §4: support reflection, including the inv case (an unmarked inv term has identity image).
- A19: U_d → νK_d is a trivial fibration exactly by unmarked FULL.
- A20 §0: inv derivations for identity-image fields. Include the field as u⁻ in C_str(Δ), apply the marking criterion, then substitute the diagonal back. r sends marked tracks to coherence-case cells, which are inv.

**Dependencies and wording points.**

1. *An external dependency the filing verification did not list.* The response imports three native results from the companion response `gray-catt-invertible-mixed-cells-r5-2026-12-15.md` (E5 r5): the construction of R(A) with trivial endpoint maps (its Appendix B1 §§2–3), the pair endpoint equifibration (B2), and the relative endpoint theorem, which says r_p is an equifibration whenever p is (B3 §1). The last is load-bearing. A11 Lemma 1, A14 and every relative lift in A15–A28 rest on it. A06 §1 and A14 §0 cite it as "related mixed-cells report, Part B, Section 1", and it has no proof inside this file. So the premises are the four §3 premises plus these native results. The native results themselves use only SSC and FHM (2406.13240 Thm 3.2.14, Lemma 3.2.7; 2511.09849 Def. 4.1.1). The E5 r5 review did not cover B1–B3, so I checked them here: B1 endpoint lifting, B2 (2.2)–(2.3), and B3 Theorem 1, (1.3)–(1.13). They are correct. In R(A) the cylinder tops are required to be invertible, a property rather than chosen data, so the lifts need no package fields.
2. *Target-version lifting.* A03 (last line of §2), A06 §1, A12 §2 and A15 §2.1 use target versions of equifibration lifting and of q_p. FHM define ω-equifibrations by source lifting only. The target version follows from FHM Prop. 4.4.2: lift a package whose forward cell is the inverse. This is the same wording point as (w1) of the E5 r5 review, and the response does not say it.
3. *A28's hypothesis vs. A29's use.* A28 is stated for a normal form at a translated boundary, whose proper fields are normalization cylinders. A29 applies it with b_h at the same written boundary as h, whose proper fields are unit records. The specialization is valid because of how the proper squares are built. Each is the track of the identity head on a boundary term s, obtained by literal substitution, so its R(d₀) and R(d₁) sides are both ŝ. Here the controlled track of an older term s ∈ T is its official track Ĥ[σ, σ̂]. A29 does not say this; one sentence would close the interface.
4. *"A raw L hom is a free W-computad algebra" (§2, used in A19).* This is true provided a single-hom head counts as native only when its written boundary is native. A head over ΣΘ whose boundary contains a nonnative subterm, such as f ; id_b, is a generator. Unique parsing then holds because L has no equations. The E5 r5 review (E4 §§1–2) records the same parse.

**Consequence.** S46(a) is closed: (HR) holds in every dimension, given SSC. Round 2's P_K for finite direct K, with INIT compiled from INIT over bases, no longer depends on (HR). The same holds for S46(b) and (g), which `parametricity.md` derived from (HR) on 2026-12-15. Q2 (FULL on cylinder stacks against the strict localization) remains open and is not needed. No new open item arises from this review.
