# Is the full family of composite-crossing laws admissible over the least theory with directed interchange?

*A self-contained problem. §1 fixes notation and lists what is proved; those results are not re-asked. The theories are defined in full in earlier published answers, at the permanent links below (each file is an earlier problem statement followed by the researcher responses to it). They are cited in brackets:*
- *[r5] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r5-2026-11-20.md>: the T₁₂ signature and the guarded round-5 equations (Researcher Responses 1–34).*
- *[r6] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r6-2026-11-20.md>: §2, items (K47)–(K50) (requirements 1–5 for T₁₂).*
- *[r8] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md>: Researcher Response 1 (the least theory V; undecidability of admissibility).*
- *[r9] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r9-2026-11-20.md>: Researcher Responses 2–5 (laws visible on pasting diagrams).*
- *[r10] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/lax-interchange-every-dimension-r10-2026-11-20.md>: §2 item (K73) and Researcher Response 3 (decidability).*
- *[P] <https://github.com/AHartNtkn/CaTTExp/blob/c2cdef046006f3bc3dab12db61bed38d969599b3/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md>: Researcher Response 1, §1–2 (constructors, relation table, guards).*

**What we are asking for.** In a strict theory where interchange is a directed cell at every level, the interchanger of a composite and the paste of the interchangers of its factors are two parallel cells. Gray categories identify them (that is how their interchanger is functorial in each variable). The least admissible theory V identifies them for interchangers along a 0-cell but not along higher cells. We ask whether **all** these identifications can be added to V at once, in every degree, without losing admissibility, or else exactly which subfamilies can.

## 1. Setting

**Composition.** Reflexive globular sets with partial compositions ∗ₖ of n-cells along k-cells (k < n), in diagrammatic order, strictly associative and unital, with whiskering by lower cells strictly functorial (ω-sesquicategories).

**The signature.** The T₁₂ signature of [r5]: the sesquicategory operations; for every k < l an elementary interchanger, which for (l+1)-cells F : f ⇒ f′ and G : g ⇒ g′ in interchange position along a k-cell is the (l+2)-cell
```
ι_k(F, G) : (f ◁ G) ∗ₗ (F ▷ g′)  ⇛  (F ▷ g) ∗ₗ (f′ ◁ G);
```
naturality cells per varying argument with Leibniz-signed orientations; higher cells between routes; and the auxiliary operations of the completion (binary joins h(A, B), lifts W(A, B) of binary globe tensors, H_L, H_R, K, J, shifted joins). An interchanger along k = 0 is **outer**; along k ≥ 1 it is **inner**. More generally a contextual letter is *inner* if the quotient of requirement 4 below sends it to an identity.

**Requirements.** A strict theory on this signature is *admissible* if its free objects F(Γ) on finite globular pasting diagrams Γ satisfy:
1. an explicit combinatorial description by generators with explicit boundaries;
2. two cells of the same dimension using the same generators, in an expanded basis, are equal;
3. every elementary interchanger exists and its reverse does not;
4. making every interchanger along a k-cell with k ≥ 1 an identity gives the free Gray-enriched category on Γ, and making every interchanger an identity gives the free strict ω-category on Γ;
5. closure under substitution of cells for generators.

**V** is the least admissible theory on pasting diagrams: the forced base B (structural operations, the presentation of [P], face and unit declarations, the outer unary subdivisions at cut 0) plus the guarded round-5 equations. For every admissible E and every Γ the identity on letters gives a generator-preserving map F_V(Γ) → F_E(Γ). ([r8] Response 1.)

**The composite-crossing laws.** For k ≥ 0 and cells in interchange position along a k-cell:
- *left split* Lₖ(F₁, F₂; G): ι_k(F₁ ∗ F₂, G) equals the paste of ι_k(F₁, G) and ι_k(F₂, G), with their whiskerings;
- *right split* Rₖ(F; G₁, G₂): the mirror statement for a composite right input.

Here F₁ ∗ F₂ is the composite along the dimension in which the crossing moves, and the laws are imposed in every degree (F, G of any dimension above k + 1) and for every substitution instance, including composites of loops (F₁ = F₂ = X for an endomorphism X). Write **Split** for the set of all Lₖ, Rₖ with k ≥ 1, in all degrees. (The laws with k = 0 are in B.)

**Known results (all proved).**
- (K73) [r10]: if a finite set S of unconditional equations holds at every generic T₁₂-tuple, then V + S is admissible; if S fails at a generic Gray or strict tuple, V + S is not admissible. In particular V + {L₁ at degree 4} and V + {R₁ at degree 4} are admissible and distinct.
- [r9] Response 2: T₁₂ contains the degree-4 inner splits, but the degree-5 cells I₂(H_e², H_l) and the paste of two I₂(H_e, H_l), for proper 4-loops H_e, H_l on adjacent doubled blocks, are distinct in T₁₂. So **Split is not T₁₂-valid**, and (K73) does not apply to it.
- [r9] Response 3: on the eight-span arity of (K63) with proper 4-loops X, Y, the law S_{d,p} (E(X^{dp}, Y) equals the paste of p crossings of X^d past Y) fails in V; every selection of S_{d,p} admitted by a positive conserved weight f with f(dpm) = p f(dm) is admissible over V (f(m) = m admits them all); the resulting profiles embed the inclusion order of sets of primes. These laws are instances of Split.
- [r9] Response 4: admissibility over V is not closed under finite unions. [r8]: admissibility of a law set is undecidable in general.
- Every member of Split holds in the free Gray-enriched and free strict ω-categories (both sides become identities), so requirement 4's quotients are not obstructed outright.
- [r10] Response 3: equality and reachability in F_{V+S}(Γ) are decidable for T₁₂-valid finite S with input arities of height at most 3.

## 2. Questions

**Q1 (main).** Is V + Split admissible, in every dimension? If yes, are equality and reachability in F_{V+Split}(Γ) decidable, uniformly in Γ and the degree? If no, give a finite pasting diagram and a pair of cells on which requirement 3 (or 2, or 4) fails, and describe the largest admissible subfamily of Split that is closed under substitution and whiskering, if one exists. Otherwise show that none exists, by exhibiting two such subfamilies with no admissible common extension.

**Q2.** Whatever the answer to Q1: is there a natural class of strict algebras (for example, algebras in which every inner interchanger is built from Gray tensor structure at each level) whose free objects on pasting diagrams are exactly those of V + Split, or of the largest subfamily of Q1?

**Q3 (fallback, only if Q1 is out of reach).** Q1 for the left laws alone (all Lₖ, k ≥ 1), or for all of Split restricted to global degree ≤ 6.

## 3. What counts as a solution

A complete answer to Q1 (positive with decidability, or negative with the largest subfamily or its non-existence). Otherwise an answer to Q3.

## 4. Literature (searched 2026-12-14)

- Gray categories and their interchanger axioms: Gordon–Power–Street, *Coherence for tricategories*, Mem. AMS 1995; Forest–Mimram, arXiv 2109.05369 (Gray categories as 3-sesquicategories with an interchanger subject to composite-crossing axioms).
- Ara–Maltsiniotis, arXiv 1607.00668 (lax Gray tensor of strict ω-categories); Gepner–Heine, arXiv 2510.10504 (oriented categories).

None treats directed interchange at inner cuts with the composite-crossing laws in every degree.
