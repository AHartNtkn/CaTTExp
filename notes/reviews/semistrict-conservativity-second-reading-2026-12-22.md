# Second reading: conservativity at suspensions, and Catt_sua over CaTT (R3.7–R3.11)

*Thread "Check conservativity at suspended contexts" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbFYbpPuuxz6dARPDu7f4KHb`), ledger S19. Subjects: §3 of `semistrict-conservativity-older-proofs-2026-12-22.md` (cited OP §3), and Responses 7–11 of `../conjectures/answered/semistrict-surface-conservativity-r3-2026-11-27.md` (cited R3.n), with the lemmas they cite from Finster–Rice–Vicary, arXiv 2302.05303v2 (cited FRV). Statements concern the raw-parallel binary relation ≈ʳ_S and the inhabitation sense of conservativity.*

"Argument level" means each step was re-derived or followed on paper. "Construction level" means the construction was read and no gap was found, but not every compatibility was re-derived. Nothing here is formalized.

## 1. Verdicts

| Claim | Verdict |
|---|---|
| OP §3: ≈ʳ_S is conservative over CaTT_G at ΣΛ, for every finite computad Λ, every S ⊆ {A, U, I}, both coherence forms | **holds**, argument level, given R3.5 |
| **Extension:** the same at every finite computad with no two generators composable along an object (§2.3) | **proved on paper here**, by the same argument |
| "A raw-parallel counterexample needs at least three objects" (was in the outbox prompt) | **false inference**, corrected (§2.4) |
| FRV lemmas cited by R3.6–R3.11 | **stated as cited, hypotheses met at each use**; one use needs a range the paper's Theorem 30 omits, which holds (§3) |
| R3.7–R3.10 | **no gap found**, argument level except the inputs in §5 |
| R3.11 | **no gap found**, construction level |
| Catt_sua is conservative over CaTT in every finite context and degree | **supported by two readings**, with R3.11 at construction level |

## 2. The suspension theorem

### 2.1 What was re-derived

- *Step 1 (restriction).* Strict evaluation commutes with restriction, because sending every stationary hom to a point and the crossing column's hom to F(Θ_j) is a functor of enriched categories. A Gray total then goes to the total of Θ_j, padded iff another column has positive dimension. In the variable form, a subterm that uses a variable y inside column j has strict support running across that column. So it crosses, and restriction keeps it. This includes occurrences of y only in the type.
- *Step 2 (equations).* The formula for wᶜ gives ∂(wᶜ) = (∂w)ᶜ literally, for whiskers on either side and for every cut k > 0. So literally equal types stay literally equal, and raw-parallel pairs stay raw-parallel. Congruence inside a head's generic type is covered by applying the same statement to the arity with its induced colouring. An accepted clause-(ii) head restricts to a full-support coherence: if the restricted total were unpadded, its two faces would be different cells with equal strict values.
- *Step 3.* R2.227 was followed. Its interpretation fixes the binary constructors, sends disc heads to the top variable and endo heads to identities. So it covers R, including disc removal. R3.5 is taken from OP §2 and was not re-derived.
- *Step 4.* The mixed cylinder K_Θ was rebuilt. HG_Θ → F(Θ) has the lifting property against all boundary inclusions of globes. The lift clamps to the supporting subtree and uses one head on a single-column arity, where both coherence forms agree with the ordinary condition. The endpoint H_Θ → J_Θ is a trivial cofibration, so K_Θ → F(Θ) is a weak equivalence, and the gaunt-target test makes it a trivial fibration. Both projections of M are raw CaTT_G-morphisms with lifts at prescribed boundaries. In degree 0 a path head restricts to its crossing edge, and the same lift applies with empty boundary.

### 2.2 Two sentences to read precisely

Neither is a gap.
- "A cylinder tuple J_Θ → Y extends uniquely to K_Θ by freeness at the left end." The uniqueness is among maps whose restriction to HG_Θ is the forward hom of a CaTT_G-morphism out of the free algebra on ΣΘ. A bare CaTT-map out of K_Θ is not determined by J_Θ.
- The induction also needs the substitution maps K_Θ → K_Ξ to commute with the projections to F(Θ) → F(Ξ). They do: on J_Θ each chosen lift lies over the fold followed by its strict cell, and on HG_Θ strict evaluation is functorial.

### 2.3 Extension: no composable generators

**Theorem.** Let Γ be a finite computad for CaTT_G in which no object is both the 0-source of a generator and the 0-target of a generator, possibly the same one. Then ≈ʳ_S is conservative over CaTT_G at Γ in every dimension, for every S ⊆ {A, U, I} and both coherence forms.

*Proof.* By strict support, a term from x to x uses only x. A term from x to y with x ≠ y uses only x, y and generators from x to y, and it crosses exactly one column. This also holds for surface terms, since the equations preserve ordinary strict support. So it is enough to treat Γ with two poles 0, 1 and every other generator from 0 to 1.

Its attaching types need not be suspensions of CaTT types. They may contain whiskers by coherences 0 → 0 or 1 → 1. The proof of OP §3 never uses that they are suspended:
- restriction turns Γ into a finite CaTT-computad Γ|, generator by generator;
- steps 1–3 apply to terms over Γ, with Γ| in place of Λ;
- step 4 uses only free algebras on *trees* ΣΘ, and freeness of 𝒢 on Γ to lift the tautological assignment. The projected assignment in Σ′Y is an assignment of Γ| in Y. ∎

For Γ = ΣΛ this is OP §3.

### 2.4 Where a counterexample can live

A raw-parallel counterexample over CaTT_G must contain two generators composable along an object, or one composable with itself (a loop, or a cell on an identity 1-cell). It need not have three objects: (x, a : 1ₓ → 1ₓ) has one object and is not a suspension. For S ∋ I₀ round 1, Response 7 gives a failure at one scalar. The prompt `semistrict-surface-gray-kernel-r2.md` had drawn the "three objects" conclusion. Its owner replaced it with the statement of §2.3 on 2026-12-22 (PR 1194).

## 3. The cited lemmas of Finster–Rice–Vicary

Numbers in R3.6–R3.11 match arXiv v2. Each statement was compared with its use.

| FRV | Content | Used in | Remarks |
|---|---|---|---|
| Def. 4, 18–23 | standard coherences, insertion | all | Def. 23 prints lh(S) ≥ dim(T); it must be lh(P) ≥ dim(T), as the redex condition shows |
| Thm 30 | standard types transport along κ | R3.6, R3.8–R3.10 | stated for n ≤ dim(S) + 1; see below |
| 33–37 | insertion of a coherence of excess dimension, by successive prunings | R3.7 | matches |
| 41, Cor. 42, Thm 43 | termination, confluence | R3.6–R3.8 | hold for terms over any valid context, so over arbitrary raw telescopes |
| 45, 47 | boundaries of an inserted tree | R3.10 | used at n = r − 1, leaf height r; the cases n ≤ th(T) and n > th(T) are exactly the two hypotheses |
| 48–52 | nested insertions | R3.6, R3.7 | 52 needs T nonlinear. Met: in the published reduction a linear inserted head is a disc or an identity, and neither admits an insertion |
| 53 | two branch addresses of one leaf | R3.6, R3.7 | needs both to be insertion points, met |
| 54–58 | insertions at different leaves | R3.6, R3.7, R3.10 | 58 compares the variant substitution ≪′; Lemma 57 is needed to return to ≪, and its equality is of rank below the head, so it is available in B_{r−1} on lower positions |
| 61 | inserting a disc | R3.7 | matches |

**Range of Theorem 30.** When a chart has lost all its rank-r inputs and lower insertions continue, its tree can have height below r − 1, while its type is still the standard type in degree r. This is outside n ≤ dim(S) + 1. The statement still holds: above degree dim(S) + 1 both sides are iterated identities on the standard term, by endo removal, by induction on n. Rice's thesis states the type part for all n (arXiv 2502.17068, Theorem 3.4.37). Charts with a live rank-r input have height r, inside the paper's range.

**The confluence proof.** The proof of Theorem 43 was read, and compared with the version in the thesis (§4.3.2). No problem was found. The thesis excludes insertion of unary composites, which removes one case and does not change the equality.

**Finite check.** `tools/researcher-checks/semistrict-surface-2026-12-22/insertion-tree-lemmas.py` implements inserted trees and the action of ι and κ on locally maximal positions, independently of the repository's other tools. It checks:
- the tree and position parts of Lemmas 50, 52, 53 and 58, and the tree parts of 45 and 47;
- the residual-edge claim of R3.6 (trunk height and least branch heights preserved by a positive splice);
- R3.10's formula for a wholly erased root chart, at the level of trees.

It passed on all trees S with at most 6 edges and T, U with at most 6 edges: 17,689 insertion points, 947,776 nested and 837,218 disjoint pairs, 6,749 positive splices. Replacing the case split d ≤ th(T) in the last item by d ≤ th(T) + 1 makes it fail, so the test is not vacuous. It does not check equalities that need conversion (the inner labels in Lemma 52, or Lemma 57). For those the paper cites its Agda development, which was not rerun.

## 4. R3.7–R3.11

- *R3.7.* Uniqueness of the map to the terminal chart follows from η_c = η_{c′} f for each generator f and η = id at the normal chart. That needs local confluence *with the exterior retained*, which the table above supplies. The loop restriction commutes with lower insertions by Lemma 58. The protecting sections were re-derived: when a rank-r tip is erased, represent the merged face by the endpoint next to the second marked tip. The composite then falls on the other neighbour and reduces by unit and disc removal.
- *R3.8.* The one-edge assertion was re-derived. If both vertices survive a specialization and their edge were irreducible, a two-vertex tree and a corolla would be different normal forms of one operation. A contracted vertex with a rank-r input cannot be an endo, since the common face has dimension r − 1 and cannot use that input. Associativity follows from the description by restricted partitions.
- *R3.9.* If a structural map factors through a lower object, its first factor sends every rank-r generator to an identity, by the defining square. So the first lower cut of a word is the total identity quotient and is unique. Both facts about i_! follow. One step cites "the published disc calculation" for Catt_sua terms on a disc, which FRV does not state. Direct proof: in a normal term over D_n no maximal argument is an identity, so all are positions. No two positions of a disc are composable, so the arity is a disc. The head is then removed by disc or endo removal, unless it is an identity. So normal terms are positions and iterated identities. All equations used have rank at most that of the term, so this holds in B_r.
- *R3.10.* The intermediate-label lemma is correct: relabelling does not change the substitution on shapes. Its hypothesis (the generic terminal chart stays terminal after specialization) was checked at both uses. A retained vertex's lower maximal positions are lower maximal positions of the terminal chart, with the same label and the same least branch height. So a further insertion at the vertex would be one at the terminal chart.
- *R3.11.* Three places where the construction could have failed were checked:
  - *Status changes at a seam.* Activating a cut turns a free slot with transfer 1 → G_s into a marked slot. The square with the structural identity point commutes on the nose.
  - *Vertices that disappear under permanent composition.* A disc contributes an identity leg. A wholly erased standard interior contributes the initial object B, and a wholly erased outer vertex keeps its actual root chart.
  - *Formal coefficients.* The comparison with the presheaf is built over the lower data of Q before specializing to L, so no factorization in L has to lift to Q.

  The assembly of these diagrams into a functor out of the envelope was read at construction level. This is the least-checked step of the proof.

## 5. Not covered

- R3.5, and the inputs shared by both rank inductions: raw model structure, left properness, R2.261. See OP §2 and `r222-inputs-2026-12-16.md`.
- The repository checks that call Rice's `catt-strict` binary, which is not available here.
- Any formalization.

## 6. Open items

| Item | Owner |
|---|---|
| ≈ʳ_{A,U,I⁺} over CaTT_G at contexts with composable generators | "Settle what the surface may identify" (S65) |

Both checks requested in OP §6 are done. No defect was found that needs a repair of a rule or a proof.
