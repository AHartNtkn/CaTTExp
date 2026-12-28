# Reading: the presentation of C for lists of inputs and cells in every gap (`multimap-presentation.md`, S153 (a))

*2026-12-28. Thread "Prove the whole kernel sound", at the request of the author's thread. I did not write the note. I read it step by step and tried hardest to break the four steps the author named: Theorem 1, the Lemma (boundaries), Theorem 2 (a) and Theorem 5.2. Argument level.*

## 0. Verdict

**The note holds.** Theorems 1, 2 and 4, Corollary 3 and the Lemma go through. Theorem 5 holds at the level of Lemma 2.1 of `theorem-r-proof.md`, and that is enough for soundness in C and for O1 and O2 as stated. M-1 to M-4 below are one citation to open, two sentences, and one consequence for the gluing. So the specification's O1 is proved, for C, at argument level.

## 1. Theorem 1

- *The filtration.* For a non-commutative monoid in a cartesian category, the Schwede–Shipley stages are pushouts along Q_n × M^{n+1} → Lⁿ × M^{n+1}, with the factors interleaved. All objects are cofibrant, so these are homotopy pushouts. Q_n, the vertices of [1]ⁿ other than the top one, is closed under maps into it, and so is Q_n × M^{n+1} in Lⁿ × M^{n+1}.
- *A pushout along a sieve.* Its new objects receive maps from old ones, and send none back. The maps from an old b to a new p are the value at p of the left Kan extension along Q → P, that is, the homotopy colimit over Q_{/p}. Q_{/p} is the poset of proper J times M^{n+1}_{/m̲}, and the second factor has a terminal object. So this is the colimit over proper J, as stated. **M-4:** say "homotopy colimit" there. The point of the claim is that it comes out discrete.
- *The claim.* h(I) does not depend on J: it is the set of maps into the word with e at the places of I and a elsewhere. The transition maps J ⊆ J′ are the identity on each h(I). So the homotopy colimit is the sum over proper I of h(I) times the nerve of the proper J ⊇ I, which has the least element I. It is discrete. For a new source, h(I) is empty unless I is everything, since nothing leaves e except through words that contain e. The claim holds at every stage.
- *The formula.* I checked it at a corolla: a map u₀ e₁ u₁ … eₙ uₙ → y₀ e y₁ is (α₀ ⊗ e₁ ⊗ … ⊗ αₙ) followed by y₀ ⊗ v ⊗ y₁, with α₀ ∈ W_Θ(u₀, y₀ ⊗ w₀), αᵢ ∈ W_Θ(uᵢ, wᵢ), and αₙ ∈ W_Θ(uₙ, wₙ ⊗ y₁), each arbitrary and each giving a different map. That is the formula. At a chain with labels in the last gap it gives θ(a, b) of `diagram-models.md` §1. Gaunt: holds.

## 2. The Lemma (boundaries)

- *Elements of y c_{n,g}(Dᵏ) at T.* A vertex with n inputs can go only to a subtree with n leaves. So either T is a chain of unary vertices sent to one edge, or exactly one vertex goes to the whole corolla, with a label map u → Dᵏ in gap g. This is as stated.
- *The reduction.* The two copies of D^{k−1} in Dᵏ meet in S^{k−2} as sub-ω-categories. A map from u factors through both iff it factors through S^{k−2}. Two elements of the pushout with the same image are then identified iff the map u → S^{k−2} factors through one of the two (k−2)-disks. So the lemma is exactly the statement that u reaches at most one of p and q. For k = 1 the two points are disjoint and u is nonempty.
- *The argument for m ≥ 1.* Every generating m-cell x of u occurs in an m-cell y with an (m+1)-cell y₀ → y, where y₀ is the m-source of the total cell. S^m has only identities in dimension m + 1, so f(y) = f(y₀). The m-cells of S^m are p, q and identities, and none is a nontrivial composite, so f(x) = p forces f(y₀) = p. I agree with this. The recursion down the dimensions is right: a slice is parallel to the source one dimension down, so the slices of a slice are parallel to the m-source of the total cell.
- **M-1, the two inputs from Steiner, to be opened.** (i) An object of W_Θ, a Gray product of objects of Θ, has a total cell. This is z₁ ⊗ … ⊗ z_r for the total cells zᵢ of the factors, by ν(K ⊗ L) ≅ ν(K) ⊗ ν(L) and the tensor of cells. (ii) In a loop-free complex, a d-cell is a composite in dimension d − 1 of cells with one top generator each. Both are standard (Steiner, *Omega-categories and chain complexes*, HHA 6 (2004), arXiv:math/0403237, §§3–5). The note cites them from memory. Only (ii) carries weight, and the external team should get the proposition number. *[Opened 2026-12-28 by "Specify the complete Rocq formalization": (ii) is Theorem 5.6 (the atoms generate νK under composition, for a loop-free unital basis) with Proposition 4.2, or Proposition 5.4 at r = d − 1. It says what is used. The number is now in the note.]*

## 3. Theorem 2 and Corollary 3

- *(a).* Ω^or(Γ, T) is Map_W(M_Γ, M_T) with edges to edges. By Theorem 1 it is a product over the vertices of Γ, given the edges. Each factor is M_T(X⃗ with Θ_v in gap g_v, X_e). By the formula this is a sum, over subtree tuples that depend only on the trees, of products with one factor W_Θ(u ⊗ Θ_v ⊗ u′, y). That factor sends the spine of Θ_v to a limit, because W_Θ is full in the (∞,ω)-categories and ⊗ preserves colimits there. The spine is connected, and sums commute with connected limits of sets. Holds.
- *(c)* is (∗), and *(d)* is stated for Y_C directly. So `diagram-models.md`'s univalence localisation is not needed here, and Lemma 2.3 of `theorem-r-proof.md` reads Theorem 2 (d).
- *Corollary 3.* The boundary is a finite iterated pushout along monomorphisms, so Map(∂c_{n,g}(Dᵏ), Y_C) is the space of maps out of X⃗ with ∂Dᵏ in gap g. The fibre is as stated.

## 4. Theorem 4

Holds: it is Theorem L with Ω^or for Θ^or, and the only new inputs are Theorem 2 (a) and (b) and the Lemma. "Two cases" identifies the cells of M_Δ with 𝔉(Δ) of sheet §5. The point in the other gaps is a choice of 0-cell of the Gray product there, which is the sheet's choice of parallel multimap. The reverse interchanger is correctly excluded.

## 5. Theorem 5, and what it does not give (M-2, M-3)

- *5.1.* Fun(J, D) with ⊗ at each j is the cotensor in Mon, and it is a target by example (b). Fun(𝔼, D) ≃ D.
- *5.2 and 5.3.* Rectification and Reedy fibrant replacement give a strict, Reedy fibrant Y_•, so restriction is strict and the maps onto faces are Kan fibrations. The proper faces of J × K are exactly the faces in (∂J × K) ∪ (J × ∂K), so 5.3 is the matching map at J × K. Holds. This is the level of the old Lemma 2.1, which Theorem R used before `diagram-models.md`.
- **M-2 (sentence).** What is lost, compared with `diagram-models.md` Theorem 6, is the strict product law Y_{J×K} = (Y_J)^{NK} and Y_pt = Y on the nose. Theorem R in C uses neither: its H2(b) is up to equivalence, and Lemmas 2.2, 2.3 and S use only Reedy fibrancy. The note should say so in §6.
- **M-3 (consequence for canonicity).** `kernel-soundness.md` §48.1 item 3 (Lemma B) uses the literal exponential, so that (Y_Gl)_J is literally the comma of the diagram objects and π_• is a Reedy fibration over the syntax. For multimaps, this needs either the literal exponential for trees that the note mentions, with its version of Theorem 3 of `diagram-models.md`, or a Reedy replacement relative to the syntax: replace Y_• over a fixed Reedy fibrant syntax diagram, by the relative Reedy structure. This belongs with the note's open item "Gl is a target". It is not needed for soundness in C.

## 6. Smaller points

- *Example (a), D.* "A coinductive equivalence in a gaunt finite-dimensional shape is an identity": right, since in dimension above the top all cells are identities, so coinductive invertibility reduces to inductive invertibility there.
- *The mirror (§6).* co keeps Θ, so W_Θ, and reverses ⊗. So trees reversed with co on the labels is an automorphism of Ω^or. Holds.
- *HA 4.1.8.4* (rectification of monoids in a combinatorial monoidal model category) is cited from memory. Its hypotheses hold for marked simplicial sets with the cartesian product, where every object is cofibrant. The number should be checked when the citation is opened.

## 7. For the specification

- O1 is proved for C by Corollary 3, at argument level.
- O2's clauses on strict restriction and Kan fibrations onto faces are proved by Theorem 5.2.
- The strict product law is not needed. If the external file states it, it should say "up to equivalence" for multimaps (M-2).
- F3 can become "written and read" with a pointer to this review, with M-1 (open Steiner) and M-3 (the gluing) left.

## 8. Addendum: the Lemma (slices) and §7, the gluing (read the same day)

*At the author's request. I did not write either. **Both hold.** G-1 and G-2 below make explicit the input of Theorem 7 that the author asked me to push on. With them it holds.*

**Lemma (slices).** It holds.
- Step 1: the tensor of total cells has the components Σ_i z_i^α ⊗ z′_{n−i}^{(−1)^i α}, and a maximal x ⊗ x′ of dimension n lies in both ends, because z_i^± and z′_{n−i}^± each contain all maximal generators. That x ⊗ x′ is maximal only if x and x′ are follows because ∂b ⊗ x′ and b ⊗ ∂x′ have disjoint supports (the first factors differ in dimension), and x lies in exactly one of b^±.
- Step 2: when b is the only top generator of Y, Y_j^+ − Y_j^− = b^+ − b^− with both sides nonnegative, so x lies in the source or the target of Y. The case of several top generators is Steiner's Proposition 5.4 at decomposition index j, as stated. The cell y₀ → y is Y, or the part of Y₁ #_j … #_j Y_k up to and including Yᵢ.

**Theorem 6 (if E is a target).** It holds, with its stated condition that each GS is complete.
- (a): G is the restriction along ι_E, the right adjoint of a strong monoidal left Kan extension for Day convolution, followed by the monoidal localisation.
- (b): ev₁ is cocartesian over C^⊗, and so is its pullback along G^⊗, which is only a map of operads, since a pullback of a cocartesian fibration along any map is cocartesian.
- (c): slices of the Reedy structure present slices.
- *The restriction to a class of triples:* the vertices of J include the apex of each Λ, which lies in no proper end face. So the class is not seen by the matching objects there. The subpresheaf is still fibrant, by the argument of `kernel-soundness.md` §48.1 item 2: a trivial cofibration does not leave the class, because each object of its target is equivalent to one of its source.

**Theorem 7, and its input.** The theorem is formal once the span E_• ← Ẽ_• → S(C_•) is given, as the author says. I checked the proof: ev₁ is a strict morphism of strict 𝕋-models, limits of these are computed on underlying sets, and the fibres and Kan fibrations come from SM7 for P_• → C_•. The input is where the work is, and Lemma L as written (`syn-pair-algebraic-gluing.md` §4) gives it at J = pt only. Two steps take it to every J:
- **G-1 (the identification).** "Σ assigned on generators, relative to the boundary" is a weak morphism in the sense of Garner (*Homomorphisms of higher categories*, arXiv:1008.1291, already cited in `syn-pair-algebraic-gluing.md` §1). For a theory presented cellularly by the boundary inclusions F_𝕋(∂D) → F_𝕋(D), as 𝕋 is, weak morphisms E → S are the strict morphisms Q E → S out of the cofibrant replacement, and Q E → E has the lifting property against those inclusions. So take Ẽ_J := Q(E_J). Q is a functor, so Ẽ_• is strict along end faces wherever E_• is, and Q(E_J) → E_J is natural.
- **G-2 (Lemma L at every J, relative to the faces).** Choose Q(E_J) → S(C_J) by induction over the end faces of J and then over the generators of Q(E_J). Q sends generators to generators, so at a generator g the value is prescribed on the boundary of g and on each face of J, by the earlier choices. It must lie in the fibre of S(C_J)(D) → S(C_J)(∂D) ×_{S(C_{∂J})(∂D)} S(C_{∂J})(D), which is a Kan fibration by the Reedy fibrancy of C_• (and of P_•). The space of Σ_k at J with given boundary is contractible by step 5 of Lemma L, run for E_J → C^J: (L1) to (L3) hold vertex by vertex in C^J, and the coherence case holds in E_J, which is a strict model of the theory along end faces. A contractible space over a Kan fibration has nonempty fibres, so the choice exists.
- **G-1 and G-2 should be written into §7.2**, in place of "Input: Lemma L in this form, over all J". Lemma L itself needs no change.

**One question, not a defect.** Gl_• is strict along end faces only, as (G-c) of `kernel-soundness.md` §40.1 already was for the syntactic side. Theorem R in Gl is in its relative form, with (I) up to a path. Before this, the strict exponential of §48.1 gave strictness along projections for the semantic side as well. I found no place in `kernel-soundness.md` §47 or in the canonicity rows that uses strict projections in Gl, and (G-c) says end faces are all that the syntax gives. The author should say so in §7.2, so that the external team does not look for it.

*Verdict for the specification:* the gluing case (M-3) is settled for canonicity by Theorem 7, with G-1 and G-2. "Gl is a target" holds when E is one and each GS is complete (Theorem 6). Nothing uses that E is one.
