# Invertibility and pseudo markings for the lax core (L)

> **Current state (2026-12-16):** this is the two-tier design; the kernel now has one mark judgment over uniform L with (COH-cert), marks as schemes, and Theorem 3.5.2 proved given SSC (ledger E5). Current statement: `spec/03-invertibility-markings.md`. The text below is the research record and may describe superseded designs.

*Design notes, 2026-11-18. Ledger items E4, E5, E8, E9, E10 (and an attempt on E6). Builds on `pseudo-vs-gray.md` (§2.4, §3, §3.5), the proved result in `conjectures/gray-vs-cartesian.md`, and the ICaTT rules written out in `icatt-and-rice-rules.md`.*

*Markers as elsewhere: **[paper]** checked against the source; **[conj]**; **[proposal]**; **[proved]** proved here, with the proof given.*

## 0. Summary

1. **Two judgments, not one.** L needs an *invertibility* judgment `Γ ⊢ t inv` (ICaTT's, minus its equations) and a separate *pseudo* judgment `Γ ⊢ t ps`, "every Gray cell with t as its later factor is invertible". Pseudo is one-sided in execution order: a pseudo transformation has invertible naturality cells against cells *before* it, not after (§1.2, Example 1.6c). "Recursively pseudo" is ps on the cell and on every boundary cell of hom-dimension ≥ 1, which is the corrected C1″ (§1.3).
2. **Propagation rules, all proved sound** in oriented (∞,ω)-categories and in the strict Gray model (§2):
   - (INV-fac) a Gray generator with an invertible positive-dimensional factor is invertible. This proves the old [conj] "an interchanger with an invertible factor is invertible";
   - (PS-fac) a Gray generator whose factor xⱼ is pseudo, with a positive-dimensional factor somewhere before it, is invertible;
   - (can-L) the L analogue of ICaTT's `can`: an operation-case coh is invertible (resp. pseudo) when each top generator of its Gray unfolding is; coherence-case cohs are always invertible;
   - (OBJ-k) an object C marked `grpd_k` makes every cell of hom-dimension ≥ k in any hom 𝒦(X, C) invertible. This is the "C has only invertible k-cells" propagation asked for in `pseudo-vs-gray.md` §5.3.
3. **P ≈ L + marking, semantic half: proved** (§3). Oriented (∞,ω)-categories whose composition inverts all mixed cells are exactly Cat_ω-enriched ∞-categories. The proof: by the n-ary form of the gray-vs-cartesian theorem, the cartesian multimorphisms form a sub-∞-operad of the Gray ones, so algebras over the first are algebras over the second whose operations land in it. The **syntactic** half (a conservative translation of CaTT into L + "everything is ps") is proved for the interchange case and reduced to one lemma in general; it is open.
4. **Representables and lax homs over L** (§4). Restating the hom rule and R-A over L is straightforward. The claim that "G1 disappears" under L is **half right**: *using* a lax cell (reading off its Gray-shaped components) needs no Gray context, but *introducing* a lax cell from component data does, and then the syntactic-matching problem behind G1 comes back. It is posed as Conjecture CT (canonical Gray terms) in `archive/conjectures/canonical-gray-terms.md`.
5. **Cost** (§5). The [conj] "supports computed symbolically are polynomial in term size" is **false for explicit supports**: the term T over the n-fold wedge of 2-cells has size O(n) and support of size 3ⁿ, and the chains of its iterated source have size C(n, k). A restated question (decide the side condition in time polynomial in the *shared* term size) is open and passed to the Agda thread to measure.
6. **Surface defaults** (§6), settled by worked counts, not by asking: the kernel has no defaults; the surface marks only at declaration sites (`pseudo`, `grpd_k`), derives everything else by §1's rules, and uses the **∂⁻-layering** as the default horizontal composite, because every directed interchanger then leaves the default.
7. **E6 (uniform L construction): attempted, not solved** (§7). One obstruction is made precise: no free uniform structure can be the Steiner realisation ν(K) of a single complex, or of a hom-wise family of Steiner complexes; its homs must themselves be presented hom-wise, recursively, and the missing piece is a Gray tensor of such towers on free objects. The marking design of §1 is stated so that uniform L only adds one more judgment (`ord`, §1.5).

---

## 1. The rules [proposal]

### 1.1 Setting and notation

L as in `pseudo-vs-gray.md` §3: contexts, and coh over pasting schemes Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ, with supports in the Gray unfolding U(Γ) = Θ₁ ⊗ … ⊗ Θₙ (execution order).

- For a term t whose iterated 0-source and 0-target are objects a, b, write **hd(t) := dim t − 1**, its dimension *in the hom* 𝒦(a, b). Objects have no hom-dimension; 1-cells of 𝒦 have hd = 0.
- A generator of U(Γ) is g = x₁ ⊗ … ⊗ xₙ with xᵢ a cell of Θᵢ (a variable of ΣΘᵢ other than its two objects), dᵢ := dim xᵢ in Θᵢ. Its dimension is Σ dᵢ. It is **mixed** if at least two dᵢ ≥ 1.
- For a substitution γ out of Γ, write g[γ] for the **Gray cell of g at γ**: the op-case coh over the wedge ΣD^{d₁} ∨ … ∨ ΣD^{dₙ} with its canonical ∂⁻ → ∂⁺ type, substituted with (x₁[γ], …, xₙ[γ]). For n = 1 this is x₁[γ] itself (up to the unary-composite coherence); for one positive factor it is a whiskering; for mixed g it is an interchanger.

### 1.2 Judgments and rules

Two new judgments, both proof-irrelevant (no new terms):

```
Γ ⊢ t inv        t is invertible
Γ ⊢ t ps         t is pseudo: for every positive-dimensional cell y composed *before* t,
                 the Gray cell y ⊗ t is invertible
```

plus ICaTT's destructors as **term formers without equations**:

```
Γ ⊢ t inv    Γ ⊢ t : u → v
──────────────────────────────────────────────────────────────
Γ ⊢ t⁻ˡ : v → u     Γ ⊢ t⁻ʳ : v → u
Γ ⊢ λₜ : t⁻ˡ ∗ t → id v     Γ ⊢ ρₜ : t ∗ t⁻ʳ → id u
Γ ⊢ λₜ inv     Γ ⊢ ρₜ inv
```

(The names t⁻ˡ etc. are ICaTT's linv(e), …, with the evidence e erased: since inv is a judgment, the destructors depend on t only. There is no β or η, so there is nothing for ICaTT's can/rec equations to say.)

**Marked declarations.** A context may declare a variable with marks: `(x : A)^inv`, `(x : A)^ps`, and for objects `(C : ★)^{grpd_k}` (k ≥ 1). Rules: `(x:A)^m ∈ Γ ⇒ Γ ⊢ x m`. A substitution `Δ ⊢ γ : Γ` must send every marked variable to a term with the same mark: `Δ ⊢ x[γ] m`. This is the marked-computad style of Benjamin–Champin–Markakis (`icatt-and-rice-rules.md` §3). *Precision from the Agda encoding (PR #41):* a variable marked `grpd_k` must be sent to an object **variable** marked `grpd_k′` with k′ ≤ k, since (OBJ-k) reads the mark off the object variable and object constants carry no marks.

**Propagation rules.** Below, `Δ ⊢ coh_{Γ,A}[γ] : A[γ]` is an L-coh (operation or coherence case), and g ranges over the generators of U(Γ) of the top dimension D := dim U(Γ) (in the op-case, hd of the coh is D; in the coherence case it is D + 1).

```
(COH-inv)    coherence case                                  ⇒  Δ ⊢ coh_{Γ,A}[γ] inv
(OP-inv)     operation case, and Δ ⊢ g[γ] inv for every top g  ⇒  Δ ⊢ coh_{Γ,A}[γ] inv
(OP-ps)      operation case, and for every top g:
               Δ ⊢ g[γ] inv  or  some xⱼ in g has dⱼ ≥ 1 and Δ ⊢ xⱼ[γ] ps
                                                             ⇒  Δ ⊢ coh_{Γ,A}[γ] ps

(INV-fac)    some i with dᵢ ≥ 1 and Δ ⊢ xᵢ[γ] inv             ⇒  Δ ⊢ g[γ] inv
(INV-obj)    all dᵢ = 0 and Δ ⊢ xᵢ[γ] inv for every i          ⇒  Δ ⊢ g[γ] inv
(PS-fac)     some j with dⱼ ≥ 1, Δ ⊢ xⱼ[γ] ps, and some i < j with dᵢ ≥ 1
                                                             ⇒  Δ ⊢ g[γ] inv

(INV⇒PS)     Δ ⊢ t inv, hd(t) ≥ 1                             ⇒  Δ ⊢ t ps
(PS*)        Δ ⊢ t ps, and (hd(t) = 1, or Δ ⊢ s ps* and Δ ⊢ u ps* for t : s → u)
                                                             ⇒  Δ ⊢ t ps*
(DES)        the destructors and their units are inv (above)
(OBJ-k)      Δ ⊢ t : A, the 0-target of t is C, Δ ⊢ C grpd_k, hd(t) ≥ k
                                                             ⇒  Δ ⊢ t inv
```

Remarks.
- (COH-inv) and (OP-inv) for n = 1 are exactly ICaTT's can-intro with Var_{dim A+1}(Γ) as the set of top generators (Thm 3.8). In the coherence case, D < hd(coh), so the condition is vacuous, as in ICaTT.
- In (PS-fac) the order matters: "before" is execution order, i < j. (INV-fac) and (INV-obj) are symmetric.
- (OP-ps) also covers the identity transformation and whiskerings of pseudo cells (Example 1.6b).
- *Revised again 2026-12-14 (ledger S47): the premises of (PS-fac) and (OP-ps) are top-only **ps**.* Proposition 2.4 below proves both sound; Theorem 2.2′ shows that ps then means "pseudo at the top" in the canonical model. The 2026-11-18 revision it replaces is kept for the record in the next bullet.
- *Revised 2026-11-18 after the recalled-claims check (superseded 2026-12-14).* The premises of (PS-fac) and (OP-ps) are **ps\*** (recursively pseudo), not ps. With ps\* the soundness proof (Lemma 2.2) uses only the verified C1′; with top-only ps it needed an unproved criterion for invertibility in Fun^lax. The top-only version is recorded as Conjecture 2.2′ below. Since a declared `ps` mark on a 2-cell (hd 1) is already ps\*, this changes nothing for pseudo *transformations*; it matters only for pseudo modifications and higher, which must be declared ps\* (as C1″ requires anyway).
- Everything is decidable: the rules are syntax-directed on coh, the generators of U(Γ) are finite, and the marks are finite data.

### 1.3 Recursive pseudo

Define `Γ ⊢ t ps*` ("strong") by: hd(t) = 0, or (`Γ ⊢ t ps` and, if hd(t) ≥ 2, `Γ ⊢ s ps*` and `Γ ⊢ u ps*` for t : s → u). For hd(t) = 1, ps* = ps.

This is the corrected C1″ of `gray-vs-cartesian.md` (verified): an r-cell of Fun^lax(B, C) is strong iff its adjunct Dʳ ⊗ B → C inverts **all** mixed cells, including those on boundary faces. The mixed cells on the boundary faces are the ps conditions of the boundary cells. So **ps* is "pseudo" in the sense of P**. ps alone is the more general building block (standard 4). Since 2026-12-14 (ledger S47, Proposition 2.4) the propagation rules (PS-fac) and (OP-ps) use it; ps* stays the notion that matches P (a pseudo transformation, modification, …, with pseudo boundaries), and the one used by the pseudo hom of §4.

A declaration `(x : A)^{ps*}` abbreviates the ps mark on x together with the requirement that the boundary terms in A are ps*. The verified counterexample (B = D¹, C = D³: a modification between two strong transformations that is not strong) shows that ps* on the boundary does **not** give ps on the cell, so the mark on every higher cell is genuinely needed.

### 1.4 Do we need ICaTT's rec?

ICaTT's rec builds invertibility of the image of a cell under an arbitrary construction (a term over the walking equivalence). In L the constructions are cohs and substitutions, and invertibility of the images is given directly by (OP-inv), (INV-fac), (INV-obj), and closure of inv under substitution. A case that these do not cover would be a construction that is not a single coh, e.g. a term over Eⁿ⁺¹ that applies a destructor and then composes. Such terms are cohs applied to destructor terms, which are inv by (DES), so (OP-inv) handles them. **[conj]** rec is admissible in this system: every term over Eⁿ⁺¹ of the form t[μ] (factoring through the underlying disk) whose top generator is invertible is derivably inv. Not needed for anything below; recorded so the question is not lost. *Update 2026-12-14:* for ICaTT itself (no β/η) rec is proved admissible, `icatt-rec-admissibility.md`; the L version is ledger E4a.

### 1.5 Uniform L (adjacent work while E6 is open)

Uniform L adds directed interchange *inside* objects. The same shape of rule handles it, with one more object mark:

```
(C : ★)^{ord}     C is an ordinary ω-category: inner interchangers of every hom 𝒦(X, C) are invertible
```

with an (INV-fac)-style rule for the inner Gray generators of the uniform unfolding, once that unfolding exists (§7). The check "marking C ord restores plain CaTT inside C" (E7) is then the statement that, under `ord`, the uniform rule's accepted terms in 𝒦(X, C) coincide with two-tier L's up to invertible cells. It stays blocked on E6.

### 1.6 Worked examples

**(a) Example 1 of `pseudo-vs-gray.md`.** α : F ⇒ G : B → C (hd 1 in 𝒦(B, C)), and f : x → y an element arrow of B (hd 1 in 𝒦(⊤, B)). The naturality cell is the Gray cell of f ⊗ α (f first in execution order), from α_x ; Gf to Ff ; α_y.
- α unmarked: no rule applies; the cell is directed, and the reverse is not derivable (Theorem 1(2) of `pseudo-vs-gray.md` §3.6).
- α marked ps: (PS-fac) with j = 2 (α), i = 1 (f, d₁ = 1). The cell is inv, so its inverse α_f⁻ˡ is a term: pseudo naturality, one mark.
- f marked inv, α unmarked: (INV-fac). The lax naturality cell at an invertible arrow is invertible. This is the former [conj] of `pseudo-vs-gray.md` §3.5, now a sound rule (Lemma 2.1).

**(b) Composites of pseudo transformations.** α : F ⇒ G, α′ : G ⇒ H, both ps, in 𝒦(B, C).
- Vertical α ; α′: coh over Σ(D¹ ∨ D¹), a single hom; top generators α, α′ are ps; (OP-ps) gives ps.
- Identity on F: coherence case, inv by (COH-inv), so ps by (INV⇒PS).
- Whiskering α ▷ K (K : C → D after α): one generator α ⊗ K, d = (1, 0), α ps: (OP-ps) gives ps. Whiskering K ; α (K : A → B before α): generator K ⊗ α, α ps: ps.
- So **pseudo transformations are closed under all composition**, with marks only on the declared ones.

**(c) The one-sidedness of ps.** α : F ⇒ G : B → C and β : H ⇒ K : C → D, with α ps, β unmarked. The interchanger of α with β is the Gray cell of α ⊗ β (α first). (PS-fac) needs the *later* factor β to be ps. So it does **not** follow that this cell is invertible. This is correct semantically: take B = ⊤. Every transformation out of ⊤ is strong (D¹ ⊗ ⊤ has no mixed cells), and α ⊗ β is then β's naturality cell at the arrow α of C, which is not invertible for a general lax β. With β ps instead, the cell is invertible.

**(d) Adjunction.** η : 1 ⇒ RL, ε : LR ⇒ 1 marked ps; the triangle modifications marked inv (they are invertible in P too). By (INV⇒PS) the modifications are ps, and their boundaries are composites of η, ε, identities and whiskerings, which are ps by (b). So all structure cells are ps*: one extra mark per structure 2-cell compared with P, and nothing else.

**(e) A ring object.** R with + and ·, equation witnesses as 2-cells between maps R³ → R (hd 1 in 𝒦(R³, R)). Declare `(R : ★)^{grpd_1}`. Then by (OBJ-k) every equation witness, every naturality cell landing in a hom 𝒦(X, R), and every higher cell into R is invertible, with no per-witness marks. This answers `pseudo-vs-gray.md` §5.3's "C has only invertible 2-cells" question for the two-tier theory.

---

## 2. Soundness of the rules [proved]

The intended models are oriented (∞,ω)-categories 𝒦 (Gepner–Heine), with an L-interpretation as in `pseudo-vs-gray.md` §3.6, Theorem 2, plus a choice of invertibility data for each invertible cell (to interpret the destructors). Morphisms of models preserve the choices; this is the usual algebraic reading, and it is what makes destructors stable under substitution. The strict test model (strict ω-Cat with the Ara–Maltsiniotis Gray tensor, strict inverses) is covered by the same arguments, with "localisation" replaced by functoriality (noted at each step).

Interpretation of the judgments: `t inv` means ⟦t⟧ is invertible; `t ps` means that for every object X and every cell y of 𝒦(X, a) with hd(y) ≥ 1 (a the 0-source of t), the composite of y and ⟦t⟧ along the Gray composition, i.e. the image of y ⊗ ⟦t⟧ under 𝒦(X, a) ⊗ 𝒦(a, b) → 𝒦(X, b), is invertible; `C grpd_k` means every cell of hom-dimension ≥ k of every 𝒦(X, C) is invertible.

Write Eᵏ := Dᵏ[top⁻¹] for the walking invertible k-cell. In Cat_ω, Eᵏ ≃ Dᵏ⁻¹ by the collapse, and a k-cell e : Dᵏ → B is invertible iff it factors through Dᵏ → Eᵏ **[conj, G1 check; settled 2026-12-22 in the coinductively complete theory: Eᵏ ≃ Dᵏ⁻¹ by ORW Lemma 5.23, `marks-soundness.md` §2 F1]**: this is the expected meaning of invertibility, but the stated reason was inaccurate. Loubaton works with the *inductive* (∞,ω)-categories (Cat_ω = lim Cat_n, [2406.05425](https://arxiv.org/abs/2406.05425), introduction); Campion builds his Gray tensor on *flagged* (∞,∞)-categories and transfers it to localizations, among them Cat_ω and a *coinductive* variant ([2311.00205](https://arxiv.org/abs/2311.00205), remarks after Thm A). Which notion is intended, and that Eᵏ ≃ Dᵏ⁻¹ holds there, is `semantics-gaps.md` (S3)–(S4).

**Lemma 2.1 (invertible factor).** Let A, B be (∞,ω)-categories, y : Dᵐ → A any cell (m ≥ 0) and e : Dᵏ → B an invertible cell, k ≥ 1. Then the image of the top generator of Dᵐ ⊗ Dᵏ under y ⊗ e : Dᵐ ⊗ Dᵏ → A ⊗ B is invertible. Same with the factors swapped.

*Proof.* e factors through Eᵏ, so y ⊗ e factors through Dᵐ ⊗ Eᵏ. Since ⊗ preserves colimits in each variable and Eᵏ is a pushout of Dᵏ, Dᵐ ⊗ Eᵏ ≃ Dᵐ ⊗ Dᵏ⁻¹ through the map induced by the collapse. Dᵐ ⊗ Dᵏ⁻¹ has dimension m + k − 1, so the image of the (m + k)-dimensional top generator there is an identity, hence invertible. Equivalences reflect invertibility and functors preserve it. ∎

*Strict model.* If e has a strict inverse e′, then by strict functoriality of ⊗ in the second variable, y ⊗ (e ∗ e′) = y ⊗ id is an identity, and the whiskered composite of y ⊗ e and y ⊗ e′ equals it. So y ⊗ e is strictly invertible.

**Corollary (INV-fac, INV-obj).** For g = x₁ ⊗ … ⊗ xₙ with dᵢ ≥ 1 and xᵢ[γ] invertible, write the n-fold composite as a composite of binary ones, (x₁ ⊗ … ⊗ x_{i−1}) ⊗ xᵢ ⊗ (rest), using associativity of the Gray composition. Lemma 2.1 makes the image of block ⊗ xᵢ invertible (the block may have dimension 0), and then the image of that ⊗ (rest) invertible, by Lemma 2.1 again if the rest has positive dimension and because whiskering preserves invertibility otherwise. For INV-obj: a composite of equivalences (1-cells of 𝒦) is an equivalence, using only whiskering. ∎

**Lemma 2.2 (pseudo factor).** Let β be a cell of 𝒦(C, D) with hd(β) = r ≥ 1 that is ps\* in the semantic sense (its adjunct inverts every mixed cell, boundary faces included), and y a cell of 𝒦(X, C) with hd(y) = m ≥ 1. Then y ⊗ β is invertible in 𝒦(X, D).

*Proof* (in ωCat_lax; conventions of `conventions.md`: a map W → Fun^lax(X, Z) is the same as X ⊗ W → Z).
1. β corresponds to β♭ : C ⊗ Dʳ → D. Being ps\*, β♭ inverts all mixed cells of C ⊗ Dʳ, so by C1′ (`gray-vs-cartesian.md`, verified) it factors through c : C ⊗ Dʳ → C × Dʳ.
2. The cell y ⊗ β is the image of the top generator under Φ : Dᵐ ⊗ Dʳ → Fun^lax(X, C) ⊗ Fun^lax(C, D) → Fun^lax(X, D). Its adjunct X ⊗ Dᵐ ⊗ Dʳ → D is β♭ ∘ (y♭ ⊗ Dʳ) **[recall: this is how composition in the closed structure is defined]**, which by step 1 factors through C × Dʳ.
3. The resulting map X ⊗ (Dᵐ ⊗ Dʳ) → C × Dʳ has components X ⊗ Dᵐ ⊗ Dʳ → X ⊗ Dᵐ → C and X ⊗ Dᵐ ⊗ Dʳ → Dʳ, both induced by the projections Dᵐ ⊗ Dʳ → Dᵐ, Dʳ. Those projections factor through c : Dᵐ ⊗ Dʳ → Dᵐ × Dʳ, so the adjunct of Φ factors through X ⊗ c, and by naturality of the adjunction Φ factors through Dᵐ × Dʳ.
4. In Dᵐ × Dʳ the image of the (m + r)-dimensional top generator is a cell of dimension m + r > max(m, r), hence an identity. So its image under Φ is invertible. ∎

The argument uses C1′ and the definition of composition, nothing else; it is order-independent in the sense that it never uses which factor of Dᵐ ⊗ Dʳ comes first.

**Conjecture 2.2′ (top-only pseudo).** The same holds when β is only ps (its adjunct inverts the mixed cells c ⊗ top_r, not necessarily those on boundary faces). It would follow from the criterion "a cell σ of Fun^lax(X, D) is invertible iff its adjunct inverts the cells x ⊗ top for every cell x of X", equivalently "X ⊗ (Dⁿ → Eⁿ) is the localisation of X ⊗ Dⁿ at {x ⊗ top}". For X = D¹ and n = 1 this is Lemma S3 of the verified gray-vs-cartesian response; the general case is open. Not used by any rule as revised. *2026-12-14:* B17's marked case reduces to this criterion for X a globe (`limits-free-soundness.md` §10.8). The general question is posed in `conjectures/answered/lax-functor-invertibility-2026-12-14.md`.

**Theorem 2.2′ (2026-12-14; was Conjecture 2.2′).** Lemma 2.2 holds with β only ps. *Proof.* The criterion is now proved for every (∞,ω)-category X and every n, in both variables, with the full mapping-space statement (researcher, verified: `conjectures/answered/lax-functor-invertibility-2026-12-14.md`). The cell y ⊗ β is an (m + r)-cell of Fun^lax(X, D); its adjunct is X ⊗ D^{m+r} → X ⊗ Dᵐ ⊗ Dʳ → C ⊗ Dʳ → D (by y♭ ⊗ Dʳ, then β♭). An atom x ⊗ τ_{m+r} goes to (x ⊗ τ_m) ⊗ τ_r, then to c ⊗ τ_r with c = y♭(x ⊗ τ_m) of dimension dim x + m ≥ 1, which β♭ inverts because β is ps. By the criterion, y ⊗ β is invertible. ∎ Consequence: in the canonical model ωCat_lax, ps in the sense of the judgment (reading (A) below) is exactly "pseudo at the top". The rules (PS-fac), (OP-ps) and (PS-fac_V) now take ps premises: Proposition 2.4 (ledger S47, done).

**Corollary (PS-fac).** For g with xⱼ ps\*, dⱼ ≥ 1, and some i < j with dᵢ ≥ 1: the block x₁ ⊗ … ⊗ x_{j−1} has positive dimension, so (block) ⊗ xⱼ is invertible by Lemma 2.2, and then ⊗ (rest) stays invertible as in the previous corollary. ∎ (With ps in place of ps\*: Proposition 2.4.)

**Lemma 2.3 (composites, OP-inv and OP-ps).** In the model, the op-case coh over Γ at γ is interpreted as a lift of the total cell T of U(Γ), a pasting composite in the ω-category 𝒦(a₀, aₙ) of the images of the generators of U(Γ). A pasting composite whose top-dimensional constituents are invertible is invertible (invertible cells are closed under composition and whiskering: Benjamin–Markakis, Hoshino et al.; in (∞,ω) standard). This gives (OP-inv). For (OP-ps): y ⊗ T is a pasting composite of the cells y ⊗ g over the generators g of U(Γ), with top constituents y ⊗ g for top g. Each is invertible: if g[γ] is invertible, by Lemma 2.1 (first factor y); if some xⱼ is ps\* with dⱼ ≥ 1, by Lemma 2.2 applied to the block (y ⊗ x₁ ⊗ … ⊗ x_{j−1}), which has positive dimension because y does. ∎ (With ps in place of ps\*: Proposition 2.4.)

**Proposition 2.4 (ledger S47, 2026-12-14). (PS-fac) and (OP-ps) are sound with top-only ps premises; so is (PS-fac_V) over V + S (spec §3.6).** Throughout, `t ps` has the interpretation fixed at the start of this section: for every object X and every cell y of 𝒦(X, a) with hd(y) ≥ 1, the Gray composite y ⊗ ⟦t⟧ is invertible (call this reading (A)).

*Proof.*
1. *(PS-fac).* Let g = x₁ ⊗ … ⊗ xₙ with dⱼ ≥ 1, xⱼ[γ] ps, and some i < j with dᵢ ≥ 1. The block b := x₁ ⊗ … ⊗ x_{j−1}, i.e. the image of the top generator of D^{d₁} ⊗ … ⊗ D^{d_{j−1}} under the composition map, is a cell of 𝒦(a₀, a_{j−1}) of hom-dimension Σ_{h<j} dₕ ≥ dᵢ ≥ 1, composed before xⱼ. Reading (A) for xⱼ[γ], with X = a₀ and y = b, makes b ⊗ xⱼ invertible. Then (b ⊗ xⱼ) ⊗ (rest) is invertible exactly as in the corollary to Lemma 2.1 (Lemma 2.1 with the invertible factor first if the rest has positive dimension, whiskering otherwise). The identification of g[γ] with (b ⊗ xⱼ) ⊗ (rest) is associativity of Gray composition, as in that corollary.
2. *(OP-ps).* Lemma 2.3's argument, with one change: for a top g with some xⱼ ps and dⱼ ≥ 1, the cell y ⊗ g is invertible by step 1 applied to the block y ⊗ x₁ ⊗ … ⊗ x_{j−1}, which has positive hom-dimension because y does. So every top constituent of y ⊗ T is invertible, and y ⊗ T is.
3. *(PS-fac_V).* Over V + S, `t ps` means that the uniform Gray cell G(y, t) is invertible for every positive-dimensional y composed before t (`uniform-marks.md` §2.2). The rule's Gray cell is g[γ] = G(x₁[γ], x₂[γ]) with d₁ ≥ 1, so its conclusion is that definition at y = x₁[γ]. The boundary part of ps\* is never used.
4. *Strict model.* Steps 1–2 use only functoriality, associativity of the Gray composition and Lemma 2.1, all of which hold strictly. ∎

*What Theorem 2.2′ adds.* Under reading (A) the proof above does not use Theorem 2.2′: soundness of a rule that reads a ps premise is immediate from the meaning of ps. What Theorem 2.2′ settles is **adequacy** in the canonical model ωCat_lax, where 𝒦(X, Y) = Fun^lax(X, Y). There a cell β of Fun^lax(C, D) with hd(β) = r ≥ 1 is "pseudo at the top" (reading (B)) when its adjunct β♭ : C ⊗ Dʳ → D inverts c ⊗ τ_r for every cell c of C of dimension ≥ 1. Then (A) ⇔ (B):
- (B) ⇒ (A) is Theorem 2.2′.
- (A) ⇒ (B): take X = ⊤, so 𝒦(⊤, C) = C, and y = c. The composite c ⊗ β is the cell of Fun^lax(⊤, D) = D given by β♭ on the top atom of D^{dim c} ⊗ Dʳ, which is β♭(c ⊗ τ_r).

So a variable declared `ps` may be instantiated by any lax cell that is pseudo at the top, in the usual sense, and every rule that reads ps is sound for it. Before Theorem 2.2′, only (C1′, via Lemma 2.2) ps\* ⇒ (A) was known, which is why the 2026-11-18 revision used ps\* premises: it kept the marks adequate, not the rules sound.

*Consequences.*
- Standard 4: the rules are now stated with the more general premise. Every derivation under the old rules is a derivation under the new ones, because a factor of hom-dimension ≥ 1 that is ps\* is ps (by (PS\*)); the old premises imply the new ones.
- The new rules derive strictly more. Example: m : β ⇛ β′ a modification (hd 2) marked ps whose boundaries β, β′ are unmarked lax transformations; the whiskering f ◁ m (over ΣD⁰ ∨ ΣD²) is ps by the new (OP-ps) and not by the old one, and for an earlier positive factor α the Gray cell α ⊗ m is inv by the new (PS-fac) only.
- ps\* is still needed where the notion of P is meant: the pseudo hom [B, C]_ps\* (§4), (PS\*) itself, and the surface question Q3.2 (whether both marks are visible).
- Agda: `Gray/Marks.agda` encodes the new rules (`psFac`, `grayPs` read `jps`); `Gray/MarksPsRelax.agda` keeps the old rule as `judge*` and proves premise containment (`psFac*⇒psFac`, `grayInv*⇒grayInv`, `grayPs*⇒grayPs`) and that ps\* implies ps at hom-dimension ≥ 1 (`pss⇒ps`); `Gray/MarksPsRelaxExamples.agda` checks the whiskering half of the example above by evaluation on a derivable term (`wm-wf`), and the (PS-fac) half on the factor list of the top generator only (the 4-dimensional Gray cell α ⊗ m is not built as a term). Over V + S, `Uniform/MarksRepaired.agda`'s `psBin` reads `jps` (`old-rejects-ps-bin`, `new-accepts-ps-bin`, `psBin*⇒psBin`); three positive factors stay rejected with a ps middle input (`new-ps-222-top`). Substitution and fuel stability (`Gray/MarksSubst.agda`, `Gray/MarksFuel.agda`) re-check unchanged apart from the premise lemma. Not encoded: soundness itself (paper, above), and term-level containment of the whole old judgment in the new one (it needs the typing fact that γ sends a cell of positive hom-dimension to a term of type dimension ≥ 2; the rule-level lemmas are encoded).

**(COH-inv)**: the coherence-case coh is interpreted as an invertible cell by Theorem 2 of `pseudo-vs-gray.md` §3.6 (the cells (D) provides between parallel cells with equal strict image are invertible). **(INV⇒PS)** is Lemma 2.1. **(OBJ-k)**, revised. C grpd_k means C lies in Cat_{k−1} (all cells of dimension ≥ k invertible; subject to `semantics-gaps.md` (S3) on which ω). Campion's Gray tensor on Cat_n is the reflection τ_n of the one on Cat_ω, compatibly with ⊗ (Thm 3.14, Cor. 3.15; checked in `gray-vs-cartesian.md`, verification step 7), so for Z ∈ Cat_n and any W, Map(X ⊗ W, Z) ≃ Map(τ_n(X ⊗ τ_n W), Z). Take n = k − 1, Z = C and W = Dʳ with r ≥ k: τ_n Dʳ ≃ Dʳ⁻¹ via the collapse, so every r-cell D^r → Fun^lax(X, C) factors through the collapse Dʳ → Dʳ⁻¹ and is therefore an identity on its boundary, hence invertible. For k = 1 there is also a direct argument: every lax transformation into an ∞-groupoid inverts its mixed cells, so by C1″ Fun^lax(X, C) = Fun(X, C), which is a groupoid. ∎ (The earlier version of this paragraph relied on the unproved criterion of Conjecture 2.2′.)

**Substitution** preserves every judgment because marks are preserved by substitutions by definition and all side conditions are on the coh's own Γ.

**Non-collapse.** None of the rules makes an unmarked interchanger invertible: in the free model on an unmarked context, every derivation of `inv` ends in (COH-inv), a mark, or a rule whose premises include a mark; Theorem 1(2) of `pseudo-vs-gray.md` §3.6 shows the unmarked interchanger has no inverse. So two-tier L with markings is still strictly more general than P.

---

## 3. P ≈ L + marking (E5)

### 3.1 Semantic half [proved]

**Theorem 3.1.** The ∞-category of oriented (∞,ω)-categories whose composition maps invert all mixed cells is equivalent to the ∞-category of Cat_ω-enriched ∞-categories (with the cartesian product), via change of base along the comparison c : A ⊗ B → A × B.

*Proof.*
1. **n-ary localisation (revised: no stability of localisations under ⊗ is assumed).** For all A₁, …, Aₙ and Z, precomposition with cₙ : A₁ ⊗ … ⊗ Aₙ → A₁ × … × Aₙ is a monomorphism Map(ΠAᵢ, Z) ↪ Map(⊗Aᵢ, Z) whose image is the maps inverting all mixed cells (cells of the n-fold tensor with ≥ 2 positive-dimensional factors, along all globe maps). Induction on n, writing R_× := A₂ × … × Aₙ and R_⊗ := A₂ ⊗ … ⊗ Aₙ. By cartesian and Gray currying, Map(A₁ × R_×, Z) ≃ Map(R_×, Fun(A₁, Z)) and Map(A₁ ⊗ R_⊗, Z) ≃ Map(R_⊗, Fun^lax(A₁, Z)). The comparison factors as
   Map(R_×, Fun(A₁, Z)) ↪ Map(R_×, Fun^lax(A₁, Z)) ↪ Map(R_⊗, Fun^lax(A₁, Z)).
   The first map is a monomorphism because Fun → Fun^lax is an inclusion (Gepner–Heine Thm 4.1.9, cited in the verification of C1″). The second is a monomorphism by induction, with image the maps inverting the mixed cells of R_⊗. A map R_⊗ → Fun^lax(A₁, Z) of that kind lands in Fun(A₁, Z) iff every cell of R_⊗ goes to a strong cell, and by corrected C1″ that means its adjunct inverts the mixed cells x ⊗ w with x a positive cell of A₁ and w a positive cell of R_⊗. Together these are exactly the n-fold mixed cells. *(The earlier version of this step claimed that A₁ ⊗ (a localisation) is a localisation, which needs an unproved stability statement; see Conjecture 2.2′.)* Only this mapping-space form is used below.
2. **Sub-operad.** Let Cat^⊗ and Cat^× be the monoidal ∞-categories, viewed as ∞-operads with multimorphism spaces Map(A₁ ⊗ … ⊗ Aₙ, B) and Map(A₁ × … × Aₙ, B). The comparisons make the identity a lax monoidal functor Cat^× → Cat^⊗, i.e. a map of ∞-operads. On multimorphism spaces it is precomposition with cₙ, which by step 1 is a monomorphism onto the maps inverting mixed cells. A map of ∞-operads that is an equivalence on objects and a monomorphism on multimorphism spaces exhibits Cat^× as a sub-∞-operad of Cat^⊗.
3. **Algebras.** Enriched ∞-categories with object space S are algebras for the generalised ∞-operad Δ^op_S (Gepner–Haugseng, [1312.3178](https://arxiv.org/abs/1312.3178), Def. 2.4.5 and Remark 2.4.7, "categorical algebras") **[paper]**. Maps of generalised ∞-operads into a sub-∞-operad are the maps into the ambient one whose images of active morphisms lie in the sub-object (a monomorphism of ∞-categories is a subcategory inclusion). Every active morphism of Δ^op_S is sent to an n-ary composition, which is a composite of binary compositions and units, and those invert mixed cells by hypothesis; mixed cells of the n-fold tensor are sent by an iterated binary composite to images of mixed cells of binary tensors (or of their whiskerings), so n-ary compositions invert them too. ∎

**Remarks.**
- This is the precise form of `pseudo-vs-gray.md` §2.4's [conj] at the level of models: "L + every interchanger of every dimension invertible" has exactly the models of P. It needs the *recursive* condition only in the sense that "mixed cells" includes all dimensions; a condition on dimension-3 interchangers only would not do (the C1″ counterexample).
- *Strict analogue.* For strict Gray-enriched categories with strictly invertible interchangers the same statement is not literally true (strict A × B is a quotient, not a strict localisation, of A ⊗ B). Not needed: the strict model is only a test model for L.

### 3.2 Syntactic half [proved at argument level given SSC, 2026-12-15; independent review pending]

**Conjecture 3.2.** Let L⁺ be L with every variable of hom-dimension ≥ 1 implicitly marked ps (equivalently: (PS-fac) and (INV-fac) are replaced by "every mixed Gray cell is inv"). There is a translation tr from CaTT-terms over a context Γ to L⁺-terms over Γ such that (i) tr(t) has the translated type of t; (ii) tr commutes with substitution up to an invertible L⁺ cell; (iii) every L⁺-term over a CaTT context is connected by an invertible cell to the translation of a CaTT term.

*What is proved.*
- **Composites.** A CaTT operation-case coh over Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ has dimension 1 + max dim Θᵢ, while L's op-case over Γ has hd Σ dim Θᵢ. Define tr on such a coh as the **∂⁻-layering** (§6): in the hom 𝒦(a₀, aₙ), the vertical composite, at each dimension, of the whiskerings of the composites ⟨Θᵢ⟩, in the order given by ∂⁻T. Each whiskering is an L op-case over ΣΘᵢ ∨ (objects) substituted; the vertical composites are op-cases on a single hom. So tr(composite) is an L-term, and its strict image is the cartesian composite under the collapse U(Γ) → ×. (This is the standard layering of a horizontal composite in a Gray-category.)
- **The interchanger.** The CaTT coherence (α ▷ g) ; (f′ ◁ β) → (f ◁ β) ; (α ▷ g′) over ΣD¹ ∨ ΣD¹ translates to the inverse of the L op-case T (which goes the other way), available in L⁺ by (PS-fac).
- **Coherences with equal supports.** If both sides of a CaTT coherence translate to L-terms with the same support S ⊆ U(Γ), and S is the support of a single-hom pasting scheme after substitution, the L coherence case over that scheme gives the cell.

*Update (2026-11-21): the missing lemma is proved.* For every interval, dimension and parallel pair p, q of 𝔉(Γ) with equal image in the product, the strict presentation of the hom with its mixed atoms inverted has a strict cell p → q with a strict two-sided inverse. Its top occurrences are all mixed atoms or their inverses (`conjectures/answered/invertibility-in-directed-interchange-2026-11-21.md`, verified). What is left for Conjecture 3.2 is the term level. Earlier wording called it routine. **Correction (2026-11-23): it is not routine.** The strict cell v lives in the presentation with mixed atoms *strictly* inverted, and its faces may themselves contain those inverses. In L⁺ an inverse is a DES term t⁻ˡ, and t ; t⁻ˡ is joined to id only by the invertible cell λ_t, not equal to it. Since a `coh` side condition never sees a substituted t⁻ˡ, the face equations of v that hold strictly in the presentation become, at the term level, invertible cells that must themselves be built. **Plan [open]:** induction on dimension, with the statement 'every cell of the localized presentation is realized by an L⁺ term, up to invertible L⁺ cells, and any two parallel realizations are joined by an invertible L⁺ term'. The lemma (now proved) is the semantic input at each dimension. The lower-dimensional instances transport the faces. Mixed atoms are realized by op-case coherences over wedges of disks, and their inverses by DES. This is an ICaTT-style coherence statement for L⁺ (compare Benjamin–Markakis–Sarti). Owner MKL (E5); attempt in-house, outbox if it stalls.

*Update (2026-12-14, researcher answer verified, `archive/conjectures/answered/gray-catt-invertible-mixed-cells-2026-12-14.md`).* Three results now hold in L⁺. (1) **`inv` is the strict image**: a term of positive dimension is inv iff its image in ν(λΓ) is an identity (Theorem 6.3 there, extended to dimension 1 in the verification using (INV-obj)). With positivity of pasting complexes (an endomorphism cell of ν(λΓ) is an identity), every L⁺ term between parallel terms with equal strict images is automatically inv. So the missing lemma below is now a pure **inhabitation** statement: parallel L⁺ terms with equal strict images are joined by *some* L⁺ term. (2) For inverse-free terms with equal Gray images this follows from fullness of L (Theorem 1 of `lax-sc-completeness.md`); with at most one positive-dimensional summand that covers equal strict images too. (3) It holds in dimensions 0 and 1, destructors included. The prompt's added faithfulness clause (CaTT reachability ⟺ inv-reachability) was false, which the answer shows with f : x → y; items (i)–(iii) of Conjecture 3.2 are unaffected. Open: endpoints whose Gray images differ (mixed atoms must be crossed through their destructor inverses) and endpoints with destructors, in dimension ≥ 2. Follow-up: `archive/conjectures/answered/gray-catt-invertible-mixed-cells-r2-2026-12-14.md` (sent); in-house attempt continues (T2).

*Update (2026-12-14, second round verified, `archive/conjectures/answered/gray-catt-invertible-mixed-cells-r2-2026-12-14.md`).* (1) **The lemma holds in dimension ≤ 3**: over every pasting context, parallel L⁺ terms of dimension ≤ 3 with equal strict images are joined by an inv term, destructors allowed anywhere. The proof truncates each hom to a bicategory (terms of dimensions 1–3 modulo zigzags of inv 4-terms), identifies it with the 2-skeleton of the Gray hom with mixed hom-3 atoms collapsed, a pseudo Gray tensor of 2-categories locally equivalent to the product (Bourke–Gurski), and shows that the destructor data are a free extension preserving this. (2) **Two inverse-free summands, every dimension**: by a last-peak induction in Steiner tableaux. (3) Consequently the head-by-head translation tr (one chosen L⁺ term per CaTT head over its own pasting arity) preserves typing and commutes with substitution on the nose through dimension 4, and in every dimension once the lemma holds; that is item (i) of Conjecture 3.2 up to dimension 4. (4) Two cautions: a translation must act on contexts (the CaTT horizontal composite is not an L head, so some CaTT contexts are not L⁺ contexts), and the lemma is false off pasting contexts (in (x, a : 1_x → 1_x) a conjugated interchanger is a non-trivial braiding with identity strict image), so (ii)–(iii) must be argued through pasting-context heads, as this section does. Open: dimension ≥ 4 with destructors or ≥ 3 summands, and (ii)–(iii). Follow-up `archive/conjectures/answered/gray-catt-invertible-mixed-cells-r3-2026-12-14.md` (ready to send).

*Update (2026-12-14, third round verified, `archive/conjectures/answered/gray-catt-invertible-mixed-cells-r3-2026-12-14.md`).* The lemma holds **through dimension 4**, with destructors anywhere and any number of summands (Lack's interval for Gray-categories plus a shuffle presentation). Both forms of the equivalence hold through dimension 4 on finite globular contexts. The lemma in every dimension is **equivalent to contractibility of the globular operad P → T of L⁺ syntax**, and to essential surjectivity of a translation on pasting contexts. A backtranslation L⁺ → CaTT exists. Contractibility alone does not give the equivalence on arbitrary computads, because of the Eckmann–Hilton/permutation example. The method stops at dimension 5, so the follow-up `conjectures/answered/gray-catt-invertible-mixed-cells-r4-2026-12-14.md` asks only the general statements.

*Update (2026-12-14, fourth round verified, `conjectures/answered/gray-catt-invertible-mixed-cells-r4-2026-12-14.md`).* (1) **The lemma holds in every dimension for raw endpoints**: parallel inverse-free L terms over any pasting context with equal strict image are joined by an inv L⁺ term, with destructors only in ambient dimension ≥ 2. (2) With the verified CaTT relative-coherence theorem on strong Steiner contexts, every strict-image-preserving translation reflects and preserves invertible connectivity on every finite computad (Q2(b)), and the full equivalence L⁺ ≃ CaTT on all finite computads follows from Q1. (3) Q1 (destructors anywhere) is open, reduced to essential ω-surjectivity, with prescribed boundaries, of the native flat completion of raw L into L⁺ in each fixed hom; the first unproved case is G(λ_t, λ_t) in a loop hom. Follow-up: the density statement is asked in general form in `conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md` (sent 2026-12-14, with researchers).

*Update (2026-12-15, fifth round verified at argument level, `conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md`; independent review of §3 and the Batanin–White hypotheses passed 2026-12-15, see the answered file's "Independent review" section).* **The lemma holds in every dimension**: on every hom of every pasting context, the strict interpretation of L⁺ syntax is a globular trivial fibration, so parallel L⁺ terms with equal strict image are joined by an inv term (P → T is contractible) and every L⁺ term is reached from the native flat completion with prescribed records. With the fourth round (Q1 ⇒ full equivalence through any given translation), **Conjecture 3.2 holds**, given SSC. A second independent review (2026-12-15, thread "Review remaining mixed-cells r5 appendices") checked all remaining appendices line by line, no gap. The paragraph below records the state before this answer.

*What is missing.* The general coherence case: tr(t) and tr(u) can have different supports in U(Γ) (e.g. different layerings), and they must be connected through mixed generators and their inverses. The missing lemma is a relative version of the coherence case: **any two parallel L⁺-terms over Γ whose strict images agree after collapsing U(Γ) → Θ₁ × … × Θₙ are connected by an invertible L⁺-term.** In the strict model this is the statement that the Gray tensor with mixed cells inverted is (Steiner-)contractible relative to the product, which is C1 at the strict level for pasting diagrams. A syntactic proof would follow the plan of Benjamin–Markakis's invertibility of coherences, with the mixed generators as additional invertible "variables". Owner: this thread; it is listed as E5 in the ledger. *Update (2026-11-18):* `relative-coherence.md` proves RC(2) for CaTT (parallel 2-terms with equal strict image are connected) and reduces RC(n) for loop-free contexts to an open problem. The lemma needed here is the L⁺ analogue with "strict image" replaced by "image in the product"; for hom-dimension ≤ 2 it should follow from their Theorem A applied inside the single hom 𝒦(a₀, aₙ), after inverting the mixed generators (in L⁺ they are invertible, so the Gray molecule's cells can be replaced by cartesian ones). Not yet written out.

### 3.3 The generality ordering

- **Two-tier L ⊂ P** (in the sense "P = two-tier L + markings"): semantic half by Theorem 3.1; syntactic half is Conjecture 3.2, which **holds given SSC** (fifth round, §3.2 update of 2026-12-15; verified at argument level, independent review of the dependency appendices pending). So two-tier L ⊂ P holds in both halves, subject to that review.
- **Every P-model is a two-tier L-model**: proved (change of base along c, §3.1).
- **Uniform L ⊂ two-tier L**, and "every two-tier model is a uniform model": blocked on E6 (there is no uniform side condition yet to compare).
  *Update 2026-11-21 (SPEC, ledger S2):* no longer blocked. The uniform side condition computes in V + S (`design-decisions.md` §1.7); `spec/02-lax-core.md` §2.3 sketches the inclusion through the requirement-4 projection, and S2 tracks the proof.

---

## 4. Representables and lax homs over L (E8)

### 4.1 The hom rule over L [proposal]

`internal-hom.md` §5.4's rule carries over verbatim, with ΣΔ read in L (suspension maps L-terms to L-terms, `pseudo-vs-gray.md` §3.4):

```
(hom)    Γ ⊢ B : ★,  Γ ⊢ C : ★   ⇒   Γ ⊢ [B, C] : ★
(hom-⌜⌝) Γ ⊢ σ : ΣΔ → Γ with ends B, C   ⇒   Γ ⊢ ⌜σ⌝ : Δ ⊳ [B, C]
(hom-⌞⌟) Γ ⊢ φ : Δ ⊳ [B, C]             ⇒   Γ ⊢ ⌞φ⌟ : ΣΔ → Γ
with invertible cells ⌞⌜σ⌝⌟ → σ and φ → ⌜⌞φ⌟⌝ (no equations)
```

Under L the cells of [B, C] are **lax** transformations, modifications, and so on: the lax hom of `pseudo-vs-gray.md` §4.2–4.3, now as an object. The pseudo hom is its ps*-marked part:

```
[B, C]_ps*  :  cells φ of Δ ⊳ [B, C] such that ⌞φ⌟ sends every variable of hd ≥ 1 to a ps* term
```

By Theorem 3.1 and C1″ this is Fun(B, C) inside Fun^lax(B, C). It is not a full sub-hom (C1″ counterexample), so it is a *marking on cells*, not a new object former.

### 4.2 Shapes over L (R-A) [proposal]

R-A of `limits-representables.md` §5.2, restated over L: ⟦Θ⟧ for a pasting scheme Θ, with generic elements ιᵧ (one per cell y of Θ, hd(ιᵧ) = dim y in 𝒦(⊤, ⟦Θ⟧)), and a **restriction** operation:

```
for ψ : Δ ⊳ [⟦Θ⟧, C], the (Θ ⊗ Δ)-family  res(ψ) := { (y ⊗ x)[ιᵧ, ψ(x)] }_{y ∈ Θ, x ∈ Δ}
```

where (y ⊗ x)[ιᵧ, ψ(x)] is the Gray cell of §1.1 over ΣD^{dim y} ∨ ΣD^{dim x}: element y first, then the transformation-level cell ψ(x). Its boundary is, by construction, a composite of the cells of res(ψ) on the faces of y ⊗ x, so res(ψ) is a well-typed family **with the types it inherits from the L-terms**. Its strict image is the generator y ⊗ x of λΘ ⊗ λΔ by Theorem 1 of `pseudo-vs-gray.md` §3.6.

**Semantics [proved, given the literature].** In ωCat_lax, cells Δ ⊳ Fun^lax(⟦Θ⟧, C) correspond to maps ⟦Θ⟧ ⊗ ⟦Δ⟧ → C (Gray closedness, Campion Thm A; in the strict case AM §A.18, Hom(A ⊗ B, C) ≅ Hom(B, Hom_lax(A, C))) and ⟦Θ⟧ ⊗ ⟦Δ⟧ ≃ the free (∞,ω)-category on λΘ ⊗ λΔ (Campion Ex. 3.2, Cor. 3.5; `free-infinity-gray-of-pasting-diagrams.md`, (D)–(E)). Under this correspondence res is restriction to generators. (The factor order Θ ⊗ Δ in execution order is the lax convention fixed in `pseudo-vs-gray.md` §3.1 and `conventions.md` §4. *Correction (G2 check):* an earlier version of this sentence wrote ⟦Δ⟧ ⊗ ⟦Θ⟧ here, contradicting the order of res(ψ) above; note that the lax hom of `internal-hom.md` §5.1, with Δ ⊗ Θ, is a different object, AM's Hom_oplax, see `conventions.md` §3.2.)

### 4.3 Where G1 goes [finding]

`pseudo-vs-gray.md` §4.2 says that under L "Gray contexts become derived notation, and G1 disappears". Splitting the universal property in two:

- **Elimination (using a lax cell): no Gray context needed. [proved by construction above]** Every Gray-shaped component of a native lax cell is an L-term, and their boundaries match because they are defined as the boundaries of those terms.
- **Introduction (building a lax cell from components): a Gray-shaped context is needed.** The universal property of ⟦Θ⟧ must say that every (Θ ⊗ Δ)-family in C is res(ψ) for some ψ, up to invertible cells. Its input is a family of *variables* indexed by the generators of Θ ⊗ Δ, typed by composites of lower ones along Gray molecules. Writing that context requires choosing, for every generator, source and target terms whose own types match **syntactically**. That is exactly G1.

So L moves G1 but does not remove it. Two things improve:
1. In L the needed boundary terms always exist (they are the L-terms of res in the generic case, with the generic cells replaced by variables), so the question is only whether the choices can be made *consistently*: Conjecture CT below.
2. Only the introduction rule needs it. All derived constructions that start from existing lax cells (composition, whiskering, naturality, the limit rules' comparison cells) are unaffected.

**Conjecture CT (canonical Gray terms)**, posed self-contained in `archive/conjectures/canonical-gray-terms.md`: for pasting diagrams Θ and Δ there is an assignment of a term to every cell of the free strict Gray tensor ν(λΘ ⊗ λΔ) (more generally of ν(U(Γ))) that (a) sends generators to variables, (b) is built only from composition operations over globular pasting diagrams, and (c) gives the canonical term of a cell the type "canonical term of its source → canonical term of its target" **syntactically**. CT implies that the family context Fam(Θ ⊗ Δ) is a well-formed CaTT context, which is G1 for both P and L. A weaker form suffices for L: (c′) the two sides may differ by a single-hom CaTT coherence. (c′) is implied by the coherence case of L on one hom if the mismatched terms have equal support in a pasting scheme; it is open in general because Gray molecules are not globular pasting diagrams.

**Worked cases of CT (2026-11-18).** Squares are typed by binary composites `e ∗ e′` of their two boundary edges (the only option for a 2-edge path).
- **D² ⊗ D¹ satisfies CT strictly.** For t : u ⇒ v (a 2-cell of D², u, v : x → y) and i : 0 → 1, the generator t ⊗ i has ∂⁻(t ⊗ i) = layer (u ⊗ i) then layer (t ⊗ 0) whiskered on the right by y ⊗ i, and ∂⁺(t ⊗ i) = layer (t ⊗ 1) whiskered on the left by x ⊗ i, then layer (v ⊗ i). With whiskering cohs typed `f ∗ h ⇒ g ∗ h` (same binary composite), every layer's source and target is literally the binary composite of the path, so the layers compose, and both sides have type (x⊗i ∗ u⊗1) → (v⊗0 ∗ y⊗i). ✓
- **D¹ ⊗ D¹ ⊗ D¹ fails CT for layered terms [proved].** The source hexagon of the cube cell a ⊗ b ⊗ c has a unique layering, three squares in the order (b⊗c whiskered on the right), (a⊗c whiskered on the left), (a⊗b whiskered on the right), passing through the 3-edge path p = b(000→010) c(010→011) a(011→111). The first layer's target must contain, as a subterm, a term denoting the 2-edge path b c (its square's target variable is in the op-case target support, so it occurs in the type's target). Every subterm of the second layer's source denotes a cell built only from the b-edge alone, from terms for the paths c a or a c, or from the square a ⊗ c, because those are the images of its substitution; and by the linearity of CaTT terms (Var(t) ⊆ Supp⟦t⟧, `pseudo-vs-gray.md` §3.6 Thm 1(3)) none of them denotes b c. So no choice of whiskering terms makes the two layers composable: the 3-path is necessarily bracketed differently on the two sides.
- **CT′ holds for D¹ ⊗ D¹ ⊗ D¹, and for every generator of dimension ≤ 3 [proved].** Fix left-nested binary composites as the canonical terms for paths. Conjugate each whiskered layer with the associators (coherence-case cohs over the chain pasting scheme, substituted with the edges) that move its source and target to the canonical bracketing. The conjugated layers compose, and both hexagons get type T(cba) → T(abc) with canonical terms on both ends, so the cube variable's type is well formed. The same works for any generator whose boundary is a 2-molecule, since all the mismatches are bracketings of one path.
- **CT′ for generators of dimension 4** needs an invertible cell between any two terms for the same 2-molecule; that is RC(2), proved in `relative-coherence.md` (Theorem A; G(2)), which also gives "every Gray generator of dimension ≤ 4 has a CaTT type". For higher dimensions CT′ reduces to RC(n − 2) for loop-free contexts, open there.

- **CT for I ⊗ Dⁿ and Dⁿ ⊗ I in every dimension [proved, researcher response verified 2026-11-19]** by suspension closure CT(I ⊗ P) ⇒ CT(I ⊗ ΣP) (`conjectures/answered/canonical-gray-terms-2026-11-19.md`). **Machine-checked for n ≤ 4 (2026-11-19):** `tools/ct_suspension.py` builds Fam(I ⊗ Dⁿ) and the terms T′ by the construction (whiskerings R_r, L_r with recursively chosen types, the substitution σ of (7)–(9), T′ = (ΣT)[σ] on the diagonal hom, identity cohs elsewhere). The certified checker (`src/CaTTExp/Generated/GrayIntervalDisc.agda`) accepts every context (9, 15, 21, 27 variables) and confirms T′(c) : T′(∂⁻c) → T′(∂⁺c) literally for all 536 cells of dimension ≤ n + 2, identity towers included, with each generator sent to its own variable. A negative control (one boundary swapped) is rejected. Property (b), the strict interpretation, is by construction and was checked on chains in the verification, not by this script.
- **CT for D² ⊗ D² by transfer from the cube [machine-checked, 2026-11-19; first pair beyond I ⊗ P].** This is route (iv) of `conjectures/answered/canonical-gray-terms-r4-2026-11-19.md` for P = Q = I. The strict functor Φ : I ⊗ I ⊗ I → (D² ⊗ D²)((0,0),(1,1)) of `answered/canonical-gray-terms-r3-2026-11-19.md` is realised as a CaTT substitution σ : Γ′ → Σ Fam(I ⊗ I ⊗ I) (`tools/ct_transfer_d2d2.py`).
  - Γ′ has the 16 endpoint generators of D² ⊗ D², with variable boundaries.
  - σ sends:
    - the cube's endpoint vertices to binary composites;
    - its endpoint edges to the whiskerings R₂, L₂ of A⊗w and w⊗B;
    - each of the two **endpoint panels** e⊗v⊗e, whose strict image is an identity, to the **exchange coherence over D² ∨₀ D²** between the two transferred edge orders. This is a coherence-case coh whose type is literally the σ-substituted panel type, so the endpoint-panel comparison asked for in (c) of route (iv) is just the CaTT exchange.
  - The 9 mixed generators Sp⊗Sq are declared with σ-substituted suspended cube types.
  - The certified checker (`Generated/GrayDiscDiscTransfer.agda`, about 2.5 min) accepts Γ′ (25 variables), both panel coherences at exactly the required types, and all 49 non-identity cube cells transferred as T′ = (ΣT)[σ]. A negative control (one panel with its boundary reversed) is rejected.
  - With the face-compatible section of Φ for P = Q = D¹ (`tools/gray/gray_globe_comparison.py 2 2`, Python-checked, not certified) and identity cohs on identities, T′(c) := (ΣT(s c))[σ] satisfies (a)–(c) on the diagonal hom. All other homs are globular. So **CT(D² ⊗ D²) holds**; the only uncertified input is the section.

*Superseded (2026-11-20).* The statement that followed here ("strict CT is false from dimension 3; CT′ holds through dimension 4") is out of date. The D¹ ⊗ D¹ ⊗ D¹ failure is a failure of *layered* terms only. **Strict CT holds for every finite family of globular pasting diagrams**, with terms compatible with identities, closed faces and every parenthesization (`conjectures/answered/canonical-gray-terms-r8-2026-11-20.md`, Response 13, verified). The terms come from a fixed search over raw derivations, justified by strong-Steiner relative coherence. There is no size bound or structural recursion yet, which `conjectures/answered/relative-coherence-all-dimensions-r10-2026-11-21.md` Question 1 asks for (functoriality and recognition were answered in canonical-gray-terms r9). So G1 is resolved for L: Gray-shaped family contexts exist for every pair and every family.

### 4.4 Lax homs of arbitrary domain

[B, C] for arbitrary B is the (hom) rule, so lax homs of arbitrary domain are native under L. What still needs a new rule is currying, which needs the Gray tensor of objects (D7, unchanged).

---

## 5. Cost of supports (E9)

**The conjecture as stated is false for explicit supports.** Take Γₙ = ΣD¹ ∨ … ∨ ΣD¹ (n factors). U(Γₙ) = (D¹)^⊗n, the oriented n-cube, with 3ⁿ cells. The op-case coh T over Γₙ is a term of size O(n) (one coh, a substitution of 2n + 1 + n terms) whose support is all 3ⁿ cells. The chains in its table also blow up: the k-dimensional source of the oriented n-cube has C(n, k) cells of dimension k **[checked for k = 0, 1, n − 1, n; the general count is the standard one for orientals/cubes, recall]**, so the table of T has total size Σ_k C(n, k) ≈ 2ⁿ. Any decision procedure that materialises supports or full chain tables is exponential in the horizontal width n.

**Update 2026-12-14 (E9′ largely answered; researcher, verified: `conjectures/answered/gray-side-condition-shared-cost-2026-12-14.md`).** Substitution acts on tables by a chain map, so every row of every image of a shared term has a polynomial-size ordered set-multilinear circuit (O(s⁴) gates). The Var clause and the operation clause are deterministic polynomial; the whole side condition is deterministic polynomial for a bounded number of positive-dimensional factors or bounded endpoint dimension; in general it is in coRP, the only remaining test being T_t − T_u ≡ 0 for the top chains of the coherence endpoints. Deterministic polynomial time for that test is open and is asked in general in `conjectures/answered/gray-side-condition-shared-cost-r2-2026-12-14.md`. This bypasses the box-union route below: no cover check is needed.

**Update 2026-12-14 (second round; researcher, verified: `conjectures/answered/gray-side-condition-shared-cost-r2-2026-12-14.md`).** The strict collapse to Π νKᵢ is deterministic polynomial. The remaining coherence-equality test reduces, in both directions at the arithmetic level, to slice equality for unambiguous grammars with unary lengths, whose deterministic complexity is open in the literature (Makarov, arXiv 2212.03861; Kimelfeld–Martens–Niewerth, ICDT 2025). Parallel top chains form an antichain, so no reduction by common positive padding exists. Every 0/1 ordered set-multilinear polynomial is realized as the top row of a valid parallel cell at table level, but whether that realization lands in *accepted term DAGs* (which would make SC exactly as hard as the grammar problem) is open. Asked once more, as the single closing statement, in `conjectures/answered/gray-side-condition-shared-cost-r3-2026-12-14.md` (ready to send). Checker consequence: the exact deterministic check stays symbolic; random evaluation is a sound pre-filter whose rejections carry a verifiable witness.

**What can still be polynomial.** Two observations:
1. Equality of cells of ν(K) is equality of top chains plus equality of sources and targets (definition of the table). The type of a term already carries its source and target as terms, so a checker can compare *top chains* at each level and recurse into the type, with memoisation over shared subterms.
2. Top chains of the cells that occur are small in the examples: the top chain of ∂⁻T is n generators; of T, one.

**Restated question (E9′) [conj].** Is the L side condition decidable in time polynomial in the DAG size (with sharing) of the term and its type? The recursion of observation 1 visits the iterated sources of the type, and those have top chains of size up to C(n, n/2). So the procedure is polynomial if and only if terms of polynomial DAG size cannot have types whose iterated sources have exponentially large top chains, which needs a lower bound on the size of terms denoting the k-source of the n-cube. Open; the natural experiment (time the checker on Γₙ for n = 1…8) is passed to the L-core Agda thread.

---

**Measurement (L-core thread, 2026-11-18, PR #41).** The explicit closed-support check on ΣD¹ ∨ … ∨ ΣD¹ (↓∂⁻T of size 3ⁿ − 2ⁿ, ↓T of size 3ⁿ) took 0.34 s, 0.27 s, 0.32 s, 0.70 s, 5.3 s, 58 s for n = 1…6. For n = 7 it was still running after 11 minutes. From n = 4 on, each step costs about 9×, i.e. roughly (3ⁿ)², because the explicit supports have size 3ⁿ and the set operations are quadratic. This confirms in practice that explicit supports are exponential. It says nothing yet about E9′, which needs a representation that never materialises ↓T.

**Candidate for E9′.** For a wedge, ∂^±U and U are unions of at most n *boxes* (products of down-closed sets, one per factor; Leibniz formula). If the supports of terms can be kept as short unions of boxes, closed under substitution, and compared factorwise, the check is polynomial. The risk: deciding whether a union of boxes equals a given box is coNP-hard in general (it is DNF tautology when every factor is a 2-element chain). So the question becomes whether the unions that arise from valid terms stay structured, for example as layerings. Open; owned here.

## 6. Surface defaults (E10), settled by counts

*Reopened 2026-11-21 (ledger S6):* Anthony asked that surface and ergonomic choices be left open for him. The counts and arguments below stand as the comparison; the "Decision" paragraphs are proposals, and the options are presented without a choice in `spec/03-invertibility-markings.md` Q3.1 and `spec/02-lax-core.md` Q2.2.

The questions were `pseudo-vs-gray.md` §8 Q2–Q3: marking defaults for objects and transformations, and the default layering of horizontal composites. Per project standard 3, these are settled by a worked comparison.

### 6.1 Marking defaults

Three candidate policies:
- **(M0) kernel only.** No defaults; the user writes every mark the rules need.
- **(M1) declaration marks + derivation.** Marks are written only on declared variables (`pseudo`, `inv`, `grpd_k`); everything else is derived by §1.2.
- **(M2) pseudo by default.** Every declared 2-cell is ps* unless written `lax`.

Counts on the worked examples (number of annotations the user writes):

| Example | P | M0 | M1 | M2 |
|---|---|---|---|---|
| Lax transformation and naturality (`pseudo-vs-gray.md` Ex. 1) | ~5 steps | 0 | 0 | 1 (`lax`) |
| Pseudo transformation and naturality | 0 | ps on α, plus inv on each naturality cell used | 1 (ps on α) | 0 |
| Composite of 3 pseudo transformations | 0 | 3 + one per composite | 3 | 0 |
| Adjunction (η, ε, two triangle modifications) | 2 (inv on modifications) | ≥ 6 | 4 (ps on η, ε; inv on modifications) | 2 |
| Monad (η, μ, three coherence modifications) | 3 | ≥ 8 | 5 | 3 |
| Ring object R (+, ·, ~8 equation witnesses) | 8 (inv) | 8+ | 1 (`grpd_1` on R) | 1 |
| Lax colimit / Grothendieck construction | heavy (lax homs) | 0 | 0 | one `lax` per transformation |

Reading:
- M0 is dominated by M1 everywhere; M1's derivation is what §1's rules exist for.
- M1 vs M2: M2 saves one mark per pseudo structure cell and costs one per lax cell. Standard 4 (most general by default) picks the default that does not silently strengthen hypotheses: under M2, forgetting `lax` silently proves a weaker theorem (one about pseudo transformations only); under M1, forgetting `pseudo` makes the proof fail to check, which is visible.
- **Decision: M1.** The kernel has no defaults (it is the most general system); the surface writes marks only at declarations, and a missing mark shows up as a type error, not as a silently weaker statement. M2 can be offered as a per-file pragma later, since it is purely an elaboration of M1.

### 6.2 Default layering

For a composite of two cells across objects, the two layerings are ∂⁻ and ∂⁺ of the Gray generator (`pseudo-vs-gray.md` §3.4). For f (element arrow, first) and α (transformation, later): ∂⁻(f ⊗ α) = α_x ; Gf and ∂⁺(f ⊗ α) = Ff ; α_y.

**Decision: the default horizontal composite is the ∂⁻-layering.** Reason, checked on the examples: the op-case interchanger always goes ∂⁻ → ∂⁺, so from the default every other layering is reachable by a derivable cell, while from the ∂⁺ default nothing is reachable without a ps mark. In Example 1 the default is α_x ; Gf and the naturality cell goes from it, matching the Bénabou/JFS lax convention fixed in §3.1 there. With ps marks, the inverse makes the choice irrelevant, as in P.

---

## 7. E6: an attempt on the uniform construction

*Problem: `archive/conjectures/strict-lax-interchange-at-every-level.md`, corrected (boundary-adjusted) reading. The prompt, answered 2026-11-18, is `archive/conjectures/answered/directed-interchange-every-level-2026-11-18.md`; this section's Observation 7.1 is its (K5), and the case below is its Q2.*

**Observation 7.1 (no single-complex presentation) [proved].** Let K be any augmented directed complex with basis containing 2-cells α : f ⇒ f′ and β : g ⇒ g′ with f, f′ : x → y and g, g′ : y → z. In ν(K), the cells (α ▷ g) ; (f′ ◁ β) and (f ◁ β) ; (α ▷ g′) have the same table: top chain α + β, 1-chains f + g and f′ + g′, 0-chains x and z. So they are equal, and interchange along 0-cells is strict in ν(K).

So a structure with directed interchange along 0-cells can never be ν of a complex; two-tier L escapes this by applying ν **hom-wise** (to U(Γ) = Θ₁ ⊗ … ⊗ Θₙ, where the expanded basis α ⊗ g vs α ⊗ g′ separates the two layerings; this is the researcher's §3 point). The same argument one level up shows that the homs of a uniform free structure cannot be ν of complexes either: within the hom, composition along hom-0-cells would again interchange strictly. Hence:

**Consequence.** A uniform free structure F(Γ) with a Steiner-like description must be a *tower*: objects; for each pair of objects a hom presented again as objects and homs; and so on, with ν used only at the bottom of each branch, if at all. For Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ the hom over [aᵢ, aⱼ] should be a "Gray tensor" F(Θᵢ₊₁) ⊠ … ⊠ F(Θⱼ) of such towers, with generators the tuples of generators of the F(Θ)'s (the recursive guess), and the hom of a tensor of towers is again a tensor of towers.

**Where it stalls.** The hom of A ⊠ B between two objects is not the tensor of homs of A and B: in the Gray tensor of 2-categories the hom between (a, b) and (a′, b′) is generated by paths alternating A- and B-steps. So ⊠ of towers must be defined by a recursion that builds those path homs, and each path hom is itself a "Gray tensor of sequences of homs". This is the same recursion that defines Gray tensors of Gray-categories, where Crans and Bourke–Gurski found that no monoidal biclosed structure exists. The difference here is that only *free towers on pasting diagrams* are needed, and closure under substitution (requirement 5) only for those, so the obstruction does not apply directly, but no definition is in hand.

**A testable first case.** Suspensions of the two-tier case (e.g. Σ(ΣD¹ ∨ ΣD¹)) give nothing new. The first genuinely uniform case is two 3-cells A, B side by side along a 0-cell, Γ = ΣD² ∨ ΣD², where the hom U = D² ⊗ D² (two-tier) contains pairs of hom-cells side by side along hom-0-cells (e.g. the whiskered faces of the 4-dimensional generator), whose interchange uniform L must direct. Computing the extra generators this forces in dimension 5, and checking them against the boundary-adjusted comparison (4) of the researcher response, is the concrete next step. It is a finite computation and is listed under E6 in the ledger.

**The first case, worked through dimension 4 (𝒦-dimension; 2026-11-18).** Γ = ΣD² ∨ ΣD²: in the hom 𝒦(x, z), write Θ₁ = (f, f′; α, α′ : f → f′; A : α ⇒ α′) and Θ₂ = (g, g′; β, β′; B), all dimensions in the hom.
- Two-tier generators: those of λΘ₁ ⊗ λΘ₂: 4 of hom-dim 0, 8 of hom-dim 1, 8 of hom-dim 2, 4 of hom-dim 3 (A⊗β, A⊗β′, α⊗B, α′⊗B), 1 of hom-dim 4 (A⊗B). With the Steiner signs: ∂⁻(A⊗B) = α⊗B + A⊗β, ∂⁺(A⊗B) = α′⊗B + A⊗β′, ∂⁻(α⊗B) = f⊗B + α⊗β′, ∂⁺(α⊗B) = f′⊗B + α⊗β, ∂⁻(A⊗β) = α⊗β + A⊗g, ∂⁺(A⊗β) = α′⊗β + A⊗g′.
- **Extra generators uniform L forces.** Inside the hom, two cells of hom-dimension ≥ 2 that are composable along a hom-0-cell must get a directed interchanger (k = 1, l = 2 in 𝒦-dimensions). Listing hom-0 ranges: A⊗g : f⊗g → f′⊗g, A⊗g′ : f⊗g′ → f′⊗g′, f⊗B : f⊗g → f⊗g′, f′⊗B : f′⊗g → f′⊗g′, and all other cells of hom-dim ≥ 2 span the whole range f⊗g → f′⊗g′. So the composable pairs are exactly (A⊗g, f′⊗B) and (f⊗B, A⊗g′), and uniform L adds **exactly two generators of hom-dimension 3 (𝒦-dimension 4)**:
  ```
  χ₁ : (A⊗g ▷ f′⊗β) ∗₁ (α′⊗g ◁ f′⊗B)  ⇛  (α⊗g ◁ f′⊗B) ∗₁ (A⊗g ▷ f′⊗β′)        (or the reverse)
  χ₂ : the same for (f⊗B, A⊗g′)
  ```
  Pairs with a hom-1 factor are whiskerings and need nothing. No other new cells are forced up to hom-dimension 3.
- **Where they sit relative to A⊗B.** The hom-2 boundaries are ∂₂⁻(A⊗B) = {f⊗B, α⊗β′, A⊗g}, uniquely layered as f⊗B ▷ α⊗g′, then α⊗β′, then A⊗g ▷ f′⊗β′; and ∂₂⁺(A⊗B) = {A⊗g′, α′⊗β, f′⊗B}, layered as f⊗β ◁ A⊗g′, then α′⊗β, then α′⊗g ◁ f′⊗B. The last layer of ∂₂⁻ is the second half of χ₁'s target, and the last layer of ∂₂⁺ is the second half of χ₁'s source. So χ₁ and χ₂ do not occur inside the boundary of A⊗B; whether a hom-dimension-4 comparison between A⊗B and composites through χ₁, χ₂ is forced is exactly the choice of boundary-adjusted coherences that the problem leaves open (Q2 of the outbox prompt). Up to hom-dimension 3 the answer is: the 25 Steiner generators plus χ₁, χ₂, and requirement 2 holds for them in the expanded basis (χ₁'s two sides have different supports: {A⊗g ▷ f′⊗β, α′⊗g ◁ f′⊗B} vs {α⊗g ◁ f′⊗B, A⊗g ▷ f′⊗β′}).

**(K8), round 2 (researcher, verified; `archive/conjectures/answered/directed-interchange-every-level-round2-2026-11-18.md`).** The 3-skeleton above cannot be extended to A⊗B by adding generators of hom-dimension 4 alone. In the notation there, the six composite hom-2-cells P₀₀ ⇒ Q₁₁ are S, V₀, V₁, T, U₀, U₁. Requirement 4 forces A⊗B to be a 4-cell between the route S —t̄₀→ V₀ —χ̄₁→ V₁ —r̄₀→ T and a route that uses r̄₁ : S ⇛ U₁ and t̄₁ : U₀ ⇛ T. With χ₂ in the Gray orientation, χ̄₂ goes U₀ ⇛ U₁, so the second route would have to traverse χ̄₂ backwards. (K7)'s count (two interchangers) stands; "nothing else in dimension 3" fails.

**Candidate repair by factor-order orientation: refuted by substitution [proved].** The proposal was to orient every inner interchanger by the factor order of the enclosing tensor ("Θ₂-cell first ⇛ Θ₁-cell first"), keeping χ₁ and reversing χ₂, so that S —r̄₁→ U₁ —χ̄₂→ U₀ —t̄₁→ T becomes a route. It fails requirement 5. F(Σ(D² ∨ D²)) has in its hom the interchanger of its left 2-cell A′ and right 2-cell B′, oriented "B′ first ⇛ A′ first" (its hom is F(ΣD¹ ∨ ΣD¹), with the Gray orientation). The substitution A′ ↦ f₀ ⊗ B, B′ ↦ A ⊗ g₁ (hom-0-cells to f₀⊗g₀, f₀⊗g₁, f₁⊗g₁; hom-1-cells to the matching k and h edges) respects boundaries and sends that interchanger to a 3-cell "A ⊗ g₁ first ⇛ f₀ ⊗ B first", which is χ₂ in its (K7) orientation. Likewise A′ ↦ A ⊗ g₀, B′ ↦ f₁ ⊗ B forces χ₁. So inner interchangers are oriented by position (right cell first ⇛ left cell first), exactly as at the outer level, and reversing χ₂ would mean having both directions, which breaks requirement 3. The three-factor and nested tests are moot. Consequence: (K8) stands, and the repair must add dimension-3 data (a 3-generator such as h : S ⇛ U₀, which then needs a rule for how the requirement-4 quotient treats it, or a 2-equation such as U₀ = U₁). This is now (K9) in the round-3 prompt `archive/conjectures/answered/directed-interchange-every-level-r3-2026-11-18.md`, whose Q1 asks for that repair. The alternating-variance question (iii) is answered negatively in the sense that no orientation choice is available.

**Round 3 resolved; a source/sink reading of the repair [observation, checked on ΣD² ∨ ΣD² only].** The round-3 response (verified, `archive/conjectures/answered/directed-interchange-every-level-r3-2026-11-18.md`) repairs (K8) with h : S ⇛ U₀, the equation r̄₁ = h ; χ̄₂ and a 4-generator W : t̄₀ ; χ̄₁ ; r̄₀ ⇛ h ; t̄₁; the mirror k : U₁ ⇛ T with t̄₁ = χ̄₂ ; k also works. In the cube coordinates of that verification, the six hom-2 paths are the words in A, B, C (S = BCA, V₀ = CBA, V₁ = CAB, T = ACB, U₀ = ABC, U₁ = BAC) and the six faces are the adjacent transpositions, i.e. the hexagon of the permutohedron on three letters. The tensor faces orient their pairs consistently (r: CA → AC, t: BC → CB at both of their edges), but by (K9) the interchanger pair (A, B) is oriented by position and flips when C crosses: AB → BA before C (χ₂) and BA → AB after C (χ₁). A consistently oriented hexagon has one source and one sink, so it is the boundary of a single 4-cell (a "diamond"). This one has two sources (S, U₀) and two sinks (U₁, T), which is exactly (K8). The h-type repair joins the two sources, the k-type repair joins the two sinks, and the two are exchanged by reversing the hom-3 direction. Candidate uniform rule: *in every 2-face of the event-word graph of a cube interval, each pair whose orientation is position-dependent produces a factorization cell joining the two sources (h-type) or the two sinks (k-type), with the equation that eliminates the tensor face it bypasses; the 4-generator then fills the resulting diamond.* For more than three letters the permutohedron also has square 2-faces (disjoint transpositions), which carry their own higher interchangers, so the test cases of the round-4 prompt (`archive/conjectures/answered/directed-interchange-every-level-r4-2026-11-18.md`; round 5 is answered in `archive/conjectures/answered/directed-interchange-every-level-r5-2026-11-18.md`, round 6 is answered in `archive/conjectures/answered/directed-interchange-every-level-r6-2026-11-18.md`, round 7 is `archive/conjectures/answered/directed-interchange-every-level-r7-2026-11-18.md`) are where the rule can fail. This formulation was added to that prompt's Q1.

**Status.** E6 stays open (in progress here, and out to the researcher). E7 stays blocked on it. §1.5 is the adjacent marking design, ready for when the construction exists.

---

## 8. Open items from this note

| Item | Status | Owner |
|---|---|---|
| Conjecture 3.2 (syntactic P ≈ L⁺), via the relative coherence lemma | lemma **proved** 2026-11-21 (`conjectures/answered/invertibility-in-directed-interchange-2026-11-21.md`, Gray-to-strict part); the remaining step is realizing the strict cell by an L⁺ term | MKL (E5) |
| Conjecture CT (canonical Gray terms), the L form of G1 | **proved** for all finite families (r8 Response 13, 2026-11-20); functoriality up to comparison and a padded recognizer (r9, verified 2026-11-20); coherent functoriality, an exact strict-class criterion, a superpolynomial raw-size lower bound with polynomial tableau forms, and computable comparisons (r10, verified 2026-11-20, `conjectures/answered/canonical-gray-terms-r10-2026-11-20.md`); open refinements (elementary comparison bounds, shared canonical forms, decidable strict classes) in `archive/conjectures/retired/canonical-gray-terms-r11.md` (retired unsent), explicit size-bounded section in `conjectures/answered/relative-coherence-all-dimensions-r10-2026-11-21.md` Q1 | this thread (E8) |
| E9′ (polynomial side-condition check with sharing) | open; experiment handed to LCORE | this thread + LCORE |
| §1.4: rec admissible | open, low priority | this thread |
| E6 first uniform case (ΣD² ∨ ΣD², dimension 5) | in progress | this thread |
| Agda: encode inv/ps judgments, the propagation rules, and the Example 1.6 checks | done (`Gray/Marks*.agda`, ledger E4); DES destructors on the binder kernel (`Gray/DesSide`, `Gray/MarksB`, `Gray/MarksBExamples`, 2026-11-23); MarkRen/MarkSub proved (`Gray/MarksBKernel`, `Gray/MarksBDes`); presupposition and substitution for Gray + DES over any base signature (`Gray/DesPresupL`) | MARK (former) |
