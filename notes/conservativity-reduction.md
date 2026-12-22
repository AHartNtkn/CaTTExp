# Conservativity of the semistrict surface for 𝒦, reduced to one coherence statement

*Thread "Settle what the surface may identify" (SID), 2026-12-22. Ledger S66(c). Status: **sketch, unchecked**. Builds on `r222-full-kernel.md` §§3.5, 4.2, 4.3, 4.8, 4.9 and on the spec after PRs 1650, 1731 and 1763 (η, naturality in W and the (cone) cells for Φ ≠ X_i are derived; the Fib data are half-adjoint; DESC's datum over v is one boundary identification).*

> **Checked 2026-12-22 (`reviews/conservativity-reduction-check-2026-12-22.md`): (GC) and Proposition L are false as stated, so Theorem R says nothing as it stands. Conservativity is not refuted.**
> - *(GC)* fails over (X, C, f : X → C, α : 1_f → 1_f): the self-braiding ℓ of α (`r222-full-kernel.md` §4.6) and the identity are parallel in 𝒞(u, u) and are not joined. With an `inv` α, the unary composite of α and the identity already do.
> - *Proposition L* fails for the word α ; α. Its steps 1–2 fail for (α ▹ 1_f) ; (1_f ◃ β) ≈ α ; β, even for cylinders that come from ≈-steps.
> - *Theorem R* needs only a chosen contractible family 𝒮 ⊆ 𝒞 closed under the constructions used, (GC\*) of the check's §4. For the labels L* this is condition 3 of `r222-full-kernel.md` §4.5 on pure terms, which is open.
> - *§2's list* lacks contexts whose boundary terms contain heads, bodies, computed shapes, and changes of the model argument σ.
> - *U1 and U2* hold for homwise strong Steiner Θ, by ELid (§5 of the check). This replaces the corollary of §3.

## 1. The theorem

Write T for CaTT_G with marks, (DES) and the kernel's formers 𝒦, and T_≈ for T with conversion along ≈ (A, U, D₀ and clause (ii), coh between S-equal words ≈ 1, closed under all formers, bodies and context parameters).

**Statement (GC).** For every finite context Θ whose boundary terms are pure, and every pair of ≈-related pure expressions u ≈ u′ over Θ, let 𝒞(u, u′) be the globular set of *structured comparison cylinders* from u to u′. Its 0-cells are generated, under composition, inverses by coherence inverses and whiskering, by:
- (r) the rewrite cylinders of single A, U and D₀ steps at a position;
- (ii) the cylinders of clause (ii) steps;
- (a) the cylinder actions of coherences, and of heads, on structured cylinders of their arguments and types.
Its (k+1)-cells are generated in the same way between parallel k-cells.

*Correction (2026-12-22, same day, before the check reported).* The first version let 𝒞 contain **all** `inv` cylinders built from coherences. That (GC) is false. The braiding loop ℓ of the prompts' item 5 is such a cell from A ; B to itself, and it is not joined to the identity (the Hopf element). The proof of Theorem R only ever compares cylinders that the translation builds, and those are structured. So the restriction costs nothing.

(GC) says that 𝒞(u, u′) is non-empty and contractible: any two parallel cells are joined by a cell of the next dimension, in every dimension.

Non-emptiness is the head-free case (R222, item 1 of the prompts), which gives the comparison cylinders. The content of (GC) is contractibility.

**Theorem R (conditional, sketch).** If (GC) holds, then T_≈ is conservative over T for 𝒦, in every finite context and degree.

*Proof outline.* By induction on T_≈-derivations, translate each judgment into a T-judgment together with comparison cylinders from each raw expression of the derivation to its translation, as R222 does in the head-free case. The cases are:
- *Pure steps.* These are R222.
- *Congruence inside a head or binder.* Apply the former's coherent action (C1)–(C5) to the cylinders of the arguments:
  - DES and FULL/SUB: actions by lifts;
  - BREP at changes of θ or of the body: §3.5;
  - BREP at changes of Θ: §4.8;
  - BREP at changes of Δ: at Φ = X_i, translation of models and INIT-J2 (§4.9 K1); for other Φ, the derived (cone_Φ);
  - DESC at changes of γ and Γ: §4.9.
- *Lifts and other chosen cells.* These are unique up to derivable cells, by r6 (b). So two choices are joined, in every dimension.
- *Conversion.* A term t : A with A ≈ B is transported along a comparison cylinder from A's translation to B's.

The induction needs one thing beyond existence. When one raw expression is translated along two routes, the two comparison cylinders must be joined, and so must their joins, and so on. Every such pair reduces, through the actions' (C4)/(C5) and the uniqueness of lifts, to a pair of parallel cells of some 𝒞(u, u′) over a context with pure boundaries. That is (GC). ∎ (sketch)

## 2. Where (GC) is used

| | Place | Context Θ in which (GC) is needed |
|---|---|---|
| U1 | §4.8, choice of the weak identity σ : Θ ⇝ Θ′ (two derivations of Θ ≈ Θ′) | BREP's diagram context Θ′ |
| U2 | §4.9, change of Γ, choice of σ : Γ ⇝ Γ′ | DESC's index context Γ′ |
| U3 | Conversion: a raw type reached along two chains of ≈ steps | the ambient context of the judgment |
| U4 | Congruence: two cylinders on the same arguments, compared by an action's (C4) | the ambient context |
| U5 | Bound contexts Δ: the cylinders on Δ's boundary terms in a change of Δ | Δ, with its sorts treated as variables |

The label route of `r222-full-kernel.md` §4.5 would need the same thing as its condition 3 (§4.6, candidate L*). The proof-relevant route above needs only (GC).

## 3. Attack: the word case is a substitution instance of the pasting case

**Proposition L (linearisation; sketch).** (GC) holds for 𝒞(w, w′) whenever w is a **linearisable word** over any finite Θ, and w′ is obtained from w by A, U and D₀ steps. A word is built from variables, identities, composition and whiskering. It is *linearisable* if it is σ_w(w̄) for a word w̄ over a pasting context Δ_w that is **already well typed over Δ_w**, with each occurrence of a variable of w a distinct variable of Δ_w.

*Proof.*
1. *Shape.* By hypothesis w = σ_w(w̄) with w̄ well typed over the pasting context Δ_w. *Not every word is linearisable (correction, same day).* The typing of a word over Θ can rest on a coincidence of boundary terms that the linear shape does not have. Example: over X, C, f : X → C, α : 1_f → 1_f, the word A ; B with A = α ∗₁ 1_f and B = 1_f ∗₁ α is composable only because both boundaries are the term 1_f ; 1_f. In a linear shape the two copies of α have distinct boundary variables k₁ and k₂, and k₁ ∗₁ 1_f is not the term 1_f ∗₁ k₂. This is exactly the braiding context of item 5, and a scalar in Rice's sense.
2. *Steps are positional.* An A, U or D₀ step matches explicit composites, identities and whiskerings, never the identity of a variable. So each step from w is σ_w applied to the same step from w̄, and a rewrite path from w is σ_w applied to a rewrite path from w̄, with **the same σ_w for every path starting at w**. D₀ duplicates the 1-cell f, but the result is still a term over Δ_w. U deletes only explicit identities, so no variable of Δ_w is lost.
3. *Joins over Δ_w.* Every cell of every 𝒞(w̄, w̄′) is a term over the pasting context Δ_w. Its image in 𝔉(Δ_w) is an identity, since A, U and D₀ hold strictly in 𝔉, and it uses every variable of Δ_w. So two parallel cells c₁, c₂ of 𝒞(w̄, w̄′) satisfy the variable-form condition of the coherence rule, and coh_{Δ_w, c₁ → c₂} joins them. It is `inv`, since its value in 𝔉 with inverses adjoined is an identity. The same holds in every dimension. The type-changing steps give cylinders rather than cells, and their cells over Δ_w are again terms with identity image over Δ_w, so the argument is unchanged.
4. *Substitute.* Apply σ_w. ∎

So (GC) fails, if at all, only at non-linearisable words or off words. The non-linearisable words are those whose composability uses coincident boundary terms, typically identities, so scalars (cells between identities). Two kinds of step leave words:
- **(W1) Clause (ii) steps**, coh_{Δ, w → w′}[τ] ≈ 1. The coherence's argument τ is arbitrary.
- **(W2) Congruence through a coherence with non-word arguments**, coh_{Q,B}[τ] ≈ coh_{Q,B′}[τ′]. The pieces τ(q) are pure terms over Θ whose shared boundaries are terms, not variables. Gluing their shapes Δ_{τ(q)} along those boundaries is not a gluing of contexts, so step 1 has no analogue, and the composite need not be an instance of anything over a pasting context. This is where Rice's scalar example lives (thesis arXiv:2502.17068 §4.5.2): pruning α ∗₀ 1_x ⇝ (α) changes the type, and padding by unitors gives a second normaliser.

**Corollary (restricted shapes).** U1 and U2 hold whenever the boundary terms of Θ, Θ′ (resp. Γ, Γ′) are linearisable words, and Θ ≈ Θ′ by A, U and D₀ steps on those words. That covers every diagram and index context written with composites whose composability does not use identities as boundaries. In particular it covers every context without scalars, which is the common case. (DESC's step 1 already restricts its index contexts' coherences to chosen terms on Q ⊗ D¹.) In particular, the weak identity of §4.8 is then unique up to contractible choice, and §4.8's remaining open point is settled for such Θ.

## 4. What is left

- **Non-linearisable words**, that is scalars. This is the genuine general-context case, and the one Rice leaves open.
- **(W1)** Clause (ii) with arbitrary τ: coh_{Δ, w → w′}[τ] and 1 are joined after substitution, at the generic τ over Δ (a pasting context, by Proposition L). Then naturality of that join along comparison cylinders for τ is needed. I expect this to reduce to the naturality of coherences along `inv` cylinders over pasting contexts, as in Lemma F (`mark-schemes.md` §9.6) and Benjamin–Markakis–Offord–Sarti–Vicary (arXiv:2501.11620). Not written out.
- **(W2)** Congruence through coherences with non-word arguments over a non-pasting Θ. This is the genuine general-context question, and r6 Q1/Q2 asks it of the researchers. A possible in-house route is to restrict the surface's ≈ to rewriting *inside words only*, plus congruence through heads, with no congruence through non-word coherences. Proposition L then covers every use, at the cost of ≈ identifying fewer types. Comparing what that loses is the next step.

*Owner:* SID. An independent check is wanted for §1, the list in §2, and Proposition L.
