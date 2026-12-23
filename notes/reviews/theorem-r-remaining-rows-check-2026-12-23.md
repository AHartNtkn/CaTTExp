# Check of the Theorem R cases still unread, and whether canonicity needs Theorem R

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. Read in `theorem-r-proof.md`:
- §4.1, the planar complex of Δ (PR 3107), and the lemma on last structures (PR 3089);
- §4.8, P8′ for D, Cell, (img) and (cells) (PR 3115);
- §5.0, H4′(b) for nested expressions, which S.7 also lists as unread;
- §4.12 (b), (prod) at general n.

Argument level.*

## Verdict

| Case | Verdict |
|---|---|
| §4.12 (b), (prod) at general n | **already read**: `reviews/theorem-r-4-12-check-2026-12-23.md` (PR 3251, this thread), holds with W-1, W-2. The tables were stale |
| §4.1, the lemma on last structures | **holds**, with H-2 (accessibility) |
| §4.1, the planar complex of Δ | **holds**, with H-3 (cite (tensor)) |
| §4.8, P8′ for D, Cell, (img), (cells) | **holds**, with H-4 (Core in its last-groupoid form) |
| §5.0, H4′(b), nested expressions | **holds for what is used. The statement is too strong** (H-1): nested last expressions with a source that varies in J are not pointwise at vertices. What Lemma 4.6′ and the (nat) packages use is weaker and true |
| Canonicity, §0.3 against §6.3 | **§0.3 is right for today's rules.** Theorem R in its relative form in Gl^J is an input. §6.3's "goes" is about the kernel without terms over a variable structure, and today's (nat) has such terms. §6.3 is corrected in place |

## H-1: H4′(b) for nested last expressions

§5.0 claims that every covariant expression is pointwise in 𝒱^{(J)}, meaning that ev_j preserves it. For a nested last Δ′ the proof uses Lan_j and that the sources of Δ′ "commute with Lan_j even when they have constant factors". The sheet's grammar also allows sources with **varying** factors. A last entry has one linear source, and its other sources are objects over Γ, which vary with j in a diagram model. The residual K\X is the case ∀(W; e : (K, W ▸ X)), and the sheet lists it as a ∀Δ′.

For K varying, (Lan_j(K_j ⊗ N))_k = J(j, k) · (K_j ⊗ N), which is not K_k ⊗ (J(j, k) · N). So K\X is not pointwise. §4.1's own example says the same: its value at j is an end over j/J.

**What is used is weaker, and holds for every covariant expression:**
- *Lemma 4.6′* and Corollary 5.0 work at points of Γ **constant along Λ**. There only p* along the Λ-factor is needed, and p* preserves every former (Lemma 1.3).
- *Lemma S* needs restriction to end faces and projections. These preserve nested last expressions by §4.1's lemma, whose extension by ∅ works with any object sources, since K ⊗ ∅ = ∅.
- §4.12 already says this for residuals ("H4′(b) does not hold literally").

*Repair:* state H4′(b) as "preserved by end-face restrictions and projections, and pointwise along Λ at points constant along Λ". Drop the claim of pointwise at every vertex for nested last expressions with varying object sources. No package changes. `contraction-nat-metatheory.md` §2 uses only that T is a functor on strong morphisms in 𝒱^J, which holds.

## H-2: the lemma on last structures (§4.1)

- *Existence.* "𝒱^J is presentable, and linear sources preserve colimits" gives cocompleteness of the structures. Presentability of the category of structures also needs the targets to be accessible functors. They are, by the accessibility lemma of `kernel-soundness.md` S.4 (read twice). Cite it, as canonicity §10.6 does for Gl.
- *Sources N ×_P X.* If N → P varies in J, pullback along it is still pointwise, and it preserves colimits at each vertex. ✓
- *End faces.* U is a cosieve in the Λ-directions (Lemma 1.2). So the left Kan extension is M on U and ∅ off U, linear sources vanish there, and T at u depends on u/J ⊂ U. The adjunction lifts, and restriction preserves the last structure. ✓
- *Projections.* The structure on colim M is the composite stated, and the adjunction colim ⊣ p* lifts by the usual argument for structures with colimit-preserving sources. ✓

## H-3: the planar complex of Δ (§4.1)

At a planar tree, P_Δ's homs are Gray tensors of the free shapes ⟦Θ_v⟧ in the gaps of w(T). By (tensor), now a rule (PR 3488, row read in PR 3509), each is the free object on the Steiner polygraph of a pasting context. So E_A → R_A is the globular construction, carried out in a hom of P_Δ, and it is a trivial cofibration for the same reason. The contraction with the identification makes the filler space contractible and not a torsor. Write in the citation of (tensor). Before PR 3488 this step rested on Campion's theorem directly, which gives the same thing.

## H-4: P8′ (§4.8)

- *D and ℕ* are constant first structures. ✓
- *Cell(X) = Core([D, X]).* [D, X] = ∀(q : W → ℕ, e : D ×_ℕ W → X) has the sources W and N ×_P W with N = D and P = ℕ, both constant. So pullback is postcomposition, and [D, X] is pointwise. ✓
- *Core* is today the last groupoid over Y, not ∀().(e : |W| → Y). In 𝒱^J the groupoids are the pointwise ones, since Inv is pointwise. The coreflection is postcomposition, so Core is pointwise. Update the bullet's form. S.6′ already records this.
- *(cells), (img), (full):* Inv is pointwise, and strong natural maps that are invertible at each vertex are invertible. ✓

## Canonicity and Theorem R

`canonicity-new-kernel-assembled.md` §0.3 lists "Theorem R, relative form in Gl^J" as an input, and §6.3 says that it "goes". §6 is the comparison for a kernel in which every rule is about closed data and a substitution, with no term over a variable structure. Today's sheet has (nat) by contraction, whose conclusion p⟨h⟩ is a term over Γ, Δ^σ, the generic morphism. Its canonicity row (`contraction-nat-metatheory.md` §4, read in `reviews/contraction-nat-metatheory-check-2026-12-23.md`) needs the ends of C to be natural in Gl along strong morphisms, which is the relative Theorem R in Gl. The (effective) row in Gl^J uses it as well. **So §0.3 is right, and §6.3 is corrected in place** with a note that its "goes" applies only to the kernel of §6.

## What else is unread in the metatheory of today's sheet

After these, and apart from S117:
- **the (cells) soundness row has one reader** (`reviews/cells-rule-soundness-2026-12-23.md`, this thread). A second reading is still asked for;
- the self-duality clause "the image of (effective) is a derived term" is read in `reviews/descent-single-rule-soundness-check-2026-12-23.md` §5. The coverage table was stale and is updated here;
- Q0′ in D (`kernel-soundness.md` §61.3 item 4) is argued, and S.4 lists it;
- lifting an invertible θ given by inverse data, in (higher), owned by "Encode BREP β on cells and telescopes";
- H-1 to H-4 are write-ins for `theorem-r-proof.md`, owned by "Review the conservativity reduction proof".
