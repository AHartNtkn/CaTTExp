# Reading of the maths of `conjectures/outbox/directed-universe.md`

*2026-12-27. Thread "Check kernel derivations and decidability", at the coordinator's request. It reads the prompt at commit a91c4f5f9 against `spec/kernel-summary.md` §§1–10 and `directed-classifier.md`. The citations, the questions and whether the prompt stands alone are read in `directed-universe-prompt-reading-2026-12-23.md`. The prompt has since been answered (`conjectures/outbox/directed-universe-answer.md` and the files beside it), which this reading does not judge. So the write-ins below are for a next version of the prompt. This reading covers O1–O4, Theorem C with Appendix A and §4.3, §2 against the sheet, and T1–T12 in the model.*

## Verdict

**The maths holds.** Every claim checked here is true as the prompt means it. Three need their statement narrowed (U-1, U-3, U-9). Two consequences are stronger than the prompt says (U-6, U-7), and the prompt should state them, because they change what a researcher is asked to do. The other points are corrections of wording or missing rules on the description of 𝕋. None is open in-house once it is written in.

## 1. O1: codes against (nat)

**The derivation is valid against §6 of the sheet.**
- (X : ⋆) is a signature: it has one carrier and no entries.
- A morphism h : A → B of its structures is a map.
- C := (⌜A⌝ ≡ ⌜B⌝) is a type of cells between multimaps of type ( ▸ U). It has no sources, and its target U is an object over Γ, which the grammar counts as covariant (F ::= K | …). The sheet puts no condition on the ends ("the ends of C are any terms"), so the end ⌜B⌝ may mention τ.
- From p := refl at 1_A, (nat) gives ⌜A⌝ ≡ ⌜B⌝ for every h. At ∅ → ⊤ this gives El ⌜∅⌝ ≃ El ⌜⊤⌝, by transport in El.

The family version holds as well. Fib(X) is a signature in the sense of (nat): each of its entries α, o, ℓ, c, j has covariant places. A map ∅ → ⊤ over X = ⊤ preserves lifts. The claim about the directed type is also right: at C := (⌜Fun(A, ∅)⌝ → ⌜Fun(B, ∅)⌝), the map ∅ → ⊤ gives an arrow ⌜⊤⌝ → ⌜∅⌝ in U, and so a functor ⊤ → ∅.

**U-1. The scope of "possibly under a hypothesis that does not determine the code" is too wide.** The argument needs two things:
- the code ⌜B⌝ has to be formed in the context of (nat), so the hypothesis on X has to consist of *entries of the signature*, carried by τ;
- some morphism between inequivalent objects has to exist.

Hypotheses of that kind are a point of X, or X : ⋆^{≤0}, which both ∅ → ⊤ and ⊤ → 2 satisfy. A hypothesis that is a proposition in which X is not covariant, such as "X is merely El a for some a", is not a signature: it contains maps X → El a. So (nat) does not reach it. Moreover, under (dua) the object of pairs (a, El a ≃ X) over Core(U) is a proposition, so a code rule under that hypothesis is *derivable*: the code is the first projection. It is then the first way out ("small by data"), in another form.

*Suggested text:* "…possibly under a hypothesis on X that can be stated by entries of a signature, such as a point of X or that X is a set." Then add one sentence after the two ways out: a smallness hypothesis that is a proposition, not covariant in X, escapes O1, and with univalence it is equivalent to the first way out.

The first way out is itself a signature of the sheet. It is (X, a : ⊤ → U, maps both ways between X and the fibre El a with inverse data). The fibre is the last structure ∀(w : W → El, r : w ; π ≡ ! ; a), whose terms mention the entry a, which the grammar allows. A morphism has h_a : a ≡ a′, and its map on X is then an equivalence, as the prompt says.

**U-2. Say in §2 that (nat) does not apply at a type A ≡ B of objects.** §2 says "t ≡ u is also a type for two objects t, u", and (nat) speaks of "a type of multimaps, or of cells between multimaps". An object is not a multimap, so the sheet excludes C := (A ≡ B). If it did not, refl would give A ≡ B along every map, with no universe at all. O1 is exactly this excluded case, reached through codes. One sentence in §2, such as "C is never a type of cells between objects", makes O1 transparent.

A second sentence would help the reader see why (nat) is sound and where a code breaks it: "For every former of 𝕋, (nat) can be proved by recursion on terms. A code former is one for which the step of that recursion fails."

## 2. O2, O3, O4

**O2 holds.** With squares as morphisms, ⊤ → ⊤ is terminal: every map to ⊤ preserves cocartesian arrows. With cartesian squares, El → U is terminal. Cartesianness is the invertibility of a comparison map, and a morphism of structures has only cells of type ≡ at its entries, so a morphism cannot say it.

**U-3. Narrow O2's first sentence.** Fib(X) with both E and X as carriers is not a *last* signature of §2. The source T E = E ×_X [⟦D¹⟧, X] of α is neither a carrier nor an extension X.N with N fixed, since X is a carrier too. So "the last family" is a statement about the category of families, not an instance of the rule. Say "the terminal family for squares is ⊤ → ⊤. In any case the family signature is not last in the sense of §2".

**O3 holds.** Inside an object, interchange of whiskerings is invertible. For lax α and β it is β's naturality cell at α. *Optional:* the example of O4 shows it. Take α : 0 ⇒ 1 : ⊤ → I, and β the lax transformation between the two edge inclusions I → I ⊗ I given by the generating square. The interchanger is then the generating 2-cell, which is not invertible.

**O4 holds.** Hom_{I⊗I}((0,i), (1,i)) is a point for i = 0, 1, so the components are forced. The naturality square would be an invertible cell between the two sides of the generating square, and Hom_{I⊗I}((0,0), (1,1)) is the walking arrow. **U-4.** "a functor on the (∞,1)-category under U" should read "a functor on the (∞,1)-category underlying U".

## 3. Theorem C, Appendix A, §4.3

**Theorem C and Appendix A agree with `directed-classifier.md`**, which is read (its review is `reviews/directed-classifier-check-2026-12-23.md`):
- the stages are the lax pushout with the 2-cells at lifts inverted;
- the families are glued by descent at → and at ≡;
- T_{n+1} is defined by composition;
- the e_n are inverted in the colimit;
- Hom_B(j k, –) is computed by encode–decode against the free family on j k;
- the classifying map comes from Cl, by (E′).

The list of uses in the appendix matches §5 of that note. "A map F → K" is enough: over a groupoid every map is a family, since lifts of equivalences are equivalences, and those are cocartesian.

**The (dua) claim holds,** provided El → U is a family. That is part of having a universe, and §4.3 should say it. *Proof:*
1. Apply Theorem C to K := Core(U) and F := ι*El. This gives B with El_B.
2. Theorem C at the base U classifies El → U by a map φ : U → B with φ*El_B ≃ El, since every fibre of El is some F_a.
3. φ is fully faithful. Its composite with Hom_B(φa, φb) ≃ Fun(El a, El b) is the transport map, which (dua) inverts.
4. φ is essentially surjective. Every object of B is merely some j(a), and j(a) ≡ φ(a) because their fibres are equivalent and B is univalent.
5. So φ is an equivalence, by (E′).

**U-6. (dua) gives T1 in full, and §4.3 should say so.**
- Theorem C at the base X ⊗ I gives the maps X ⊗ I → U, as families over X ⊗ I with small fibres.
- By descent at →, those are arbitrary maps over X. So lax transformations correspond to arbitrary maps of families, and the same at X × I gives pseudo transformations and maps that preserve lifts.
- The cells of higher dimension follow in the same way, over X ⊗ Dᵏ.

So with (dua), and with descent, T1 and T2 are theorems of 𝕋, on paper. The direction also checks: for a map h over X, the canonical comparison is h_x ; f¹_! → f⁰_! ; h_y, which is α_x ; G f → F f ; α_y of §1.1. A researcher should be told this, so that T1 is a test only of proposals that do not contain (dua). F.1 asks the converse: whether descent follows from a universe. That remains a fair question, since this argument uses descent.

**U-7. Γ_U and (dua) with closure are equivalent hypotheses, and the fourth "do not know" bullet can say so.**
- (⇒) From an instance of Γ_U, B satisfies (dua), by Theorem C, §2 "homs between any two objects". B is closed under the operations listed, by the closure corollary of `directed-classifier.md` §3, with m and s transported along j.
- (⇐) Conversely, U with (dua) and closure gives an instance with K := Core(U) and F := El. Its classifier B is then U, by the proof above.

So the comparison is not between two strengths. It is between two forms of rules: a context with non-computing m and s, against an object with an invertibility rule. The bullet should ask that question: canonicity, and the form of rules.

**The new §4.3 text holds.** B is a term in K and F, so later variables may mention it. P is the core of a last structure over K × B, which can be built. The T8 argument is right: ℕ → K comes by recursion from a and k ↦ m(k, k), and F pulled back gives T₀ ≃ F_a and T_{n+1} ≃ Fun(T_n, T_n). Γ_U is a context, so its consistency with 𝕋 needs nothing. In the ℶ_ω model of §4.1(6) it simply has no closed instance, which is the point of the first unknown.

## 4. §2 against the sheet, rule by rule

The description matches the sheet in judgments, no definitional equality, coherence with contraction, (eqv), signatures and the first/last condition, morphisms, (nat) with its condition, (nat-β), products, families, descent, full images and (fill). Points to add:

- **U-8a. (coh-β) is missing.** The prompt lists "coherence with contraction" and stops there. (coh-β) is the cell that says a term given by contraction has its given value at the identity. It is one of the eleven assumptions. A rule El ⌜A⌝ ≡ A would have the same form, so the researcher should see it.
- **U-8b. Descent is assumed on both sides:** for the cylinders A ⊗ I and I ⊗ A, and the same for the extended carrier. Whether one side follows from the other is not known. T1's two directions of lax transformation depend on it, and so does F.1's cylinder.
- **U-8c. Universal properties hold with other inputs beside the structure:** the cylinder rule for a ⟦D¹⟧ input, and the residuals for lists of inputs. T5 and T7 use them with parameters. One sentence under "First and last structures" is enough.
- **U-8d.** "A lax pullback of a carrier along a fixed map": on the sheet it is N ↓ X or X ↓ N, for a fixed n : N → P and an earlier entry x : X → P. That is what the text says. "In either order" could be added.
- **U-12. Say which model 𝕋 is sound in.** §1.1 asks the researcher to choose. The proofs on paper use the inductive version for soundness and canonicity, and the coinductive one only for the coinductive objects (streams). Saying so helps the researcher, and C.1 and C.4 then have a definite base.

## 5. T1–T12 in the model, variances included

- **T1.** True, and its direction agrees with §1.1 and with descent at A ⊗ I, as computed under U-6.
- **U-10.** §1.1's "So a 1-cell α … has α_x ; G f → F f ; α_y" depends on how the 2-cell of I ⊗ I is oriented. Write it as the convention that fixes ⊗ ("we orient ⊗ so that…"), because sources differ. The opposite convention exchanges lax and oplax throughout, and nothing else changes.
- **T2, T3.** True: an (n,n)-category of n-categories is an (n+1)-category, the propositions form a poset, and groupoids classify left fibrations, where lax and pseudo agree.
- **T4.** True with op on 1-cells only: precomposition with a 2-cell keeps its direction. Yoneda is for pseudo transformations, in the homs of Fun.
- **T5, T6.** True as stated, with "the right class" of colimits weighted.
- **T7: U-9.**
  - "The lax limit of the two maps A ↦ A × A and A ↦ A" is the *inserter* (lax equaliser): the last structure ∀(a : W → U₀, r : a ; F → a ; G). The lax limit of the diagram • ⇉ • is a different object.
  - Once the objects are categories (n ≥ 1), an arrow of such a last structure is a map I → U with a cell between maps I → U, so by §1.1 it is a *lax* square. "Their homs are the homomorphisms" should say lax or pseudo. Pseudo ones need the datum that r is pseudo.
  - For sets there is no difference, and the example's formula m_A ; f = (f × f) ; m_B is right.
- **T8.** True. The non-derivability claim of §4.1(6) is the ℶ_ω argument, which is sound as an outline: Fun raises the bound by one ℶ, and nothing in 𝕋 iterates into ⋆.
- **T9.** True: the Cauchy-real construction, with 0 ≠ 1, holds in classical sets.
- **T10, T11, T12.** True.

## 6. Not mathematics, for the author

- **U-11.** The closing paragraph "What gave me pause" was added on main after the draft (commit a91c4f5f9). It speaks of "our kernel" and "the draft", which a researcher will not have. The new main question ("pseudo or lax", A.1, E) already asks what it asks. It should be removed, or rewritten in the researcher's terms. `directed-universe-prompt-reading-2026-12-23.md` §0 says the same. It was added by Anthony, so the author thread should not drop it silently: it can say in its report that the main question now carries it.

## Open items

None new. U-1 to U-12 are write-ins for a next version of the prompt, by its author, "Design a universe of ω-categories". This thread checks the final text when they are in. U-6 and U-7 also bear on the answers, which take (dua) and closure as inputs. Whoever reads the answers can use them.
