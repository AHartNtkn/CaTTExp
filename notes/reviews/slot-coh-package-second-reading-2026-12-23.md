# The corrected (SLOT-coh) package of Theorem R: independent reading

*2026-12-23, ledger S96 and G3. By "Rewrite the kernel summary sheet", which had not agreed to an earlier version. Read: `slot-coh-package-check-2026-12-23.md` §2, `theorem-r-proof.md` §§0–5 (§4.11 in particular), `kernel-soundness.md` §§41–41.1, 52 and 53.2, `slot-coherence.md` §§2.3–2.6, `models-comparison-extensions.md` §B.2. By hand, argument level.*

**Verdict: correct with fixes.** The idea is right, and the rule does not change. S1–S4 are real errors, and the package avoids the one in S1. But the package as written has one gap in its target (V1), one in its coherence (V2), one missing hypothesis (V3) and one missing case (V4). §2 gives a target that exists by known theorems. §3 gives a shorter package in which V2 and V4 do not arise.

## 1. Findings

| | Finding | Kind | Repair |
|---|---|---|---|
| V1 | The target is asserted, in three places: that a model category exists, that J ↦ 𝒱^{(J)} is a functor to monoidal structures, and that the forgetful functor is right Quillen | gap | §2 |
| V2 | ι at a head inside the type is not a cell with the right boundary | gap | §3 |
| V3 | `inv` entries of Π need H6b | missing hypothesis | §4 |
| V4 | The recursion for ι has no clause for t⁻ˡ, t⁻ʳ, λ_t, ρ_t, which `slot-coherence.md` §2.4 allows in A | missing case | §3 |

**V1.**
- *Functoriality.* The text says that restrictions and constant diagrams preserve ⊗ and I (Lemmas 1.2, 1.3). That is a property of each map separately. A functor from □^op to categories with a monoidal structure needs the coherence between them.
- *Right Quillen.* 𝓜_or has the injective model structure. A forgetful functor into it is right Quillen only if its left adjoint sends every monomorphism to a cofibration. Nothing gives this. It would follow if Θ^or were an elegant Reedy category, and I know no proof of that for wedges of suspended Gray products.

**V2.** Let k be a head over Π′ with type A′ : s′ ⇒ u′, used in A at τ. The package takes its recorded (φ′, κ′, h′) and an equivalence κ : φ′ ≃ φ ∘ τ̄, and defines ι at k[τ] as "h′'s identification followed by κ at the unique cell".
- h′'s identification compares h′ with a cell conjugated by the ι′ of s′ and u′, which are built from φ′.
- The cell wanted is conjugated by the ι of s′[τ] and u′[τ], which are built from φ.
- So one needs ι_{t[τ]} ≃ κ_{t̄} ∘ ι′_t for every subterm t of A′. If t contains a further head k″, the two sides use κ_{t̄} ∘ κ″′ and a separately chosen κ″. Both lie in one contractible space, so they are joined, but they are not equal, and the joining path is not among the solutions.
- With the path left out, ι at k[τ] does not have the stated boundary. If it is chosen silently, it is again a choice that is not recorded, which is what S1 was about.

One can add these paths, and the paths between them, to the solutions. §3 avoids them.

*Also needed, and true:* ι must depend on the term only, not on its occurrence. Otherwise the shared boundary of s and u would have two ι's, and ι_u⁻¹ ∘ φ(p) ∘ ι_s would not be a cell of the right type. So κ is indexed by distinct subterms.

## 2. The target

**No named model category is needed.** Every presentable ∞-category is presented by a combinatorial simplicial model category (Lurie, HTT Prop. A.3.7.6). So it is enough to define the pairs as a presentable ∞-category.

**Definition.** Or is the ∞-category of oriented categories (H2(a)). It is tensored over (Cat_∞, ×) by C ⊠ J (H2(b)), which preserves colimits in each variable. Let Pair be the ∞-category of
- a monoidal ∞-category 𝓜;
- a left 𝓜-module 𝓔 in Or;
- an equivalence of 𝓜-modules between the underlying ∞-category of 𝓔 and 𝓜.

Its maps are strong monoidal. This is the pair of `kernel-soundness.md` §41.1, with 𝓜 replaced by its monoidal envelope. A map from a planar ∞-operad to a monoidal ∞-category is the same as a strong monoidal map from its envelope.

**Pair is presentable.** Monoidal ∞-categories are the associative algebras in Cat_∞. Pairs (𝓜, 𝓔) are the left modules in Or over them. Both ∞-categories are presentable (Higher Algebra §§3.2.3, 4.2.3). Pair is a fibre product of these along accessible functors that preserve limits, so it is presentable too (HTT 5.5.3.18). ∎

**J ↦ 𝒱^{(J)} is a functor to Pair.** Pair has limits, and they are computed on underlying oriented categories. Define 𝒱^{(J)} as the cotensor of the pair 𝒱 by J:
- the monoidal part is Fun(J, 𝓜) with the pointwise structure;
- the oriented part is the cotensor of Or, which is H2(b)'s.

A cotensor is functorial in J, with all coherence. This replaces the appeal to Lemmas 1.2 and 1.3. Those lemmas then say that the ⊗ and I chosen by P2 are the ones of the pair.

**Reedy fibrant diagrams.** Let 𝓜_pair present Pair, and let M_• : □^op → 𝓜_pair be a strict Reedy fibrant diagram presenting J ↦ 𝒱^{(J)}, as in Lemma 2.1.

**The link with Y_•.** Do not ask that Y_• be the underlying diagram of M_•. Let 𝓜_or^proj be the projective version of 𝓜_or, with the same weak equivalences.
1. The free-pair functor Or → Pair preserves colimits. By the universal property of projective simplicial presheaves (Dugger, *Universal homotopy theories*) it lifts to a left Quillen functor F : 𝓜_or^proj → 𝓜_pair. Let G be its right adjoint.
2. Y_• is injectively Reedy fibrant, so it is projectively Reedy fibrant. G M_• is projectively Reedy fibrant, and the two present the same diagram.
3. So there is a Reedy fibrant B_• with a Reedy fibration B_• → Y_• × G M_• whose two components are trivial fibrations.
4. A tuple in Y_J, of finite projectively cofibrant shape, has a contractible space of lifts to B_J, also relative to a lift of its boundary. This is a package like P1. Its solution gives a tuple in M_J, by the adjunction.

So values stay in Y_•, chapter 8's comparisons take place in M_•, and Lemma 2.3 is applied in B_• and M_•. The simplicial axiom it uses holds in each. A finite shape that is not projectively cofibrant is replaced by a cofibrant one first.

*Size.* 𝒱 is large. As for Y_•, work in the larger universe of H7.

**Search.** I looked for a model category for a planar monoidal structure together with Gray-enriched homs, and found none.
- Gepner–Heine, *Oriented category theory* (arXiv:2510.10504): enriched and bienriched categories over (∞Cat, ⊠), and no monoidal structure on them in the part I could read.
- Heine, *On bi-enriched ∞-categories* (arXiv:2406.09832), and *An equivalence between enriched ∞-categories and ∞-categories with weak action* (arXiv:2009.02428): the theory behind the encoding P̂ of §41.1. I saw the listings only.
- Heine, *Stable homotopy theory of higher categories* (arXiv:2605.05195): oriented categories as enriched ones. No monoidal version in the part I could read.
- Gepner–Haugseng–Kock (arXiv:1712.06469): planar ∞-operads as Segal presheaves on trees. This would present P̂ directly, but it is not needed.

## 3. A shorter package

**Idea.** Put the values and the recorded solutions of all subterms into one cell complex E_A. The head is then a P1 filler for a trivial cofibration out of E_A. No φ, κ or ι is chosen, because the recorded solutions already are a map out of E_A.

**The set of terms.** Let T(A) be the least set of terms over Π that contains the subterms of A and of the boundaries of Π's cell entries, and such that, if a head k[τ] with type A_k is in it, then so are the subterms of τ and t[τ] for every t in T(A_k). It is finite, by recursion on the syntax of A, since A_k is part of the syntax of k.

**E_A.** It is a finite cell complex in 𝓜_pair. For each entry of Π attach its generating cell, and for each term of T(A) attach the *generic solution* of its package, after the terms it depends on:

| Term | What is attached |
|---|---|
| an object, node or directed cell of Π | a free cell, on the values of its boundary terms |
| an `inv` cell of Π | an invertible cell, on the same boundary |
| a list object | an object with an equivalence from the ⊗ of its entries |
| a slot action or composite | a cell with an identification with the composite (P11) |
| a coh | the generator of R_L at its pasting context (P1) |
| t⁻ˡ, t⁻ʳ, λ_t, ρ_t | the inverse data of the invertible cell t (P1) |
| a head k[τ] | R_{A_k}, along the map E_{A_k} → E_A given by τ |

Attaching only the entries, with composite boundaries read as composites, gives P_Π. Every other row attaches a trivial cofibration. For the last row this is the induction hypothesis below. So **E_A ≃ P_Π**.

**R_A.** The side condition gives a cell p of P_Π from s̄ to ū, unique with that boundary up to contractible choice. By E_A ≃ P_Π there is a cell p_A : s ⇒ u in E_A over it, with the boundary of A exactly. Fix one, once for each (Π, A). It is part of the syntax and does not depend on J. Let R_A be E_A with a cell h : s ⇒ u and an identification of h with p_A. Then **E_A → R_A is a trivial cofibration.**

**The package.**
- *Data:* the map E_A → M_J given by the values σ of Π's entries and the recorded solutions of the terms of T(A) at σ. For t[τ] this is the solution of t at the values of τ. These are the same by (S), so the attachments along τ agree strictly.
- *Solutions:* extensions to R_A, with the value of h in Y_J by §2 item 4.
- *(S-contr):* a fibre of the trivial fibration Map(R_A, M_J) → Map(E_A, M_J).
- *(S-face), (S-deg):* the shapes are fixed, and restriction is a map of M_•.
- *(S):* the data are functions of the values σ.

**What this settles.**
- *S1:* nothing is chosen freely. In its example, E_A contains f and the composite with its identification, and h is that identification.
- *S2:* directed entries are in P_Π, and p_A is a cell of it. The operation case is the same as the coherence case.
- *S3:* composite boundaries are cells of E_A when an entry is attached.
- *V2, V4:* a head inside A is one attachment, and the inverse data are another.
- *Soundness is the side condition:* it is used once, for p. For uniqueness I rely on `kernel-soundness.md` §41.1 and the checks cited there, which I did not redo.

**(SLOT-coh⊗).** The same with P_{Π⊗K} in place of P_Π.

**The gluing** (`kernel-soundness.md` §52 item 3). The package needs a target in Pair with its J-diagrams. Gl is not presentable (T5), so §2 does not apply to it, and that item keeps the relative form of §47.1. *(Wrong, corrected 2026-12-23: §2 needs Pair to be presentable, not its objects. It applies to Gl as soon as Gl is an object of Pair. See `kernel-soundness-57-check-2026-12-23.md`, W1 and W3.)*

## 4. H6b (V3)

φ, or the data map out of E_A, sends an `inv` entry of Π to an invertible cell. Its value has to be a path in the space of cells. That is H6b. So:
- `theorem-r-proof.md` §4.10 ("This is the only use of H6b") and §7 ("Where H6b enters") are not right as they stand. (SLOT-coh) over a Π with `inv` entries uses it too, and so does (SLOT-coh⊗) at squares.
- In C this restricts the rule's interpretation to `inv` evidence without a tower. By `kernel-soundness.md` §53.2 (unchecked), no other evidence is left once S95's restriction holds, and then nothing is lost.
- Add the package "extend the value of an `inv` entry to an invertible cell", contractible by H6b, before the data map.
- `slot-coherence.md` §2.6, Lemma I, uses the same fact ("the `inv` cells are exactly the cells of the cores").

## 5. Items

| Item | Owner |
|---|---|
| Apply §§2–4 to `theorem-r-proof.md` §§0, 4.10, 4.11, 7 and `kernel-soundness.md` §52 item 3 | "Verify the repaired inner interchange proof" (author) |
| A reading of §§2–3 here, which are new | requested from the author |
| The form of the target in Gl | "Prove the whole kernel sound" |
