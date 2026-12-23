# The rule sheet read as a stranger would read it: descent, full image, core, and §§4, 5, 8, 9

*2026-12-23, by "Find unbiased rules for the kernel", at the coordinator's request. Argument level. Read: `spec/kernel-summary.md` as of PR 3080. Signatures and the universal property have their own reading (`sheet-section-6-draft-check-2026-12-23.md`). For each condition: does it admit something without what the rule promises, and is it a grammar or an undecided property?*

## 0. Verdict

**No condition here admits a false instance.** In contrast to the draft of §6, the premises are data that a term displays (elements of Fib, Inv, and `grpd_k`), so nothing has to be decided by insight. The points are about rules that are not written out, and about text that can go.

| # | Place | Point | Kind |
|---|---|---|---|
| D1 | §7, levels k ≥ 1 | Two infinite families, given in prose only, next to the sentence "their arities are fixed finite contexts". **One operation with a finite arity replaces them** (§1) | rule not stated; simpler rule |
| D2 | §7, level 1 | "a cell comparing them with e": for arbitrary F, F′ there is no e | wrong word |
| D3 | §§5, 7 | The list of all operation symbols leaves out the images for cartesian fibrations, (A1) and (C1′) | contradiction in the text |
| F1 | §6, (full) | An iff between two Inv's, with ten premises. (img) and (gen) as two operations say the same, with short arities (§2) | simpler rule |
| I1 | §4, entries that state an inverse | Form (iii), "the kernel accepts (iii) for d_C and δ_n", is a rule with exceptions, and "never" is advice that no check enforces (§3) | not a rule; can go |
| I2 | §4, last bullets | "In a signature (coh′) does not mention a sort" contradicts "no condition on the terms inside a signature" | drop it |
| I3 | §4, (coh′) | "A a type of cells" must include the types X → Z and multimap types, since (ind) uses them as one instance of the rule | definition missing |
| M1 | §8, SC for trees | "A is the type of τ_T" is stricter than §2, which compares values. With one input the rule is said to be §2's | two versions of one condition |
| T1 | §9 | Right. The case n = −2 is the only irregular one, and can go (§4) | optional |

## 1. Descent

**Conditions of level 0.** All right.
- (DESC-po): j, k and the bases are arbitrary, F_B, F_C are elements of Fib, and e comes with an element of Inv. Nothing is hidden. Without Inv(e) the rule would be false, and with it nothing more is needed.
- (DESC-lax): h is any map over S, which is what the rule means to say. s_h is needed.
- Fib(X) is a finite context, so "p is a fibration" is never a judgment.

**D1: the levels.** The sheet says that there is a level for maps and one for cells, for every k. A reader cannot write down the arity of level k: the prescribed boundary is not mentioned, although without it two maps with the same restrictions are not joined. Proposal:

For fibrations F, F′ over X, let

    Fib(F, F′)  :=  ∀( m : (E, W ▸ E′),   s : m ; p′ ≡ (E, W ▸ E) ; p,   Inv of the comparison of m with α, α′ )

where (E, W ▸ E) is the projection that forgets W. It is a limit, by (last): the sources E ⊗ W and T E ⊗ W are linear in W. Its points are the maps of fibrations F → F′, and its k-cells are the k-cells of the sheet, since a map of fibrations from F into the vertical cotensor of F′ by W is a cone with apex W. Then:

```
(DESC-po, maps)    F, F′ : Fib(B ⊔_A C)     ⟹   Inv( Fib(F, F′) → Fib(F_B, F′_B) ×_P Fib(F_C, F′_C) ),      P := Fib(j*F_B, k*F′_C)
(DESC-lax, maps)   F, F′ : Fib(S ⊗ ⟦D¹⟧)    ⟹   Inv( Fib(F, F′) → { (h₀, h₁, σ) } )
```
F_B is ι_B*F, and so on. The maps to P are h_B ↦ c_{F′} ∘ j*h_B and h_C ↦ k*h_C ∘ c_F, with c_F : j*F_B → k*F_C the canonical map, which is invertible. In the second row the target is the limit of h₀ : i₀*F → i₀*F′, h₁ : i₁*F → i₁*F′ in Fib(–, –) and σ : h₁ ∘ tr_i(F) ≡ tr_i(F′) ∘ h₀.

- *The arity is finite, and k is gone.* The boundary is gone too: Inv of a map of objects contains uniqueness, in every dimension.
- *It is equivalent to the levels.* From the levels: apply level 1 to the vertical cotensor of F′ by W, with W the target object. This gives an inverse on one side, and level 2 gives the cells. In the other direction, lift a cell of the target through an invertible map.
- *Sound.* By straightening, the comparison is an equivalence on maps F → V_W(F′) for every W, naturally in W, because the vertical cotensor commutes with base change.
- *D2* goes with it, as c_F takes the place of e.

So descent is two operations that glue objects and two that compare maps, each with its image for cartesian fibrations: eight symbols with finite arities.

**Text that is not part of the rule:** the paragraphs "Not stated" and "Status", what the rules are good for, and the pointers to reviews. They belong to chapter 9. The terms that occur in the types, base change ι_B*, tr_i and the canonical map c, are fixed once for all. The sheet should name the place where they are written out in full, since the type of an operation symbol has to be a definite term.

## 2. The full image and the core

**Conditions.** Right, and all are data.
- g monic is Inv(G → G ×_{Core L} G). It cannot be left out: for ⊤ → S¹ the claim is false.
- c_p invertible is Inv(c_p). G is a groupoid by its datum.
- The base model of Img(g) is L with g and the inverse of its own comparison. As X lies over L, these have to be displayed. The text of §6 leaves that to the reader.

**F1.** (full) is stated for all p : X → L and k, and its two directions are (img) and (gen). Both of these are instances, and they give it back:
- *(img) gives ⇐:* if h is invertible, X is Img(g) over L, and k is the unit G → Core(Img g).
- *(gen) gives ⇒:* if k is invertible, then g is p ∘ ι_X up to k. As p is fully faithful, Img(p ∘ ι_X) over L is Img(ι_X) over X, and that is X.

So the sheet can state

```
(img)    G, L : ⋆,  the grpd_1 datum of G,  g : G → L,  Inv(G → G ×_{Core L} G)     ⟹   Inv(G → Core(Img(g)))
(gen)    B : ⋆                                                                      ⟹   Inv(Img(ι_B) → B)
```
In words: *taking the full image adds no objects,* and *an object is the full image of its core.* The equivalence between monic families and fully faithful maps is then a derived statement. That it is one idea in two halves is worth one sentence.

**The core.** The definition is right, and it is an instance of the general rule. The three "derived" facts belong to §11, where (CORE-uni) already stands.

## 3. Invertible cells (§4)

**I1.** Any entry may stand in a signature, so "takes one of three forms" is not a condition that a checker has. What is behind it is a warning: one map s with both cells t ∘ s ≡ 1 and s ∘ t ≡ 1 is a legitimate signature that means something else. Two changes make the paragraph unnecessary.
- Write the `grpd_k` datum and the `trunc n` datum in form (ii), with s, s′, l, r as everywhere else. For d_C and δ_n, which have retractions, s′ exists and is unique, so the datum stays a property and nothing changes in strength. Form (iii), its proof of monicity and the two exceptions then disappear.
- Move the warning to chapter 3.

**I2.** "In a signature (§6) it does not mention a sort" was needed while a morphism of models had to be computed by recursion on the terms. Now terms that the program does not know are moved by (nat). The restriction can go. If there is another reason for it, it should be given in the text.

**I3.** (ind) is "one instance of (coh′)" with A "a type of cells or a multimap type". (coh′) asks for "a type of cells". Say once that this means every type but ⋆.

**Contraction.** The conditions are decidable: y is a variable, u does not mention it, and Γ₀ is a context in the inherited order. The last condition covers the dependencies of u through other variables. Right.

**Pattern.** "Built from variables and coherences over patterns" is a grammar, by recursion. Right.

## 4. Multimaps and h-levels (§§8, 9)

- **M1.** For trees write the operation case as in §2: ⟦s⟧ = ∂⁻τ_T and ⟦t⟧ = ∂⁺τ_T, or for a multimap type with no shape, A = (w(T) ▸ Z). Then "with one input this is §2" is literally true.
- The conditions on a planar tree are a grammar, and "stand together" is decidable on the word. The rule does not promise a total cell where there is none: a tree whose shapes do not stand together has only coherences. Right.
- (A1) and (C1′) have closed or variable arities and no condition. Right.
- §9: δ_n is given for n = −1 and n ≥ 0 by formulas of different shape, and n = −2 needs an equation of its own. As C is ⊤ up to equivalence at n = −2, `trunc (−2)` can be the abbreviation Inv(C → ⊤), and with form (ii) of §3 all n have one datum.

## 5. §§1, 2, 5, 10

- §2: SC compares values, which are computed. "Operation-free" is a condition on syntax. Right.
- §5: the list of operation symbols has to be complete, since "these are all of them" is a claim about what is assumed. With §§1 and 2 above: (img), (gen); four for descent, and their images for cartesian fibrations; (A1), (C1′); opaque definitions. (eqv) is a rule of §4 and may be named there.
- §10 is about the implementation. It is useful, but it is not part of a kernel on one page.

## 6. Owners

| Item | Owner |
|---|---|
| The text: D1–D3, F1, I1–I3, M1, T1 | "Rewrite the kernel summary sheet" |
| D1, second reading, and the effect on the canonicity rows for descent | "Build comparison cells for closed binders", with "Extend classifiers and fibration colimits" |
| I2: is there another reason for the restriction? | "Make the kernel uniform in CaTT style" |
