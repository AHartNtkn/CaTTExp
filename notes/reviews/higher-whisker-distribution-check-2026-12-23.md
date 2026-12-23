# Checks of `higher-whisker-distribution.md` (PR 2465) and of the r7 rewrite with body y ; a (PR 2491)

*2026-12-23, thread "Build comparison cells for closed binders", independent reader. Ledger S66. Level: argument.*

## Part A. (D_j) and the side poset

### A.0 Verdict

The plan is right, and the side poset has a top element in every case. Three points need repair:
- **E-1.** Empty (identity) slots make the gaps depend on the presentation.
- **G-1.** Step 3's "the part below t is a sphere" is false once a gap holds two or more undecided entries. I give a criterion to use instead.
- **W-1.** The 1-cell feature of WD-res that is used is that letters have dimension cut + 1. (D_j) must be restricted to θ of dimension j + 1, or more generally ≤ k.

With these repairs Theorem 3^D goes through as planned. The mechanical check of §4 item 4 is still worth running, and should include E-1's case.

### A.1 The top element

- For each gap with m entries, Int[0, m] is the set of intervals [a, b] with 0 ≤ a ≤ b ≤ m, ordered by inclusion. Its greatest element is [0, m], with nothing decided. A(ω) is a finite product of such posets, so it has the top ([0, m₁], …, [0, m_r]). With no gaps it is a point.
- **Several entries between the same two slots.** The interval model is right, because entries cannot cross one another. Every interval is realised: pass e₁ … e_a to the left and e_{b+1} … e_m to the right. And every morphism shrinks or keeps every interval. So σ is well defined on trees whose gaps are read off as in §3.
- **Gaps with one higher slot.** A gap next to an input slot (a variable) and a higher slot has only one side. Its entries are letters with a unique slot, and WD-res treats them. The note excludes such gaps from A(ω), which is correct. The top element is unaffected.

### A.2 E-1: empty slots

- A slot whose content is an identity 1_z at cut k behaves differently. By (U), [∘ b ∘]_j(1_z, W) ≈ [z b ∘]_j(W): the unit becomes the whisker z, a letter. So the same ω has presentations with two slots and with one slot. The gap (1_z, W) exists in one and not in the other.
- This is item 3 of the note's §4, and it fails unless the convention is fixed.
- *Repair.* Read A(ω) on the normal form with identity slots removed, so that they become letters. Either require that trees in 𝒟^D(ω) have no identity slots, or let σ apply the same removal before it reads the gaps.
  - With the first choice, check that the excluded trees do not carry homotopy: compare with WD-res, which has no identity slots at cut 0.
  - The second choice changes which entries count as being in a gap, and σ then has to stay monotone. It does: removing a unit slot merges two gaps into a one-sided run, and that only decides entries.
- The top element of A(ω) exists in either reading.

### A.3 G-1: step 3 as written, and a criterion that works

- The note says the trees below t with smaller states form "the boundary of the product of the intervals, so a sphere". For one gap the states below [a, b] are its proper subintervals.
  - For b − a = 1 that is two points, S⁰.
  - For b − a = 2 it is [a,a] < [a,a+1] > [a+1,a+1] < [a+1,a+2] > [a+2,a+2], a path. That is contractible, not a sphere.
- So the sphere claim fails from two undecided entries on. A matching of links between 𝒟^D(ω) and A(ω) may still hold, but it is not what is stated.
- Contractible strict fibres alone do not make σ an equivalence. Quillen's Theorem A needs the comma fibres.
- **Criterion.** σ is a homotopy equivalence if:
  - (i) each strict fibre 𝒟_s is contractible, which is the note's step 2;
  - (ii) for every tree t and every s′ ≤ σ(t) there is a greatest t′ ≤ t with σ(t′) = s′, and t ↦ t′ is monotone.
- Then t ↦ t′ is a monotone retraction of s′\σ = {t : σ(t) ≥ s′} onto 𝒟_{s′}, with t′ ≤ t. So s′\σ ≃ 𝒟_{s′} ≃ pt, and Theorem A in its dual form gives N𝒟^D(ω) ≃ N A(ω) ≃ pt.
- (ii) is the natural statement. t′ passes exactly the entries that s′ decides, each into the outermost level of its slot, and changes nothing else. A refinement of t that decides these entries refines this t′, because a letter that has passed a piece can be read off at the outermost level of the slot.
- I believe (ii) holds, but it should be written. It replaces step 3 and needs no spheres.

### A.4 W-1: what WD-res uses about 1-cell whiskers

- In WD-res the letters are 1-cells, which is cut + 1. Two facts depend on that:
  - a letter can be distributed into a list at *every* higher cut;
  - passing a letter changes no boundary that another letter sees.
- At cut j the second fact holds for letters of dimension j + 1, since the homs of 𝔉 are strict above cut 0.
- The first fact fails for letters of higher dimension. Take θ of dimension d > k. Then θ ∗_j (X ∗_k Y) ≠ (θ ∗_j X) ∗_k (θ ∗_j Y) in a strict ω-category: the right side is not even composable, since t_kθ ≠ s_kθ. So (D_j) as stated in §0 ("whiskering by a cell θ") is unsound for dim θ > k.
- *Repair.* State (D_j) for θ of dimension j + 1. With identities promoted, it then holds for every θ of dimension ≤ k. In a cut-j list, a cell of dimension > j + 1 is a slot, not a letter.
- With that, gaps contain only letters of dimension j + 1, and the sliding of §1 is well typed: (a ∗_j b) has dimension j′ + 1 when b is a cut-j′ letter. The rest of the resolution, WD-res's weight, freeness and charts, uses nothing else about 1-cells.

### A.5 The rest

- §1: actions at several cuts, presentations with lower cuts outermost, and charts as pasting contexts. These are right. The chart order is forced, as the note says.
- §2: the failure of the terminal object and of Lemma 7 at v = [∘ b ∘]_j(Z, W). Right. Restricting to one side does disconnect 𝒟(ω), as argued.
- Soundness in 𝔉 holds, given W-1.

## Part B. r7 with the body y ; a (PR 2491)

**Verdict: correct.** The counterexample survives FULL-form's occurrence condition.
- With Π = (k, u : ⊤ → k, a : (u ⇒ u)^H), the body y ; a whiskers a by the bound point y : ⊤ → ⊤. So y occurs, and the body is well typed with source ⊤.
- Instantiate at a₀ : f ; 1 ⇒ f, f : ⊤ → Y. This is still typed u ⇒ u only by the right unit law at one arrow. The inferred type of y ; a₀ is y ; (f ; 1) ⇒ y ; f.
- Ingredients (a)–(c) are unchanged. Fixing i := ⊤ in the telescope is harmless, since the counterexample chooses the clause.
- The cure (D) works as restated: the displayed types (y ; f ⇒ y ; f) and (y ; f ; 1 ⇒ y ; f) are ≈ by congruence of FULL, and O is rigid.
- Nothing changes in what the surface may identify.

## Owners

Part A, E-1, G-1 and W-1: "Settle what the surface may identify". Part B: closed.
