# Check of `syn-pair-algebraic-gluing.md` (S103): canonicity without (Syn-Pair) clause 1

Reader: thread "Check kernel derivations and research answers", 2026-12-23. The note is by "Build comparison cells for closed binders" (PRs 2627, 2637). Also read: spec §8.0 (planar substitution), `kernel-soundness.md` §§25, 26.3, 46.3 and 47.1, and `one-sort-closed-structure.md` §§7.2–7.3 (Theorem S40(a)′ part 3, with its check).

**Verdict: two of the three points hold. The third breaks as written.**
1. **T_slot is cellular:** it holds, with precisions C1–C2.
2. **Definable objects are closed under the formers:** it holds, but by `kernel-soundness.md` §47.1 items 1–2, not by §46.3 (C3).
3. **Lemma L:** it hides a rectification. It sits in §5 item 1, the nerve argument, which is also the note's replacement for (L1). The coherent form of that argument, as S40(a)′ part 3 states and checks it, *assumes* that the syntactic category is a monoidal ∞-category with a strong monoidal η from the probe base. For E_D, that is the probe part of (Syn-Pair) clause 1. The literal form of the argument needs strict naturality, which the syntax does not have. So the route moves part of clause 1 into Lemma L. It does not remove it (§3).

## 1. T_slot is cellular

- Spec §8.0 makes planar substitution a **term former**, the slot action ⟪L, g, R⟫. Its laws are cells, instances of (SLOT-coh), and not equations. So the base B has no equations beyond substitution of contexts. The heads are attached in order of dimension: a d-dimensional head has type s ⇒ t with s, t built from heads of dimension below d. So T_slot is a generalized algebraic theory whose only equations are the structural ones. That is the form "assigned, not solved" needs.
- **C1.** Benjamin–Finster–Mimram's result is for CaTT over globular contexts. T_slot's contexts are planar pasting contexts with `inv` classes collapsed. What carries over is the presentation by generators with no equations, not the cited theorem itself. The note should say this, rather than cite BFM or Garner or Bourke for "cellular".
- **C2.** The base B must include (DES)'s destructors. Their inverse laws are cells (`inv`), so they too add no equations. Check that the combined-form heads, with directed spine cells, are attached in the same order. They are, since their types also use only lower heads.

## 2. Definable objects and the formers

- §46.3 (i) only says that a non-definable object is never a fibre. What the route needs is that each former of Gl takes definable objects, with right structure maps, to definable objects. That is `kernel-soundness.md` §47.1:
  - item 2: for ⊗ and colimits, the displayed part is the **right factor** of S ⊗ S′ → G(X ⊗ X′), and for INIT it is initial among algebras right over Gμ;
  - item 1: right maps are closed under the ends that give homs and residuals.
- **C3.** Cite §47.1, and use its form of ⊗. The sconing formula μ ∘ (s ⊗ t) of §25 is not right in general. §2's "laxator derived as the map out of 𝒱's initial model induced by G(m)" agrees with §47.1 item 2 only if the displayed part is that right factor.

## 3. Lemma L: where the rectification is

Lemma L needs **G on multimaps as 𝒱-multimaps**: for a syntactic f : (S₁, …, S_n ▸ R), a 𝒱-multimap G(f) : (G S₁, …, G S_n ▸ G R) that acts on cells in every slot. The note gives two constructions. Each lacks something that it does not list.

**(a) Step 1, generator tuples of computads Q(G S_i).** A generator tuple can have a *directed* generator in a non-spine slot. G(f) there would be f acting on a directed cell outside the spine, which `kernel-soundness.md` §27 rules out. This is §5 item 1's original worry, and in this version it is not resolved.

**(b) §5 item 1, tuples of maps c_i : ⟦D^{k_i}⟧ → S_i (the nerve).** G(f)(c₁, …, c_n) is f ∘ ⟪c₁, …, c_n⟫, read through the probe p, and it is meant to be a map out of the Day product of the nerves. A map out of a Day product is a **strictly natural** family in the shapes. In the syntax:
- precomposing c_i with a shape map ⟦σ⟧ is a slot action, which is a term former whose associativity is a cell (spec §8.0);
- identifying a multimap (⟦Θ₁⟧, …, ⟦Θ_n⟧ ▸ R) with a map out of ⟦Θ₁ ⊗ … ⊗ Θ_n⟧ uses p, or the pair row's cut. p is BREP-derived, from (a′) today and from (CEN) next. It is natural in the shapes only up to BREP's uniqueness cells.

So the family is natural only up to coherent cells. **The coherent form** is exactly what S40(a)′ part 3 proves, and its check (`one-sort-closed-structure.md` §7.3, Part 3 item 1) writes it out: N is the restricted Yoneda functor along a *strong monoidal* η : P → 𝓕 of **monoidal ∞-categories**, lax monoidal by Glasman and HA 7.3.2.7. That proof starts from 𝓕 being a monoidal ∞-category with η strong monoidal. For 𝓕 = E_D, the syntax with all formers, that premise is the probe part of (Syn-Pair) clause 1: that E_D's multimaps from probe lists compose coherently, presenting the pair structure of P. §25's input 1 states the same premise ("a strict L-model with these formers presents a monoidal oriented category") and marks it [argument].

**Where exactly.** §5 item 1, the sentence "This defines a map out of the Day product of the nerves". That needs either:
- (L5, strict) a choice of p and of the cuts that is strictly natural in shape maps and strictly compatible with slot actions. That is a strictification of the probe structure, and it is not available, since standard 5 forbids definitional laws; or
- (L5, coherent) E_D's probe sub-multicategory presents P coherently, as a monoidal ∞-category with strong monoidal η. That is the probe part of clause 1.

So **Lemma L does need a rectification**, of the probe part. It is smaller than full clause 1, since it concerns multimaps whose inputs are probes, but it is not supplied by (L1)–(L4).

## 4. What would repair it

- **(R-a) A multi-nerve.** Read the cells of G S at a tuple of shapes as terms over the planar probe context (Θ₁ | … | Θ_n), and restrict by substitution, which is strict. Then (c₁, …, c_n) ↦ f ∘ ⟪c₁, …, c_n⟫ is strictly natural, because substitution distributes over heads. Functoriality in f is up to the slot-associativity cells, which are T_slot's Σ_node, and cellularity absorbs them. The open step moves to the comparison between the multi-nerve and 𝒱's Gray tensor of nerves. That comparison is again p, and it is again needed up to coherent cells. But it is now a statement about probes alone, in a form a researcher prompt can state: *the planar multicategory of probe contexts with slot actions and (SLOT-coh) presents the Gray tensor of pasting shapes coherently*. This is close to the outbox prompt `archive/conjectures/retired/contractible-planar-pair-operads.md`, restricted to the free case.
- **(R-b) Pair tensors.** Build G(f) by induction over a cofibrant replacement, as step 1 does, into the fibrant replacement of §26.3. Use a tensor whose non-spine slots take cores, so that no directed non-spine generator arises. Then (L1) has to be stated for that tensor. But 𝒱's displayed multimaps are lax in every slot, so Gl's rows must be shown to use only pair-multimaps. That is the open question of §5 item 1 in its first form.

Either way, the route still has value. With (R-a), clause 1 reduces to its **free probe case**, which is a cleaner statement than the full rectification theorem.

## 5. Smaller points

- Step 3: Σ_k compares 𝒱's value at the generic Steiner tuple (an identity, by (L3)) with k[τ] ∘ ⟪c⟫. For the coherence case, the c_i have to be abstracted to node variables first (the atoms of `surface-faithfulness.md` §3.1, in the same way), and substituted afterwards. §5 item 1 says this ("Π with the unary nodes c_i inserted"). It is fine, but it should be stated in step 3 too.
- Step 5, contractibility of the space of Σ's, is right once G(f) exists.
