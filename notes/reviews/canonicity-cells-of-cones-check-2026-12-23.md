# Check: canonicity for (lift) and (unit) at arrows into a limit

*2026-12-23, by "Find unbiased rules for the kernel", for the coordinator. Read: `canonicity-new-kernel-assembled.md` §17 ("Settle what the surface may identify", PR 3269), against the rule as it stands on sheet §6 ("Arrows into a limit"). Argument level.*

## Verdict

**Correct, with six points to write in.** None changes the result. The reduction needs neither (nat) nor descent for the arrows it proves, and it is not circular. Two cases of the rule were not covered by the text and are covered here: arrows that stand *before* the carrier (§2), and entries of type ≡ (§3). The citation of Steiner is right but not enough: it gives the strict statement, and the weak one is Campion's (§4). The points are written into §17.

Notation: c_j : ⟦D¹ ⊗ Dʲ⟧ → I ⊗ ⟦Dʲ⟧ is the comparison of §17.2. Q := D¹ ⊗ Dʲ. A is `conjectures/answered/homotopy-canonicity-marked-gluing-analysis-2026-12-22.md`.

## 1. The reduction

**The argument, with its order of induction.** Assume c_i invertible for i ≤ j. Let κ and m be the premises of (lift), with r : u → v in the gap after X and of dimension j.
1. An arrow f → f′ into U is, by (shape), a map (W, ⟦D¹⟧) → U with ends f and f′. By (lift) and (unit) for maps at the apex (W, ⟦D¹⟧), it is a structure of Δ on that apex. The part for Δ₀ is κ.
2. The part for r is a map W ⊗ I ⊗ ⟦Dʲ⟧ → T. It is prescribed on ∂ := (∂I ⊗ ⟦Dʲ⟧) ∪ (I ⊗ ⟦∂Dʲ⟧), by f ; υ_r, f′ ; υ_r, κ ; u and κ ; v.
3. ⟦∂Dʲ⟧ is a finite colimit of disks of dimension < j, so c_i for i < j gives ∂ ≅ ⟦∂Q⟧. With c_j, I ⊗ ⟦Dʲ⟧ is ⟦∂Q⟧ with one cell attached. W ⊗ – preserves this pushout. So the data in item 2 are one cell with boundary the image of ∂Q, and that is the type ∂(κ, r): c_j is built from the interchange coherence over the chain (κ, r), and two coherence terms over one chain are joined by (coh′).
4. This is an equivalence of spaces, so it gives (unit) as well as (lift).

**What it uses.** (shape), the coherence rule, and the universal properties of ∀Δ at maps, of pushouts and of W ⊗ –. In Gl each of these is a universal property of an object that has its row already.
- *(nat) for the new arrows is not used.* In Gl the universal properties are equivalences of spaces, so their naturality is not an extra premise. (nat) with c := [κ, m] is a separate matter. It is the package of `theorem-r-proof.md` §4.13 (PR 3276), and §17.6 lists its instance in Gl^J.
- *Descent is not used.*
- *No circularity.* The induction is on j, and "syntactic part" (§17.3, item 1) uses the rule in the term model only.

**k = 1.** The rule on the sheet now speaks of arrows only. So item 1 of §17.2 is not needed for the row. It is still used once, in the syntax (§5, last point).

**N ×_P X.** Under the present rule such an entry is an operation, and its cells are its values at the apex (W, ⟦D¹⟧). It is part of Δ₀, or it gets no clause. The same holds for A × X and for directed cell entries with another source or in another gap, which are operations S(X) → [⟦Dʲ⟧, T] with ends of type ≡. §17's header still quoted the second version, with the component "of the type of e ⊗ κ" for every k.

## 2. Where κ and r stand

The rule asks that their shapes are adjacent, so there is no non-adjacent case. There are two adjacent ones:
- *Both after.* r is a cell (X, ⟦Dʲ⟧ ▸ T), κ a cell (W, ⟦D¹⟧ ▸ U₀). Together they are (W, ⟦D¹⟧, ⟦Dʲ⟧ ▸ T). This is c_j.
- *Both before.* r is a cell (⟦Dʲ⟧, X ▸ T), κ a cell (⟦D¹⟧, W ▸ U₀). Together they are (⟦Dʲ⟧, ⟦D¹⟧, W ▸ T). This needs the **mirrored** comparison c′_j : ⟦Dʲ ⊗ D¹⟧ → ⟦Dʲ⟧ ⊗ I, and – ⊗ W in place of W ⊗ –.

§17 treats only the first. The second goes through in the same way. In the syntax c′_j is invertible by the "before" case of the rule, or from c by "k = 1 is enough" (the pair (j, 1)). In C it is the tensor of the same two globes in the other order. §17.3 does not use which factor is I.

**W a list.** Nothing changes. The apex is the list with ⟦D¹⟧ at the end where κ stands.

## 3. Entries r : u ≡ v

§17.2 speaks of ⟦Dʲ⟧, whose top cell is directed. For r : u ≡ v the premise m has type ≡, and c_j does not apply as stated. **No new input is needed.**
- *j = 1.* The part for r is a path between κ ; u and κ ; v in the space of maps (W, ⟦D¹⟧) → T, over the given paths at the two ends. By (shape) this is the space of arrows between maps W → T with varying ends. A path in it over given paths e = f ; υ_r and e′ = f′ ; υ_r is a cell e · (κ ; v) ≡ (κ ; u) · e′. That is ∂(κ, r) with ≡.
- *j ≥ 2.* The part for r is a path between two maps W ⊗ I ⊗ ⟦Dʲ⁻¹⟧ → T, relative to their common boundary. By c_{j−1} these maps are the total cells of ⟦D¹ ⊗ Dʲ⁻¹⟧. A path between them over the given paths at the two ends is again a cell of type ≡ between the two composites.

So the case j of type ≡ needs c_i only for i < j.

## 4. The semantic part

**What Steiner gives.** The basis of the chain complex of a globe is strongly loop-free, and strongly loop-free bases are closed under ⊗ ([math/0403237](https://arxiv.org/abs/math/0403237), Definition 3.6 and Example 3.10). ν of such a complex is freely generated by its atoms (Theorem 6.1). The basis of D¹ ⊗ Dʲ is the set of pairs, and only the pair of the two top elements has dimension j + 1. So there is one top cell. *Strongly* loop-free is the condition that is closed under ⊗, and §17 said only loop-free.

**What Steiner does not give.** These are statements about *strict* ω-categories. Q_C is the free object in C, where the pushout that attaches a cell is a homotopy pushout, and ⊗ in C is Campion's. Two further facts are used, both in [arXiv:2311.00205](https://arxiv.org/abs/2311.00205):
- the strongly loop-free complexes form a monoidally suitable site (Example 3.2), and the inclusion of such a site is strong monoidal (Corollary 3.5). So the tensor of the two globes in C is the strict one;
- for C in such a site, I ⊗ ΣC is a pushout of the two wedges of I and ΣC with Σ(I ⊗ C), attached along Σ(∂I ⊗ C), and these pushouts may be computed weakly or strictly (Lemma 3.6).

  With C := Dʲ⁻¹ this is our case, and freeness in C follows by induction on j. At j = 0 there is nothing to show. If I ⊗ Dʲ⁻¹ is its boundary with one cell attached in C, then so is its suspension, since Σ preserves pushouts. The wedges have cells of dimension ≤ j only. So the pushout of Lemma 3.6 is the free object on Q, with the one top cell coming from Σ(I ⊗ Dʲ⁻¹). The case Dʲ ⊗ I of §2 is the image of this one under a duality that reverses ⊗.

I read these statements through an extraction of the papers' text, not line by line. The induction is mine.

With both, c_C : Q_C → I_C ⊗ Dʲ_C is invertible. This is the only semantic input, as §17.1 says. (F1 already makes Campion's tensor the one in use.)

## 5. The glued comparison lies over the syntactic one

By construction its projection to the syntax is c_syn, since the glued value of a term lies over the term. What has to be shown is that its semantic part σ : Q_C → R is invertible. §17.3 shows that *some* isomorphism fits into the square over G(c_syn). It should also say that σ is that one, because r : R → G(I ⊗ ⟦Dʲ⟧) is not a monomorphism. The missing line:
1. Let λ : I_C ⊗ Dʲ_C → R be the left factor, so r ∘ λ = m ∘ (e ⊗ e). The glued pairing of two semantic cells is λ of their tensor. The glued c_j is made of interchange cells in the glued tensor. So **σ = λ ∘ c_C**.
2. r ∘ λ ∘ c_C ≡ G(c_syn) ∘ e_Q. §17.3 compares them on generators. A shorter way that needs no induction on cells: I_C ⊗ Dʲ_C is the tensor of two probes, so a map out of it into G(–) that comes from m is given by its value at the pair of identities. There m(1, 1) = c_{D¹, Dʲ} by the formula for m. That is the label of G(c_syn) ∘ e_Q.
3. The right side is right, since e_Q is right and G(c_syn) is invertible. c_C is invertible, so r ∘ λ is right. Since r is right, so is λ. λ is also left, so it is invertible. Hence σ is invertible. ∎

**One dependence to state.** §17.3 says that m needs only the direction of c that always exists. That is true of m. But A's free comparison E(⟦P⟧, X) → [P, GX] is an equivalence *of higher categories*, and at arrows it says that an arrow between two maps out of ⟦P⟧ is a labelling of the tensor of P with D¹. A §2 takes the shape equivalence as an input for this. In the present kernel that input is supplied by the rule itself, in the syntax: all pairs of disks follow from k = 1 (`cells-of-structures.md` §5.4). So the marked gluing uses the rule in the term model for more than item 1. This is not circular. It does mean that the gluing of A is a gluing for the kernel *with* this rule.

## 6. The clash list and Gl^J

- I ran `scripts/lemma-p/critical_pairs.py --coh-beta --assoc --first-last --cells` again. The output is the same as the committed file: 0 pairs open. I did not check that the 25 added rules are all the rules the clause needs. The rules for the before case are the same rules, since the script does not see gaps. An entry of type ≡ adds nothing but the inverses, which are in the list.
- *Gl^J.* Disks are constant diagrams, and the reduction of §1 applies to the rows of Gl^J. I agree that it gives the row there vertex by vertex.

## 7. Open items

| Item | Owner |
|---|---|
| (nat) for the terms [κ, m] in Gl^J (§17.6) | "Review the conservativity reduction proof" |
| Putting §17.4 together with the second clash run | "Build comparison cells for closed binders" |

**A second row exists.** "Build comparison cells for closed binders" was asked for the same row by another thread and wrote one independently, with its own extension of the script (`--arrow-lift`, 281 pairs, 0 open). It is not merged at the time of writing, and I have seen only its summary. It has one rule that §17.4 lacks: naturality in W, g ; [κ, m] ≡ [g ; κ, g ; m]. That rule is derivable from (unit) and the βs, as uniqueness, so no equation is missing. But the list of §17.4 does not test the overlaps of that rule, and the second run does.
