# Working notes: supports over a pasting context are pasting (Prop. 5.2 step 4)

Owner: thread "Redesign surface equality after conservativity failure" (S19). The outbox prompt is `outbox/support-pasting.md`.

## Status

- Truth: known. Rice, PhD thesis (2024), Thm 4.2.10 / Cor 4.2.11, via Catt_su.
- Agda: everything else in Prop. 5.2 is mechanised (`Surface/InsertionTop.agda`, the `SupPs` hypothesis). Step 4 is what discharges `SupPs` at pasting contexts.
- Needed: an elementary proof that can be mechanised over plain CaTT.

## In-house plan (being worked on)

**Disc lemma [sketch].** Over a disc Dⁿ, every derivable t : A has Supp(t) = cl(z) for a single variable z. By induction on t:
- By `InsertionTop.top-key` and the strict chain equation (`Strict.CaTT.sound-cf`), the top chain of a k-cell over Dⁿ is 0 or a single basis element. A chain d⁻_k + d⁺_k would need boundary 2(d⁺_{k−1} − d⁻_{k−1}), but source and target cells have top chains of size ≤ 1. So |Top_k(t)| ≤ 1.
- **Top(t) = {z}.** z has dimension k. Its closure contains every variable of dimension < k. So Supp(t) = cl(Top(t) ∪ FV(A)) = cl(z), using Lemma L and the inductive hypothesis on A's boundary terms.
- **Top(t) = ∅.** The chain equation gives equal top chains for s and s′, where A = s → s′. So Top(s) = Top(s′), and Lemma L (`varEq-⊆`) gives Supp(s) = Supp(s′). Then Supp(t) = FV(A) = Supp(s), a disc by induction.

**Reduction to discs by pruning [sketch, one gap].** Take a minimal counterexample (Γ, t) with S = Supp(t). Let f : x → y range over the locally maximal variables, i.e. the peaks.
- (a) Some peak f has f ∉ S and y ∉ S. Prune it: π sends y ↦ x and f ↦ id_x, and is a renaming on the variables kept. Then t[π] lives in the pruned pasting context and has a renamed copy of S as support, with the same induced types, since S is downward closed and avoids y and f. This contradicts minimality.
- (b) Every peak lies in S. Then S = Var(Γ), and Γ|_S = Γ is ps.
- (c) Some peak f has f ∉ S and x, y ∈ S. Prune every other peak g : a → b with b ↦ a and g ↦ id_a. The peak f, its endpoints and f ∉ Supp all survive, because no type mentions a peak. This ends at a disc whose top variable is not in the support while both of its boundary variables are, which contradicts the disc lemma.
- **Gap:** the case f ∉ S, x ∉ S, y ∈ S. This is not a counterexample situation as such: S = {y} is fine. It needs either a dual pruning (x ↦ y, which is order-sensitive in Finster–Mimram's listing), or a reformulation in which (a) only removes peaks whose target is unused and the remaining configurations are classified directly.

**Mechanisation cost.** This needs:
- pruning substitutions on Finster–Mimram contexts, with typing and the renaming of supports (`PastingTrees` may help: pruning is leaf removal);
- the disc lemma, which uses the chain equation of `Strict/CaTT`;
- the minimal-counterexample induction on |Γ|.
