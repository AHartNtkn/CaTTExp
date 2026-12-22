# Working notes: supports over a pasting context are pasting (Prop. 5.2 step 4)

Owner: thread "Redesign surface equality after conservativity failure" (S19). The outbox prompt was withdrawn after the in-house proof closed (kept as `archive/conjectures/support-pasting-prompt-withdrawn.md`).

## Status

- Truth: known. Rice, PhD thesis (2024), Thm 4.2.10 / Cor 4.2.11, via Catt_su.
- Agda: everything else in Prop. 5.2 is mechanised (`Surface/InsertionTop.agda`, the `SupPs` hypothesis). Step 4 is what discharges `SupPs` at pasting contexts.
- Elementary proof: found on paper (below). Disc lemma + pruning induction.
- **Agda: done (2026-12-14), by a more direct route** (`Surface/SupportPsCount.agda`, `Surface/SupportPsLemmaD.agda`, `Surface/SupportPsMain.agda`; independent honesty review passed). `support-ps : Γ ⊢ps → Γ ⊢tm t ∶ B → supCtx Γ (support Γ B t) ⊢ps` for every typed t (stronger than `SupPs`, which asks it only for gaps). The mechanised proof differs from the paper route below:
  - Induction on the pasting derivation Γ ⊢ps z ∶ C, not on |Γ| by peaks. The invariant: Γ|S has a pasting derivation, and every spine variable of z (z, its target, its target's target, …) that lies in S is a current variable of Γ|S. At a pse step Γ′ = Γ, y : A, f : x → y, the induction hypothesis is applied to t[πL] in Γ, where πL = (id, y ↦ x, f ↦ id_x) prunes the last peak only. Cases: f ∈ S (Γ′|S is Γ|S₀ followed by the pse step on x); y, f ∉ S (Γ′|S = Γ|S); y ∈ S, x, f ∉ S (Γ′|S is Γ|S₀ with x renamed to y, using that every variable after x has x as an iterated target); x, y ∈ S, f ∉ S (impossible, Lemma D).
  - **Lemma D without discs.** No typed t : B in Γ′ has x, y ∈ Var(t : B) and f ∉ Var(t : B). Proof by induction on dim B. At dim B = dim A this is the doubling lemma: by naturality of the strict semantics along πL, the top chain of t would contain x with multiplicity 2, but chains of terms have multiplicity ≤ 1. Above, Lemma L and a flow argument on the chain equation push x and y into a boundary term of B. The disc lemma and repeated pruning are not needed.
- Consequences in Agda (`SupportPsMain`): `supPs` (InsertionTop's `SupPs` at every pasting context), `complete-ps`, `kc-ps` (kernel conversion at every pasting context), and `conservative-ps` / `conservative-at`: Surface/Conservativity's theorem with its (KC)-at-pasting-contexts hypothesis discharged. The only hypothesis left at a pasting context is (SC), `SideResp E`.

## In-house plan (being worked on)

**Disc lemma [sketch].** Over a disc Dⁿ, every derivable t : A has Supp(t) = cl(z) for a single variable z. By induction on t:
- By `InsertionTop.top-key` and the strict chain equation (`Strict.CaTT.sound-cf`), the top chain of a k-cell over Dⁿ is 0 or a single basis element. A chain d⁻_k + d⁺_k would need boundary 2(d⁺_{k−1} − d⁻_{k−1}), but source and target cells have top chains of size ≤ 1. So |Top_k(t)| ≤ 1.
- **Top(t) = {z}.** z has dimension k. Its closure contains every variable of dimension < k. So Supp(t) = cl(Top(t) ∪ FV(A)) = cl(z), using Lemma L and the inductive hypothesis on A's boundary terms.
- **Top(t) = ∅.** The chain equation gives equal top chains for s and s′, where A = s → s′. So Top(s) = Top(s′), and Lemma L (`varEq-⊆`) gives Supp(s) = Supp(s′). Then Supp(t) = FV(A) = Supp(s), a disc by induction.

**Reduction to discs by pruning [paper proof, gap closed 2026-12-14].** A *peak* is a variable that occurs in no type of Γ. Every variable lies in the closure of some peak. A peak of dimension ≥ 1 is the arrow f of a pse step (y, f : x → y) taken while x was current. Its *pruning* is Γ//f: delete y and f, and apply π_f (y ↦ x, f ↦ id_x, identity elsewhere) to the later types. Γ//f is a pasting context (leaf removal in the Batanin tree), and π_f : Γ//f → Γ is a well-typed substitution. Induct on |Γ|, with S = Supp(t). The base case Γ = (x : ⋆) is trivial.

- **(A) Some peak f has f ∉ S and not both x, y ∈ S.** Then π_f is injective on S, and no variable of S maps to id_x. If y ∉ S, π_f is the identity on S. If y ∈ S and x ∉ S, it renames y to x. FV(t[π_f]) = π_f(FV(t)) because f ∉ FV(t). The closure commutes with π_f on sets avoiding f, so Supp(t[π_f]) = π_f(S). Order is also preserved. Every variable strictly between x and y in the Finster–Mimram listing has x in its closure: it lies in the branch of cells whose iterated target is x, built while x was being reached. So, when x ∉ S, no variable of S sits between x and y, and the restricted context (Γ//f)|_{π_f S} is Γ|_S with y renamed to x. By induction, Γ|_S is ps. This one case covers both the old case (a) and the old gap (f ∉ S, x ∉ S, y ∈ S).
- **(B) Every peak lies in S.** Then S = Var(Γ), and Γ|_S = Γ.
- **(C) Some peak f has f ∉ S and x, y ∈ S. This is impossible (Lemma D).** Prune the other peaks g one at a time. After each pruning:
  - f is still a peak, since no type mentions it, and still not in the support, since only π_f(f) mentions f;
  - the images of x and y are still in the support, because w ∈ cl(v) gives FV(π w) ⊆ cl(FV(π v)) by typing;
  - those images are distinct variables, because f is still an arrow between them.

  The process ends at a disc (exactly one peak), which contradicts the disc lemma: over Dⁿ⁺¹, x, y ∈ cl(z) forces z = f.

So the whole of step 4 reduces to the disc lemma plus pruning facts, all elementary. The outbox prompt was withdrawn (moved to `archive/conjectures/support-pasting-prompt-withdrawn.md` in this folder) since this proof closes the question. Restore it if mechanisation finds a flaw.

**Mechanisation cost.** This needs:
- pruning substitutions on Finster–Mimram contexts, with typing and the renaming of supports (`PastingTrees` may help: pruning is leaf removal);
- the disc lemma, which uses the chain equation of `Strict/CaTT`;
- the minimal-counterexample induction on |Γ|.
