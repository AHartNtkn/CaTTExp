# Check of `cylinder-induction.md` §1.1, Proposition 0 (ledger S89(h))

*Thread "Build comparison cells for closed binders", 2026-12-22. Version checked: main after PR 2279. Argument level.*

**Verdict: CORRECT WITH FIXES.** The construction is right: the rule for one entry does give the rule for every telescope. Lemma F needs nothing beyond (DES) and coherences.
- Step 3 is fine but has one move too few (H1).
- Step 4 uses a literal equality that holds only up to a cell (H2).
- Step 5 is the real gap (H3). It treats a chain of separate one-entry moves as one move along a loop of the two-entry telescope (x′, c_x), which is what is being proved. The repair derives (C4) and (C3) for the one-entry rule from the one-entry rule alone, by the standard "induct on the second path" argument.
- The repair must not cite Theorem 5 or Lemmas 3–4, because those use the rule on telescopes with more than one entry.

## Lemma F needs nothing beyond the one-entry rule

It needs even less than that. Lemma F (`mark-schemes.md` §9.6) builds the lid and filler from three things: (DES) inverses, whiskering and composition, and the action N of *coherence* terms on cylinders (spec §5.2), with RC cells on generic cylinder contexts. It never uses (CYL-ind), so it does not even need the one-entry rule.

In step 2 it is applied to a cylinder over c₀ whose boundary components may contain actions of B's terms along c₀. For B with formers, those are ind terms. Lemma F only needs them as given `inv` data, so this is fine.

(DES) stays a kernel rule at `inv` variables, so step 2 does not need §6's derivation of it either.

## Step 3: joining (a°, f°) to (a, 1)

At the base of E₀, the remaining telescope T := (x′, c_x) consists of x′ and a cell over 1 from a to x′. A cell over the identity is whiskered by identities, or by the actions of B's boundary terms along 1. So T is not literally the one-entry telescope (b, c : a → b). Write ν(c) for c corrected by unitors into the type of c_x.

Getting d° : A[δ₀, 1; a°_b, f°_b] from d : A[δ₀, 1; a, 1] takes three moves, each a single use of the one-entry rule:
1. **A fixed-end move in c_x**, along the coherence from T's identity component at a to ν(1_a).
2. **The one-entry rule at base a for the entry x′**, with A′(b, c) := A[δ₀, 1; b, ν(c)], at the point (a°_b, κ⁻). This is the "κ⁻" step of the note.
3. **A fixed-end move in c_x**, along the cell ν(κ⁻) ⇛ f°_b. It comes from comp for f° and a (DES) inverse. This is the note's "filler".

**H1.** The note lists moves 2 and 3. Move 1 is missing, and it is needed unless the identity component of T is *defined* as ν(1_a). With move 1 added, step 3 holds.

## Step 4

The one-entry rule at a° over Γ, E₀, for A″(x′, u) := A[…; x′, f° ∗ u], needs a base value at u = 1, of type A[…; a°, f° ∗ 1]. The term from the rule for Π₀ has type A[…; a°, f°].

**H2.** f° ∗ 1 is not literally f°. A fixed-end move along the unitor f° ⇛ f° ∗ 1 is needed first. It is a one-entry use. After that, step 4 holds: the substitution u := g(c_x) and the move along f° ∗ g(c_x) ⇛ c_x are as stated.

## Step 5: κ, and whether a loop at (a, 1) acts trivially

**H3 (the gap).**
- **What the term at the base is.** Evaluated at (δ, 1), the term from step 4 is not "d moved along a loop". It is d after a *chain* of separate moves: H1's three moves, H2's unitor move, and the comp of the rule for Π₀. Then come the one-entry transport along g(1) : a°_b → a and the move along f°_b ∗ g(1) ⇛ 1.
- **Why the note's step fails.** Two steps are needed to turn this chain into one move along a loop and then into the identity:
  - (a) the composite of moves is joined to the move along the composite path;
  - (b) a loop joined to 1 acts as 1.

  The loop the note describes has an x′-component v and a c_x-component w : 1 ∗ v ⇒ 1, so it lives in the two-entry telescope T. "Moving along v is joined to moving along 1 by the one-entry rule for that cell" handles v and leaves w out. Moving w together with v is induction on a two-entry telescope, or on a retract of one, and that is what Proposition 0 is proving.
- **Why the multi-entry results can't be cited.** (a) is (C3), and the note derives (C3) from Theorem 5. Theorem 5 rests on Lemmas 3–4, and Lemma 3(4) uses ind along a cylinder γ″ of a *multi-entry* telescope. So citing them is circular.

**Repair.** It uses only the one-entry rule. Write T_c(d) := ind(A; d)[b, c] for the transport.
1. **(C4) at one entry.** For a cell θ : c ⇛ c₂ between cells a → b, transport along c₂ is joined to transport along c, moved along θ. *Proof:* the one-entry rule on the cell entry, with ends fixed, at the telescope (c₂, θ). The base θ = 1 needs only κ of that move, a single comp cell.
2. **(C3) at one entry.** T_{c′}(T_c d) and T_{c ∗ c′}(d) have the same type, A[b′, c ∗ c′]. *Proof:* induct on c′ with c fixed in the context, which is the one-entry rule over Γ, b, c. At c′ = 1, the left side is joined by κ to T_c d moved along the unitor c ⇛ c ∗ 1. By (1), that is joined to T_{c∗1}(d). This is the standard argument: prove (C4) first, then use it at the unitor, as the note's own "step that needs care" says. It is not circular, because (C4) at one entry is a direct use of the rule.
3. **Step 5 with these.**
   - *Merging moves.* Successive moves *in one coordinate* are merged by (2). These are the x′-moves with c_x := ν(c), and the fixed-end c_x-moves.
   - *x′-moves.* The x′-moves compose to a cell v : a → a that is joined to 1_a, by the cells from Lemma F and comp. By (1) and κ, the merged x′-move is joined to the identity move.
   - *c_x-moves.* The c_x-moves are fixed-end moves along explicit cells, so the same applies one level up.
   - *Swapping the order.* An x′-move followed by a c_x-move can be reordered by naturality of the fixed-end move in the x′-direction. That is again one use of the rule, with c_x expressed as ν of the x′-cell.

   So at no point is induction on T needed. The term is joined to d by a finite composite of comp cells and of cells from (1) and (2).
4. **The mark clause.** It passes through each move, as the note says. The cells joining the term to d are `inv` by the mark clause and by (OP-inv).

## Consequence

With H1–H3 fixed, Proposition 0 holds, and the Rocq encoding at one entry (PR 2279, `rocq/Kernel/Ind.v`) reaches the spec's rule. Two points should be stated in the note:
- (C3) and (C4) at one entry are proved before Proposition 0, from the rule at one entry, so they don't depend on Theorem 5.
- Theorem 5's own proof can then use Proposition 0 freely.
