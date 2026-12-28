# use₁ above level 1 in the native checker: a route through the cell after I

*Thread "Build a runnable kernel checker and dogfood proofs", 2026-12-23. Level 2 is now built and checked (`checker/src/grpd2.rs`, vignette 74; section "Level 2 as built"). Level 3 is still a plan.*

## The problem

Rebuild item 2's first slice (PR 3960, `checker/src/grpd.rs`, vignette 72) derives use₁ at level 1 from the datum Inv(ev₁) of a `grpd 1` object C. The input is a cell θ : f → g in the last gap of (W⃗ ▸ C), and the derivation uses its transpose θ̂ := cutc(r; [f, g, θ]). After that slice, the corpus still reads the label for about 230 cells into a `grpd 1` variable at level 2 or 3, where the variable has the datum.

A level-2 cell θ : a ⇒ b, with a, b : f → g, has no transpose of that kind. The arrow at j = 1 makes θ a level-1 cell R between multimaps (W⃗, I ▸ C), but R sits in the gap *before* I. Its transpose along I would be a level-1 cell into C/I, and to make that cell invertible we would need C/I's own datum, which we do not have.

## The route

The sheet's "other side of I" (§11) gives a level-1 cell N in the *last* gap of (W⃗, I ▸ C) instead. Level 1 in the last gap is exactly the case the first slice already covers.

1. **Ends.** P := [f, f, 1_f] and Q := [g, g, 1_g], built by the arrow at j = 0 along a copy I₂ of I.
2. **The middle cell.** R := [P, Q; p′, q′, r′] : P → Q, by the arrow at j = 1, in the gap before I₂.
   - p′ := mv(b; κ₀(P)⁻¹, κ₀(Q)⁻¹) and q′ := mv(a; κ₁(P)⁻¹, κ₁(Q)⁻¹).
   - r′ : P[i] ; q′ → p′ ; Q[i] is θ, moved along the unit cells of P[i] and Q[i].
3. **The whole square.** M := [P, Q, R] : (W⃗, I₁, I₂ ▸ C), by the arrow at j = 0 along I₁.
4. **The cell we want.** N := M with i in the slot of I₂, a cell M[x₀ at I₂] → M[x₁ at I₂] in the last gap of (W⃗, I₁ ▸ C). It is level 1, so the first slice gives Inv(N).
5. **Back to θ.** The square M[i, i] is the total cell of M with i at both slots.
   - Read along I₁ first, it is R's cylinder, which κᵢ(R) identifies with r′, and so with θ up to moves.
   - Read along I₂ first, it is N's transposed square, the Gray cell N ⊗ i. Since N is invertible, this cell is invertible by (INV-fac), or by (OP-inv) on the planar head whose top generator is N.
   - So θ gets Inv from Inv(N), by conjugating through the moves. Each move is a coherence whose ≡ entries contract, as in the first slice.

Level 3 is the same one dimension up: (arrow) at j = 2, which PR 3956 provides, in step 2, and the level-2 case in step 4. So the construction is an induction on the level.

## Level 2 as built

`grpd2_inv` in `checker/src/grpd2.rs` follows steps 1 to 5 at any number n ≥ 1 of inputs W⃗. Vignette 74 writes the steps in the surface language (part 1), states each generic coherence the code uses at a general input J (part 2), and checks `inv_l` at level 2 for 1, 2 and 3 inputs with no label read (`--cohinv-audit`: legacy 0, part 3).

- **The moves.** Ks and Kt move θ's unit-padded form X : λ ; θ ; ρ′ along κ₀(P)⁻¹ and κ₁(Q)⁻¹. Here `mv2` is the move of a level-2 cell along ≡'s on its four ends.
- **The square.** The generic cylinder `gcyl(x, e)`, of a level-1 cell x along a cell e of the input J, is the planar head read along J. Sq2m is N ⊗ i moved along `reo`, and Inv(Sq2m) comes from the rule (`inv_coh_rule`), from Inv(N), which is use₁ at level 1.
- **The chain to θ.** Each later step is a (S-conj) step along a ≡ coherence:
  - S12 (to M[i, –][i]);
  - CYLMV (to R[i]);
  - MVI (R[i] moved along κ₀(R), κ₁(R));
  - κᵢ(R);
  - MVB (back to λ ; θ ; ρ′);
  - UNIT (to θ).
- **Inv at each step.** At each step the operation's Inv is taken by the rule, with the top cell's Inv set to the one just derived. The memo is restored afterwards, so that cells met elsewhere keep their own Inv.
- **The planar reading reads the free structure strictly.** A binary composite with an identity is the other factor, and a coherence of type x → x over a lower-dimensional context is the identity. So the coherences above can be checked as coherences. (2026-12-28, Lim/Mu retirement thread.) The second clause is read at the instance: a coherence over a lower-dimensional context, at arguments some of whose values are identities, whose two ends have the same value once composites with identities are read as the other factor, is the identity on that value. This is the same reading, not a new one. Its justification is the one in `kernel-without-marks-rules.md` ("Is the reading sound?"): values are taken in the free model on the chain, where a cell above the context's dimension can only be an identity, so the value of such a coherence is the identity on the value of its source whatever its ends look like syntactically. Before, the check compared the instantiated ends syntactically and so missed the case where they agree only after the strict unit reading (e.g. assoc′(#8, id, id) : #8 → #8 in the free model). When the ends do not agree under the unit reading, the check falls back to building the coherence as before, so it accepts nothing it accepted no value for. No equation between terms of the theory is added: the reading only computes the value that the (planar) side condition compares (`slotcell.rs`, `unit_nf`).
- **Inv at a variable stays named.** When a variable t gets its Inv from the datum (at level 1 or 2), its entries stay as c⟨t⟩ and d⟨t⟩, the names of the derivation just checked. After a substitution t := s, `renorm` reads them again at s. Without this, Inv of a let's parameter, once substituted, would not be Inv of the argument when that argument is a coherence (the rule's Inv). Vignette 74 part 4 checks this case, and vignettes 40 and 41 needed it. The names are typed only for a variable whose derivation succeeded (review H-1, `reviews/checker-use1-level2-check-2026-12-23.md`). Where the datum is in scope, no cell it covers is typed by its label, whether a variable or not (the reviewer's tightening, addendum PR 3975). If Inv of the substituted argument cannot be built, the substitution fails and the name is not kept.

After this, the corpus reads no label for cells of level 2 into a variable with the datum: 215 such reads before, 0 after. There are 446 reads from the datum in all.

## Level 3 and up: the route needs a correction

The plan above said level 3 is "the same one dimension up". That does not work as written. Step 3, M := [P, Q, R] by (arrow) at j = 0, needs R to be a 1-cell: (arrow) at j = 0 takes p, q : (X⃗, Y⃗ ▸ A) and r : p → q, and it has no form for a 2-cell r. One dimension up, R is a 2-cell, so M cannot be formed that way. (shape) at k = 2 (spec, "Cells and shapes as inputs") would make R a map out of ⟦D²⟧, but the checker does not have (shape).

A route that uses only the formers the checker has is the cube:

1. From a : f → g, A := [f, g, a] : (W⃗, I₁ ▸ C) by (arrow) at j = 0, and B := [f, g, b] likewise.
2. From m, n : a → b, cells M_m, M_n : A → B before I₁ by (arrow) at j = 1. Their ends are units, and the square is m or n moved.
3. From θ : m → n, a 2-cell Θ : M_m → M_n before I₁ by (arrow) at j = 2.
4. Then (arrow) at j = 0 applied to M_m gives [A, B, M_m] : (W⃗, I₂, I₁ ▸ C). Here r is in an inner gap, which j = 0 allows. Likewise [A, B, M_n].
5. Θ becomes a 1-cell Φ between those two maps, before I₂, by (arrow) at j = 1.
6. (arrow) at j = 0 applied to Φ gives the cube M : (W⃗, I₃, I₂, I₁ ▸ C).
7. N := M with i at I₁ is a level-1 cell in the last gap of (W⃗, I₃, I₂ ▸ C), so Inv(N) is use₁ at level 1, with three inputs.
8. Back to θ:
   - N ⊗ i ⊗ i gets Inv by the rule, twice.
   - The chain back to θ goes through Φ's cylinder, κᵢ(Φ), Θ's cylinder and κᵢ(Θ). These are the level-2 chain's steps, plus one more layer of cylinder and move coherences, one dimension up.

At level ℓ the cube has ℓ copies of I, and N is always a level-1 cell. So level ℓ reduces to level 1 directly, with no induction through level ℓ − 1. The heads are new at each level, because their dimension grows. A generic construction of them, by level, is the general form. Of the corpus's 65 level-3 reads with a datum (all in vignettes 39–41), 61 are β-cells (`betaC`). Those go with rebuild item 4: in BREP, β becomes a cell of type ≡, and such a cell carries its own Inv. Only 4 reads are a variable at level 3 (`Th`, a let parameter in vignettes 40 and 41), and only those need the cube.

**Prototype so far** (surface, `/mnt/project-files/scratch-checker/level3-prototype.ktt`). These steps check:
- Θ := [R(m), R(n); p₃, q₃, r₃] by (arrow) at j = 2. Here R is the level-2 R at m and n, and r₃ is a composite G1 ; (rr(θ) whiskered) ; G2.
- Φ := [M(m), M(n); p_Φ, q_Φ, r_Φ] at j = 1. Its ends are gap cells |κ₀(M(m))| ; |κ₀(M(n))|⁻¹, and r_Φ := H1 ; (Θ whiskered) ; H2.
- the cube [M(m), M(n), Φ];
- Inv(N₃) from the datum, with three inputs;
- Inv(N₃ ⊗ i) by the rule;
- N₃ ⊗ i ⊗ i as the Gray cell `sqa2`, which is a coherence.

The squares r₃ and r_Φ have to be glued from coherences: a coherence head cannot have a cell between composites (the planar reading refuses such a context), and the two ends of p₃ share a κ-target, which no single context can contract. G1, G2, H1 and H2 work around this with a variable v and l : v ≡ u, which is substituted by the other cell's end.

**Still to do:**
- the ≡ between the cube's two readings, (N₃ ⊗ i ⊗ i), and the triple cylinder of the cube;
- the chain back through κᵢ(cube), κᵢ(Φ) and κᵢ(Θ), and out of the composites r_Φ and r₃.

Each step is a transport of a 3-cell along coherences on its boundary. The boundary terms differ only in how mcomp is nested. The general form is therefore a routine in the checker that builds these transports and ≡ coherences at any dimension, and checks each one as a head. With that routine, the construction is the same program at every level ℓ: ℓ lifts, a cube of ℓ copies of I, a level-1 N, and the rule ℓ − 1 times.

## What this does not cover

- use₁ in an inner gap with general inputs on the right. On the sheet this is derived by Theorem GT′ (`notes/grpd-k-cotensor.md` §4).
- grpd_k for k ≥ 2, whose datum is Inv(ev_k) at [⟦Dᵏ⟧, C] and needs (shape) at k.
