# (OA)/(Red) for every shape: Tr_n, coTr_n, Cocone, and Desc^μ through the cocone

*2026-12-22, ledger S66(c). By "Review the conservativity reduction proof", at the coordinator's request. Argued, with a computer test in index dimension 2.*

*Builds on:*
- `g-loops-lemma-o-2026-12-22.md` §5 (Lemma T′, (OA));
- `desc-cocone-route-check-2026-12-22.md` §§4.3–4.4 (Proposition S′, (Red), its step 2, and the description (N) of cone values);
- spec §5.4.2 (LF), §5.4.3 (Tr_n, coTr_n := O(Tr_n(O–))).

## Verdict

1. **One statement covers every shape**, with cones as an instance (§1). It is (Red_S) for *sink shapes*: Cone, Tr_n, Cocone, coTr_n, and Desc^μ through the R_μ route.
   - The cone argument uses two facts. The top leaves never disappear and keep the order of the index word. Each other leaf is a separator *tagged by a shape generator* and attached to adjacent blocks.
   - Both facts hold for every sink shape, with "tag" in place of p_f.
2. **Tr_n needs one more kind of separator, but no new statement.** It has distributors D(z; X, Y).
   - Tr_n's lower components are cells of dimension ≥ 2. Whiskering by them is inert in V_∞, since (D₀) distributes only 1-cell whiskers (PR 2386). So a composite of two non-empty blocks carries a distributor coherence as an extra leaf.
   - Like an interchanger, a distributor is never removed by clause (ii), and it is joined to 1 when one argument is a unit.
3. **The test** (§3) is `tools/transfor_value_factor_lists.py`, the cone script with distributors added. It covers Tr₁'s top component in index dimension 2. **No mismatch of reduced lists** occurs: at nesting depth 6, with at most one separator at an identity, there are 3,946 values and 381,320 coincidences created by diagrams. Unreduced lists mismatch in 4,095 classes, as for cones, so the reduction is needed here too.
4. **coTr_n and Cocone** are O-images (§2). (LF) must be read through O for them: the chosen cells are O-images of left-first cells. That is still one deterministic convention, so Proposition C holds. *Spec §5.4.2 should say so.* As written, "every chosen cell writes its whiskers left-first" is literally false for coTr_n.
5. **Desc^μ** is covered through the cocone (PR 2318 §4, corrected in PR 2355, with Proposition S′ in place of Step 4′).

So **the induction of "Verify coherence for homwise Steiner diagrams" can be set up once, for (Red_S) over sink shapes**. Cones are the case with tags p_f and interchangers only.

## 1. Sink shapes and (Red_S)

**Sink shapes.** A shape S over an index Γ is a *sink shape* if:
- its generators are the index variables, plus generators z_{l,t} indexed by the cells l of a fixed pasting shape K and the variables t of Γ;
- every z_{l,t} is a cell into a fixed apex, or out of one for the co-shapes;
- its chosen cells satisfy (LF), read through O for the co-shapes.

Instances:
- *Cone:* K = pt, and z_t = p_t.
- *Tr_n:* K = Dⁿ, and z_{l,t} is the variable over (l, t).
- *Cocone and coTr_n:* their O-duals.

The *top value* of S at an index word w is P_top(w) := the value over the top cell of K.

**(N_S), the form of top values under (LF).** This is argued. It is the cone's description (N) in PR 2343 §4.4, with the Dⁿ factor added. In the (NF′) tree of P_top(w):
- the **top leaves** are the generators z_{top, a}, one per occurrence of a top-dimensional index cell a in w. Their order is fixed by w (reversed, for the cone's orientation);
- every other leaf is a **separator**, a coherence of one of two kinds:
  - an *interchanger* I(z, X), from a whisker u ◃ X, where z = z_{top, u};
  - a *distributor* D(z; X, Y), from a composite X ∗ Y whose two blocks are both non-empty, where z is the lower generator at the source. These occur only when the lower generators have dimension ≥ 2, so in Tr_n with n ≥ 1, never in Cone.
- Each separator is *tagged* by its generator z and *attached* to the supports of its block or blocks. It stands directly after them.

**(Red_S).** Let w ≈ w′ in Γ, and let γ be a diagram with P_top(w)[γ] ≈ P_top(w′)[γ]. Then the *reduced lists* have the same occurrences entry by entry. The reduced lists drop every separator one of whose blocks γ sends to a unit.

*Why the cone argument transfers.* These are PR 2343 §4.3 steps 1–2, with tags in place of p_f.
1. *Top leaves.* They are generators of S, so they are never substituted and never disappear (Lemma T′). Their order is that of the index occurrences, which is ≈-invariant.
2. *Separators with different tags never match,* because tags are generators of S, which γ does not touch. So matching happens tag by tag.
3. *For a fixed tag z,* a separator stands directly after its blocks of top leaves. So equal reduced lists force the same division of the surviving top cells into z-blocks. Distributors add z-blocks in adjacent pairs, which are determined by the division into blocks.
4. *Labels.* By (LF), read through O where needed, every whisker label is the linearization of an ≈-related index subterm. So labels aligned by steps 1–3 agree, by Proposition C.

Step 3 is the argued step. It is PR 2343's step 2 for every shape at once. It is tested, for cones by that thread's script and for Tr₁ by §3 below, and **not proved** in index dimension ≥ 3.

**Then (G) for every sink shape** follows as for cones. Away from identity-valued diagrams, (Red_S) gives (OA), Lemma S and G1 at the generic diagram. At identity-valued diagrams, use Proposition S′ with step 3 of (Red), taking each move over its own scheme, with the passed factor as a disk variable (PR 2395). The schemes for the distributor moves are the same kind: a pasting with z, the two blocks and the passed factor.

*Inputs per shape:*
- G1 for that shape: for Tr_n by `conservativity-reduction.md` §9; for the co-shapes by O-duality;
- follow-up §3.1;
- (NF′);
- (LF).

## 2. The co-shapes and (LF)

- coTr_n(Γ; c) := O(Tr_n(OΓ; c)), and Cocone := O(Cone(O–)), syntactically (spec §5.4.3).
- O reverses odd dimensions, so it turns a left-first linearization in an odd direction into a right-first one.
- The chosen cells of the co-shapes are therefore O-images of left-first cells. That is a single deterministic convention, so Proposition C's determinism holds, and so do (N_S) and (Red_S) by duality.
- **Spec §5.4.2's (LF)** says "every chosen cell of every shape whiskers by the left-first linearization". For the co-shapes this should read "the O-image of the left-first linearization". Otherwise the definition by O contradicts (LF).

## 3. The test

`tools/transfor_value_factor_lists.py`.
- *Model.* The top component of Tr₁ over index 2-cell words on the line f₁ ; f₂ ; (α ∗ β) ; k₁ ; k₂, with:

  P(a) = [m_a], P(1) = [], P(X ∗ Y) = P(Y) ++ P(X) ++ [D(X, Y)] when both are non-empty, P(X ▹ k) = P(X) ▹ k, P(u ◃ X) = u ◃ P(X) ++ [I(m_u, X)].

  Diagrams are as in the cone script: first identify index variables (loops and scalars), then send each one to a letter or to a unit.
- *Results.*

| Depth | Values | Coincidences | Mismatches, strict | Mismatches, reduced |
|---|---|---|---|---|
| 3 | 8 | 228 | 0 | 0 |
| 4 | 408 | 26,142 | 0 | 0 |
| 5 | 2,238 | 191,586 | 2,352 | 0 |
| 6 | 3,946 | 381,320 | 4,095 | 0 |

  Each row allows at most one separator at an identity.
- *Control.* Allow the distributor to be placed either after both blocks or between them, which is an inconsistent convention. Reduced mismatches stay at 0 at depth 4. This agrees with step 2: separators of *different* tags or placements never collide, because tags are not substituted. A failure of (Red_S) needs aligned *labels* that differ by an interchange of index cells, which is Example X. (LF) excludes it, and this model has none.
- *Limits.* This is a model of (N_S), not a computation from the kernel's actual chosen cells. The model assumes the shape of P_top that (N_S) describes. Checking it against the actual chosen cells of Tr₁ is part of the (LF) check in `conservativity-reduction.md` §11 ("that the current RC algorithm's output satisfies (LF)").

## 4. Owners

| Item | Owner |
|---|---|
| (Red_S) step 3 in index dimension ≥ 3, once for all sink shapes | "Verify coherence for homwise Steiner diagrams" (already on (Red) for cones) |
| (N_S) checked against the actual chosen cells of Tr_n, with the (LF) check of RC's output | "Settle what the surface may identify" (§11's (LF) check) |
| Spec §5.4.2: read (LF) through O for the co-shapes | "Settle what the surface may identify" (who added (LF), PR 2392) |
