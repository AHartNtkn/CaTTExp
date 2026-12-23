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

> **Correction (§5 below).** In two-tier L, coTr_n is **not** O(Tr_n(O–)). It is a decoration whose heads H_{Q,B,l} are chosen directly, by prescribed-boundary FULL over coTr_n(Q; c) (`unified-engine.md` §5.3, "Definition of coTr_n(Γ; c) in two-tier L"). Its identity with O(Tr_n(OΓ; c)) holds only in P. So (LF) applies to coTr_n's H's directly, left-first, and the O-image reading below is right **only for Cocone**.

- coTr_n(Γ; c) := O(Tr_n(OΓ; c)) (in P only; see the correction), and Cocone := O(Cone(O–)), syntactically (spec §5.4.3).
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

## 5. What (Red_S) stands on: the (LF) proof, (N′) with B-3, and Tr_n's actual cells

*Checked 2026-12-22, at the coordinator's request, by this thread.* This section covers:
- PR 2404, "(LF) can always be met", `conservativity-reduction.md` §11;
- PR 2432, "(LF) is compatible with (N′)";
- B-3 of `reviews/g-loops-structure-check-2026-12-22.md` (from "Build comparison cells for closed binders");
- (N_S) compared with the cells that Tr_n and coTr_n actually choose.

### 5.1 PR 2404: (LF) is achievable. Right, with one typing fix and one open check

- **Typing.** As written, ι_S : S_LF → S, F : S → T and ι_T : T → T_LF compose to a cell S_LF → T_LF. But the type S → T of a chosen cell is fixed by the shape, and S may contain the user's own non-left-first pastings, for instance in the boundary of an index variable. *Fix:* take F_LF : S_LF → T_LF from RC, which exists because intra-hom coherences are accepted both ways, and put Π(h) := ι_S ; F_LF ; ι_T, with ι_S : S → S_LF and ι_T : T_LF → T. The interior is then left-first. The non-left-first parts are the two boundary coherences, which are single atoms, so they have no whisker labels of the Example X kind.
- **Across objects.** The claim is that Example X cannot occur, because aligned whiskers with equal images in 𝔉 would be equal. This needs more than the equality of the two composites' images: it needs a Gray normal form that is unique **as a list of factors**. That is the first item of the PR's own "to check". It stays open.
- **Inside one hom.** Right.

### 5.2 PR 2432: (LF) meets (N′). Right, but **not B-3 as B-3 is worded**

- The prefix/suffix part is right. p_X still occurs once, whiskered, and the added factors ι_S and ι_T depend only on h.
- **B-3 is not met as worded.** B-3 asks that every factor of Π(h) other than p_X carry its partner's leg among its arguments. ι_S and ι_T can fail this.
  - *Example.* Index dimension ≥ 3, with an index variable a whose boundary contains two index cells β and δ, side by side inside one hom, written right-first by the user.
  - Then ι_S interchanges β and δ. It has no leg among its arguments.
  - At γ with β ↦ 1, ι_S's interchange becomes trivial while a's node survives. *Correction ("Build comparison cells for closed binders", PR 2473):* ι_S is **not** ≈ 1 there. Clause (ii) never applies to an interchanger, so ι_S stays in the list and is removed only by the scheme's coherence u. It still has no partner leg, which is what B-3 as worded asks for, so the point stands.
- **Why this does not break Lemma B: (B-3′) [argued here].** Restate B-3 as: *each factor of Π(h) other than p_X is either h-local (a coherence head over the scheme of h, determined by the instance of h alone) or carries its partner's leg among its arguments.*
  - An h-local factor collapses under γ exactly when the same factor collapses at every other occurrence of the same instance of h. So the reduced lists of P(w) and P(w′) drop the same h-local factors at nodes with the same occurrence.
  - The node keeps its anchor p_X, which never collapses. So the place-based matching of B-2 is unaffected.
  - The reviewer's failure case, a face-matching coherence whose arguments all become units, is partner-dependent. That case is the one B-3′ still covers by its second clause.
- **So (LF) with (N′) and B-3′ holds.** *Confirmed by the B-3 reviewer* (`g-loops-structure-check-2026-12-22.md` §9, PR 2473), with two points made explicit:
  - **(a) The two kinds stay apart after γ.** Partner factors carry legs, which never collapse; h-local factors do not. Lemma B's count uses only partner factors.
  - **(b) Regrouped instances.** When w and w′ have different instances at a matched node, for example after (A) or (D₀) regroups it, their h-local factors are **not** matched one by one. They go to the comparison for that node over S_h, which is (Red) step 3.

### 5.3 Tr_n and coTr_n: actual chosen cells against (N_S)

**What the kernel actually chooses.**
- *Tr_n:* the iterated cylinder of the cone. Its lifts are N fillers (§5.2 of the spec), chosen one cell of Dⁿ at a time.
- *coTr_n in L:* a decoration with heads H_{Q,B,l}, chosen by prescribed-boundary FULL over the homwise strong Steiner contexts coTr_n(Q; c).

In both cases the value at a coherence head h is a chosen cell over the shape at h's pasting arity. It is not the compositional rule of §3.

**So (N_S) is the analogue of (LF-P): an admissible instance, not the actual choice.** The search of §3 tested that instance. What (Red_S) actually needs is the analogue of (N′):

> **(N′_S).** In the chosen cell at each head h, the top generator z_{top,X} of each argument occurs once, whiskered. Every other factor is either h-local or tagged by a shape generator of a partner (B-3′).

**(N′_S) can be met for Tr_n and coTr_n [argued].**
- Over a pasting arity Q, Tr_n(Q; c) and coTr_n(Q; c) are free contexts: coherences over pasting contexts (spec §5.4.3, B18, `specified-cones.md` Theorem 4.4), and homwise strong Steiner.
- In a free (Steiner) context, a cell whose type contains a top generator once can be written as prefix ; whiskered generator ; suffix, with prefix and suffix cells of lower generators. That is the "one whiskered layer" choice of §4.5 step 2 of the cocone-route check, made at this shape.
- Choose the N filler or the FULL filler at h in that form. Then apply the (LF) conjugation of §5.1 inside one hom.
- The prefix and suffix factors are of two kinds:
  - *Tagged:* they involve the lower generators m_x, which are never substituted. The distributors and interchangers of §1 are of this kind.
  - *h-local:* coherences of index cells alone.
- So (N′_S) holds, with the same proof as (N′) in PR 2432.
- *Proved since [argued, unread]: `layer-decomposition.md` (2026-12-23), in every index dimension.* *It was to check:* the one-whiskered-layer decomposition in Tr_n(Q; c) for index dimension ≥ 3. It is a statement about free Steiner ω-categories; the loop-free basis should give it (Steiner 2004, §2).

**Spec fix.** Spec §5.4.2's (LF) paragraph calls H_{Q,B,l} "the Tr_n decorations". They are coTr_n's. In L, coTr_n is chosen directly, so (LF) applies to it left-first, as for Tr_n. The O-image clause should name **Cocone only**. Proposition C needs one deterministic convention per shape either way, so nothing else changes. *Fixed with this note.*

### 5.4 What (Red_S) stands on now

| Input | Status |
|---|---|
| (LF) achievable (PR 2404) | right, with the typing fix of §5.1. The across-object claim needs a unique Gray factor list (open, SID) |
| (LF) ⇒ (N′) (PR 2432) | right |
| B-3 | fails as worded for (LF)'s boundary coherences. B-3′ is argued to suffice (to check, B-3 reviewer) |
| (N′_S) for Tr_n, coTr_n | argued via one-whiskered-layer fillers in free Steiner contexts. The decomposition is to check in dimension ≥ 3 |
| §3 search | tests the (LF-P)-type instance only |
| Step 3 of (Red_S), dimension ≥ 3 | "Verify coherence for homwise Steiner diagrams" |

## 6. Tr_n at the kernel's actual choices: search in dimension 2, general argument

*2026-12-22/23, at the coordinator's request.*

**Which choices.**
- The kernel's chosen cell at a head h is an N filler (Tr_n) or a FULL decoration (coTr_n), put in left-first form by §11's conjugation Π(h) := ι_S ; F_LF ; ι_T, with the fix of §5.1.
- Under (N′_S) and B-3′, the most that can be said about the cell's factor list is this. The cell has one whiskered layer per top argument. Around the layers are tagged separators (I, D) and h-local atoms, at positions the algorithm picks.
- The search below therefore covers *every* placement of h-local atoms, not one admissible choice.

**Search** (`tools/transfor_actual_choice_factor_lists.py`, index dimension 2).
- This is the script of §3, with h-local atoms allowed at any subset of the positions prefix, middle and suffix of each composite head, and prefix and suffix of each left-whisker head.
- An atom is joined to 1 either when *any* of its argument cells dies (`any`, the most collapsing case) or when *all* of them do (`all`).

| Depth | Positions | Collapse rule | Values | Coincidences | Reduced mismatches |
|---|---|---|---|---|---|
| 4 | each single position, both rules | | 408–434 | 26,142–27,630 | 0 |
| 5 | cp, cm, cs | any | 2,746 | 229,772 | 0 |
| 5 | cp, cm, cs | all | 2,746 | 229,772 | 0 |
| 5 | wp, ws (3 separators at identities) | any | 2,238 | 189,134 | 0 |
| 5 | all five | all | 2,746 | 227,338 | 0 |

- **Controls do not fail.** I tried two: atoms that depend on only one argument's support, and atoms whose image carries no instance at all. Both still give 0 reduced mismatches.
- This is structural. The comparison is anchored by the legs and by the tags, which are never substituted. So, in index dimension 2, nothing can fail except a **label** collision of the Example X kind, and the model has none.
- So the search is **weak evidence**. It confirms that the bookkeeping is consistent, and nothing more.
- The two choices differ in substance only from index dimension 3. There ι_S and ι_T can be index-only atoms, and labels can be intra-hom pastings. A search in dimension 3 needs a model of 3-cell words with intra-hom labels, which I have not built. **What carries the claim is the argument below.**

**The general argument for (Red_S) step 2, at every (N′_S) + B-3′ + (LF) choice [argued; for a reader].** Fix w ≈ w′ and γ with P_top(w)[γ] ≈ P_top(w′)[γ]. Read both sides as (NF′) trees (Lemma T′). A node is an occurrence of a head instance h. Its leaves are of three kinds:
- *top leaves*, z_{top,a}, with whisker labels;
- *tagged separators*, carrying a tag z that is a lower shape generator, plus the supports of the partner blocks;
- *h-local atoms*, which are coherence heads over the scheme of h, determined by the instance h[γ].

The argument has four steps.
1. **Survival depends only on (h, γ).**
   - *Correction (S-1 of `reviews/tr-actual-choice-and-late-rule-check-2026-12-23.md`, PR 2489):* top leaves **never die**. They are shape generators, which γ does not substitute, and at a ↦ 1 the leaf becomes a scalar leaf. The reduction P° removes only separators. So every node keeps its anchor, including a node with a ↦ 1 whose h-local atoms over ∂a survive. *(The earlier wording, "a top leaf dies exactly when its index cell goes to a unit", was wrong.)*
   - A tagged separator dies exactly when a partner block dies. This is B-3′'s second clause: the partner's leg is among its arguments.
   - An h-local atom's fate is a function of h[γ]. It is not ≈ 1 by clause (ii), which never applies to an interchanger; it is removed by u, and the removal depends only on h[γ].
   - By Lemma T′, which nodes survive depends only on π_γ.
2. **Anchors.**
   - Every surviving leaf determines its node's instance h[γ] up to ≈: a top leaf by its generator and labels, a separator by its tag and supports, an h-local atom by its head.
   - Nodes stand in index order (Lemma T′, with step 1 of §1). So equal reduced lists give the same sequence of surviving node instances.
3. **Within a node.** The surviving leaves are a function of (h[γ], γ), by step 1.
   - When w and w′ have the *same* instance at a matched node, they have the same surviving leaves, in the same places.
   - When the instances *differ*, for example after (A) or (D₀) regroups the node, only the top leaves and the partner factors are matched. This is (a) of PR 2473: Lemma B's count uses only partner factors. The h-local factors go to the comparison over S_h, which is (Red) step 3, as in (b).
   - This is where B-3′ replaces B-3.
4. **Labels.**
   - Aligned top leaves carry whisker labels. By (LF) and Proposition C, each label is the left-first linearization of an ≈-related index subterm, so aligned labels are ≈-equal.
   - This holds **inside one hom**. Across objects, see §7.

∎ modulo §7, and modulo the Steiner one-layer decomposition of §5.3 in dimension ≥ 3.

*Covers:* every chosen cell meeting (N′_S), B-3′ and (LF), so in particular the conjugated RC, N and FULL fillers that the kernel takes. It does not cover a choice that breaks B-3′, such as a partner-dependent untagged factor.

## 7. The across-object step of (LF): the argument as given fails; a repair

PR 2404 claims that **across an object** Example X cannot occur. The reason given is that interchange there is directed: h := (α ▹ g) ∗₁ (f′ ◃ β) and h′ := (f ◃ β) ∗₁ (α ▹ g′) are different cells of 𝔉, related by χ, so the form is "forced by the type".

**Why the type does not force it [argued].**
- A chosen cell S → T whose type contains a crossing in h′-form at S and in h-form at T must contain the factor χ : h′ → h somewhere.
- Under (N′) it also contains the whiskered layer of p_X, and its labels may cross the same y.
- Then there are two choices:
  - P₁ = (… χ …) ; layer_h ; suffix: χ placed before the layer, which is whiskered by h;
  - P₂ = prefix ; layer_{h′} ; (… χ …): χ placed after the layer, which is whiskered by h′.
- In a Gray-enriched 𝔉, χ is natural in its arguments **as an equation**. Sliding χ past a cell in a hom is the naturality of the interchanger, so P₁ = P₂ in 𝔉.
- **Both choices meet (N′) and B-3′**, and the layers they align are whiskered by h and by h′ respectively.
- So "aligned whiskers with equal images in 𝔉 are equal" is **false**, because Gray normal forms are not unique as lists of factors. If two heads in w and w′ place χ on different sides, that is Example X across an object.

**Repair: extend (LF) across objects with a position rule for χ.**
- Every chosen cell places each across-object interchanger **as late as possible**: after every whiskered layer it can pass by naturality. Equivalently, layers are whiskered by the source form of the crossing.
- This is a deterministic rule on the chosen cell's tree, so Proposition C applies again. Since chosen cells are the kernel's own, it costs the user nothing.
- It is met by conjugating, as in §5.1, with naturality coherences of χ. These are h-local, so B-3′ still holds.

**Owner:** "Settle what the surface may identify", who wrote PR 2404, to check §7 and fold the rule into spec §5.4.2. This thread has not changed the spec here, so that they can read it first.

## 8. Dimension 3: a search aimed at label collisions, and the position rule

*2026-12-23, at the coordinator's request.* The script is `tools/label_collision_dim3.py`. It includes T-1 of `reviews/tr-actual-choice-and-late-rule-check-2026-12-23.md` (PR 2489, which checked §§6–7).

### 8.1 What is tested

**Index.**
- top 3-cells A and B;
- 1-cell whiskers e₁ and e₂, across an object (j = 0);
- 2-cell whiskers u₁ and u₂, inside one hom (j = 1);
- user atoms K and KK. These are coherences over schemes in which index 2-cells α and β cross across an object, once for K and twice for KK, with a 3-cell variable T instantiated at a word.

**≈.** Generated by:
- (A) for top composites;
- associativity of whiskering, at j = 0 and at j = 1;
- (D₀) at j = 0 only;
- congruence inside atoms.

**P(w).** Computed from a filler rule for the chosen cells. At a whisker head, the interchanger I(p_u, X) stands either after the layer of P(X) ("late", where the layer's label is u, index cells only) or before it ("early", where the label is P(u), legs, plus a distributor at j ≥ 1). At K, χ : h′ → h stands after the layer of T ("late", label h′) or before it (label h). At KK the two χ's are ordered by the tie-break (inside-out, then left-first) or the other way.

**Rules.**
- Per scheme: late; early; and late at j = 0 with early at j = 1.
- Per occurrence, as controls: by the depth of the occurrence; by whether the argument is a composite.

**Check.** For each ≈-class, compare the top leaves, (cell, label), position by position. A mismatch is a *collision* if the two sequences become equal under γ: A = B, e₁ = e₂, u₁ = u₂ and α = β, with their legs. That is Example X.

### 8.2 Results

| Depth | Words / ≈-classes with ≥ 2 words | late | early | mixed (j=0 late, j=1 early) | control: depth | control: composite argument |
|---|---|---|---|---|---|---|
| 2 | 194 / 24 | 0 / 0 | 16 / 0 | 8 / 0 | 16 / 0 | 0 / 0 |
| 3 | 2,338 / 480 | 0 / 0 | 256 / 0 | 120 / 0 | 360 / **32** | 24 / 0 |
| 4 | 30,818 / 7,648 | **0 / 0** | 3,648 / 0 | 1,656 / 0 | 6,328 / **704** | 584 / 0 |

Each entry is label mismatches / collisions under γ.

- **The control that is known to fail does fail.** Choosing per occurrence by depth gives 704 collisions at depth 4. The first is at ((A ∗ B) ∗ KK(A)) ∗ A against A ∗ (B ∗ (KK(A) ∗ A)): the two χ's of KK come out in opposite orders, which is Example X one level up (T-1).
- **The "as late as possible" rule, chosen per scheme with the tie-break, has no mismatch at all**, not only no collision. Its labels are index cells only and are stable under (A) for whiskers.
- **"Early" chosen per scheme** has mismatches but no collisions. Its labels contain legs: P(u₁u₂), with a distributor, against P(u₁) and P(u₂) separately. Legs are tags, so γ never makes such labels equal, and the pairs never enter (Red_S). But Proposition C's label step then needs (A) for whiskers by leg composites, which the late rule avoids. So **"late" is the right choice, not just one admissible one.**
- **What the search shows, and what it does not.** It confirms that any per-scheme choice avoids collisions in this model, and that per-occurrence choices do not. The model is symbolic: labels are records, and the chosen cells' factor lists are given by the rule, not computed in 𝔉.

### 8.3 Why per scheme is what matters

P is defined by P(coh_{Q,B}[γ]) := Π(Q, B)[Cone(γ)]. In the current ≈, two different atoms are related only through clause (ii), which takes them to 1. So aligned heads of w and w′ are either instances of the same scheme or word formers at disk schemes. In both cases a choice made **per scheme, then substituted**, gives the same chosen cell at aligned heads. Labels can then differ only by ≈ in the substitution. Collisions come from choices that depend on the occurrence. That is what the controls do.

This also corrects §7's way of putting it, "if two heads in w and w′ place χ on different sides". In the kernel, as it now chooses, aligned heads share a scheme, so this cannot happen. The position rule is needed where the choice is not per scheme. It is also needed to keep labels index-only (§8.2), which a per-scheme "early" choice does not do. PR 2489 found that Theorem G uses the rule only generically, before γ is put in.

### 8.4 The rule, stated for either chooser (S99)

S99 may move the choice of fillers from the kernel to the elaborator, which displays them in the index. Stated as a property of the filler, not of an algorithm, the rule is:

> **(Fill).** Every filler that the kernel or the elaborator inserts for a coherence head coh_{Q,B} is a function of the scheme (Q, B) alone. It is chosen once, and each occurrence uses its substitution instance; it is never chosen per occurrence. Within it:
> 1. **(LF)** every intra-hom side-by-side pasting is linearized left-first;
> 2. **(Late)** every across-object interchanger stands after every whiskered layer it can pass by naturality, so layers are whiskered by the source form;
> 3. **(T-1)** two interchangers that would both stand last are ordered inside-out, then left-first.
>
> For the co-shapes defined by O, read 1–3 through O.

*Checking it.*
- For a kernel choice, (Fill) is a fact about the chosen-cell algorithm.
- For an elaborator choice, the displayed fillers make (Fill) a syntactic check on the elaborated index. Two occurrences of one scheme must show equal fillers up to substitution, and each filler's factor list must satisfy 1–3.
- The conjugation that brings a filler to form 1–3 is a cell one dimension up that reorders factors. It is not a new factor, so B-3′ does not enter (PR 2489).

**Owners.**
- Folding (Fill) into spec §5.4.2, and into S99's surface argument: "Settle what the surface may identify". They can read this note, since they cannot message until 10:45 UTC.
- A search in 𝔉 itself, rather than in this symbolic model: this thread, if wanted. Without it, the rule rests on §8.3's argument.

## 9. Reading of `layer-decomposition.md` (Theorem L, PR 2512), and what it needs

*2026-12-23, by this thread, at the coordinator's request. That note proves the decomposition that §5.3 left to check. Here I read it as its first reader, and ask what it needs from the filler choice.*

### 9.1 Verdict

**Theorem L holds as argued, for Tr_n and coTr_n, in every index dimension.** It needs from the choice only that every φ_i is fixed **once per (h, e)** (§2, step 3), which is the per-scheme property of §8.3. Nothing in the proof needs "as late as possible". The three reader items are below, with one precision on item 1 and one gap noted on item 3.

### 9.2 Reader items

1. **Top words** (§1).
   - *One shape generator per word.* Every shape generator of Tr_n starts at the apex c. This includes the modification-level ones over higher cells e of Dⁿ, since they are cells of homs out of c. No index cell touches c. So a word in a hom out of c has exactly one shape generator, as its first letter. For coTr_n read everything backwards: every shape generator ends at c. This holds in L's conventions, because coTr_n's decoration N(v, l) is typed by T_{m,l} into the apex (spec §5.4.3). ✓
   - *No lower e′.* The value over e lives over the closure of e, and its top chain is C(h) ⊗ e in hom-degree N. A word z_{e′,s} ⊗ ρ with e′ < e would need |s| + Σ|ρ| = N − l + (l − l′) > N − l. No cell of the scheme over that part has that dimension, because the top chain of h already uses the top cells of h. ✓
   - *Precision.* The claim that the top chain is "the canonical image" relies on S(Q) being homwise coherent (parallel cells equal in 𝔉). Coherence makes the image a function of the type, so it is right for pasting Q. It should cite that, not only Steiner freeness: in a free ω-category with N-cycles, parallel cells can differ in top chain. *Suggested wording:* "S(Q) is homwise strong Steiner, hence coherent (spec §5.4.3), so the 𝔉-image of Π(h, e) is fixed by its type."
2. **Step 3, when faces differ in several dimensions.** The φ_i are chosen by HSS from dimension 0 up. Each comparison in dimension d is a pure cell with identity image over S(Q), whiskered onto the higher ones. HSS gives a contractible space of such cells at each level (Theorem HSS over homwise strong Steiner contexts), so the choices compose. They are made once per (h, e). ✓ *This is the only place where the choice enters.*
3. **(Unit) for the layer z_{e,f} ⊗ X with l ≥ 1.** *Withdrawn (2026-12-23): the author showed it false as written. At X := 1 the ends still contain I(p, 1) and I(q, 1) for faces p and q of z_{e,f}, and these are not ≈ 1 (`layer-decomposition.md` §3, with a sketched repair). The text below is kept for the record.* The argument of §3 is written for the cone, l = 0. For l ≥ 1 the layer is a Gray generator over e ⊗ f ⊗ X. At X := 1 its ends are whiskerings of z_{e,f} by the unit and of the unit by the faces of z_{e,f}, now also by the faces of e. Each of these is a binary whiskering, so (U) applies to each one separately. The argument goes through, with the faces of e added to the faces of z_{e,f}. *I have not checked the typing of the l ≥ 1 binary whiskerings in L.* That is left open (owner below).

### 9.3 Is "as late as possible" needed beyond convenience? **No.**

By Theorem L's table, **only one family of heads has a choice of layer order**: the left whisker f ◃ X by a 1-cell, which has the two layers z_{e,f} ⊗ X and z_{e,X}. Every other word head has one layer, or none. Heads of coherence type with degenerate image have none. A Gray interchanger χ_{α,β} has one, since its top chain α ⊗ β gives the single word z_{e,α} ⊗ β.

So **any per-scheme order** is uniform across every head where a choice exists, and (Red_S) needs nothing more:
- *Same instance at aligned nodes.* With the order fixed per scheme, the factor lists agree.
- *Regrouped instances, f₁ ◃ (f₂ ◃ X) against (f₁f₂) ◃ X, and f ◃ (X ∗ Y) against (f ◃ X) ∗ (f ◃ Y).* The top leaf z_{e,X} has the same label under either order:
  - with the f-layer late, the label is f, or f₁f₂, which is ≈ to f₁ then f₂ by (A);
  - with it early, the label is the apex-side leg at the source object, which is fixed by the object.

  The f-layers themselves differ between the groupings. They are the factors that (b) of PR 2473 sends to the comparison over S_h.

**Corrections to §8.**
- The "early at j = 1" rule in the search has no counterpart in the kernel. A whisker b ∗ⱼ X with j ≥ 1 has a single layer, and its interchanger has identity image, so it is one of the φ_i. In the search, early labels at j ≥ 1 carried a distributor, and that is what produced the mismatches of the per-scheme "early" and "mixed" rules. The mismatches are artefacts of the model.
- At j = 0, the early label is the apex-side leg, not P(u). So a per-scheme early rule would also pass.
- §8.2's conclusion that "late is the right choice, not just one admissible one" is withdrawn. **Late is a convenience.** It keeps labels index-only, which makes Proposition C's label step read directly.
- **What remains is (Fill) without (Late):** fillers are functions of the scheme, with (LF) for the raw whiskers of the layers, which Theorem L §3 allows.
- **(T-1)** is moot for word heads, since none has two crossing layers. It is kept as a harmless tie-break for any head of coherence type with more than one crossing word, should one be admitted.

### 9.4 What this closes

- **(N′_S) for Tr_n and coTr_n, in every index dimension:** argued (Theorem L), and read once here. It rests on the per-scheme choice of the φ_i and of the order of the f-layers.
- **Theorem G's inputs:**
  - all argued;
  - Proposition C is with "Verify coherence for homwise Steiner diagrams";
  - the typing at item 3 is open.

| Item | Owner |
|---|---|
| Typing of the binary whiskerings in (Unit) for l ≥ 1 (§9.2 item 3) | this thread |
| Item 1's wording, citing coherence for the canonical image | "Verify coherence for homwise Steiner diagrams" (author of the note) |
| (Fill) without (Late) in spec §5.4.2 | "Settle what the surface may identify" |

## 10. The dimension-3 search against (CL) (`matching-of-chosen-cells.md`, PR 2525)

*2026-12-23.* The script `tools/label_collision_dim3.py` now gives K and KK a type syntax b ∈ {B1, B2}, with B1 ≈ B2. So coh_{Q,B1} and coh_{Q,B2} are ≈ by congruence although they are **different schemes**.

Results at depth 3: 3,910 words, 1,300 ≈-classes with ≥ 2 words. Each entry is label mismatches / collisions under γ.

| Rule | Mismatches / collisions |
|---|---|
| (CL) at coherence heads, early at word heads | 256 / **0** |
| (CL) at coherence heads, mixed at word heads | 120 / **0** |
| late everywhere | 0 / 0 |
| **control: one filler per scheme (Q, B), not per ≈-class** | 948 / **948** |
| control: by depth of occurrence | 360 / 32 |

Depth 4 did not finish within 10 minutes.

- **(CL) alone gives no collisions, whatever the word heads do.** The mismatches left at word heads come from the model's j ≥ 1 "early" labels. Those are artefacts, as §9.3 explains: Theorem L gives such heads a single layer. This agrees with Lemma 2 of `matching-of-chosen-cells.md`, that word heads need no convention.
- **Correction to §8.3 and (Fill).** "Per scheme" is **not** enough. Heads coh_{Q,B} and coh_{Q,B′} with B ≈ B′ are ≈-related schemes, and choosing their fillers separately gives 948 collisions. **The condition needed is (CL): one middle part for each ≈-class of heads.**
- **So (Fill) should read:** fillers are chosen per ≈-class of heads, as in (CL). (LF), (Late) and (T-1) are then not needed for Theorem G. They remain one admissible way to choose the word heads.
- **The spec can drop those conventions**, provided (CL) is stated, subject to the reading of `matching-of-chosen-cells.md` by "Check kernel derivations and research answers".
