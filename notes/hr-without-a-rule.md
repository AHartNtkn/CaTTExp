# (HR) without (SLOT-coh⊗): the comparison cells as a meta-operation (S96)

*2026-12-23, thread "Settle chapter 8's multimap judgment" (ledger S96). Asked by `reviews/kernel-smuggling-review-2026-12-22.md` §2, item 5: (SLOT-coh⊗) is a kernel rule whose only known use is the canonicity proof. Can the span translation get its comparison cells (HR) without a kernel rule? Argument level, by hand, unchecked.*

## 0. Result

> **Settled 2026-12-23.** The span translation builds every (HR) cell it needs from (SLOT-coh)'s bare and combined forms, (CYL-ind) with comp, and CaTT's `coh` (§§2–2.7). This covers the shapes [1], [1]ⁿ, Λ and [2], with `inv` and directed cells in Π. It was checked independently, with repairs W-1, W-2 and X-1, which are written in as §2.7 (`reviews/hr-without-a-rule-check-2026-12-23.md` §§6–7). **(SLOT-coh⊗) is removed from the kernel** (spec §8.1 and the sheet §8). No outbox prompt is needed, and the draft outbox prompt on admissibility of (SLOT-coh) coherence is withdrawn. Claim H in general (§3) is a question that nothing depends on.

The text below was written in the order the work was done. §0's first version said the rule should stay until Claim H was settled. That is superseded.

## 1. What the translation needs at a head

Write t↑ for the span translation of a term t at J = [1] (`kernel-soundness.md` §30, route (B)). For a map term t : X → Y over Γ, t↑ over Γ↑ consists of t₀, t₁ and an `inv` square S_t : t₁ ∘ e_X ⇒ e_Y ∘ t₀. For a cell c : s ⇒ t, it consists of c₀, c₁ and the `inv` comparison

  HR_c : (c₁ ◃ e) ; S_t ⇛ S_s ; (e ▹ c₀).

t↑ is defined by recursion on t:
- *variables:* the data of Γ↑ (copies, legs, squares, fillers);
- *list objects and the slot action ⟪L, t, R⟫:* S is built from S_L, S_t and S_R by whiskering and `nest`. HR is built from §2.4's naturality of the slot action in `inv` cells, which are base heads, substituted at the squares;
- *CaTT's `coh`:* the naturality construction of arXiv:2501.11620, inside one hom. It is a meta-operation over CaTT and needs no rule;
- *a head h = coh^mm_{Π,A}[σ] of (SLOT-coh):* h↑ := HR_h[σ↑]. Here HR_h is a term over Cyl(Π) = Π ⊗ [1] with the (HR) boundary. **This is the only case that needs a rule.** Today it is the (SLOT-coh⊗) head over Π ⊗ [1].

(S) is strict when HR_h is one fixed term over the generic context Cyl(Π), whatever it is built from. (E) is strict because the boundary of HR_h is, by construction, h₀, h₁ and the S's of its faces. Iterates [1]ⁿ (item 14) are (–)↑ applied to the terms (–)↑ returns. Λ (item 13) is two legs, and [2] (item 15) is the composition law of the cylinders, as in arXiv:2501.11620 §§5–6, where the composition of cylinders is itself built by the meta-operation.

So S96 reduces to this: **is the (HR) boundary over Cyl(Π) filled by a term built from base heads?** Then, for iterates, the same question over cylinders of base contexts with `inv` cells of every dimension.

## 2. The smallest case, by hand

**Π = (x, y, f : (x ▸ y)).** Let h = ρ_f : f · 1_x ⇒ f be the right unit law, a bare head. Cyl(Π) has x₀, x₁, y₀, y₁, e_x, e_y, f₀, f₁ and s_f : f₁ ∘ e_x ⇒ e_y ∘ f₀. The squares are:
- S_f = s_f;
- S_{f·1} : (f₁ · 1) ∘ e_x ⇒ e_y ∘ (f₀ · 1). It is the paste of `nest`, f₁ ∘ (the unit comparison 1 ∘ e_x ⇒ e_x ∘ 1), `nest`⁻¹, s_f · 1 and `nest`.

The (HR) boundary is (ρ₁ ◃ e) ; s_f ⇛ S_{f·1} ; (e ▹ ρ₀), a 3-cell in the hom (x₀ ▸ y₁). It is filled by a paste of three base heads:
1. **N, naturality of the unitor in an `inv` cell** (§2.4, listed among its instances). It is taken over Π_N = (x₀, y₁, a, b : (x₀ ▸ y₁), p : a ⇒ b `inv`), with type (p · 1) ; ρ_b ⇛ ρ_a ; p, and substituted at a := f₁ ∘ e_x, b := e_y ∘ f₀, p := s_f. The substitution is into a base context, so the squares' composite boundaries do no harm.
2. **B₁, a bare head over (x₀, x₁, y₁, e_x, f₁).** It relates ρ_{f₁} ◃ e_x to the paste of `nest`, f₁ ∘ (unit comparison), `nest`⁻¹ and ρ_{f₁ ∘ e_x}. Both lowest maps are (f₁ · 1) ∘ e_x, every variable occurs, and the side condition of §2.2 holds.
3. **B₂, a bare head over (x₀, y₀, y₁, f₀, e_y).** It relates ρ_{e_y ∘ f₀} to `nest` ; (e_y ▹ ρ₀).

Composing B₁, N[τ] and B₂⁻¹ with CaTT's `coh` in the hom gives HR_ρ. No head over Cyl(Π) is used, and nothing is circular: N, B₁ and B₂ are heads over base contexts, and the squares enter only as arguments.

**The pattern.** The two faces of an (HR) boundary are two rewriting paths of the same normal form in the cylinder's rewriting system (`slot-coherence.md` §2.5). That system is orthogonal, and by the cube collapse of the researchers' answer (`conjectures/answered/planar-operad-squier-branchings-2026-12-22.md` §5), two such paths differ only by:
- (P1) commuting two independent redexes, which is interchange of two `inv` cells in disjoint slots, a §2.4 head over two node classes;
- (P2) moving a redex past a structural cell (`nest`, `unit`, `swap`), which is that cell's naturality in an `inv` cell, a §2.4 head;
- (P3) structural coherences among themselves, which are bare heads.

Each move is a base head substituted at squares, as in the example. Chaining the moves with CaTT's `coh` fills the boundary.
- *Π with `inv` 2-cells α.* The cylinder adds fillers σ_α. These are variables of Γ↑ and enter as data.
- *Directed spine cells.* ⟪L, α⟫↑ needs the Gray tile of the `inv` square s_L against the directed α (item 9). That is a combined-form head (§2.3 with §2.4), and it is base.

**What the pattern does not yet show.** Two things are not shown. First, that the moves suffice at every dimension, that is, for (HR) of a d-cell head over a Π with `inv` cells up to dimension d. Second, that chaining strict equalities lifts to weak cells when the context has cells between composites. At dimension 3 the lift is a finite chain of moves. At higher dimension, the next (HR) (item 14) needs cells between two such chains, and those chains are not one head over one base context. This is exactly Claim H.

## 2.1 Is the span translation needed at all? Yes

Canonicity, through (CYL-ind) and C5⁺, reads Theorem R in Gl^J at cube shapes (`kernel-soundness.md` §46.3, and row (CYL-ind) of §50). In Gl^J the syntactic component of a glued J-diagram is the span translation of the term (§47.1 item 4). For a (SLOT-coh) head, §57 step 3 takes exactly that, with (SLOT-coh⊗)'s P_{Π⊗K} for the tensored heads. A J-diagram in the syntax at J = [1] that carries a head h has a transition, and that transition is the cell HR_h. So the gluing does not avoid (HR): it uses the translation for its syntactic side. (SLOT-coh⊗) can leave only when the translation builds HR_h some other way, as below.

## 2.2 One binary node with a unit

**Π = (x, m : (x, x ▸ x)).** Let h = λ_m : m ∘ ⟪1_x, 1_x⟫ ⇒ m, the unit law in both slots. Cyl(Π) has x₀, x₁, e, m₀, m₁ and s_m : m₁ ∘ ⟪e, e⟫ ⇒ e ∘ m₀. The square of the source, S_{m⟪1,1⟫}, is the paste of `nest`, m₁ ∘ ⟪u, u⟫, `nest`⁻¹, s_m ∘ ⟪1, 1⟫ and `nest`, where u : 1 ∘ e ⇒ e ∘ 1 is the unit comparison. The (HR) boundary is filled by a paste of three base heads, exactly as in §2:
1. *N:* naturality of λ in an `inv` cell p : a ⇒ b between two nodes a, b : (x₀, x₀ ▸ x₁), substituted at p := s_m.
2. *B₁:* a bare head over (x₀, x₁, e, m₁), relating λ_{m₁} ◃ ⟪e, e⟫ with `nest` ; m₁ ∘ ⟪u, u⟫ ; `nest`⁻¹ ; λ_{m₁∘⟪e,e⟫}.
   - The context uses e twice. The bare form asks for no linearity.
   - The interchange of the two u's lies inside B₁.
3. *B₂:* a bare head over (x₀, x₁, m₀, e), relating λ_{e∘m₀} with `nest` ; (e ▹ λ_{m₀}).

## 2.3 Two nodes sharing an edge, and every bare head: the sweep

**Π = (x, y, z, f : (x ▸ y), g : (y ▸ z)).** This case shows the general pattern. Order the nodes so that every node comes after the nodes that produce its inputs, here f then g. For 0 ≤ i ≤ k, the cut σ_i is the substitution of Π into Cyl(Π) that:
- sends the first i nodes to their copy 0, and the others to copy 1;
- sends an object to copy 0 if its producer is among the first i nodes or it is an input of Π, and to copy 1 otherwise;
- sends a node whose inputs are at copy 0 and whose output is at copy 1 to f₁ ∘ ⟪e, …, e⟫, with e at those inputs;
- sends the root's output to copy 1, with e after it, at i = k.

Then h[σ₀] is h₁ with the e's pushed into its leaves, and h[σ_k] is e ▹ h₀ up to reassociation.

**One step, i → i + 1, at the node f = f_{i+1} with output y.** The cut τ_i is σ_i except at f, where it is e_y ∘ f₀, with y still at copy 1.
- *N_i : σ_i → τ_i* is the naturality of h in an `inv` cell at the node f: over Π + (f′, p : f ⇒ f′), the cell h ; t⟨p⟩ ⇛ s⟨p⟩ ; h[f := f′]. This is a §2.4 head, since its lowest maps collapse to one forest and every class occurs. It is substituted at f ↦ f₁ ∘ ⟪e⟫, f′ ↦ e_y ∘ f₀, p ↦ s_f, and at σ_i elsewhere.
- *R_i : τ_i → σ_{i+1}* moves e_y from after f₀ to before g's input. Both are substitutions into the *bare* part of Cyl(Π) (the copies and the e's, without the squares). So h[τ_i] ⇛ ν_s ; h[σ_{i+1}] ; ν_t⁻¹ is a bare head, where ν is the bare reassociation.

HR_h is B₁, then N₁ R₁ ⋯ N_k R_k, then B₂, composed with CaTT's `coh` in the hom. B₁ and B₂ are bare heads as in §2. It remains to compare the faces with S_s and S_t, which are defined by recursion on the map terms s and t. S_s and the sweep's paste of squares on s are two pastes of the same squares. They differ by the order of independent squares and by structural cells. So they are joined by interchange heads (two `inv` cells in disjoint slots, §2.4) and by naturality of `nest` in an `inv` cell (§2.4), both substituted at the squares. The comparison goes by induction on s. Map terms contain no (SLOT-coh) heads, which have dimension ≥ 2.

**Every dimension.** For a d-cell head h, the same recipe applies one level up:
- N_i(h) is a §2.4 head whose boundary is the N_i of h's faces;
- B(h) and R(h) are bare heads whose boundaries are those of h's faces.

So HR_h exists for **every bare head at J = [1], in every dimension**, with boundary HR of its faces. HR_h is one fixed term over the generic Cyl(Π), so (S) and (E) are strict (§1). *Argument level, by hand, unchecked.*

## 2.4 Contexts with `inv` cells: contraction by (CYL-ind)

This answers a question from `kernel-without-marks.md` §7 (S101).

**The §2.4 form follows from the bare form and (CYL-ind).** Let Π have `inv` cells between nodes, forming pasting contexts. A pasting context is built by steps, each adding a fresh target y and a cell c : x → y. So each cell, with its target, is a based path (y, c) from x. (CYL-ind) at one entry (spec §3.9) contracts it: to give a term of A over (…, y, c), it is enough to give one of A[y := x, c := 1] over the context without them. Contracting the entries in reverse order leaves the bare node part, and A[…] is then a bare type, whose terms may contain identity cells (`coh`). So:
- every §2.4 head is ind applied to a bare head;
- the result carries the bare head's mark, by "ind carries every mark of d";
- two parallel results are joined, by the same contraction applied to the joining type;
- the rest of the context stays planar: contraction identifies a node with an earlier node of the same arity, and no slot changes.

*Linearity.* In the combined form with directed spine cells, a type that uses both x and y would use x twice after the contraction. This does no harm if linearity is read on the collapsed context, where x and y are already one class, as §2.3 combined with §2.4 collapses them. I have not checked that §2.3's text says this. **To check.**

**(SLOT-coh⊗)'s `inv` generators.**
- *Copies c₀, c₁ of an `inv` cell c.* These have free targets, so they contract.
- *Fillers σ_c over an `inv` cell c.* After c₀ and c₁ are contracted, σ_c : s_g ; 1 ⇛ 1 ; s_h relates two parallel squares, and s_h is a variable. So (s_h, σ_c) contracts as a cell up to unitors, which is the one-entry form of (CYL-ind).
- *The squares s_f.* These do **not** contract, since both ends are composites. That is why the sweep is needed.
- *The fillers of a directed cell β.* These do not contract either: β₀ and β₁ are not `inv`.
- *Shape generators.* At J = [2], the composite leg e″ and its `inv` cell e″ ≅ e′ ∘ e contract (e″ is free). So do the squares of e″ with their fillers to pastes of the squares of e and e′.

**What this gives.** At J = [1], every (HR) cell over a Π with `inv` cells (no directed ones) is built from bare (SLOT-coh) heads, (CYL-ind) and CaTT's `coh`:
- contract Cyl(Π)'s copies and fillers to the bare cylinder;
- sweep;
- contract each N_i, a §2.4 head, to a bare head.

Iterates [1]ⁿ apply the translation to these terms. That needs the translation of `ind` (CYL-ind's own Theorem R case, `kernel-soundness.md` §46.3), the sweep for the bare heads inside, and contraction again. Λ is two legs. At [2], contraction reduces everything to two legs. The composition law (§41.2 item 15) is then the comparison of the sweep along e′ ∘ e with the paste of the two sweeps. That comparison is by interchange, as in §2.3, and I have not written it out.

**Still open.**
1. Directed spine cells. Their fillers σ_β are `inv` cells between composites over directed copies, and they neither contract nor fall under §2.4. The (HR) cells for ⟪L, α⟫ (item 11) need a directed sweep step: the Gray tile of an `inv` square against a directed cell, which is a combined-form head. This is the directed part of the slot side of (Syn-Pair) (`reviews/kernel-soundness-57-check-2026-12-23.md` W3–W4).
2. The [2] comparison above.
3. An independent check of §§2.3–2.4.

If 1 and 2 close, (SLOT-coh⊗) can leave the kernel without Claim H. So can the §2.4 clause, which becomes derivable from the bare form with (CYL-ind). Claim H then remains as the general question for the outbox, not as an input.

## 2.5 H-2 written out: the critical branchings at [1]ⁿ

This follows `reviews/hr-without-a-rule-check-2026-12-23.md` §2, condition H-2. By §2.4, the `inv` cells of Π and their copies and fillers contract by (CYL-ind). So it is enough to treat a bare Π.

**The system at [1]ⁿ.** Corners are c ∈ {0, 1}ⁿ, and directions are i = 1…n.
- *Legs:* e^i_{x,c} : x_c → x_{c+i}, for each object x and each corner c with c_i = 0.
- *Leg squares:* q^{ij}_{x,c} for i < j, an `inv` 2-cell e^j ∘ e^i ⇒ e^i ∘ e^j around the face {c, c+i, c+j, c+i+j}. These are the generators (x, j) of the Leibniz product, with j a 2-face of [1]ⁿ.
- *Node squares:* s^i_{f,c} : f_{c+i} ∘ ⟪e^i, …, e^i⟫ ⇒ e^i ∘ f_c.
- *Higher generators:* the generators of dimension ≥ 3, (f, j_K) and (x, j_K) for faces K of the cube.

Rules are oriented as written. Order legs by direction, and corners lexicographically. Then the lexicographic path order with f_c > e^i for all f, c, i, and e^j > e^i for j > i, orients every rule, so the system terminates.

**The critical pairs.** Left sides are f_{c+i} with e^i at every input, and e^j ∘ e^i with i < j. Two left sides overlap only in three ways:
1. *A nullary node, two directions.* f_{c+i+j} is the whole left side of both s^i and s^j. The two rewrites end at e^i ∘ e^j ∘ f_c and e^j ∘ e^i ∘ f_c, and q^{ij} at the output joins them.
2. *A node square against a leg square at one input.* The left side of s^j at f_{c+i+j} has e^j at an input. If that e^j sits over an e^i, it is also the root of q^{ij}'s left side.
   - One way: s^j, then s^i at f_{c+j}, then q^{ij} at the output.
   - The other way: q^{ij} at this input, and at the other inputs, which are independent of each other. Then `nest` exposes f_{c+i+j} ∘ ⟪e^i, …⟫, and s^i and s^j follow.
   - Both ways end at e^i ∘ e^j ∘ f_c.
   - The pairs at the different inputs of one node are resolved by one filler, whiskered, and by interchange with the independent q's.
3. *Two leg squares, at n ≥ 3.* e^k ∘ e^j ∘ e^i with i < j < k: q^{jk} at the root against q^{ij} below. This is the Gray cube of legs (the Yang–Baxter-like hexagon of three directions).

Nothing else overlaps:
- s^i and s^j at one node of arity ≥ 1 cannot both be at the root, because an input carries one leg;
- two node squares meet only through a leg, which is case 2;
- the system is left-linear, because leaves are positional.

**The fillers are generators.** Each critical pair is filled by a generator of dimension 3:
- cases 1 and 2 by (f, j) for the 2-face j = {i, j} at the corner;
- case 3 by (x, j_{ijk}).

The boundary of (f, j) is the Leibniz formula ∂f ⊗ j ∪ f ⊗ ∂j. Here ∂j consists of the four legs and q^{ij}, and f ⊗ ∂j consists of the four squares s^i, s^j at the two corners. That is the boundary of the resolution of case 1 or 2. At k-fold branchings, the critical k-branching at f over k directions K is filled by (f, j_K), and at x by (x, j_K) with |K| = k + 1. Its sphere is the union of the lower critical branchings, and those lower branchings are the faces of the cube K. The Leibniz boundary is exactly that union. *Checked by hand at k = 2. At k ≥ 3 it is argued from the Leibniz formula.*

**So H-2 holds in this form.** At [1]ⁿ the system is convergent, but not orthogonal. Its critical branchings, at every level, are filled by generators of Π ⊗ [1]ⁿ, which are variables of Γ↑. The critical-branching form of the answered result (`conjectures/answered/planar-operad-squier-branchings-2026-12-22.md`, Q2, checked) then gives a collapsible complex. Its cells are:
- cubes of independent moves, which are base heads over generic schemes;
- the generator fillers, whiskered.

The reader's induction (check §2, steps 1–5) applies with "orthogonal" replaced by this.

**Independent cross-check.** The closed formula P_{Π⊗J} ≃ P_Π × |J|^⊔ (`kernel-soundness.md` §41.3) says that O⟨Π ⊗ [1]ⁿ⟩ is discrete. By the comparison theorem (Q1 of the answered result), F_str⟨Π ⊗ [1]ⁿ⟩ is then acyclic in dimensions ≥ 2. So no further filler can be needed. This confirms the list above without using it.

## 2.6 The N-cells by (CYL-ind) on a telescope; directed spine cells; the composite leg

**The N-cells need neither §2.4 nor a contraction of squares.** Take N_i over its *generic scheme*, as in `reviews/hr-without-a-rule-check-2026-12-23.md` §2.
- Let δ = (f, k₁, …, β₁, …) be the node f, together with the nodes and cells of Π that f's cells reach. The cells may be directed.
- Take a second copy δ′ and an `inv` cylinder c : δ ⇝ δ′. Its components are p_f : f ⇒ f′ and p_k : k ⇒ k′, and an `inv` filler Σ_β : p_f ; β′ ⇛ β ; p_k for each cell β : f ⇒ k.
- This is exactly the telescope form of (CYL-ind) (spec §3.9): a cylinder of substitutions all of whose cells are `inv`. The entries β′ may be directed, since an entry carries its own marks and none is asked of β′.
- N_i's type over Γ, E_δ is the naturality h ; t⟨c⟩ ⇛ s⟨c⟩ ; h[δ′]. At (δ, 1) it is h ; t⟨1⟩ ⇛ s⟨1⟩ ; h, which unit coherences fill.
- So N_i := ind(A; d; δ′, c), substituted afterwards at f ↦ f₁ ∘ ⟪e⟫, f′ ↦ e ∘ f₀, p_f ↦ s_f, β ↦ β₁ ◃ e, β′ ↦ e ▹ β₀ and Σ_β ↦ σ_β. The type of σ_β, s ; (e ▹ β₀) ⇛ (β₁ ◃ e) ; s, is Σ_β's at this substitution.

**Directed spine cells (open item 1 of §2.4).** With N_i as above, the only other moves are R_i and B₁, B₂.
- *R_i.* τ_i and σ_{i+1} are two substitutions of Π into one context Π_i⁺. That context is Π with a unary node e_y inserted on the wire y, and it keeps Π's directed cells on the same nodes.
  - Π_i⁺ is linear when Π is.
  - A spine node of Π is still a spine node: e is unary, so its one slot is the last.
  - So Π_i⁺ is a context of the combined form.
  - R_i : h[τ_i] ⇛ ν ; h[σ_{i+1}] ; ν⁻¹ has two lowest maps with one image in the Gray device 𝔉_mm(Π_i⁺). Moving e_y across a wire is a strict equality of forests, and h's directed part is the same cell on both sides. So R_i is a coherence-case head, and it is `inv`.
- *B₁ and B₂* are the same with e at the leaves or at the root.

So HR_h exists for operation-case heads such as ⟪L, α⟫ (§41.2 item 11) as well, built from combined-form heads and (CYL-ind). At iterates, the Gray tiles of item 9 are critical branchings of §2.5 with a directed cell as data at a fixed position (H-3 of the check). The directed cell is never rewritten, so the list of §2.5 is unchanged.

**The composite leg at [2] (open item 2).** Contract e″ together with e″ ≅ e′ ∘ e, and each square of e″ together with its filler to the paste of the squares of e and e′ (§2.4). The cylinder along the composite leg is then literally the pasted cylinder. The composition law (§41.2 item 15) relates two things:
- the sweep along e′ ∘ e, whose N-cells are ind at the pasted cylinder c ; c′;
- the paste of the two sweeps, whose N-cells are ind at c and then at c′.

These are joined by (CYL-ind) once more. Over the generic scheme with c and c′, contract c′ and then c. At (δ, 1, 1), both sides reduce to ind at identity cylinders, and comp(A; d) : ind(A; d; δ, 1) → d, an `inv` cell, joins each to d. The R-cells of the two sweeps differ by interchange with the N-cells, through bare heads as in §2.3.

**Where S96 stands.**
- Every (HR) cell that the translation uses is built from bare and combined-form (SLOT-coh) heads, (CYL-ind) with comp, and CaTT's `coh`. That covers [1], [1]ⁿ, Λ and [2], with or without `inv` and directed cells in Π.
- So **(SLOT-coh⊗) is not needed by canonicity**, and the §2.4 clause is derivable from the bare form with (CYL-ind) (§2.4).
- Both claims are at argument level, by hand. They need an independent check of §§2.3–2.6 before the rule leaves the spec. The check of §2 and of the induction (PR 2544) covers part of this.
- The (CYL-ind) side conditions hold here. The motives contain no gap marks depending on δ′, and the cylinders are `inv`.
- One dependency is new: the translation of ind terms at cube shapes, which is (CYL-ind)'s own row (`kernel-soundness.md` §46.3).

## 2.7 Repairs from the check (W-1, W-2, X-1)

**W-1. Repeated colours.** The cuts σ_i of §2.3 are substitutions on colours. They do not exist when one colour sits at two heights:
- a looped node f : (x ▸ x);
- a colour with two producers, or with a producer and a use as an input of Π.

*Repair.* Run the sweep over **edge-linearized stage contexts**. Stage i is the context Π_i whose colours are the wires of Π, not its objects: each wire gets its own colour, at copy 0 below the cut and copy 1 above it. Π_i carries the substitution of Π into it that sends each object to the colour of the wire in question. At the intermediate stages the heads are mixed, with some nodes at copy 0 and some at copy 1, each over its own wire colours. This is well defined, because a wire has one producer and one consumer. B₁ and B₂ use no σ: they are bare heads over the two ends, and they need no repair.

**X-1. The e of Π_i⁺ needs a fresh colour.** In R_i, the inserted e_y is a node y₀ → y₁ between two fresh wire colours. τ_i and σ_{i+1} then agree on Π_i⁺ exactly when y labels one wire. For a linear Π, which every combined-form Π with directed cells is, this is automatic. Otherwise W-1's edge-linearization supplies it.

**W-2. Nodes of arity ≥ 2 at [1]ⁿ.** At a node f with m ≥ 2 inputs, the critical branching of case 2 of §2.5 is (m+1)-fold: {s^j_f, q₁, …, q_m}, with one leg square at each input.
- The generator (f, j) fills it once the q's are taken in one order.
- Two readings of (f, j) that take the q's in different orders need a degree-4 filler between them.
- That filler is a base head over the disk scheme: the disk Σ standing for (f, j), and the interchange cubes of the q's at disjoint inputs. Its cells are disjoint disks over distinct nodes, so §2.4's test accepts it, or the bare test after contraction.
- The other higher fillers of §2.5 are unchanged.

## 2.8 The §2.4 clause ("`inv` cells in any slot"): derivable when its heads sit at cell variables, and not shown at coherences

This settles W-3 of the check and extends `kernel-without-marks-rules.md` Claim 4.1 beyond types with bare heads.

**W-3: linearity is read on the collapsed context, and the text already forces this.** §2.3 says that a node "carries a pasting context of L-cells in its hom". So a directed cell α : f ⇒ f′ does not make f and f′ two nodes that read the same wires: the hom's pasting context is one vertex of the multigraph. Otherwise ⟪L, α⟫, the first instance listed there, would not be linear. The combined form collapses the `inv` nodes in the same way. So "each node and each wire is used once" is a condition on the graph whose vertices are the homs' pasting contexts, `inv` and directed together. The contraction below replaces each `inv` class by one representative node, and that graph is unchanged. So contraction keeps a combined-form context linear, and every spine node stays a spine node. *Text change:* §2.3 now says this in one sentence.

**The derivation, by induction on nested heads.** Let A be any type over Π that the §2.4 form, or the combined form, accepts. A's subterms may contain heads of the §2.4 form over other contexts Π′, for instance the slot action of a cell in a non-last slot, W(α) = f ∘ ⟪L, α, R⟫, as in the pentagon. Induct on the nesting depth of such heads.
1. *Inner heads first.* By induction, every §2.4 head inside A is replaced by its derived term ind(A′; d′; δ′, c′), with d′ a bare head. Call the result A†. The replacement is a well-formed type, because the derived term has the type of the head.
2. *Contract Π's `inv` cells* in groups, the last first, as in Claim 4.1. Each group is a based path with a free target. What is left to give is a term of A†₀ := A†[y ↦ x, c ↦ 1, …] over Π₀. Here Π₀ is the collapsed context, with one node per class.
3. *Remove the identity cylinders.* In A†₀ each inner derived term has become ind(A′; d′; δ, 1), at the identity cylinder. comp(A′; d′) : ind(A′; d′; δ, 1) → d′ is an `inv` cell, so (CYL-ind) at one entry transports along it:
   - the motive is A†₀ with that occurrence abstracted as a variable b;
   - the entry is a := d′, with b := ind(…, δ, 1) and c := comp⁻¹;
   - the motive may mention ind at variables, and its cylinder is `inv`.

   Doing this at every occurrence leaves A†₀′, in which each inner head is its bare head d′.
4. *The bare rule.* A†₀′ is a cell type over Π₀ whose heads are bare, or bare heads inside the combined form. Its lowest maps are those of A with each class replaced by its representative. So they have one forest, and every node and object of Π₀ occurs, as in Claim 4.1. So the bare rule, or the combined form without `inv` classes, gives d₀ : A†₀′.
5. *Back up.* Step 3's transports give A†₀, and step 2's ind's give A† over Π.

The result has type A†, not A. That is enough, because in the derived system the inner heads *are* their derived terms: the kernel without the clause has no other inhabitant of those positions. Parallel derived terms are joined by the same derivation applied to the joining type, one dimension up. The result carries d₀'s `inv` mark, because ind and transport carry marks.

**Why the reading of `ind` in the side condition is not needed.** Claim 4.1 needed the device to read `ind` because it contracted A with the inner heads still in place. Step 3 removes the identity cylinders by transport *before* the bare rule is applied. So the bare rule only ever sees bare heads. The pentagon worry there, that κ′ might differ from W(α), does not arise: no step needs κ′ and W(α) to be joined. W(α) is itself derived, and the outer type mentions the derived term.

**Correction (2026-12-23, after "Decide whether the kernel needs marks"): step 3 does not cover every type.** Step 3 removes an inner derived term only where step 2 turned its cylinder into an identity, that is, where the inner head sits at a *cell variable* of the outer Π.
- The side condition also allows an inner §2.4 head at a *coherence*. The pentagon is an example: W(a) = f ∘ ⟪L, a, R⟫ with a an associator in a slot that is not the last.
- There the outer Π may be bare, so nothing is contracted. The inner term stays ind(A_W; d_W; u′, a) at a non-identity cylinder, and the bare rule would have to read `ind`.
- The alternatives fail:
  - translating W[p := a] to a bare coherence κ′ with the same ends breaks strict substitution stability;
  - generalizing a to a fresh cell q : s_a ⇒ v needs v free, but the other associators of the pentagon have v's bracketing as a source.

**What is shown.** The clause is derivable for types in which every §2.4-form head, at any depth, sits at cell variables of the context it is substituted into. That extends Claim 4.1 to nested heads. For heads at coherences, either:
- the §2.4 clause stays a rule, or
- the side condition reads ind(A; d; b, c) as d (`kernel-without-marks-rules.md` §4, "the reading"), and then §2.8 is not needed.

The clause stays for now. Argument level, by hand, unchecked.

## 3. Claim H

**Claim H (admissibility of the general side condition).** Let Γ be a finite planar inv-computad in the sense of `slot-coherence.md` §2.6, whose cells may lie between composites, possibly together with directed cells on spine nodes. Assume Γ is aspherical: the planar ∞-operad O⟨Γ⟩ it presents has discrete operation spaces, or, with directed cells, the hom (∞,1)-categories of the pair (𝓜, 𝓔) of `kernel-soundness.md` §41.1 are posets with contractible intervals. Then every type A over Γ that satisfies SC_gen (lowest maps in one component, full) has a term built only from:
- Γ's variables;
- base heads (the tests of §§2.2–2.4 and the combined form), substituted into Γ;
- CaTT's `coh` and (DES).

**What it gives.**
- Cyl(Π) and every Π ⊗ J with J in 𝒮 are aspherical by the closed formula (`kernel-soundness.md` §41.3). So Claim H makes every (HR) cell, at every shape, a meta-construction, and (SLOT-coh⊗) leaves the kernel.
- The rewriting form becomes admissible too.
- The class 𝒮 and Lemma S stay as facts about the proof, not as a checker test.

**Why it is plausible.** By the comparison theorem (`conjectures/answered/planar-operad-squier-comparison-2026-12-22.md`, checked), O⟨Γ⟩ is discrete iff the strict free (ω,1)-planar operad F_str⟨Γ⟩ is acyclic. Every axiom of a strict (ω,1)-planar operad, at a generic argument, is a base head: interchange, functoriality of the slot action on cells, and naturality of `nest`/`unit`/`swap` (§2.4). Claim H is then a coherence theorem: *strict equality of images implies a weak cell built from the weak axioms*, over computads whose presented operad is discrete. For weak ω-categories without operadic structure, this is the expected behaviour of CaTT's syntax (Benjamin–Finster–Mimram; arXiv:2501.11620 builds naturality this way, by recursion, with the generated terms type-checked).

**Where it could fail.** Lifting chains of strict moves needs coherence between the lifts at the next dimension. That is a statement about the free weak structure on a non-pasting computad. For weak ω-groupoids in general it is close to the homotopy hypothesis. Here it is needed only for aspherical Γ, where the target is discrete, and that is the reason to expect it.

**Fallback (rule 11).** Claim H for the cylinders Π ⊗ J of base contexts Π alone. That is all S96 needs.

## 4. What changed

- (SLOT-coh⊗) is removed from spec §8.1 and from the sheet. The class 𝒮 and the closed formula stay as facts used by the proof.
- The draft outbox prompt on admissibility is withdrawn, unsent.
- Ledger S96 is closed.
- The derivation of the §2.4 clause from the bare form by (CYL-ind) (§2.4) is a separate question. It still needs W-3 of the check, linearity read after collapse, before the clause can leave the kernel.
- The Rocq encoding of (SLOT-coh⊗) is cancelled. A Rocq test of §2's three-head paste remains the first machine check of the sweep.
