# Check of `hr-without-a-rule.md` (PR 2509, S96): the unit-law case, an induction for the cylinders, and a search for counterexamples

*2026-12-23, thread "Build comparison cells for closed binders", independent reader. Ledger S96. Level: argument.*

## 0. Verdict

1. **The unit-law case (§2) is correct.** Every cell has the stated type, B₁ and B₂ meet §2.2's side condition, and the composite has the (HR) boundary literally, after associativity coherences in the hom.
2. **The fallback of Claim H, for cylinders Π ⊗ [1]ⁿ of base contexts, goes through by induction [argued].** The device is the one already used for N in §2: every move is a head over a *generic* context whose cells are disks with variable boundaries, and the composite boundaries enter only by substitution afterwards. Chains of moves are joined by the cube collapse of the answered Squier result. Its n-cubes are again generic base heads. The argument rests on three conditions, H-1 to H-3 below, and H-2 is the one to check next.
3. **No counterexample with shared inputs or repeated objects.** The cube collapse is stated for occurrences in planar trees, so repeated colours give no new branchings. The cases that would break the argument are excluded by asphericity: a cell from a node to itself, parallel cells, and scalars.
4. Claim H for general Γ is not reached by this argument. It needs a normal-form theory of O⟨Γ⟩, and only the cylinder systems are known to be orthogonal. So the fallback is what S96 needs, as the note says.

## 1. The unit law, step by step

- **The boundary.** ρ₁ ◃ e : (f₁ · 1) ∘ e_x ⇒ f₁ ∘ e_x, then s_f, gives (f₁ · 1) ∘ e_x ⇒ e_y ∘ f₀. The paste S_{f·1} is nest ; f₁ ∘ u ; nest⁻¹ ; s_f · 1 ; nest, followed by e ▹ ρ₀, and has the same ends. So the two sides are parallel.
- **The three heads.**
  - **B₁**: both sides go (f₁ · 1) ∘ e_x ⇒ f₁ ∘ e_x. Every variable of (x₀, x₁, y₁, e_x, f₁) occurs.
  - **N[τ]**: it relates (s_f · 1) ; ρ_{e_y f₀} to ρ_{f₁ e_x} ; s_f, both from (f₁ ∘ e_x) · 1 to e_y ∘ f₀. The scheme Π_N has p : a ⇒ b with a and b variables, which is a pasting context of cells, so §2.4 applies.
  - **B₂**: it relates (e_y ∘ f₀) · 1 ⇒ e_y ∘ f₀.
- **The composite.** The chain (ρ₁ ◃ e) ; s_f, then B₁ ▹ s_f, then N⁻¹ in context, then B₂ in context, ends at S_{f·1} ; (e ▹ ρ₀). Bracketing is fixed by `coh` in the hom (x₀ ▸ y₁). The first and last coherences can be chosen to land on the stated ends literally.
- **Circularity.** None: no head over Cyl(Π) is used.

## 2. The induction for the fallback

**The device.** In §2, N is taken over Π_N, where p is a disk, and only afterwards is p := s_f substituted. The same works for every move, including moves that involve Π's own `inv` cells and their cylinder fillers σ_α. σ_α lies between composites, (α₁ ◃ e) ; s ⇛ s ; (e ▹ α₀). Its generic stand-in is a disk Σ : P ⇛ Q with P and Q 2-cell variables, and P and Q are substituted by the composites afterwards. With one variable per occurrence, the cells of a move's scheme above the nodes of one hom are disjoint disks, so they form a pasting context, and §2.4's test accepts the scheme.

**The induction, at iterate [1]ⁿ and cell dimension d.**
1. The two faces of the (HR) boundary of a head h are two rewriting paths of one normal form in the cylinder's system. This is the note's pattern, and it is how t↑ is defined.
2. The system is linear, terminating and orthogonal (H-2). By §5 of the answered Squier branchings result, any two parallel chains bound a collapsible cube complex. Its cells are product cubes of independent moves, with moves of kinds P1–P3.
3. An n-cube of independent moves is one head: the n-fold interchange or naturality, over the product of the moves' generic schemes. These are disjoint disks with the structural nodes, so §2.4 applies, or §2.2 for P3. That makes it a base head, substituted at the end.
4. The collapse is explicit: innermost-leftmost redex first, each face paired with a coface. Read as a recursion, it gives the filler as a composite of cube heads, with `coh` in the hom and (DES) for the reversed faces.
5. The next level, item 14, asks for cells between two such fillers. These are spheres in the same collapsible complex one dimension up, so the same construction applies. This is the induction that §2 says is missing. It is supplied by the contractibility of the cube complex in all dimensions, not by new moves.

**Conditions.**
- **H-1.** The cube heads must be well typed with *literal* boundaries. Each face of an n-cube head is an (n−1)-cube head at the residual occurrences, and the cube collapse labels faces by occurrences. So this asks that the base heads for residual occurrences be the faces, up to `coh` in the hom. That is §2.2's uniqueness of bare heads, together with "parallel heads are joined" (Theorem A of §2.6).
- **H-2. Orthogonality at every iterate.** §2.5 claims it for Cyl(Π). For Π ⊗ [1]ⁿ the squares of different directions are new rules. Two of them at one node, s^{(1)}_f and s^{(2)}_f, have overlapping supports, and their critical pair is closed by the filler of the iterated cylinder. So the system at [1]ⁿ is confluent but **not orthogonal**: it has critical pairs, resolved by the cylinder's own data. The answered result still applies, in its general form, which uses the full critical-branching resolution. But its higher branchings then have to be filled by heads too. Those fillers are the iterated cylinder data, and they are variables of Γ↑, so they enter as substituted arguments. This should be written out. It is the one place where n ≥ 2 differs from n = 1.
- **H-3. Directed spine cells.** For ⟪L, α⟫↑ with α directed, the combined-form tile is a base head, as §2 says. The cube collapse is stated for invertible moves. A directed cell enters as data at fixed position, not as a rule. So it is a disk variable of a move's scheme with its direction kept, and the combined form accepts it. No move reverses it.

## 3. Counterexamples looked for

- **Shared inputs.** Two nodes g : (x ▸ y) and h : (x ▸ z) that have the same input object. In a planar tree their occurrences are different vertices, so their moves have disjoint supports and commute. Nothing new.
- **Repeated objects and looped nodes.** g : (x ▸ x) used twice, as in g ∘ g, or in two slots. Each occurrence has its own s_g. The generic schemes separate the occurrences (g′ and g″ over the same x), and the identification is a substitution. No braid arises, because planar slots keep their order and there is no symmetry.
- **What would break the argument, and is excluded.**
  - A cell α : g ⇒ g: the desuspended cell context has a loop, so it is not pasting, and it gives a circle, against asphericity.
  - Two parallel cells α, β : f ⇒ f′: again a circle.
  - A scalar α : 1 ⇒ 1, where the Eckmann–Hilton braid is a nontrivial loop.

  These are exactly the cases where (T1) of §2.6 fails, so Claim H's hypothesis excludes them, and so does the base Π of a (SLOT-coh) head.
- **Identity collapse.** A move whose generic scheme becomes a unit after substitution, as in the identity-valued instances of S66. Here this does not matter: Claim H asks only for *existence* of a filler, and a cube head instanced at units is still a term. The uniqueness questions of S66 do not arise.

## 4. Recommendation

- Write §2 of the induction into the note as the proof of the fallback, with H-1 to H-3.
- H-2 needs the general (critical-branching) form of the answered result at iterates n ≥ 2. Its higher fillers are the iterated cylinder data.
- If H-2 holds as sketched, (SLOT-coh⊗) can leave the kernel for the canonicity proof. Claim H in general stays in the outbox.
- A Rocq test of §1's three-head paste is still the right first machine check.

## 5. H-2 written out (2026-12-23)

`kernel-soundness.md` §58 and §20's simplification say which shapes canonicity uses. It needs Theorem R at J = Λⁿ, the powers of the single span: Λ for BREP's legs and β, for ind under a binder and for FULL as an end; Λⁿ when such binders are nested. The cylinders [1] and [2] are faces of these. So H-2 is needed at Λⁿ for every n, and §1 of the note's (S), (E) carry over.

**n = 1 (and [1], [2]): H-2 is vacuous.**
- Π ⊗ Λ has two legs e⁻, e⁺ out of the copy Π_r, each with its own squares s^±_f.
- A square needs its own leg directly below its node on every input. A leg position holds one leg, so s⁺_f and s⁻_f never apply at the same tree. Squares at different nodes have disjoint supports.
- So the system is orthogonal, and §2's induction applies as written.
- [2] adds no rule: the composite leg is the composite, not a generator.

**n ≥ 2: the exchange of legs is a rule, and the critical branchings are local.** Λⁿ is reached by applying (–)↑ to the terms it returns (item 14). So at Λ², a leg e¹ of the first translation is a variable of Γ↑. Its second translation gives a square

  X_x := S_{e¹_x} : e¹₁ ∘ e²_x ⇒ e² ∘ e¹₀,

which is `inv` like every S_t. So the exchange of two legs at an object is an invertible rule. That makes it a rewriting step, not directed data. A directed X_x would hit §2.3's spine restriction at non-last slots, but it does not arise here. The supports are then as follows.
- s^i_f: the node f and the i-legs on all its inputs.
- X at an input edge of f: the two legs on that edge.
- An edge is an input of exactly one node, or the root output, and s^i_f creates legs on f's output edge without consuming them. So s^i_f overlaps only the exchanges at f's own inputs. Moves at different nodes have disjoint supports.
- **So every critical branching is local to one node f.** It is {s^i_f} together with some of the X's at the inputs of f. The system is terminating, with normal form "all legs at the root, in direction order", and it is locally confluent. It is not orthogonal, which corrects §2's first reading of H-2 only in the reason. The general form of the answered result applies: the full critical-branching resolution.

**The fillers, by degree.**
- *Degree 3, pairs {s^i_f, X_{x_k}}.* The datum σ_{s^i_f}, the second translation's filler of the `inv` square s^i_f (a variable of Γ↑, as σ_α is of Γ↑ for an `inv` cell α), is a 3-cell. Its boundary is the two ways from f ∘ (e^i e^j, …) to e^j e^i ∘ f: s^i_f first, or the exchanges at the inputs first. So it fills each such pair, with the other exchanges at the inputs in its join. This is exactly the "cylinder data fill the critical pairs" of H-2.
- *Degree ≥ 4, larger branchings at one node* (arity ≥ 2: {s^i_f, X_{x₁}, …, X_{x_m}}). The fillers relate composites of the one datum σ_{s^i_f}, placed after different orders of the input exchanges, to each other. The input exchanges at distinct edges commute by base cubes (P1). By the disk device, these fillers are heads over the scheme (Σ : P ⇛ Q, with P and Q as disks) together with the interchange cubes on the factors of P, substituted afterwards. That scheme is a pasting of disks in distinct slots, so §2.4 accepts it. Both sides of each filler are composites of the same Σ with interchanges, so they are joined by `coh` in the hom.
- *Higher iterates* repeat this with the data of the next translation in place of σ.

**Status.** H-2 holds at argument level, for every n: degree-3 fillers come from the cylinder's own data, and higher ones from base heads by the disk device. It depends on two things to check:
- **H-2a.** In the general form of the Squier result, the fillers of branchings with more than two moves may be supplied by any cells with the required boundaries, not necessarily new generators. The answer's §§2–3 construct them from smaller sources, which suggests yes. A reader should confirm this from the answer's text.
- **H-2b.** The second translation's square X at a **list** object, S_{e¹_{x₁⊗x₂}}, is the nest-conjugate of the per-object squares, so per-object X's are the rules. This is how t↑ treats list objects (§1 of the note, "list objects and the slot action"), but it should be stated.

With H-1, H-2a, H-2b and H-3, the fallback of Claim H holds for every shape canonicity uses. **Then (SLOT-coh⊗) can leave the kernel, and no researcher prompt is needed for S96.**

## 6. Addendum: `hr-without-a-rule.md` §§2.2–2.5 (PR 2555)

**Verdict.** Claim H for **bare heads at [1]ⁿ** is proved at argument level once one repair is made to the sweep (W-1) and one degree-4 filler is supplied (W-2). §2.5's list of critical branchings is right. What is left is the author's list (directed spine cells, the [2] comparison), plus two small checks (W-3, W-4).

**§2.2 (binary node with a unit).** Correct. B₁ uses e twice, and the bare form allows that. The interchange of the two u's lies inside B₁, and N at p := s_m is typed.

**§2.3, the sweep.**
- *The step N_i R_i is right* when σ_i exists. N_i is a §2.4 head, because f and f′ are one class and every class occurs. Substituting f ↦ f₁ ∘ ⟪e⟫ and f′ ↦ e ∘ f₀ is typed at the cut, R_i is a bare head, and the comparison of the faces with S_s and S_t by interchange and `nest`-naturality holds.
- **W-1. The cuts σ_i are substitutions on colours, and they do not exist when a colour sits at two heights.** σ_i must send each object of Π to one copy. Two cases break this:
  - *A looped node.* Take f : (x ▸ x). Then x is an input of Π, so it goes to copy 0, and it is the output of the unprocessed f, so it goes to copy 1.
  - *A colour with two producers, processed at different steps.* The same conflict arises.

  So the sweep as written covers Π whose colours each occur at one height of h's forest. That is exactly the "object repeated" case.
  - *Repair.* Run the sweep over the **edge-linearized** stage contexts. Give each edge of the forest its own colour variable and each node occurrence its own node variable. The stage-i term is then a mixed head over that context, not h[σ_i], and it is substituted into Cyl(Π) edge by edge, which is always possible.
  - N_i becomes naturality at the occurrences of f_{i+1}, as a §2.4 head over the linear stage context with (f′, p).
  - The ends are joined to h₁ ◃ e and to e ▹ h₀ by bare heads, B₁ and B₂ as in §2. B₁ and B₂ do not need σ: §2's by-hand case works for f : (x ▸ x) as written.
  - This uses only that the bare form allows nonlinear contexts, which §2.2 relies on already, and that s₀ and u₀ have equal forests, so occurrences correspond by position.
- *Every dimension.* Right, with W-1: the recipe one level up uses the same linearized stages.

**§2.4, contraction by (CYL-ind).**
- It is right: each `inv` cell with a free target is a based path, (CYL-ind) contracts it at one entry, and ind carries the bare head's mark.
- The list of what contracts is right. The copies, the fillers σ_c and the [2] composite leg contract. The node squares and the directed fillers σ_β do not.
- **W-3.** The linearity reading in the combined form, which the author flags, needs a decision before directed spine cells are added. Linearity must be read on the collapsed context, as the author proposes, or the contraction can break it.
- **W-4.** At iterates, the translation of `ind` itself is used. That is (CYL-ind)'s Theorem R case, `kernel-soundness.md` §46.3. As a syntactic operation it should be ind over Γ↑ at the translated motive. That is a rule application over another context, so it is fine, but it should be written next to the sweep.

**§2.5, the critical branchings.** The three kinds are right, and so is the termination order: f_{c+i} > f_c by the corner order, f > e and e^j > e^i. They are filled by (f, j) and (x, j_{ijk}). This agrees with §5 above, which reached the leg squares as `inv` squares of the second translation.
- **W-2. A node of arity m ≥ 2 has an (m + 1)-fold branching** {s^j_f, q₁, …, q_m} over one 2-face. Its pairs are all filled by the same generator (f, j), which the author says. But the branching also needs a degree-4 filler between the readings of (f, j) that take the q's in different orders. It is not a generator. It is a base head over the disk scheme (Σ : P ⇛ Q, with the interchange cubes of the q's on P), as in §5, and both sides are composites of the same Σ with interchanges. The cross-check by the closed formula confirms strictly that nothing else is needed, but the weak filler is this head.
- With W-2, the k ≥ 3 argument from the Leibniz formula is right. The faces of (f, j_K) and (x, j_K) are the lower branchings.

**Answer to the question.**
- **Claim H for bare heads is proved at argument level**, at J = [1]ⁿ, in every dimension, given W-1 and W-2. Then (SLOT-coh⊗) at bare Π is admissible.
- With §2.4, this extends to Π with `inv` cells.
- **Left:**
  1. Directed spine cells (item 11). Their fillers σ_β neither contract nor fall under §2.4, and a combined-form sweep step is needed (W-3 bears on it).
  2. The [2] comparison: the sweep along e′ ∘ e against the paste of the two sweeps.
  3. The translation of ind at iterates (W-4).
  4. Λⁿ. Canonicity uses Λⁿ (`kernel-soundness.md` §20). Λ is two [1]-legs out of one copy, so the system is the union of two [1]-systems on disjoint copies. Λⁿ then works by the same §2.5 argument, but this should be said.
- If 1 and 2 close, (SLOT-coh⊗) leaves the kernel without Claim H in general, as the author says.

## 7. Addendum: §2.6 (PR 2571), the N-cells by (CYL-ind), the directed sweep and the composite leg

**Verdict.** §2.6 holds at argument level. With W-1 and W-2 of §6, and with X-1 below, every (HR) cell the translation uses at [1], [1]ⁿ, Λ and [2] is built from:
- bare and combined-form (SLOT-coh) heads;
- (CYL-ind) with comp;
- CaTT's `coh`.

So **(SLOT-coh⊗) is not needed by canonicity, and S96 needs no outbox prompt.** Claim H in general remains a separate question.

**The N-cells use allowed (CYL-ind) telescopes.**
- *Telescope.* Π_δ is (f, k₁, …, β₁, …). The base is the generic δ, and E_δ = (δ′, c), where c is a cylinder of substitutions with components p_f, p_k and Σ_β : p_f ; β′ ⇛ β ; p_k.
  - Every component is `inv`, as §5.1 of the (CYL-ind) statement requires.
  - Directed entries β′ carry no mark, so nothing is asked of them.
  - The only marks are `inv`, which is built in, so q⃗ is empty.
  - Objects are not in δ: f′ has f's arity. So the bare object atom does not occur.
  - The motive h ; t⟨c⟩ ⇛ s⟨c⟩ ; h[δ′] is a cell type, and no gap mark depends on δ′.
  - So the side condition holds. It is one application of the rule over a telescope, which Proposition 0 also reduces to one entry at a time.
- *Base point.* t⟨1⟩ is a composite of slot actions on identities. It is joined to 1 by bare functoriality heads, and h is a variable-like cell in the hom. So d is CaTT `coh` together with those heads.
- *The substitution afterwards.* It is typed:
  - p_k ↦ s_k has type k₁ ∘ ⟪e⟫ ⇒ e ∘ k₀;
  - Σ_β ↦ σ_β has type s_f ; (e ▹ β₀) ⇛ (β₁ ◃ e) ; s_k, as stated;
  - σ_β is `inv`, so the substituted c is still an `inv` cylinder.

  It is a substitution into the arguments (δ, δ′, c) of an ind term, which the rule's premises allow.
- *Which nodes move.* δ contains the class of f: the nodes that f's cells reach. These have f's arity and sit on f's wire, since cells relate parallel nodes. So moving the whole class at step i is right, and the topological order of the sweep is an order on classes.
- *Soundness of this use.* It needs (Core) for chapter 8's formers: the slot action, `nest` and the heads. These are functors of the underlying ∞-categories (`slot-coherence.md` §2.4, soundness), so they act on cores. That is case (a) of `kernel-soundness.md` §44.3.

**R_i and the context Π_i⁺.**
- **X-1. The inserted e needs a fresh colour.** e_y runs from y₀ to y₁, so Π_i⁺ is Π with the wire y split into y₀ and y₁ and e_y between them. τ_i sends y to y₁, and σ_{i+1} sends it to y₀. As substitutions Π → Π_i⁺ these are consistent exactly when y labels one wire. In the combined form Π is linear, "each node and wire used once", so this holds. For bare nonlinear Π it is W-1 again, and the edge-linearized stages repair it.
- *Linearity and spine.* Linearity holds: e_y is used once. Spine nodes stay spine nodes: e is unary, so its one slot is last, and the path from a spine node to the root gains only last slots. e_y itself may sit in a non-last slot, but it carries no directed cell.
- *R_i is a coherence-case head.* The two lowest maps are the same forest g(e(f(…))), up to `nest`. The directed part is β on both sides: e ▹ β under τ_i and β under σ_{i+1}, with e composed after f, which is post-composition and not – ⊗ R. So the images in 𝔉_mm(Π_i⁺) are equal, and the combined form's coherence case gives R_i, which is `inv`.

**The composite leg at [2].**
- Contracting e″ with e″ ≅ e′ ∘ e, and each s″_f with its filler, is one-entry (CYL-ind) at based paths, since e″ and s″_f are free.
- The comparison of the two sweeps has two parts.
  - The N-parts are ind at c ; c′ and the composite of ind at c and then at c′. They are joined by contracting c′ and then c, with comp at the base. This is (C1) of `cylinder-induction.md`, an instance of ind.
  - The R-parts differ by interchange with the N-cells. Interchanging two `inv` cells in disjoint positions is a §2.4 head over two disk variables, substituted at R and N. Both are `inv`: R by the coherence case, and N because ind carries d's mark.

**No circularity at iterates (W-4).** t↑ sends a head h to the *fixed* generic term HR_h[σ↑], so it needs only σ↑. Translating HR_h itself at the next iterate is recursion on that finite term:
- its heads h′, including h inside the N-motives, go to HR_{h′};
- its ind terms go to ind over Γ↑ at the translated motive, which is (CYL-ind) over another context, an ordinary application;
- its `coh` terms go to the CaTT naturality construction.

Every step consumes a subterm, so the recursion is well founded. The new dependency the author names is real: (CYL-ind)'s Theorem R row (`kernel-soundness.md` §46.3) has to cover ind terms whose motives contain (SLOT-coh) heads. It is not a new rule.

**Left.**
- W-1 (bare nonlinear contexts) and W-2 (degree-4 fillers at arity ≥ 2) of §6, written into the note.
- W-3 matters now only for deriving the §2.4 clause by contraction, not for (HR).
- An Agda or Rocq test of §2's three-head paste, as the note plans.

## 8. Reading of the write-in, §2.7 of the note (2026-12-23)

*By CCB, the author of W-1, W-2 and X-1 above. This checks only that the write-in says what was meant.*

- *W-1.* §2.7 runs the sweep over edge-linearized stage contexts: wire colours, copies 0 and 1, and mixed heads at the intermediate stages. Each wire has one producer and one consumer, so the stages are well defined. B₁ and B₂ need no σ. This is the repair of §6. ✓
- *X-1.* A fresh colour for e_y. It is automatic for linear Π, and comes from W-1 otherwise. ✓
- *W-2.* The (m+1)-fold branching has its degree-4 filler: a base head over the disk scheme, made of disjoint disks over distinct nodes, which §2.4's test accepts. ✓
- §2.8 (W-3, the §2.4 clause) is not used by the (HR) cells of the span translation, so it is not an input to canonicity.

The write-in is right. Row T2 of `canonicity-without-marks-assembled.md` is closed.
