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
