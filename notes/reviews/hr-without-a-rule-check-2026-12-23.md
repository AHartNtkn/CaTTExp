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
