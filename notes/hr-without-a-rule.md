# (HR) without (SLOT-coh⊗): the comparison cells as a meta-operation (S96)

*2026-12-23, thread "Settle chapter 8's multimap judgment" (ledger S96). Asked by `reviews/kernel-smuggling-review-2026-12-22.md` §2, item 5: (SLOT-coh⊗) is a kernel rule whose only known use is the canonicity proof. Can the span translation get its comparison cells (HR) without a kernel rule? Argument level, by hand, unchecked.*

## 0. Result

1. **Only the proof uses (SLOT-coh⊗).** Nothing in the spec, and nothing in `theorem-r-proof.md` except the clause that interprets the rule itself, uses a (SLOT-coh⊗) head at any J ≠ pt (`reviews/slot-coh-package-check-2026-12-23.md` §3, and a grep of spec/, notes/ and the Rocq tree). Its one consumer is the syntactic span translation: the (HR) cells of `kernel-soundness.md` §41.2, items 10–15.
2. **The translation can build (HR) itself, as a meta-operation, if Claim H holds (§3).** The translation is already defined by recursion on terms. Its only case that needs a rule is a (SLOT-coh) head h. There it needs a filler of the (HR) boundary over Π ⊗ J. §2 builds that filler from base heads (§§2.2–2.4 of `slot-coherence.md`), substituted at the cylinder's squares, with CaTT's `coh` and (DES). This is done by hand at the smallest case, the unit law over one node. It has the same shape as the naturality construction for CaTT of Benjamin–Markakis–Offord–Sarti–Vicary (arXiv:2501.11620), where naturality is a meta-operation and not a rule.
3. **Claim H in general (§3) is the open step.** It says that every coherence over an aspherical context, cells between composites included, is a paste of base heads. Two remarks:
   - It would also make the optional rewriting form (§2.8 there) admissible. That contradicts §2.8's guess that the distributive-law comparisons have no derivation. §2.8 marked that guess as not proved.
   - It is posed in general in `conjectures/outbox/slot-coherence-admissible.md` (rule 12). I keep working on it here.
4. **Decision for now.** (SLOT-coh⊗) stays in the kernel as the current proof's source of (HR), and is marked *removable once Claim H holds* in spec §8.1 and the sheet. The Rocq encoding of the tensored form stays on hold. The comparison at J = pt (E32 (6)) needs no work: by construction (SLOT-coh⊗) at J = pt *is* (SLOT-coh) (`slot-coherence.md` §2.7, "At J = pt this is the base rule"). So if the rule stays, the two merge with no change to either side condition. If Claim H holds, only (SLOT-coh) is left.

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

## 4. What changes now

- Spec §8.1 and the sheet §8 mark (SLOT-coh⊗) as *removable once Claim H holds*, and state that at J = pt it is (SLOT-coh).
- Ledger S96: reduced to Claim H. The outbox prompt is `conjectures/outbox/slot-coherence-admissible.md`.
- The Rocq encoding of (SLOT-coh⊗) stays on hold. A Rocq test of §2's example (HR_ρ as a paste of N, B₁, B₂) is a first check of the pattern. It needs the chapter 8 encoding of (SLOT-coh), which is next in this thread's R8 queue.
