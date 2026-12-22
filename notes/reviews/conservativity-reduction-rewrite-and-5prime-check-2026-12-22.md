# Check of the rewritten `conservativity-reduction.md` (PRs 1785, 1788), mainly §5′ (≈ᵣ)

*Thread "Check the DJ over L derivation", 2026-12-22, at the coordinator's request. Argument level. I tested every claim against the scalar context Θ = (X, C, f : X → C, α : 1_f → 1_f) and the loop ℓ.*

**Verdict.**

| Item | Verdict |
|---|---|
| §5′, decidability of "is an instance of (P)" | **Right for one given step.** Deciding ≈ᵣ itself is a further open problem (D1) |
| §5′, stability under substitution | **Holds** |
| §5′, symmetry and transitivity versus ℓ | **No bad comparison found.** Lemma CR as stated (pairwise) is not enough; a loop condition is needed (M) |
| §5′, Lemma CR | **Plausible.** Not cheaply false; there is a reason it should hold (§1.4) |
| §5′, "what the user keeps" | **Overstated**: with no congruence through the arguments of a coherence, a head conversion cannot be used inside a word (E1). A fix is proposed |
| Theorem R (§1) | Hypothesis incomplete: it also needs C (T1) |
| Table §2 | Complete, except that U5 also goes through (A) (T2) |
| §4 | Both claims right; one definition needs tightening (T3) |
| §5 (S♭) | Right |

## 1. §5′: the restricted relation ≈ᵣ

### 1.1 E1: no congruence through coherence arguments loses head congruence inside words

Composition and whiskering are coherences (operation case). So, as written, h[σ] ≈ᵣ h[σ′] holds by congruence for heads, but h[σ] ; g ≈ᵣ h[σ′] ; g does not hold:
- the step is not an instance of (P), because (P) uses the same τ on both sides;
- congruence through the arguments of ";" is excluded.

For example, a variable of type rec[(a ; b) ; c] ; g → k cannot be used at rec[a ; (b ; c)] ; g → k. The list of what the user keeps says "Congruence inside heads and binders", and it reads as if this case were included. A user would notice at once, since heads nearly always occur inside composites.

*Proposed fix: congruence along typed substitutions.* Add
- (S) w̄[τ] ≈ᵣ w̄[τ′] for every pasting Δ, every word w̄ over Δ, and **substitutions** τ, τ′ : Δ → Γ with τ(x) ≈ᵣ τ′(x) for every variable x of Δ.

τ′ must itself be a substitution over the same Δ. So the excluded family does not come back:
- to change α ▹ 1_f into α inside (α ▹ 1_f) ; (1_f ◃ β), the shared boundary variable would have to take the value 1_f on one side;
- on the other side it keeps the value 1_f ; 1_f;
- so τ′ is not a substitution.

The comparison for (S) is the naturality cell of w̄ at the cylinder τ ⇝ τ′, an instance over Cyl(Δ). That cylinder is built variable by variable, as in the cylinder lemma of `r222-full-kernel.md` §4.5. It is one more family of comparisons for Theorem R, so it has to be added to Lemma CR's bookkeeping. I have not checked that addition.

### 1.2 Decidability (D1)

*Recognising one step works.* To decide whether a given pair (t, t′) is a (P)-step, the procedure is:
1. choose a cut of t's tree into a word part and τ-values (finitely many);
2. find the most general linearisation, by first-order syntactic unification of the boundary terms forced by composability (decidable), and check that it is a pasting context;
3. decide w̄ ≈ w̄′ over Δ through typed words.

The note leaves out step 3. Over a pasting Δ, ≈ is not equality of 𝔉-images, because 𝔉's homs are strict and ≈ has no interchange inside a hom. So step 3 needs normal forms for A, U and D₀ on typed words. Their confluence is machine-checked only up to size 7 (`r222-full-kernel.md` §4.5 (N1)). The claim should cite this.

*Deciding ≈ᵣ is harder.* Type checking T_≈ᵣ has to decide the equivalence closure, not single steps. That needs normal forms for ≈ᵣ, and a word can have two maximal presentations. Confluence of ≈ᵣ is essentially Lemma CR together with confluence of A, U and D₀ on pasting words. So "decidable" holds for steps, and is open for the relation.

### 1.3 Stability under substitution: holds

The generators (P) and (ii-P) are closed under precomposition of τ with any substitution ρ: w̄[τ][ρ] = w̄[τ ∘ ρ]. The allowed congruences commute with substitution, and so does (S) of E1. Substitution can create new instances, but that is only monotonicity.

### 1.4 Symmetry, transitivity and ℓ

**Tests with the scalar context.**
- *α ; α.* It has no redex, so no step applies.
- *A ; B and B ; A* (A := α ▹ 1_f, B := 1_f ◃ α), which ℓ connects. Both are ≈-equal to α ; α, but they are **not** ≈ᵣ-related:
  - the only pasting presentations of A ; B are coarse (x̄ ; ȳ with τ = (A, B));
  - refining either factor gives a neighbour a boundary 1 ;₁ h̄ that contains a written identity, and that is not a pasting context;
  - A ≈ᵣ α holds alone, but it cannot be used inside ";".

  So the two ends of ℓ are never joined by a chain, and ℓ cannot arise as a composite of step comparisons.
- *Loops in dimension 1* (f : x → x, (f ; f) ; f). Each occurrence is its own variable of the 3-chain. Steps keep the order of occurrences, so the presentations track positions.
- *D₀.* (f̄₁ ∗ ā) ; (f̄₂ ∗ b̄) is typed only if f̄₁ = f̄₂. So the reverse D₀ step can merge only occurrences that are already shared.
- *(ii-P) loops.* coh_{Δ, w̄ → w̄′}[τ] would be a loop only if w̄[τ] = w̄′[τ] with w̄ ≠ w̄′ over Δ. A, U and D₀ do not swap a written identity for a variable, and they keep the order of the top variables. So τ does not identify the two ends, and no loop arises.

**M: pairwise CR is not sufficient.** Take a loop u₀ → u₁ → … → u₀ of (P)-steps. Iterating CR along it gives one pasting Δ_fin over which every step is an instance. But the start and end words w̄_s and w̄_e over Δ_fin both map to u₀, and they need not be equal: going around the loop can relabel variables that have the same τ-value. Then the loop is τ of a cell w̄_s → w̄_e. That cell is unique over Δ_fin, but its image is a loop that need not be trivial. This is exactly how ℓ arises, as the image of the braiding ᾱ₁ ; ᾱ₂ → ᾱ₂ ; ᾱ₁.

So CR should be stated in positional form: the variables of a presentation are occurrences, that is positions in u's tree, and each step carries positions to positions. Then the loop condition w̄_s = w̄_e says that going around a loop returns every occurrence to its own position. The check's §4 invariant gives this for the top variables: steps keep the order of top-dimensional occurrences along each cut. It has to be stated for boundary variables too. I found no loop that breaks it.

**Lemma CR: plausible, with a reason.**
- A presentation can refine a factor to its own pasting scheme exactly when the factor's **outer** boundary has no written identity. A written identity there would put an identity into a neighbour's boundary, as in the A ; B test.
- Two such refinements are either nested or disjoint regions of the tree. The outer boundary of their union is contained in the union of their outer boundaries, so it also has no written identities. So the union is a refinement, and coarsest common refinements exist.
- One correction to the idea in the note. A *top* variable whose value is an identity must be refinable. For u = α ; 1_{1_f}:
  - the presentation ā ; b̄ with b̄ ↦ 1_{1_f} has no redex;
  - ā ; 1_{h̄} has one;
  - the common refinement substitutes b̄ := 1_{h̄}.

  So "variables mapped to identities stay variables" should be said of **boundary** variables only. In a pasting context they are always variables anyway.

## 2. The rest of the rewrite

- **T1. Theorem R's hypothesis.**
  - Row C of §2 needs 𝒮 to be closed under P, Tr_n and the Desc^μ terms.
  - That is neither (GC\*), which speaks only of coherence-built cylinders of pure terms, nor (A).
  - §6 lists it as open, so Theorem R should say "if (GC\*), (A) and C hold".
- **T2. Table.** U5 says "Δ, with its sorts as variables". But the sorts of a positive Δ contain fixed objects, which are `lim` formers and so heads. So U5 goes through (A) like U3 and U4. Otherwise the table is complete: I went through DES, Cone and Tr, BREP (θ, Θ, Δ, σ), FULL, SUB, Fib and DESC, and found no other place where two routes meet. Chosen cells are covered by r6 (b), and mark premises are not a use.
- **T3. §4, first item.** "The written identities of w are written identities of w̄" is ambiguous. CaTT applications write the whole substitution, so α ; α writes 1_f as a boundary argument, and w̄ does not. The intended reading is: written in the word part, not in boundary arguments. §5′'s pasting presentations make this precise, so §4's first item can point to §5′. The other claims there check:
  - (α ▹ 1_f) ; (1_f ◃ β) is not linearisable, and ℓ is not step-generated;
  - "HSS forces an acyclic endpoint graph" (`unified-engine.md`, Theorem HSS statement and r2 Part V).
- **§5 (S♭).** Its examples are right: after (A), μ ∘ (η × 1) is a 1-loop on M, and that fails HSS's acyclicity. §5′ now supersedes S♭ as the useful surface, provided E1 is fixed.

## 3. Owners

E1, D1, M, T1, T2 and T3 go to the note's author, "Settle what the surface may identify".
