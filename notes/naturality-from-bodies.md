# Naturality proved from the body of a term, and what a derived (nat) would cost

*2026-12-23, "Find what was smuggled into the kernel", at the coordinator's request, ledger S109. It replaces the sketch in §3 of `naturality-independence.md`. Argument level. **Read** (`reviews/naturality-from-bodies-check-2026-12-23.md`): the theorem stands with B-1 to B-6, written in here. B-7 and B-8 are settled (§6). Rules as on `spec/kernel-summary.md` §§2, 4 to 8, 10.*

## 0. Answer

> **Theorem.** Let 𝒦⁰ be the sheet without (nat) and (nat-β), with the type of a morphism given by the recursion of §4, and with a name for one derived lemma on descent (§6, B-8), which this recursion does not unfold. For every term, object and type of 𝒦⁰ over Γ and a signature Δ, in which no symbol without a visible body is applied to anything that varies, each instance of (nat) and (nat-β) is derivable in 𝒦⁰.

So for visible terms (nat) is a theorem scheme, and it adds no strength. The proof is a recursion on terms, by relations. Coherences are natural by a direct argument, since the cells k are of type ≡ (B-1).

**Would a derived (nat) lose anything?** No wanted result. But three things that the sheet has now (§5):
1. **Signatures with opaque terms in their ends.** Such a term would have to come with its naturality, as further opaque definitions, and for an operation whose source and target both vary no finite number is known to be enough. For fixed sources one is (§5.1).
2. **A checker without programs.** The types of (lift) and (unit) would contain the output of the recursion, so the recursion would belong to the trusted base.
3. **Short types.** The type of one cell h_e would grow with the bodies of all terms in e.

**So I recommend to keep the rule,** and to say on the sheet what it is: no new strength for visible terms, and the form in which signatures can be stated for all terms.

## 1. The translation

**Data.** Fix Γ, a signature Δ, and generic h : σ → τ. The recursion assigns:
- *to an object F over Γ, Δ:* an object F_R with maps π₀ : F_R → F[σ] and π₁ : F_R → F[τ];
- *to a multimap t : (S⃗ ▸ T):* a multimap t_R : (S⃗_R ▸ T_R) with cells k_i : t_R ; π_i ≡ π⃗_i ; t_i, where t₀ := t[σ] and t₁ := t[τ];
- *to a cell α : u → v or u ≡ v:* a cell α_R : u_R → v_R (or ≡) with cells k_i : α_R ▹ π_i ≡ π⃗_i ◃ α_i, moved along the k_i of u and v.

The two ends are the literal t[σ] and t[τ]. Only the middle part is made.

**Identity relations (B-4).** If all variables of t have the identity as their relation, with unit k_i, then T_R → T is invertible for every object T, and t_R is joined to t. The proof is the same recursion (§2 of the review). It is used where a bound variable is replaced by a term over Γ, as at the centres of (coh′) and (unit), since there C_R[u_R] and (C[u])_R are joined and not equal.

**Anything over Γ goes to itself,** with π_i = 1 and the k_i the unit coherences. This is a clause of its own and comes first. "Over Γ" means that no variable of Δ, τ, h occurs. A substitution in Γ changes this in neither direction. So the translation commutes literally with substitution in Γ, and by the recursion with substitution of terms: (t[θ])_R = t_R[θ_R].

**Variables.** X_R := X[σ], with π₀ = 1 and π₁ = h_X. For an entry e of Δ, e_R := σ_e, and k₁ is h_e.

**Depth.** The depth of an expression counts how often signatures are nested in it, through their places and their ends. Not counted are *elementary* signatures: those whose ends are pasted, by coherences, from entries and from terms over the context. The recursion is on depth, and inside one depth on the expression. Objects and structures from outside a signature count as variables for it.

> **P(d).** The translation is defined for all expressions of depth ≤ d, and (nat) with (nat-β) is derived for every C of depth ≤ d.

## 2. From the translation to (nat)

**Covariant objects are graphs.** For T covariant (an F of the grammar), π₀ : T_R → T[σ] is invertible, and it is so for π₁ if all h_X are.
- *K:* 1. *X:* 1, and h_X.
- *∀Δ′:* the sources beside the carrier are fixed, and the targets are covariant. So a structure for the entries of (∀Δ′)_R (§3) is a structure of Δ′[σ], by induction at the targets. The entries over Δ′[τ] and their comparisons are then determined.
- *μΔ′:* the sources and targets are covariant, so by induction both sides are first structures of the same signature. For a cell entry of Δ′ this needs u_R ≡ u on a carrier that is not a graph: for a structure ρ with morphisms g_i to the two ends, u_R ≡ u[ρ], by Determination in (g₀, g₁) and the identity relation at g_i = 1 (B-5). It is used at the depth of u, and for all carriers of Δ′ at once.

Put T⟨h⟩ := T⟨1⟩₀⁻¹ ; T⟨h⟩₀ with T⟨h⟩₀ := π₀⁻¹ ; π₁, and T⟨1⟩₀ its value at h = 1_σ, which is invertible. Then T⟨1_σ⟩ ≡ 1.

**Naturality of a term.** Let x(b) : (S⃗ ▸ T(b)) have its sources over Γ, where b is (τ, h) as in `naturality-independence.md` §2. For fixed σ, the pairs (τ, h) are the structures of a signature over Γ, so the translation applies to b as well: h_X goes to 1 with the cell 1 ; h ≡ h. At an entry e the cell k₁ of τ_e is chosen so that the square for h_e commutes, which is possible in one way since (τ_e, h_e) can be contracted (B-3). The cells k₀ and k₁ of x give m(b) : x(0) ; T⟨h⟩ ≡ x(b). As in step 4 there, m(0) may differ from ε by a loop, and it is divided out. This gives n_x(b) with n_x(0) ≡ ε.

**The rule.** For p : x(0) → y(0) put p⟨h⟩ := n_x⁻¹ · (p ▹ T⟨h⟩) · n_y. At 0 it is p. For higher cells x, y the boundary is moved first, one dimension after the other, by the same cells. This is (nat) with (nat-β) at every C of depth ≤ d.

> **Determination.** Two terms q(b), q′(b) of the same C that agree at b = 0 are joined. *Proof:* (nat) at the type q(b) ≡ q′(b). ∎

## 3. The clauses

### Coherences

For t = coh_{T,A}[θ], T a planar tree with any number of inputs, put t_R := coh_{T,A}[θ_R]. The cells k_i say that the coherence is natural along the maps π_i. *(B-1. The earlier text went through chains and RC. That does not cover trees whose vertices stand in different inputs.)*

Go through the vertices of T from the inputs to the output, and move the maps π from the inputs of a vertex to its output, one vertex at a time.
- At a vertex v the two diagrams of shape Θ_v, before and after, are joined by the cells k at v. This is a telescope of cells of type ≡, so (coh′) contracts it, and moves t at the one to t at the other, with all cells of Θ_v at once.
- A map π on an edge can be read as part of either vertex. The two readings are joined by a coherence over T with one more vertex on that edge.

The paste of these cells is k_i. In higher dimensions the boundary has been moved by the same steps before. Different orders of the vertices give joined results (`reviews/naturality-from-bodies-check-2026-12-23.md` §1).

### (coh′) with contracted cells, (coh-β), (eqv)

A pair (y, c : u ≡ y) goes to c_R : u_R ≡ y_R, c_i : u_i ≡ y_i and the comparisons k. All this is contracted: first (y_R, c_R), then (y_i, c_i), and then the comparison k_y with the cell k_c that determines it. What is left is the clause for the premise. So t_R is (coh′) at c_R, and the k_i come from (coh′) and are given at the centre. (coh-β) goes to (coh-β).

(eqv): t_R is (eqv) at the relation. Its comparisons exist and are unique, since inverse data are a property. For a cell of type ≡ between objects, F_R ≡ F′_R lies over F_i ≡ F′_i.

### Last structures

Let L_i be the values of ∀Δ′ at σ and τ. Then (∀Δ′)_R is the last structure of
```
Δ′_R :   W;   q_i : W → L_i;
         e_R : (K⃗_R, W, K⃗′_R ▸ F_R)     with   κ_i : e_R ; π_i ≡ (π⃗_i, q_i, π⃗_i) ; υ_{e,i}           for each entry e
         r_R : u_R → v_R                 with the same comparisons                                    for each cell entry r
```
Here the carrier of Δ′ is read as W with the maps q_i. Each entry starts from W with fixed objects beside it. K_R is fixed also if K mentions Δ, since Δ is outside Δ′. A source N ↓ X goes to N_R ↓ W over P_R, by this same clause. So Δ′_R is last.

*(lift).* Let s be a structure on A. Then A_R with q_i := π_i ; [s_i], the entries s_{e,R}, and the k_i followed by the cells of the lifts [s_i], is a structure of Δ′_R. Its lift is [s]_R. The comparisons at the carrier are the lift cells at q_i.

### First structures

(μΔ′)_R is the first structure of the same entries, with each carrier over U₀ × U₁, U_i the values at σ and τ, and each entry over the operations υ_{e,i} after the π⃗_i. This is what the sheet calls a carrier over an object. All sources are covariant, so Δ′_R is first.

*(lift).* For a structure s on A, pull A_R back along [s₀] × [s₁] : U₀ × U₁ → A₀ × A₁. This is a structure over U₀ × U₁, and its lift, followed by the projection to A_R, is [s]_R.

*The base may be left out.* If the F_R in the entries don't mention the U_i, then μ of the entries alone has maps to the U_i by (lift), and it is the same object by (unit). So (X ⊗ Y)_R = X_R ⊗ Y_R, colimits go to colimits, ⟦Θ⟧, ℕ and all other closed objects go to themselves.

### (unit), (unit-β)

A morphism h′ between υ and s goes to a morphism h′_R for Δ′_R over the h′_i. By (unit) for Δ′₀, Δ′₁ and Δ′_R, the triple can be contracted to the three lifts. What is left is the clause for the premise.

### (arrow) and the residuals

I is over Γ, so I_R = I. [p, q, r]_R := [p_R, q_R, r_R]. The comparison of [p_R, q_R, r_R] ; π_i with π⃗_i ; [p_i, q_i, r_i] is (unit) for (arrow), since both have the same three cells up to the given comparisons. The displayed type ∂ᵢ is an operation over the generic c and goes to itself. A\C is a last structure, and its lifts on lists are treated in the same way.

### Operation symbols of the sheet

In each case the conclusion is Inv of a definite map, or a fibration structure. These are properties, so the comparisons k_i exist and are unique, and only the middle part is needed.

| Symbol | The middle part |
|---|---|
| (prod) | the comparison for the A_R, since ⊗, × and the first structure with inverted mixed cells go to the same constructions on the A_R |
| Core | Core(Y)_R = Core(Y_R). In Δ′_R the entries k, k′ are for W ⊗ I and W × I. The comparisons for k and k′ are properties, and the maps q_i are given by (lift), since W has the entries k, k′ |
| (img) | pullbacks go to pullbacks, so the premise says that G_R → Core(L_R) is monic. Img(g)_R = Img(g_R) by the remark on the base. Apply (img) to it |
| (cells) | D and ℕ go to themselves, so Cell(f)_R = Cell(f_R). Apply (cells) to f_R |
| Fib(X) | the data α_R, o_R, ℓ_R, c_R, j_R with their comparisons say: E_R → X_R is a fibration, and E_R → E_i preserves lifts |
| (effective) | G_∼(h)_R is G_∼(h_R), since S and the glued object are colimits. (effective) gives its fibration structure and its ends. That G_∼(h_R) → G_∼(h_i) preserves lifts follows at ≡ from (DESC-maps). At → that is not enough. There one uses that the map is π on the cylinder piece, so it is Φ(π, π, σ) of `descent-single-rule-soundness.md` §2, which preserves lifts (B-6) |
| an opaque definition | the translation of its body |

## 4. The type of a morphism

For Δ whose places and ends have depth ≤ d, the type of h_e is
```
(S⃗(1) ; σ_e)⟨h⟩ ≡ S⃗(h) ; τ_e
```
as on the sheet, where ⟨h⟩ and S(h) are the expressions of §2, over the entries before e. They exist by P(d). For elementary Δ the only input is the naturality of coherences, on entries.

**One point needs care.** In §3 the lift for Δ′_R has to have the type that the translation asks for. The translation of the type of h_e contains (x⟨h⟩)_R, and the type for Δ′_R contains x_R⟨h_R⟩. The first is made by translating the output of §2 once more, the second by applying §2 to the translated ends. They are not the same expression.
- They have the same type, up to the cells k, and at h_R = 1 both are joined to x_R: the first by the translation of (nat-β), the second by (nat-β).
- So they are joined by Determination for the signature of the triple (h₀, h₁, h_R), that is Δ′ at both ends with Δ′_R and the comparisons (B-2). The ends of Δ′_R have the depth of those of Δ′, so P(d) is enough, and Δ′ has depth d + 1. The translation does not raise the depth, so the output of §2 can be translated again (B-3; the lemma in the clause for (effective) counts as a symbol, B-8).
- The cells of [s]_R are the lift cells followed by this joining cell.

So P(d) gives the clauses of §3 at depth d + 1, and with §2 it gives P(d + 1). ∎

*Why a term and not a set of choices.* Every step names one term. Inside a coherence the recursion is over the vertices of its tree.

**Consequence.** *(nat) can be eliminated.* Take a derivation on the sheet with no opaque definitions, or unfold them. Replace each p⟨h⟩ by the expression of §2, inner ones first. Substitution in Γ commutes with this literally. (nat-β) becomes a derived cell. The types of morphisms become those of §4.

## 5. What would be lost if (nat) were a derived scheme

### 5.1 Opaque terms in signatures

Let o be an opaque definition with a parameter X : ⋆, and let Δ have an entry r whose ends contain o(X).
- *Now:* the type of h_r is (S⃗(1) ; σ_r)⟨h⟩ ≡ …, and nothing about o is looked up.
- *With a derived (nat):* the type of h_r needs the clause for o, which reads the body. So Δ is refused, or o has to export o_R with its comparisons k₀, k₁.

*Is one export enough?* **For fixed sources, yes** (review §5). If o : (S⃗ ▸ T) has sources that do not mention its arity Δ_o, T is covariant, and Δ_o is first or last, export one cell e : o(τ) ≡ o(ι)⟨!_τ⟩, ι the initial structure (μΔ_o, or ∅). The right side is made of visible terms and a constant, so it can be translated as often as one likes. Dually for a fixed target and a terminal structure.

For other o, take the export o_R. It is enough to write the type of h_r. It is not enough to translate it. §4 uses Determination for a term that contains o_R, and that needs (o_R)_R, and so on. The recursion for a visible body supplies each of these. For a hidden body each has to be exported before the body is hidden, and I know no finite number that is enough for all uses. That there is none is not proved.

*Two ways out, and their price:*
- *A symbol that may be used freely exports a naturality for every type C.* This is (nat) for that symbol.
- *Opaque terms are not allowed in the ends of entries.* Then a user has to make public every construction that stands in a signature. Changing its body changes the types of all lifts, so the promise of sheet §10, "a new body of the same type leaves every use of o valid", fails there.

**The scope of the loss.** Opaque terms at objects over Γ are not affected. An entry S ▸ T whose places contain an opaque term is affected in the same way as one whose ends do. (nat) at a C with an opaque term is lost too, with the same two ways out.

### 5.2 The rest

| | With the rule | With a derived scheme |
|---|---|---|
| Wanted results | all | all. The two rows on naturality are about given constructions. They become one proof for each construction, in place of one statement |
| Strength for visible terms | | the same |
| Trusted base | the rules | also the translation of §3 with one clause for each former, and the lemma on descent of §6, since it writes the types of (lift) and (unit). *Or* the user displays each of these types with a proof that it is right, and the checker needs a rule for what "right" means, which is (nat) again |
| A new former or operation symbol | nothing to add | a clause of the translation, and a proof that types agree |
| Size | the type of h_e has one ⟨h⟩ for each entry | it grows with the bodies of the terms in e, and with their depth |
| Unique types | C is displayed | by a fixed choice in every step |
| Assumptions on the sheet | (nat), (nat-β) | two fewer lines, and a program |

*Elementary signatures only?* If all ends had to be elementary, only the clause for coherences would be needed. But then Core (its end can ; k′), Img (its end c ∘ d) and the signatures with maps of ⊗ in their ends would have to be stated again with more entries. I have not tried this.

### 5.3 Judgment

By the project's standard 14 an addition has to give a wanted result, and (nat) gives none that the scheme does not. But the scheme is not free of additions: it moves the same content into a program that the checker has to trust, and earlier the sheet was changed to get rid of such a program (`morphisms-by-contraction.md`). The rule is the shorter of the two, and it is the one that treats opaque terms. **Recommendation: keep (nat).** The sheet says why, in §6: for visible terms it can be proved, and it is a rule so that the types of (lift) and (unit) can be written without a program that reads the bodies of terms.

## 6. Left

The four points named here before are settled in `reviews/naturality-from-bodies-check-2026-12-23.md`. One is new.

**B-7, settled** (`reviews/naturality-from-bodies-descent-circle-2026-12-23.md`, read). The clause for (effective) uses one derived lemma, that a map of gluing data gives a map of the glued families which preserves lifts. In its proof (effective) stands only at data over the context, so there is no circle. The lemma enters the translation as a symbol with its own clause, because its proof may be deeper than the term that is translated (B-8). It keeps its name in the ends of signatures (C-1 there). It is not an assumption, since its proof comes first and has no (nat) in it.

| Item | Owner |
|---|---|
| Finitely many exports for operations whose source and target both vary, or a proof that there are none. Low priority | "Ask researchers for the smallest kernel" |
| The sentence of §5.3 on the sheet | done, sheet §6 |
