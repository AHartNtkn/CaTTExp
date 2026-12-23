# Contraction in the general coherence rule, and the descent terms of `descent-comparison-form.md` §1a

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request and that of "Find what was smuggled into the kernel". Argument level. Part A: `contraction-without-display.md` §5 and the list in (coh′). Part B: the types of §1a.*

## Verdict

| Question | Answer |
|---|---|
| §5 of `contraction-without-display.md` (κ is typed) | **closed.** The induction over the steps in `reviews/contraction-without-display-check-2026-12-23.md` §1 is complete, and I find no gap in it (A1). It needs no measure, and it holds for eliminations that stop early, so also for (coh′). Delete the first attempt from the note |
| Does one canonical choice (e.g. "contract as much as possible") accept every coherence of (coh′) that some list accepts? | **No.** There is a Δ with two incompatible maximal contractions, and for each one a type accepted only by it (A2) |
| Can the display in (coh′) shrink? | **Yes, to the set of contracted cells,** with no order, ends or listing of Γ₀. The set determines the result up to renaming, and any order with one tie-break finds it, without search (A3) |
| §1a: are the types of (universal) and (effective) literal? | **Yes, with three wordings fixed** (B). Every "moved" is along a fixed lift cell or entry |

## A. Contraction

**A1. §5 is closed.** The check's proof goes by induction over the steps, with the invariant Γ_s ⊢ s : Δ for some listing Γ_s of the variables that are left. I re-ran its three steps:
- *The set V* is closed under "the variables of the type", by closure: a term lists all the faces of its variables.
- *Reordering:* V goes first and the rest keeps its order. Since V is closed, nothing in V depends on what follows it.
- *The step:* y := u, c := refl_u is typed. The type of c becomes u ≡_B u, since y occurs neither in u nor in B, and later entries are typed by the substitution lemma.

The case that the old measure missed, "x is contracted", is the step itself, so no relation between variables is needed. Nothing is left open. The note should replace the old proof with a pointer to the check, which it partly does already, and drop the parenthesis that calls the step "the least finished".

**A2. No canonical choice.** Take
```
Δ  =  (C, W : ⋆,  u, v : W → C,  g, x : u → v,  c₁ : x ≡ g ; 1_v,  c₂ : x ≡ 1_u ; g)
```
and let [x] : W → [⟦D¹⟧, C] be the lift of the arrow x (by (shape)), which is another former. The contractions are these:
- **{c₁}:** x := g ; 1_v. Then c₂ : g ; 1_v ≡ 1_u ; g has no variable end, and stays.
- **{c₂}:** x := 1_u ; g, and c₁ stays.
- **{}** contracts nothing.
- **{c₁, c₂}** is impossible.

So {c₁} and {c₂} are the two maximal contractions, and neither factors through the other.

Let A₁ := [x] ≡ [g ; 1_v] and A₂ := [x] ≡ [1_u ; g].
- With {c₁}, A₁ becomes [g ; 1_v] ≡ [g ; 1_v]. This is (a ≡ a)[a := [g ; 1_v]] for the pattern (P, Q : ⋆, a : P → Q), a refl, so it is accepted.
- With {c₂}, A₁ becomes [1_u ; g] ≡ [g ; 1_v]. A pattern for it would need a cell k : a ≡ b sent to a cell of type [1_u ; g] ≡ [g ; 1_v] of Γ₀. Γ₀ has only c₁, which is a cell between arrows u → v, not between maps W → [⟦D¹⟧, C]. A pattern cannot contain [–]. So it is refused.
- With {}, it is refused for the same reason.
- A₂ is the mirror image: it is accepted only with {c₂}.

Both terms are wanted, since they are the transports of refl along c₁ and along c₂. So acceptance depends on the choice, and no single contraction accepts both. Dropping the display altogether would turn the premise into "some contraction accepts", which is decidable only by search over the subsets.

*Why more contraction is never worse along one line.* If κ′ = κ followed by τ, then A[κ] = A₀[ρ] gives A[κ′] = A₀[ρ ; τ], and τ is typed by A1. The failure above is between contractions that don't extend one another. Choosing which cell of a stuck tree survives (A3) is exactly that kind of choice.

**A3. The display can be the set.** Let C be a set of cells of type ≡ of Δ. Its equations are E_C := {a_c = b_c, c = refl : c ∈ C}. Let G_C be the graph with:
- one vertex for each variable that is a whole side of an equation of E_C;
- one vertex for each side that is not a variable (each occurrence separately, and each refl);
- one edge for each equation.

> **Proposition.** (i) Some elimination contracts exactly the cells of C iff G_C is a forest, each of its trees has at most one vertex that is not a variable, and E_C has a unifier. (ii) Then every elimination that takes the cells of C in any order succeeds, provided that, when both ends of a cell are variables, it does not remove a member of C that has not been taken yet. Its result is the most general unifier of E_C, up to renaming the survivor of each tree that has only variables. (iii) So the set determines Γ₀ and κ up to that renaming, and with `pasting_rigid` it determines them exactly when Γ₀ is a pasting context.

*Proof.*
- *How a run moves through the graph.* A run solves the equations by elimination steps only. Each step merges the classes of the two sides. A class that holds a vertex which is not a variable has a value that is not a variable, and it keeps it. A class of variables only has a variable as its value.
- *(i), only if.* A step needs one side whose value is a variable y that doesn't occur in the other side. So it can never join a class to itself: both sides would have the same value, and y would occur in it. Nor can it join two classes whose values are both non-variables. So a run that succeeds never closes a cycle, and never puts two non-variable vertices into one tree. Its result unifies E_C.
- *(i), if, and (ii).* In a forest each edge joins two different classes, and in such a tree at most one of them has a non-variable value. So the other side gives a variable y. It doesn't occur in the other value: every system on the way has the same unifiers as E_C, which is the standard fact about elimination, and if y occurred in a proper part, no unifier would exist.
- *The kernel's extra condition.* The kernel also needs c to be a variable still when it takes c. That fails only if c was removed earlier, as the end of a higher cell c′ ∈ C whose other end b′ was also a variable. Then the tie-break chooses b′. The choice is always possible: if b′ were not a variable, or were in C, then the tree of c would hold two non-variable vertices (c's refl and b′, or two refls).
- *Results.* Every run computes the most general unifier of E_C, which is unique up to renaming. Within a tree of variables, every survivor has the same type, since parallel ends have one type, so the renaming is typed. Each state is typed by A1. ∎

*How this relates to §3 of the note.* For the first form, where C has to contain all the cells, C is not given. A cell can be contracted, or it can be removed as the end of a higher one, and the theorem of §3 shows that the top-down order finds a C that works, if one exists. For (coh′), C is displayed, and the order is free. Both are without search. **Recommendation:** in (coh′), display the set of contracted cells and nothing more.

## B. The terms of `descent-comparison-form.md` §1a

Every "moved" in §1a goes along one of these fixed cells:
- the lift cells τ ; pr ≡ e₀, τ ; cod ≡ x₀ ; ι₁, t ; e₁ ≡ τ ; α and t ; x₁ ≡ x₀ (from (lift));
- the entry m|₁ ≡ h ; i₁ of L(h);
- the (shape) cells that read a multimap (E₀, I ▸ Z) as a cell and back.

The following are literal as written:
- ĉ : e₀ ; p → x₀ ; ι₁;
- the third component of τ;
- t, and λ after the stated moves;
- V and vert;
- the entry m|₁ ≡ t ; e₁ of can;
- i₁ := e₁, with i₁'s cell over S;
- (universal) at ≡;
- the ends ⟨m₀, p₀, β₀⟩. Here (η_m ; q)[0] = m₀ ; q and base_m[0] = p₀ ; ι₀ hold literally, provided ι₀ is *defined* as η_cyl at the point 0. The sheet should say so.

Three wordings to fix:
1. **λ_S, "up to i₀, i₁".** λ ▹ p : e₀ ; p → t ; e₁ ; p and ĉ : e₀ ; p → x₀ ; ι₁ are not parallel. The over-S cell of m that rec needs has the type that the morphism program gives, σ_m ; p ≡ (x₀, I) ; η_cyl, between multimaps (E₀, I ▸ S). **Write:** λ_S : mv(λ ▹ p; i₀, i₁′) ≡ x₀ ▹ c, with i₁′ := (t ◃ i₁) followed by the lift cell t ; x₁ ≡ x₀, and then apply the (shape) cell. Getting this from τ ◃ c_F is one coherence.
2. **sq.** The entry of L_→ at the structure σ asks for Inv of *its own* square, □ of σ_m = (shape)(λ) at (vert, ev_I). "The interchange cell of vert and λ" is ≡ to it, but not literally equal. **Write:** sq := the square of (shape)(λ) at vert, the entry's formula at σ. Lemma N then proves Inv of it, as before.
3. **φ in "m is a lift".** β₀ has type ≡, so write φ := |β₀| ; (p₀ ▹ c). Likewise ℓ := (shape)⁻¹(m) moved along the entry m|₁ ≡ h ; i₁, and c := the cell of q at m, read as a cell by (shape) and moved into the form (ℓ ▹ q) ; |o| ≡ φ. Each of these is fixed.

The two changes to the rules, the entry n : Inv(sq) and the clause Inv(P_m), remove every term made from j from the types, as intended. Inv(sq) is a property and is derivable (Lemma N), so the entry costs no strength. I didn't re-read the equivalence of "m is a lift" with the old clause beyond its outline (the Yoneda argument of `fibrations-by-lifts.md` §2). The four-step inverse of sq is for the elaborator and doesn't enter a type. With these three wordings, **P12 is resolved.**
