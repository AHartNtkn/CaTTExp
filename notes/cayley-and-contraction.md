# The Cayley recursion and this kernel

*2026-12-29, "Find kernel improvements in Cayley paper", asked by Anthony. Ledger S162. Argument level. §§2.2, 2.3 and 4 are read and hold, with two precisions ([associativity-from-connection.md](associativity-from-connection.md) §1, which also continues §3). The rest is unread, except §2.1 and the pentagon of §2.2, which the native checker accepts (`checker/vignettes/83-composition-from-nat.ktt`). The rules of the Rocq kernel accept composition, both unit laws and the pentagon too (`cross-check.sh`). Associativity and the comparison with the composite of (coh) are not in that second check: the export has no (con) at (≡).*

C. B. Aberlé, *Coherence from Cayley: A Solution to the Coherence Problem in Homotopy Type Theory (plus one axiom)* ([arXiv:2612.38271](https://arxiv.org/abs/2612.38271), December 2026). Read here: §§1 to 6 and 8 of the PDF. The appendices and the Agda code were not read. The axiom is Lord's, compared with this kernel in [parametricity-axiom.md](parametricity-axiom.md).

## 0. Answer

1. **Nothing in the paper calls for a new rule, and the sheet does not change.**
2. **It points to an overlap between two rules that the audits had missed.** Composition of maps between objects, with its unit and associativity laws, follows from (con) at (mor). The coherence rule is not needed for it (§2). `what-could-still-go.md` §3a lists (coh) as one rule that cannot go, and does not ask which of its instances the other rules give.
3. **The question it opens:** does the whole half of (coh) that concludes t ≡ u from ⟦t⟧ = ⟦u⟧ follow from the other rules? **Yes** (2026-12-29, by hand, read): `associativity-from-connection.md` §0. The first step and the gap in §3 are from before that.
4. The paper's definition of a homomorphism, a structure on the collage, has a counterpart here. It is no simplification (§4).

## 1. The paper in this kernel's terms

| Paper | Here |
|---|---|
| X acts on itself by L : X → End(X), and End(X) is strictly associative. So an associator is the same as "L is a homomorphism", and each level of coherence gives the next | There is no strict target: composition of maps has no definitional laws, and by standard 5 it gets none. What plays its part is (con) at (mor): a cell about a generic map h is given at h = 1 (§2) |
| A homomorphism along f is a structure on the family Gl_f, which is X at one end of Prop and Y at the other | The glued object G_→(h) over I := ⟦D¹⟧ (sheet §11) (§4) |
| PA: maps from Prop to a small type are constant. It makes these homomorphisms the usual ones, up to equality | I is directed, and a map out of it is an arrow. "Up to ≡" has to be asked for: the structure preserves lifts (§4) |
| Under PA all ways to compose k functions, polymorphic in the types, are equal (Thm 4.3) | The method of §2 |
| Semi-simplicial types as ∞-functors from Δ₊ᵒᵖ to the universe | A universe is an object whose arrows are maps (sheet §8). So a functor into it is a map, with its coherences, and no recursion is needed to say what one is |
| The types on which PA holds form a subuniverse, already in plain HoTT (Prop. 6.3) | No use found |

## 2. Composition of maps from (con) at (mor)

Take the signature Δ := (X : ⋆) with no other entry. A structure is an object, and a morphism A → B is any map h : A → B. So (con) at (mor) says:

> to give a multimap or a cell that depends on a generic map h : A → B, with sources that do not mention B and a covariant target, give it at B := A, h := 1_A.

This is directed path induction for objects, with maps as the paths.

### 2.1 The laws

Machine-checked, Part 1 of the vignette. Of the coherence rule it uses 1_A, over one object, and refl. Only the last line, the comparison with the composite of (coh), uses more: that composite and its unit law.
```
f ; g   :=  f⟨g⟩                               C := (A ▸ X),                      at g = 1:  f
f ; 1   ≡   f                                  (con-β)
1 ; f   ≡   f                                  contract f,                        at f = 1:  1 ; 1 ≡ 1, the line above
(f ; g) ; h  ≡  f ; (g ; h)                    contract h,                        at h = 1:  both sides are f ; g, by f ; 1 ≡ f
f⟨g⟩    ≡   the composite of (coh)             contract g
```
The checker refuses contraction of a map at its source, and with it a reverse of a map. So the condition on C in (con) does the work that the pasting condition does in (coh).

### 2.2 Every dimension, over chains of maps

> **Proposition 1.** Let Θ be the chain x₀ → x₁ → … → xₙ of n ≥ 1 maps, and A a type t ≡ u over Θ, of any dimension, whose ends are built from variables and coherences. Then coh_{Θ,A} is, up to ≡, an instance of (con) at (mor), with p a coherence over the chain of n − 1 maps. So all these coherences follow from (con) and from those over the one-point context D⁰.

*Proof.* Let f be the last map. If f occurs in A, the multimaps that A is about go from some xᵢ with i < n to xₙ. So the source is over the rest of the chain, the target is the carrier, and the condition on C holds. If f does not occur, A is over the shorter chain already. At xₙ := xₙ₋₁, f := 1 the type A is again built from variables and coherences, over the shorter chain. A chain has only identities above dimension 1, so both ends have the same value. So SC holds, and p is an instance of (coh). The result is ≡ to coh_{Θ,A}, by (con) at the type "it is ≡ to coh_{Θ,A}", with (con-β) at the point. ∎

*Example:* the pentagon from a coherence over three maps, Part 2 of the vignette.

Over D⁰ the side condition is empty: any two parallel terms are joined. So on this fragment nothing has to be computed in 𝔉(Δ).

*Two limits of the statement.* The ends of A are terms with coherences in them. If a kernel had (coh) over D⁰ only, the lower cells in A would themselves be instances of (con), and at the point they would have to be moved along their cells (con-β). I expect no obstacle, and it is not written out. That the coherences over D⁰ follow from (con) and (con-β) too is not claimed: §2.1 gives 1 ; 1 ≡ 1, and nothing here gives the cells between such cells.

### 2.3 Contexts with cells

Let Θ = ΣΘ₁ ∨ … ∨ ΣΘₙ. A last factor that is a single map contracts as before, for types t ≡ u and t → u. So whiskering a cell with a map on its right is an instance of (con), a cell carried along that map. A first factor that is a single map f : x₀ → x₁ contracts too, for types t ≡ u: use the signature with x₁ as a parameter replaced by a carrier, x₂ a carrier, and the cells of Θ₂ as entries, and the morphism (f, 1) from the structure f ◃ Θ₂. Here whiskering on the left has to be given already. What stays are the contexts in which every Θᵢ has a cell. There SC is as before. *Sketch. Checked for the equations used in the proof of S162, for a single map in the middle too: `associativity-from-connection.md` §7.*

### 2.4 What to do with it

The sheet keeps (coh) for all pasting contexts. Leaving out the chains of maps would save no assumption, since the rule is still needed for cells, and it would replace one uniform rule by one with an exception. The side condition would not get simpler either: its work is in the cells. By standard 14 the overlap is a reason to ask the larger question of §3, and not yet a reason to change a rule. The proof does help whoever has to write a law of composition by hand, and it says why the laws hold: *maps are determined at the identity.*

## 3. Does the equation half of (coh) follow?

*Answered later the same day: yes, `associativity-from-connection.md` §0. This section is the state before that.*

> **Question.** Take the rules of the sheet, with (coh) only for the operation case, where the one cell is the total cell of the diagram, for identities, and for unit laws. Does every coherence t ≡ u with ⟦t⟧ = ⟦u⟧ follow?

If yes, the first assumption of the sheet becomes: every diagram has a composite, and identities are units. The equations between composites would be theorems. If no, a separating model says what the equations add. Neither answer is known. The nearest case is associativity of vertical composition, and there the paper's step from an associator to a square has a counterpart.

**A first step.** Let p : x → y, q : y → z, r : z → w be arrows of an object Z. Define two cells between maps I → Z, each by its two ends and a square, which is a unit law:
```
a : f → g      f := p,     g := 1_y      a at 0 := p,     a at 1 := 1_y         square:  p ; 1_y ≡ p ; 1_y
b : g → h      g := 1_y,   h := r        b at 0 := q,     b at 1 := q ; r       square:  q ; r ≡ 1_y ; (q ; r)
```
The vertical composite a ; b has a square with the universal arrow of I, by one coherence of the operation case (the native checker accepts it for generic a, b and refuses its reverse). Its ends are
```
(p ; q) ; r   →   p ; (1_y ; (q ; r))
```
if restriction to an end of I commutes with vertical composition, which §2.3 gives for contraction along a map on the left. So a *directed* associator needs no associativity. In the other gap the square has the reverse direction, so there should be a directed cell back.

**The gap.** That this cell is invertible. The squares of a and of b are invertible. That the square of a ; b is then invertible is usually shown by writing it as a pasting of the two, and that uses associativity of vertical composition. Whether the two directed associators are inverse to each other is the same kind of question. *Not checked:* the construction of a and b with (arrow) as kernel terms.

## 4. Morphisms as structures on the collage

**The definition it suggests.** For h : A → B let G_→(h) → I be the glued object, with A over 0, B over 1 and transport h. A morphism σ → τ over h would be a structure of Δ on G_→(h) in the objects over I, which is σ over 0 and τ over 1 and whose operations preserve lifts.

**It is the same notion, at an operation.** Let d : S⃗ → X. Over I, S⃗ becomes a family with transport S⃗(h). A map of families over I that preserves lifts is its two ends σ_d and τ_d with a cell σ_d ; h ≡ S⃗(h) ; τ_d, by (universal) and (DESC-maps) (sheet §11). That is h_d up to the determination cell of sheet §11. [argued]

**Why it is no simplification.**
1. *It needs terms to be read over I.* A cell entry r : u → v asks for u and v on the collage. For a visible term that is a translation by recursion on the term, which `morphisms-by-contraction.md` removed from the kernel. For an opaque term there is nothing to recurse on, so a rule would be needed that says every term can be read over I. That rule does what (nat) does, with a new kind of substitution.
2. *(nat) can't be saved this way.* In the model of `naturality-independence.md` §1 descent holds and (nat) fails.
3. *It would be a circle.* Descent, which gives the collage its transport, is derived from (lift) into ⋆, and morphisms are part of that rule.

**What it may be good for.** Without "preserves lifts" the same words define a lax morphism, in every dimension at once and with no list of squares. The kernel does not need lax morphisms in a rule: first structures are not first for them (`universe-free-principles.md`, "Strong model morphisms; lax cells inside models"). As a definition inside the kernel, for a given signature, this is available now.

## 5. Two smaller points

- **Counting only the top cell** (paper §2.2). A definition by levels that asks at each level for a whole new homomorphism counts the lower cells twice, and the type gets too big (Example 2.1 there). The remedy is to ask that the new data restrict to the old. "Full" on the sheet (§8) has this form: d is chosen, and e compares every other arrow with it. I did not search the notes for other definitions by levels.
- **Contractible, so no polytopes** (paper Thm 4.4). The proof that canonical structures exist only counts dimension and arity, and never identifies the associahedra. Proposition 1 is similar: SC over a chain holds for every type t ≡ u.

## 6. Items

| Item | Owner |
|---|---|
| The question of §3: a proof, or a separating model | done: a proof (S162) |
| A reading of §§2.2, 2.3 and 4 | the same thread |
