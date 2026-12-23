# Review: the hand evaluation of the tensor inverse (canonicity-algorithm.md §§7.6–7.6.3)

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request. I read §§7.6, 7.6.1, 7.6.2 and 7.6.3 of `notes/canonicity-algorithm.md` on main, against `conjectures/answered/free-arrow-proof-2026-12-23.md` §§1–4 and sheet §6 (arrow). I checked every type step by step. Argument level.*

## 0. Verdict

**The values hold in all three cases, and no case gets stuck.** The values are i⊗i, κ(e) and e_{(i,η₂)}, with unit letters. The termination order holds, with two calls added (§4).

The types do not hold as written, in four places. Each is repaired by a move along cells that the evaluator already has. None changes a value.

| | Where | What is wrong | Repair | Value |
|---|---|---|---|---|
| V-1 | §§7.6.1, 7.6.2, 7.6.3 | The premises p, q, r of (arrow) at j ≥ 1 are given literal labels of Q. Their types must be s[0] → t[0] and so on, which are joined to the labels' types only by the β cells of the lower lifts. The β cells at a generator of dimension ≥ 1 are moved cells too | write the moves (§1). Transports along β cells occur from (1, 1) on, at every step of (arrow) at j ≥ 1 | unchanged |
| V-2 | §7.6.3, move 2 and step 1 | ζ(i⊗i) := η₂ is ill-typed. The faces of i⊗i go to η₂⁻ ; 1 and 1 ; η₂⁺ | ζ(i⊗i) := Op(η₂), the pad. ζ is the map v of proof notes §3. Step 1 is then a transport along unit-cancellation cells | unchanged |
| V-3 | §7.6.3, step 5 | "each is (coh-β) up to a unit coherence". At closed values the comparisons to the constant diagram are β cells of rec, such as ζ(i⊗0) ≡ 1₀, not refl. So (coh-β) does not apply | the general form of §2.3, as at step 6 | unchanged |
| V-4 | §7.6.3, step 6 | the word κ_pad · e · κ_pad′⁻¹ is right only if κ_pad points from the unpadded end to the padded one | say so: κ_pad := \|k\|⁻¹ for the transport cell k : padded ≡ unpadded | unchanged |

So two sentences of the note have to change:
- **§7.6.1:** "There is no padding and no transport at (1, 1)." There is no padding, but there are transports.
- **§7.6.2:** "(coh′) transports enter only through the collapse." Transports along the β cells of lifts enter at every (arrow) step at j ≥ 1. Only the transports along *unit-cancellation* cells come through the collapse, at (1, 2) (V-2 and step 6).

## 1. V-1: transports along β cells, at (D¹, D¹)

**The premises, written out.** (arrow) at j = 1 asks for p : s[0] → t[0]. Here s := [(0,0), (0,1), 0⊗i], so s[0] is the term [(0,0), (0,1), 0⊗i][0]. It is not (0,0). The two are joined by the (lift) cell b⁰_s : s[0] ≡ (0,0). The label i⊗0 has the type (0,0) → (1,0). So the premise is
```
p̃  :=  mv(i⊗0; (b⁰_s)⁻¹, (b⁰_t)⁻¹)                        : s[0] → t[0]
q̃  :=  mv(i⊗1; (b¹_s)⁻¹, (b¹_t)⁻¹)                        : s[1] → t[1]
r̃  :=  mv(i⊗i; k⁻, k⁺)                                     : s[i] ; q̃ → p̃ ; t[i]
```
- k⁻ joins (0⊗i) ; (i⊗1) to s[i] ; q̃. It is one coherence built from bⁱ_s, which is itself moved along b⁰_s and b¹_s, and from the cell that mv gives between q̃ and i⊗1.
- k⁺ is built the same way from p̃ and bⁱ_t.
- mv is the sheet's move, one coherence (sheet §11, *Cells of cones*).

So
```
d  :=  rec_T( [ s,  t,  [p̃, q̃, r̃] ] )
```
Proof notes §1 says the same in general: the lift is the centre of the fibre, and it is reached by moving along the path from the image to the intermediate value.

**The β cells are moved too.** The (lift) cell at i is mv([p, q, r][i]; cells at 0 and 1) ≡ r, not [p, q, r][i] ≡ r. The same holds at every β of a recursor at a generator of dimension ≥ 1. In §7.6.2, step 3 is u(η₂) ≡ m₁(i, i) after moving along the β cells and SC cells of the faces.

**The value.** Each mv is a coherence over a context with cells of type ≡. Its arguments are closed β cells, which are not refl. So it is evaluated by the general form of §2.3, as §7.6.3 step 6 already does: the leg to the pattern, and then the pattern's value. That value is the moved cell whiskered with the values of the |k|, and these are identity letters (E2), since a β cell has the value of an identity (sheet §2, "In SC").

So the table of §7.6.1 is right as a table of values. Its witnesses gain one coherence letter for each move. This is the same in §§7.6.2 and 7.6.3, at every (arrow) step at j ≥ 1. It terminates because each move is along cells of lower dimension that have already been built.

## 2. §7.6.2, (D², D¹): what holds

- **pad.** The labels are as in proof notes §2 at j = 1. Ends 0 and 1 get x⁻₀ and x⁺₀ at both vertices and an identity at i⊗0 and i⊗1. The edges 0⊗i and 1⊗i get x⁻₁ and x⁺₁. ∂ᵢ at j = 1 is s[i] ; q → p ; t[i], so the square's type is x⁻₁ ; 1 → 1 ; x⁺₁, as the note says. Op(α) passes SC, because the units vanish in the strict value.
- **The sides.** S₂ is taken at L = ∅, R = (I), Z = Q. So E₁ is E at j = 1 with these sides, and A(T₁) = (T₁, I ▸ Q). pad α lies in C₁(M(–, I; Q)). The residual β is needed for rec_{T₁} with the side I, as the note says. (arrow) at j = 0 inside s_y, with Y⃗ = (I), handles its side itself and uses no residual.
- **Steps 1–7.** Each holds as a cell, once moved as in §1:
  - step 2 is the plugging associativity, an SC letter;
  - step 4 is rec_{T₁} and the residual;
  - step 5 is (arrow) at j = 0 and j = 1;
  - step 7 is (arrow) at j = 2.
- **Step 6.** κ(α[i]) is the operation over the subglobe of α[i], with its ends padded. It is not α[i] moved. Op(α)[i] ≡ κ(α[i]) is the coherence case: the same value and the same support. Its faces are joined by the compatibility of proof notes §2, which is "applying h to pad x is pad(h x)" with h the plugging of i.

## 3. §7.6.3, (D¹, D²)

- **Moves 1 and 3** hold against proof notes §4: P := B₁ ⊗ B₁ attaches one 2-cell; P ⊗ I attaches the top of its cylinder, by (2, 1); contracting and unpadding are as quoted.
- **V-2, at move 2.** The collapse ζ : B₁ ⊗ I → B₂ sends the end B₁ ⊗ {0} to the point 0, so i⊗0 goes to 1₀. Likewise i⊗1 goes to 1₁. 0⊗i goes to η₂⁻ and 1⊗i to η₂⁺.

  So ζ(i⊗i) has to have the type η₂⁻ ; 1₁ → 1₀ ; η₂⁺, which is the type of Op(η₂), the pad of η₂. η₂ itself has the type η₂⁻ → η₂⁺. So ζ is the E⁰-lift of pad(η₂), which is the map v of proof notes §3 at j = 1.

  Step 1 then reads η₂ ≡ mv(ζ(m′(i, i)); λ, ρ). Here λ : η₂⁻ ; 1 ≡ η₂⁻ and ρ : 1 ; η₂⁺ ≡ η₂⁺ are the unit-cancellation cells, and the cell is the generator part of u ; v ≡ 1_{B₂} (proof notes §3, (a)). So a transport along unit-cancellation cells already occurs at step 1, and not only at step 6. Its value comes from the general form, and the letters are units.
- **Step 2** holds as an SC letter over the generic three factors, with the face comparisons moved, as in proof notes §4, fourth bullet.
- **V-3, at step 5.** The cells contracted here are the comparisons between the ends and the constant diagrams. At closed values they are β cells of rec_{B₁} at constant data, not refl. So step 5 goes by the general form, like step 6, and its letters are units. The value is unchanged.
- **V-4, at step 6.** mv(m; k_a, k_b) has the value |k_a|⁻¹ · m · |k_b|. With k : padded ≡ unpadded, the word is κ_pad · e · κ_pad′⁻¹ exactly when κ_pad := |k_a|⁻¹, a cell from the unpadded end to the padded one. Its image in a free shape's normal form is the bare generator, as the note says.

## 4. Termination

The note says that (k, j + 1) calls (k + j, 1) and (k, j), and that (k, 1) calls (shape) at k. This is true but incomplete. Proof notes §4 also uses the comparison on the faces of B_k ⊗ B_{j+1}:
- (k′, j + 1) for k′ < k, from ∂B_k ⊗ B_{j+1};
- (k, j′) for j′ ≤ j, from B_k ⊗ ∂B_{j+1}.

So **these calls are added**, and the order is:
- the tensor cases by (j, k), lexicographically. (k+j, 1) and (k, j) have a smaller j, and (k′, j+1) has the same j and a smaller k;
- below them, (shape) by k. (shape) at k calls E at k − 1, that is (shape) at k − 1 and (arrow), and never a tensor case.

The moves of §1 are along cells already built, of lower dimension. The gluing of pasting contexts and of lists, at the end of proof notes §4, comes after all disk cases, one generator or one factor at a time. So the recursion is well founded.

## 5. Open items

- **Write V-1 to V-4 and §4 into §§7.6–7.6.3.** This is wording and witnesses only, with no value changed. It goes to the author, "Build comparison cells for closed binders", and is entered on the ledger under S107.
