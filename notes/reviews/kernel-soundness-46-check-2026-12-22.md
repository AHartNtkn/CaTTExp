# Check of kernel-soundness §46: tower evidence in C, and the gluing case for (CYL-ind)

*2026-12-22, ledger E30 (and S66). By "Check the strict inner interchange proof", at the coordinator's request. Text: `kernel-soundness.md` §§46.1–46.3 (PR 2208); §46.4 read only where §46.3 uses it. By hand, argument level. My attack on the rule (`cyl-ind-attack-2026-12-22.md`) was finished before I read §46. I read the cited statements of Ozornova–Rovelli–Walde (ORW, arXiv:2603.11005) in the paper.*

## Verdict

| Part | Verdict |
|---|---|
| §46.1 | **Correct.** (S-conj) fails in C at tower evidence. The proof that f is not invertible should cite ORW Remark 5.15 directly. The example at `inv` shows only the missing flag. The failure that no flag repairs needs a mark like `ps` (§1) |
| §46.2 | **Right idea, wrong list.** Row (I) is sound with the flag. INIT and BREP at `inv` entries, FULL-uni and SUB-uni belong in row (II), with counterexamples (§2). (S-conj) at tower-read schemes belongs in row (I). **(GB-cut) is row (I)**, except at the two marked rows (§3) |
| §46.3 | **Holds, with three repairs (§4):** compared evidence read as a primitive path; user property schemes compared too; the argument run at diagrams, so that ind may occur under a binder |

So the adoption of (CYL-ind) stands, given the repair at user property schemes. The full kernel has no sound reading in C alone, as §46.2 says.

## 1. §46.1

**The facts.** ORW Definition 5.14: a walking coinductive isomorphism is an L-trivial cell complex ℰ with a free map u : 0 → 1. Remark 5.15: 0 and 1 are distinct objects and u is not invertible, by Lemma 5.10. That is all that is needed. The text's detour through "ℰ would be ∗" is true, but it leaves a step out: from u invertible to every cell of ℰ invertible.

**The P-tower.** The evidence exists in ℰ: ℰ → ∗ is ∞-surjective, so g, η, ε and all later cells can be chosen by lifting against boundaries. This does not depend on the orientation of η.

**The certificate P ⊑ Inv.** It needs two templates, since P's η points the other way from Inv's r:
- the root t, a P-cell, with s = s′ = π_g(t), l := ε and r := the P-inverse of η;
- the P-inverse π_g(t) of a P-cell, with s = s′ = t, l := the P-inverse of η and r := ε.

Every marked cell is again an instance of one of the two. So the family is cyclic and passes the grammar.

**What it shows.** The conclusion "f inv by conj" is false in C if `inv` is read as "invertible". It is true if conj passes on the flag, since f does have a tower. So at P = Inv the example shows that the flag is lost. It does not show that (S-conj) fails *whatever is propagated*, which §46.2 says.

For that, take P := ps. Suspend once, so that f has hom-dimension ≥ 1. 1_x is `ps`, and conj along c gives f `ps`. By Theorem 2.2′ that says x ⊗ f is invertible for every x, which for generic x means that f is. There is no weaker reading to fall back on, because `ps` is not a tower. The text mentions this case in its last sentence. It should be the main example.

## 2. §46.2: the list

**Row (I) is sound in C when the flag is inherited.** I went through the rules.
- (OP-inv), (INV-fac), (INV-obj): inverses, laws and laws of laws are again pastings of the same kind, with entries from the given towers. This is the closure certificate of Inv, run coinductively.
- (DES-inv), dinv, inv-intro, can: finite steps on towers.
- (LIFT-inv), (LAM-inv): restriction is an equivalence, or an equivalence onto a sub-object, and the tower's entries lift with it. For FULL this is clear. For SUB the entries have to lie in the sub-object, which for an `inv` profile means that they are genuinely invertible. **So at SUB this is row (II)**, like (SUB-cons).
- (SUB-tail) and rel: they conclude a tower from a genuine sub-object or a genuine `grpd_k`, so they add no new tower.

**Missing from row (II).** The text puts "the INIT rows" in (III), and BREP at an `inv` entry in (I). Both are wrong, and FULL-uni and SUB-uni are not listed for `inv`.

*Counterexample.* Let Y be ℰ with 0 and 1 identified, x its point and f : x → x the image of u.
- f has a tower. By ORW Lemma 5.10 no generating cell of Y, and no pasting of generators, is invertible. So the only invertible loop at x is 1ₓ.
- The coinductive completion of Y is Bℤ, with f the generator. So no tower joins f to 1ₓ.

Then:

| Rule | Input | Why there is no output in C, even up to tower-sourced comparisons |
|---|---|---|
| INIT recursion, BREP's legs | Δ := (X : ⋆, x : ⊤ → X, (f : x → x)^inv), the model (Y, x, f) | μΔ is Bℤ. A map Bℤ → Y sends the generator to an invertible loop, so to 1ₓ, and that is not joined to f |
| (FULL-uni) at c(p) := p `inv` on L := Hom_Y(x, x) | the point f | a lift is an invertible loop joined to f |
| (SUB-uni) at the profile `inv` | the map Bℕ → Y given by f | the core of Y at x is a point, so a lift is constant, and it is not joined to f |

Marked colimits and localisations are instances of the first row, and marked limits are its dual. So **every former that takes an `inv`-marked entry in its input is in row (II).** This is the laundering of `cyl-ind-uinv-check-2026-12-22.md` §2, seen from the other side.

The remark that BREP-cone at a strong morphism with tower components gives a tower is about something else, a morphism between two given models. I did not find a proof or a counterexample for it.

**Too strong in row (II).** "(S-conj) for any P". If every mark named in P's clauses is Inv or a scheme of the same kind, then P is read as a tower throughout. The projections of `mark-schemes.md` §9.6 build the transported tower from cells that exist in C, with flagged marks. So that case is row (I). (CYL-ind) stays in (II), because A may mention any former.

**"What C still models".** "Every row-(II) rule restricted to tower-free evidence" is not closed under substitution: an `inv` variable may be filled by a tower. A mark that tracks this is `uinv`, which was rejected. What is true, and enough: **C models the kernel without the tower sources** (clock, cyclic certificates).

None of this harms the full kernel. In the gluing and in the coinductive model every `inv` cell is an equivalence.

## 3. (GB-cut_{ρ,n}) in C at a tower ball

It reads b as a cell of the space B of the row and asks for a cell of H over it. For the five unmarked rows, r : H → B is an equivalence of objects, by closedness, the unit or the shape comparison.
- *n = 0.* b is an operation and carries no `inv`. Nothing changes.
- *n ≥ 1.* Paste b with a and with the inverse that a's tower supplies. The result is a cell of B with boundary r(u). An equivalence lifts any cell, invertible or not, so c exists.
- c has a tower, because an equivalence lifts towers. ε is built from the comparison of r and one cancellation cell of a, so it has one too.

So these rows are **row (I)**. This agrees with their derivation from BREP: they use Λ on cells and (LAM-inv), at sorts without `inv` entries.

For (×-out) and marked evaluation, b must also carry `mix`, which is read absolutely. The cut is sound when that mark is genuine. It fails if the mark came from (MIX-intro) or (INV⇒PS) at a tower. So the failure belongs to those two rules, which are already in row (II).

## 4. §46.3: the gluing case

**Step 1, cells of c are equivalences: holds.** Cite Part II §3 beside §39.6, since §39.6 does not cover the clock.

**Step 2, E_δ is contractible: holds after two repairs.**
- **R1, the comparisons.** The text says that the Q-comparisons "are `inv` cells" and later calls them recursive. The adopted rule has a primitive judgment e ≈_c e′, so the step must be stated for that.
  - *Displayed side:* q is read as a path over c between displayed towers, so the pair (e′, q) ranges over a based path space.
  - *Syntactic side:* a point is a closed (δ′, c, q). It has to be joined to (δ, 1, refl) in the realization. (CYL-ind) itself gives the joining cylinder: take A to be the type of cylinders from (δ, 1, refl) to (δ′, c, q), with d := 1. That is a derivation in the syntax, so it is not circular. The same argument one level up gives contractibility.
- **R2, user property schemes.** With no comparison there, E_δ is contractible on the displayed side only if the scheme is a property there. A certificate that rests on the coinductive reading does not give that (`cyl-ind-attack-2026-12-22.md` §1). Step 2 needs the comparison at every user scheme. The built-in marks are fine.
- *Object entries.* A point is a closed object Z′ with an `inv` map from Z. Here contractibility is the univalence of the gluing at objects. It holds, since triples are taken over a univalent base, but it should be said.

**Step 3, A is a family over E_δ: holds**, relative to §46.4 and so to Theorem R for BREP with an open body. "Unique up to contractible choice" gives naturality only when the problem being solved varies along the path. §46.4 does this induction for bodies. The mark row for user schemes is not circular: the instance of the rule used there is at a proper subterm.

**Step 4, ind(d) lies over the transport: the argument is right, and it is the step that was owed.** It needs p ↦ 𝓛N(ind(d)[p]) to be a *section*, that is, natural along the paths of E_δ. The text takes this for granted. It holds because closed instances along a diagram of equivalences are given by the translation of ind itself, which is the next point.

- **R3, ind under a binder.** §46.3 interprets ind at single points of Gl. A term ind(…) may also occur in the body of a BREP. Then Theorem R needs its value at diagrams of models, and there the legs between the objects are arbitrary strong maps, not equivalences. No row for this is given. (S-conj) has one, since §32.3 (B2) translates conj componentwise.

  *The row, as I would write it.*
  1. For a diagram shape J, the translated cylinder c^J consists of `inv` cells at every vertex and has `inv` transitions. So it is an equivalence of J-diagrams.
  2. Based path spaces in a category of diagrams are contractible for every J, since equivalences of diagrams are detected at the vertices. So steps 2–4 apply in Gl^J, relative to prescribed end faces.
  3. On the syntactic side, take ind at the apex. For a leg λ, the square between λ applied to ind at the apex and ind at the end is ind again, over the apex telescope, with base d's own square. The leg sends the apex cylinder to the end cylinder, so the type is well formed. The square is `inv` by the mark clause.

  With this row the case is complete at sketch level. J = a simplex of equivalences gives the naturality that step 4 uses.

**The list of possible failures.** (iv) should refer to the primitive comparison and to R2. The others are right. My own attempt found no further failure.

## 5. Open items

| Item | Owner |
|---|---|
| Apply §2's corrections to §46.2; R1–R3 in §46.3; `ps` as the main example in §46.1 | "Prove the whole kernel sound" |
| The comparison at every user scheme, in draft §5.1 (R2) | "Settle what the surface may identify" (S66) |
| BREP-cone in C at tower components (§2). It arises only with tower sources, and there C is not used as a model | none needed |
| A second reading of R3's row | the coordinator to assign |
