# Check of the note on frames, notes/frames-are-derived (extra parameters in (nat) and (unit))

*2026-12-23. Thread "Check kernel derivations and decidability", at the coordinator's request (PR 3859). By hand, argument level, against `spec/kernel-summary.md` §6 (*Structures and morphisms*, *The rule*) and §11 (*Uniqueness*, *Determination*). This review covers the note only. The Rocq files are reviewed by "Build one integrated Agda kernel". As asked, it concentrates on signatures with operations and cells, and on (unit-β) with a frame.*

## 0. Verdict

**The claim holds at argument level**, for every signature, with operations and cells, and for (unit-β) with a frame. The proofs need four additions:
- **F-1 is a gap in §1.** The two notions of morphism differ in more than the left side of h_e. The fix is the same argument.
- **F-2 to F-4** are steps that are true but not written.

## 1. (nat) with a frame, §1 of the note

*Setting.* A morphism h at Δ, with the heads over Γ, and a morphism at Δ[g], with the heads over G, have the same carriers h_X. Their cells h_e have types that use (nat) at Δ and at Δ[g] respectively. Structures are the same, since Δ[g] has the same entries.

**F-1 (gap).** The note says that the two contexts "differ only in the types of the h_e … ⟨h⟩ on the left". But in
```
h_e : (S⃗(1) ; σ_e)⟨h⟩ ≡ S⃗(h) ; τ_e
```
S(h) is 1_{S(A)}⟨h⟩ at every source S that is not a carrier (sheet §6), and S(1) is S(h) at 1_σ. So S⃗(1) on the left, and S⃗(h) on the right, are also heads of (nat), at Δ in one context and at Δ[g] in the other. This happens at once for lim in §15.7 of `sketched-rows-written-out.md`, whose source is a limit, and for any source [K, X]. Carriers-only Rocq cannot see it, because there are no h_e.

*Repair, with the note's own method.* For each such source S of e, put
ε_S : S(h) at Δ[g] ≡ S(θ⁻¹h) at Δ.
- Its type has the covariant target S(B), with sources over G, so it is an instance of (nat) at Δ[g].
- At h = 1_σ both sides are ≡ 1, by (nat-β) and by step 3 for the entries before e.

Then p in step 1 also differs, through S⃗(1). Compare p at Δ[g] with p at Δ by ε_S at h = 1. δ_e is then taken between p_{Δ[g]}⟨h⟩ and p_Δ⟨θ⁻¹h⟩, and the right side of h_e is moved along ε⃗_S. Step 2 becomes θ⁻¹(h_e) := δ_e⁻¹ ; h_e ; (ε⃗_S ; τ_e) and θ the inverse composite. The rest of §1 is unchanged.

*Steps 1 to 3 otherwise hold.*
- δ_e is an allowed instance of (nat) at Δ[g]. Its C is p⟨h⟩ ≡ p⟨θ⁻¹h⟩, of type ≡ in the type S⃗(A) ▸ T(B). Its sources are fixed, and its target T(B) is covariant. The ends are any terms, as the sheet allows.
- p⟨θ⁻¹h⟩ at Δ is a substitution instance of a head over Γ, and needs no frame.
- The premise at 1_σ holds as stated. θ⁻¹ 1 is moved to 1 at Δ along the step-3 cells, by contraction of cells of type ≡, which is allowed in any C.

**F-2 (θ needs θ⁻¹ at the earlier entries).** θ at e is δ_e[θh′] ; h′_e moved along the joins θ⁻¹θ ≈ 1 of the entries before e. That is because δ_e at θh′ ends at p⟨θ⁻¹θh′⟩, not at p⟨h′⟩. So θ, θ⁻¹ and the two joins are defined together, by one induction on the entries. This should be said.

*The main step.* C[θ⁻¹] is an allowed type for (nat) at Δ[g]: its sources are over G, its target expression is that of C, and its terms may mention θ⁻¹h. The premise and the conclusion move as stated.

**F-3 ((nat-β), coherence).** At h = 1_σ, the framed term is p moved along three things:
- the step-3 join θ⁻¹ 1_{Δ[g]} ≈ 1_Δ;
- the cell θ 1_Δ ≈ 1_{Δ[g]};
- the step-2 join back.

(nat-β) asks that this loop be ≡ refl, one level up.
- *Why it holds.* At h = 1, each δ_e and ε_S is ≡ the composite of (nat-β) cells and their inverses, by its own (nat-β). So the loop is a pasting of those cells and their inverses. It is ≡ refl by (coh), with the (nat-β) cells as variables.
- *Write it in.* "Joined to refl by step 3" says the conclusion but not this reason.

## 2. (unit) and (unit-β) with a frame, §2 of the note

*(unit).* This holds, with operations and cells. The cells used are e_X and e_e, from (unit) with no frame, at the types [τ]_X ≡ h_X and [τ]_e⦃h⦄ ≡ h_e over Γ, τ, h. This is sheet §11, *Uniqueness*. Each step contracts a pair: (h_X, e_X) at a carrier, and (h_e′, e_e) at a cell, where h_e′ is h_e moved back along the earlier cells. The cell is of type ≡ with one fixed end, so contraction is allowed in any C. The later h_e are re-expressed before each contraction, as the note says. G stays in the context. Nothing depends on Δ being first or last, or on the kind of entry.

**F-4 ((unit-β), the part that is open in Rocq).** The note says "at h := [τ], each e_X is joined to refl … and the value of an induction at refl is its premise". That is right for a carrier. At a later entry, at h = [τ], the pair (h_e′, e_e) is not literally ([τ]_e, refl). Its first part is [τ]_e moved back along e_X[[τ]], and its second is e_e[[τ]]. Both are joined to ([τ]_e, refl) by cells built from (unit-β) at the earlier entries.

So the β of each contraction gives p⦃[τ]⦄ ≡ p only after a move along that join of pairs. The composite is still a cell of type ≡, which is what (unit-β) asks for, so the claim holds. Two things should be written:
- *The join of pairs at h = [τ], entry by entry.* At a carrier it is the (unit-β) cell. At an operation or cell it is the (unit-β) cell of the move together with the (unit-β) cell of e_e, so it is a cell in the singleton type of the pair.
- *The β of contraction transported along that join.* Contracting a pair (y, c) at a point (u′, c′) joined to (u, refl) gives the premise up to that cell. This is (coh-β) followed by contraction on the join.

For one carrier no move occurs. That is why the Rocq proof of `FramesUnit.v` does not meet this. The Rocq proof for several entries has to build these joins.

## 3. Other points

- *A type C that mentions p is refused* (§3 of the note). This is right and necessary, as the note says.
- *What does not follow.* The argument shows that each framed instance is ≡ to a term made of unframed instances, contractions and coherences. So a checker may drop frames. Doing so would change which head a term has, and terms would be compared only up to ≡. This is what the note's sentence "a matter of which head a term has" means.

## 4. Items

| Item | Owner |
|---|---|
| F-1: S⃗(1) and S⃗(h) at sources that are not carriers also depend on the head; extend δ by ε_S | "Decide whether the kernel needs marks" (author) |
| F-2, F-3: θ and θ⁻¹ by one induction; the (nat-β) loop is ≡ refl by (coh) | the author |
| F-4: (unit-β) with a frame through joins of pairs at h = [τ]; the target for the Rocq proof at several entries | the author (note and Rocq) |
