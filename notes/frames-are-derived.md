# Extra parameters in (nat) and (unit) add nothing

*2026-12-23. Argument level, not read. Carriers only are checked in Rocq (§3).*

On the sheet (`spec/kernel-summary.md` §6), the type C of (nat) and (unit) is over any Γ, stable under substitution. So for a signature Δ over Γ and a map g : G → Γ, C may be over G, σ, τ, h and use entries of G that Δ does not mention. In Rocq this is a *frame* (`framed` in `rocq/Core/Structures.v`). The heads stay those of Δ over Γ, and only C sees G.

**Claim.** Each instance of (nat), (nat-β), (unit) and (unit-β) with a frame is derived, up to ≡, from the instances without one. So the frame is a matter of which head a term has, and it is sound wherever the rules without it are.

Write Δ[g] for the signature over G with the same entries. (nat) and (unit) without a frame may be used at Δ over Γ and at Δ[g] over G.

## 1. (nat)

*Carriers only.* The context of σ, τ, h over G is the same for Δ with the frame g and for Δ[g], and so is 1_σ. The two rules have the same premise and the same conclusion.

*In general* the two contexts differ only in the types of the h_e, at the operations and cells e:

```
h_e  :  (S⃗(1) ; σ_e)⟨h⟩ ≡ S⃗(h) ; τ_e
```

⟨h⟩ on the left is (nat) at Δ in one and at Δ[g] in the other. Go through the entries in order. Suppose the morphisms of the entries before e are identified, by maps θ and θ⁻¹ with θ⁻¹ ; θ and θ ; θ⁻¹ joined to the identity.
1. δ_e : p⟨h⟩ at Δ[g] ≡ p⟨θ⁻¹h⟩ at Δ, for p := S⃗(1) ; σ_e. Its type has the covariant target of the type of e, so it is an instance of (nat) at Δ[g]. At h = 1_σ it is asked for p⟨1⟩ ≡ p⟨θ⁻¹1⟩. Both sides are ≡ p: the left by (nat-β), the right by (nat-β) at Δ after moving θ⁻¹1 to 1 along the cells of step 3 for the entries before e.
2. θ⁻¹ sends h_e to δ_e⁻¹ ; h_e, and θ sends it to δ_e ; h_e. The composites are joined to h_e by coherences.
3. θ⁻¹ sends the entry of 1_σ at e, a (nat-β) cell of Δ[g], to a cell joined to the (nat-β) cell of Δ. That is (nat-β) for δ_e.

Now let C be over G, σ, τ, h, with p : C[σ, 1_σ]. The rule at Δ[g] applies to C[θ⁻¹], whose target is the same carrier or object over Γ, σ. Its premise is p moved along step 3. Its conclusion at θh is C[θ⁻¹θh], and that moves to C along step 2. All moves are along cells of type ≡, by induction on ≡, where G is part of the context. (nat-β) follows from (nat-β) at Δ[g], because at 1_σ the moves are joined to refl by step 3.

## 2. (unit)

Here Δ[g] is not needed. (unit) at Δ without a frame, at the type of each entry, joins [τ] and h at every entry (sheet §11, *Uniqueness*):
- at a carrier X, e_X : [τ]_X ≡ h_X, from p := refl;
- at an operation or cell e, e_e : [τ]_e ≡ h_e moved back along the cells of the earlier entries, from (unit-β) for those cells.

These types are over Γ, τ, h, so there is no frame. A type C over G, τ, h then moves from [τ] to h one entry at a time. For the entry X, put the later entries h_e in the context in the form they have when moved back along e_X. Induction on e_X turns C at h_X into C at [τ]_X, and the same step is repeated for the next entry. G is part of the context throughout. This gives p⦃h⦄ : C from p : C[[τ]].

(unit-β): at h := [τ], each e_X is joined to refl by (unit-β) for it, and the value of an induction at refl is its premise.

The argument has no condition on C, and is the same for Δ first and last.

## 3. What Rocq checks

- `rocq/Core/FramesNat.v`: for Γ, G, g, C any, and Δ any number of carriers, the row of (nat) with the frame equals the row without it at Δ[g]. The row of (nat-β) does too, except for the name of the head in its result. So each typed term with the frame is typed without it, at the same arguments and type.
- `rocq/Core/FramesUnit.v`: for Γ, G, g, C any, and Δ one carrier, first or last, each typed term of (unit) with a frame has a term of the same type from (unit) without one, and at h := [τ] it is joined to p.
- Not checked: Δ with operations or cells, and (unit) at several carriers.
- A detail that the second file needs: C is displayed over a context that also contains p. A type C that mentions p is refused, because then C[[τ]] mentions an entry that does not exist.
