# Terms of (nat) and (unit) with extra parameters, from the rules without them

*2026-12-23. Argument level. Read by "Build one integrated Agda kernel", whose corrections are in, and in `reviews/frames-are-derived-check-2026-12-23.md`, whose points F-1 to F-4 are in. Carriers only are checked in Rocq (§3).*

On the sheet (`spec/kernel-summary.md` §6), the type C of (nat) and (unit) is over any Γ, stable under substitution. So for a signature Δ over Γ and a map g : G → Γ, C may be over G, σ, τ, h and use entries of G that Δ does not mention. In Rocq this is a *frame* (`framed` in `rocq/Core/Structures.v`). The heads stay those of Δ over Γ, and only C sees G.

*Scope (2026-12-23).* On the sheet Γ is any context, σ is given over it, and C is over Γ, σ, τ, h. So a parameter in C may also depend on σ (in (unit), on τ), for example the p of "p⟨h⟩ ≡ p if the target of p is over Γ, σ". That is a frame g : G → (Γ, σ), or to an initial part of σ, and Rocq has had it since the same day (`framed`, `rocq/Core/ConstantTargets.v`). This note, and its check in Rocq, are only about frames over Γ. 
- *(unit), G over Γ and entries of τ.* §2 covers this. Its inductions vary h and the cells e_X with τ fixed, [τ] is a term over Γ, τ, and G is in the context throughout. It uses nothing else about G. In Rocq `unit_frame_derived` still asks for a frame over Γ.
- *(nat), G over Γ and entries of σ.* §1 does not cover this. It uses the rule at Δ[g] over G with a new structure σ, but here the σ of the rule is the one that G depends on. The difference is that between the two forms of induction on ≡: in one the first end is fixed and parameters may depend on it, in the other both ends vary. The second gives the first by putting the parameters into the type as a dependent product, which the kernel does not have. Here the parameters would also have to be moved along h, and those that contain σ in both directions cannot be. So I know no term without a frame, and have no proof that there is none. Nothing depends on it, since the sheet's rule has these parameters.

**Claim.** Each term of (nat) and (unit) with a frame has a frame-free term of the same type, and (nat-β) and (unit-β) hold for that term, up to ≡. This is about one term at a time. It is not shown that frames can be removed from a whole derivation, where a term with a frame also occurs inside the types of other terms (§4).

Write Δ[g] for the signature over G with the same entries. (nat) and (unit) without a frame may be used at Δ over Γ and at Δ[g] over G.

## 1. (nat)

*Carriers only.* The context of σ, τ, h over G is the same for Δ with the frame g and for Δ[g], and so is 1_σ. The two rules have the same premise and the same conclusion.

*In general* the two contexts differ only in the types of the h_e, at the operations and cells e:

```
h_e  :  (S⃗(1) ; σ_e)⟨h⟩ ≡ S⃗(h) ; τ_e
```

⟨h⟩ on the left is (nat) at Δ in one and at Δ[g] in the other. So is S(h) := 1⟨h⟩, when the source S is neither a carrier nor over Γ, for example a limit of carriers (F-1). So S⃗(1) on the left and S⃗(h) on the right depend on the head too. Go through the entries in order. The maps θ and θ⁻¹ and the joins of θ⁻¹ ; θ and θ ; θ⁻¹ to the identity are built in one induction (F-2), since the step at e uses the joins of the entries before it.

0. For such a source S, ε_S : S(h) at Δ[g] ≡ S(θ⁻¹h) at Δ. It is (nat) at Δ[g], with target S(B). Its premise is at h = 1_σ, where both sides are ≡ 1 by (nat-β). For the other sources ε_S is refl or nothing.
1. δ_e : p⟨h⟩ at Δ[g] ≡ p⟨θ⁻¹h⟩ at Δ, for p := S⃗(1) ; σ_e, where the two p are compared by ε_S at h = 1_σ. Both are (nat) at the entries before e, since only those entries of h exist in the type of h_e. The type of δ_e has the covariant target of the type of e, so δ_e is an instance of (nat) at the entries of Δ[g] before e. Its premise is at h = 1_σ, where it has to be a cell p⟨1⟩ ≡ p⟨θ⁻¹1⟩. Write β_{Δ[g]} : p⟨1⟩ ≡ p for the (nat-β) cell of Δ[g], and β′ : p⟨θ⁻¹1⟩ ≡ p for that of Δ, moved along the cells of step 3 for the entries before e. The premise is β_{Δ[g]} ; β′⁻¹.
2. θ⁻¹ sends h_e to δ_e⁻¹ ; h_e ; (ε_S ◃ τ_e), and θ goes back the same way. In θ the cell δ_e is taken at θh, so it ends at p⟨θ⁻¹θh⟩, and the joins of the entries before e move that to p⟨h⟩. The composites are joined to h_e by coherences.
3. θ⁻¹ sends the entry of 1_σ at e, which is β_{Δ[g]}, to δ_e(1)⁻¹ ; β_{Δ[g]}. By (nat-β) for δ_e, δ_e(1) ≡ β_{Δ[g]} ; β′⁻¹. So the image is joined to β′, by a coherence.

Now let C be over G, σ, τ, h, with p : C[σ, 1_σ]. The rule at Δ[g] applies to C[θ⁻¹], whose target is the same carrier or object over Γ, σ. Its premise is p moved along step 3. Its conclusion at θh is C[θ⁻¹θh], and that moves to C along step 2. All moves are along cells of type ≡, by induction on ≡, where G is part of the context.

(nat-β) follows from (nat-β) at Δ[g] if the loop of moves at h = 1_σ is ≡ refl (F-3). It is: at 1_σ each δ_e and ε_S is ≡ a composite of (nat-β) cells. So the loop is ≡ a pasting of these cells and their inverses, in which each is used back and forth, and (coh) joins it to refl.

## 2. (unit)

Here Δ[g] is not needed. (unit) at Δ without a frame, at the type of each entry, joins [τ] and h at every entry (sheet §11, *Uniqueness*):
- at a carrier X, e_X : [τ]_X ≡ h_X, from p := refl;
- at an operation or cell e, e_e : [τ]_e ≡ h_e moved back along the cells of the earlier entries, from (unit-β) for those cells.

These types are over Γ, τ, h, so there is no frame. A type C over G, τ, h then moves from [τ] to h one entry at a time. For the entry X, put the later entries h_e in the context in the form they have when moved back along e_X. Induction on e_X turns C at h_X into C at [τ]_X, and the same step is repeated for the next entry. G is part of the context throughout. This gives p⦃h⦄ : C from p : C[[τ]].

(unit-β): at h := [τ], each e_X is joined to refl by (unit-β) for it, and the value of an induction at refl is its premise, up to ≡ ((coh-β)). With several entries one more move is needed (F-4). At a later entry e, the pair of h_e moved back and its cell is not literally ([τ]_e, refl). It is joined to that pair by the (unit-β) cells of the earlier entries, and the value p⦃[τ]⦄ ≡ p is reached after moving along this join. With one carrier there is no such move.

The argument has no condition on C, and is the same for Δ first and last.

## 3. What Rocq checks

- `rocq/Core/FramesNat.v`: for Γ, G, g, C any, and Δ any number of carriers, the row of (nat) with the frame equals the row without it at Δ[g]. The row of (nat-β) does too, except for the name of the head in its result. So each typed term with the frame is typed without it, at the same arguments and type.
- `rocq/Core/FramesUnit.v`: for Γ, G, g, C any, and Δ one carrier, first or last, each typed term of (unit) with a frame has a term of the same type from (unit) without one, and at h := [τ] it is joined to p.
- Not checked: Δ with operations or cells, and (unit) at several carriers.
- A detail that the second file needs: C is displayed over a context that also contains p. A type C that mentions p is refused, because then C[[τ]] mentions an entry that does not exist.

## 4. Not shown: removing frames from a whole derivation

A term with a frame can occur in the type of another term. (nat-β) and (unit-β) are the first cases, since their results name the head with the frame. To remove all frames from a derivation:
- For (nat) on carriers the rows are equal, so exchanging the two heads should be a map of tables, as unfolding a definition is. That would cover (nat-β) too. It is not proved.
- For (unit), and for (nat) with operations, the frame-free term is another term and not another head. Types that mention the term with the frame have to be moved along a cell of type ≡ between the two, which for (unit) uses the value of induction at refl. So the translation holds up to ≡ only, like the translation of extensional into intensional equality.
