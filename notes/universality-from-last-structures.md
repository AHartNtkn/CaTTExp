# Universality at ≡ is a last structure

> **Reading path:** (universal) at ≡ is now row 1 of [`descent-is-effectivity.md`](descent-is-effectivity.md) §0, the reference for descent. Kept for its proof, which the sheet (`spec/kernel-summary.md`) and Theorem R cite.

*2026-12-23, ledger S115. By "Ask researchers for the smallest kernel". Found while comparing the researchers' answer with our descent rules (`smallest-type-theory-comparison.md` §3.2). Argument level, **read, right and not circular** (`reviews/universality-from-last-structures-check-2026-12-23.md`). For the sheet with (universal) and (effective) in §7.*

## 0. Result

> **Theorem.** (universal) at T = ≡, at both variances, follows from the rule for last structures. At → it follows as well (§2).

The reason: a last structure may have an entry with source N ×_P X, for a fibration N → P (sheet §6, "linear"). That this is allowed says already that pulling back along a fibration preserves colimits, and this is what (universal) at ≡ asserts.

## 1. Proof

Let S := B ⊔_A C be the pseudo pushout of j and k, with its cell c : ι_B ∘ j ≡ ι_C ∘ k. Let E → S be a fibration, with restrictions E_B, E_C and transport t : j*E_B → k*E_C along c.

1. *The object of functions out of the fibres.* For any Z put
   ```
   Π_Z := ∀( X;  q : X → S,  e : E ×_S X → Z ).
   ```
   The source of e is linear, with N := E and P := S. So maps X → Π_Z are pairs (q, e), and cells of type ≡ between them are pairs of such cells.
2. *Maps E → Z.* Take X := S and q := 1. So a map E → Z is a map S → Π_Z with a cell joining its q to 1_S.
3. *The pushout.* A map S → Π_Z is a map B → Π_Z, a map C → Π_Z and a cell of type ≡ between their restrictions to A. With q given as 1_S these are:
   - maps z_B : E_B → Z and z_C : E_C → Z, since E ×_S B is E_B and E ×_S C is E_C;
   - over A, a cell from (ι_B j, z_B) to (ι_C k, z_C) whose part at q is c. The part at e is a map E ×_S (A ⊗ J) → Z over the cell c : A ⊗ J → S, with J the shape of a cell of type ≡. Since A ⊗ J ≃ A, and E ×_S (A ⊗ J) is the product of E_A with J by transport along the invertible cell from A ⊗ {0} (j at that point), such a map with the given ends is a cell z_B|_A ≡ z_C ∘ t.
4. These are the maps L_≡(t) → Z, by the universal property of that pushout. The correspondence is composition with the canonical map L_≡(t) → E, and it holds for cells of type ≡ too, by uniqueness in both rules.
5. Take Z := L_≡(t). The identity gives a map E → L_≡(t) that is a retraction of the canonical map. Take Z := E. The composite E → L_≡(t) → E and 1_E agree after the canonical map, so they are joined. ∎

Nothing depends on the variance, since N → P may have either.

*Check against a model.* In a complete Heyting algebra with ⊥ ≠ ⊤ and ⊗ = ×, coproducts are not disjoint, but they are stable. So what fails there has to be (effective), and (universal) at ≡ has to hold. It does.

## 2. The case →

**(universal) at → follows from last structures too:** `descent-is-effectivity.md` §§1 to 3, read twice. An arrow into Π_Z over the generating cell of A ⊗ I is a map out of E, so unfolding the definition gives nothing. What gives the result is that Π_Z → S is a fibration of the other variance. By its lifts such an arrow is a vertical arrow, that is, a map out of (A ⊗ I) ×_A E₀. An earlier version of this section said that the argument does not reach →. That was wrong.

## 3. Judgment by standard 14

- A rule that is a consequence should go. Descent then is (effective) at ≡ and → (§2).
- It moves no assumption: the entry N ×_P X is on the sheet for its own results (functions between the members of a family, classifiers). Its soundness rests on the theorem that base change along a fibration preserves colimits, which is also the reason (universal) at ≡ is true.
- *A warning in the other direction.* Someone who wants to remove the entry N ×_P X for general P has to put (universal) at ≡ back.

## 4. Checked (`reviews/universality-from-last-structures-check-2026-12-23.md`)

Both points hold. The same proof is in `equivalences-without-directed-descent.md` §3.

1. Step 3, that moving the cone entry e along c is the transport t, with its coherence for the cells of step 4.
2. That no proof of the rule for the source N ×_P X, or of its row in the canonicity argument, uses (universal) at ≡ as a rule. In Cat_ω it is a theorem, so soundness has no circle.

## 5. The proof with N ↓ X, for Rocq

*2026-12-23, "Decide whether the kernel needs marks". Argument level, not read, except where a file is named. The rows of `rocq/Core/Structures.v` have the source N ↓ X and not N ×_P X. Going from one to the other by §2 of [`extension-by-comma.md`](extension-by-comma.md) brings in the datum Inv(u ▹ e). For (universal) at ≡ that can be avoided.*

Let p : E → S be cocartesian, S := B ⊔_A C, and L the object glued from the restrictions, with can : L → E.
```
η : E → E ↓ S     e ↦ (e, p e, 1)
t : E ↓ S → E     (e, s, r) ↦ r_! e
```
The one property used is **η ; t ≡ 1**, over p. For x : X → S write E ↓ X for the comma of p and x.

1. *Maps out of E ↓ S by cases.* A map E ↓ S → Z is a map E ↓ B → Z, a map E ↓ C → Z and a cell between their restrictions along A, moved along c. This is steps 1 to 3 of §1 for Π_Z := ∀(X → S ; E ↓ X → Z). For O ⊔ O over ⊤ it is `rocq/Core/FamilyCases.v`.
2. *The restrictions of t.* t_B : E ↓ B → E_B is (S(ι_B) ; t, the projection to B), so t_B ; e_B ≡ S(ι_B) ; t by construction. The same for C, and over A.
3. *A map back.* Give E ↓ S → L by t_B followed by the leg of E_B, by t_C followed by the leg of E_C, and over A by the cell of L. Then put back := η ; (this map).
4. *can ; back ≡ 1.* Compare on E_B, E_C and over A, by uniqueness for the pushout L. On E_B it is E_B → E ↓ B → E_B, which is 1 by η ; t ≡ 1.
5. *back ; can ≡ 1.* Since η ; t ≡ 1, it is enough that (the map of 3) ; can ≡ t as maps E ↓ S → E. By 1 it is enough to compare on E ↓ B, E ↓ C and over A, and on E ↓ B both are t_B ; e_B.

*η ; t ≡ 1 from the data of Fib(S).* η ◃ ℓ is a cocartesian arrow over a cell that is ≡ an identity, so it has to be shown invertible. Its inverse factors the identity, and that the second composite is an identity is uniqueness of factorisations. In terms of the datum, χ(ℓ) : L(α) → R(ℓ) is |d| for an element d of type ≡ between two objects. Induction on d reduces both statements to the case where χ(ℓ) is an identity, so the ends t, e of a point need no separate comparison.

This paragraph is checked in Rocq (2026-12-23). `rocq/Core/OverIdentity.v`: for a cocartesian a : u → v and any point t with t ◃ a over an identity, t ◃ a is |ā| for some ā : t ; u ≡ t ; v. `rocq/Core/Retraction.v`: η ; t ≡ 1, over the data of Fib(X) for every X. The proof there does not use induction on d. It gets the two one-sided inverses of t ◃ a from χ and its inverse. Step 4 is not in Rocq yet.

Steps 1 and 3 are in Rocq in a more general form, and step 5 up to the instantiation at L (2026-12-23, `rocq/Core/GluedSections.v`, `glued_section`). Let m : F → E be any map, with f_B : E_B → F and f_C : E_C → F over E that agree over A, up to cells that agree with the cells to E. Then there is a map E → F with E → F → E ≡ 1. The proof uses the last structure Π over S with points (x : W → S, e : E ↓ x → F, e ; m ≡ S(x) ; t). The two maps give points β over ι_B and γ over ι_C. That j ; β ≡ k ; γ lies over the cell of S gives Φ : S → Π, a section of Π → S. The map E → F is then E → E ↓ Π → F, with first map (1, p ; Φ). At F := L and m := can it is `back`, with back ; can ≡ 1 (this instance is not written out in Rocq). The theorem says nothing about E_B → E → F. That it is f_B, and the same for C and over A, is what step 4 needs.

*Step 4 has a shorter proof, which is in Rocq (2026-12-27).* It does not need to know what `back` is on the pieces. Every f : L → L with f ; can ≡ can is ≡ 1 (`rocq/Core/GluedEndo.v`, `endo_is_one`; `rocq/Core/GluedFamily.v`, `over_E_is_one`), and can ; back is such a map by step 5 (`section_is_inverse`). The proof uses (effective)'s last datum, the inverses of ι_B\*E → ι_B\*L and ι_C\*E → ι_C\*L:

1. The inverse of ι_B\*E → ι_B\*L is the restriction of can, since it is a one-sided inverse of it. So for a point (e, b) of ι_B\*E and y : W → L over b, a cell e ≡ y ; can gives [e, b] ; in ≡ y, and induction shows that cells [e, b] ; in ≡ y are determined by what they are after can.
2. For f over E this gives in ≡ in ; f on each piece, with known composite with can. Over j\*ι_B\*E the two agree, because they do after can.
3. So the universal map 1 : L → L followed by f is again 1.

The comparison j\*ι_B\*E → k\*ι_C\*E over A is invertible, with the comparison in the other direction as inverse (`rocq/Core/ComparisonInverse.v`). That is a datum of the rule.

**The theorem is in Rocq** (2026-12-28, `rocq/Core/Universal.v`, `universal`, no axioms). The context is j : A → B, k : A → C, p : E → B ⊔_A C, the data of Fib(B ⊔_A C) for p, and any data of a fibration for ι_B\*E → B and ι_C\*E → C. The map can : L → E has an inverse s, with cells s ; can ≡ 1 and can ; s ≡ 1. L and can are `can_from` and `can` of `rocq/Core/Desc.v`, the ones for which (effective) is stated. How the parts go together:

1. The restrictions of can to E_B and E_C are the projections e_B, e_C, and the two legs of L agree over A, also after can (`rocq/Core/LegsAgree.v`, `rocq/Core/LegsOfFamily.v`). So `glued_section` applies with F := L and m := can, and can has a section (`rocq/Core/SectionOfCan1.v`, `rocq/Core/SectionOfCan2.v`, `section_of_can`).
2. The restrictions with the comparison over A are an instance of the arity of (effective) (`rocq/Core/RestrictionsGlued.v`, `gl_ok`). So the rule gives the inverses of E_B → ι_B\*L and E_C → ι_C\*L that step 1 of the shorter proof uses.
3. Hence any section of can is its inverse (`rocq/Core/SectionInverse.v`, `inverse_here`).

`Desc.v` writes the cells of a lift in the usual form of `rocq/Core/Structures.v`, and the files on equations derive them in another way. The two agree by (nat) (`rocq/Core/UsualForms.v`).

*Left:* the data of a fibration for ι_B\*E and ι_C\*E is a hypothesis. It follows from the data for E, since the base change of a fibration is a fibration (`rocq/Core/BaseChange/FibrationBaseChange.v`, `fibration_base_change`, on the branch `claude/project-thread-nqvw83`, checked against an earlier main and neither merged nor reviewed). See S86 (d).

*Where the work is.* Steps 4 and 5 compare cells over A, so they need the cell that (lift) gives for a cell entry of a first structure and not only the ones for its maps. In `FamilyCases.v` there was no such entry.
