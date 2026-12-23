# Check: structures in multimaps in the contraction form (`morphisms-by-contraction.md` §7)

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request: does the contraction of morphisms also work for structures in multimaps, by contracting in one slot or by currying first? Read against `morphisms-by-contraction.md` §§2, 7 and the sheet on main. Argument level.*

## Verdict

**Currying works, and §7 holds.** With two additions (U1, U2) it removes the program from every rule type. The trusted text then has three items:
- (lift) for every Δ, with (unit) only at f = 1;
- (nat) by contraction;
- the two lines of §7, Dᵏ with sides and cones of operations on a list. In these the ends of cells are entries or absent, so (unit) with any f is literal there.

Everything else is derived by library terms. **Contraction in one slot does not work** (§1), so the form is one everywhere only by currying.

## 1. Why not contract in one slot

The aim is to contract a generic multimap f : (L, A, R ▸ B), with a structure τ in the multimaps (L, –, R ▸ B), to an identity. There are two candidates for the identity point:
- *f := 1_A.* This needs L and R empty. L and R are lists over Γ, not variables, so contraction cannot send them to the empty list.
- *f := the universal multimap m : (L, A, R ▸ L ⊗ A ⊗ R).* Then the premise has type C at (L ⊗ A ⊗ R, m ∘ ⟨L, υ, R⟩, m), and m ∘ ⟨L, υ, R⟩ is a structure in multimaps. Its cell entries are m ∘ ⟨L, υ_r, R⟩. Their ends have to be compared with u at that structure, which is the program again, following u through composites.

So the slot has to leave first, and currying is how it leaves. The identity point is then the ordinary (σ, 1_σ) on H := L\A/R.

## 2. §7, step by step

- *The two lines.*
  - In the Dᵏ line every cell entry has entries as its ends. So υ ; f, which is f ∘ ⟨X⃗, υ_e, Y⃗⟩ at each entry, has literally the ends that the structure needs, provided the composite is written as the operation-case coherence of its tree. The cells of [σ] are mv along the cells at the ends, which are entries again. This is one coherence for each entry with a fixed type for each k, and no program (U2).
  - In the cone line there are no cell entries, so nothing has ends.
- *Step 1 (⊗ with sides)* uses the cone line for A\C and C/A on a list and (lift) for μ(X, m : (U, V ▸ X)) without sides. ✓
- *Step 2 (first, with sides).* Curry each operation to (S⃗ ▸ H). Curry each k-cell by the Dᵏ line, then the cone line on the list (S⃗, ⟦Dᵏ⟧), then the Dᵏ line back. ✓ The ends of a curried entry are u and v at the curried structure, by substitution. So u and v may be any terms, as §7 says.
- *Step 3 (last, on a list with cells)* goes through W := ⊗W⃗ by step 1 with R′ := (⟦Dᵏ⟧, R). ✓
- *No circle.* The two lines use no derived case, steps 2 and 3 use step 1 and the lines, and step 1 uses the lines and (lift) without sides. ✓

## 3. The additions

**U1. (unit) with any f, outside the two lines.** Step 2 says "(unit) is uniqueness of morphisms into H". For a Δ with composite ends, the sheet's (unit) with any f would need υ ; f, the pushforward along f. Its cells f ◃ υ_r have ends f ∘ u[υ], while u at υ ; f is another term. That is the program again, in the type of a rule. So outside the two lines, (unit) stays at f = 1, as the sheet already says ("for all other signatures (unit) has only the case f = 1"). Uniqueness is then derived by contraction:
- *First Δ.* For h : υ → τ, take C := (h_X ≡ [τ]) over Γ, Δ^υ. Its source U is over Γ and its target B is covariant. At (υ, 1_υ) it is 1_U ≡ [υ], the inverse of (unit) at f = 1. So (nat) gives h_X ≡ [τ] for every morphism h.
- *Last Δ.* For a structure τ on W and h : τ → τ′, take C := (h_X ; [τ′] ≡ [τ]). Its source W is over Γ and its target U is over Γ. At (τ, 1_τ) it is the unit coherence 1_W ; [τ] ≡ [τ]. So h_X ; [τ′] ≡ [τ]. At τ′ := υ, with [υ] ≡ 1, this gives h_X ≡ [τ].
- *The usual form [υ ; f] ≡ f* then follows once υ ; f is built with its morphism. That is a library construction, by moves along cells of type ≡, which (ind) gives. It is not in any rule's type.

**U2. The mv in the Dᵏ line is not the program.** It moves along the cells at entries only, and its type is a fixed formula in k. It could also be avoided, but nothing needs that: mv is one coherence, like the moves in (coh′).

## 4. Decidability

- The two lines are fixed formulas in k and in the list, and (lift) and (unit) at f = 1 are as before. (nat) by contraction is as in `decidability-new-kernel.md` §4.8 (N1–N3).
- Steps 1–3 and U1 are derived terms, so the checker never meets them as rules.
- The sheet's restriction of ends to "composites, coherences and lifts" can go, and so can its "moved along coherences".
- The checker compares computed types syntactically, as before.

## 5. For the text

| Place | Change |
|---|---|
| Sheet §6, *Structures in multimaps* | the two lines of §7 only, with (unit) for any f there |
| Sheet §6, (unit) | f = 1 for every other Δ, and the derived uniqueness of U1 in §11 |
| Sheet §6, *Diagrams as inputs* | unchanged in meaning. For Θ other than a disk it is step 2 at Δ = Θ |
| `cut-goals-higher-levels-2026-12-23.md` Step 2 | case 1 at lists L′, R′ is now step 2 (currying), and the conclusion is unchanged |
