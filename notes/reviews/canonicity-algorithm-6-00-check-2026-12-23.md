# Check of `canonicity-algorithm.md` §6.00: descent as (effective)

*2026-12-23, "Verify the repaired inner interchange proof", at the coordinator's request. Object: §6.00 as in PRs 3643 and 3644, against §§7 and 11 of the sheet, `descent-one-rule.md` §2 and `descent-is-effectivity.md` §2. By hand, argument level. f ; g is f first.*

## Verdict

**The statement is right, and the map from the old descent rules to (effective) holds. The step called new is not new: it is (glue-tr) of sheet §11, which is proved and read. The proof given for it had a gap at step 4.** The text now cites (glue-tr).

## G-1. The gap

Steps 1 and 2 hold: G_→(h) is P(h), and Proposition 2 applies to it, since G is a family by (effective).

*Step 3, wording.* A map D → Z with D = (A ⊗ I) ×_A E₀ is not any arrow between maps E₀ → Z. It is one whose squares along vertical arrows are invertible. These are the arrows of the category 𝒞_Z of `descent-one-rule.md` §2, and they compose. All arrows below are meant so.

*Step 4 does not follow.* It takes Z := E₁ and g₁ := 1, and gets an arrow a : h → t′ and an arrow v : t′ → h. It then says that the composites are identities because the correspondence is an equivalence. The equivalence is between
- the arrows g₀ → h, and
- the arrows g₀ → t′,

for each g₀, and it sends 1_h to a and 1_{t′} back to v. That gives v ; a ≅ 1 only if the correspondence is *composition* with a or v, so if it is natural in g₀ along arrows of 𝒞_Z. Step 3 shows naturality in Z along maps, and that is a different thing. A bijection between two sets of arrows that is not a composition says nothing about v ; a.

*How the existing proof closes it.* Step 2 of `descent-one-rule.md` §2 shows that the correspondence is x ↦ x ; v, where v is the restriction to D of the cartesian lift in the family of functions Π(G, Z). Then step 3 there inverts v by the usual argument, and step 4 there takes Z := G and F := 1.

*Step 5* is then right, and it is step 4 there: the arrow m₀(e) → i₁(h(e)) is the lift followed by v_e, which lies over an identity. Invertible cells are cocartesian, and so is the composite. The v of step 4 is the one through which the arrow factors, because in the existing proof both are the same v by construction.

*Step 6* holds: (tr-cc) joins two lifts of one cell, so it gives h ≅ tr_c.

## G-2. One clause to add

The closed points of G over the end 1 are of two kinds, i₁(e′) and d(s₁ e). The second is joined to i₁(h(e)) by g. The inverse of the end map E₁ → ι₁*G, which a closed term can apply (K2), has to say what it does on both: i₁(e′) ↦ e′, and d(s₁ e) ↦ h(e) with witness g. At the end 0 there is one kind, m₀(e) ↦ e. At ≡ the same holds over the points of the overlap, with the gluing cell as witness.

## The rest of §6.00

| Claim | Verdict |
|---|---|
| (DESC) is (effective), and (universal) and the cartesian rules are derived terms | right |
| the lax base is A ⊗ I, and the general lax pushout falls under ≡ | right: it is the pseudo pushout of B ⊔ C ← A ⊔ A → A ⊗ I |
| G is a first structure, and its closed points are d(z, e) and i₁(e′) | right, with G-2 |
| transport is tr_c := α ∘ ⟨pr_E, ĉ ∘ pr_B⟩, and composites are compared by (tr-lift), (tr-cc) | right |
| transport inside a piece | right: the end maps are invertible over the base, so they preserve lifts |
| at ≡ the same | right, and simpler: the arrow is \|g\| for a cell g of type ≡, so it is cocartesian at once, and (glue-tr) is not needed |

## Items

None is open. G-1 and G-2 are written in.
