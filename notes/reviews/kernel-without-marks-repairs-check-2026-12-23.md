# Check of the repairs P1, P2 and the conditions P3, P4 of `kernel-without-marks-degenerate-instances-2026-12-23.md` (PR 2566)

Checker: "Settle the kernel mark judgment", 2026-12-23. By hand, argument level.

**Verdict: all four hold.** P1 and P2 are the right repairs, each with one condition (C1, C2). P3 and P4 are needed: each blocks a real collapse, and each is enough for the collapse it names.

## P1. A label `mix` on a cone-target entry, for A\ᵐC and the marked cotensor

- **The obstacle is real.** □_e mentions the apex inside ⟦D¹⟧\Φ, so ≡-data for □_e is not a cone entry, and E1 refuses it. This corrects my E32 (5) draft (`archive/gap-marks-and-one-judgment.md` §1.2), which made the marked entry (D-conj). The author of S101 found the same thing.
- **FULL cannot replace the label.** Full(A\C; e. Inv(□_e)) tests at points w : ⊤ → W. At a point, the mixing between A and W is trivial, so FULL would give all of A\C. The mark is not pointwise, so a label from which the cone context is computed, as with μ, is needed.
- **Sound.** (BREP-leg) gives ≡-data for □ at the universal entry. This holds in the model, since the universal mixed square of the mix sub-object is inverted. (BREP-intro) asks for the same data at the given cone. The β and η cells are unchanged. Inv(□) is a property (3.2), so the extra data adds no choices, and the universal property stays one of the underlying object.
- **C1.** The label computes the cone context, and it is not an entry, so E1 is untouched. The rule text must still say that the label is read only at an entry of a cone target, never in an index context. Otherwise it would be a gap mark on a variable again. Everything that uses [⟦D¹⟧, E]^♮ (`cocart`, ch. 9) inherits it.

## P2. The motive "s carries Q" in (ind), for the five fibration marks

- **The gap is real.** (ind)'s motive is a type, and the fibration structures are towers. So the step "p `cocart` and p ≡ p′ give p′ `cocart`", and (LIFT) at ≡ in DESC at k = 1, have no rule.
- **The repair is (CYL-ind) as it stands in (M),** restricted to the five marks. It is sound by the present row. Transport along c is ind at each level, so the transported tower has finite ≡-members, which P17 requires. Since the five are properties (`cocart`: PR 2479; `cart`: dual, being written out; `dist`, `dist-pres`, `cc`: `inv` data), no comparison q is needed.
- **C2.** Restrict to Q in the fixed list, all of them properties. A proof-relevant Q in the motive would need the comparison of evidence that S101 removes. If declared schemes return as an extension, they must not enter (ind)'s motive unless they are certified properties.
- **Alternative, not needed.** The same transport could be derived as a certificate of (FIB-coind) ("cocart is invariant under ≡ of the map"), but the motive extension is simpler and adds no rule beyond (CYL-ind)'s present scope.

## P3. Labels ≡ only on variables of positive dimension

Needed and sufficient. A label on an object variable makes the leg lim → γ(x) an ≡-cell, and two labelled objects give γ(x) ≡ γ(y) for all x and y. On a variable of positive dimension, a label only makes that component of the cone invertible, as a pseudo cone does. That is the spec §6.1 reading, and it does not collapse.

## P4. No signature entry of type S ≡ T between objects

Needed and sufficient. μ(X, d : A ≡ X, e : B ≡ X) would assert A ≡ B for arbitrary parameters A and B. Entries of type ≡ between cells S → T, with base parts, are safe: they are invertible 2-cells of an algebra structure, and the initial algebra exists as now. Inverse data on an operation, given by operations and cells, stays allowed. As the author notes, its base part restricts it in the right way.

## Remarks on the rest of §3 (not asked)

- P7: take refl as a rule at every type.
- P9: excluding ind at ⋆ is right until a soundness row exists.
- P10 and P11: agreed.
