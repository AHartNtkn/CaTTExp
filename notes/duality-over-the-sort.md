# The total dual D with carriers over ⋆

*2026-12-28, ledger S153 (b). Thread "Encode BREP β on cells and telescopes". Argument level, unread. Question from the coordinator: is the kernel with carriers over ⋆ closed under the duality D of `kernel-soundness.md` §S.3? Prove it, or give a rule whose dual is not derivable, and say what the right general statement is.*

## 0. Outcome

> **No, not as the sheet stands.** The D-image of a signature over ⋆ is a signature whose carrier comes with a *cartesian* family, and the sheet has no such base. For descent signatures the image is still derived (the cartesian gluing of `descent-is-effectivity.md` §5). For a signature full in ⋆ the image needs the dual U° of the first structure. When the fibres are groupoids, U° is U^{op 1} and is probably derived. When they are not, as for the cubes, no derivation is known (§2a, corrected after the reading).
>
> **The right statement** lets every place that takes a family over ⋆ take one of any of the four variances (cocartesian or cartesian, side ◁ or ▷), as `spec/kernel-summary.md` §7 already does for Fib. The sheet already reads ⋆ at either side (§6 "Bases"), so the mirror, which flips the side, is not broken today; what is missing is the variance. D flips it, and the kernel with the signed places is closed under D, and still under the mirror (§3). Soundness of the new instances is the image of soundness of the old ones under X ↦ X° (§4).

What is left open is whether the cartesian base is *derived* from the cocartesian one, as the cartesian descent statements are. It is derived for every cocone signature, and open for the universes (§2a). The signed places make closure independent of that question.

## 1. What D does to a family over ⋆

On the sheet a family F : (S⃗ ▸ ⋆) is notation for F : Fib(S₁ ⊗ … ⊗ Sₙ), with Fib = Fib⁺ (sheet §6 "Bases", §7 "Variance"). The side is already free: the same paragraph lets ⋆ be read with families at ▷. By S.3 §7, D sends Fib to Fib⁻ and a cocartesian arrow to a cartesian one. So the D-image of a family is a cartesian family over the same names, with D applied to the fibres. Semantically: if F classifies E → S, then DF is E° → S°, a cartesian fibration with fibres (E_s)°.

So D cannot send (S⃗ ▸ ⋆) to itself. A carrier over ⋆ goes as follows:

| Instance | D-image |
|---|---|
| X : ⋆ over ⋆, with El : Fib⁺(X) | X with El : Fib⁻(X): **no base of the sheet** |
| d : S⃗ → X over w, o_d : d ; El ≡ w | D d : DS⃗ → X over Dw, with Dw a cartesian fixed family and o_d reversed (D2) |
| r : u → v over ω : w_u → w_v | Dr : v → u over Dω : Dw_u → Dw_v. This is transport along Dr for a cartesian El, so the types fit |
| (lift) tested on ⋆: A with F : Fib⁺(A) | tested on A with F : Fib⁻(A) |
| middle P = ⋆ in X.N, the cell r : a ; n → b ; El | the cell reversed, b ; El⁻ → a ; n⁻ between cartesian families |
| K = El_t beside a carrier | the fibre of the cartesian El at t |
| fixed families (`fixed-families-by-their-form.md`): leaf t ; G, total ∫_F G, structure | the same forms with G and F cartesian |

The third and fourth rows are consistent. The fourth row is the one that matters: the D-image of (form), (lift), (unit) and (nat) for a signature over ⋆ is the same four rules for a signature whose carrier has a cartesian El. The sheet has only the cocartesian one.

## 2. Where the image is derived, and where it is not

**Derived: descent signatures.** If the first structure of Δ over ⋆ is a glued base (a pushout B ⊔_A C, or A ⊗ I), then the dual first structure is the same glued base with a cartesian family on it, and the cartesian gluing P⁻(h) of `descent-is-effectivity.md` §5 gives it. Theorem 7 is (form), Corollary 8, (universal)⁻ and (effective)⁻, gives (lift) and (unit). This is the case that S.3 §7 already covers. Its proof there now has to be read with (lift) into ⋆ in place of (effective), since (effective) is derived from it (§7 row of `kernel-soundness.md`). §5 of `descent-is-effectivity.md` uses the covariant descent statements, not D, so the route is not circular.

**Not derived: signatures full in ⋆.** `structures-over-the-sort.md` §1 says that what the base ⋆ adds is *the first full part of ⋆ closed under given operations*. Take

```
Δ_Fin :=  ( T full in ⋆;   z : ⊤ → T over ∅;   s : T → T over x ↦ El_x ⊔ ⊤ )
```

whose first structure T is the full part of ⋆ on the finite sets. Its homs are functions, and its family El is cocartesian, with transport along f : x → y the function f itself. The D-image needs an object T′ with a cartesian family whose fibres are the finite sets and whose transport along an arrow x → y is a function y → x, and T′ must be first. In every model T′ is T° = the full part of ⋆° on the finite sets, that is the opposite of finite sets (finite sets are their own duals). So:

> The D-image of (form) for a signature full in ⋆ is derivable **iff** the kernel can build an object equivalent to U° for every such first structure U, together with the cartesian family on it.

*Corrected after the reading (`reviews/duality-over-the-sort-reading-2026-12-28.md`, B-1).* For Δ_Fin this is probably derivable. Its fibres are sets, so T is a 1-category, and T° is T^{op 1}, which the kernel derives (`opposites-and-stabilisation.md` Theorem 2), with the cartesian family by the fibrewise opposite over an (∞,1)-base. One step is open: to restrict an arbitrary model of the dual signature to the part where the fibres are groupoids, so that its op 1 is a model of Δ_Fin. The same holds for every signature whose fibres are groupoids. The real test cases have fibres that are not groupoids, where U is an (∞,2)-category or higher and C^{op k} for one k does not give U°: for example the cubes, μ(T full in ⋆; ⊤ over ⊤; x ↦ El_x ⊗ I), or a universe with an entry over ⟦D¹⟧ (§2a).

## 2a. The derivation question, narrowed

*Added the same day, at the coordinator's request to settle derivability before any sheet change.*

> **Proposition (argued).** For a signature over ⋆ whose sources are all over Γ (a cocone, as in (lift) into ⋆), the cartesian base is derived. So the question is open only for signatures in which a source mentions El: X full over ⋆ (the source H = X ↓ X of the entry d), a source ∫El or El_t beside a carrier (the entry `sum` of a universe), and a middle ⋆.

*Proof.* Let Δ′ be such a signature over ⋆, with underlying first signature Δ and values σ. Sheet §7: U′ ≃ μΔ, by (lift) one way and by the structure (μΔ, [σ]) of Δ′ the other way, with the composites the identity by uniqueness of (lift). The D-image DΔ′ has underlying signature DΔ, and μ(DΔ) is derived because DΔ is an ordinary first signature (S.3). On μ(DΔ) put the cartesian family [Dσ], glued from the Dσ_d along the entries. Sheet §7 reduces every case of (lift) into ⋆ to two, the pushout and the Gray cylinder, and the cartesian versions of both are Theorem 7 and Corollary 8 of `descent-is-effectivity.md` §5, for every base and map, at ≡ and at →. This gives (form) for DΔ′ over ⋆⁻. (lift) against A with a cartesian F: (lift) for DΔ gives u : μ(DΔ) → A, and u ; F ≡ [Dσ] by (universal)⁻, since both restrict to the Dσ_d on the entries. (unit) and (nat) follow from those for DΔ and the uniqueness in (universal)⁻. ∎

*Why a source that mentions El breaks this.* Then U′ is not μ of a signature over Γ, since its entries are indexed by the family itself. For X full over ⋆ the arrows of U′ are *all* maps between the fibres, so U′ is a full part of ⋆, and the D-image needs the same part of ⋆° with its arrows reversed.
- *Finite cases may still be derived one at a time.* If U′ is equivalent to an object V that some derivation builds without carriers over ⋆, as for the full part on {⊤, ⟦D¹⟧}, then D of that derivation builds V° ≃ U′°. Then the cartesian family and the universal property have to be checked for that V.
- *Fibres that are not groupoids are the real case.* If the fibres are groupoids, U is a 1-category and U° ≃ U^{op 1} is derived, up to the restriction step of §2 (B-1). If a fibre such as ⟦D¹⟧ has a non-invertible arrow, U has non-invertible 2-cells, and U° reverses cells in every dimension. No other derivation builds it.

**Conjecture** (restated after B-1). The kernel without signed places does not derive the cartesian base for the cubes μ(T full in ⋆; c₀ : ⊤ → T over ⊤; c : T → T over x ↦ El_x ⊗ I), nor for the universe μ(X full over ⋆; nat : ⊤ → X over ℕ; arr : ⊤ → X over ⟦D¹⟧; fun : Core(X × X) → X over (a, b) ↦ Hom_⋆(El_a, El_b)). A proof needs a model of the kernel in which one of them exists and its cartesian twin does not. Owner: this thread.

## 3. The general statement

**The signed places.** For ε ∈ {+, −} and a side s ∈ {◁, ▷}, write (S⃗ ▸ ⋆)^{ε,s} := Fib^{ε,s}(S₁ ⊗ … ⊗ Sₙ). Read every place of `structures-over-the-sort.md` §1 with a sign and a side:

```
X : ⋆ over ⋆^{ε,s}          El : Fib^{ε,s}(X)
d : S⃗ → X over w             w a fixed family of variance (ε, s)
r : u → v over ω             ω : w_u → w_v   if ε = +,     ω : w_v → w_u   if ε = −
(lift) tested on ⋆^{ε,s};    middle ⋆^{ε,s};    K = El_t;    fixed families with both signs
```

Different carriers of one signature may have different signs. The sheet's present form is the case (+, ◁) everywhere.

Extend D by D(⋆^{ε,s}) := ⋆^{−ε,s}, D(El) := El, D(o_d) := o_{Dd} reversed. Extend the mirror of sheet §7 by ⋆^{ε,s} ↦ ⋆^{ε,s̄}.

> **Theorem (argued).** In the kernel with signed places, the D-image and the mirror image of every instance of a rule are instances of a rule or of a derived term, as in S.3 and S.6. So D and the mirror send derivations to derivations, up to the comparisons D2 to D4.

*Proof.* S.3 is rule by rule, and the rules other than those of the base ⋆ are unchanged. For the base ⋆: the table of §1 shows that the D-image of each clause at sign ε is the same clause at sign −ε. This is because sheet §7 defines Fib⁻ as the D-image of Fib⁺ (T E := X ↓ p with dom for cod, ℓ reversed, L and R with their cells reversed, the comparison of maps of fibrations reversed). D keeps maps, so it keeps first structures first (S.3), and it keeps the places: a source stays a source and the target stays the carrier. The fixed forms (leaf), (total), (structure) are closed under D, with ∫_F G going to the total of the cartesian families DF and DG. The mirror is the same argument with sides, by the mirror clause of sheet §7, which exchanges ◁ and ▷. ∎

The theorem also covers the derived (lift) into ⋆ (`structures-over-a-base.md` §7a): its D-image is (lift) into ⋆^{−}, which is derived from the cartesian base by the same argument. So the S.3 §7 bullet no longer needs the special route through `descent-is-effectivity.md` §5. That route stays as the proof that, for descent, the cartesian base is redundant.

## 4. Soundness and canonicity of the new instances

**Soundness in C.** X ↦ X° is an automorphism of (∞,ω)-categories that is covariant on functors and reverses natural transformations of every dimension. It sends cocartesian fibrations to cartesian ones and preserves straightening up to this change of variance (Loubaton arXiv:2406.05425 states the straightening for all variances). A first structure of Δ over ⋆ is an initial object among models, and the models of DΔ over ⋆⁻ are the images under X ↦ X° of the models of Δ over ⋆, with the morphisms kept and the cells reversed. So the first structure of DΔ is U° with (∫El)° → U°, and (form), (lift), (unit), (nat) at sign − are the images of the same rules at sign +. The side ▷ is the same argument with the mirror, which C has by S.6 (b). *Mixed signs (B-4).* Transport along X ↦ X° covers a signature with one sign. A signature whose carriers have different signs needs the proof of S139 (`kernel-soundness.md` §6 row) with one classifier V^{ε,s} per carrier, each by straightening at its own variance. That proof uses nothing about the variance beyond straightening, so it goes through.

**Canonicity.** The gluing model needs the same closure: that it is closed under the total dual and the mirror. The mirror is in S.6 (b) (the co formula, argued by density, read). For the total dual the same density argument applies with the op formula, which is Ara–Maltsiniotis Prop. A.20 (D1). This step is argued here and not read. *Mixed signs (B-5):* §3 of `structures-over-the-sort-canonicity.md` has to be checked at all four variances. Owner: this thread.

**Canonicity at all four variances (B-5), argued and read** (§5 of the reading, PR 4286). §3 of `structures-over-the-sort-canonicity.md` interprets the rules in Fun(J, C) with the classifier V_J(j) := Fun(j/J, V). The total dual acts on Fun(J, C) vertex by vertex: the arrows of J are maps, which it keeps. Put V_J⁻ := (V_J)°, vertex by vertex.
- *Lemma 4 at the sign −.* Natural maps B → V_J⁻ are natural maps B° → V_J, so cocartesian families over the diagram B°, so (applying °) cartesian families over B. The maps along J stay maps of totals E_j → E_{j′}, because ° keeps maps.
- *(b), (c).* Smallness of fibres and presentability of Fun(J, C) do not see the sign.
- *(nat).* Restriction to an end face commutes with °, so V_J⁻ restricted to U is V_U⁻. The extension at a vertex r outside U uses the triples of §2, built from limits and maps of totals, which ° keeps; for a carrier of sign − take the °-image of the extension for its dual. At a vertex, (V_J)°(j) = Fun(j/J, V)° ≃ Fun((j/J)^op, V°), since Fun(A, X)° ≃ Fun(A°, X°) and A° = A^op for a 1-category A. Its constant part is V°, since (j/J)^op has a weakly contractible nerve (C-1 of the reading's §5).
- *Mixed signs.* Every step of §3 is per carrier (Lemma 1 on carriers over V_J) or per entry (the value (d at the u, w_r)), so a signature may use V_J for some carriers and V_J⁻ for others.
- *Gluing, §§4–5.* Steps 1 to 4 of §4 use the carrier's classifier M and Lemma 1 only, so they hold with M⁻ := M° for a carrier of sign −. The list base of §5 has a map El_r → El_u of totals at each arrow of J, at either sign. What this needs is that the gluing model is closed under the vertex-wise total dual. That holds by the argument of S.6 (b) with D in place of the mirror (C-2 of `reviews/duality-over-the-sort-reading-2026-12-28.md` §5): (1) (A ⊗ B)° ≃ A° ⊗ B° in C, by density from the strict formula and Campion's extension; (2) D_syn : E_D ≃ E_D° comes from the closure theorem of §3, so the argument is not circular; (3) G ∘ D_syn ≃ (–)° ∘ G on disks, and the m of Lemma L is compatible with it by (1); (4) (–)° keeps right maps.
- *Side ▷.* The sheet already allows it, and the canonicity note treats it through the mirror of S.6 (b).

**Should the signed places exist?** (Project standard 14.) The reading's verdict: this is a better definition of a base, not an addition. Every other place on the sheet that takes a family already takes Fib^{ε,s}, and the base was the only one fixed to the sign +; its side is already free. What it buys is the closure under D that the sheet already claims (S.3). The mirror is already covered by the side clause of "Bases". No literature row needs it directly. If the cartesian base turns out to be derivable in general, the signed places become notation.

## 5. Open

| | Owner |
|---|---|
| Is the cartesian base derivable from the cocartesian one? Derived for cocone signatures (§2a); probably derivable when the fibres are groupoids (B-1). Open when they are not: the cubes and the universe with an entry over ⟦D¹⟧ of the Conjecture in §2a | "Encode BREP β on cells and telescopes" |
| Canonicity at all four variances, for mixed signs (§4, B-5) | done: read, holds, C-1 and C-2 written in (reading §5, PR 4286) |
| A reading of this note | done: `reviews/duality-over-the-sort-reading-2026-12-28.md` (PR 4279), B-1, B-4, B-5 written in |
| The sheet change (signed places in sheet §6 "Bases", the D clause in S.3 §7): PR 4280, merges once the reading of canonicity at mixed signs passes | "Encode BREP β on cells and telescopes" |
