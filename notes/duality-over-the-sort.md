# The total dual D with carriers over ⋆

*2026-12-28, ledger S153 (b). Thread "Encode BREP β on cells and telescopes". Argument level, unread. Question from the coordinator: is the kernel with carriers over ⋆ closed under the duality D of `kernel-soundness.md` §S.3? Prove it, or give a rule whose dual is not derivable, and say what the right general statement is.*

## 0. Outcome

> **No, not as the sheet stands.** The D-image of a signature over ⋆ is a signature whose carrier comes with a *cartesian* family, and the sheet has no such base. For descent signatures the image is still derived (the cartesian gluing of `descent-is-effectivity.md` §5). For a signature that is full in ⋆, such as the finite sets, no derivation is known, and the object that the image needs is the dual U° of the first structure, which no rule makes.
>
> **The right statement** lets every place that takes a family over ⋆ take one of any of the four variances (cocartesian or cartesian, side ◁ or ▷), as `spec/kernel-summary.md` §7 already does for Fib. D flips the sign, the mirror of §7 flips the side, and the kernel with the signed places is closed under both (§3). Soundness of the new instances is the image of soundness of the old ones under X ↦ X° (§4).

What is left open is whether the cartesian base is *derived* from the cocartesian one, as the cartesian descent statements are. It is derived for every cocone signature, and open for the universes (§2a). The signed places make closure independent of that question.

## 1. What D does to a family over ⋆

On the sheet a family F : (S⃗ ▸ ⋆) is notation for F : Fib(S₁ ⊗ … ⊗ Sₙ), with Fib = Fib⁺, the cocartesian side ◁ (sheet §6 "Bases", §7 "Variance"). By S.3 §7, D sends Fib to Fib⁻ and a cocartesian arrow to a cartesian one. So the D-image of a family is a cartesian family over the same names, with D applied to the fibres. Semantically: if F classifies E → S, then DF is E° → S°, a cartesian fibration with fibres (E_s)°.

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

The kernel has no opposite former: D is an operation on derivations, not on objects, and S.3 says that X ↦ X^op (reverse the maps only) is not realised by any operation on C. The first structures over ⋆ are the only rule that produces a full part of ⋆, and they are all covariant. Building T° in another way would mean finding finite sets as a full part of ⋆ that is closed under contravariant operations. The obvious try, x ↦ Fun(x, ℐ) for a two-point object ℐ, is not full: Fun(ℐ^y, ℐ^x) has monotone maps that do not come from functions x → y. So **no derivation is known, and I expect none.** A proof that there is none needs a model of the kernel in which the cocartesian base holds and the cartesian base fails; I have none yet (§5).

## 2a. The derivation question, narrowed

*Added the same day, at the coordinator's request to settle derivability before any sheet change.*

> **Proposition (argued).** For a signature over ⋆ whose sources are all over Γ (a cocone, as in (lift) into ⋆), the cartesian base is derived. So the question is open only for signatures in which a source mentions El: X full over ⋆ (the source H = X ↓ X of the entry d), a source ∫El or El_t beside a carrier (the entry `sum` of a universe), and a middle ⋆.

*Proof.* Let Δ′ be such a signature over ⋆, with underlying first signature Δ and values σ. Sheet §7: U′ ≃ μΔ, by (lift) one way and by the structure (μΔ, [σ]) of Δ′ the other way, with the composites the identity by uniqueness of (lift). The D-image DΔ′ has underlying signature DΔ, and μ(DΔ) is derived because DΔ is an ordinary first signature (S.3). On μ(DΔ) put the cartesian family [Dσ], glued from the Dσ_d along the entries. Sheet §7 reduces every case of (lift) into ⋆ to two, the pushout and the Gray cylinder, and the cartesian versions of both are Theorem 7 and Corollary 8 of `descent-is-effectivity.md` §5, for every base and map, at ≡ and at →. This gives (form) for DΔ′ over ⋆⁻. (lift) against A with a cartesian F: (lift) for DΔ gives u : μ(DΔ) → A, and u ; F ≡ [Dσ] by (universal)⁻, since both restrict to the Dσ_d on the entries. (unit) and (nat) follow from those for DΔ and the uniqueness in (universal)⁻. ∎

*Why a source that mentions El breaks this.* Then U′ is not μ of a signature over Γ, since its entries are indexed by the family itself. For X full over ⋆ the arrows of U′ are *all* maps between the fibres, so U′ is a full part of ⋆, and the D-image needs the same part of ⋆° with its arrows reversed.
- *Finite cases may still be derived one at a time.* If U′ is equivalent to an object V that some derivation builds without carriers over ⋆, as for the full part on {⊤, ⟦D¹⟧}, then D of that derivation builds V° ≃ U′°. Then the cartesian family and the universal property have to be checked for that V.
- *Universes are the real case.* A universe U(F) of sheet §8 is full and closed under Fun and sums, so it has infinitely many objects and large homs. No other derivation builds it, and the D-image needs U(F)°, a universe whose El is cartesian. No such derivation is known.

**Conjecture.** The kernel without signed places does not derive the cartesian base for the universe μ(X full over ⋆; nat : ⊤ → X over ℕ; fun : Core(X × X) → X over (a, b) ↦ Hom_⋆(El_a, El_b)). A proof needs a model of the kernel in which this universe exists and its cartesian twin does not. Owner: this thread.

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

**Soundness in C.** X ↦ X° is an automorphism of (∞,ω)-categories that is covariant on functors and reverses natural transformations of every dimension. It sends cocartesian fibrations to cartesian ones and preserves straightening up to this change of variance (Loubaton arXiv:2406.05425 states the straightening for all variances). A first structure of Δ over ⋆ is an initial object among models, and the models of DΔ over ⋆⁻ are the images under X ↦ X° of the models of Δ over ⋆, with the morphisms kept and the cells reversed. So the first structure of DΔ is U° with (∫El)° → U°, and (form), (lift), (unit), (nat) at sign − are the images of the same rules at sign +. The side ▷ is the same argument with the mirror, which C has by S.6 (b).

**Canonicity.** The gluing model needs the same closure: that it is closed under the total dual and the mirror. The mirror is in S.6 (b) (the co formula, argued by density, read). For the total dual the same density argument applies with the op formula, which is Ara–Maltsiniotis Prop. A.20 (D1). This step is argued here and not read.

**Should the signed places exist?** (Project standard 14.) They are not a new idea: the sheet already signs Fib, and it allows N ×_P S for both variances (S.3 §6) and a middle cell in either direction (`structures-over-the-sort.md` §1). The base is the only place where the grammar fixes the sign, and that fixing is what breaks S.3. What they give: (i) the self-duality theorem, so every theorem about carriers over ⋆ has its dual without a second proof; (ii) the cartesian versions of the examples, such as algebras over a monad, which are contravariant families (`monads-and-fractions.md`), and the contravariant classifier that `second-variance-from-the-first.md` §3 needed and `universe-as-last-family.md` §8 calls U^op, which is then the first structure over ⋆⁻ of the same signature. If the cartesian base turns out to be derivable (§5), the signed places become notation and nothing is assumed.

## 5. Open

| | Owner |
|---|---|
| Is the cartesian base derivable from the cocartesian one? Derived for cocone signatures (§2a). Open for signatures whose sources mention El; the test case is the universe of the Conjecture in §2a | "Encode BREP β on cells and telescopes" |
| A reading of this note | "Prove the whole kernel sound" |
| The sheet change, as a draft for Anthony (signed places in sheet §6 "Bases", the D clause in S.3 §7) | "Encode BREP β on cells and telescopes" |
