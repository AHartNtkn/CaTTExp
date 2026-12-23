# One telescope for universe declarations

S139. The distinction in [the mere closure proposal](directed-universe-mere-closure.md#a-sufficient-rule-for-the-closed-extension) can be handled by **ordinary substitution**. Keep one declaration context Γ. Check a diagram in Γ and take its closure instance **after substituting the completed families**. The slots still come from the existing first and last signatures. The checker has no second list of public parameters, no test for invariance of terms and no new variance.

For a version that keeps arbitrary raw diagrams, see [the separate argument with local presentations](directed-universe-raw.md).

There is a genuine restriction here. A template over K gives a declaration over the completion C. To get the answer over K one needs a comparison of the requested fibres. For many examples this is just pullback along K → C. The difference matters already for the lower-level coefficient in the hierarchy.

This is a paper proposal for the closed extension. All the substitutions and comparisons below are in the old calculus once the finite list of closed blocks has been abstracted. We use the [sheet](../../../spec/kernel-summary.md) conventions for contexts, signatures, inverse data and raw equality.

## 1. The declaration

Write π for a generating block K,F,π : F → K with the groupoid datum on K. Write π̂ for the old construction D → C by the given-family classifier and restriction to its core. Fix expressions for this construction, including its groupoid datum. Write

    H_π(t) = Inv( Im_P R_F(t) → P )             for t : T → P with P a groupoid.

This abbreviates a list of maps and cells. It is a property. It identifies with Inv(R_D(t) → P) by [the relative image theorem](directed-universe-mere-closure.md#the-comparison). In particular H_π and H_π̂ agree on every given family.

Let Γ consist of the generating blocks and preceding closure blocks, in order. Keep an ordinary substitution

    Γ ⊢ ρ : Γ,             π_i[ρ] = π̂_i       at each generating block.

The displayed equality on the blocks is literal after substitution. On earlier inverse entries supply terms of the required substituted types. Section 2 proves they are always available. No idempotence equation is part of the checker.

Here is one version of the whole closure rule. In Γ give a template b : B → P, q : A → B. Write bars for ordinary substitution by ρ throughout that diagram. Check the following in the same Γ.

    grpd₁(P̄),    Fib(q̄)
    x : 1 → P̄   ⊢   Presentₘ(B̄_x)
    y : 1 → B̄   ⊢   Presentₘ(Ā_y)
    ─────────────────────────────────────────────
    append the closed block H_{π_i}(q̄ ; b̄)

Use [the existing presentation check](directed-universe-closure.md#the-proposed-sheet) with a point of the relative image for each external object slot. The unchanged outer generating family π_i in the conclusion is intentional. Only the diagram has been substituted. At level i the lower coefficient slots without witnesses are C_h,D_h for h < i, literally the images under ρ of the two lower object entries. The slot comparisons and all the proof premises can be written directly at the barred diagram. Thus a proof that uses information about the original presentation need not be translated into a second context.

The template is old typed syntax over the declaration prefix, with no further free variables. In particular all earlier universe heads are abstracted, including dependencies of abbreviations. A head left as a closed name would escape substitution. An opaque definition depending on the prefix takes those entries as arguments. For a closed use, instantiate Γ by its earlier constants. No parameter of the use site enters the declaration. A finite derivation may abstract its dependencies as usual. Include all dependencies of the substitution. The tag can store the template, the substitution and the two local derivations. A checker checks the substitution entry by entry and the displayed boundaries after substitution. An elaborator can share a single ρ per prefix. Earlier blocks use the substitution recorded when they were declared. The constructor for a new block does not reissue earlier declarations.

The new assumption is still existence of the family and its mere closure. An ordinary §6 signature by itself supplies neither. In particular Γ is a **context**. Treating it as a first or last signature would impose conditions on both directions of the inverse maps and on the fixed objects of the representation problem which have no justification here.

## 2. Why the substitution always extends

Here is the elementary fact about contexts which does most of the work. Suppose a context consists of independent generating blocks and intervening lists of proof data, each a property once its prefix is fixed. Two instances equipped with identifications of the generating blocks have a unique compatible identification on the remaining entries. Move along the earlier identifications and use contractibility of the inhabited property at the next list. Induct in declaration order. A list here is taken **as a whole**, for example the two inverses and their two laws. Its first map alone need not be a property. An identification of contexts means the sequence of identifications of entries after transport, allowing substitution in any old type or term by path induction.

The comparison π̂̂ ≃ π̂ over decoded families is canonical. The unit from C into the core of the classifier of D covers and is fully faithful by univalence of D. Its comparison on the total is the decoding equivalence. Apply (eqv) and transport the groupoid datum. This works over parameters. In particular for an instance a of Γ,

    ρ(ρ(a)) ≃ ρ(a).

Indeed on generating blocks this is the preceding comparison, and all intervening lists are properties. Here ρ(a) means evaluation of the substitution at a. More generally if a and a′ have equivalent completed families, ρ(a) and ρ(a′) are identified by the same argument. This fact uses no comparison of their raw tags.

Start at the empty prefix. At a fresh generating block weaken the preceding substitution and use π̂ on the new entries. At a closure block write t for the unbarred composite and w for the new list. We have to fill the last entry of the extended substitution. At an instance a the types are

    given     w : H_{π(a)}(t(ρ(a)))
    wanted        H_{π̂(a)}(t(ρ(ρ(a)))).

Use the image theorem to change the classifying family and the preceding identification to move the diagram, including its base. This is an old term in the extended context. It never refers to the substituted witness being constructed. Extend ρ by this term. This proves the induction. If the recorded substitution of a preceding declaration differs on proof entries, compare the two substituted instances by their identical family blocks first. Equivalently use one consistent prefix substitution throughout.

Thus the work associated to completion is one operation on a context substitution. All higher comparisons used here live over the specified comparisons of the family blocks. No equality of raw terms for a double completion is claimed.

## 3. Which raw instances follow?

For any old map v : P → P̄ and an identification t ≃ v* t̄ over P, the barred declaration proves H_π(t). Pull back the image equivalence and transport. One can even give this comparison on a cover of P, since membership is a property over P. These are derived uses. In particular v need not be a cover.

* **Function objects.** Write the template over K² with inputs the two pulled-back copies of F. The new block concerns C² and D. The two projections give the slot witnesses by the image theorem. The answer over K² follows along i × i from F ≃ i*D and the relative function-object comparison. Transport of the latter is tested by evaluation and its universal property. One declaration therefore serves both recursion on completed codes and functions of raw labels.
* **A later use.** Write m : C² → C for the result just obtained, with its decoding comparison. A template in Γ may use m, for example the family decoded at m(a,m(a,b)). Its substituted version uses m[ρ] on the twice completed family. Let j : C → Ĉ be the unit equivalence. Then j m(a,b) ≃ m[ρ](j a,j b) as codes with identifications, since both decode to Fun(D_a,D_b). This is a comparison over C² by uniqueness in the representation problem. Use it twice for the displayed expression. The argument uses the decoding law of m. There is no general identification of a raw instance with its completion.
* **Dependent totals.** Take the base of pairs of a raw label and a diagram from its decoding to the classifier of F. After substitution this is the same construction for D. The classifiers are equivalent over their decodings by the given-family theorem, since the families have the same membership tests. Move the source of a diagram by the decoding equivalence and postcompose with that classifier equivalence. The evaluation pullback and the resulting total identify the original family with the pullback of the new one. In particular the raw diagram parameter need not itself be small.
* **Levels.** At the next level a constant template with value K_h gives membership of C_h. The template F_h gives membership of D_h. For arbitrary generating presentations a cover of a small groupoid can have arbitrarily large fibres. For example replace K_h by C_h × L for a nonempty discrete L larger than the next bound and pull back the decoding. The completed hierarchy and all its membership tests are unchanged. Taking the entire new K_h as a small coefficient would be false in this presentation. The map K_h → C_h compares labels. It gives no equivalence of the two objects to be coded at a point.

The last example concerns the range of presentations allowed by this rule. One can separately require size bounds on the generators in a different proposal. A fixed-place test on the original signature alone cannot justify such a bound.

## 4. The proof for a finite telescope

**Soundness and checking.** In the full model take the usual small family at each level. Its completion is equivalent to it over the decodings. Apply the [size argument](directed-universe-closure.md#where-the-strength-resides) directly to the two checked presentations at the barred diagram. At a generic point the image witness gives smallness, a property. The family hypothesis gives smallness of the total over each small base fibre. The relative image projection is therefore invertible. Lower completed coefficients have the required size by the decoding equivalence with the lower model family. The same argument works for covers of those families within the ambient size bound. Syntactically the only additional computation on expressions in §1 is the old substitution. There is no judgment that compares a term with its own image up to equivalence. The closed heads still weaken unchanged in (nat) and under binders.

**A comparison telescope.** For the fixed finite Γ form a finite telescope Γ⁺ using [unique classification](directed-universe-closure.md#canonicity-for-the-revised-rule). We construct old substitutions

    Γ⁺ ⊢ f : Γ,             Γ ⊢ g : Γ⁺,             f[g] ≃ ρ.

Here f[g] first supplies g and then evaluates f. At a generating entry take the same generating block in Γ⁺ and immediately use the identity instance Inv(R_F(π) → K) for it. This instance is legal by the diagonal witness at the generic point. Under f just forget this extra block. Under g use the completed family in Γ. Its univalence supplies the identity instance. In particular the family components of f[g] are the prescribed ones.

At a closure step abbreviate the barred problem by u. Apply the unique rule to u[f] in the preceding Γ⁺. The two local derivations substitute along f. At every slot convert mere membership to a representation by the identity instance, which makes the representation projection monic. For the finite comparison use the same lower completed coefficients C_h,D_h as in §1. Their permission in the gluing proof is justified below.

The new unique inverse gives the required image inverse for f. For g the required unique inverse classifies u[f[g]] in the completed generating family. The extended substitution of §2 gives the image inverse for u[ρ] in that family. Move along the preceding f[g] ≃ ρ and use univalence of the completed family. This extends g. For the new proof entries of f[g] ≃ ρ use the context calculation of §2. This finishes the finite induction. In particular the argument does not need to translate a possible new axiom about arbitrary raw labels back into Γ.

**Lower coefficients.** In the comparison gluing proof lift the lower generating block and its identity instance first. Internally in the comma the latter gives equivalences of the two lower objects with their completions by the same old classifier theorem. On semantic parts these are equivalences by componentwise invertibility. The lower generating objects have size below the next bound by the inaccessible ladder. This is exactly the size premise used in the generic-point argument for a fixed slot. All other rows of the proof are unchanged. This gives the comparison for the exact finite Γ.

**Comparing an observation with its substitution.** For a term z of Γ at a fixed old observation boundary we claim z ≡ z[ρ]. The identification ρ² ≃ ρ alone cannot give this. We use the old (nat) rule. Fix an instance a of Γ and its completed families D_i → C_i in the surrounding context. For each level introduce a cover L_i → C_i and take the new generating family to be the pullback of D_i. Its completion is equivalent to D_i over C_i in the sense of families, by the cover and univalence. Indeed the completion map to C_i is fully faithful on paths by the two decoding comparisons and essentially surjective by the cover.

Extend these data to an instance a_L of Γ successively. At a closure step the instances ρ(a_L) and ρ(a) of the preceding prefix are identified by §2. Hence the two **barred** diagrams are identified. The original inverse at a now supplies the required inverse at a_L by the image theorem and the common completed family. This argument applies to the diagram irrespective of the proof terms used to qualify it. At the original covers K_i → C_i we recover a up to identification. At the identity covers we obtain ρ(a) up to identification. Both follow by the decoding identifications on the generating blocks and uniqueness on all remaining lists.

Here the cover itself can be written as a single ordinary §6 signature over the fixed C. For one level take

    W : ⋆,      u : W → C,
    s : C → M(W,u),      l : s ; m ≡ id_C,
    M(W,u) = Im_C(Core(W) → W → C),      m : M(W,u) → C.

The last line is notation. Core uses W in a last target, and the image uses Core(W) in a first source with fixed base C. Thus s and l are legal entries of a general signature. Interpret L by Core(W). The section and law give the cover by monicity. Any map of the W's over C extends to a morphism of this signature between two such structures. Indeed take a morphism h on the prefix W,u. The source of the section is fixed. Put s′ = s⟨h⟩ by (nat) and use reflexivity for its preservation entry. For the law, use (nat) along this extended prefix morphism, with fixed source and target C, to obtain l′ at s′. Take reflexivity again. These are exactly the transported left sides of [the morphism entries](../../../spec/kernel-summary.md#structures-and-morphisms). We have a morphism to the target with (s′,l′). Transport the entire morphism to the prescribed target using contractibility of the space of sections **with** law of the monic m. This avoids making an arbitrary choice of path between the underlying sections and trying to prove the law afterwards.

Take W = K with its map to C and W′ = C with the identity. The cover map gives this morphism. Use (nat) with the two ends the values of z(a_L) on the source and target structures, starting with reflexivity at the identity. The multimap sources and target of the observation are fixed. The ends may use the entire construction of a_L. This proves the claimed comparison, simultaneously for finitely many levels by concatenating their signatures. There is no covariance claim about the classifier or the original diagram.

**Readout.** Apply the finite comparison gluing proof to z[f] in Γ⁺. Substitute g in its canonical comparison. The old numeral or CaTT term and its fixed boundaries are unchanged. The left side becomes z[f[g]], identified with z[ρ], hence with z. This proves relative canonicity for §1 under the same [gluing and accessibility inputs](directed-universe-gluing.md#inputs-and-scope). It neither treats open quotation nor proves canonicity for arbitrary *unsubstituted* raw conclusions.

## 5. Comparison with the two lists of parameters

The [earlier public telescope](directed-universe-mere-closure.md#a-sufficient-rule-for-the-closed-extension) can be recovered for the proof. It can be left out of the declaration format. Here is a check of expressiveness in both directions. We compare the resulting classification statements up to transport, including their dependence on earlier declarations.

**From the earlier format to §1.** Suppose its public prefix Θ is interpreted in Γ by an old substitution e. The family entries are the completions. The other lists are the path comparison witnesses and the unique inverses already obtained. Then

    e[ρ] ≃ e.

On family blocks this is idempotence of completion. On the others it is the calculation for properties in §2. In particular retain inverse data for the *specified* path comparison in Θ. An arbitrary equivalence between two spaces without that specification would introduce choices.

For the next diagram d in Θ submit d[e] as template. The required diagram is d[e[ρ]]. To check its generic premises first use the original presentations under e. A completed slot witness becomes mere membership by the image theorem. Move the diagram by e[ρ] ≃ e. For instance for a generic point of the new base apply the base equivalence and use the old presentation there, prepending the equivalence of fibres to its comparison. Do the same over the middle object for the second premise. This keeps the old signature trees and their lower coefficients unchanged. Transport the groupoid and fibration data as well. The resulting image inverse moves back to the problem d[e] and gives its unique completed inverse. This extends e and proves the assertion for any finite list. In particular the extra completion visible on the submitted template costs no new instance.

**From §1 to the earlier format.** Maintain in the formal public prefix Θ an instance a of Γ whose generating blocks are the formal univalent families. In the actual raw context of the earlier format maintain an instance b of Γ with the original raw blocks. After expanding Θ there, a ≃ ρ(b) by §2. At a new declaration with template t, submit t(ρ(a)) in Θ. The generic premises in §1 can be instantiated at a, including any proofs originally using raw entries. In Θ mere membership gives an actual representation by univalence. For a lower coefficient that becomes a completion of a formal lower family, use the unit equivalence to that family. If needed first code the formal lower objects in Θ by the permitted lower slots at a point and move their codes along these equivalences.

The formal answer supplies the new entry of a by taking the image. After expansion we have ρ(a) ≃ ρ(ρ(b)) ≃ ρ(b) on the preceding prefix. Thus the same answer, moved along the diagram comparison and converted by the image theorem, supplies the new entry of b. The comparison of prefixes extends by uniqueness. This proves the converse without interpreting a raw label as a chosen representative of a completed code.

Consequently one can replace the public list by a checked substitution with no loss of the earlier closure instances. The only test on the generating entries of that substitution is their prescribed syntax. The semantic distinction between the two families survives, as the example of levels in §3 requires.
