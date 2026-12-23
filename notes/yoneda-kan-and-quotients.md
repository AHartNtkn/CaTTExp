# Effective quotients, the Yoneda lemma and Kan extensions, from the new fibrations

*2026-12-23, "Extend classifiers and fibration colimits". Argument level, unchecked. Fibrations are (E, p, α, a, Inv(α·ρ)). Maps "preserving transport" are those h with Inv(c_h), where c_h := α′ · Th · ρ (`reviews/cocart-as-comma-algebras-check-2026-12-23.md` §3). Descent is (DESC-po) and (DESC-lax). (U1) is §1 of `universality-new-kernel.md`.*

## 0. Answers

| Row | Answer |
|---|---|
| Quotients of sets are effective | **Correction:** my "yes" in `universality-new-kernel.md` §4 was too broad. (U) computes the total space of a family over the *untruncated* coequaliser C. Effectiveness is a statement about Q = ‖C‖₀. For a decidable relation, `homs-of-glued-objects.md` §3.9 proves it without descent. For a general R the missing statement is **(DESC-trunc)** (§1), and I have no derivation of it |
| The Yoneda lemma | **Yes, with no descent.** It is the free-algebra property of a ↓ C, from the data alone (§2) |
| Left Kan extension is the Kan extension | **Yes, modulo one unwinding** (§3). It uses (U1) at the cartesian variance and localisation as a finite pushout, and nothing at index dimension ≥ 2 |

## 1. Quotients

Let A be a set, R ⇉ A an equivalence relation with propositional fibres, C := coeq(R ⇉ A), and Q := ‖C‖₀.

*What descent gives.*
- (DESC-po) over C glues the family x ↦ R(x, –). The transport along r : x ~ y is the equivalence R(x, –) ≅ R(y, –) given by symmetry and transitivity.
- (U) at index dimension 1 gives its total space.

But the homs of C are free words in R (`homs-of-glued-objects.md` Theorem 2), so effectiveness is false for C itself. The statement is about Q.

*What is missing.*

> **(DESC-trunc)** A fibration over C whose fibres are n-types extends to ‖C‖_{n+1}, uniquely.

Applied with n = −1 to x ↦ R(x, –), it gives a family over Q. Encode–decode then gives q x ≡ q y ⇒ R(x, y).
- *Sound* in Cat_ω and in every ∞-topos model: n-truncated maps into X are classified by an (n+1)-truncated object, so they factor through ‖X‖_{n+1}.
- *Finite arity:* C, a numeral n, F : Fib(C), and the evidence that its fibres are `trunc n`.
- *Not derivable from (DESC-po) and (DESC-lax)* as far as I can see. ‖C‖_{n+1} is not a finite gluing of C, because its entry fills every loop, so the source depends on C. Its universal property gives maps out into truncated objects, and a fibration is not such a map (there is no universe). This is the same diagnosis as `homs-of-glued-objects.md` §4.
- *Why the obvious route fails.* For propositional fibres, transport along every loop is the identity (a prop has one endomap), so the family "kills" exactly what truncation kills. Turning that into an extension needs a descent statement along the truncation map, like (DESC-loc) for localisations. Truncation collapses cells. It does not invert them, so (DESC-loc) does not apply as stated.

**So:** decidable relations (which covers ℚ) need nothing. A general R needs (DESC-trunc) as a third descent operation. That is only worth adding if a wanted result needs a non-decidable R, the reals as Cauchy sequences being the example in `homs-of-glued-objects.md` §4. I propose no rule.

## 2. The Yoneda lemma

Let C be an object and a : ⊤ → C. Put T := the lax comma monad over C, so a ↓ C = T(a), with algebra μ.

> **Yoneda.** For every fibration (E, α, a_E, Inv) over C, restriction along η : ⊤ → a ↓ C,
>
>     Map^pres_{/C}(a ↓ C, E) → E_a,    φ ↦ φ η,
>
> is an equivalence. Its inverse is g ↦ α ∘ T g.

*Proof.*
- (T(A), μ) is an algebra in the repaired sense: μ η ≅ 1, and μ·ρ is invertible. Both are composites of arrows and connection squares in the lax comma, so the coherence rule gives them.
- α T g η = α η g ≅ g, by naturality of η and the unit a_E.
- Conversely, for φ preserving transport, Inv(c_φ) gives α ∘ Tφ ≅ φ ∘ μ. So α T(φ η) = α Tφ Tη ≅ φ μ Tη ≅ φ, since μ Tη ≅ 1 is again a coherence of the comma.
- Both comparisons are invertible cells natural in their arguments, so this is an equivalence of objects. With a parameter W, the same argument runs in 𝒦(W, –). ∎

*Uses:* the data of a fibration, the coherence rule, and nothing from descent. For *all* maps out of a ↓ C the statement is false. "Preserving transport" is what Yoneda needs, as in Gepner–Heine (2607.18418, Thm 4.5.6, Fun^cocart(Env a, E) ≃ E_a). The row "**T**, already to state it" in `wanted-results.md` is therefore answered by fibrations as data. The ability to state it is what was missing, and the data provide it.

## 3. Left Kan extension

Let f : A → B, and let E → A be a fibration.

*The object.*
- L := (E ×_B [I, B]) [W⁻¹], the free fibration on E → B, localised at W, the family of cells (ℓ^E_u, 1) : (e, g ∘ f u) → (u_! e, g) that compare E's own transport with the comma's.
- The localisation is a finite pushout along V ⊗ I → V (`pushout-homs-operation.md` §1).

*The claim.* L is a fibration over B, and preserving maps L → F over B correspond to preserving maps E → f*F over A.

1. *Free part.* By §2 with a parameter, preserving maps T_B(E) → F over B are the same as maps E → F over B, which are the same as maps E → f*F over A.
2. *Localisation.* A preserving φ : T_B(E) → F inverts W iff the corresponding g : E → f*F preserves transport. φ sends the cell (ℓ^E_u, 1) to the comparison c_g at u. **This unwinding is the step I have not written out.** It is a computation with c_g and the definition of W.
3. *L is a fibration.* α_L must come from μ. Maps out of L ×_B [I, B] are computed by (U1) at the cartesian variance: L ×_B [I, B] → L is the base change of the source map [I, B] → B, which is a cartesian fibration, and L is a pushout. So L ×_B [I, B] is the corresponding pushout, and μ descends because it respects W, which is associativity in the comma. The unit and Inv(α_L · ρ) are inherited.

*Uses:* §2, (U1)⁻, localisation as a finite pushout. Nothing at index dimension ≥ 2, so the expensive part of `universality-new-kernel.md` is not needed here either. That confirms the verdict there.
