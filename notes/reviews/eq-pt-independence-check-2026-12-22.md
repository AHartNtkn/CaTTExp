# Check of `eq-pt-independence.md`, and how far (EQ-pt) can be derived

*2026-12-22, ledger S90. By "Check the strict inner interchange proof", at the coordinator's request. By hand, argument level. §§2–4 are new and **not independently checked**.*

## Verdict

**Correct with fixes (N1–N3).** The derivation at presented W is right, and it goes much further than the note says. (EQ-pt) is still not derived in general.

- **One closed statement is left (§2).** (EQ-pt) is equivalent, over the other rules, to: for a *variable* W, a specific term Im(W) → W is `inv`. So W a variable is the whole problem, and every other case is an instance.
- **Most of the listed cases are derivable (§3).** Products, tensors, all colimits, all suspensions ΣA, and INIT whose point constructors have sources built from sorts by ⊔, × and ⊗.
- **There is one general reason for the rest (§4).** (EQ-pt) is derivable at ΣA for *every* A, and A is a hom of ΣA. So closure under homs, a limit of a cotensor, already gives (EQ-pt) in full. No separate argument for limits or cotensors can be easier than the whole question.

K⁻ is K_A without (EQ-pt). (INV-pt) at general W is derived from (EQ-pt), so K⁻ does not have it. Nothing below uses it.

## 1. The three claims

**§1 of the note (the gluing does not separate): correct for closed terms, N1.** The syntactic part of a glued map is a closed term, and canonicity is for closed terms. So the statement proved is: (EQ-pt) holds in Gl⁻ iff it is admissible in K⁻ *in the empty context*. For v over a context Γ with object variables, the gluing says nothing directly. This matters, because by §2 the case that decides everything is W a variable. The conclusion, that Gl⁻ is no evidence either way, stands.

**§2 (presented W): correct.** Two remarks.
- Step 3 needs no induction over the boundary. U ⊗ ⟦Dⁿ⟧ is (U ⊗ ⟦Dⁿ⁻¹⟧) ⊗ I with its ends collapsed onto U, and (i) has an arbitrary parameter. So once the two points lift, the whole cell does.
- The same remark shows that the parameter need not be a groupoid or a globe. That is the step to §3.

**§3 (models with dense globes): correct.** The reading of the point context as Core(W) is right, and (G-abs) forces it.

**§4 (what a countermodel must be): one direction only, N2.** The note says that (EQ-pt)'s independence *is* the question whether K⁻ forces (D).
- (D) for every W gives (EQ-pt): correct.
- The converse is known only at each finite level, (EF)^k ⟺ (D)^k (`collage-rule.md` §5). For W with non-invertible cells at every level it is open.
- At a single W the two differ. If J → A is a mono that receives every globe and is not an equivalence, then so is ΣJ → ΣA, so (D) fails at ΣA. But (EQ-pt) is derivable at ΣA (§3).

So a countermodel to (EQ-pt) is one to (D), and one to (D) need not be one to (EQ-pt). "W is not a colimit of its globes" is necessary for a failure at W, not sufficient.

**The list of remaining cases, N3.** It should be shortened as in §3 below. In particular the sentence that a source such as J × J fails is too pessimistic.

## 2. One statement: the variable case

For W : ⋆ write c : Core(W) → W, and for X over W put Q(X) := (X × X) ×_{W × W} [I, W]. Let

    Im(W) := μ( X over W,
                j : Core(W) → X            over c,
                a : Q(X) → [I, X]          over the identity of [I, W],
                r a ≅ 1,  a r ≅ 1          `inv` )

with r : [I, X] → Q(X) the comparison, and p_W : Im(W) → W. The sources are finite limits of the sort and fixed objects, the targets are `lim`, and the base parts are identities, so this is a legal signature (spec §9.3).

> **Theorem 1.** Over K⁻, (EQ-pt) is equivalent to
> **(E)** W : ⋆ ⊢ p_W `inv`.
> More precisely, for each W: p_W is `inv` iff every fully faithful v : J → W through which a generic point lifts is `inv`.

*Proof.*
- (⇐) p_W is fully faithful, by a and its two cells. A point of W factors through Core(W), so it lifts by j. So p_W is one of these maps v.
- (⇒) Let v satisfy (i) and (ii). Apply (G-abs) with G := Core(W) to the pairs (j, e) of (ii). An `inv` cell is a point of a limit, a pseudo cotensor, so this is a section of an object over G. It gives Core(W) → J over W. With the inverse of (i), J is an algebra for the signature. INIT gives Im(W) → J over W. If p_W is `inv`, v has a section u with v u ≅ 1.
- *A fully faithful v with a section is `inv`.* v u v ≅ v, and (i) with parameter J lifts this cell and its inverse to cells u v ⇄ 1. Their composites are the identities, because (i) makes lifts of a cell unique. ∎

So (EQ-pt) is one sequent about one term. Since derivations are stable under substitution, the case of a variable contains all others. "p_W is `inv`" is also a mark, so it can be used in FULL and in inductions. Write **W ∈ 𝒫** for it.

*Meaning.* Im(W) is what the points of W generate under arrow families with arbitrary parameters. (E) says that this is everything.

## 3. What is derivable: closure of 𝒫

> **Theorem 2.** In K⁻, 𝒫 contains:
> 1. every `grpd_1` object;
> 2. every retract of an object of 𝒫;
> 3. every colimit, with any marking, whose object vertices are in 𝒫, and every object obtained from one in 𝒫 by attaching K ⊗ ⟦Dⁿ⟧, n ≥ 1, along K ⊗ ∂⟦Dⁿ⟧, **for any K whatever, if for n = 1 the two maps K → W factor through an object of 𝒫 over W**;
> 4. ΣA, for **every** A;
> 5. A ⊗ B and A × B, for A, B ∈ 𝒫;
> 6. the total object of a cocartesian fibration over a finite pseudo colimit, if its restrictions to the vertices are in 𝒫;
> 7. INIT objects with one sort whose operations into the sort have sources built from the sort and objects of 𝒫 by ⊔, × and ⊗, and whose other constructors attach cells of dimension ≥ 1, with any source, between maps built from those operations.

*Proof.* Let v : J → W satisfy (i) and (ii). By Theorem 1 it is enough to find a section. Two facts are used throughout.
- *(a)* For q : W′ → W with W′ ∈ 𝒫, q lifts to J. The base change of v along q satisfies (i) and (ii), so it is `inv`.
- *(b)* If f, g : V → W lift, every cell f ⇒ g over V lifts, for every V, by (i). Lifts are unique up to unique `inv` cells, and v reflects `inv` cells.

1. (ii) and (G-abs).
2. If W is a retract of W′, lift W′ → W by (a), and restrict it along W → W′.
3. Lift the vertices by (a). Lift the cells by (b), with parameter γ(x) ⊗ ⟦Dᵈ⁻¹⟧ or K ⊗ ⟦Dⁿ⁻¹⟧, whose ends lift. For n ≥ 2 the two ends in the last direction restrict to maps out of K that are already lifted. Assemble by the universal property.
4. ΣA has vertices ⊤, ⊤ and one attached A ⊗ I, whose ends factor through ⊤. This is 3.
5. Let W = A ⊗ B, with v : J → A ⊗ B. Put B′ := B ×_{A\W} (A\J), along the unit B → A\(A ⊗ B).
   - B′ → B is fully faithful. A\(–) preserves limits, and an arrow family in A\J with parameter V is a map A ⊗ V ⊗ I → J. So this is (i) with parameter A ⊗ V.
   - A generic point b lifts to B′. This asks for a lift of A → A ⊗ B, x ↦ x ⊗ b, which (a) gives, as A ∈ 𝒫.
   - So B′ → B is `inv`, as B ∈ 𝒫. Its inverse is a map A ⊗ B → J over W.

   For W = A × B, run this with κ : A ⊗ B → A × B in place of 1. The lift A ⊗ B → J inverts the mixed cells, because κ does and v reflects `inv` cells. By (MIX-intro) and (×-out) it factors through A × B.
6. Base change along a cocartesian fibration preserves pseudo colimits (DESC-univ). Use 3.
7. Such an object is the colimit of a sequence X_n over ℕ. X_{n+1} is obtained from X_n by applying the sources to X_n and attaching cells. "X_n ∈ 𝒫" is an `inv` mark at the point n, by Theorem 1. Let N′ := Full(ℕ; n. that mark). It contains 0, and the successor by 1, 3 and 5. So ℕ-recursion gives a section of N′ → ℕ. The total object over ℕ is in 𝒫 by the same argument with ℕ as a groupoid, and W is a pseudo coequaliser of it. ∎

*Limit of 7.* That the initial algebra is the colimit of the sequence needs sources that preserve sequential colimits. For ⊔, × and ⊗ of the sort they do. I have not treated several sorts, bases, or nested signatures in detail.

## 4. The general reason the rest fails

> **Theorem 3.** Over K⁻ the following are equivalent:
> (a) (EQ-pt);
> (b) 𝒫 is closed under homs: if W ∈ 𝒫 and x, y : ⊤ → W, then Hom_W(x, y) ∈ 𝒫;
> (c) 𝒫 is closed under finite limits with lax cones.

*Proof.* (a) makes 𝒫 everything. (c) gives (b), since Hom_W(x, y) = ⊤ ×_W [I, W] ×_W ⊤ is such a limit. For (b) ⟹ (a), let A be a variable. ΣA ∈ 𝒫 by Theorem 2.4. And Hom_{ΣA}(s, t) ≃ A in K⁻:
- DESC₀ glues a cocartesian fibration over ΣA with fibre ⊤ over s, fibre A over t, and transport A × ⊤ → A × A over A given by the diagonal.
- Transport of the point over s gives Hom(s, t) → A. The glued arrow family gives A → Hom(s, t). The composite on A is 1, by the transport of the glued cell.
- The other composite is 1 by the transport of the identity (`k-core-theorem.md` §1), applied to the preserving map from the glued fibration to s ↓ ΣA.

No step uses (EQ-pt), (INV-pt) or (Det). So A ∈ 𝒫 for a variable A, which is (E). ∎

**In words.** Full faithfulness has arbitrary parameters. So a family of *arrows* of W, over any object A, comes for free once its ends do. A family of *points* of W, over a directed object A, is what cannot be reached. Forming ΣA turns A into a family of arrows. Taking a hom turns it back into a family of points. That is the step that no other rule supports.

| Case left over in the note | Now |
|---|---|
| W a variable | equivalent to the whole of (EQ-pt) (Theorem 1) |
| products | derivable, if the factors are in 𝒫 |
| lax limits, cotensors [I, W], homs | closure is equivalent to (EQ-pt) (Theorem 3), even for W as simple as ΣA |
| INIT, sources with ×, ⊗, ⊔ | derivable (Theorem 2.7) |
| INIT, point constructors with sources [I, X] or homs of X | the hom case again, at each stage |
| FULL sub-objects | open. Not reduced to homs, and not shown equivalent. The obstacle is that a map into Full(D; …) does not extend to a map into D. It follows if 𝒫 is closed under homs, since then everything does |

**What this says about a derivation.** It would have to give (b) at ΣA for a variable A. Everything known about ΣA is about its homs, so it returns A with nothing gained. I see no induction that this feeds. This agrees with `eq-pt-derivability.md`, where r_v reproduces the failure on a limit.

**What this says about a countermodel.** It is enough to find a structure for K⁻ with one object A where p_A : Im(A) → A is not an equivalence. The structure has to contain A as a hom of the good object ΣA. So good objects have bad homs there. No candidate that restricts the class of objects to generated ones can work, because it is not closed under homs.

## 5. The question in its sharpest form

For the next sending of r6, this can replace the addendum of §4 of the note. It is the general question, for one term:

> *Is the initial fully faithful map Im(W) → W through which Core(W) factors an equivalence, in every structure? Equivalently, let 𝒫 be the class of objects W for which it is. 𝒫 contains ΣA for every A. Is 𝒫 closed under homs?*

## 6. Items

| Item | Owner |
|---|---|
| N1–N3 in `eq-pt-independence.md` | "Prove the whole kernel sound" (author) |
| §5's form in the r6 prompt, when it is next sent | "Verify the repaired inner interchange proof" (r6) |
| Independent check of Theorems 1–3 | the coordinator assigns it |
| FULL sub-objects of objects in 𝒫 | "Check the strict inner interchange proof" |
