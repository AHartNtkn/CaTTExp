# Is the canonicity of mere closure proved?

*2026-12-27, S139, item P-1 of [`directed-universe-answers-reading-2026-12-27.md`](directed-universe-answers-reading-2026-12-27.md). Thread "Check canonicity of the closure rule". Everything here is at argument level. Read in full: `directed-universe-raw.md`, `-canonicity-review.md`, `-local-descent.md`, `-mere-closure.md`, `-gluing.md`, `-closure.md`, `-hierarchy.md`, `-dependent.md`, `-indexed-pasting.md` and `-indexed-signatures.md`, and §1 of `-proof-audit.md`, all in `conjectures/outbox/`. The three files `-dependent.md`, `-indexed-pasting.md` and `-indexed-signatures.md` are checked by "Verify the repaired inner interchange proof", in [`universe-families-over-a-groupoid-reading-2026-12-27.md`](universe-families-over-a-groupoid-reading-2026-12-27.md) (**F**). From them this note uses only the conclusion, called **claim (1)** below. §5 is a second reading of F §2.*

## 0. Outcome

Mere closure comes in two forms. In the **local** form the two generic premises may first name representatives of codes that are only known to exist. In the **literal** form they may not.

**Yes, for both forms, at argument level and relative to the inputs of our canonicity theorem (S107).**

| Statement | Status |
|---|---|
| Local form: every closed observation at a free shape or at ℕ has a canonical value | **holds.** I tried to break it in nine places (§4) and did not |
| Literal form: the same | **holds.** It uses claim (1) as well, and claim (1) holds by F, after one repair (§5, W-1) |
| The size induction | **holds.** §2 has a shorter proof, which needs no change of universe |

Two arguments are new here and have one author each: §2 and the repair W-1. Nothing is machine-checked except the lemma of §3.1.

> **Claim (1).** Let S be a closed groupoid and z : 1 → S ⊢ H(z) an object, by a derivation with visible bodies. Then there are a closed D → S and, in the context z, an equivalence z\*D ≃ H(z). If H(z) has groupoid data, D is a groupoid.

The local form does not depend on claim (1). By claim (1) the local form also follows from the literal one, with further closure instances. So the literal rule is the one to consider, since it is the smaller of the two.

## 1. The gluing with temporary names

*The problem.* Closure gives a closed point of the image of a cover, and this point need not have a closed representative: swapping two copies of every code is a symmetry. So the usual gluing cannot lift the rule.

*The idea.* Interpret the original syntax S₀ in the gluing over a larger syntax S∞. S∞ has a new name r : 1 → R_F(t)_x for every closure block R_F(t) → P and every point x of P, repeated ω times. The names are parameters on the syntactic side. Nobody has to lift them.

*Checked:*
1. **Coverage.** G R → G P covers: a point is represented by a term, the term uses finitely many names, and its lift is named one stage later.
2. **The old inputs apply to S∞.** A name is a variable of the context. The lemma that syntactic paths are terms is stated in an arbitrary context, and the lax comparison for ⊗ takes closed terms as arguments, so names enter as arguments. The rows of the gluing use the rules of S∞, and those are the rules of S₀.
3. **The family.** A semantic code is a triple of a syntactic code k, a small category L and a map v : L → (GF)_k. So the semantic family contains *all* small categories.
4. **The comparison** R_c ≃ P_c ×_{GP} G R. Over a point p and a representative with fibre comparison d, what is left is (L, v, h : X ≃ L, v h ≃ d w), where X is the fibre of T_c at p and w its map to the syntactic fibre. For fixed h the choices of v contract, and the pairs (L, h) contract by semantic univalence. This uses that X is small, and nothing else.
5. **The two uses of images.** At a premise one needs only that a glued point of the image gives a semantic representative *merely*. That is the one-way argument of `whitehead-by-coinduction-soundness-canonicity-2026-12-23.md` §2. At the conclusion, R_c → P_c covers by 1 and 4, and it factors through the monic glued image, so that image is P_c. G is never asked to preserve images.
6. **The generic premises.** Every semantic point of P lies over a term of S∞, so the premise can be interpreted there. The local list is interpreted one entry at a time, each time eliminating mere existence into the property "X is small".

*Later constants.* "Verify the repaired inner interchange proof" found that for the general rule the closure of the glued family has to range over derivations that mention constants declared after the family. **Mere closure does not have this gap.** The semantic family is fixed once as all small categories, by 3, and is never closed under anything. Each instance is checked at its own place in the list, where every constant that it mentions already has a value. This covers a later instance for an *older* family that mentions newer constants (`directed-universe-hierarchy.md` §1). The bound for the syntax S∞ is chosen first and includes all constants of the finite proof.

## 2. The size induction

*What is needed.* If all object slots of a signature are smaller than an inaccessible κ, then so are the carriers of its first or last structure in the gluing with fixed syntactic part, also for nested signatures.

The proof in `directed-universe-canonicity-review.md` §1 compares a small universe with a large one, by closing diagrams under choices for λ stages. I found no error in it. Here is a proof without the comparison.

**Definition.** κ is inaccessible. An accessible category 𝒜 is *κ-good* if 𝒜 = Ind_λ(𝒜^λ) for a regular λ < κ with 𝒜^λ essentially κ-small. Write 𝒜^{<κ} for the objects that are μ-compact for some μ < κ. A functor between κ-good categories is *κ-good* if it preserves μ-filtered colimits for some μ < κ and maps 𝒜^{<κ} to ℬ^{<κ}.

> **Lemma 1.** Let 𝒜 be κ-good. (a) An initial object of 𝒜 lies in 𝒜^{<κ}. (b) So does a terminal object.

*Proof.* (a) Map(I, –) is constant at the point, and a λ-filtered colimit of points is a point. So I is λ-compact. (b) For a terminal T the category 𝒜^λ/T is 𝒜^λ, so T is the colimit of all λ-compact objects. That is a κ-small colimit of λ-compact objects, so T is μ-compact for a regular μ < κ above λ and the size of 𝒜^λ. ∎

> **Lemma 2.** κ-good categories and functors are closed under products and pullbacks with finitely many factors, and Fun(K, 𝒜) is κ-good for finite K.

*Proof.* If 𝒜 is λ-accessible, it is μ-accessible for every μ ≫ λ, and 𝒜^μ consists of retracts of μ-small colimits of λ-compact objects, so it stays κ-small (HTT 5.4.2.11). There are such μ below κ above any given bound: take μ = (ν^λ)⁺, since κ is a strong limit. A κ-good functor preserves μ-compact objects for all such large μ: the values at the κ-small set 𝒜^λ have a common rank below κ, by regularity of κ. So all functors in a finite diagram preserve filtered colimits and compact objects at one common rank μ < κ. At a larger rank the pullback is generated by the objects with compact components (the proof of HTT 5.4.6.6). There are fewer than κ of them, since mapping spaces between objects of 𝒞^{<κ} are κ-small. ∎

> **Proposition 3.** Let Δ be a first or last signature, possibly nested, whose object slots are κ-small. Fix the syntactic part, with its G-values κ-small. Then the category of semantic structures over it, its functors to the carriers, and all expressions of the grammar are κ-good. So the first or last structure has κ-small carriers.

*Proof.* Induct on the entries and on nesting.
- *Base.* The model C is presented by a κ-small category at a rank below κ, and so are its slices over the κ-small G-values.
- *Expressions without nesting.* A tensor preserves colimits in each variable and small objects. For a κ-small A, the residual A\– is right adjoint to A ⊗ –, which preserves compact objects at a common rank below κ, so it is accessible at such a rank. Its values on small objects have κ-small mapping spaces from the generators, so they are small. The glued residual is a finite pullback of such functors with the fixed term G(A\C). Finite limits are κ-good.
- *Entries.* An operation or a cell adds a pullback along a functor 𝓔 → Fun(K, C), with K finite, given by the ends of the entry. Such a functor is κ-good if its values at the vertices of K are, and these are expressions. **So a term in an end may pass through an arbitrarily large object.** Only its naturality in morphisms of structures is used, which makes it a functor on 𝓔.
- *Nesting.* Let p : 𝒟 → 𝓔 send a structure of the inner signature over E to E. p is κ-good.
  - *Inner first.* The section E ↦ (E, first structure) is left adjoint to p. It preserves colimits. It preserves μ-compact objects where p preserves μ-filtered colimits. So it is κ-good.
  - *Inner last.* The section R is right adjoint to p. The functor p maps the κ-small set 𝒟^λ to objects of a common rank below κ, so R is accessible at a rank below κ. For E in 𝓔^{<κ} the fibre 𝒟_E is κ-good by Lemma 2. Take λ above the rank of 𝒟_E → 𝒟. The terminal object of 𝒟_E is a κ-small λ-filtered colimit of objects of 𝒟^{<κ}, by the proof of Lemma 1 (b), and 𝒟_E → 𝒟 preserves it. So R(E) is in 𝒟^{<κ}.

  The adjunctions exist because structures restrict along E → E′ for an inner first signature and push forward for an inner last one (`section-6-and-last-structures-check-2026-12-23.md` §4).

Now apply Lemma 1 to the category of structures of Δ, and the carrier functors. ∎

The warning of `directed-universe-canonicity-review.md` is met. A rank chosen at each parameter separately would not make the nested structure an accessible functor. Here the adjoint gives the rank for all parameters at once, and the fibres are used only for the size of single values.

*Totals.* The fibre of q ; b at a point is the total of a family over B_x with fibres A_y. It is small because Fib(q) makes it a Grothendieck construction. Without Fib(q) this is false: κ parallel arrows over one arrow have small fibres.

## 3. From the larger syntax back to the kernel

The gluing gives a canonical value v and a proof of z ≡ v that uses finitely many names. So it is a proof in a context (r₁ : 1 → Z₁, …, r_n : 1 → Z_n(r₁, …, r_{n−1})), where each Z_j is merely inhabited. Let Q be the type of proofs of z ≡ v at the fixed boundary. Q is closed, and it is a proposition, because the free shapes and ℕ have sets of cells.

### 3.1 The tree

> **Lemma** (`directed-universe-raw.md` §2). For a closed proposition Q there is a closed object W that contracts if Q holds, and a code for W gives a point of Q.

W has nodes N(a, f), for a code a that contracts if Q holds and a map f from its decoding to W, and W is made contractible over Q. *Checked by hand and in Rocq.* The argument: N is injective by Lambek's lemma. Let e be an equivalence from a coded object to W, and n := N(a, e). Let J be the part of W where "w ≡ n implies Q". J is closed under nodes, since a node equal to n has n among its children. So J is all of W, and at n it gives Q. The relative form over a monic P → S (`directed-universe-local-descent.md` §3) is the same argument over S. All its signatures are first: the carrier occurs in sources only in open places.

*The Rocq check* states the lemma for types, with the universal property of W, function extensionality and the contraction of the labels over Q as premises. It has no axioms and does not use uniqueness of identity proofs. It does not check that the signatures are legal in the kernel. That part is by hand. The file is [`directed_universe_tree_check.v`](directed_universe_tree_check.v); it is not part of the `rocq/` build. "Check the researchers' universe formalization" read it independently, and it passes (2026-12-27).

### 3.2 The two readouts

- **Local form.** Declare the closure instance with P = 1 and total W, and use the names as the local list. There Q holds, so W is a point. The conclusion gives a code for W, hence Q. The instance is declared after the readout, so there is no circle.
- **Literal form.** Suppose there is one name, z : 1 → Z. Take the constant family Z × W → Z. At the generic z it is a point, so the literal rule applies. It gives a code for W over the cover Z of 1, and so over 1. For n names, use claim (1) to replace the context by one point of a closed groupoid S that covers 1. If S does this for the first j names, claim (1) at Z_{j+1} gives D → S, and D → S covers by the relative tree. So D does it for j + 1 names.

**What claim (1) is needed for.** Only for the types Z₂, …, Z_n, which are fibres of the representation covers R_F(t) at points x(r₁, …). It is not needed for the derivation of Q itself. It is not needed for the premises of closure instances either. That use, in `directed-universe-dependent.md` §1, shows that the local form follows from the literal one, and I checked it given claim (1). At the second premise one has to replace the generic point of B by one of Core(B), as is done there.

### 3.3 A way that avoids claim (1)

It is not needed now. If claim (1) turned out to fail, the smallest repair I know would be the declaration of `directed-universe-local-descent.md` §4: *if a closed proposition Q has a proof that uses names of representatives, append a point of Q.* I checked that it is sound and that it lifts to the gluing: the names get semantic values one after the other, the proof gives a semantic point of Q, and it agrees with the new constant since Q is a proposition. With it the readout needs neither the tree nor claim (1). By standard 14 it should not be added while claim (1) stands, since it is there only to make the proof go through.

### 3.4 What the theorem says

- The proof of z ≡ v may use closure instances that z does not use. In the theory with all legal instances this is no restriction. For a fixed finite list of instances nothing is claimed.
- There is no normal form for codes, and no closed representative of a code is produced.

## 4. Where I tried to break it

| Attack | Result |
|---|---|
| A later instance for an older family uses constants declared between them | no gap (§1) |
| A cell of a signature has an end that passes through a large object | harmless, §2 "Entries" |
| A nested last structure whose rank grows with the parameter | §2 "Nesting" |
| Names would have to be lifted, or would give a section of the cover | they are only on the syntactic side, and the lifts of different points are not related |
| The swap of two copies of all codes | excludes closed representatives, and none is claimed |
| The image is used in the wrong direction | §1, item 5 |
| The instance for W is used in the gluing that it is meant to finish | it comes after |
| W has large arities, so W may be too big for the signature test | W is only *formed*. It is never shown small by its signature, only by its contraction |
| z ≡ v is not a proposition, so Q could carry a choice | it is one at the observations of S107, and the theorem is stated only there |

## 5. Second reading of F §2 (pasting)

F §2 replaces a step that the researchers' note leaves open: that the comparisons on faces fit together when a face can be reached by two routes. **The new argument holds after one repair, W-1.** The notation is that of F.

| Step | Check |
|---|---|
| One literal recursion for k_p | ✓ At q[τ] the diagram τ[E] has the vertices τ_v[E], and the squares of the map to ⟦τ⟧(X) are the k at τ_v. So a face has one route |
| Step 2, (nat) in (X, e) | ✓ The sources are built from the inputs of E and are fixed, the target is a carrier, and the ends may be any terms |
| Step 3 | ✓ with W-1. ev and δ\*m are joined by a cell of type ≡, which is contracted relative to the faces |
| Step 4, "directly by (nat), and not by recursion" | ✓ **if E and F₀ have the same labels.** It is asked only for the expressions that occur as ends of a coherence, and parallel expressions share their boundary expressions, so the faces are the same. No agreement between the identification at q[τ] and that at q is used. The centre at m = 1 needs that the naturality of r_s at the identity is a unit. That is one more component of the literal recursion, by (nat-β) |
| Step 4 for other labels | **gap, W-1** |
| Stages 0, A, B | ✓ The comparisons for the ends are terms of the case (coh), over a context with cells of type ≡ that contracts to a pasting context. The sheet allows these inside a pattern, so both ends are pure, and SC reads them after contraction. After contraction every variable occurs on both sides: at stage A what is left is the f_v and the nullary d at the leaves off the path |

> **Corrected (2026-12-27).** The λ_p must not be entries of the signature, as W-1 has them below. F §2, "The labels", has the right form: they are terms over the operations on labels and the diagonals.

**W-1. The labels have to vary.** F is the free diagram on the inputs δ\*E, with one label S for each leaf. The labels of E are other groupoids L_e, already S × S if an input edge stands for a composite with two leaves. F says: compose the projection of F with the map of labels, and use step 4 over L. But this changes the restriction. For F_e = δ\*E_e over S and L_e = S × S, the pullback of F_e → S → S × S along the diagonal is
```
{ (s, y, a, b) :  y in E over (s′, s′),   a, b : s ≡ s′ },
```
and not F_e. So the sources of the two sides no longer agree, and at m = 1 one has the inclusion of δ\*F into the larger object, not an identity. (nat-β) says nothing about it.

*Repair.* Apply (nat) to a signature in which the labels are carriers too:
- the L_e and the vertices L_v; the E_e, their vertices and the projections E_e → L_e;
- the diagonals δ_e : S → L_e;
- for each pure term p on the finite list that the derivation uses, a cell λ_p as in F, from p[L] on the diagonals to δ at the output, over the λ of its faces.

(nat) holds for every signature, so projections between two carriers are allowed. The sources are built from F, L⁰ and S and are fixed, where L⁰ are the labels of F. The target S ×_{L_out} E_out is a limit with carriers in its targets, so it is covariant. Now r_p is a term over this signature, and m, with its map of labels ℓ : L⁰ → L, is a morphism out of (F, L⁰). At the identity both sides agree by (nat-β), as F says. The list of terms p is closed under faces and under the substitutions of the derivation, and it is finite.

*What this asks for.* ℓ has to preserve the λ_p. Go to one coordinate i of L_out. It belongs to one leaf of the tree, and there ℓ is the identity of S up to a cell of type ≡. So the λ_p of both sides live on the same path of the tree. The three stages of F, run with the data of both sides and the squares of ℓ, give the comparison: at each stage the context contracts to the one that F uses. ∎

*The comparisons ζ, q and ω.* F treats them in one line each. q is the case with labels ⊤. ζ is the case where the map S → S is replaced by z : ⊤ → S, and with W-1 it is an instance of the same (nat). I agree with both, and they are the thinnest part of the text.

## 6. A remark on the rule itself

The generic premises make closure a test at points. With it, *a closed monic map of groupoids is invertible if a generic point lifts through it* (`directed-universe-local-descent.md` §3). The sheet lists tests at points as not available and not wanted (`spec/03-invertibility-markings.md` §3.8). This is no new strength: by claim (1) for terms, the test for closed maps is already admissible without a universe, since the translated lift is a section.

## 7. What carries over to another universe rule

*Asked by the coordinator after Anthony's message of 2026-12-27: the researchers' proposals hold up, but the design is not acceptable as it stands, so the proofs should be adapted to a better one.*

| Part | Depends on the exact rule? | What it needs from another rule |
|---|---|---|
| Size, §2 | **no** | The rule only claims smallness of objects made by first and last structures, and by totals of families, from objects that are small. It is a statement about the grammar of signatures |
| The glued family, §1 item 3: codes are triples (k, L, v) with L any small category | **no** | A closed family over a groupoid. For a rule that gives a closed U with Hom_U(a, b) ≃ Fun(El a, El b) directly, the same triples with functors as arrows lift U. I checked the hom calculation of `directed-universe-gluing.md`: both sides are Fun(A, B) ×_{Fun(A, D_t)} G Fun(a, b) |
| The comparison, §1 item 4 | **hardly** | The conclusion speaks of representations of a family T over a groupoid, and the fibres of T are small. It is the same if the rule gives a code instead of mere existence |
| Claim (1), F and W-1 | **no** | It is about the kernel without a universe. Closed constants go to constant families. A universe rule *with parameters* would need its own row in F |
| Reading generic premises at every semantic point, §1 item 6 | only for rules with such premises | A rule whose premises are given over the parameter object needs no such step |
| The names S∞, the one-way image argument, the tree, and the readout for n names, §§1 and 3 | **yes** | They are there for one reason: the conclusion says that a code *merely* exists, so a closed code may have no closed representative |

**The dividing line is mere existence.** Suppose a rule concludes data that are unique: a code in a family that is univalent, or an operation on U whose decoding is given. Then the syntactic code k is a term, and the semantic value over it is unique by item 4. The names, the tree and claim (1) are then not needed, and canonicity needs only §2 and items 3 and 4. This is the argument of `directed-universe-closure.md` ("Canonicity for the revised rule").

So a design with a univalent U and closure operations that return codes has the shorter proof. Mere closure buys one thing for its longer proof: the generating family may be arbitrary. A design that does not ask for that has no reason to pay for it.

*Three conditions that every candidate has to meet for the proof to run:*
1. Each closure conclusion has small fibres in the full model, by §2. For totals this needs a family over the base and not just small fibres.
2. The conclusion is a property, or data determined up to a contractible choice. Otherwise the value chosen in the syntax need not lift.
3. The constants are closed. An operation with parameters is best stated as a closed map out of the object of its parameters.

## 8. Open

| Item | Owner |
|---|---|
| A reading of §2 | **done**, holds (`universe-families-over-a-groupoid-reading-2026-12-27.md` §6) |
| W-1 | **done**: written into F §2 in a corrected form, with the λ_p as terms and not as entries. That form is read in `universe-as-last-family-canonicity-check-2026-12-27.md` §6 |
| F §2 written into the proposal | "Design a universe of ω-categories" |
| The inputs of S107, on which all of this rests | S107 |
