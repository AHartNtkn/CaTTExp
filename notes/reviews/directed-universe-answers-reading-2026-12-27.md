# What the researchers' universe notes settle

*2026-12-27, S139. Thread "Design a universe of ω-categories". A reading of `conjectures/outbox/directed-universe-*.md` (about 100 files). §5 says which files were read in full. Everything is at argument level. The Rocq branches are read by "Check the researchers' universe formalization".*

## 0. Outcome

1. **There is a good notion, and it is a pseudo one inside the theory.** The universe is the classifier U of a family F → K over a groupoid that is closed under the operations of the kernel. Its homs are Fun, and all of its directed structure is derived by `directed-classifier.md`.
2. **The lax universe exists too, as a structure and not as an object.** It is determined by U and determines U. Widening the objects of the theory once would not turn it into an object (§2).
3. **All twelve tests hold for U,** on paper, T5 and T6 after repairs that are unread. This includes 0 ≠ 1 in the Cauchy reals (§3).
4. **One can use a universe today without a new rule,** as a hypothesis in the context. A rule is needed only for a closed universe. It is a new assumption: in the full model it amounts to an inaccessible cardinal.
5. **The notes contain many proposals for a rule, twelve outside the `family` files and twelve inside them.** §4 lists the first twelve with what is unattractive in each and what forced it. **None is a candidate for adoption.** They are used here as mathematics: theorems, obstacles and counterexamples. Our own design is `../universe-as-last-family.md`. *(Corrected: an earlier version spoke of two candidate rules and called one of them the baseline.)*

The prompt itself was read separately, and its maths holds (`directed-universe-maths-check-2026-12-27.md`).

## 1. The notion

Let F → K be any family over a groupoid, U its classifier, C := Core(U) and D the decoding over C. For a family t : T → P over a groupoid, write R_F(t) for the groupoid of a point x of P, a k and an equivalence T_x ≃ F_k. "t merely occurs in F" means that the relative image of R_F(t) → P is all of P.

> **Theorem** (`directed-universe-mere-closure.md`). Im_P R_F(t) ≃ R_D(t) over P.

*Checked.* The homs of U are Fun, so paths of C are equivalences of fibres. Hence R_D(t) → P is monic. R_F(t) is the pullback of R_D(t) along K → C, which is a cover, so R_F(t) → R_D(t) is a cover. A cover followed by a monic map is the image factorisation. ∎

So one asks only that fibres *merely* occur in F, and gets *unique* codes in the completed family D. This answers three questions of the prompt.

- **What is smallness?** For a family it is a map to U with an identification, which is unique if it exists. Codes are never given to an object variable, so the contradiction with (nat) does not arise.
- **One closure principle.** For q : A → B a family and b : B → P with P a groupoid: if the generic fibres of b and of q are given by first or last structures on objects that merely occur in F, then q ; b merely occurs in F. Function objects, Gray tensors, totals and constants are all instances.
- **Which universal property?** The pair (U, El) is terminal for cartesian squares, relative to its class of families. Closure alone does not determine the class: two inaccessible cardinals give two classes.

*A correction to our own note.* `universe-as-hypothesis.md` asked for raw codes: a map s giving a point of K for every family over F_k with fibres in F. With a code for the point, s gives a section of K → Core(U). For the finite sets, coded by ℕ, there is none, because of the transpositions. So raw closure excludes many families for no reason, and mere closure is the right hypothesis. The note is corrected.

## 2. Pseudo or lax

Write H for the structure with the same objects, homs Fun^lax(A, B), and composition out of the Gray tensor.

- **H is a structure in the theory:** a functor from strings of objects to lists of homs, which carries all coherences (`directed-universe-oriented.md`).
- **H determines U.** H has a vertex o with every H(a, o) terminal and H(o, a) ≃ A_a. A cell z : Z → H(a, b) is pseudo if and only if its action A_a ⊗ Z → A_b factors through A_a × Z. The pseudo cells form the homs of U. *Checked,* including that the test at o gives the test at every d. The side matters: z has to act on what comes before it.
- **U determines H,** by the residuals of ⊗ on its decoding.
- **Widening the objects once does not help.** Suppose oriented categories were the objects, and O an oriented category of them with O(⊤, X) ≃ X. Homs of an oriented category are ω-categories, so every X would be one. *Checked.* This leaves open a notion with directed interchange at every level. None is known (`pseudo-vs-gray.md` §2.5).
- **Yoneda needs pseudo.** Over I, the representable at 0 is constantly ⊤. Take the family with fibres ⊤ and I whose transport picks 0. Lax maps from the representable to it are arrows 0 → b in I, so there are two, while the fibre at 0 has one point. *Checked.* So presheaves with lax transformations do not satisfy the Yoneda lemma.

So our default, lax before pseudo, does not decide against U. The lax cells are kept where they are true: as cells of maps into U, and in H.

## 3. The tests

The derivations are in `directed-universe-tests.md`.

| Tests | Reading |
|---|---|
| T1, T2, T11 | From the classifier. Descent is used to prove T1, so T11 does **not** make descent redundant. |
| T3 | The next universe is a fresh family with a proof that K and F occur in it. No arithmetic of levels (`directed-universe-hierarchy.md`). |
| T4 | Yoneda, with Cᵒᵖ as the image of C in Fun(C, U). Followed, holds. |
| T5, T6 | An internal route to Kan extensions. **They hold,** with five steps repaired (`directed-universe-kan-extensions-check-2026-12-27.md`). |
| T7, T12 | Monoids as a pullback of a comma, with homs the homomorphisms. Holds. |
| T8 | Holds. Mere closure gives C² → C, whose diagonal is iterated. |
| T9 | **Holds.** Take L ∼_ε M if L(q) implies M(q − ε), and conversely, and lim X (q) := ∃ δ. X_δ(q + δ). I redid the limit law and the separation. |
| T10 | Needs no universe. |

*Strength, checked.* In the full model let κ be the first cardinal that is not a small set. Closure under Fun(–, 2) and subsets makes κ a strong limit, closure under totals makes it regular, and ℕ makes it uncountable. So the universe is given by an inaccessible cardinal, and one is enough.

## 4. The proposals

### 4.0 The list, without the `family` files

The proposals in the `directed-universe-family-*.md` files, twelve more, are listed in the same way in `universe-proposals-family-files-2026-12-27.md`. Technically most of these hold. *Kept* is what survives without the rule.

| Proposal | What is unattractive | What forced it | Kept |
|---|---|---|---|
| **A pair (U, El) with directed univalence, and certificates** (`-answer`) | A second grammar of signatures over a parameter, with its own places and boundaries | An object does not show its size, and the parameter was put into the signature | The equivalence of classification and directed univalence; the direct gluing of U |
| **Unique classification over a groupoid** (`-closure`) | One scheme with a two-step diagram A → B → P, two generic premises, and a code at every slot | The same, at one point instead of over a parameter | Univalence from the scheme at the identity; its gluing proof, which is the simplest |
| **Mere closure** (`-mere-closure`) | A relative image in the conclusion and at every slot | Wanting to assume less than unique codes | The theorem of §1; two copies of every code cannot be told from one |
| **One telescope with completion** (`-substitution`) | Every diagram is replaced by its image under a substitution that completes all families | Canonicity fails to lift when codes are not unique | The completion is idempotent |
| **Raw closure with local presentations** (`-raw`) | Lists of temporary names in the premises | The same | The tree W that has a code only if P holds |
| **Literal closure and a rule for closed propositions** (`-local-descent`) | An extra inference used only in the proof | Removing the temporary names | Codes descend along covers |
| **Levels by declaration order** (`-hierarchy`) | A seed for each new family, and closure under the previous K and F by coproducts | Avoiding numbered levels | Inclusions of universes are unique |
| **Last family with a negative guard** (`-coinduction`, `-row-guard`) | A test on relations between sets, as a condition for having a code | Wanting closure to follow from a universal property | **Refuted as a rule** (`-last-gluing`, `-last-closed`, `-last-diagonal`). The least inaccessible is a last structure in the full model |
| **First and last inside a larger classifier** (`-relative-last`, `-last`) | Needs a larger universe, and a finite list of operations | The guard had to be positive | No new rule in it; it is a theorem about a given universe |
| **Positive last rule** (`-positive-last`) | Bounds as proof trees, three kinds of step, exits | The same | Its judgment L(X), a bound that is not a type, is close to "small" in our design |
| **A comparison of two given objects** (`-relative-last` §6) | An unexplained assertion that one map is invertible | Reducing the last rule to one line | – |
| **Minimality added afterwards** (`-first-arities` §3) | A map to ∅, or a Boolean induction principle | Singling out one universe among many | Leastness is not used by any test |

The oriented universe (`-oriented`, `-pseudo-part`, `-general-pseudo`) is a structure in the present kernel and proposes no rule.

**What the list shows.**
1. *Every rule spends its length on recognising small objects.* The kernel's one sort ⋆ does not show size, and none of the proposals questioned that.
2. *Uniqueness of codes was given up and then paid for.* With unique codes, the images, the completion, the temporary names and the translation of `-dependent` are not needed.
3. *Admission by a negative test is impossible,* and leastness gives nothing we want.
4. *Whatever the rule, a universe is the classifier of a family over a groupoid.* So the directed part never needs a rule.

### 4.1 Mere closure

Closed constants K, F for each universe, with a seed that occurs in it, and one scheme: the principle of §1 for closed P, B, A, b, q.

- *Soundness:* fine. A small base with small fibres has a small total, because q is a family. Without that condition the rule is false (many parallel arrows over one arrow).
- *Compatibility with (nat):* fine, since every new term is a closed constant. So a finite proof is a proof in the present kernel extended by finitely many fresh constants of ordinary types. (An earlier version said that the constants can be replaced by variables. That is false: a constant can stand inside a signature or the context of a coherence, and a variable cannot.)
- *Canonicity:* argued **relative to** our gluing theorem and its size inputs. A closed code need not have a raw representative, since swapping two copies of every code is a symmetry. The argument adds representatives on the syntactic side and removes them at the end, with a tree W that has a code only if the given proposition P holds. *I checked the tree argument (`directed-universe-raw.md` §2).* For the scheme as stated, the removal needs `directed-universe-dependent.md`, which translates every rule of the kernel into families over a groupoid. Its author names it as the part most in need of a check. With temporary representatives allowed in the premises, this step is not needed.

### 4.2 First structures over a context

Today a carrier may lie over an object B. The proposal is to let it lie over a *context* Δ (`directed-universe-family-current.md`). For Δ = (A : ⋆) the universe is

```
first W over (A : ⋆)
    a seed
    W is closed under first and last formation
    for a : E → B:  W(B), and W(a ↓ b) for b in B, give W(E)
    two names of the same object are identified
```

### 4.3 Is a universe a first structure over a context?

**Yes as mathematics.** This explains where a universe comes from: it is the least class of objects closed under what the kernel can form. Univalence is an ordinary cell, closure under totals is one line about commas, and the universe gets an induction principle. No part of it speaks of directedness.

**Not as a rule,** for five reasons.

1. **"Closed under formation" is not an entry.** It is a binder over derivations of the kernel, and no signature of §6 has one. The notes give a sheaf model in which a particular finite list misses a closed object (`directed-universe-family-sheaves.md`). *Corrected 2026-12-27:* the model holds, but it does not show that no finite list works. One more row, localisation, gives that object and a large class of others, and whether some finite list gives everything is open (P-8; `directed-universe-sheaf-model-check-2026-12-27.md`). Until that is settled, the part that makes it a *universe* is still special. Mere closure also reads the external places of a formation, but as a premise of one rule. Here it becomes an entry, which every comparison has to carry along.
2. **Not every signature over a context has a first structure.** A constructor without inputs for every object A has none: a two-point model can separate any A from the others, so there would be too many points. *Checked.* So the rule needs a new side condition, bounds on the places, with its own checker.
3. **It does not hold in open contexts.** The first structure is compared only with closed competitors that come with certificates. This is weaker than (lift) of §6, and the closed instances do not force W to be least: a model can skip an inaccessible cardinal (`directed-universe-family-spectrum.md`).
   Leastness also gives no induction over the small objects. To show that a property P is closed under formation, a proof may use nothing about the unknown formation, so it can only cite families that are already closed (`universe-table-inputs-reading-2026-12-27.md` §4). The Rocq branch refuses induction for such a declaration as well.
4. **It gives nothing on our list beyond mere closure.** T1–T12 use closure and not leastness.
5. **Given a universe, the rest of it is an ordinary signature.** This is the proposition below.

The reading of the split construction (`universe-split-and-table-reading-2026-12-27.md` §5) comes to a related point from the other side. A declaration that mixes a universe-like family with witnesses is the pure rule followed by an ordinary first structure, so only the pure rule would be an assumption.

> **Proposition** (argument level; read, holds: `universe-graded-proposition-check-2026-12-27.md`). Let U be a universe with core C and decoding D. Take a first signature Σ with carriers over (A : ⋆), whose operations have inputs W at grades A₁, …, Aₙ and side parameters that are given by an object J over Cⁿ when the grades are in U. Several inputs W are combined by the relative tensor T_J = J ×_{Cⁿ} (W ⊗ … ⊗ W), as in the kernel, and not by the product. Suppose the grade of each result, at small grades and at *every* parameter in J, is in U, by an operation under which U is closed. Let W → C be the first structure of §6 of the same signature with C in place of (A : ⋆). Then W is first among *all* structures of Σ, also those with grades outside U.

*Proof.* Let T be a structure of Σ, with grades given by a family G → S. Let R be the groupoid of a c in C, an s in S and an equivalence D_c ≃ G_s, and put T|C := T ×_S R, which lies over C. A map W → T over the grades is a map W → T with an equivalence between the decoded grade of w and the grade of its image. By the property of the pullback this is a map W → T|C over C. D is univalent, so R → S is monic, and T is the coproduct of its parts over R and over the rest. So the operations of T restrict, also those with several inputs. Inputs in T|C are inputs of T with names of their grades in C. The result has the grade that Σ computes, which has a code by closure, unique with its identification since D is univalent. So T|C is a structure over C, and a map preserves an operation into T iff it preserves it into T|C, since both are the same cell over the pullback. By (lift) and (unit) for W, there is an essentially unique map. ∎

*Example.* Binary trees graded by objects, with leaves at given small objects and a node taking grades A, B to A × B. Over C this is the signature H → W, W ⊗ W → W, the second over C ⊗ C ≃ C × C → C. The two tensors agree at C because C is a groupoid. W ⊗ W and W × W agree only if W has no directed cells, as here when H is a groupoid.

So a universe with the present §6 already gives the graded families whose grades are functions of the input grades and of bounded parameters. Families of inputs indexed by a varying object, as in the comma entry, and grades that depend on the input points are not covered. What the general rule adds is that the universe is the *least* one, and by reason 3 its closed instances do not even force that.

**Conclusion on P-7.** The general rule adds only leastness, which no result needs. This says nothing in favour of mere closure as a rule (§4.0).

*Rejected by the notes themselves:* taking the class of all objects that cannot be shown to be too large. It breaks canonicity for numerals (`directed-universe-last-diagonal.md`), by a closed numeral that is 0 in one model and 1 in another.

## 5. What was read, and what is open

**Read in full:** answer (most of it), mere-closure, closure, raw, hierarchy, tests, pseudo-part, oriented, extensions, proof-audit, canonicity-review, dependent, last, last-diagonal, and of the family files current, decision, splitting, table, implementation, unified, extensions, contexts, spectrum, matching, gluing. **Read in part:** coherence-review, local-descent, first-arities, dense, sheaves, limit, parameters, carriers. **Opening only:** the rest. "Checked" above marks what I verified myself. The 18 finite check scripts were run and pass. They test finite cases and prove none of the theorems.

| Open | Reader |
|---|---|
| P-1. Canonicity of mere closure: raw §§1–4, the size induction in canonicity-review §1, and dependent | **read** (`mere-closure-canonicity-check-2026-12-27.md`): it holds, relative to S107; §7 there says what carries over to another rule |
| P-2. The general rule: family-current, splitting and table | the rules: **read** (`directed-universe-family-current-check-2026-12-27.md`), no contradiction, decidable given the supplied derivations; splitting and table: **read**, they hold after two repairs (`universe-split-and-table-reading-2026-12-27.md`); the older inputs those cite: **read** (`universe-table-inputs-reading-2026-12-27.md`), they hold given P-1 |
| P-3. The lax structure: currying, representability, density, and the comparison in pseudo-part §§3–5 | **read**, holds with no repair (`directed-universe-lax-structure-reading-2026-12-27.md`); a shorter proof with uniqueness in `../gray-tensor-is-rigid.md` (checked) |
| P-4. The sheaf model of §4.3, reason 1: sheaves, limit, dense | **read, holds** for the one list it treats (`directed-universe-sheaf-model-check-2026-12-27.md`) |
| P-5. T5 and T6: extensions, "An internal route to T5" | **read**, they hold (`directed-universe-kan-extensions-check-2026-12-27.md`), with five steps repaired in `../kan-extensions-with-a-universe.md` (unread) |
| P-6. The two Rocq branches, compared with §4 | "Check the researchers' universe formalization" |
| P-7. The proposition and the verdict of §4.3 | argued here; to be read with P-2 by "Check kernel derivations and decidability" |
| P-8. Does some finite list of operations give every closed first and last structure? | "Check whether finitely many operations suffice" |
