# The sheaf model against a finite list of operations: a check

*2026-12-27, S139 item P-4. Thread "Check whether finitely many operations suffice". A reading of `conjectures/outbox/directed-universe-family-sheaves.md`, `directed-universe-family-limit.md` and `directed-universe-family-dense.md`, all in full, with the rows they use in `directed-universe-family-example.md`, `-carriers.md`, `-closure.md`, `-signatures.md` and `-gluing.md`. Argument level. §§3 and 4 contain new arguments, **read** (`localisation-row-reading-2026-12-27.md`, called [LR]): they hold, and its repairs L-1 to L-3 are written in.*

## 0. Outcome

1. **The calculation is right, and I found no gap in the model.** The closed proposition P′ is not in the least family F for the worked list, in a model of sheaves, although F contains everything P′ is built from. The transfer to the kernel is relative to Theorem R's inputs, as the notes say, and to a weakly compact cardinal with inaccessibles above it.
2. **It does not show that a finite list is not enough.** It shows that *this* list is not enough. What fails is not finiteness: the same proof excludes P′ for any set of rows of the same kind, infinite sets included (§3.1).
3. **One more row gives P′** (§3.2): localisation at a family of maps. So the obstruction is a fact about a choice of list.
4. **That one row gives much more** (§4): every first structure on groupoids whose sources are families of mapping spaces. This covers W-types, inductive families, least predicates, truncations, quotients, pushouts and algebras with infinitary operations and laws.
5. **Whether some finite list gives every closed first and last structure is open.** §5 names the two cases that are left. If the answer is yes, a universe is the first family closed under a finite list, and the general rule needs no binder over derivations.

So the sentence in reason 1 of §4.3 in `directed-universe-answers-reading-2026-12-27.md` that the binder "cannot be avoided by a finite list of operations" was too strong. It is corrected there.

## 1. Is it a model?

**The site.** Points are the stages α ≤ κ and isolated points (α, n) for α < κ. Basic opens are the isolated points and U_α minus finitely many of them. A cover of U_α ∖ J has a member that contains stage α, so it contains some U_α ∖ J′. The rest is finitely many points. So **every cover of a basic open refines to a finite partition into basic opens**. *Checked.*

Two consequences carry most of the proof, and make it shorter than the notes do.

- *Every basic open W is projective.* A sheaf is a presheaf that takes these partitions to products. Images, components and cores of sheaves of groupoids preserve finite products, so they are computed on each W. "Merely there is" over W means that there is one over W. This is what (fill) and (img) need: an image cover gives lifts on W itself.
- *Stalks do the rest.* The stalk at a stage α is the filtered colimit of X(U_α ∖ J) over finite J, and at an isolated point it is a value. These functors preserve finite limits, all colimits and ⊗, and together they detect equivalences: a map that is invertible at α is so on some U_α ∖ J, up to splitting off points. So reflection is monoidal and left exact, and a statement about finite limits, colimits and ⊗ holds in sheaves because it holds in C.

**Rule by rule.** I compared §§2–6 of the sheaf note with the table S.3 of `theorem-r-proof.md`.

| Rules | Argument | Verdict |
|---|---|---|
| coherence, (coh-β), (eqv), (arrow), (prod) | finite shapes, stalks | holds |
| first and last structures, (unit) | presentability, linear sources pulled back before reflection, weak H4′ | holds |
| (nat), (nat-β) | strong diagrams of sheaves, not global points. This is needed, since a residual is not computed on stalks | holds, given H2(b) |
| (img), (fill) | projectivity. An index in ℕ over W is constant only after a finite partition, which is harmless | holds |
| (effective), both types | descent for presheaves, then reflection. It never says that sections of a pushout are pushouts of sections | holds |
| evaluation at sections over W | restriction to an open has both adjoints. The left one extends by ∅, a sheaf because a partition of an open outside W has a part outside W, and ∅ × X = ∅ | holds |
| the family rule, later families included | an inaccessible λ above the whole site, then the restriction lemmas | holds |

*What it rests on.* Theorem R is stated for the models C and D, so §§2–6 are an extension of its proof and not an instance. Its input H2(b) (diagrams with strong naturality) is only sketched, and this model uses it. That is the item in S.7 there, with its owner. The model is for the inductive C. Nothing is claimed for D.

## 2. Does it refute what is claimed?

**The proposition.** q(s) says that the binary stream s is eventually 0. C(s) says ∀t. q(t) ∨ (q(t) ⇒ q(s)). P′ is the least proposition with ((q(s) ⇒ P′) ⇒ P′) for every s with C(s). I redid the calculation.

- *At an isolated point:* logic is classical there. The constant stream 1 satisfies C, and its q is false, so P′ holds.
- *At α < κ:* let the bit n of s_α be 1 exactly at (α, n). Then q(s_α) holds everywhere on U_α except at α. If q(t) fails at α, its truth set misses α and lies in that of q(s_α). So C(s_α) holds, and P′ holds at α by induction.
- *At κ:* suppose C(s) at κ. For each β < κ, use t = s_γ with β < γ < κ. It fails at κ and holds at β, so q(s) holds at β. The bits of s have countably many exceptional points in all, which lie below some δ < κ. A bound for the tail at δ is then one at κ. So q(s) holds at κ, and the open set of all points but κ is closed under the rule.

So P′ holds everywhere but at κ. ∎ This part needs only that κ is regular and uncountable.

**The invariant.** F consists of sheaves X with X(W) ≃ lim_{α<κ} X(W ∩ U_α) at each W around κ, and with κ-small sections at smaller opens. P′ fails it, since the limit is 1 and the value at κ is ∅. I checked the rows.

- *Limits, functions, totals, runs:* the condition says that X is the right Kan extension from the opens without κ. A map A → B extends as soon as B satisfies it, with no condition on A. Totals go by the base and then the fibre. A run is reached through its finitely iterated hom cores.
- *Coproducts, pushouts, ⊗, components:* the tower lemma. Towers of height κ with levels of size < κ have threads, by the tree property. So their limits commute with small colimits, and an accessible functor of rank < κ preserves them. Reflection adds a colimit over finite sets of points, and a compatible family of finite sets is finite because κ is regular and uncountable. *The tree property is really used:* a tower of nonempty sets without a thread would be a sheaf that satisfies the condition, while its image in 1 would not.
- *Constants:* ℕ, for the same reason about finite sets.

**The inputs.** P′ is written over D′ and E′, which are in F by actual rows (sheaf note §8). The image of H → B, for a set B, is the equaliser of B ⇉ π₀(B ⊔_H B). *Checked.* So the instance has all its premises.

**The claim.** Neither "P′ occurs in F" nor its negation is derivable. The first fails in the sheaf model. The second fails in the full classical model, where P′ is true and F contains 1. This is a separation for the worked list, with seed 1. The sheaf note says in its last sentence that it "does not preclude another finite signature". That is accurate, and our reading note had lost it.

**The dense note.** It treats an older system that the notes themselves have dropped: closed induction lists with a guarded negative assertion. Its sheaf X is λ at the top stage and 1 elsewhere. It is invisible at the isolated points, where all the guarded assertions are decided. Holds. It shows that such assertions do not make the answer least. It says nothing about finite lists, so nothing in this question depends on it.

## 3. A fact about the maths, or about one list?

### 3.1 Finiteness is not what fails

> **Observation.** Let Λ be any set of rows, each of which is a limit, a function object, a total, a run, or an operation given by an accessible functor on diagrams in C, applied to sections and then sheafified. The operations are given before κ is chosen. Then, given a weakly compact κ above the size of Λ and the sizes of presentations of its functors as colimits of representables, with inaccessibles above κ, the least family for Λ misses P′ in the sheaf model at κ.

*Proof.* §2 uses nothing else about the rows. An operation defined inside the sheaf model could have a rank that grows with the site, so it is excluded (L-2). ∎

So an infinite list of finite colimits, truncations and so on fails as well. What P′ needs is *generation with arities taken from the family itself*. In its rule the hypothesis q(s) ⇒ P′ has the arity E′_s, which varies with the input and stands on the left of an arrow. The operation (D, E) ↦ P′ is therefore not a functor of E along all maps, and the tower lemma does not apply to it. The worked list has no row of this kind, not even W-types.

### 3.2 One row repairs it

**Row Loc, simplest form.** *Inputs:* A, two families S, T over A, a map s_a : S_a → T_a over A, and an object X. *Output:* the localisation L(X), the first object under X for which every map L^{T_a} → L^{S_a} is invertible.

It is a legitimate row. The output is one ordinary first structure with fixed objects A, S, T, X, so it has a bound tree. It is invariant under equivalence of the inputs, so both restriction proofs go as for pushouts (`directed-universe-family-signatures.md` §2).

> **Proposition 1.** P′ ≃ L(∅) for the family of maps E′_d → 1 (d in D′) together with 2 → 1. So P′ is in every family closed under the worked rows and Loc.

*Proof.* Local for 2 → 1 means that L → L × L is invertible, so L is a proposition. For a proposition, local for E′_d → 1 means (E′_d ⇒ L) ⇒ L. So the local objects are exactly the propositions closed under the rule of P′. L(∅) is the first of them, and so is P′. The inputs are D′ ⊔ 1 and a family over it with fibres in F. ∎

**A repair that does not work.** One might add W-types and use the truncation of the W-type of (D′, E′). *In the sheaf model this is not P′.* P′ holds at the stage ω, and the truncation does not:
- *No section over all stages below ω.* Let w be one, with label s. For each n, use C(s) at the stage n + 1 with t = s_{n+1}. It fails at n + 1 and holds at n, so q(s) holds at n whether or not it holds at n + 1. So q(s) holds at every stage below ω, and the branch of w is again a section over all of them (up to isolated points). This repeats for ever, against well-foundedness.
- *No section near ω.* The first point holds for every open set that contains all stages below ω, whichever isolated points it misses. As long as the label's q holds at ω, the branch is again a section near ω. By well-foundedness some label in this chain has q false at ω. By C, its q holds at all stages below ω, so its branch is a section over those, which the first point excludes.

The reason is that (q ⇒ ‖W‖) does not give ‖q ⇒ W‖. The truncation has to be generated together with the operation, and Loc does that.

### 3.3 The answer under rule 14

- *Is it a fact about the maths?* In part. No list of accessible operations determines what infinitary generation gives. That is robust.
- *Is it a fact about one choice?* The step from there to "no finite list, hence a binder over derivations" is. "It cannot be derived from this list" is a reason to look at the list.
- *Does the nonstandard model matter?* Only for derivability. In the full classical model the worked list is enough, because there closure under powers and sums gives everything below an inaccessible.

## 4. How far one row goes

**Row Loc, over a category.** The same, for diagrams: K is a category in F, that is, its groupoids of n-simplices are in F, uniformly in n; A is in F, and S_a → T_a and X are K-indexed diagrams of groupoids in F. The output is the localisation of X among diagrams on K. This is again one first structure over fixed objects: X is a carrier over K with transport along arrows, and the sources Map_K(S_a, X) are nested last structures.

A **lifting signature** over a groupoid B in F is built in finitely many stages. Stage 0 is Alg₀ := Fun(B, Gpd). A stage adds, for a groupoid P in F and maps j_p : S_p → T_p of diagrams in F, a section of Map(T_p, X) → Map(S_p, X) for each p. *Examples:*
- *An operation* Map(S_p, X) → X_{b(p)}: T_p = S_p ⊔ y(b(p)), with y the representable diagram.
- *A law* u ≡ v on the same source: by Yoneda, u and v are two points of the free algebra on S_p at b(p). Let LS_p be this free algebra, and glue the two points in it to get T_p.
- *A higher cell* is the same with a sphere y(b) × S^{k−1} → LS_p filled by y(b).

> **Theorem 2.** Let F contain 1 and the walking arrow I, and be closed under pullbacks, functions, totals, pushouts and Loc over categories. Then F contains the first structure of every lifting signature with data in F, if its fixed objects are groupoids.

*Proof.* By induction on stages, Alg_n is the category of local objects in Fun(K_n, Gpd) for a family 𝒲_n, with K_n and 𝒲_n in F. For n = 0 take K₀ = B and 𝒲₀ empty. At a stage (P, j):
- *K_n* is the collage of K := K_{n−1} and P: the objects of both, with Hom(v_p, k) := T_p(k) and no arrows from K to P. It is the pushout of P ← N → K with N × I, where N → P × K is the total of T. Its homs are right because N_p → K is a left fibration, so that |N_p ×_K K/k| ≃ T_p(k). So K_n is in F.
- A diagram on K_n is a diagram X on K with groupoids Z_p and maps Z_p → Map(T_p, X).
- *𝒲_n* is 𝒲_{n−1}, extended by ∅ on P, together with the maps S_p → y(v_p). On K the diagram y(v_p) is T_p, and this map is j_p. A diagram is local for it iff Z_p → Map(T_p, X) → Map(S_p, X) is invertible, that is, iff Z_p gives a section of j_p*.

So the local objects are Alg_n. The free algebra LS_p of the next stage is a value of Loc at stage n, so the data of the next stage are in F. The first structure is Loc of the empty diagram on the last K_n, and its carriers are the fibres over B. ∎

**Which sources are allowed.** S(X) may be any Σ_{p : P} Map(S_p, X). This class contains the fixed objects and the carriers, and it is closed under totals and under limits indexed by objects of F: a product over a of sums is a sum over choice functions, and an equation between two values is a pushout of the S_p. So it contains every nested *last* source whose targets are of this kind and do not mention its own carrier. A nested *first* source μΔ′(X) can be made a further sort, by the usual exchange of nested and simultaneous initial algebras, also when later laws use recursion on it (§5, item 1).

*Why I is in the list (L-1).* Without it every row keeps groupoids, and K_n would not be in F. It also gives ∅, as the pullback of its two points. The worked list has it. *A fixed category A* counts through its groupoid |A|, which is in F by a localisation over the cone on A, if some groupoid that covers Core(A) is in F (L-3).

*Status.* The proof is about groupoid-valued diagrams in any model where these colimits and localisations behave as usual. It has not been written as a derivation in the kernel, which would use `directed-classifier.md` for diagrams and Yoneda.

*Literature.* Fiore, Pitts and Steenkamp ([arXiv:2101.02994](https://arxiv.org/abs/2101.02994)) have one indexed scheme for sets, QWI-types, with infinitary operations and equations. They derive it from quotients and inductive types when the universes satisfy WISC, a weak choice axiom. Lumsdaine and Shulman ([arXiv:1705.07088](https://arxiv.org/abs/1705.07088), §9) discuss an infinitary example that, by a result of Blass, ZF does not construct (given a large cardinal). This is the same phenomenon as P′: infinitary laws have to be a row of their own. I found no statement that one finite list generates everything that nested first and last signatures give.

## 5. What is left

> **Question (finite basis).** Is there a finite list of rows Λ such that every family closed under Λ and under runs is closed under every closed first or last structure with fixed objects in the family?

It is known for lifting signatures (§4). The cases:

1. **Laws that use recursion on a nested first structure: closed** by [LR] §3. One adds the recursor r : Y → Z as an operation, with the data that make it a morphism. I read the proof. It holds with two additions.
   - *Z may contain Y* (reversing a list, for example). Then r ∘ i : Y₀ → Z(X, Y) does not land in Z(X, Y₀), so step 2 there cannot restrict r. Take the recursor r₀ : Y₀ → Z(X, Y₀) instead. The map Z(i) is a morphism of the structures, by (nat). So Z(i) ∘ r₀ and r ∘ i are morphisms out of an initial structure and agree, and (1, i) is still a morphism. The laws restrict because they end in X, where the map is the identity.
   - *Recursion with parameters.* The structure on Z may depend on the variables s of the law. Then r has the source S(X, Y) × Y. Recursion with parameters is unique as well, so steps 1 to 3 go through, for groupoids.
2. **Last structures with their carrier under a first structure that is not a sum of mapping spaces,** such as streams whose steps are quotients, or a greatest predicate. For sums of mapping spaces these are M-types, which are limits over ℕ. In general one needs a bound on arities, which classically comes from choice. This is the likeliest place for a real obstruction. The smallest open instance is νP. μQ. φ(P, Q) for predicates. By [LR] §6 the alternation of least and greatest fixed points is a strict hierarchy in arithmetic, which suggests that no finite list is enough.
   - *What a counterexample needs.* A fixed point of predicates is a family of propositions, and "in F" is asked of each fibre. With classical logic every proposition is 0 or 1, so every predicate is in F. So this instance can fail only in a model with other truth values, as P′ does. The theorem in arithmetic counts sets of numbers that a formula defines, and has no direct counterpart here: the alternation has to be carried by the truth values.
3. **Carriers that are not groupoids.** Sources such as X ⊗ X are families of mapping spaces only cell by cell. One would present an object by its cubes and get it back as a colimit of them.

*What it decides.* Test (b) of §4.3 in the reading note: a form of the general rule without the binder over derivations. With a finite basis a universe is a finite signature on family carriers. Mere closure gains as well: its scheme over all signatures becomes a finite list of closure entries, with no claim that the family is least. The verdict on P-7 there has four other reasons, so a finite basis alone does not reverse it. If there is none, the binder is needed for a reason about the maths, and we would know which structures force it.

*A smaller remark.* The weakly compact cardinal is used only in the metatheory, for the tower lemma. Nothing in the design depends on removing it.

| Item | Owner |
|---|---|
| The finite basis question, cases 2 and 3 | **parked** (S139, P-8); written up in `conjectures/finite-basis-for-closure.md` |
| ~~A reading of §§3 and 4~~: done, `localisation-row-reading-2026-12-27.md` | — |
| H2(b) of Theorem R beyond the sketch | its owner in `theorem-r-proof.md` S.7 |
| What this changes in the choice of rule (P-7) | "Design a universe of ω-categories" |
