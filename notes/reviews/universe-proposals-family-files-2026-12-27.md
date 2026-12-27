# The proposals in the researchers' family files

*2026-12-27, S139. Thread "Verify the repaired inner interchange proof". One half of an inventory. It covers all 47 files `conjectures/outbox/directed-universe-family-*.md`, each read in full. The other half (the files without `family` in the name) is by "Design a universe of ω-categories". File names below leave out the prefix `directed-universe-family-`.*

*This is not a list of candidates. The proposals mostly hold up technically. The question here is what is unattractive about each one, which choice forced that, and what mathematics remains when the proposal is dropped. **✓** marks an argument I redid for this note. **R** marks one that has an earlier reading in `reviews/`. Everything else is their claim, read but not rechecked.*

## 0. What the range shows

1. **Five of the twelve proposals exist only to make the universe the *least* family closed under formation** (F3, F4, F5, F6, F8). No test on our list T1–T12 uses leastness (`directed-universe-answers-reading-2026-12-27.md` §4.3). Without that aim, chosen bounds, lists of tests, double negations, proof languages and rigid parameters all disappear.
2. **What cannot be dropped is one scheme and one operation:** closure under the kernel's own formation, and totals of small families over a small base. F2 proves that these two give everything.
3. **The ugliness of those two has three sources, and two of them are choices of ours** (§2): a carrier may lie over an object but not over "an object A", and an object variable varies along all maps, so nothing can name it. The third is theirs: the universe is declared as a family over a *groupoid of names*, and its directed structure comes later.

## 1. The proposals, in the order they were written

### F1. Family carriers with a finite list
`carriers`, `signatures`, `gluing`, `example`, `review-one`, `review-two`

- **Adds** a second kind of signature. The unknown is a family F → K with K a groupoid, and maps are cartesian squares. The data are productions, observations and successors. The rules are (gen), an outside comparison (last), and a test (first) that no smaller part is closed.
- **Ran into** the finite list. The answer for the worked list misses a first structure in a model of sheaves (`limit`, `sheaves` §8; **R**, `directed-universe-sheaf-model-check-2026-12-27.md`). One more operation, localization, gives that object. Whether some finite list suffices is open (P-8).
- **Unattractive:** a separate grammar with bound trees, two restriction laws for each operation and a size-detection test. The list of operations is picked by hand.
- **Forced by:** *ours:* §6 has no carrier over a varying object, so a new kind of carrier was invented. *Theirs:* they wanted a finite signature, so formation had to be listed operation by operation.
- **Survives:** ✓ *Uniqueness of names is a consequence of finality.* If every family with observations in F has a contractible space of cartesian maps to F, then F is univalent. Compare the two maps out of the family of pairs with an equivalence. Also the total of a family on a value as a single operation, stated with the classifier of a *given* family (`signatures` §2).

### F2. Closure split into two parts
`closure`

- **Adds** ordinary formation as a rule that later proofs may use, beside the one operation for totals. It gives up leastness of the whole answer.
- **Ran into** the loss of induction. The universe and its least part become two different families (§4).
- **Unattractive:** the authors say it themselves: "there is no saving in trusted assumptions from renaming E".
- **Forced by:** nothing. This is the bare content of the problem.
- **Survives:** ✓ **Literal mere closure is equivalent to two conditions** (§1): (E) a family whose generic fibre is an ordinary first or last structure on small objects is small, and (Σ) the total of a small family over a small base is small. This is the most useful theorem of my half, because it says what a formulation has to account for. Also dependent products from function objects, pullbacks and Σ (§2).

### F3. Collection
`rows`, `rows-proof`, `rows-review-one`, `rows-review-two`, `sheet`

- **Adds** for each value *a* one small family R_a that contains everything formed from *a*. The labels and the total of R_a are again values. Two universes must agree on R_a at a common *a*.
- **Ran into** the choice of R. "Least" now means least for the chosen R. With b′(m) = max(b(m), μ) in place of b the universe itself changes (`rows-review-two` §1).
- **Unattractive:** an arbitrary bound becomes part of the structure, and every pair of declarations needs an agreement rule.
- **Forced by:** *theirs:* induction over formation was to be one finite test.
- **Survives:** ✓ *Packing* (`rows` §3): finitely many small objects are the fibres of one small object over a finite set, so a signature on n small objects is a signature on one. With a seed, formation and Σ then give 0, 1, 2, ℕ and sums without separate clauses (`sheet` §2). Also the uniform size estimate (`rows-proof` §1), and a closed sequence whose total escapes when Σ is left out (`sheet` §4). So Σ is needed even for families given by a map of labels.

### F4. Induction with tests
`tests`, `tests-proof`, `tests-review-one`, `tests-review-two`, `common`

- **Adds** for each finite list L of families closed under formation, an induction principle in which a step a → b counts if every member of L that contains *a* contains *b*.
- **Ran into** the range of L. Only declared families can be tests. There is a model in which a smaller closed family has a name and is still not a legal test (`tests-review-two` §2).
- **Unattractive:** infinitely many induction principles for one object, and "is closed under formation" is a property of a declaration that no type expresses.
- **Forced by:** *theirs:* leastness. *Ours:* there is no way to assume "Z is closed under formation" in a context.
- **Survives:** the least closed family exists in the full model as an intersection, because all conditions are positive (`tests-proof` §1; ✓ for the pure universe). Leastness and induction are equivalent when *all* closed families may be tests (`tests` §4).

### F5. The negative assertion
`closed`, `dense`

- **Adds** ¬¬(the finite induction principle holds), guarded by a finite list of operations.
- **Ran into** its own weakness. It forces leastness in the classical full model, but there is a sheaf model where it holds and leastness fails (`dense`).
- **Unattractive:** a double negation as a rule, and a guard that singles out particular operations.
- **Forced by:** *theirs:* leastness from closed data only.
- **Survives:** *a finite criterion* (`closed` §3): in the full model, a univalent family closed under a dozen named operations contains exactly the objects below an inaccessible cardinal, under the presentation hypotheses stated there. So in that model a finite list is enough, and only other models can separate a finite list from full closure.

### F6. The image of a scheme of diagrams
`image`, `image-checking`, `image-proof`, `sections`, `splicing`

- **Adds** a family H(A) of all results of formation from A, whose eliminator takes one case for each derivation. There are three versions of a case: a program with a proof in primitive recursive arithmetic (`image-checking`), a section of a verified projection inside the kernel (`sections`), and proofs that only substitute derivations, which reduce to three closure rules (`splicing`).
- **Ran into** the cases. An infinite family of proofs is not a finite term. The finite versions do not determine H: add a constant L to every row and all three rules of `splicing` still hold (✓), but the universe grows.
- **Unattractive:** a proof checker inside the kernel, or a coding of the kernel's own derivations.
- **Forced by:** *theirs:* formation is treated as data that one can eliminate from.
- **Survives:** formation from A composes, and it is stable under substitution (`splicing` §§1, 3). As a warning: no rule that is only positive in H can determine H.

### F7. First and last for a judgment
`unified`, `interface`, `decision`, `composition`, `hom-total`

- **Adds** two extensions of §6. The base of a carrier may be a judgment, as in "X on objects", and an entry may range over a derivation of formation. The universe is "first X with X(A), closed under first and last formation, and one line for totals".
- **Ran into** the same gap in leastness as F6 (`unified` §8; ✓: put L in every answer). A premise must also be used only where it holds, which a naive check gets wrong (`interface` §2).
- **Unattractive:** the line "inherit first formation" binds over derivations. No other entry does, and no term implements it.
- **Forced by:** *ours:* formation is a scheme with one former for each signature, so "closed under formation" is not a finite list of operations.
- **Survives:** three forms of the line for totals.
  - ✓ Totals over a *groupoid* suffice: for T → G → P with G a groupoid, G small over P and T small over G give T small over P. A directed total is then a pullback of the classifier of its restriction to Core(B) (`composition` §2). The size check of that classifier (§1 there) is not rechecked.
  - ✓ For E → B cocartesian, Hom_E(e, e′) is the comma of v : Hom_B(b, c) → E_c, h ↦ h_! e, with the point e′ (`hom-total` §2). This formula is worth having in our own notes.
  - ✓ An arbitrary map with small fibres over a small directed base can have a large total: many parallel arrows over one arrow.
  - Relative images, reachability in a graph, and left and right adjoints to reindexing are all instances of the same rule (`unified` §7).

### F8. Rigid competitors
`parameters`, `spectrum`

- **Adds** a second context, for assumed algebras. They stay fixed under every substitution of the ordinary context.
- **Ran into** nothing new. It states honestly which models are meant, namely those where the competitor ranges over all algebras.
- **Unattractive:** two kinds of context with different substitution. The content lies in a convention about models, not in a rule.
- **Forced by:** *theirs:* leastness. *Ours:* (nat). See §2.2.
- **Survives:** ✓ *Codes for object variables are impossible:* a term c(W) : ⊤ → K for a variable W : ⋆ gives c(0) ≡ c(W) by (nat), so K cannot decode both. Assumed competitors are conservative over closed declarations (`parameters` §2). The closed comparisons allow a model to skip any chosen set of inaccessibles (`spectrum` §3).

### F9. First and last over context extensions
`contexts`, `extensions`, `localization`, `matching`

- **Adds** carriers over any telescope Δ, with changes of parameter by identification. The universe is the case Δ = (A : ⋆). Totals become the line: for a : E → B, from W(B) and W(a ↓ b) for b in B conclude W(E).
- **Ran into** size. A constructor without inputs for every object A has no first structure, because maps into two points can separate any A from the others (✓; `extensions` §5).
- **Unattractive:** Δ varies by identification, while the bases in §6 vary along all maps, so there are two notions of base. One must also bound "the part of Δ that is reached" before forming anything.
- **Forced by:** *ours:* objects can be variables but do not form an object. Any carrier over them needs its own notion of change.
- **Survives:**
  - ✓ **The comma line is exact:** if B is small, then E is small iff all a ↓ b are. For the converse, E is the pullback of C = E ×_B Arr(B) → Arr(B) along the identity arrows. It speaks of an arbitrary map a, with no fibration and no Core on the page. It is the best form of Σ in these files.
  - Univalence is the entry pr₁ ≡ pr₂ over the match, the same cell as in Im (✓; `localization` §4). So it needs no clause of its own.
  - Trees or paths graded by small objects reduce to ordinary signatures over the grades that occur (`localization` §1). Compare the Proposition in §4.3 of the answers reading.

### F10. One admissibility test
`admissibility`, `admissibility-examples`, `arity`

- **Adds** a single criterion for when a large signature has a first or last structure: its requests can be replaced by a small diagram without changing the answers or their comparisons.
- **Ran into** checkability. The criterion is about all structures in the full model, and the checker would accept only supplied certificates.
- **Unattractive:** a semantic condition in the place where §6 has a syntactic one.
- **Forced by:** *theirs:* one test for entries that carry data and entries that are properties.
- **Survives:** the explanation of why closure conditions are harmless and constructors are not. If answers are n-truncated, only the n-truncation of the requests matters (`arity` §2). For n = −1 there are as many requests as sets of grades, which is always small.

### F11. The place check
`places`, `places-proof`, `reduction`

- **Adds** a syntactic version of F10: bound the object fields of the result, and those of the parameters unless answers over the same boundary are identified.
- **Ran into** the need to form the image of all requests, which exists in the model and has no name in the kernel (`reduction`, opening).
- **Unattractive:** two bounds, an exception, a retained telescope, and separate clauses for cells and for last structures.
- **Forced by:** *ours* and *theirs* together: the wish for data-carrying entries over all objects, which no test on our list needs.
- **Survives:** the only fields that need a bound are those of type ⋆. Everything else over a small part is small (`places` §2).

### F12. The current proposal
`current`, `splitting`, `table`, `implementation`

- **Adds** the simplification of F9 and F11: one new kind of declaration, a univalent first family over (A : ⋆). Declarations that mix it with data are reduced to it in four steps.
- **Ran into** two repairs (**R**, `universe-split-and-table-reading-2026-12-27.md`). Step 3 also uses a rule for a *variable* family T that neither soundness argument covers (I-3, `universe-inputs-section4-check-2026-12-27.md`).
- **Unattractive:** the declaration of the universe still has five lines of three different kinds: a cell, closure under a scheme, and an operation. Comparisons are checked by "forwarding" clauses between tables.
- **Forced by:** everything in §2.
- **Survives:** a mixed first problem splits into its propositional part and an ordinary first structure over it, in the style of Bekić (`splitting` §5; **R**). With F9, the pure universe is a proposition-valued closure condition and nothing else.

## 2. Which choices are responsible

### 2.1 Formation is a scheme (ours)

§6 has one former for each signature. So "U is closed under formation" quantifies over signatures, and as a clause of a rule it looks like nothing else in the kernel. F1 avoids this with a finite list, F3–F6 by turning derivations into data, and F7–F12 by binding over derivations.

By packing (F3), and by taking the groupoid of all small inputs as the parameter, the condition for *one* signature is a single ordinary statement: the first or last structure of the signature, formed over that groupoid, is classified by a map to U. No derivations, occurrences or images are left in it. So the scheme is exactly as long as (form) itself, and the clause need not be an entry at all. **It can be read as a second conclusion of (form): if the objects over Γ in Δ are small, so is the first or last structure.** Then what is assumed about a universe is only that small objects have a classifier. This is a lead and not a result. Two things have to be checked: that (form) with parameters over a groupoid suffices for signatures whose boundaries use arbitrary terms (`universe-families-over-a-groupoid-reading-2026-12-27.md` proves this for visible terms), and what "small" means for a variable object (§2.2). A positive answer to P-8 would remove the scheme altogether.

### 2.2 Object variables vary along all maps (ours)

A variable A : ⋆ is natural in every map by (nat), and a term with a fixed target is constant (F8). So no operation can send A to its name, and "W(A)" cannot be a carrier over an object. This causes the restriction to closed declarations, hence tables, forwarding and rigid parameters. It also causes the second notion of base in F9.

The obvious repair would be that a name moves along h : A → B by the arrow of U that h gives, instead of staying fixed. ✓ It fails for terms of mixed variance: A ↦ the name of A\A gets no arrow in either direction. So the choice lies between closed names and a second kind of object variable that varies only by equivalences. All twelve proposals take one of the two.

### 2.3 A family over a groupoid of names (theirs)

The files declare F → K with K a groupoid and derive the directed U afterwards. That is why the entries mention Core(B), cocartesian maps, representation covers and images.

- *Images* are needed only while names may repeat. For a univalent family, "X occurs in F" is the same as a map to K with an identification, and that map is unique (✓). A formulation that is univalent from the start can state closure by operations.
- *Core(B) and cocartesian maps* are needed only because the codomain of a small family is K. With U itself, a small family over a small B is a functor E : B → U, and Σ is the operation (B, E) ↦ ∫E. The price is that the homs of U, which are function objects, enter the declaration. `directed-classifier.md` avoids that by deriving U from the family.

## 3. The mathematics to keep

| Result | Where | Status |
|---|---|---|
| Mere closure = formation at a point (E) + totals (Σ) | `closure` §1 | ✓ |
| Σ over groupoids gives Σ over directed bases | `composition` §§1, 2 | ✓ except the size check of the classifier |
| Σ in terms of a ↓ b, for an arbitrary map | `contexts` §2 | ✓ |
| Hom_E(e, e′) as a comma | `hom-total` §2 | ✓ |
| Packing: a signature on n small objects is one on a single small object | `rows` §3 | ✓ |
| Finality for cartesian maps implies univalence | `carriers` §3 | ✓ |
| Univalence is the cell of Im | `localization` §4 | ✓ |
| No codes for object variables | `parameters` §4 | ✓ |
| Closed comparisons never force leastness | `unified` §8, `spectrum` §3 | ✓ |
| Constructors for all objects have no first structure | `extensions` §5 | ✓ |
| A dozen operations force an inaccessible in the full model | `closed` §3 | read |
| The worked finite list misses a first structure in some model | `limit`, `sheaves` | **R** |
| Uniform size estimate for formation | `rows-proof` §1 | read |
| Splitting off the propositional part of a first problem | `splitting` §5 | **R** |

A formulation of our own can be tested against this table: it should give Σ for directed bases, it should not name object variables, and it should not claim leastness from closed comparisons.

## 4. Open items

- **I-3** (the rule for a variable family T in step 3 of `splitting`): **closed without work.** The step is used only for declarations that mix the universe with data. The pure universe omits it (`current` §3). Of our own results, only the remark on mixed declarations in §4.3 of the answers reading refers to the split, and its Proposition for graded families is proved directly over the core of the universe.
- **The lead of §2.1**, smallness as a second conclusion of (form): "Design a universe of ω-categories", as input to its formulation.
- **P-8**, whether a finite list suffices: "Check whether finitely many operations suffice".
