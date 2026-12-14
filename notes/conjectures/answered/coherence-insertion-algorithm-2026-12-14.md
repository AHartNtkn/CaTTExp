# Computing the kernel term behind a strict-associativity-and-unit conversion

*A self-contained problem. §1 fixes notation, and §2 lists what is proved; those results are not re-asked. Definitions are those of an earlier published problem statement, at the permanent link below. It is cited as [R4]:*
- *[R4] <https://github.com/AHartNtkn/CaTTExp/blob/fbe145d8de3e8c8aac4bcb1930e85940bad739f2/notes/conjectures/answered/semistrict-surface-conservativity-r4-2026-12-14.md>. Its §1 defines CaTT; the Gray variant CaTT_G; the kernels CaTT_E with directed interchange at every level; the variable form of the coherence side condition; words; the congruence ≈_{A,U} (clauses (i) and (ii)); and conservativity in the inhabitation form. Its §2 and Researcher Response 1 give the known results summarized below.*

**What we are asking for.** A proof assistant built on one of these kernels has no definitional equality. To offer strict associativity and units as a convenience, it lets the user write a term t : A where a type B with A ≈_{A,U} B is expected, and it must then **compute** a kernel term of type B. For CaTT and CaTT_G such a term always exists (§2). But the known proofs are model-theoretic and give no algorithm. For the directed kernels CaTT_E, such a term may not exist (§2), so the procedure must also decide existence. We ask for algorithms, or for proofs that none exist, **in every finite context and every degree**.

## 1. Setting

We use [R4] §1 throughout, in the variable form of the side condition.

A *conversion problem* over a finite context Γ consists of:
- a kernel derivation of Γ ⊢ t : A;
- a kernel type B over Γ;
- a certificate that A ≈_{A,U} B: a finite derivation from instances of clauses (i) and (ii), congruence, symmetry, transitivity and substitution.

A *solution* is a kernel term t′ with Γ ⊢ t′ : B. We do not require t′ ≈_{A,U} t: the elaboration form fails already on a point ([R4] §2, item 1).

## 2. What is known (not re-asked)

1. **Existence over CaTT and CaTT_G.** Every conversion problem over CaTT, or over CaTT_G, has a solution. That is, ≈_{A,U} is inhabitation-conservative in every finite context and degree. The proofs construct spans of raw trivial fibrations and use rigidification ([R4] §2, items 2 and 3). They do not exhibit t′ effectively.
2. **Non-existence over CaTT_E.** Over E = V and V + R (degree 5), and over V + left, V + both (degree 6), some conversion problems have no solution ([R4], Response 1). The obstruction is that an inner square with an invertible input need not be invertible.
3. **Local solutions.** Suppose every clause instance in the certificate, together with the head arguments it sits under, is a substitution instance of a pair of terms over one pasting context. Then a solution is obtained by inserting one coherence per step and whiskering (a routine argument that uses relative coherence on pasting contexts, which holds for all three kinds of kernel). In particular, every conversion problem over a pasting context Γ is solvable by this method.
4. **The one-head question is decidable.** "Is there a single coherence head of type u → u′ over Γ?" is decided by enumerating the finitely many generalizations of (u, u′) over pasting contexts and checking the side condition.

## 3. Questions

**Q1 (main).** For CaTT and for CaTT_G: give an algorithm that, on every conversion problem in every finite context and degree, outputs a solution. Bound its complexity in the size of the problem, or prove that no computable procedure exists. A uniform construction is wanted: for example, an effective version of the span-and-return argument, a normalization procedure for the transported term, or a reduction to finitely many local steps after a computable change of context.

**Q2.** For every admissible E (or for V and V + R), decide solvability of conversion problems over CaTT_E, uniformly in Γ and the degree. Give an explicit criterion if possible, for example in terms of where the certificate's instances sit relative to inner interchange. Alternatively, prove undecidability.

**Q3 (fallback, only if Q1 is out of reach).** Settle Q1 for the conversion problems whose certificate uses only instances of dimension 1, that is, associativity and units of 1-cells and the coherences between 1-cell words, in every finite context and degree.

## 4. What counts as a solution

An algorithm with a correctness proof, or a non-computability or undecidability proof, valid in every finite context and degree. For Q2, a proof for a class of kernels is acceptable if the class is stated. We do not want degree-by-degree results as the main answer.

## 5. Literature (searched 2026-12-14)

- Finster–Reutter–Rice–Vicary (arXiv 2007.08307) and Finster–Rice–Vicary (arXiv 2302.05303) give normalization for Catt_su and Catt_sua. Rice's thesis (arXiv 2502.17068) gives partial "rehydration", that is, the computation of a CaTT term from a strict one, over pasting contexts.
- None of these treats arbitrary contexts or directed interchange.
- No published algorithm for transport along strict associativity and units in arbitrary contexts was found.

# Researcher Response 1

## Computing kernel terms after associativity-and-unit conversion

**Resolution of `coherence-insertion-algorithm.md`.**  
**Date:** 2026-12-14.  
**Convention:** the variable coherence rule. The negative results also hold for the full-support rule.

## Results

| Question | Result | Scope |
|---|---|---|
| Q1, ordinary CaTT | Terminating raw-proof enumeration, with a total computable input-size bound. | Every finite context and degree, using the stipulated existence theorem. |
| Q1, CaTT_G | The same algorithm and bound. | Every finite context and degree, using the stipulated Gray existence theorem. |
| Q2, V and V+R | Recursively enumerable complete, hence undecidable. | Already degree five. |
| Q2, V+left and V+both | Recursively enumerable complete, hence undecidable. | Already degree six, by suspension. |
| Q3 | Positive, as a restriction of Q1. | Every finite context and degree. |

The Q2 answer covers the four specified kernels, satisfying the question's allowance for a stated class. It does not classify every additional admissible theory. The two switches are at global degree four, as specified in R4.

The Q1 bound is a total recursive function specified by a terminating computation; no elementary bound is established. It counts complete finite proof data, including A/U justifications for word-equality leaves. The search algorithm also works on the original promised input without inspecting or expanding its conversion certificate.

For Q2, the proof constructs a finite context extension satisfying

\[
\Gamma_{R,s,t}\vdash_{\mathrm{CaTT}_E} u:\Omega
\text{ for some raw }u
\quad\Longleftrightarrow\quad s\Longrightarrow_R^*t.
\]

The source term, source type, target type, and unit-conversion certificate are fixed across the reduction. A model of every raw coherence head proves the reverse implication. Noncommuting word labels retain the order of rewriting symbols.

## Dependencies and notation

The positive conservativity theorems in the attachment are premises. The raw syntax, selected generic witnesses, and directed presentations are those of the pinned [R4](https://github.com/AHartNtkn/CaTTExp/blob/fbe145d8de3e8c8aac4bcb1930e85940bad739f2/notes/conjectures/answered/semistrict-surface-conservativity-r4-2026-12-14.md).

Write `a ;_k b` for first `a`, then `b`, composed at cut `k`. A degree-n cell has immediate faces of degree n−1. Raw type comparisons are literal. Equality of model values, equality in a strict kernel, and surface conversion are distinct relations.

The appendix specifies the fixed raw seed and its eight-step mate. The evidence programs construct the actual syntax, the unchanged conversion certificate, and raw solutions for supplied positive rewriting paths.


## Part I. Q1 and Q3: effective selection

### 1. Exact logical claim

Fix either raw kernel `K = CaTT` or `K = CaTT_G`, with the variable coherence rule. Let a conversion problem be `x = (Γ, D, A, B, e)`, where `D` is a finite kernel derivation of `Γ ⊢ t : A`, `B` is a kernel type, and `e` certifies `A ≈_{A,U} B`.

The existence statement granted in the question implies an algorithm. The necessary extra premise is effective enumeration of finite kernel derivations; no effective construction of the model-theoretic spans is needed.

**Effective selection lemma.** Suppose `P` is a decidable set of finite input codes and `R(x,y)` is a decidable relation on finite codes. If every `x ∈ P` has some `y` with `R(x,y)`, then the following partial procedure halts on every promised input:

1. Enumerate all finite binary strings `y` in order of length, then lexicographically within each length.
2. Test `R(x,y)`.
3. Return the first accepted `y`.

The selection procedure does not need decidability of `P`; that hypothesis is used only for the uniform computable bound below. The procedure can be made total on all codes by rejecting inputs outside `P` first.

**Proof.** A witnessing finite code `y₀` has finite length. Only finitely many strings precede it. Each test halts. Therefore the search reaches `y₀`, unless an earlier witness has already been returned. Every returned code satisfies `R` by construction.

### 2. Applying the lemma to the two kernels

Use finite binary codes with de Bruijn variable indices. Fully written contexts, types, terms, substitutions, pasting-context derivations, and typing derivations all have such codes. There is no restriction on the dimension or size of a pasting context admitted by the enumeration.

Define `R_K(x,y)` to mean that `y` decodes as a valid finite raw derivation with conclusion `Γ ⊢ s : B`, where `Γ` and `B` are copied from `x`. The comparison with `Γ` and `B` is syntactic, with bound names already removed by the indexing convention.

The raw checker is total. It checks the context, type, variable, substitution, and coherence rules from the leaves upwards. It performs finite syntactic substitution and exact comparison of types. For a coherence rule, the side condition is tested on its specified pasting arity, not on an arbitrary ambient computad.

- For ordinary CaTT, the coherence side condition is the standard pasting-boundary/support test. Decidable type checking is also an explicit theorem: Thibaut Benjamin, *Formalization of dependent type theory: The example of CaTT*, arXiv:2111.14736v1, Theorem 37 (Theorem 38 in the published LIPIcs TYPES 2021 version).
- For the Gray variant, R4 §1.2 supplies the finite tensor construction on a pasting arity, and R4 §1.1 specifies the operation case by the total-cell boundaries and the coherence case by equality plus the variable condition. These tests are effective on the strict tables of the finite tensor through the degree being checked; identity extensions above its nonidentity degrees are represented explicitly by their dimensions. Terms are evaluated recursively in those finite tables. No arbitrary-computad word problem is being assumed decidable.

The algorithm is therefore exactly:

`searchKernel K Γ B = first raw derivation code whose checked conclusion is Γ ⊢ s : B`.

It returns the extracted term `s` together with its checked derivation. The already supplied derivation `D` and equality certificate `e` establish that this search terminates: conservativity gives the required raw inhabitant. The search itself need not inspect `t` or follow the conversion certificate.

This solves Q1 simultaneously in all finite contexts and all degrees. Q3 is its restriction to certificates of the stated dimension-one form. The algorithm does not claim the returned term is AU-equivalent to `t`; that extra requirement was expressly excluded.

### 3. A fully specified certificate encoding for complexity accounting

Fix a finite proof-carrying encoding of conversion problems. In each clause-(i) or clause-(ii) leaf, the code includes a finite derivation of the asserted word equality from the actual A/U axioms on the stated word signature. Every other proof node records its rule and immediate premises. All arities, types, substitutions, and required kernel derivations are written explicitly. Variable names are replaced by de Bruijn indices.

This convention does not change any mathematical instance or any equality axiom. Equality in the free algebra satisfying exactly A/U means membership in the congruence generated by those axioms. Such membership has a finite equational derivation. Thus every valid conversion problem has a finite code of the specified form. When a supplied certificate abbreviates a clause instance by displaying only its two words, enumerate finite equational derivations of those words until a proof is found. There are finitely many such leaves, and every search terminates on a valid supplied certificate.

The proof-carrying format has a total validator: each axiom instance is checked against its schema on the actual word signature, and each proof node is checked against its immediate premises. No decision procedure for unproved AU word equality is assumed. In particular, the argument does not silently replace mixed-dimensional raw whiskering heads by unavailable homogeneous-composition heads.

Let `n` be the bit length of the whole conversion problem in this fully specified encoding, including the kernel derivation and the finite A/U proofs at clause leaves. The bound below is in that precise input size. It is not asserted to be a bound in the length of an abbreviated display that omits those proofs.

The synthesis algorithm itself already works directly on every original valid input: it uses only the target `(Γ,B)` and does not inspect or expand the equality certificate. Expansion is relevant only when specifying the decidable set of finite input codes used to compute the uniform bound. If an implementation's native abbreviated certificate format has a proved total validator, the same finite-coverage construction applies directly to its native size instead.

### 4. A uniform recursive bound, computed by finite coverage

This section gives a specific terminating algorithm for a bound. It does not define the bound as “whatever time the solver takes”. It gives no elementary, primitive-recursive, or practically useful estimate.

For an integer `n ≥ 0`, define the finite decidable set

`P_K(n) = { x ∈ {0,1}^{≤n} | x is a valid conversion-problem code for K }`.

Let `T_K(n)` be the finite set of target judgments `(Γ,B)` extracted from these codes; duplicate targets are removed by syntactic comparison.

Compute `b_K(n)` by the following finite-coverage procedure:

1. Enumerate all binary strings of length at most `n`, validate them, and construct `T_K(n)`.
2. If this set is empty, return `0`.
3. Set the cutoff `m = 0` and the unresolved set equal to `T_K(n)`.
4. Check every binary string of length exactly `m` as a raw derivation code. For every valid derivation of a judgment `Γ ⊢ s : B`, remove `(Γ,B)` from the unresolved set if present.
5. If the unresolved set is empty, return `m`. Otherwise increase `m` by one and repeat step 4.

**Termination proof.** There are at most `2^{n+1}−1` input strings and hence finitely many target judgments. For every target in `T_K(n)`, at least one accepted conversion problem certifies its solvability. The granted conservativity theorem supplies a finite raw derivation of that target. Choose one for each of the finitely many targets. The maximum of their code lengths is finite. By that cutoff every target has been removed. Therefore `b_K` is a total computable function.

**Bounding property.** If `x` is a valid problem of size at most `n`, a raw derivation of its target appears among the codes of length at most `b_K(n)`.

Fix a deterministic checker implementation. Let `C_K(q)` be one plus the maximum number of checker steps on all binary strings of length at most `q`, also including input-certificate validation if the solver validates first. This is a total computable function: it is computed by executing a total checker on an explicitly finite set and taking the maximum. Choose `C_K` nondecreasing by this definition.

There are exactly `2^{m+1}−1` binary strings of length at most `m`. The shortlex solver on a valid input of size `n` therefore takes at most

`O( n + C_K(n) + 2^{b_K(n)+1} · ( C_K(b_K(n)) + n + b_K(n) ) )`

steps, using direct comparison of the conclusion with its target. Alternatively, absorb parsing, comparison, and validation into a nondecreasing total computable checker-cost function `Ĉ_K`, giving the simpler bound

`O( 2^{b_K(n)+1} · Ĉ_K(n + b_K(n) + 1) )`.

The input-size bound is uniform in degree: the dimension is part of the finite input code, and the bound enumerates every valid problem up to the stated code length.

The proof has two distinct uses of termination. Checking one proposed derivation terminates by the syntax and effective arity-side tests. The outer proof search terminates by the assumed existence theorem. A nonconstructive proof of that existence theorem is sufficient for the second argument.

### 5. Complete generic search and coverage program

The following Haskell program is a complete generic implementation of the two enumeration operations. Its arguments `checkProblem` and `checkProof` are total checker functions, not unimplemented branches of the algorithm. `checkProblem` returns a target code only for valid conversion problems; `checkProof` returns the target and extracted term code only for valid raw derivations. Both target codes use the same canonical de Bruijn encoding. The program does not implement a CaTT checker, and should not be described as one.

```haskell
module EffectiveSelection
  ( Bit(..), Bits, search, coverageBound ) where

data Bit = Zero | One deriving (Eq, Ord, Show)
type Bits = [Bit]

stringsOfLength :: Integer -> [Bits]
stringsOfLength n
  | n < 0     = []
  | n == 0    = [[]]
  | otherwise = [ b : bs | b <- [Zero, One]
                        , bs <- stringsOfLength (n - 1) ]

stringsUpTo :: Integer -> [Bits]
stringsUpTo n = concatMap stringsOfLength [0 .. n]

allStrings :: [Bits]
allStrings = concatMap stringsOfLength [0 ..]

search :: Eq target
       => (Bits -> Maybe (target, term))
       -> target
       -> (Bits, term)
search checkProof target = seek allStrings
  where
    seek (proof : rest) =
      case checkProof proof of
        Just (conclusion, term)
          | conclusion == target -> (proof, term)
        _                        -> seek rest
    seek [] = seek allStrings

coverageBound :: Eq target
              => (Bits -> Maybe target)
              -> (Bits -> Maybe (target, term))
              -> Integer
              -> Integer
coverageBound checkProblem checkProof n = cover 0 targets
  where
    targets = [ target | code <- stringsUpTo n
                       , Just target <- [checkProblem code] ]

    cover m [] = m
    cover m unresolved =
      let remaining = foldl removeSolved unresolved (stringsOfLength m)
      in if null remaining then m else cover (m + 1) remaining

    removeSolved unresolved proof =
      case checkProof proof of
        Nothing               -> unresolved
        Just (target, _)      -> filter (/= target) unresolved
```

The implementation deliberately retains duplicate targets; `filter` removes all equal targets at once. Thus duplicate removal is unnecessary for correctness. The initial empty-target case returns zero. Integer lengths avoid overflow in the mathematical enumeration. The unreachable empty branch of `seek` restarts enumeration rather than introducing a partial list operation.

### 6. Limits of the conclusion

The algorithm is an exhaustive synthesis procedure. It is not a local insertion algorithm, and it provides no useful closed-form estimate for `b_K`. It nevertheless satisfies the stated requirement of a uniform computable procedure returning a kernel term, with an explicitly computable input-size bound. Under the assumed conservativity and effective-checking facts, a proof that no computable procedure exists is impossible: it would contradict the effective selection lemma.

For a directed kernel with a decidable raw checker, exactly the same raw-proof search semidecides positive solvability. Without universal conservativity, finite coverage need not terminate. Therefore the recursive-bound argument for Q1 gives neither a decision procedure nor a computable bound for Q2.

### Source pointers

- The user-supplied `coherence-insertion-algorithm.md`, §2(1), supplies the universal existence premise.
- R4, §§1.1–1.2, supplies the raw grammar and the finite-arities strict-image/coherence tests: <https://github.com/AHartNtkn/CaTTExp/blob/fbe145d8de3e8c8aac4bcb1930e85940bad739f2/notes/conjectures/answered/semistrict-surface-conservativity-r4-2026-12-14.md>.
- Thibaut Benjamin, *Formalization of dependent type theory: The example of CaTT*, arXiv v1 Theorem 37; published version Theorem 38: <https://arxiv.org/abs/2111.14736>.
- Richard Steiner, *Omega-categories and chain complexes*, for the effective finite-basis construction used on pasting arities: <https://arxiv.org/abs/math/0403237>.


## Part II. Q2: the ordered-label reduction

The proof uses the exact fixed degree-five conversion problem in [R4, Researcher Response 1, §§2–3], with the chosen generic square witness used there. Write its base context as Γ₀ and its target type as Ω = (X ;₃ M) → 1_Q. Here P,Q are parallel degree-three terms, X:Q→P and M:P→Q have degree four, their composite X;₃M is an endomorphism of Q, and the source term t₀ : A₀ and certificate A₀ ≈_U Ω are fixed. The type Ω has no raw inhabitant in Γ₀. The construction below is stronger: after adding a computably specified finite list of declarations, Ω is inhabited exactly when a prescribed string-rewriting instance is positive.

### 1. A central-marker ordered monoid

Let R be a finite set of directed rules l → r on a finite alphabet Σ, where l and r are nonempty words. Let s,t ∈ Σ⁺. Reachability s →*_R t is recursively enumerable complete uniformly in (Σ,R,s,t). Section 7 below gives a direct reduction from Turing-machine halting using nonempty rule sides; this supplies the precise source problem used here.

Choose fresh letters L,Rₑ not in Σ. Put T = Σ ∪ {L,Rₑ} and

    M = T* × N,
    (u,k)(v,l) = (uv,k+l),
    1 = (ε,0),
    δ = (ε,1).

The element δ is central. Let ≼ be the least reflexive transitive relation on M closed under left and right multiplication and including:

    (l,0) ≼ (r,0)                    for each l → r in R;
    (ε,2) ≼ (L s Rₑ,0);
    (L t Rₑ,0) ≼ (ε,0).

Then

    δ² ≼ 1    iff    s →*_R t.                         (1)

Proof. The second coordinate can only decrease, and the only decreasing rule consumes exactly two units. Initially the word is empty. No rule of R applies to it, because every left side is nonempty; the final rule does not apply either. Thus the first step of any path to 1 is the unique seed step (ε,2) → (L s Rₑ,0). No further seed step is possible. Rules of R neither create nor delete the two fresh markers. Until the final rule is applied, the word therefore has precisely the form L u Rₑ with s →*_R u. The final rule can apply exactly when u=t, because it must match both unique markers. Once it produces ε, no rule applies. This proves the forward implication; the reverse implication uses the seed, the given R-path between the markers, and the final rule. Multiplicative contextual closure creates no additional cases: before the seed the word contexts must be empty; after it the second coordinate is zero.

The construction needs only a preordered monoid. The relation ≼ need not be decidable, and that is not an assumption of the semantic argument.

### 2. A slot-labelled strict algebra A(M,δ)

The algebra refines the integer-labelled strict algebra of [R4, Response 1, §1]. The purpose of replacing the integer label is to retain the order of letters used by a degree-four endomorphism. Noncommuting labels will occupy the same active position of a single non-endomorphic degree-three arrow; labels on independent positions satisfy the required positional exchanges.

#### 2.1. Degrees zero through three

There are objects 0,1,2 and exactly one degree-one arrow i→j when i≤j. Write J for the arrow 0→2. Every arrow other than J has only identity cells in degrees at least two.

A degree-two cell on J is a pair (p,w), where p∈N and w is a finite word over {0,1}. All such degree-two cells are endomorphisms of J. Its identity is (0,ε). Temporal degree-two composition is

    (p,w) ;₁ (q,v) = (p+q,wv).

A degree-three cell F:(p,w)→(p′,w′) exists exactly when the bit words have equal length and w_i≤w′_i for each position i. If it exists, it is unique. Define

    d(F)=p′−p,
    S(F)={i | w_i=0 and w′_i=1}.

Temporal degree-three composition uses transitivity of the pointwise order. If F and G are composable in that order, S(F) and S(G) are disjoint, and

    S(F ;₂ G)=S(F) ⊔ S(G),   d(F ;₂ G)=d(F)+d(G).     (2)

Fixed degree-two whiskering concatenates the pad's bit word on the appropriate side and adds the pad's p-coordinate to both endpoints. It translates active positions on left whiskering and leaves d unchanged. Thus a pair of spatial degree-three inputs F,G at cut one has two disjoint bit blocks, namely the block of F and the block of G. Their two Godement paths have equal endpoints, so they are the same degree-three arrow by uniqueness.

#### 2.2. Degree four

For each degree-three F, a degree-four cell is an endomorphism of F labelled by a function

    a : S(F) → M.

There are no degree-four arrows between distinct degree-three arrows. If S(F)=∅, there is exactly one degree-four cell, its identity. In general the identity has constant label 1.

Temporal degree-four composition is pointwise multiplication in M. Fixed whiskering at cut two extends a tuple by the constant label 1 on the disjoint active positions of the fixed adjacent degree-three arrow. The disjointness is (2). Fixed whiskering at cut one translates the position indices according to bit-word concatenation. At cut zero there is no proper spatial composition involving two cells of degree at least two: a nonidentity such cell already spans 0→2. Hence the only possible exterior degree-one whiskers of such a cell are identities.

These operations satisfy strict associativity, units, and fixed-action functoriality. For cut-two actions the statement is disjoint union of labelled positions; for cut-one actions it is concatenation and translation of indices; for temporal degree-four products it is associativity in M. The order of two factors assigned to one active position is retained.

#### 2.3. Degrees five and above

For two degree-four tuples a,b at the same degree-three F, there is a unique degree-five cell a→b exactly when a(i)≼b(i) for every i∈S(F). Thus each degree-five hom is thin. Compose by transitivity, and whisker using the monotonicity of multiplication in M or the position translations/disjoint extensions just described.

All cells of degree at least six are identities. Every pair of parallel degree-five cells is equal, so the identity interpretation of higher comparison constructors is well typed.

#### 2.4. Comparison values

Every outer comparison is interpreted by its required unit specialization. The only nonidentity comparison values through degree four are the inner positional squares on spatially composable degree-three arrows F,G. In the concatenated bit word of their common composite, set

    χ₁(F,G)(i) = 1                  if i lies in F's block;
    χ₁(F,G)(i) = δ^{|d(F)|}          if i lies in S(G) in G's block.   (3)

Formula (3) defines a degree-four endomorphism of the common degree-three arrow. It reduces to the R4 integer label |d(F)|·z(G) if all active positions are forgotten and the δ exponents are summed.

Every degree-five native comparison has equal degree-four faces. Interpret it by their identity degree-five cell. Here is the full check of the possible proper output-degree-five cases in the constructor table cited by R4:

| Family | Verification of equal degree-four faces |
|---|---|
| Positional square at cut two, on degree-four inputs a over F and b over G | F and G are temporally composable, so S(F) and S(G) are disjoint. Both routes put a on S(F) and b on S(G). |
| Left variation of χ₁(F,G), with a degree-four input over F | The varying input has labels in F's bit block; the nontrivial labels of (3) lie in G's block. The two operations affect disjoint positions. |
| Right variation of χ₁(F,G), with a degree-four input b over G | On each G-active position the two routes have labels δ^{|d(F)|}b(i) and b(i)δ^{|d(F)|}. They are equal because δ is central. |
| Shifted auxiliary join at cut one, on degree-four inputs over F,G | Each route uses the two input labels and one square value (3). The F-labels lie in a disjoint block. In G's block the square factor is central. Every position therefore has the same product on both routes. |
| Cut-zero unaries, mixed principals, and auxiliaries | A proper pair of nonidentity positive-dimensional inputs would require two adjacent copies of 0→2, which do not exist. The declared unit branches have equal faces by the preceding cases and identity/fixed-action laws. |

There are no further proper output-degree-five cases: the global output rank is k+1 plus the output hom rank. At cut two only the square can have output five; at cut one the two unaries and the shifted join have output five; all remaining cases lie at cut zero or are unit instances. This is exactly the degree enumeration in [R4, Response 1, §1.2], now checked without assuming arbitrary labels commute.

Every output-degree-six or higher constructor has parallel faces of dimension at least five. Such faces are equal by thinness (and then by the identity-only continuation). Thus all higher constructors have their identity interpretations, uniformly in degree. Every relation whose conclusion has degree at least five is satisfied because any two parallel degree-five values are equal, and every higher value is an identity. Where a guard specifically requires an identity, its required actual endpoint equality makes the unique available endomorphism that identity.

#### 2.5. All degree-four equations, guards, and the R switch

The equations through degree four are the same finite list used in [R4, Response 1, §1.1]. The outer equations and cut-zero join equation have their unit values. A fixed degree-two pad preserves d(F) and merely translates the active positions of G, so the three spatial balancing equations preserve (3).

The restricted left subdivision substitutes a literal outer crossing for G. Every outer crossing here is an identity degree-three cell; hence S(G)=∅, and both sides have the constant identity tuple. The analogous restricted right subdivision is included in the unrestricted right subdivision below.

For the R switch, write G=G₁ ;₂ G₂. Equation (2) partitions S(G) into the disjoint active sets of G₁ and G₂. The direct square and the two-square route therefore both put δ^{|d(F)|} at each G-active position, once, and 1 on every F-active position. Thus unrestricted right subdivision holds. Unrestricted left subdivision need not hold, because |d(F₁)+d(F₂)| can differ from |d(F₁)|+|d(F₂)|.

No further proper guard conclusion has degree four. The guarded mixed principal schema requires both relative input degrees at least two, and the shifted join at a positive cut first has output five; cut-zero unary/basic-whiskering/triple guards have the unit specializations already considered. Higher guard conclusions were settled by thinness above. This checks the guards on arbitrary assignments, not only on free pasting tables.

Therefore A(M,δ) is a strict algebra of V+R, hence also of V. This statement does not assume admissibility of any newly added theory. It uses the exact V,V+R constructor and equation table fixed in R4.

### 3. The raw algebra B(M,δ)

Retain the globular sets of A. Modify exactly the degree-two raw endo-coherence head

    c = coh_{x₀-f→x₁-g→x₂}(f;g → f;g)

when its three object arguments have values 0,1,2. Give it the value (1,ε), in place of its canonical value (0,ε). At all other assignments, and for all other degree-two heads, use the canonical A value. All degree-zero and degree-one heads are canonical.

This modification changes only p. It never changes a bit word.

For a degree-three raw head, take the unique degree-three arrow at its actual interpreted endpoints. It exists because the two bit words and their pointwise order are the same as for the canonical strict witness.

For a degree-four raw head h on a pasting arity P, evaluate its selected strict witness in A at the assigned tuple of generators of P. Take the resulting M-label function, and attach it to the actual degree-three boundary obtained by evaluating the raw endpoints in B. This is well typed: the endpoints are parallel and hence equal as degree-three arrows, and their active position set is unchanged by the modification of p. The generator assignment of a pasting arity is also an A assignment, since its generator boundaries are globular generator faces.

To interpret a degree-five head on P, use the same ordered-outer-list dichotomy as R4:

1. If no object of P is assigned 1, no subterm can activate the exceptional head. Object terms are variables. All values through degree four are canonical, and the selected strict witness supplies the required degree-five arrow.
2. If some object of P is assigned 1, no adjacent interval in its nondecreasing object list is assigned 0→2. Every generator of degree at least two belongs to one adjacent outer interval, so every such generator has an identity value. Every bit word is consequently ε, even after the exceptional head is used. All degree-three active position sets are empty. Every degree-four tuple is therefore the unique empty tuple. The two raw degree-four endpoints are equal, and their identity degree-five cell exists.

Define the head to be the unique degree-five arrow at these endpoints. All degree-six and higher raw heads are interpreted by identities, because their parallel faces are equal by thinness. Definitions depend only on the fixed head index and its interpreted input tuple, so recursive evaluation commutes with raw substitution.

This defines a model of the entire raw CaTT_V and raw CaTT_{V+R} theories, for either coherence rule. In particular the argument is not restricted to terms built from the native comparisons. It interprets arbitrary coherence heads of every degree.

### 4. Evaluation of the fixed conversion problem

Assign the two-edge line to 0→1→2. Let

    c=(1,ε),  r=(0,ε),
    θ₀=(0,0), θ₁=(0,1),

where 0 and 1 in the last line are one-bit words. The unique Z:θ₀→θ₁ has d(Z)=0 and S(Z)={0}. The raw ε:c→r and ε̄:r→c have d=-1,+1 and empty active position sets.

Every degree-three term P,Q in the R4 construction has one active position, and their interpreted degree-three arrows are equal. Formula (3) gives the singleton label δ for X=χ₁(ε,Z) and also for the square χ₁(ε̄,Z) used by the mate M. All other steps in M have the identity label, for exactly the same reason as R4: structural associators/unitors have identity strict witnesses, and the cancellation and fixed-whiskering heads use no active Z position. Hence

    [[X]] = δ,  [[M]] = δ,
    [[X;₃M]] = δ²,  [[1_Q]] = 1.                     (4)

This uses the selected generic elementary-square witness proved in R4; no arbitrary choice of coherence image is being introduced.

### 5. Computable extension of the context

For every a∈T add a degree-four variable A_a:Q→Q. For a nonempty word w=a₁…a_m define W(w) by a fixed binary parenthesization of A_{a₁};₃…;₃A_{a_m}; put W(ε)=1_Q. Add:

    ρ_{l,r} : W(l) → W(r)          for each l→r in R;
    S : (X;₃M) → W(L s Rₑ);
    H : W(L t Rₑ) → 1_Q.

These are degree-five variables. Their types are raw well-formed because all W(w) are degree-four endomorphisms of the same written raw degree-three term Q. Call the resulting finite context Γ_R,s,t.

Use the old fixed term t₀:A₀, weakened to this context, and the same fixed certificate A₀≈_UΩ. Thus this is a valid conversion problem for every rewriting input, without deciding that input. The conversion certificate never mentions the added variables.

If s→*_R t, each rewriting step in a word context is realized by whiskering the corresponding ρ at cut three and composing with raw temporal associators/unitors to achieve the chosen parenthesization. These structural cells are admitted on pasting strings and their ordinary one-step whiskering arities. They use no definitional equality and no extra conversion. Compose S, this finite list of raw rewrite cells, and H to obtain an inhabitant of Ω.

Conversely interpret Γ_R,s,t in B(M,δ). Assign A_a the singleton label (a,0). Composition gives W(w) the singleton label (w,0). Assign ρ_{l,r}, S, H to the unique degree-five arrows supplied by the defining inequalities of ≼. All declarations are therefore satisfied. If Ω has any raw inhabitant, soundness and (4) imply δ²≼1. By (1), s→*_R t.

We have proved the effective equivalence

    Γ_R,s,t ⊢raw u : Ω for some u
        iff s →*_R t.                                (5)

All target types have degree five, and all context declarations have degree at most five. The initial raw term, its type, the target type as an expression in Γ₀, and the conversion certificate are fixed across the reduction. Only the finite context extension varies.

Consequently conversion-problem solvability is undecidable for each of V and V+R. Raw derivations for these effective kernels are recursively enumerable by their fixed checkable presentation. The problem is therefore recursively enumerable and Σ₁⁰-complete, using the explicit halting reduction in §7. No total procedure can both return a raw solution on every positive input and report failure on every negative input.

### 6. Reference details

- Fixed counterexample, complete raw model argument, generic selected witness, and fixed unit certificate: [R4](https://github.com/AHartNtkn/CaTTExp/blob/fbe145d8de3e8c8aac4bcb1930e85940bad739f2/notes/conjectures/answered/semistrict-surface-conservativity-r4-2026-12-14.md), Researcher Response 1, §§1–3.
- Exact finite constructor schemas and guarded equations audited here: [all-degree table](https://github.com/AHartNtkn/CaTTExp/blob/68f0b55d40d496492a09b75e21b9638c67050e35/notes/conjectures/answered/directed-interchange-all-degree-presentation-2026-11-22.md), Researcher Response 1, §§1–2. The two optional switches are at global degree four.
- E. L. Post, *Recursive Unsolvability of a Problem of Thue*, Journal of Symbolic Logic 12(1), 1–11 (1947). [Publisher](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/recursive-unsolvability-of-a-problem-of-thue/98F1CFB0D1BDC1F354A017329248198F); [article scan](https://www.wolframscience.com/prizes/tm23/images/Post2.pdf). The original article allows null strings in the general formulation; for the precise nonempty-sided restriction one may either use its machine-configuration subsystem or state the separate elementary non-erasing Turing encoding below rather than relying only on the abstract.
- Michael Kaminski, [*On undecidability of the propositional logic of an associative binary modality*](https://link.springer.com/article/10.1007/s00153-024-00921-w), Archive for Mathematical Logic 63 (2024), 837–857, Definition 5, Theorem 7, and footnote 5, explicitly records the positive-system restriction. The direct simulation below establishes the hardness needed here without leaving that restriction implicit.

### 7. Explicit nonempty-sided Turing encoding

To avoid depending on the restriction in a literature citation, reduce deterministic one-tape halting to directed finite string reachability. Use an alphabet consisting of tape symbols (including blank B), state symbols, and two distinct endmarkers ‹,›. A configuration is ‹u q a v› with u,v tape words and a the scanned symbol. Keep at least one tape symbol, extending by B when moving across a written boundary. For a right transition (q,a)↦(q′,b,R), include q a c→b q′ c for every tape symbol c, and q a ›→b q′ B ›. For a left transition (q,a)↦(q′,b,L), include c q a→q′ c b for every tape symbol c, and ‹ q a→‹ q′ B b. For a stationary transition use q a→q′ b. All rule sides are nonempty. The unique state symbol ensures precisely the machine transition applies to a well-formed configuration.

For a halting state q_h with no outgoing machine transition, add cleanup rules c q_h→q_h and q_h c→q_h for every tape symbol c. The fixed target is ‹q_h›. Cleanup can happen only after q_h is present, and machine transitions cannot manufacture q_h except as their declared next state. Thus the initial configuration reaches ‹q_h› exactly when the machine halts. Both sides of every cleanup rule are nonempty. This proves the exact nonempty-sided directed reachability undecidability used in §1. If there are several halting states, first redirect each to a single q_h by a stationary transition.

The general machine simulation preserves a single state marker; the two edge-extension rules and the interior rules are disjoint because › and ‹ are not tape symbols. It is therefore also a direct many-one reduction from the halting problem, yielding Σ₁⁰-hardness without a separate symmetric-Thue theorem.


## Part III. Suspension, consequences, and verification

### 1. The two remaining named settings

Suspend the ordered-label strict algebra and its raw interpretation once, as in R4, Response 1, §4. There are two new objects `s,t`. The hom from `s` to `t` is the old algebra, with degrees increased by one; the diagonal homs have only identities and the backward hom is empty. The nonlinear square now has global degree five and lies at cut two. String labels have degree five, and preorder arrows have degree six.

Every global-degree-four inner square is an old outer degree-three square and is an identity. Both global-degree-four switch laws therefore hold. New cut-zero comparisons have a unit operand because there is only one proper outer interval. At the old outer cut, now positive, newly enabled guard conclusions through old degree four compare identity values. Guard conclusions at old degree five compare parallel arrows in a thin hom; higher conclusions compare identities. Thus the suspension is an algebra of all four named settings.

For the raw-head interpretation, a pasting arity assigned to `{s,t}` has at most one adjacent interval mapped to `s→t`. Every other interval contributes only identities. Desuspend that interval and apply the same `0,1,2` dichotomy from Part II. The exceptional head changes only the integer coordinate. If the middle label is absent, all values are canonical; if it is present, every bit word is empty. This interprets every raw degree-six head. Thinness interprets every higher head.

Suspend the fixed conversion problem, letters, productions, and two connecting declarations. The same equivalence with string reachability proves recursively enumerable completeness in degree six for `V+left` and `V+both`. This depends on the actual convention that the two switches are global-degree-four laws. It does not address a different theory imposing both splits at every cut and degree.

### 2. Consequences of undecidability

For each of the four kernels, checking finite raw derivations is effective from the fixed presentation. Positive solvability is semidecidable by proof enumeration. The reduction from halting proves hardness, so the positive instances form a Σ₁⁰-complete set.

No total computable function `g(n)` bounds the size of a solution derivation for every solvable valid input of size at most `n`. Such a function would decide solvability by checking all proofs through that bound. The same conclusion holds for raw term size using the total raw typechecker.

No procedure semidecides exactly the negative instances: dovetailing it with positive proof enumeration would decide solvability. Particular negative instances can still have finite countermodel proofs.

The conversion certificate alone cannot classify solvability. It is fixed throughout the reduction, including where its instances sit relative to inner interchange. Context extensions make some instances positive and others negative. No computable exact criterion using the whole input exists for the four stated kernels.

### 3. Q3

The dimension-one-certificate restriction is a subset of Q1. Run the same proof enumeration. The correctness, termination, and computable-bound arguments remain valid in every finite context and degree.

### 4. Executable evidence and its limits

The evidence archive runs with Python 3 and the standard library:

```bash
python3 -B reduction_check.py
python3 -B verify_slot_model.py
```

`reduction_check.py` implements the reduction for an arbitrary finite positive semi-Thue system as a Python value. It builds the fixed raw source witness, extends the dependent context, checks its declarations, and verifies the unchanged unit-conversion certificate. `compile_path` compiles a supplied finite list of rewriting instructions into a raw term using literal whiskering and rebracketing heads. It does not search for a rewriting path or claim to decide the undecidable problem.

The checked example with the rule `ab→ba` and trace `abba→baba→bbaa` produces raw solutions in both dimensions. The contexts have 15 and 17 declarations, respectively. Each compiled path uses four explicit rebracketing heads. The program also constructs the negative instance `ba→ab` for that rule; no rule applies to its starting word. Its raw non-inhabitation follows from the universal model proof.

`verify_slot_model.py` checks the coordinate formulas without replacing noncommuting labels by integer counts. Recorded results include:

| Check | Instances |
|---|---:|
| Label associativity | 3,375 |
| Left naturality | 77,841 |
| Right naturality | 77,841 |
| Six-history products | 467,046 |
| Positional squares | 1,971 |
| Right subdivision | 66,339 |
| Spatial balancing | 287,469 |
| Fixed-pad position maps | 11,718 |
| Exact finite rewriting/marker equivalence comparisons | 47,250 |

The last family uses 210 length-preserving systems over a two-letter alphabet. Its transition graphs are finite by the checked length and marker invariants; the program uses no search cutoff. There are 6,010 reachable and 41,240 unreachable queries in that finite family.

The raw syntax checker is the pinned R4 checker. It checks literal types and substitutions. Admission of the particular heads and universal interpretation of all heads are established by the mathematical arguments, not by the finite coordinate tests. No Agda/Lean verification of the entire theorem is claimed. The Q1 result is a proved generic synthesis algorithm, not a newly implemented complete CaTT_G checker.

### 5. Resolution status

Q1 is answered by an algorithm with correctness, termination, and a precisely encoded recursive size bound. Q2 is answered by an undecidability proof for the four named kernels, within the scope explicitly permitted by the problem. Q3 follows from Q1. A practical complexity estimate or an efficient insertion compiler would be stronger results; neither is needed for, or claimed by, the requested resolution.


## Appendix. The fixed raw conversion problem

This specifies the seed in Part II. Its head admission, support checks, and shortest-witness choice are R4, Response 1, §§3.0–3.2. The evidence program reconstructs these terms and checks their literal typings and unit-conversion certificate.

Let `Δ` be `x₀ -f→ x₁ -g→ x₂`, and put

\[
L=f;_0g,\quad r=1_L,\quad c=\operatorname{coh}_{\Delta}(L\to L),
\quad e=\operatorname{coh}_{\Delta}(c\to r),
\quad\bar e=\operatorname{coh}_{\Delta}(r\to c).
\]

The same pasting arity supplies

\[
\eta_c:e;_2\bar e\to1_c,
\qquad \eta_r:1_r\to\bar e;_2e.
\]

Use the eight-declaration context

\[
\Gamma_0=\Delta,
\theta_0:L\to L,\quad\theta_1:L\to L,
\quad Z:\theta_0\to\theta_1.
\]

Write `∘` for `;₂`, and define

\[
E_i=e\triangleright_1\theta_i,\quad
F_i=\bar e\triangleright_1\theta_i,\quad
B_0=c\triangleleft_1Z,\quad B_1=r\triangleleft_1Z,
\quad P=E_0\circ B_1,\quad Q=B_0\circ E_1.
\]

The inner square is a raw degree-four term `X=χ₁(e,Z):Q→P`. Use the fixed-whiskering comparison heads, in both directions,

\[
\phi:(u\triangleright_1\theta)\circ(v\triangleright_1\theta)
\to (u\circ v)\triangleright_1\theta,
\qquad
\iota:1_{x;_1\theta}\to1_x\triangleright_1\theta.
\]

Their strict values are identities and their projections use the whole pasted-string arity. A superscript minus denotes a separately admitted reverse head. Define

\[
\begin{aligned}
C_0&=\phi(e,\bar e,\theta_0);_3
       (\eta_c\triangleright_1\theta_0);_3\iota(c,\theta_0)^-
       :E_0\circ F_0\to1,\\
U_1&=\iota(r,\theta_1);_3
       (\eta_r\triangleright_1\theta_1);_3\phi(\bar e,e,\theta_1)^-
       :1\to F_1\circ E_1.
\end{aligned}
\]

Let `K=χ₁(ē,Z):B₁∘F₁→F₀∘B₀`. The mate `M:P→Q` composes these eight degree-four arrows:

| Step | Source | Target | Head |
|---:|---|---|---|
| 1 | P | P∘1 | Reverse right unitor |
| 2 | P∘1 | P∘(F₁∘E₁) | Whiskered U₁ |
| 3 | P∘(F₁∘E₁) | (P∘F₁)∘E₁ | Reverse associator |
| 4 | ((E₀∘B₁)∘F₁)∘E₁ | (E₀∘(B₁∘F₁))∘E₁ | Whiskered associator |
| 5 | (E₀∘(B₁∘F₁))∘E₁ | (E₀∘(F₀∘B₀))∘E₁ | Whiskered K |
| 6 | (E₀∘(F₀∘B₀))∘E₁ | ((E₀∘F₀)∘B₀)∘E₁ | Reverse associator |
| 7 | ((E₀∘F₀)∘B₀)∘E₁ | (1∘B₀)∘E₁ | Whiskered C₀ |
| 8 | (1∘B₀)∘E₁ | B₀∘E₁=Q | Whiskered left unitor |

All parentheses and seven intermediate type matches are literal. The requested degree-five type is

\[
\Omega=(X;_3M)\longrightarrow1_Q.
\]

Only `X;₃M` is a raw endomorphism of Q: raw X has type Q→P and raw M has type P→Q. Their model values are endomorphisms of one semantic degree-three arrow because P and Q have equal model values.

### A fixed source inhabitant and certificate

On the three-globe with top variable `z`, let `f` be its degree-one source, `D=1_f`, and `α=1_D`. Run the same mate construction with both moving inputs equal to α and stationary input z. Use the left unitor on α and its raw reverse for the cancellation and insertion data. This gives raw terms `P₀,Q₀,X₀,M₀`. Their strict values are

\[
\llbracket P_0\rrbracket=\llbracket Q_0\rrbracket=z,
\qquad \llbracket X_0\rrbracket=\llbracket M_0\rrbracket=1_z.
\]

The raw degree-five head

\[
k=\operatorname{coh}_{D^3}\bigl((X_0;_3M_0)\to1_{Q_0}\bigr)
\]

is admitted: its strict witness is an identity and its projected support is the whole globe. Substitute z↦Z, its immediate faces↦θ₀,θ₁, and their lower faces↦the written faces of L. Denote the substitution by σ and set `t₀=k[σ]`, `A₀=type(t₀)`.

The unit surface gives `c≈r` by clause (ii) on the reflexive word pair `(L,L)`. Head congruence then gives `e≈1_r≈ē`, and the same argument reduces their cancellers to the corresponding identity data. Vertical unit equations and congruence in the fixed eight-step construction give

\[
(P,Q,X,M)\approx_U(P_0[\sigma],Q_0[\sigma],X_0[\sigma],M_0[\sigma]).
\]

Consequently `A₀≈_UΩ`. The term t₀ is a raw inhabitant of A₀ before this conversion. The reduction retains t₀, A₀, Ω, and this finite certificate unchanged while appending declarations to Γ₀. No associativity conversion is needed in the certificate, even though the raw mate uses associator cells.

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: accepted, complete.**
- Q1 (CaTT and CaTT_G) has a terminating algorithm with a total recursive bound.
- Q2 is Σ₁-complete, hence undecidable, for V and V + R from degree 5, and for V + left and V + both from degree 6.
- Q3 follows from Q1.

- *Scripts.* The evidence zip is in `tools/researcher-checks/coherence-insertion-algorithm-evidence.zip`. I copied it to a separate run directory and ran `python3 -B reduction_check.py` and `python3 -B verify_slot_model.py` from there; both exit 0.
  - `reduction_check.py` builds the fixed raw conversion problem and its context extension for a sample semi-Thue system (ab → ba). It compiles the trace abba → baba → bbaa into raw solutions with the pinned R4 checker, and builds the unreachable instance ba → ab.
  - `verify_slot_model.py` checks the ordered-label model formulas: label associativity, naturality, squares and subdivision, with 47,250 exact finite rewriting/marker comparisons and no search cutoff.
- *Q1.* This is effective selection: enumerate finite derivations and check each. It is correct exactly because the existence theorem (conservativity of ≈_{A,U} over CaTT and CaTT_G) is a premise. The bound is total recursive but not elementary. So it is an algorithm in principle, not a practical insertion compiler. An efficient insertion procedure would be a stronger result, and the response does not claim one.
- *Q2, checked at argument level (Part II).*
  - The central-marker preordered monoid M = T* × ℕ satisfies δ² ≼ 1 iff s →*_R t. I checked the marker argument.
  - The slot-labelled strict algebra A(M, δ) keeps the order of labels on each active position, which is what the R4 integer-labelled algebra lost. I checked the degree-five face table (§2.4) and the R switch (§2.5): right subdivision holds because the δ-labels sit on G's active positions; left subdivision can fail because |d(F₁) + d(F₂)| ≠ |d(F₁)| + |d(F₂)|.
  - The raw algebra B changes only the p-coordinate of one degree-2 endo-coherence. This interprets every raw head.
  - Evaluating the fixed problem gives ⟦X ;₃ M⟧ = δ², so a raw inhabitant of Ω exists iff δ² ≼ 1 in M after the context extension.
  - Suspension moves the problem to degree 6 for V + left and V + both.
- *Consequence for the surface (S19).*
  - Over the directed kernels, a surface that admits conversions along ≈_{A,U} cannot have its kernel terms computed by any total procedure, and no computable size bound on them exists. This adds to r4's non-conservativity.
  - Over CaTT and CaTT_G (the Gray quotient), insertion is computable. In-house constructive insertion (S19's Proposition 5.2, Agda `insert-complete`) is the practical route.
  - The surface redesign already targets sub-congruences: the outbox prompt `surface-equality-uniform-kernel.md` asks which sub-congruences of ≈_{A,U} are conservative. Its answer needs a decidability or insertion clause on the same pattern. That is for the S19 owner.

No follow-up prompt is written here.
