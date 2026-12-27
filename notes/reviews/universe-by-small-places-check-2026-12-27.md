# Reading of `universe-by-small-places.md`, §§3–4 first, and comparison with the two open rules

*2026-12-27, ledger S139. Thread "Check kernel derivations and decidability", at the coordinator's request. Read in full: the note at its state on main of 23:24Z. Not read: the proofs it cites in `directed-universe-closure.md` ("The proposed sheet", "Canonicity for the revised rule").*

## Verdict

**The rule (small) holds as stated,** relative to the equivalence it cites from `directed-universe-closure.md`. All eight attacks of §4 fail for the reasons the note gives. I add four attacks of my own (§2), which also fail. **(small) is simpler than my two open rules** and should replace them. It is one rule, totals are a clause of "small", and P is needed: my reading of a term over a, b as a map C² → C was wrong. I correct my note accordingly. I suggest one change: state the second clause of "small" in old data, without the classifier U (S-1).

## 1. §3

**Proposition 1** is right as a reduction. The three statements are univalence of F, codes for presented fibres over a groupoid, and codes for totals. Each follows from (small) by the case named. The converse direction:
- recurse on the clauses of "small" to get points of K;
- use K ≃ Core(U) from (1);
- (2) gives a section, and (1) makes Code_P(T) → P monic.

That the closure rule is equivalent to (1)–(3) is cited, not reread here.

**Proposition 2** is right. It is the image comparison of `directed-universe-mere-closure.md`, which "Design a universe of ω-categories" has checked: Im_P R_F(t) ≃ R_D(t). The two-step diagram A → B → P matches the second clause.

## 2. Attacks beyond §4

1. **The rule forces the declared F to be univalent.** At P = K and T = F the premise holds by the first clause, so Inv(Code_K(F) → K). That is not a defect. It does mean (small) declares *a universe*, and not the closure of a given family such as Fin over ℕ, which mere closure allowed. Say so in §2. A model is the core of the small ω-categories with its decoding.
2. **Fixed places that could hide size.** These are an extension X.N along n : N → P with P large, a base of a carrier, a cotensor A\F, and Core(Y). The note lists "the two objects of an extension X.N", and that is needed: N ↓ X contains arrows of P. Bases, cotensor objects and Y are fixed places, so they are covered. A last signature with no fixed places, such as the terminal coalgebra of X ↦ X ⊗ X, is κ-small for an inaccessible κ, by the size lemma. *Fails.*
3. **Terms of Φ that use a variable W while no fixed place mentions it.** The third row of §4 answers this by (nat). I checked that the type is admitted. Over Δ = (W : ⋆), C := (u_W ≡ u_{W′}) is a type of cells between multimaps whose ends have small fixed types, which is allowed. So the terms agree along every W → W′, and the formed objects are identified. That is the same reason as I-2 of `universe-inputs-section4-check-2026-12-27.md`. *Fails.*
4. **P depending on a context variable,** such as P = Core(W) for a variable W. The code map Core(W) → K is unique, so it varies with W only as Core(W) does, and nothing is asserted along a directed map of W. *Fails.* This belongs in the soundness row for open contexts.

## 3. S-1: the second clause without U

"A small object B, a map c : B → U, and an identification of X with the total of c*El" puts the classifier U, a large derived construction (`directed-classifier.md`), into the statement of a rule. Theorem C gives an equivalent clause in old data:

> a small object B, a family q : A → B with Fib(q), the inverse of Code_{Core B}(q) → Core B, and an identification X ≡ A.

The map c is then the one that Theorem C gives. The rule then reads only K, F, Code and the sheet's own notions, and the classifier remains a construction. That keeps (small) on the same footing as (form). The note's attack "many parallel arrows" fails here because of Fib(q), as it fails there because of c.

## 4. Comparison with the two open rules

| | the two open rules | (small) |
|---|---|---|
| rules | two | one |
| totals | a second rule | a clause of "small" |
| P | none, which is **wrong** | in the statement, as needed |
| F | any, membership merely | univalent, codes unique |
| context | any | any (§6 there; the table's "closed" is the older reading) |

**P cannot be dropped.** A term over a, b : ⊤ → C is not a map C² → C, because the kernel has no rule that abstracts a point (`-matching.md` §7 explains why the abstraction test is not available). So T8 needs P. My note's second bullet under "What follows" is wrong, and I correct it in the same PR.

Given P, my two rules become (small) with a parameter and an extra rule. So (small) is the simpler of the two. The first row of the table, mere versus unique, is a choice of presentation by Proposition 2. Unique codes give the shorter canonicity route, as §3 says.

**Recommendation.** Take (small) with P, in any context, with S-1. Withdraw the two open rules.

## 5. Owners

- *Soundness of (small) in open contexts and in the reference model.* It is one proof. "Check whether finitely many operations suffice" is writing it, and this thread reads it. This replaces my taking the proof for the two open rules, which are withdrawn. My outline for the diagram models is I-2. It also gives the whole-diagram reading at a stage J: a point of R_F(X → ⊤) over J is an equivalence of J-diagrams Δ F_k ≃ X, so X inverts every arrow of J.
- *Canonicity.* It is now "Canonicity for the revised rule" of `directed-universe-closure.md` for (small), proposed for "Check canonicity of the closure rule".
- *S-1 and attack 1.* For the note's author.
