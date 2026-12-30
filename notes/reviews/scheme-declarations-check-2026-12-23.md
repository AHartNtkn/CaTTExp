# Check of `archive/scheme-declarations.md` §§3 and 5 (S35)

*2026-12-23, thread "Get the groupoid core by comprehension", independent reader. Argument level.*

## Verdict

- **§3 is correct.** Under (SCH) every block has its towers.
- **§5.1–5.2 are correct** for the cases they claim. §5.2's reading of a bad scheme as the empty family is sound for every rule listed, with the gap the note states itself (`ind` contexts and evidence inside terms).
- **(COH₁) as written does not block the collapse.** One more case has to be excluded, and with it (COH₁) holds (below). The fix is applied to spec §3.9, the kernel sheet and the note.

## 1. The break: parameter-free mark clauses

Spec §3.9 makes a *parameter-free mark clause* "s carries R" (s a term over the base, for example "p_{x,y} cart") count as a ∀-clause with an **empty** parameter list. (COH₁) and the spec's generic check exclude only ∀-clauses *with parameters*. The check then looks only at clause cells, and a mark clause has none, so the check never looks at s[t₀].

Take n ≥ 2, the base Dⁿ with t : u → v, u : x → y an (n−1)-cell, and

    P(t : u → v) := (u ; 1_y) Inv        (one parameter-free mark clause)

P satisfies (SCH), has no ∀-clause with parameters, and has no clause cell. So it passes the check. Then (S-coh₁) gives 1_u P by coh₁(u), and the clause gives (u ; 1_y) Inv. By conjugation with the unitor, u is `inv`. But u is a generic (n−1)-cell, so substitution makes every (n−1)-cell `inv`. At n = 2 every arrow is invertible, and the kernel collapses as in §5.3. Writing "u Inv" instead, if a bare variable counts as a constructed term, does the same.

The same hole is reached in the other three places the coordinator asked about:
- *Mutual and nested schemes.* P ∃ c^Q, with Q's base the type of c and Q having the mark clause "src(c) ; 1 Inv". At t₀, c is a coherence whose source is built from u, so the recursion "every scheme named passes" accepts Q and concludes the same `inv` mark on a generic cell.
- *Schemes inside a former.* A clause cell whose type contains a former cannot be chosen as a coherence-case coh, since coherence types are operation-free. So the check refuses it, and formers add no route. The wording should still say "named anywhere in its clauses, inside formers included", so that the recursion follows the same occurrences as (SCH).
- *Certified property schemes.* A property certificate concludes the comparison scheme ≈_P, not P, and the certificate's conclusion is restricted like (S-intro). So a certificate gives no P-evidence from nothing. The supplied q at a certified entry needs P-evidence at both ends. No route, with or without the fix.

## 2. The fix

> **(COH₁), corrected.** A scheme passes the generic check only if it has **no ∀-clause at all**: none with parameters and no parameter-free mark clause. Every scheme named anywhere in its clauses, inside formers included, must pass too.

This is the original restriction of `mark-schemes.md` §9.1, "∀-clauses are not covered". Parameter-free clauses count as ∀-clauses, so they were never covered. Nothing in the spec uses (S-coh₁) at a scheme with a mark clause. Fib's clauses are exempt anyway (spec §3.9, "(S-coh₁) does not apply" to Fib at 1_X), and the built-in schemes use their own rules. (S-intro) keeps its present condition: there the user supplies evidence for s R, so a parameter-free clause is sound. The Rocq check `coh1_ok` (`rocq/Schemes/Declarations.v`) should be changed to match, and the example above added as a refused test (owner: "Review the Rocq port").

## 3. With the fix, (COH₁) blocks the collapse

Every clause of a passing scheme is an ∃-clause, and so is every clause of every scheme it reaches through clause marks. The check builds coherence-case cells for all of these, recursively. That is exactly the setting of `mark-schemes.md` §9.1's theorem: a coinductive family of coherences over the disk, which exists in every model of CaTT's coherences. So coh₁(u) is sound, and conj extends it to every coherence-case κ. I tried three more ways to break it, and none works:
- an ∃-clause whose type cannot be a coherence type at t₀ (for example y → x over (x, y, u)): there is no coherence of that type, so the check fails;
- a cycle P ∃ c^Q, Q ∃ d^P with only ∃-clauses: the check is a greatest fixed point over ∃-clauses, and the coherences exist coinductively, which is the proven case;
- (S-∀) from another scheme Q with a ∀-clause concluding P: Q has a ∀-clause, so Q fails the check and has no intro except (S-intro) with user evidence, and that is sound.
