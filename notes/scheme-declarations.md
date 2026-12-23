# Which schemes may be declared

Status: in-house, 2026-12-22, by "Review the Rocq port". Argument level, except the parts marked Rocq. Not yet independently read. It follows S1 of `reviews/mark-schemes-9-5-prime-items-3-6-check-2026-12-22.md`. Ledger S35.

A user may declare a scheme P by ∃-clauses and ∀-clauses (spec §3.9). Without a condition, some declarations have no meaning, and one reading of (S-coh₁) is unsound. This note gives the two conditions.

## 1. The two conditions

Schemes are declared in blocks. The schemes of one block may refer to each other. A scheme written inline inside a clause is a member of the block. Everything outside the block was declared before it.

> **(SCH) Strict positivity.** A name of the block may occur
> 1. as the mark of an ∃-clause, or
> 2. as the scheme that a ∀-clause concludes.
>
> It occurs nowhere else: not in the parameters Π of a ∀-clause, neither as a mark nor inside a type; not in the type of an ∃-clause; not in the subject s of a ∀-clause. "Occurs" includes occurrences inside formers: in the marks of a FULL, in a marked variable of a bound context (BREP, μΔ, coh, ind), and in evidence.

> **(COH₁).** A scheme passes the generic check of (S-coh₁) only if it has no ∀-clause at all, neither one with parameters nor a parameter-free mark clause, and every scheme named anywhere in its clauses, inside formers included, passes too. *(Corrected 2026-12-23 by the independent reading, `reviews/scheme-declarations-check-2026-12-23.md`: the first version excluded only ∀-clauses with parameters, and P(t : u → v) := (u ; 1_y) Inv then passed and collapsed the kernel.)* For (S-intro) and certificate conclusions the restriction stays at ∀-clauses with parameters, since there the user supplies the evidence for a mark clause. The same restriction holds for (S-intro) and for the conclusion of a certificate.

Both are read off the declaration, so they are decidable.

*One extension of (SCH), sound but not needed today.* The type of a clause may use a projection πᵢ(c; hyp(c)) of an *earlier marked clause cell* c of the same scheme, although the projection's head names the scheme. Such a term reads the tower of c to a finite depth only (§3, last item).

## 2. What (SCH) excludes

The names of the block can hide in these places. Each one gives a declaration with no towers, or with none that the rules can use.

| Way | Example | Excluded because |
|---|---|---|
| directly in Π | P(t) := ∀ (y : u → v)^P, (c : y → t)^inv. t Inv | mark in Π |
| two schemes, each in the other's Π | P(t) := ∀ y^Q … ; Q(t) := ∀ y^P … | same block |
| one step away | P(t) := ∀ y^Q … ; Q(y) := ∃ c^P | Q is in P's block, since Q mentions P |
| inside a former in Π | Π := (z : ⊤ → Full(E; x. c(x) P)) | occurrence in a type |
| inside a former in an ∃-clause or in s | ∃ c : Full(E; x. c(x) P) → Z | occurrence in a clause type |
| in the bound context of μΔ | Δ with an entry marked P | occurrence. INIT also refuses user schemes as marks of Δ (spec §9.3, *Marks*) |
| in an opaque definition | o with an entry y^P in its context | not possible. A definition is checked before the block, so its context cannot name P. If definitions and blocks are ever allowed to refer to each other, the occurrence test has to read the interface of o |

*Double negation.* P may occur twice to the left, for example in the parameters of a scheme in P's own Π. This is excluded too. For proof-relevant schemes it has to be: X ≅ ((X → 2) → 2) has no solution in sets.

*(SCH) is not necessary.* If the conclusion of the bad clause holds anyway, towers exist. No syntactic condition can be exact here, for the reason of `mark-schemes.md` §8.

**The built-in schemes.**
- Inv marks only its ∃-clauses with Inv. Ps, Grpd_k and Trunc_n have parameters that carry no scheme of their own block.
- *`cocart` and `cart`* need one rearrangement, because (CF-wh) is the mark `dist-pres`, whose parameter is a `dist` family, and `dist` is read from the evidence of the hom map. Declare them in three steps, each satisfying (SCH):
  1. the block `cocart₀`, `cart₀`: all clauses except (CF-wh);
  2. `dist` and `dist-pres`, as schemes on a map with `cocart₀` or `cart₀` evidence. `dist` concludes `dist` in the hom fibration, which is positive;
  3. the block `wh`: at (p, e₀) it asks `dist-pres` of the whiskering map, and it asks `wh` of the hom map with its evidence from e₀.

  Then `cocart` is `cocart₀` with `wh`. This is the same data and the same marks as in spec §9.2.

## 3. (SCH) is enough

**Proposition.** Under (SCH), the towers of every block exist: the clause functor F has a final coalgebra, in the product reading (Theorem 9.5) and in the natural one (Theorem 9.5′).

*Proof.* By induction on the order of declaration. Suppose that every scheme declared before the block has its family of towers over the space of cells. By (SCH), the types of the clauses, the parameter contexts Π with their marks, and the subjects s mention earlier schemes only. So their interpretations are fixed. The members of the block enter through the evidence of ∃-marks, which are the values X_Q(c), and through ∀-conclusions, which are the sections of X_R(s[x, –]) over Π^≃.
- So F is built from reindexing, finite products, sums over fixed spaces and dependent products over fixed spaces. It is a polynomial functor on families over 𝒩 × Cell^≃.
- Reindexing and dependent products preserve limits, and sums over a fixed space preserve limits of towers. So F preserves the limit of 1 ← F(1) ← F²(1) ← …, and that limit is the final coalgebra.
- *Size.* Π may contain objects (z : v → w with w : ⋆). Then Π^≃ is a large space, and so are the towers. This does no harm, because towers are not objects of the model. FULL uses only whether evidence exists.
- *The extension.* If a clause type reads the evidence of an earlier clause cell to depth d, leave that clause out of Fⁿ(1) for n < d. The maps Fⁿ⁺¹(1) → Fⁿ(1) still exist, and the limit is the same argument from stage d on. ∎

The Agda and Rocq towers (`Schemes/Tower`) have this shape by their types.

## 4. Without (SCH) there are schemes with no towers

**[Rocq, `Schemes/Declarations.v`, `no_self_marking`; in a separate PR.]** Let P be the first example of §2. Suppose that a family X interprets it: X(t) holds iff every (y, X(y), c : y → t `inv`) gives Inv(t). Then *every* t is `inv`. Indeed, the instance (t, 1) shows X(t) ⇒ Inv(t) for every t. So for every t, any instance (y, p, c) gives Inv(y), and so Inv(t). This is the condition for X(t). So X(t), and Inv(t).

The proof uses only the equivalence, so it covers both readings. A model with one non-invertible arrow has no such X.

## 5. Does the kernel derive a contradiction from such a scheme?

No, with (COH₁). Yes, if (S-coh₁) is read literally as the spec has it now. That second case does not even need a self-marking scheme.

### 5.1 The Curry argument, tried in full

Write P for the scheme of §4. The argument has two halves.
- *First half: derivable.* From t P by e, the instance inst(e; t, 1_t) needs evidence of P at y := t, which is e, and an `inv` cell t → t, which is 1_t. So t P ⊢ t `inv`.
- *Second half: needs P as a conclusion.* From "t P implies t `inv`" one has to conclude t P. I tried each rule that can conclude a user scheme.

| Rule | Why it does not conclude P |
|---|---|
| (S-mark), (S-sub), (opq-mark) | only passes on a hypothesis |
| (S-intro) | refused: P has a ∀-clause with parameters |
| certificates | refused for the same reason (`mark-schemes.md` §9.2) |
| (S-proj), (S-∀) from another scheme Q | need evidence for Q. If Q marks a cell with P, then every way to build Q-evidence has to supply P there. If Q concludes P in a ∀-clause with parameters, Q has no introduction either |
| (S-coh₁) | refused by (COH₁) |
| (CYL-ind) at A := "the target carries P", so also (S-conj) | needs the base d, which is P-evidence at the start |
| (EQ-pt) | concludes `inv` only. The candidate J := Full(E; x. c(x) P) → E, for E the arrows of S, would need P at a generic point |
| FULL | P has only a ∀-clause into Inv, so it is certified as a property (`property-certificates.md`, (PC-∀)), and [P t] := Full(⊤; x. (x ; t) P), for t a cell between points ⊤ → Y, is a legal object (its body mentions the point, as FULL-form requires since ledger S93; the constant body of the first version, Full(⊤; t P), is refused and was not needed). The first half is a map [P t] → [Inv t], so [P t]\[Inv t] has a point. (FULL-uni) for a map ([P t]\[Inv t]) → [P t] asks for P-evidence again |
| (PROP) | concludes that P is a property. It gives no evidence |
| DESC₀, (LOC-fib), DESC^− | conclude `cocart` and `cart` only |

### 5.2 Why no other derivation exists

Read a scheme as *bad* if its block violates (SCH), or if one of its clauses, in any position other than a parameter, names a bad scheme. Interpret every bad scheme by the **empty** family, and every other scheme by its towers. Every rule is sound for this reading:
- (S-mark): a context with an entry marked by a bad scheme has no interpretations. (S-sub), (S-proj) and (S-∀): from empty evidence anything follows.
- *Conclusions.* Every block that violates (SCH) should have a member that cannot be concluded, and every other bad scheme should ask for one. This is where a second restriction is used: **read "block" as a strongly connected component of the reference graph.** The offending occurrence is of one of three kinds.
  - *In Π.* Then its owner P has a ∀-clause with parameters. By (COH₁) no rule concludes P. Any scheme of the component reaches P along references. If the references are marks of clauses, evidence for it contains evidence for P, by (S-intro), by a certificate or by coh₁, at a finite depth. So it cannot be concluded.
  - *In a clause type or in s, or a path to P that passes through such a place.* Here the argument does not apply as it stands. The occurrence is inside a FULL or a bound context, and those formers already refuse P: FULL asks for a certificate of P, and certificates come after the declaration; INIT refuses user schemes in Δ. What is left is a P-marked entry in the context of `ind`, and evidence inside a term. I have not gone through these, so for them the claim "no contradiction" is not proved.
- FULL at a bad scheme is the empty sub-object. (PROP) holds, since the empty family is a property. (CYL-ind) transports an empty family.

So for the Curry scheme, for the mutual one and for the one hidden one step away, the kernel with (COH₁) stays consistent, relative to the soundness of the other rules. What is lost is the meaning: a bad mark is never satisfied, and the towers of Theorem 9.5 do not exist. For the gluing (C5⁺) this reading is not available either, since a P-marked variable has neutral evidence that must be displayed. So (SCH) is needed as a rule, and not only as advice.

### 5.3 (S-coh₁) read literally is unsound

Spec §3.9 says that the check "asks that P's base be a disk, and that at the generic identity t₀ = 1_u … each **clause cell** can be chosen as a coherence-case coh, recursively for the schemes the clauses name". The kernel sheet says the same. A ∀-clause has no clause cell. So a scheme with only ∀-clauses passes with nothing to check. Take

    P(t : u → v) := ∀ (w : ⋆), (z : v → w). z Inv.

It satisfies (SCH). At the generic identity it gives P(1_v), by coh₁, or by its suspension at the lowest dimension where the check is made. The instance at (w, z) then says that z is `inv`. So every arrow (one level up: every 2-cell z : v ⇒ w between parallel arrows) is invertible, and the kernel collapses.

`mark-schemes.md` §9.1 does say "∀-clauses are not covered", and `Ps` is meant to use its own rules. So the proved theorem is right, and only the wording of the spec and the sheet lost the restriction. (COH₁) restores it.

## 6. The two prototypes

- **kcheck** has no scheme declarations and no user marks. `(t : u -> v)^P` gives "unknown mark 'P'", and a declaration gives "unknown item 'scheme'". So it refuses every scheme, good or bad.
- **Rocq kernel** has the mark `scheme n`, which is only a name. It comes from the context, and no rule gives instances, projections or introductions for it. There is no declaration to accept or refuse. So today neither prototype accepts a bad scheme, and neither has the check.
- **The check for later** is in `rocq/Schemes/Declarations.v` (separate PR): `block_ok` for (SCH), `coh1_ok` for (COH₁), with the examples of §2 and §5.3 as refused tests, and Inv-like, mutual and older-scheme declarations as accepted ones. It should be wired in when declarations arrive. Owner: "Settle the kernel mark judgment".

## 7. In the spec

PR 2423 put the condition on Π into spec §3.9, the kernel sheet and the setting of `mark-schemes.md` §9.5, with `cocart` read as a two-stage declaration. That reading is right. It is the rearrangement of §2 with steps 2 and 3 taken together. The PR of this note adds what was missing there: the other places where a name can occur (clause types, s, inside formers), and (COH₁).

## 8. Open

- §5.2 for occurrences in clause types and subjects. It matters only without (SCH), which is now in the spec.
- An independent reading of §§3 and 5: **done** (`reviews/scheme-declarations-check-2026-12-23.md`): §3 and §5.1–5.2 correct; (COH₁) corrected for parameter-free mark clauses. `coh1_ok` in Rocq to follow ("Review the Rocq port").
