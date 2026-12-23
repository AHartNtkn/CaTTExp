# Reading: `drafts/surface-normal-form-converse.md`

*2026-12-23, thread "Settle what the surface may identify" (owner of S66). The author asked for a reading of: §2, Lemma 2, Lemma 3(b), Lemma 4 on the k-source of a second factor, clause (i) with a variable on one side, the order of the cases, and the assumptions (G) and (V).*

## Verdict

**The theorem holds: ≈ between typed words of one sort implies equal normal forms.** Nothing in §2 is wrong. There are two gaps to repair before the Rocq proof, and four precisions.
- **C-1:** §5, clause (ii), third form. The argument as written does not apply to it. A one-line repair is given below.
- **C-2:** the setting says "the other rows are arbitrary", but (T_n) uses that every row's result is a type over its arity. That must be assumed, or (T_n) weakened. Both work.

## §2, evaluation: right

I checked each line.
- *Types.* The written base type q makes ⟦u → v⟧ a parallel pair, since every value at a sphere has that sphere as its boundary. This holds for σ_i|p, F(p) and c(…)|p alike. So ⟦D_i⟧γ_{<i} is always a sphere, and γ is well defined.
- *Formers.* `via` gets F(p). This is consistent: the words of either sort are `plain` in the Rocq sense, the first form (coh) over contexts that may have entries of type ≡. Only the general (coh′) with contractions is `via`. (coh-β) is a row and not a clause, so its value F(p) is never compared with anything.
- *The cases.* Shapes are decided by the list of dimensions. A disk's list never descends, and a glued list descends once, so cases 2 and 3 cannot both apply, as the note says. Each case reads only τ, γ and the raw (D, A). So (S_n)'s congruence case decides the cases alike on both sides.
- *The order.* Case 1 tests the generic environment, and it must come first:
  - For a word over glued disks, Lemma 3(b) shows that it never fires, so a composite of loops is not read as an identity.
  - 1_d and refl_d need it.
  - Clause (ii) needs it at the generic type, which matches condition 1.

  Testing case 1 in τ instead would make the composite of two loops whose values coincide an identity, and Lemma 5 would fail. §7.2 (c⁻¹ gets c's value when x = y) is harmless, because c⁻¹ is an atom and only invariance is used.

## Lemma 2 (substitution): right

- *x_i.* p = ∂σ′_i, and ∂σ′_i = ⟦G_i⟧σ′_{<i} because evaluation at a sphere returns that sphere as boundary. So ⟦s_i⟧σ p = σ′_i.
- *A coherence.* By induction on i, the environments of a[s] in σ and of a in σ′ agree. At entry i both use the sphere ⟦D_i⟧τ_{<i}, and a_i is at home there, so (a) applies.
- (b) holds because τ does not depend on p. (c) is the same induction, and N's clause about all τ′ does not mention the arguments.
- *Hypothesis.* The lemma uses only that the types of G mention earlier variables. It does not need G to be a context of T_≈.

## Lemma 3(b): right, and it needs one Rocq lemma

The argument needs two things from `NormalForm.v`:
1. a composite of non-identities is not an identity;
2. the leaves of a non-identity composite are exactly those of its factors, with multiplicity possibly increased by copied whiskers, and none removed or added.

Neither is named in the note. **P-1:** state and prove them as one lemma (leaf set of nf), since 3(b) is the only place where a generic composite is shown not to be an identity. With it, x ∗_k s(y) contains s(y) and not t(y), and the induction is right. In the base case a = b = k + 1 the ends are s(x) and t(y), which are distinct entries of D.

## Lemma 4, the k-source of a second factor: right, and the "detail" is not needed

join k d e does not record e's k-source. Lemma 4(a) nevertheless gets ⟦s_k e⟧ = ⟦t_k d⟧ from being at home:
- The term of e is an argument, at home at the sphere ⟦D_y⟧τ, whose k-source is the shared entry ⟦t_k d⟧.
- By Lemma 1 it is also at home at the value of its own type.
- e's term is a variable or a coherence, since the leaves of words are variables, so Lemma 1 applies. The two spheres are therefore equal.

This holds whatever k-source e's type writes. **P-2:** the paragraph "A detail for the laws" can be replaced by this one sentence. As it stands it reads as if the laws had to be checked case by case for where the second factor is recorded. They do not.

## Clause (i) with a variable on one side: right

Let c = x_i and let d be a coherence. d is a word over G at level n − 1, and σ′ = ⟦s⟧^G σ fits G. So d is at home in σ′ by (T_{n−1}), and this needs (G). Lemma 2 then gives that d[s] has in σ the environment that d has in σ′. Since d[s] is at home at p, p = ∂v. On the other side ⟦x_i[s]⟧σ p = ⟦s_i⟧σ(∂σ′_i) = σ′_i = v, because v = ⟦x_i⟧σ′(⟦G_i⟧σ′) = σ′_i by Lemma 5. That s_i may be any former does not matter. This is the one place where typing on both sides is used, as §7.3 says. The case where both sides are variables uses Lemma 5 at γ of G, which also needs (G).

## (G) and (V)

- **(G) is needed and faithful.** Clause (i) of `surface-faithfulness.md` §1 is about words over a context, so adding "G is a context of T_≈ at the level below" to `clause_word` and `clause_sorted` is a correct reading. **P-3:** check that `read_equal` still goes through. If it applies the clause at G := Γ, the theorem's hypothesis supplies (G). If it uses another context, for example one of atoms, that context must be shown to be a context too.
- **(V) holds, but the reason must be the following, not "§3–§5 show".** V_∞D is the free algebra on D for the coherence operations, with (A), (U), (D₀) and (ii) as equations. (ii) is conditional on u = v in V_∞. The §2 values with c(D, A, –) are an algebra for these operations, since c is a function of τ. It satisfies the equations:
  - (A), (U) and (D₀) by Lemma 3(c) at any fitting τ, since a composite operation evaluates to x ∗_k y, and by `nf_equal`;
  - (ii) by induction on the derivation of the condition. Once u = v holds in V_∞, their values agree at every fitting environment, in particular at γ, so case 1 fires.

  So an environment fitting D gives an algebra map from V_∞D, and that is (V). **P-4:** write this, about 6 lines, in place of the pointer.

## C-1: clause (ii), third form

The third form is |coh_{Δ, u ≡ v}[σ]| ≈ 1_{u[σ]}. Its left side is a coherence at the disk of |·|, with one argument. It is not a coherence at (Δ, l → r). So "t is a coherence term … at (D, l → r) or (D, l ≡ r)" does not cover it.

**Repair.** The argument coh_{Δ, u ≡ v}[σ] is at home, because t is. By the first-form argument its value is id_{l′}. The |·| disk's generic ends differ, so case 1 does not fire. Its last value id_{l′} has the boundary (l′, l′), which is ⟦x → y⟧ there. So case 2 gives id_{l′}, the value of the right side.

## C-2: the table

§0 says that the rows other than the coherence rule's are arbitrary. (T_n), for "Another former f[s] : R[s]", uses that R is a type over the arity E, which is a context. Two fixes:
1. *Assume it.* Every row has the premises "E is a context, and R is a type over E". The kernel satisfies this: (op) checks A_h over Γ_h, and the formers of §6 display their types.
2. *Weaken (T_n)* to: N_σ(t, ⟦A⟧σ) always, and H_σ(A) unless the head of t is another former. N holds for those formers anyway. In the conversion case, H is needed only when t is a variable, a coherence or `via`. Its type is then at home, and the target is a type.

The first is simpler, and it matches the kernel.

## Status

With C-1 and C-2 applied, the argument is complete, and I would mark it **read once**. Precisions P-1 to P-4 are for the author. The surface side (S66) needs no change. Together with `read_equal`, this decides ≈ between typed words over contexts whose variables have words as faces.
