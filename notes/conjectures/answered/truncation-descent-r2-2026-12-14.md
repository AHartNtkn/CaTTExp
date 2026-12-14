# Does finite descent imply descent along truncation units? (round 2)

## Setting and definitions

All categories are (∞,1)-categories. Fix an (∞,1)-category 𝒞 with finite limits and finite colimits.

- **Finite descent.** A colimit X = colim_{k∈K} D_k is *van Kampen* if the functor 𝒞/X → lim_{k∈K^op} 𝒞/D_k, given by pulling back along the legs, is an equivalence. 𝒞 has *finite descent* if every colimit over a finite (∞,1)-category K (finitely many nondegenerate simplices) is van Kampen.
- **Truncations.** For n ≥ −2, an object T is *n-truncated* if Map(W, T) is an n-truncated space for every W. A map is n-truncated if it is n-truncated as an object of the slice. 𝒞 has *n-truncations* if the full subcategory 𝒞_{≤n} is reflective, with unit u_n : Y → τ_{≤n}Y.
- **Truncation descent, TD(n).** For every object Y, base change along u_{n+1} : Y → τ_{≤n+1}Y restricts to an equivalence of ∞-categories

  (n-truncated maps over τ_{≤n+1}Y)  ≃  (n-truncated maps over Y).

  This means full faithfulness on mapping spaces together with essential surjectivity.
- **Natural numbers object.** An object ℕ with 0 : 1 → ℕ and s : ℕ → ℕ, initial among such data. An *internal sequence* is a map p : E → ℕ together with a map σ : E → E over s (so σ sends the fibre E_k to E_{k+1}). Its colimit is the coequalizer of id_E and σ (the telescope), which is a finite colimit. So internal sequential colimits are van Kampen whenever finite descent holds.

In an ∞-topos TD(n) holds for every n, because n-truncated maps are classified by an (n+1)-truncated object (Lurie, *Higher Topos Theory*, §6.1.6, §6.5.1; Rasekh, arXiv:1805.03805, Thm 3.60). Here 𝒞 is **not** assumed to have object classifiers, local cartesian closure, a subobject classifier, or infinite colimits of any kind.

## What is known

The following were proved in the previous round. The full proofs are in <https://github.com/AHartNtkn/CaTTExp/blob/a70e85dcf27744552733681d1efbe1758cad37a0/notes/conjectures/answered/truncation-descent-2026-12-14.md> (the problem statement, then Researcher Response 1; part and section numbers below refer to that response).

1. **TD(−2)** holds. Global m-truncation units are left orthogonal to m-truncated maps (Part I).
2. **Stable images from finite descent alone** (Part II). In every slice of a 𝒞 with finite limits and finite van Kampen colimits, there are pullback-stable image factorizations, given by a fixed finite construction: a subterminal reflection obtained as the support of a fixed finite acyclic complex. No truncation is needed for this. Consequently, under the hypotheses of Question 1, **pullback along u_0 is fully faithful on subobjects**. So the (−1)-case of TD reduces to essential surjectivity. Global 0-truncation also commutes with closed reflection along a global subterminal.
3. **The candidate descent and the gap.** For u : Y → T = τ_{≤0}Y and a mono U ↪ Y, the only possible descended subobject is V = im(U → T). The open assertion is that U → Y ×_T V is an equivalence. A sufficient condition is that the diagonal Y → Y ×_T Y has full image. Equivalently, it suffices that im(Δ_Y) → Y ×_T Y is an equivalence.
4. **Monic-point criterion** (Part V §1). Under the hypotheses of Question 1, TD(−1) is equivalent to: for every monomorphism p : 1 ↪ P, the square with p on top, η_P and τ_{≤0}p on the sides, and id_1 at the bottom left is cartesian. In particular, a 0-connected P (τ_{≤0}P ≃ 1) with a proper monic point would be a counterexample to TD(−1).
5. **Sufficient descent-type hypotheses** (Part I, Theorems 6.1 and 7.1). TD(n) holds for all n if 𝒞 also has effective universal geometric realizations of groupoid objects (the ∞-pretopos condition; the proof embeds 𝒞 into sheaves for the effective-epimorphism topology). It also holds if every external sequence X₀ → X₁ → ⋯ has a van Kampen colimit, because finite simplicial exhaustion then makes simplicial realizations van Kampen and groupoid objects effective. Neither condition is known to be necessary.
6. **Strategies that do not work** (Part IV). Each of these is a counterexample to the strategy only, not to TD:
   - Truncated presheaves carrying finite colimits to limits need not be truncation-local, even with a representable diagonal and a univalent relatively representable family.
   - Ordinary Ind-completion does not preserve finite descent.
   - Some 𝒞 satisfying the hypotheses has no finite-exact functor to a nondegenerate ∞-topos (a cofinite-filter product); that example satisfies TD.
   - The full finite arrow closure of identities and a zero arrow over an effective epimorphism is the whole arrow category.
7. TD(n) holds in the (∞,1)-category of eventually-connected sequences of maps of spaces. That category has finite limits, finite colimits, finite descent and truncations, but lacks some initial algebras.

## Questions

**Question 1 (main).** Let 𝒞 have finite limits, finite colimits, finite descent, and n-truncations for every n. Prove TD(n) for every n ≥ −2. Or give such a 𝒞 in which TD(n) fails for some n, together with the weakest descent-type hypothesis that restores it. Here "descent type" means a class of diagram shapes, and if needed a class of maps, whose colimits are required to be van Kampen. Prove that the hypothesis suffices, and that finite descent alone does not.

**Question 2 (main, the setting with a natural numbers object).** Same as Question 1, with the additional assumption that 𝒞 has a natural numbers object. Internal sequential colimits, as defined above, are then van Kampen automatically. Does TD(n) hold for every n? If the answer to Question 1 is negative, does a natural numbers object (or, more generally, initial algebras of polynomial endofunctors on slices) rule out the counterexample?

**Question 3 (fallback, only if Questions 1 and 2 resist).** Settle TD(−1) under the hypotheses of Question 1 or of Question 2. By item 4, this is the question whether every monic point of a 0-connected object is an equivalence, or more generally whether the monic-point square is cartesian.

# Researcher Response 1

## Truncation descent, round 2: proved consequences of the NNO assumption

## Status

**This report does not fully resolve Questions 1–3 of the attached follow-up.** It proves new consequences of the natural-numbers and polynomial-algebra assumptions, excludes an inference from internal telescopes to external sequential colimits, and proves full faithfulness in every degree when the required slice exponentials exist. It gives neither a proof nor a counterexample for the remaining essential-surjectivity assertions.

The input is `truncation-descent-r2.md`, headed “Does finite descent imply descent along truncation units? (round 2).” The accepted previous-round proofs are included in the accompanying archive as `truncation-descent-r3-research.md`. The present report uses those results only where explicitly identified.

### Answers presently established

| Question or assertion | Result |
|---|---|
| Question 1: all TD(n) from finite descent and global truncations | Unresolved. TD(−2) and full faithfulness of TD(−1) remain proved. |
| Question 2: all TD(n) after adding the stated NNO | Unresolved. The NNO has the additional consequences proved in Part I. |
| Initial algebras for all polynomial endofunctors on slices | They do not imply external sequential colimits. The examples in Part IV satisfy this stronger initial-algebra assumption and every TD(n). They are not counterexamples to TD. |
| Polynomial initiality interpreted with local cartesian closure | Full faithfulness of TD(n) is proved in every degree by Part III. Essential surjectivity remains unresolved. |
| Question 3: essential surjectivity of TD(−1), with or without the NNO | Unresolved. The exact missing assertion is stated after Part IV. |
| Are external sequential van Kampen colimits necessary for all TD(n)? | No. The filter example in Part IV satisfies every TD(n) but lacks even the colimit of its external sequence of finite terminal copowers. |

The last row strengthens the necessity status in item 5 of the follow-up. It does not establish a weakest sufficient descent hypothesis, and does not show that finite descent is insufficient.

## New theorems

1. **The stated, unparameterized NNO determines the circle's loop object.** Finite van Kampen descent and an initial algebra \((N,0,s)\) give a pointed equivalence
   \[
   \Omega S^1_{\mathcal C}\simeq N\amalg N.
   \]
   Both sides are intrinsically 0-truncated, and \(S^1_{\mathcal C}\) is intrinsically 1-truncated. This proof does not assume local cartesian closure, parameterized natural-number recursion, or a truncation reflector.

2. **Integer recursion is parameterized.** If \(Z=\Omega S^1_{\mathcal C}\), then \(A\times Z\), equipped with its shift, is the free automorphism algebra on \(A\). For every available \(\tau_{\le m}\), \(m\ge0\),
   \[
   \tau_{\le m}(A\times Z)\simeq\tau_{\le m}A\times Z,
   \qquad
   \tau_{\le m}(A\times N)\simeq\tau_{\le m}A\times N.
   \]

3. **Unary polynomial initiality supplies parameterized natural-number recursion.** If an initial \(A+(-)\)-algebra \(W_A\) exists for every \(A\), then
   \[
   W_A\simeq A\times N
   \]
   as algebras. Consequently \(B\times N\to B\) is an NNO in every slice, preserved by pullback. Only these unary polynomials are needed for this theorem.

4. **Slice exponentials give full faithfulness.** For \(-2\le k\le m\), pullback along \(Y\to\tau_{\le m}Y\) is fully faithful on \(k\)-truncated maps whenever the relevant exponentials exist in the slice over \(\tau_{\le m}Y\). Local cartesian closure suffices. This assertion requires neither colimits nor descent.

5. **Internal telescopes and external sequences remain distinct under stronger hypotheses.** The cofinite filter product of spaces has slice-stable NNOs and initial algebras for all polynomial endofunctors on all slices, but no external countable copower of its terminal object. It has an explicit internal sequence with every standard fiber initial and telescope terminal. It satisfies every TD(n).

6. **The NNO assumption is automatic in the ambient-subcategory search.** Every full replete subcategory of a genuine infinity-topos closed under ambient finite limits and finite colimits already has slice-stable NNOs. Thus adding the NNO assumption does not exclude any potential counterexample of that particular form. No such counterexample is asserted to exist.

## Conventions and proof organization

All limits, colimits, equalizers, mapping spaces, and algebra mapping spaces are homotopy-invariant. Initial algebras are homotopy initial. A finite truncation level is an external integer. “Standard numeral” means a specified finite iterate of zero under successor; it does not mean every global section of an NNO.

Part I proves the circle and integer-recursion results. Part II proves the unary-polynomial theorem. Part III proves full faithfulness under slice exponentials. Part IV proves the filter-model statements and the ambient-subcategory NNO proposition. Section and equation numbers within a part refer to that part.

---

## Part I. The NNO, the circle, and parameterized integer recursion

## Scope

Let \(\mathcal C\) be an \((\infty,1)\)-category with finite limits and finite colimits, and assume that every finite colimit is van Kampen. Suppose that \((N,0,s)\) is initial among triples

\[
X\in\mathcal C,\qquad x:1\longrightarrow X,\qquad t:X\longrightarrow X.
\]

Initiality is homotopy initiality: the space of maps of such triples from \((N,0,s)\) to any other triple is contractible. No parameterized recursion principle, local cartesian closure, or truncation reflector is assumed.

Write

\[
S^1_{\mathcal C}=\operatorname{coeq}(1\mathrel{\substack{\xrightarrow{\mathrm{id}}\\[-.5ex]\xrightarrow[\mathrm{id}]{} }}1)
\]

and let \(b:1\to S^1_{\mathcal C}\) be its canonical point.

**Theorem.** There is a pointed equivalence

\[
\Omega_b S^1_{\mathcal C}\simeq N\amalg N.
\]

Consequently, \(N\) and \(\Omega_b S^1_{\mathcal C}\) are intrinsically \(0\)-truncated, and \(S^1_{\mathcal C}\) is intrinsically \(1\)-truncated. Moreover, \(\Omega_b S^1_{\mathcal C}\times A\) is the free automorphism algebra on \(A\), for every \(A\in\mathcal C\). Thus integer recursion holds with arbitrary parameters.

The last assertion does not, by itself, establish natural-number recursion with arbitrary parameters. The theorem does not establish truncation descent.

## 1. The Lambek equivalence

The initial algebra lemma gives an equivalence

\[
[0,s]:1\amalg N\xrightarrow{\;\simeq\;}N.
\tag{1.1}
\]

For completeness, let \(F=1\amalg(-)\) and let \(a:FN\to N\) be the initial algebra structure. The algebra \((FN,Fa)\) receives a unique algebra map \(h:N\to FN\). The map \(a:(FN,Fa)\to(N,a)\) is an algebra map, so \(ah\simeq\mathrm{id}_N\) by initiality. The algebra-map equation for \(h\) then gives

\[
ha\simeq Fa\circ Fh=F(ah)\simeq\mathrm{id}_{FN}.
\]

Finite van Kampen coproducts are disjoint and stable under pullback. Therefore (1.1) implies that \(0\) and \(s\) are monomorphisms and that their pullback is initial.

## 2. A coequalizer calculation using only global initiality

For \(X\in\mathcal C\), put \(M_X=\operatorname{Map}_{\mathcal C}(1,X)\), and let

\[
Q_X=\operatorname{Eq}\bigl(
\operatorname{Map}_{\mathcal C}(N,X)
\mathrel{\substack{\xrightarrow{\mathrm{id}}\\[-.5ex]\xrightarrow[s^*]{} }}
\operatorname{Map}_{\mathcal C}(N,X)\bigr).
\]

Thus a point of \(Q_X\) consists of a map \(h:N\to X\) and a homotopy \(hs\simeq h\). Evaluation at \(0\) gives \(q_X:Q_X\to M_X\). Its homotopy fibre at \(x:1\to X\) is precisely

\[
\operatorname{Map}_{\operatorname{Alg}(1\amalg-)}
\bigl((N,0,s),(X,x,\mathrm{id}_X)\bigr).
\]

Indeed, an algebra map is a map \(h\), together with the two homotopies \(h0\simeq x\) and \(hs\simeq h\); the coproduct universal property identifies its mapping space with this fibre. Initiality makes every fibre contractible. Hence \(q_X\) is an equivalence, naturally in \(X\), and Yoneda gives

\[
\operatorname{coeq}(\mathrm{id}_N,s)\simeq1.
\tag{2.1}
\]

This calculation makes no use of recursion with a parameter object.

## 3. The two-sided successor

Put \(Z=N_+\amalg N_-\), with coprojections \(i_+,i_-:N\to Z\). Think of \(i_+(n)\) as \(n\) and \(i_-(n)\) as \(-n-1\); this notation only describes the following finite formulas.

Using (1.1), define \(\sigma:Z\to Z\) by

\[
\sigma i_+=i_+s,\qquad
\sigma i_-0=i_+0,\qquad
\sigma i_-s=i_-.
\tag{3.1}
\]

Define \(\rho:Z\to Z\) by

\[
\rho i_-=i_-s,\qquad
\rho i_+0=i_-0,\qquad
\rho i_+s=i_+.
\tag{3.2}
\]

The coproduct universal property and (1.1) verify \(\rho\sigma\simeq\mathrm{id}_Z\) and \(\sigma\rho\simeq\mathrm{id}_Z\). Thus \(\sigma\) is an equivalence. The chosen point

\[
\beta=i_+0:1\longrightarrow Z
\tag{3.3}
\]

is a monomorphism.

A cocone from \((Z\mathrel{\substack{\xrightarrow{\mathrm{id}}\\[-.5ex]\xrightarrow[\sigma]{} }}Z)\) to \(X\) consists of \(h_+,h_-:N\to X\) and homotopies

\[
h_+s\simeq h_+,\qquad h_-s\simeq h_-,\qquad h_+0\simeq h_-0.
\]

In the second displayed homotopy one may need to reverse the homotopy obtained directly from (3.1); reversal is an equivalence of the relevant path spaces. Consequently the entire cocone space, including all higher homotopies, is

\[
Q_X\times_{M_X}Q_X\simeq M_X,
\]

where both maps to \(M_X\) are evaluation at \(0\). Yoneda gives

\[
\operatorname{coeq}(\mathrm{id}_Z,\sigma)\simeq1.
\tag{3.4}
\]

## 4. Van Kampen descent identifies the loop object

The natural transformation

\[
\bigl(Z\mathrel{\substack{\xrightarrow{\mathrm{id}}\\[-.5ex]\xrightarrow[\sigma]{} }}Z\bigr)
\longrightarrow
\bigl(1\mathrel{\substack{\xrightarrow{\mathrm{id}}\\[-.5ex]\xrightarrow[\mathrm{id}]{} }}1\bigr)
\]

is cartesian: its two arrow squares are cartesian because \(\mathrm{id}_Z\) and \(\sigma\) are equivalences. The van Kampen property therefore gives a cartesian square

\[
\begin{array}{ccc}
Z&\longrightarrow&1\\
\downarrow&&\downarrow t\\
1&\xrightarrow{b}&S^1_{\mathcal C},
\end{array}
\tag{4.1}
\]

where (3.4) identifies the upper right term with \(1\). The cocone in (4.1), restricted along \(\beta\), supplies a path \(t\simeq b\). Use this path to identify the two right and bottom points. The resulting equivalence

\[
Z\xrightarrow{\;\simeq\;}1\times_{S^1_{\mathcal C}}1
\tag{4.2}
\]

sends \(\beta\) to the constant loop. This is a pointed equivalence.

## 5. Intrinsic truncation levels

Let \(G=\Omega_bS^1_{\mathcal C}\), with identity \(e:1\to G\). The loop object is a group object by the usual Čech-nerve construction, which uses finite limits in each degree. Under (4.2), \(e\) corresponds to the monomorphism \(\beta\).

The shear equivalence

\[
G\times G\xrightarrow{\;\simeq\;}G\times G,
\qquad (g,h)\longmapsto(g,g^{-1}h),
\]

carries \(\Delta_G\) to \(\mathrm{id}_G\times e\). Thus \(\Delta_G\) is a monomorphism and \(G\) is \(0\)-truncated. So is \(Z\). Since \(N\to Z\) is a coproduct monomorphism, \(N\) is \(0\)-truncated.

It remains to check the truncation level of the circle itself; checking only the loops at one point would require a locality argument. Van Kampen descent for its defining coequalizer identifies

\[
\mathcal C_{/S^1_{\mathcal C}}\simeq\operatorname{Aut}(\mathcal C),
\tag{5.1}
\]

where the right side has pairs \((X,\alpha)\) with \(\alpha:X\simeq X\). Under this equivalence, \(b^*\) is the functor forgetting \(\alpha\), and is therefore conservative.

Every base change of \(b\) also induces a conservative pullback functor. To see this, base change the defining circle coequalizer along any \(W\to S^1_{\mathcal C}\). Its two vertex terms both equal \(W\times_{S^1_{\mathcal C}}1\), its arrow maps are equivalences, and its colimit is \(W\). Universality and the van Kampen property give a slice equivalence with the corresponding descent data. Forgetting the descent data detects equivalences. Thus base change along the unique vertex leg detects equivalences.

It follows that pullback along \(b\times b:1\to S^1_{\mathcal C}\times S^1_{\mathcal C}\) is conservative: this map is a composite of two base changes of \(b\). A conservative finite-limit-preserving functor reflects all finite truncation levels, by the recursive diagonal characterization of truncation. The pullback of \(\Delta_{S^1_{\mathcal C}}\) along \(b\times b\) is \(G\to1\), which is \(0\)-truncated. Hence \(\Delta_{S^1_{\mathcal C}}\) is \(0\)-truncated and \(S^1_{\mathcal C}\) is \(1\)-truncated.

## 6. Parameterized integer recursion

Composition with \(b\) gives an adjunction

\[
b_!:\mathcal C\rightleftarrows\mathcal C_{/S^1_{\mathcal C}}:b^*.
\]

Under (5.1), its right adjoint is the forgetful functor \(\operatorname{Aut}(\mathcal C)\to\mathcal C\). The left adjoint sends \(A\) to the map \(A\to1\xrightarrow{b}S^1_{\mathcal C}\). Its underlying value is

\[
b^*b_!A\simeq A\times\Omega_bS^1_{\mathcal C}\simeq A\times Z,
\]

with automorphism \(\mathrm{id}_A\times\sigma\). One can see the automorphism directly by taking the product of the cartesian diagram in Section 4 with \(A\); products preserve these finite colimits by universality.

Therefore, for every automorphism \(t:X\simeq X\), restriction along \(\mathrm{id}_A\times\beta\) gives an equivalence

\[
\operatorname{Map}_{\operatorname{Aut}(\mathcal C)}
\bigl((A\times Z,\mathrm{id}_A\times\sigma),(X,t)\bigr)
\simeq\operatorname{Map}_{\mathcal C}(A,X).
\tag{6.1}
\]

Equation (6.1) is the parameterized integer-recursion principle, with its full space of coherence data. Its proof uses no exponentials.

## 7. Global truncation commutes with products by integers and natural numbers

Suppose, in addition, that \(\tau_{\le m}\) exists for some \(m\ge0\). Then the canonical comparisons are equivalences:

\[
\tau_{\le m}(Z\times A)\simeq Z\times\tau_{\le m}A,
\qquad
\tau_{\le m}(N\times A)\simeq N\times\tau_{\le m}A.
\tag{7.1}
\]

Here the first comparison is an equivalence of automorphism algebras, with successor on the \(Z\) factor.

To prove the first assertion, apply \(\tau_{\le m}\) pointwise to automorphism algebras. Pointwise adjunction gives a reflector

\[
\operatorname{Aut}(\mathcal C)\longrightarrow
\operatorname{Aut}(\mathcal C_{\le m}).
\]

Because \(Z\) is \(0\)-truncated and \(m\ge0\), the free automorphism algebra \(Z\times T\) is \(m\)-truncated whenever \(T\) is. Thus the free-algebra adjunction restricts to \(\mathcal C_{\le m}\). For every \((T,t)\in\operatorname{Aut}(\mathcal C_{\le m})\), the two adjunctions identify both mapping spaces from the two proposed free algebras with

\[
\operatorname{Map}_{\mathcal C}(A,T)
\simeq\operatorname{Map}_{\mathcal C}(\tau_{\le m}A,T).
\]

Yoneda in \(\operatorname{Aut}(\mathcal C_{\le m})\) proves the first comparison in (7.1), and its construction identifies the map before reflection with \(\mathrm{id}_Z\times\eta_A\).

For the second assertion, finite van Kampen coproducts of \(m\)-truncated values are again \(m\)-truncated for \(m\ge0\). Indeed, \(2=1\amalg1\) is \(0\)-truncated, and the map \(T_+\amalg T_-\to2\) is \(m\)-truncated by the van Kampen equivalence over the coproduct. Its composite with \(2\to1\) is therefore \(m\)-truncated. The reflector consequently carries a binary coproduct to the ambient binary coproduct of the reflections. Apply this to

\[
Z\times A=(N\times A)\amalg(N\times A).
\]

The first equivalence in (7.1) is natural over \(Z\), and hence over \(2\) via the two coproduct labels of \(Z\). Pullback along either point \(1\to2\) gives the second equivalence.

## 8. What has not been deduced

The argument has not shown that \((A\times N,\mathrm{id}_A\times0,\mathrm{id}_A\times s)\) is the initial \(A\amalg(-)\)-algebra. Equation (6.1) permits an invertible step map; natural-number recursion must permit an arbitrary step map. Nor does the argument construct the internal family of stages of an arbitrary externally specified sequence, iterated join, or cell-attachment construction.

This distinction is material to the truncation-descent problem. A van Kampen coequalizer computes the telescope of an internal family that has already been constructed. It does not supply that family.

## Relation to the literature

Sattler and Wärn, *Natural numbers from integers*, LICS 2024, derive natural numbers from integers in a type theory with dependent sums, identity types, extensional dependent products, and finite coproduct descent. Their paper also discusses the decomposition of integers using natural numbers. The argument above starts with a global natural numbers object and uses only finite limits and finite van Kampen colimits; in particular it does not invoke their dependent-product assumption. Their footnote 1 explains a gap in an earlier proposed proof that the loop object of the circle is \(0\)-truncated.

- [Published paper, DOI](https://doi.org/10.1145/3661814.3662129).
- [Author-hosted full text](https://research.chalmers.se/publication/542000/file/542000_Fulltext.pdf).

---

## Part II. Unary polynomial initiality forces parameterized natural-number recursion

### Theorem

Suppose \(\mathcal C\) has finite limits and finite van Kampen colimits. Suppose, for every \(A\in\mathcal C\), that the endofunctor

\[
F_A(X)=A\amalg X
\]

has an initial algebra \((W_A,z_A:A\to W_A,s_A:W_A\to W_A)\). Write \(N=W_1\). Then there is an equivalence of \(F_A\)-algebras

\[
W_A\simeq A\times N,
\tag{7.1}
\]

where the right side has zero \(\mathrm{id}_A\times0\) and successor \(\mathrm{id}_A\times s\). Consequently \(N\times B\to B\) is an NNO of \(\mathcal C_{/B}\) for every \(B\), and these NNOs are preserved by base change.

In particular the polynomial-initial-algebra strengthening in the question supplies parameterized NNOs: only the special polynomials \(A+-\) are needed for this conclusion.

### Proof

All mapping spaces and equalizers in this proof are homotopy mapping spaces and homotopy equalizers.

**Step 1: the successor coequalizer of an initial \(A+-\)-algebra is \(A\).**

For a test target \(X\), define

\[
Q_A(X)=\operatorname{Eq}\left(
\operatorname{Map}(W_A,X)
\mathrel{\substack{\xrightarrow{\mathrm{id}}\\[-2pt]\xrightarrow[\ -\circ s_A\ ]{}}}
\operatorname{Map}(W_A,X)
\right).
\]

Restriction along \(z_A\) defines \(Q_A(X)\to\operatorname{Map}(A,X)\). Its fiber at a map \(a:A\to X\) is the space of algebra maps from \(W_A\) to the algebra \((X,a,\mathrm{id}_X)\). This fiber is contractible by initiality. Therefore restriction is an equivalence, naturally in \(X\), and

\[
\operatorname{coeq}(\mathrm{id}_{W_A},s_A)\simeq A.
\tag{7.2}
\]

Taking \(A=1\) gives \(\operatorname{coeq}(\mathrm{id}_N,s)\simeq1\). Universality of finite colimits then gives

\[
\operatorname{coeq}(\mathrm{id}_{A\times N},\mathrm{id}_A\times s)\simeq A,
\tag{7.3}
\]

with the equivalence induced by the zero section \(A\to A\times N\).

**Step 2: form a two-sided shift.**

The initial-algebra fixed-point lemma gives

\[
[0,s]:1\amalg N\xrightarrow{\sim}N,
\qquad
[z_A,s_A]:A\amalg W_A\xrightarrow{\sim}W_A.
\tag{7.4}
\]

Set

\[
Z=N_-\amalg N_+.
\]

Define an automorphism \(S:Z\to Z\) by the following three restrictions, using \(N_-\simeq1\amalg N_-\):

- the zero point of \(N_-\) maps to the zero point of \(N_+\);
- on the successor summand of \(N_-\), apply the inverse of successor onto \(N_-\);
- on \(N_+\), apply successor.

This is an equivalence because, after the decompositions in (7.4), it identifies the source summands \(N_-\), \(1\), and \(N_+\) with the same three target summands in a different order.

Now put

\[
V=(A\times N)_-\amalg W_A.
\]

Define an automorphism \(T:V\to V\) by the analogous rules:

- the zero summand \(A\) in \((A\times N)_-\) maps along \(z_A\) into \(W_A\);
- the successor summand in \((A\times N)_-\) maps by predecessor onto \((A\times N)_-\);
- the summand \(W_A\) maps by \(s_A\).

The decompositions in (7.4) again prove that \(T\) is an equivalence.

There is a canonical algebra morphism

\[
h_A:W_A\longrightarrow N
\]

to the \(A+-\)-algebra whose zero is \(A\to1\xrightarrow0N\) and whose successor is \(s\). Projection on the negative summand and \(h_A\) on the positive summand define

\[
q:V\longrightarrow Z,
\qquad qT\simeq Sq.
\tag{7.5}
\]

**Step 3: compute the quotient of the two-sided shift.**

A cocone from \((V,\mathrm{id},T)\) to \(X\) consists of a map from each of its two summands, a homotopy making each map invariant under its successor, and a homotopy identifying their restrictions to the common zero parameter \(A\). This follows by restricting the homotopy \(f\simeq fT\) along the decomposition

\[
(A\times N)_-\simeq A\amalg(A\times N)_-.
\]

Consequently its space of cocones is the homotopy pullback

\[
\operatorname{Map}\bigl(\operatorname{coeq}(\mathrm{id}_{A\times N},\mathrm{id}_A\times s),X\bigr)
\mathop{\times}_{\operatorname{Map}(A,X)}
\operatorname{Map}\bigl(\operatorname{coeq}(\mathrm{id}_{W_A},s_A),X\bigr).
\tag{7.6}
\]

Both maps to \(\operatorname{Map}(A,X)\) are equivalences by (7.2)–(7.3). Hence

\[
\operatorname{coeq}(\mathrm{id}_V,T)\simeq A.
\tag{7.7}
\]

The case \(A=1\) has \(W_1=N\), so the same calculation gives

\[
\operatorname{coeq}(\mathrm{id}_Z,S)\simeq1.
\tag{7.8}
\]

**Step 4: apply van Kampen descent.**

Equation (7.5) is a natural transformation between the parallel-pair diagrams defining (7.7) and (7.8). Every naturality square is cartesian: for the identity arrows this is immediate, and for the other arrows it follows because \(S\) and \(T\) are equivalences.

The bottom coequalizer (7.8) is van Kampen. Its cartesian descent data therefore come by pullback from their colimit \(A\to1\). It follows that

\[
V\simeq A\times Z
\quad\text{over } Z.
\tag{7.9}
\]

Pull (7.9) back along the positive coprojection \(N_+\to Z\). Disjointness and universality of coproducts identify the left pullback with \(W_A\), and the right pullback with \(A\times N\). The construction preserves the zero section and successor, so this is (7.1) as an equivalence of algebras.

**Step 5: pass to slices.**

Fix \(B\). An algebra for \(1_B+-\) in \(\mathcal C_{/B}\) is equivalently an \(F_B\)-algebra \((X,z:B\to X,s_X)\) equipped with an algebra map

\[
p:(X,z,s_X)\longrightarrow(B,\mathrm{id}_B,\mathrm{id}_B).
\]

By (7.1), \(B\times N\) is initial as an \(F_B\)-algebra. Its space of algebra maps to \(X\), and its space of algebra maps to \(B\), are contractible. Taking the fiber of the induced map between these contractible spaces, at the projection \(B\times N\to B\), shows that its algebra mapping space in the slice is contractible. Thus \(B\times N\to B\) is initial for \(1_B+-\).

Finally, for \(B'\to B\), the pullback of \(B\times N\to B\), with zero and successor, is precisely \(B'\times N\to B'\). This proves stability. ∎

### Scope

This theorem supplies parameterized recursion into already existing targets. It does not manufacture a family \(E\to N\) whose fibers are specified by iterating an operation on the ambient category. In particular, it does not remove the internal-family issue of Wärn's Remark 2.2 and does not by itself prove TD.

---

## Part III. Full faithfulness under slice exponentials

## 1. Assumptions and statement

Let \(\mathcal C\) have finite limits. Fix finite integers \(-2\le k\le m\), suppose that global \(m\)-truncation exists, and write

\[
u:Y\longrightarrow T=\tau_{\le m}Y.
\]

Let \(\mathcal T_k(T)\subseteq\mathcal C_{/T}\) denote the full subcategory of \(k\)-truncated maps, and similarly for \(Y\).

**Theorem 1.** Suppose that, for all \(A,B\in\mathcal T_k(T)\), the exponential \(B^A\) exists in \(\mathcal C_{/T}\). Then

\[
u^*:\mathcal T_k(T)\longrightarrow\mathcal T_k(Y)
\]

is fully faithful.

In particular this holds when \(\mathcal C\) is locally cartesian closed. Taking \(k=n\) and \(m=n+1\) proves the full-faithfulness part of TD\((n)\). No finite colimits, van Kampen hypothesis, natural numbers object, or polynomial initial algebras are needed for this theorem.

## 2. Orthogonality of a global truncation unit

We first recall the relevant elementary consequence of the global reflection. If \(m\)-truncation exists, its unit

\[
\eta:X\longrightarrow\tau_{\le m}X
\]

is left orthogonal to every \(m\)-truncated map.

Here is the mapping-space proof. Given an \(m\)-truncated map \(p:E\to B\) and a square from \(\eta\) to \(p\), pull \(p\) back along the bottom map \(\tau_{\le m}X\to B\). This gives an \(m\)-truncated map \(E'\to\tau_{\le m}X\). Both its base and total value are \(m\)-truncated, because truncated maps of a fixed level are closed under composition. Global reflection identifies

\[
\operatorname{Map}(\tau_{\le m}X,E')\simeq\operatorname{Map}(X,E')
\]

and the analogous mapping spaces with target \(\tau_{\le m}X\). Taking the homotopy fibres over the specified maps to that base proves that the square has a contractible space of fillers.

This also gives orthogonality to \(k\)-truncated maps whenever \(k\le m\), because a \(k\)-truncated map is \(m\)-truncated.

## 3. Proof of full faithfulness

Fix \(a:A\to T\) and \(b:B\to T\) in \(\mathcal T_k(T)\), and let \(H=B^A\) be their exponential in \(\mathcal C_{/T}\). It is \(k\)-truncated in that slice. Indeed, for every \(W\to T\), the exponential adjunction identifies

\[
\operatorname{Map}_{/T}(W,H)
\simeq\operatorname{Map}_{/T}(W\times_T A,B),
\]

and the right side is a \(k\)-truncated space because \(B\to T\) is \(k\)-truncated.

Consequently \(H\to T\) is a \(k\)-truncated map, and hence an \(m\)-truncated map. Section spaces and the pullback universal property give

\[
\begin{aligned}
\operatorname{Map}_{/T}(A,B)
&\simeq\operatorname{Map}_{/T}(T,H),\\
\operatorname{Map}_{/Y}(Y\times_T A,Y\times_T B)
&\simeq\operatorname{Map}_{/T}(Y\times_T A,B)\\
&\simeq\operatorname{Map}_{/T}(Y,H).
\end{aligned}
\tag{3.1}
\]

The pullback functor on the left side corresponds under (3.1) to restriction of sections along \(u\) on the right side. Orthogonality of \(u\) to \(H\to T\), applied to the square whose bottom map is \(\mathrm{id}_T\), proves that

\[
\operatorname{Map}_{/T}(T,H)
\xrightarrow{\;\simeq\;}
\operatorname{Map}_{/T}(Y,H).
\]

This proves full faithfulness on the complete mapping spaces.

This proof does not require the existence of an exponential in \(\mathcal C_{/Y}\) or a separate Beck–Chevalley assertion: the middle equivalence in (3.1) follows directly from the defining universal property of a pullback.

## 4. Pullback stability of orthogonality under local cartesian closure

Assume now that \(\mathcal C\) is locally cartesian closed. For any finite \(m\ge-2\), the class of maps left orthogonal to all \(m\)-truncated maps is stable under arbitrary pullback.

Let \(f:X\to T\) belong to that class and let \(v:Z\to T\). To test \(v^*f:X\times_TZ\to Z\) against an \(m\)-truncated map, pull the latter map back along the bottom map of a proposed lifting square. It is then enough to compare sections of an \(m\)-truncated \(D\to Z\) over \(Z\) and \(X\times_TZ\).

The dependent product \(\Pi_vD\to T\) is \(m\)-truncated. This follows directly from its adjunction: for every \(W\to T\),

\[
\operatorname{Map}_{/T}(W,\Pi_vD)
\simeq\operatorname{Map}_{/Z}(W\times_TZ,D)
\]

is \(m\)-truncated. The same adjunction identifies the required restriction map with

\[
\operatorname{Map}_{/T}(T,\Pi_vD)
\longrightarrow\operatorname{Map}_{/T}(X,\Pi_vD),
\]

which is an equivalence by the assumed orthogonality of \(f\).

In particular, every pullback of a global \(m\)-truncation unit remains left orthogonal to all \(m\)-truncated maps. This is an orthogonality statement. It does not, by itself, construct a relative truncation factorization or prove the required statement about the diagonal of the unit.

## 5. Exact remaining condition for essential surjectivity

Continue to assume local cartesian closure. The usual adjunction restricts to

\[
u^*:\mathcal T_k(T)\rightleftarrows\mathcal T_k(Y):\Pi_u.
\tag{5.1}
\]

Pullback preserves truncated maps, and the mapping-space argument in Section 4 shows that \(\Pi_u\) does also. By Theorem 1, the left adjoint in (5.1) is fully faithful. Therefore its unit is an equivalence, and a given \(k\)-truncated \(E\to Y\) is in its essential image if and only if the counit

\[
Y\times_T\Pi_uE\longrightarrow E
\tag{5.2}
\]

is an equivalence in \(\mathcal C_{/Y}\).

Thus \(u^*\) is an equivalence on \(k\)-truncated maps if and only if (5.2) is an equivalence for every \(E\in\mathcal T_k(Y)\). In particular, with \(k=n\) and \(m=n+1\), this is the exact remaining assertion for TD\((n)\) under these additional assumptions. It is not a proof of that assertion.

For \(k=-1\), (5.2) says that every subobject of \(Y\) is the pullback of the subobject \(\forall_uE\subseteq T\) defined by universal quantification along \(u\). If pullback-stable images are also available, the earlier candidate \(\exists_uE=\operatorname{im}(E\to T)\) gives the same descended subobject whenever descent holds. No equality between these two candidates is being assumed here.

## 6. Scope of the polynomial-algebra strengthening

If the strengthened hypothesis about polynomial endofunctors explicitly includes local cartesian closure, Theorem 1 applies and settles the full-faithfulness part of TD in every degree. If it means only initial algebras of those polynomial functors that already exist, local cartesian closure cannot be inserted as an extra premise. The proof requires the stated slice exponentials, or another independently verified way to represent the mapping families used in Section 3.

---

## Part IV. The filter example and the internal-to-external obstruction

## Statement

Let \(\Phi\) be the cofinite filter on the external set \(\mathbb N\), and let

\[
\mathcal F=\prod_\Phi\mathcal S.
\]

The following assertions hold.

1. \(\mathcal F\) has finite limits, finite van Kampen colimits, and all global finite truncation reflectors. It satisfies every \(\mathrm{TD}(n)\).
2. The constant sequence \(\overline{\mathbb N}=(\mathbb N)_i\), with its usual zero and successor at every coordinate, is an initial \(1+(-)\)-algebra. The corresponding natural numbers objects exist in every slice and commute with pullback.
3. \(\mathcal F\) has no external countable coproduct of terminal objects. In particular, the natural numbers object is not the external countable coproduct of the terminal object.
4. There is an internal sequence over \(\overline{\mathbb N}\) whose fibre over every external standard numeral is initial, but whose internal telescope is terminal.
5. The full category \(\mathcal F\) has initial algebras for polynomial endofunctors in every slice. This stronger existence property still does not give the external colimit in item 3 or invalidate the internal sequence in item 4.

Thus an initial natural numbers algebra, even a pullback-stable natural numbers object, does not identify internal sequential colimits with external sequential colimits. These assertions do **not** give a counterexample to truncation descent: item 1 states the opposite. They exclude the proposed inference from the extra assumption in Question 2 to the external sequential-descent hypothesis proved sufficient in the preceding round.

## 1. The filter product and algebra mapping spaces

An object of \(\mathcal F\) is represented by a sequence \((X_i)_{i\in\mathbb N}\). Its mapping spaces are

\[
\operatorname{Map}_{\mathcal F}(X,Y)
\simeq
\operatorname*{colim}_{r\in\mathbb N}
\prod_{i\ge r}\operatorname{Map}_{\mathcal S}(X_i,Y_i).
\tag{1.1}
\]

Finite diagrams and their specified homotopies can be represented on a common tail. Finite limits and finite colimits are computed there coordinatewise. A represented arrow is an equivalence if and only if its coordinates are equivalences on a tail. These facts are proved in Rasekh, *Filter Quotients and Non-Presentable (infinity,1)-Toposes*, Theorem 2.26, Corollaries 3.5 and 3.7, and Example 3.11:

<https://arxiv.org/pdf/2001.10088v2>.

They imply finite van Kampen descent by applying descent in spaces at every coordinate and then using the filtered-colimit/finite-limit commutation. The diagonal criterion for truncatedness implies that an arrow is \(n\)-truncated precisely when its coordinates are \(n\)-truncated on a tail. Hence global truncations and the usual truncation-descent equivalences are computed coordinatewise, for each fixed external finite \(n\).

We will use the following finite description of algebra mapping spaces. If \(P\) is an endofunctor and \(\alpha:PA\to A\), \(\beta:PB\to B\) are two Lambek algebras, then

\[
\operatorname{Map}_{\operatorname{Alg}_P}(A,B)
\simeq
\operatorname{Eq}\left(
\operatorname{Map}(A,B)
\mathrel{\substack{\longrightarrow\\[-3pt]\longrightarrow}}
\operatorname{Map}(PA,B)
\right),
\tag{1.2}
\]

where the arrows send \(f\) to \(f\alpha\) and \(\beta P(f)\). The equalizer is a homotopy equalizer. In particular, it records the specified homotopy in an algebra map; it is not an equalizer of homotopy classes.

This follows from the pullback definition of the infinity-category of Lambek algebras. See Gepner–Haugseng–Kock, *Infinity-Operads as Analytic Monads*, Definition 4.1.1:

<https://arxiv.org/pdf/1712.06469v3>.

If \(P\) is represented coordinatewise by \(P_i\), formula (1.2), together with (1.1), gives

\[
\operatorname{Map}_{\operatorname{Alg}_P(\mathcal F)}(A,B)
\simeq
\operatorname*{colim}_{r}
\prod_{i\ge r}
\operatorname{Map}_{\operatorname{Alg}_{P_i}(\mathcal S)}(A_i,B_i).
\tag{1.3}
\]

Products preserve limits, and filtered colimits of spaces commute with finite limits; these are exactly the commutations used in (1.3).

## 2. The natural numbers object is genuinely initial

Take \(P(X)=1\amalg X\), and give \(\overline{\mathbb N}\) its coordinatewise standard algebra structure. Any \(P\)-algebra in \(\mathcal F\) can be represented on a tail by actual algebras

\[
1\amalg A_i\longrightarrow A_i
\]

in spaces. Each ordinary discrete natural numbers space is an initial algebra for this endofunctor. Formula (1.3) therefore gives

\[
\operatorname{Map}_{\operatorname{Alg}_{1+(-)}(\mathcal F)}
(\overline{\mathbb N},A)
\simeq
\operatorname*{colim}_{r}\prod_{i\ge r}1
\simeq1.
\]

This proves the homotopy-initial universal property required in the attachment. It does not merely prove uniqueness at the level of homotopy classes. Rasekh also explicitly identifies the natural numbers object as this constant sequence in Example 3.11, PDF page 29.

For a base \(Y=(Y_i)\), slice mapping spaces are obtained by taking homotopy fibres of (1.1), and therefore have the corresponding coordinatewise description. Applying the same argument in the slices \(\mathcal S_{/Y_i}\) shows that

\[
Y\times\overline{\mathbb N}\longrightarrow Y
\]

is an initial algebra for \(1_Y\amalg_Y(-)\) in \(\mathcal F_{/Y}\). Its pullback along \(Y'\to Y\) is \(Y'\times\overline{\mathbb N}\to Y'\). Thus the example has the stronger parametric natural numbers property as well.

There is no contradiction with nonstandard global points. The initial-algebra condition requires the algebra equations to hold as arrows of \(\mathcal F\). For represented arrows this requires one tail on which the entire coordinate equation holds, uniformly over every input natural number at that coordinate. A coordinatewise cut at \(i\), for example, fails successor compatibility at its boundary for every \(i\); it is consequently not an algebra endomorphism of the natural numbers object.

## 3. No external countable copower

Let \(\underline n:1\to\overline{\mathbb N}\) be the standard numeral corresponding to a fixed external \(n\). Define

\[
\delta_i(*)=i,
\qquad
\chi_i(k)=
\begin{cases}
1,&k=i,\\
0,&k\ne i.
\end{cases}
\]

These define arrows \(\delta:1\to\overline{\mathbb N}\) and \(\chi:\overline{\mathbb N}\to2\) in \(\mathcal F\). For every fixed external \(n\),

\[
\chi\underline n=0,
\qquad
\chi\delta=1.
\tag{3.1}
\]

The first equation holds because \(i\ne n\) on a tail. The second holds at every coordinate. In particular \(\chi\) and the constant zero map are distinct, despite agreeing after composition with every standard numeral.

If \(\coprod_{n\in\mathbb N}1\) existed, its zero section and shift of summands would make it an initial \(1+(-)\)-algebra. To verify this, maps out of the coproduct are external sequences of points, and the homotopy algebra equations specify the first point and the successive images; their space of solutions is contractible, by the ordinary recursion calculation in spaces applied to the mapping space \(\operatorname{Map}(1,A)\). Thus the resulting algebra would be equivalent to \(\overline{\mathbb N}\), carrying its summand inclusions to the standard numerals.

The coproduct universal property would then say that two maps from \(\overline{\mathbb N}\) agreeing on all standard numerals are homotopic. Equation (3.1) contradicts this. Hence the external countable copower does not exist.

An equivalent obstruction, already used in the preceding round, comes from the loop of the circle. Finite van Kampen descent plus existence of a countable copower would identify it with the external integer copower, whereas the same diagonal-point argument rules out that identification in \(\mathcal F\).

## 4. An internal telescope with zero standard fibres

Set

\[
E=\overline{\mathbb N},\qquad
\sigma_i(k)=k+1,\qquad
p_i(k)=i+k.
\tag{4.1}
\]

Coordinatewise \(p_i\sigma_i=s_i p_i\), so \((p:E\to\overline{\mathbb N},\sigma)\) is an internal sequence in exactly the sense of the attachment.

For each fixed external \(n\), its fibre is represented by

\[
(E_n)_i=\{k\in\mathbb N:i+k=n\}.
\]

This set is empty for every \(i>n\). Therefore

\[
E\times_{\overline{\mathbb N}}1_{\underline n}\simeq0
\qquad\text{for every external }n\in\mathbb N.
\tag{4.2}
\]

Nevertheless, finite colimits are coordinatewise, and

\[
\operatorname{coeq}_{\mathcal F}(\operatorname{id}_E,\sigma)
\simeq
\left(\operatorname{hcoeq}_{\mathcal S}
(\operatorname{id}_{\mathbb N},k\mapsto k+1)\right)_i
\simeq1.
\tag{4.3}
\]

The homotopy coequalizer in (4.3) is the realization of the graph with vertices \(\mathbb N\) and one edge from \(k\) to \(k+1\), a contractible half-line. This is a finite homotopy coequalizer of two arrows between infinite discrete spaces, not a claim that the indexing half-line is finite.

The external sequence of standard fibres in (4.2) is the constant zero sequence. It has external colimit zero in any category with an initial object. Thus (4.3) is not that external colimit.

Finite van Kampen descent does apply to the internal coequalizer (4.3). The failure is the identification of the externally enumerated standard fibres with all of the data carried by \(p:E\to\overline{\mathbb N}\).

## 5. Polynomial initial algebras in every slice

Fix a base \(Y\) of \(\mathcal F\). A polynomial endofunctor on \(\mathcal F_{/Y}\) is specified by a diagram

\[
Y\xleftarrow{a}E\xrightarrow{b}B\xrightarrow{c}Y
\]

and is the composite \(c_!b_*a^*\). The filter product is locally cartesian closed, and these three operations are coordinatewise. For dependent products this is proved explicitly in Rasekh, Example 3.11, PDF page 28; the other two are immediate from slices and finite limits. The polynomial is therefore represented by polynomials \(P_i\) on \(\mathcal S_{/Y_i}\).

Each \(P_i\) is accessible and has an initial algebra \(W_i\). Polynomial accessibility is part of Gepner–Haugseng–Kock, Theorem 2.2.3. Their Proposition 4.1.13 proves the initial-algebra theorem in the filtered-colimit-preserving case, and Remark 4.1.14 gives the transfinite version for a functor preserving \(\kappa\)-filtered colimits. These apply to the presentable slices of spaces. Work throughout in a fixed sufficiently large Grothendieck universe, so the coordinate constructions are small in that universe.

The sequence \(W=(W_i)\), with its coordinatewise algebra structure, is an object of \(\mathcal F_{/Y}\). Formula (1.3), applied in the slice, gives for every polynomial algebra \(A\)

\[
\operatorname{Map}_{\operatorname{Alg}_P(\mathcal F_{/Y})}(W,A)
\simeq
\operatorname*{colim}_{r}\prod_{i\ge r}
\operatorname{Map}_{\operatorname{Alg}_{P_i}(\mathcal S_{/Y_i})}(W_i,A_i)
\simeq1.
\]

This proves existence of the requested initial polynomial algebras. It does not assert arbitrary external colimits in \(\mathcal F\), and its proof requires no such colimits there: the transfinite constructions take place separately in the ordinary coordinate categories of spaces.

These initial algebras are also stable under parameter substitution: if the entire polynomial diagram lies over a common parameter base, pull back that diagram along a map of parameter bases. At each coordinate, the Beck–Chevalley equivalences identify the pulled-back polynomial functor with the polynomial functor of the substituted diagram. Pullback in a slice of spaces preserves the colimits used in the transfinite initial-algebra construction. It consequently carries the coordinate initial algebra to the initial algebra for the substituted polynomial. The coordinate equivalences give parameter-substitution stability in \(\mathcal F\). This argument again uses transfinite colimits only in the coordinate categories, not in \(\mathcal F\).

This statement does not concern arbitrary changes of the input/output color space \(Y\) in a general indexed polynomial \(Y\leftarrow E\to B\to Y\). Such a change need not intertwine the endofunctors: the two maps \(E\to Y\) given by \(a\) and \(cb\) need not agree. An external parameter base, over which the whole diagram is defined, is different from the input/output color space.

## 6. Full finite-exact subcategories of genuine infinity-topoi already have natural numbers

There is a separate general fact relevant to the counterexample search.

**Proposition.** Let \(\mathcal C\) be a full replete subcategory of a Grothendieck infinity-topos \(\mathcal E\), closed under finite limits and finite colimits computed in \(\mathcal E\). Then \(\mathcal C\) has a natural numbers object, and its products with bases are natural numbers objects in all slices, commuting with pullback.

**Proof.** The constant-value functor \(\mathcal S\to\mathcal E\) is left exact and preserves colimits. The two finite constructions

\[
S=1\amalg_{1\amalg1}1,
\qquad Z=1\times_S1
\]

therefore give the constant circle and the constant discrete integer object. They belong to \(\mathcal C\). Fullness supplies the constant absolute-value endomorphism \(a:Z\to Z\). The finite equalizer

\[
N=\operatorname{Eq}(\operatorname{id}_Z,a)
\]

is the constant natural numbers object of \(\mathcal E\), and belongs to \(\mathcal C\). Fullness supplies its zero and successor. The infinity-category of \(1+(-)\)-algebras in \(\mathcal C\) is a full subcategory of the corresponding algebra category in \(\mathcal E\), since \(\mathcal C\) is full and its finite coproducts are ambient. Consequently the initial-algebra mapping-space property of \(N\) restricts to \(\mathcal C\).

For any \(B\in\mathcal C\), apply the same argument to the full finite-exact inclusion \(\mathcal C_{/B}\subseteq\mathcal E_{/B}\). Its natural numbers object is the ambient \(B\times N\to B\), which commutes with pullback. This proves the proposition. \(\square\)

This proposition uses no global truncation reflectors. Therefore the added natural numbers assumption of Question 2 does not narrow the potential counterexamples sought among full finite-exact subcategories of genuine infinity-topoi: any counterexample in that class would satisfy the added assumption automatically. It does not assert that a counterexample in that class exists.

## 7. Persistence in the small filter example and exact scope

The earlier small full subcategory generated under finite limits, finite colimits, and ambient truncations already contains \(\overline{\mathbb N}\). It contains \(\overline{\mathbb Z}=\Omega S^1\), and fullness supplies the coordinatewise absolute-value map. The equalizer of absolute value and the identity is \(\overline{\mathbb N}\). Fullness also supplies zero, successor, \(\delta\), \(\chi\), and the arrow \(p\) in (4.1).

Initiality of \(\overline{\mathbb N}\) restricts to this full subcategory, as does the slice version because products with its bases remain in the subcategory. Consequently the small finite-exact nonembedding example from the preceding round already satisfies the additional natural numbers assumption, and retains the internal-telescope obstruction (4.2)–(4.3).

The assertion about all polynomial initial algebras in Section 5 is not automatically inherited by that particular small subcategory. There is, however, a small enlargement for which it holds. Starting with the terminal object, construct full subcategories \(\mathcal C_r\subseteq\mathcal F\) recursively. At the next stage adjoin choices of:

- ambient limits and colimits of every finite diagram in \(\mathcal C_r\);
- \(\tau_{\le n}X\) for every \(X\in\mathcal C_r\) and every external finite \(n\ge-2\);
- ambient dependent products \(\Pi_f Z\) for every diagram \(Z\to A\xrightarrow fB\) in \(\mathcal C_r\);
- the initial algebra in the appropriate slice for every polynomial diagram whose arrows belong to \(\mathcal C_r\).

Each stage requires a set of choices because its input diagrams form a set up to equivalence and \(\mathcal F\) is locally small. The full subcategory on the union of the stages is essentially small in a sufficiently large fixed universe. Every listed operation has finite input data, so all such data occur in one stage and its output occurs at a later stage. The resulting category \(\mathcal C_\omega\) is therefore full, finite exact, locally cartesian closed, closed under all finite ambient truncations, and closed under all ambient polynomial initial algebras in its slices. Initiality restricts by fullness. The parameter-substitution stability proved in Section 5 restricts as well.

Consequently \(\mathcal C_\omega\) satisfies every \(\mathrm{TD}(n)\) and all the natural-numbers and polynomial-initial-algebra assumptions discussed here. To check essential surjectivity of TD explicitly, the ambient descent of an \(n\)-truncated arrow \(E\to Y\) can be chosen as \(\tau_{\le n+1}E\to\tau_{\le n+1}Y\). Its two values and its arrow belong to \(\mathcal C_\omega\) by truncation closure and fullness; its ambient pullback square is also a pullback in this full finite-limit-closed subcategory. Full faithfulness restricts from the ambient slice equivalence.

The category still has no external countable copower of the terminal object: all arrows used in (3.1) belong to it, and the same initial-algebra uniqueness argument applies. It also retains the explicit internal sequence (4.1) and the mismatch (4.2)–(4.3). Thus the obstruction is not caused by taking a large category.

No failure of \(\mathrm{TD}(n)\) is established by these examples. They show that the natural numbers and polynomial-initial-algebra assumptions cannot be converted into the previously sufficient hypothesis of external sequential van Kampen colimits by identifying an internal telescope with the colimit of its standard fibres.

---

## Part V. Consequences for the questions and exact remaining assertions

## 1. External sequential van Kampen descent is not necessary

Let \(\mathcal C_\omega\) be the essentially small category constructed in Part IV, Section 7. It satisfies finite descent, all global truncations, every TD(n), local cartesian closure, slice-stable NNOs, and existence of all polynomial initial algebras on slices. It has no external countable copower of \(1\).

For each external natural number \(r\), form the finite copower
\[
Q_r=\coprod_{i<r}1,
\]
with the inclusions \(Q_r\to Q_{r+1}\). If its external sequential colimit \(Q\) existed, then, for every \(X\),
\[
\begin{aligned}
\operatorname{Map}(Q,X)
&\simeq\lim_r\operatorname{Map}(Q_r,X)\\
&\simeq\lim_r\prod_{i<r}\operatorname{Map}(1,X)\\
&\simeq\prod_{i\in\mathbb N}\operatorname{Map}(1,X).
\end{aligned}
\]
Thus \(Q\) would be the forbidden external countable copower. This specified external sequence has no colimit. In particular, the additional hypothesis that every external sequence have a van Kampen colimit is **not necessary** for all TD(n), even under the stronger NNO and polynomial assumptions.

The attachment's definition of an internal telescope remains valid. Its coequalizer is finite and van Kampen. The example disproves an identification of that internal construction with external sequential colimits; it does not disprove the internal definition or TD.

No necessity claim about effective universal realizations of all groupoid objects is proved here. In particular, one cannot infer that claim solely from the failure of a finite-limit-and-finite-colimit-preserving embedding into a genuine infinity-topos.

## 2. The exact unresolved assertion in Question 3

The preceding round proved pullback-stable images from finite descent alone. For
\[
u:Y\longrightarrow T=\tau_{\le0}Y
\]
and a monomorphism \(U\hookrightarrow Y\), it also proved full faithfulness of
\[
u^*:\operatorname{Sub}(T)\longrightarrow\operatorname{Sub}(Y).
\]
The only possible descent is
\[
V=\operatorname{im}(U\longrightarrow T).
\]
The remaining assertion is
\[
U\xrightarrow{\;\simeq\;}Y\times_TV.
\tag{V.1}
\]

Equivalently, by the previously proved monic-point criterion, one must prove the cartesianness of the truncation-naturality square for every monomorphism \(1\hookrightarrow P\). In the connected special case this says
\[
\tau_{\le0}P\simeq1,quad 1\hookrightarrow P
\quad\Longrightarrow\quad P\simeq1.
\tag{V.2}
\]

The NNO and polynomial results in Parts I–IV do not establish (V.1) or (V.2). Nor do they supply a category in which either assertion fails.

When local cartesian closure is assumed, Part III gives another exact formulation. The pullback functor on truncated maps is fully faithful and has right adjoint \(\Pi_u\). A truncated family \(E\to Y\) descends exactly when
\[
u^*\Pi_uE\longrightarrow E
\tag{V.3}
\]
is an equivalence. For a subobject, this says that it equals the pullback of its universal quantification along \(u\). This criterion identifies the missing statement; it does not prove it.

## 3. Why the NNO does not yet close the previous proof

The earlier sufficient theorem uses van Kampen colimits of **external** sequences. Parts IV and V.1 show that neither the stated NNO nor all polynomial initial algebras imply that hypothesis.

A different proof could use suitable **internal** sequences. Such a proof must construct the internal family of stages, including the map to \(N\), the transition map, and the required coherence data. Initiality of \(N\) gives recursion into an existing target. It does not itself give an internal type of all types, or a map into such a type that recursively constructs arbitrary families.

This distinction is stated explicitly in David Wärn, *Path spaces of pushouts*, Remark 2.2. Its definition of an internal sequence is the one in the follow-up. It explains that transferring the recursive zigzag construction to internal sequences requires an additional mechanism for recursively defining those families; an appropriately closed universe is one example. Theorem 3.6 is stated with universal external sequential colimits. [Primary PDF](https://arxiv.org/pdf/2402.12339).

Polynomial initiality resolves a specific part of this issue: Part II proves parameterized natural-number recursion. It does not identify the recursive pushout constructions used in truncation or zigzag arguments with ordinary polynomial initial algebras. Those identifications would require proofs and are not assumed in this report.

## 4. Source checks that affect this problem

### 4.1 The circle theorem is proved here under the stated NNO hypothesis

Christian Sattler and David Wärn, *Natural numbers from integers*, LICS 2024, derive natural numbers in a setting with dependent sums, identity types, extensional dependent products, and finite coproduct descent. The dependent-product hypothesis cannot be omitted when applying their theorem. Their footnote 1 identifies a gap in the old Rasekh proof of the 0-truncatedness of the loop object of the circle: an asserted relation between an equalizer and a slice mapping space is invalid. Part I gives its own proof with the NNO assumed and does not invoke that argument.

[Author-hosted paper](https://research.chalmers.se/publication/542000/file/542000_Fulltext.pdf); [DOI](https://doi.org/10.1145/3661814.3662129).

### 4.2 Separated-reflection results use family classification

Christensen–Opie–Rijke–Scoccola, *Localization in Homotopy Type Theory*, Proposition 2.26, proves the relevant comparison on identity types by first applying Lemma 2.19. That lemma descends local families using a univalent universe and a small-image construction. Proposition 2.18 supplies the needed separatedness of that universe. Thus this proof does not extract the desired path comparison from a global reflector and local cartesian closure alone.

[Primary PDF, Sections 2.2–2.4](https://arxiv.org/pdf/1807.04155).

### 4.3 Scope of the polynomial hypothesis

The phrase “initial algebras of polynomial endofunctors on slices” can be used with different background assumptions. The filter example satisfies the stronger interpretation: it is locally cartesian closed and every indexed polynomial endofunctor has an initial algebra. The positive theorem in Part II needs only initial \(A+(-)\)-algebras. The full-faithfulness theorem in Part III states exactly which slice exponentials it needs and does not infer local cartesian closure merely from initiality of whichever polynomials happen to exist.

Stability of polynomial initial algebras under **parameter substitution** is also distinguished from arbitrary recoloring of the input/output indices of an indexed polynomial. Only the former stability is asserted in Part IV.

## 5. Final mathematical status

The report establishes the six theorems listed at the beginning, together with the nonnecessity of external sequential van Kampen descent. The proof notes were checked independently for the homotopy mapping-space calculations, the cartesian descent comparisons, and the distinction between internal and external sequences. This is a mathematical proof audit, not a proof-assistant formalization.

**Question 1, Question 2, and the essential-surjectivity part of Question 3 remain unresolved in this work.** Consequently no counterexample to finite descent implying TD, and no weakest extra descent hypothesis restoring TD, is claimed. Calling these results a full resolution would be incorrect.

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: accepted, partial. Questions 1–3 are still unresolved.** The response's internal label is "r4". It answers our round-2 prompt.

- *Script.* The evidence zip is in `tools/researcher-checks/truncation-descent-r2-evidence.zip`. The only checker, `verify_truncation_descent_acyclic_complex.py`, is the previous round's finite certificate; I re-ran it from a separate run directory and it exits 0. The new results are paper proofs, with independent audits listed in the package.
- *New results, checked at argument level:*
  1. With finite van Kampen descent and an NNO, ΩS¹ ≃ N ⊔ N. Both are intrinsically 0-truncated, and S¹ is 1-truncated. No local cartesian closure is needed.
  2. Integer recursion is parameterized, and τ≤m commutes with − × Z and − × N for m ≥ 0.
  3. Initial algebras of every unary polynomial A + (−) give W_A ≃ A × N, so NNOs are stable under pullback in every slice.
  4. Slice exponentials (local cartesian closure suffices) make TD(n) fully faithful in every degree, with no descent needed.
  5. A cofinite-filter model has slice-stable NNOs and all polynomial initial algebras, satisfies every TD(n), and lacks external countable copowers of 1. So external sequential van Kampen colimits are **not necessary** for TD.
  6. Every full subcategory of an ∞-topos closed under finite limits and colimits has slice-stable NNOs. So the NNO assumption excludes no counterexample of that kind.
- *Consequence for DESC-tr (S42, UFREE).* Nothing changes: DESC-tr stays a clause, and its derivability is open in both settings. Result 4 means that in a locally cartesian closed setting only essential surjectivity is at stake. The kernel has internal homs only in its Gray sense, so this does not apply directly.
- *Follow-up.* Two rounds have produced side results, but no progress on the main question: essential surjectivity of TD(−1), equivalently the monic-point criterion. The answer would remove one clause; it would not change what the kernel can express. **No round 3 is written.** The question stays open in the ledger, owned by UFREE in house. A new prompt would be warranted only with a new angle on the monic-point criterion.
