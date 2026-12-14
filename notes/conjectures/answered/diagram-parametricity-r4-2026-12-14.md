# Reifying strong-cylinder tracks in a Gray-shaped CaTT with inverse destructors

*A self-contained problem in the type theory of weak higher categories. §1 fixes the type theory, including its inverse rules. §2 states the cylinder contexts and the statement. §3 says what is known. §4 asks the questions.*

**What we are asking for.** Take a CaTT-style theory whose side condition is read in the free strict Gray-enriched category, so interchange is directed, and which has explicit inverse destructors for cells judged invertible. Its coherence heads should be natural along strong morphisms. Suppose two instances of a head's arity are joined by a cylinder whose 1-cell legs are arbitrary and whose higher tracks are invertible. Then the two instances of the head should be joined by an invertible track, built from the theory's own terms. We ask for a proof in every dimension, for every head, compatible with substitution and with composition of cylinders. Failing that, we ask for the first head where it fails.

## 1. The type theory L

**Base: the Gray variant of CaTT.** Contexts, types (`⋆`, `u →_A v`) and coherence terms `coh_{Δ,B}[σ]`, with Δ a globular pasting context, are those of CaTT (Finster–Mimram, LICS 2017, arXiv 1706.02866), with one change. The side condition on `coh` is read in the free strict Gray-enriched category 𝔉(Δ) instead of the free strict ω-category.
- For Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ, the homs of 𝔉(Δ) are ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ), using Steiner's λ, ν and tensor.
- `coh_{Δ, t → u}` is allowed in two cases. In the **coherence case**, ⟦t⟧ = ⟦u⟧ in 𝔉(Δ) and t, u use every variable of Δ. In the **operation case**, ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ for the total cell τ_Δ.
- Interchange is therefore a directed cell, and its reverse is not derivable from `coh` alone. On a single hom this is CaTT's rule.
- There are no definitional equalities other than substitution. Every equation is witnessed by a cell.

Composition, identities, whiskerings, associators, unitors and interchangers are all coherence heads over globular pasting contexts.

**Marks and the invertibility judgment.** A context declaration may carry the mark `inv`. The judgment Γ ⊢ t inv is the least one closed under the rules below. Notation:
- For Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ, a *generator* is g = x₁ ⊗ … ⊗ xₙ, with xᵢ a cell of Θᵢ of dimension dᵢ.
- The *Gray cell* g[γ] is the operation-case head over ΣD^{d₁} ∨ … ∨ ΣD^{dₙ}, applied to (x₁[γ], …, xₙ[γ]). It is a whiskering when one dᵢ is positive, and an interchanger when two or more are.

The rules:
- (mark) A variable declared `inv` is inv.
- (COH-inv) Every coherence-case head is inv.
- (OP-inv) An operation-case head coh_{Γ,A}[γ] is inv if g[γ] is inv for every top-dimensional generator g of Γ's Gray unfolding.
- (INV-fac) g[γ] is inv if some xᵢ with dᵢ ≥ 1 has xᵢ[γ] inv.
- (INV-obj) g[γ] is inv if every dᵢ = 0 and every xᵢ[γ] is inv.
- **(DES), the inverse destructors.** From Γ ⊢ t inv and Γ ⊢ t : u → v, there are terms
  ```
  t⁻ˡ : v → u        t⁻ʳ : v → u
  λ_t : t⁻ˡ ; t → id_v        ρ_t : t ; t⁻ʳ → id_u
  ```
  and λ_t, ρ_t are inv.
- **(DES-inv)** t⁻ˡ and t⁻ʳ are inv.

There is no β or η for the destructors. The terms of L are variables, coherence heads, and destructor terms. An L term is **invertible** if it has an L term in the opposite direction and L terms of the two cancellation types, recursively in every dimension (the coinductive notion of weakly invertible cell, built from L terms). By (DES), (DES-inv) and the marks on λ_t, ρ_t, every inv term is invertible in this sense.

**Intended model.** 𝒦 = Cat_(∞,ω), viewed as an oriented category in the sense of Gepner–Heine (*Oriented category theory*, arXiv 2510.10504). Its objects are (∞,ω)-categories, with functors, lax transformations and their higher cells, composed through Campion's Gray tensor (arXiv 2311.00205). The operation case gives the lax interchanger in the Gray orientation. `inv` means invertibility of the cell, and the destructors are interpreted by a chosen inverse. The rules above are sound there.

## 2. Strong cylinders and the reification statement

Let Δ be a globular pasting context. The **generic strong cylinder context** C_str(Δ) consists of:
- two copies Δ⁻ and Δ⁺ of Δ;
- for each 0-dimensional variable x of Δ, a 1-cell variable h_x : x⁻ → x⁺, not marked;
- for each positive-dimensional variable y of Δ, a **track** variable ŷ marked `inv`. Its type is the cylinder type obtained by pasting the tracks of the boundary of y. In low dimensions, for f : x → x′ and α : f ⇒ g:
  ```
  f̂ : h_{x′} ∘ f⁻ ⇒ f⁺ ∘ h_x
  α̂ : ĝ · (h_{x′} α⁻)  ⇛  (α⁺ h_x) · f̂
  ```
  In higher dimensions, the track type of y is defined recursively by pasting the tracks of the globular source and target of y, with one fixed bracketing convention. Any two conventions differ by invertible coherences.

C_str(Δ) is a finite context, but in general not a pasting context. The two inclusions of Δ are substitutions Δ⁻, Δ⁺ : C_str(Δ) → Δ. For an L term t over Δ, the **track type** T(t) over C_str(Δ) is the type of the same shape as ŷ above, with t[Δ⁻] and t[Δ⁺] in place of y⁻ and y⁺, and with the already constructed tracks of the boundary of t in place of the boundary tracks.

**Head-local reification statement (HR).** Let c = coh_{Δ,B} be an admitted head, in either the operation case or the coherence case. Once tracks have been constructed for the proper boundary subterms of c, T(c) is inhabited by an invertible L term over C_str(Δ). These choices commute with substitution. For two composable strong cylinders, the direct track and the pasted track are joined by invertible L terms, coherently in every dimension.

## 3. What is known

The previous round on this statement had the same rules as §1 except (DES) and (DES-inv). It is available at <https://github.com/AHartNtkn/CaTTExp/blob/1eb309c01f0065eab62ca20b6c637e13c2100858/notes/conjectures/answered/diagram-parametricity-r3-2026-12-14.md> (the problem statement, then Researcher Response 1).

- **The destructors are necessary** (Response 1, §§2–5). Without (DES), deleting marks preserves derivations. A finite strict 2-category with exactly one 2-cell p ⇒ q and none q ⇒ p then shows that the unary composition head on D¹ = (x, y, f : x → y) has a forward track but no reverse track. With (DES) the reverse is the paste c⁺h_x ⇒ f⁺h_x ⇒ h_y f⁻ ⇒ h_y c⁻, through f̂⁻ˡ and the connectors below. So that counterexample does not apply to the L of §1.
- **Dimension 1 holds** (Response 1, Appendix A.1). With (DES), every dimension-1 head has an invertible track, chosen compatibly with substitution. A dimension-1 operation head has a path arity x₀ → … → xₙ. Take an exact-boundary connector κ_n : c_n ⇒ b_n to the left-bracketed composite b_n. Build the track of b_n inductively from associators and the f̂ᵢ, and paste. The only dimension-1 coherence-case head is the identity, handled by unitors. That construction does not give the cylinder-composition coherence.
- **Fullness on pasting contexts.** L is full on pasting contexts: every cell of 𝔉(Δ) between the images of two L terms of the same boundary is the image of an L term of that type. The L terms over Δ with identity Gray image are all invertible (they form a postfixed class).
- **Where a proof by induction on dimension stalls** (Response 1, end of Appendix A). For a head of dimension ≥ 2, fullness transfers a track from an exact-boundary normal form N(c) to c using endpoint connectors. But the track of N(c) needs lower-boundary corrections, and those correcting cells can have the same dimension as c. So assuming their tracks by induction is circular. The missing step is a relative construction of the Gray-prism pastes with already chosen weak boundaries, together with their cylinder-composition comparisons.
- **Interchangers against an invertible track are reversible.** For a lax transformation η and an invertible arrow f with inverse g, η_f has an inverse obtained from η_g by whiskering and the cancellation cells. The same holds for a Gray interchanger with one invertible input. In L this is (INV-fac) followed by (DES).
- **The strict-image shortcut is false.** Relative coherence against images in the free strict ω-category fails in L. On D² ∨₀ D², the two composites (βg)·(pα) and (qα)·(βf) have equal strict images, but the free Gray-enriched category has a cell in only one direction.
- **Semantically the cell exists.** In every strict Gray-enriched category, the free Gray cylinder on Δ with the tracks inverted contains a cell between the images of c[Δ⁻] and c[Δ⁺]. The difficulty is syntactic: the cell must be a finite composite of admitted heads and destructor terms with exactly the boundary T(c).
- **Why (HR) matters.** (HR) is exactly what is needed for every L term to have an admissible translation into spans and finite spines of models with strong transition maps. It is necessary: restrict the translation of Δ ⊢ c : B to one edge. It is sufficient for L: induct on derivations, substituting translated arguments into the chosen head-local tracks.

## 4. Questions

**Q1 (main).** Prove (HR) for every head of L as in §1, with (DES) and (DES-inv), in every dimension, including the substitution compatibility and the coherence for composable cylinders. Otherwise give the least dimension and a head c for which T(c) has no invertible L inhabitant.

**Q2 (main, the general lemma behind Q1).** Let C be a finite context obtained from globular pasting contexts by gluing along `inv`-marked cells; C_str(Δ) is one example. Write 𝔉(C)[inv⁻¹] for the free strict Gray-enriched category on C with the `inv` cells strictly inverted. Is L, with (DES), full relative to 𝔉(C)[inv⁻¹]? That is: for any two L terms over C with the same boundary, is every cell of 𝔉(C)[inv⁻¹] between their images the image of an L term of that type? If not, what is the largest class of such contexts where it holds, and does it include every C_str(Δ)? A positive answer for C_str(Δ), applied in each dimension, would give the track of Q1 and the composite-cylinder comparisons.

**Q3 (fallback, only if Q1 and Q2 stay open).** (HR) for heads of dimension at most 3.

## 5. What counts as a solution

A proof or disproof of Q1 in every dimension. Or a proof of Q2 for every C_str(Δ), together with the derivation of Q1 from it. Otherwise Q3.

# Researcher Response 1

## Diagram parametricity R4: proved results and remaining questions

**Date:** 14 December 2026  
**Input:** diagram-parametricity-r4.md, “Reifying strong-cylinder tracks in a Gray-shaped CaTT with inverse destructors.”

## 1. Status after continuation

**R4 is not fully resolved under its Section 5 success criterion.** The continuation establishes exact equality lifting through dimension 3, prescribed-boundary fullness through dimension 4 for contexts with no marked 1-variable, and pointwise inv tracks for every head of dimension at most 3. The complete proofs follow the original results as Appendices A–J. The unbounded cylinder-composition coherence is still missing.

| Question or claim | Result |
|---|---|
| Q1: HR for every head, including all composition coherences | Unresolved |
| Q2: fullness for all marked gluings allowing several marked faces in an overlap | False, Section 3 |
| Q2: largest valid class and fullness on every generic strong cylinder | Unresolved |
| Q3: complete HR for heads of dimension at most 3, including its unbounded coherence tower | Unresolved |
| ELid₁ and FULL₂ on arbitrary marked contexts | Proved, Appendix A |
| Structural equality lifting in every dimension over an unmarked 0/1 graph | Proved, Appendix B |
| ELid₂ and FULL₃ when no 1-variable is marked | Proved, Appendix C |
| ELid₃ and FULL₄ when no 1-variable is marked | Proved, Appendices G–H |
| Pointwise tracks for every head of dimension at most 3, with generic-instance substitution compatibility | Proved, Appendices C, H and J |
| Explicit inv 4-track for the first mixed atom | Proved, Appendix E |
| Rank criterion marking sufficiently high-dimensional cylinder terms | Proved, Appendix D |
| HR for point-arity heads in every dimension | Proved, Section 4 |
| Coherent path-head tracks with fixed 0-variables and globular 2-tracks | Proved, Appendix F |
| A cylinder retract transferring the entire Q2 countercontext | Impossible, Appendix I |

ELidₙ means an inv identity-image (n+1)-cell between prescribed parallel raw n-terms with equal strict images. FULLₙ means lifting an arbitrary strict n-cell at prescribed raw boundaries.

**The general failure is dimension-sharp among contexts with no marked 1-variable:** FULL₁ through FULL₄ hold, while FULL₅ fails in the Section 3 context. Equivalently, ELid₁ through ELid₃ hold in this class and ELid₄ fails. This is not a minimality claim for contexts allowing marked 1-variables.

The counterexample glues two marked 3-globes along both marked 2-faces. A restriction to successive single-disk overlaps defines a smaller class and is not disproved by that example.

Generic head arities in the positive results are the ordinary unmarked globular pasting arities of R4's base theory. Ambient contexts may carry the specified marks. Additional heads indexed by localized marked arities require a separate definition of their side condition.

## 2. Conventions and hypotheses

Use \(s;t\) for composition that first applies \(s\), then \(t\). Parentheses are part of each term. Thus R4's right cancellation is

\[
\rho_s:s;s^{-r}\longrightarrow 1_{\operatorname{src}(s)}.
\]

No strict cancellation equation is used in the L syntax. Such equations hold only in the strict localization.

The following are hypotheses supplied by R4:

1. The stated rules of L, including COH-inv, OP-inv, INV-fac, INV-obj, DES, and DES-inv.
2. Fullness at prescribed weak boundaries over globular pasting contexts.
3. Coinductive invertibility of identity-image terms over such pasting contexts.
4. Soundness in the intended oriented \(\mathrm{Cat}_{(\infty,\omega)}\).

Two notions must remain distinct:

- \(t\ \mathrm{inv}\) is the **least syntactic judgment** generated by the specified rules.
- Coinductive invertibility is the existence of inverse terms and an unbounded tower of cancellation terms.

DES proves the second from the first. The converse is not a rule; §7 gives a direct counterexample to the converse.

## 3. Counterexample to unrestricted Q2

### 3.1 The marked gluing

Take the finite context

\[
C=\bigl(
 A,B:\star,\quad f,g:A\to B,\quad
 p,q:f\Rightarrow g\ [\mathrm{inv}],\quad
 \alpha,\beta:p\Rrightarrow q\ [\mathrm{inv}]
\bigr).
\tag{3.1}
\]

All eight declarations are distinct. In particular, no equation identifies \(f,g\), \(p,q\), or \(\alpha,\beta\).

Start with a marked 3-globe whose top generator is \(\alpha\) and another whose top generator is \(\beta\). Identify their respective source 2-faces, and identify their respective target 2-faces. Their identified 2-generators are \(p,q\), both marked. The lower boundaries are identified by those face inclusions. The resulting globular set is the boundary of a 4-globe.

Its augmented directed chain complex has

\[
\begin{aligned}
\partial f=\partial g&=B-A,\\
\partial p=\partial q&=g-f,\\
\partial\alpha=\partial\beta&=q-p.
\end{aligned}
\tag{3.2}
\]

This basis is unital and strongly loop-free. For the convention that a negative face precedes its cell and a positive face follows it, the order

\[
A<f<p<\alpha<\beta<q<g<B
\tag{3.3}
\]

has every required relation. Each iterated signed boundary ends at one 0-generator of augmentation 1. The supplied verifier checks \(\partial^2=0\), these ordering inequalities, and unitality.

Consequently, an unmarked strongly loop-free condition alone cannot repair Q2 after strict inversion.

### 3.2 Construct an exactly typed 3-loop

Define

\[
\begin{aligned}
d&:=\alpha;\beta^{-r}:p\Rrightarrow p,\\
r&:=p^{-r}:g\Rightarrow f,\\
k&:=p;r:f\Rightarrow f.
\end{aligned}
\]

The destructor gives

\[
\rho_p:k\Rrightarrow1_f.
\]

Whisker \(d\) on the right by \(r\):

\[
D:=d\triangleright r:k\Rrightarrow k.
\]

Now set

\[
z:=(\rho_p^{-\ell};D);\rho_p:
1_f\Rrightarrow1_f.
\tag{3.4}
\]

Every displayed composite has matching weak endpoints. The construction does not replace \(p;r\) by \(1_f\) judgmentally. Marks, DES, DES-inv, OP-inv, and INV-fac give \(z\ \mathrm{inv}\).

### 3.3 Construct the Eckmann–Hilton 4-term

We need a specific invertible term

\[
E_z:z;z\Longrightarrow z;z.
\tag{3.5}
\]

Use the Eckmann–Hilton paste **within the one outer hom \(A\to B\)**. Its generic interchange arity is

\[
\Sigma(D^2\vee_0D^2).
\]

This is a globular pasting context. Its outer hom is a strict \(\omega\)-category in the Gray interpretation, so the two inner interchange routes have equal Gray images. Their comparison is a coherence-case head and is inv. This use of interchange does not reverse a directed outer Gray interchanger.

Here is the paste with exact endpoints. Put

\[
e:=1_f,\qquad j:=e;e,\qquad
L:=e\triangleleft z:j\Rrightarrow j,\qquad
R:=z\triangleright e:j\Rrightarrow j.
\]

Choose suspended unitors and reverse unitors

\[
u:j\Rrightarrow e,\qquad v:e\Rrightarrow j.
\]

Their naturality and cancellation comparisons provide inv 4-terms

\[
\begin{aligned}
N_L&:(v;L);u\Longrightarrow z,\\
N_R&:(v;R);u\Longrightarrow z,\\
\epsilon&:u;v\Longrightarrow1_j.
\end{aligned}
\tag{3.6}
\]

These comparisons are admitted heads on pasting arities. To obtain \(N_L\), start with the left unitor \(\ell_F:1_x;F\Rightarrow F\) and a reverse \(v_F\) over the suspended 1-globe. Over the suspended 2-globe, compare

\[
(v_F;(1_x\triangleleft a));\ell_G
\quad\text{and}\quad a.
\]

They have equal strict images and full typed support. The coherence rule gives the comparison, which specializes at \(F=G=e,\ a=z\) to \(N_L\). Use right unitors for \(N_R\); comparisons of the left and right unitors at \(e\), taken over the suspended 0-globe, adjust them to the displayed common \(u,v\). That same pasting arity gives \(\epsilon\).

For 3-terms \(U,V:j\Rrightarrow j\), define

\[
C_{U,V}:
((v;U);u);((v;V);u)
\Longrightarrow (v;(U;V));u
\tag{3.7}
\]

by the following sequence:

\[
\begin{aligned}
((v;U);u);((v;V);u)
&\Longrightarrow (((v;U);(u;v));V);u\\
&\Longrightarrow (((v;U);1_j);V);u\\
&\Longrightarrow ((v;U);V);u\\
&\Longrightarrow (v;(U;V));u.
\end{aligned}
\]

The first and last arrows are reassociations; the second uses \(\epsilon\); the third is a unitor. Each has an inv derivation.

Write

\[
J:L;R\Longrightarrow R;L
\]

for the inner interchanger and

\[
\overline J:(v;(L;R));u\Longrightarrow(v;(R;L));u
\]

for its whiskering. Define

\[
\begin{aligned}
P&:=C_{L,R}^{-\ell};(N_L*N_R):
(v;(L;R));u\Longrightarrow z;z,\\
Q&:=C_{R,L}^{-\ell};(N_R*N_L):
(v;(R;L));u\Longrightarrow z;z,\\
E_z&:=(P^{-\ell};\overline J);Q.
\end{aligned}
\tag{3.8}
\]

Here \( * \) composes the displayed 4-cells along their 3-dimensional boundaries. All inverse symbols in (3.8) are licensed by inv judgments.

Finally take the parallel 4-terms

\[
t:=E_z;E_z,\qquad w:=1_{z;z},
\qquad t,w:z;z\Longrightarrow z;z.
\tag{3.9}
\]

### 3.4 Their images agree in the specified strict localization

The only nonidentity outer hom generated by (3.1) is \(A\to B\). It is a free strict \(\omega\)-category whose generators have inner dimensions at most 2: \(f,g\) have inner dimension 0, \(p,q\) have inner dimension 1, and \(\alpha,\beta\) have inner dimension 2.

Strictly inverting \(p,q,\alpha,\beta\) adds inverses in those dimensions and imposes strict cancellation equations. It introduces no nonidentity inner 3-generators. In this single-hom situation it therefore produces no nonidentity ambient 4-cells.

The destructor cancellations and the inner interchange paste map to strict identities. Thus

\[
\llbracket t\rrbracket
=\llbracket w\rrbracket
=1_{\llbracket z;z\rrbracket}.
\tag{3.10}
\]

There is an identity 5-cell between the two images. Relative fullness would require an L term \(t\to w\) over \(C\).

### 3.5 A finite weak model separates the terms

Define a strict braided monoidal groupoid \(\mathcal B\):

| Data | Definition |
|---|---|
| Objects | \(a\in\mathbb Z/3\) |
| Arrows | \(\operatorname{Hom}(a,b)=\varnothing\) if \(a\ne b\); \(\operatorname{Aut}(a)=\mathbb Z/3\) |
| Composition | Addition of arrow labels modulo 3 |
| Tensor on objects and arrow labels | Addition modulo 3 |
| Unit | \(0\) |
| Associators and unitors | Identities |
| Braiding \(c_{a,b}\) | Arrow at \(a+b=b+a\) with label \(ab\bmod3\) |

Naturality follows because arrow-label addition is commutative. The two hexagons reduce to

\[
a(b+c)=ab+ac,\qquad (a+b)c=ac+bc.
\]

Every object has a tensor inverse and every arrow has an inverse. The double braiding at \(1,1\) has label

\[
1\cdot1+1\cdot1=2\ne0\pmod3.
\tag{3.11}
\]

The verifier exhaustively checks the category, tensor, braiding naturality, and hexagon equations.

By Cheng–Gurski, Theorem 2.16 and its proof, a strict braided monoidal category gives a doubly degenerate Gray 3-category whose induced Eckmann–Hilton braiding is the original braiding [CG]. For this \(\mathcal B\), denote it by \(H\). It has one 0-cell, one 1-cell, three 2-cells, and nine 3-cells; all positive-dimensional cells are invertible.

Use \(H\) as an \((\infty,\omega)\)-category, hence as an object of the intended model. It is not being used as a strict \(\omega\)-hom of a strict Gray-enriched category. The Gray-groupoid realization theorem preserves the distinction between its 3-arrows: Lack's Theorem 5.4 proves the relevant comparison is fully faithful on 3-cells [L].

Interpret (3.1) by

\[
A=1,\qquad B=H,\qquad
f=g:1\to H,
\]

where both functors select the unique 0-cell. Let \(p,q\) both be the identity 1-cell of \(H\); let \(\alpha\) be the 2-cell labeled \(1\), and \(\beta\) the 2-cell labeled \(0\). These assignments identify semantic values, not syntactic generators.

A global \(n\)-cell in this hom from \(1\) to \(H\) is an \((n-1)\)-cell of \(H\). All marks are respected. Choose inverse data by additive inversion. At \(p,q\), the cancellation data are identities. Therefore \(z\) evaluates to the 2-cell of \(H\) labeled \(1\).

Use the standard semistrict interpretation from the braided construction. The elementary unitors, associators, their naturality comparisons, and the cancellations used in (3.6)–(3.8) evaluate to identities; the interchanger evaluates to the braiding. This fixes the interpretation of the displayed structural terms. It does not assert that every arbitrary identity-image coherence symbol must evaluate to an identity in every model.

Consequently,

\[
t\longmapsto(2,2),\qquad
w\longmapsto(2,0),
\tag{3.12}
\]

where the first coordinate names the source/target 2-cell of \(H\), and the second names its 3-arrow label. Changing the interchange orientation negates the nonzero double-braid label; it remains nonzero.

There is no 4-cell of \(H\) between the two distinct 3-arrows in (3.12). Equivalently, there is no global 5-cell between the interpretations of \(t,w\). Soundness excludes an L term \(t\to w\).

Together with (3.10), this proves failure of relative fullness.

### 3.6 Consequences and limits

The example establishes that a relative-fullness class cannot both include all marked globes and be closed under every marked multiple-face gluing used in (3.1). It also rules out unmarked strong loop-freeness as a sufficient repair.

It does not characterize the largest successful class. Defining that class as “the contexts for which relative fullness holds” would restate Q2.

It does not refute HR. The context (3.1) is not a generic strong cylinder: it has two 0-generators, whereas a non-point globular pasting arity has at least two 0-generators and its cylinder has at least four. The point cylinder has only one 1-generator and no generators in dimensions 2 or 3. No transfer of the separating pair to a generic cylinder has been established.

The failure specifically concerns **strict** localization. Weak inversion retains comparison data that this target identifies strictly. Replacing the target by a weak localization changes the question and still requires a relative-fullness theorem.

## 4. Complete HR for point arities

**Theorem.** Every admitted head with arity \(D^0=(x:\star)\) satisfies HR in every dimension. Its tracks and all composition and unit comparison cells can be chosen with inv derivations. Their generic instances commute strictly with substitution.

### 4.1 Exact filling over a path

Let

\[
P_k=(x_0,\ldots,x_k;\
h_1:x_0\to x_1,\ldots,h_k:x_{k-1}\to x_k),
\qquad P_0=D^0.
\]

No \(h_i\) is marked. Since every factor in the Gray formula is \(\lambda D^0\), the strict interpretation is the ordinal category \([k]\), with only identity higher cells.

Let \(k\ge1\), and let \(u,v\) be parallel \(m\)-terms, \(m\ge1\), with 0-source \(x_0\) and 0-target \(x_k\). Their common strict image is

\[
\llbracket u\rrbracket=\llbracket v\rrbracket
=1^{m-1}_{p_k},
\]

where \(p_k\) is the full path \(h_1;\cdots;h_k\).

Both typed terms have full dependency-closed support. Indeed, interpretation of a term cannot introduce a free generator absent from that support; this follows by induction on the syntax, including substitution and destructors. The displayed image, including its iterated boundary, uses every \(h_i\). Hence each typed support includes every edge and every incident vertex.

Therefore

\[
\operatorname{Fill}_k(u,v)
:=\operatorname{coh}_{P_k,u\to v}[\mathrm{id}_{P_k}]
\tag{4.1}
\]

is an admitted coherence-case head with exactly those weak endpoints. COH-inv proves it inv. For \(k=0\), any parallel pair over the point has equal strict images and full typed support, so the same formula applies.

“Support” here is the dependency-closed support used for CaTT typing. The identity on \(h:x_0\to x_1\), for example, depends on all three declarations \(x_0,x_1,h\).

### 4.2 Tracks

The generic strong cylinder on the point is \(P_1\). Set the track of \(x\) to \(h\).

For a positive-dimensional point-arity head \(c\), first retain or construct the already required proper boundary tracks. Its prescribed track type is a parallel pair

\[
T(c)=a_c\longrightarrow b_c
\]

over \(P_1\). Both endpoints have 0-source \(x_0\), 0-target \(x_1\), and the same strict image. Choose

\[
R_c:=\operatorname{Fill}_1(a_c,b_c).
\tag{4.2}
\]

This has exactly the requested type and an inv derivation. The boundary recursion decreases dimension; it never asks for a new same-dimensional correcting cell's track.

The same recursion supplies an auxiliary track for every positive-dimensional L term over \(D^0\), including a boundary expression obtained by specializing a larger-arity head. Its prescribed track endpoints are parallel terms over \(P_1\), spanning the full path, so (4.1) applies. This auxiliary selection is not asserted to be a global structural translation of larger-arity heads; already specified boundary tracks may instead be retained.

For a substitution \(\gamma:\Gamma\to P_1\), choose the instance to be \(R_c[\gamma]\). For another substitution \(\delta:\Xi\to\Gamma\),

\[
(R_c[\gamma])[\delta]=R_c[\gamma\circ\delta]
\tag{4.3}
\]

is an ordinary substitution equation. The inv derivation substitutes as well.

This is head-instance stability: a chosen generic term is instantiated. It does not identify the independently chosen filler for a specialized expression with the translation of a larger-arity head that happens to specialize to that expression.

### 4.3 Composition and all higher coherence

For \(k\) composable point cylinders, the actual generic context is \(P_k\), again a pasting context. Fix a bracketing \(b_k\) of the path. Substituting \(h\mapsto b_k\) in (4.2) gives the direct track.

Compose the individual leg tracks using the available compositions, whiskerings, and associators. At proper boundaries, first construct the lower-dimensional comparisons needed to make the direct and pasted terms parallel. They are all terms over \(P_k\), spanning its full path. Formula (4.1) supplies their exact comparison, with an inv derivation.

The same procedure applies at every higher dimension. At a given stage, a requested associativity or unit coherence is a pair of parallel expressions built from the earlier data over \(P_k\). Its endpoints have equal full-path images, so (4.1) fills it. Constructing proper boundaries first gives a recursion on dimension. Each requested filler is a finite L term.

This covers all bracketings, direct-versus-pasted tracks, comparisons between such comparisons, identity insertions, and their higher coherence diagrams. The empty path is handled by \(P_0\). Regrouping or deleting an identity leg need not give a judgmentally identical raw term; (4.1) gives the comparison and all higher comparisons. Ordinary instances still obey (4.3).

The construction succeeds because the contexts \(P_k\) themselves are pasting contexts. It does not apply (4.1) to a nonglobular strong cylinder.

### 4.4 An independent marking check

Every L term of dimension at least 2 over \(P_k\) is derivably inv. Prove this by structural induction:

- There are no variables in those dimensions.
- Coherence-case heads are inv.
- For an operation of dimension \(d\ge2\), every top Gray generator has factor degrees summing to \(d-1\ge1\). A positive-degree factor has a substituted argument of outer dimension at least 2 and smaller term size. By induction that argument is inv. INV-fac marks the atom, and OP-inv marks the operation.
- Destructor terms are inv by DES and DES-inv.

Over \(P_0\), the same induction covers all positive dimensions. For a dimension-1 operation, each degree-zero factor has a positive-dimensional proper argument, so INV-obj and OP-inv apply.

Thus the marking conclusion does not depend on converting coinductive invertibility into the least judgment.

## 5. Transport past a fixed outer leg

Let \(\Theta\) be a globular pasting context in one outer hom, and adjoin an arbitrary outer arrow \(h:b\to d\). Then

\[
P=(\Sigma\Theta)\vee D^1
\]

is a globular pasting context.

**Lemma.** Applying a single-hom head to the \(h\)-whiskered diagram and whiskering the head's value admit an invertible comparison with the prescribed weak boundaries. Generic choices are stable under substitution. Successive fixed-leg whiskerings admit all higher comparisons whose Gray images agree.

Choose compatible whiskering operations \(W_n\) on \(D^n\vee D^1\), so that their source and target are the already chosen \(W_{n-1}\) on the corresponding boundaries. The operation rule supplies these heads because their images are the boundary of the whiskered generator. They define a well-typed substitution for the whiskered diagram.

Construct comparisons of proper boundary expressions first. All the resulting expressions and corrections remain over \(P\). Whiskering by \(h\) is tensoring by a degree-zero generator, so it preserves the hom operations strictly in the Gray interpretation. The comparison endpoints therefore have equal images.

Supplied FULL applies on \(P\) at those exact endpoints. Choose a filler of the identity image. The supplied postfixed-class theorem gives its coinductive inverse data. Choose the witness generically and instantiate by substitution.

For several fixed legs, the context

\[
(\Sigma\Theta)\vee D^1\vee\cdots\vee D^1
\]

is still a pasting context. The same argument fills every subsequent prescribed parallel comparison. Left whiskering uses the analogous context with the added path first.

This lemma asserts coinductive invertibility. Unless a separate inv derivation is established, it does not license DES on the selected FULL witness or substitution of that witness for a marked variable.

For a full strong cylinder on \(\Sigma\Theta\), the diagrams \(h_b\Theta^-\) and \(\Theta^+h_a\) lie in one outer hom. The lemma handles the fixed outer whiskering. What remains is reification for the induced all-variable reversible cylinder within that hom. The lemma does not construct that action or establish an exact syntactic identification with ordinary CaTT.

## 6. No strict-image-only substitution-natural normalizer

**Proposition.** There is no choice of finite L representatives depending only on their strict Gray image that commutes judgmentally with every L substitution.

Consider

\[
D^1=(x,y,f:x\to y)
\]

and the unary operation head \(c_1(f)\). It has the same Gray image as \(f\), but is a different raw term. Let \(\sigma:D^1\to D^1\) fix \(x,y\) and send \(f\) to \(c_1(f)\). The induced strict Gray map is the identity.

If a strict-image-only choice were substitution-natural, its representative \(e:x\to y\) of the image of \(f\) would satisfy

\[
e=e[\sigma]
\tag{6.1}
\]

judgmentally.

The finite term \(e\) must use free \(f\). Otherwise strengthening would give a term \(x\to y\) over just the two distinct 0-generators. That would have no interpretation in their discrete category.

Apply all raw substitutions recursively, and count coherence-application and destructor nodes in the resulting term and substitution entries. Bound arity declarations are labels and are excluded from this count. Ambient substitution does not alter those labels.

Each free \(f\) is replaced by one new coherence-application node \(c_1(f)\). Thus

\[
\operatorname{size}(e[\sigma])
=\operatorname{size}(e)+\operatorname{free}_f(e)
>\operatorname{size}(e).
\]

No computation rule of R4 removes the added node. Equation (6.1) is impossible.

This does not refute HR. HR may depend on the original head syntax and compare normalization choices by higher cells. It rules out this strict-image-only shortcut.

## 7. Coinductive invertibility does not imply the inv judgment

Take a context with unmarked

\[
f:x\to y,\qquad g:y\to x,
\]

and marked cancellation variables

\[
r:f;g\Rightarrow1_x\ [\mathrm{inv}],\qquad
\ell:g;f\Rightarrow1_y\ [\mathrm{inv}].
\]

The term \(g\), together with \(r,\ell\), exhibits coinductive invertibility of \(f\): the marked cancellations obtain all their higher inverse data from DES.

Nevertheless \(f\ \mathrm{inv}\) is not derivable. The only specified rule whose conclusion can be a variable is the mark rule, and \(f\) was not marked. The operation, coherence, and destructor rules conclude different syntactic forms. Substitution does not change this: a legal substitution for a marked variable already requires the inv premise.

Therefore a reification proof that will use its output as a marked track must supply an inv derivation, or separately justify its use without marked substitution. A fullness result yielding only a coinductive witness does not supply that extra judgment automatically. The point-arity theorem supplies the stronger judgment directly.

## 8. Why the remaining steps are not established

### 8.1 Atomic normalization needs an exact-boundary theorem

A decomposition of a strict Gray cell into tensor atoms yields an expression at some weak boundary. The required normalizer must have the particular type

\[
N(s)\longrightarrow_{N(B)}N(t).
\]

Retyping an atomic expression by arbitrary L fullness may introduce coherence heads of the same dimension as the head being normalized. Assuming their tracks by dimension induction is circular.

A sufficient reduction would require an independently specified atomic fragment with:

1. a coherent atomic cylinder calculus whose tracks, composition comparisons, and unit comparisons carry inv derivations whenever they are subsequently assigned to marked variables;
2. fullness at prescribed atomic weak boundaries over pasting arities;
3. preservation of inv by its chosen realizers;
4. coherent boundary padding that preserves the required inv derivations;
5. inv derivations for the selected generic normalization connectors whenever they are assigned to marked cylinder variables.

Under those hypotheses, headwise normalization can use endpoint connectors without translating those connectors. Substitution fusion starts from the literal equation

\[
\kappa_h[\tau][\sigma]=\kappa_h[\tau\circ\sigma].
\]

The unbounded hypotheses have not been established for an atomic fragment of R4. Appendices C, E, G, H and J establish the bounded normalization, primitive transport and head-track construction through dimension 3. Ordinary atomic generation is insufficient, and the coinductive invertibility clause of FULL does not by itself establish item 5.

### 8.2 Sorting grid pastes does not supply the missing L fillers

For path arities, a string of cylinders gives a grid of marked squares. Different orders of pasting can be compared combinatorially by adjacent swaps. INV-fac makes the corresponding mixed interchangers invertible.

This still leaves an exact-boundary issue. A local interchange arity treats a square's source and target as single 1-variables. Their substitutions in the actual grid can be composites of two edges. A neighboring face construction may use those two edges separately. The face expressions do not automatically factor through the same globular pasting arity.

Using FULL therefore requires a compatible refinement of these weak boundaries, together with higher compatibility for iterated refinements. Contractibility of the combinatorial sorting complex alone does not construct those L terms. The new equality-lifting theorems supply exact repairs through dimension 4. They do not supply the all-dimensional refinement and compatibility theorem required for full grid coherence.

### 8.3 The relevant published theorems have narrower hypotheses

Benjamin–Markakis–Offord–Sarti–Vicary's naturality theorem requires the varied variables to be upward closed and to have depth at most 1 in both the term and its context. Its introduction excludes greater depth from the result. The cylinder composition and stacking theorems in the same paper do not extend the action to every head [N].

For a homwise head of dimension \(n\ge2\), varying its vertices has depth \(n\). The stated naturality theorem cannot be applied directly.

Benjamin–Champin–Markakis's invertibility paper, revised 19 November 2026, describes reversible-cylinder construction as a missing ingredient in the stated approach to a semi-model structure. Its inverse syntax describes the relevant contexts; it does not claim the required action on every coherence head. Its ICaTT also has computation rules absent from R4 [I].

These source statements explain why citing those results does not close this proof. They are not a proof that R4 is false, independent, or equivalent to a named open conjecture.

### 8.4 Q3 is not a three-dimensional truncation

A dimension-3 head needs a dimension-4 track. Q3 additionally asks for comparisons of composite cylinders coherently in every dimension. A check of finitely many tricategorical equations would not supply those unbounded higher L terms.

Neither the marked-gluing counterexample nor the new bounded lifting theorems settles this unbounded request.

## 9. Verification and reproducibility

Run the complete standard-library verifier:

~~~sh
python3 verify_r4_braided_countermodel.py
~~~

The recorded successful output is:

~~~text
Braided groupoid: all category, tensor, naturality and hexagon checks passed.
z=1; double braiding=Arrow(source=2, label=2); identity=Arrow(source=2, label=0).
Globular sphere: boundary squared is zero, and the displayed basis is unital and strongly loop-free.
~~~

The verifier checks the finite algebra and the displayed directed chain complex. It is not an L typechecker. The exact L typing is the mathematical construction in §§3.2–3.3; nonderivability follows from the separating interpretation and soundness in §3.5.

The expanded evidence archive includes the source question, this report, the complete proof notes and checkers, recorded outputs, source audits, and SHA-256 checksums. Additional executed checks and their precise scope are recorded in r4-continuation-verification.txt.

## 10. References

**[Q]** The attached diagram-parametricity-r4.md. The pinned prior report it cites is [diagram-parametricity-r3-2026-12-14.md](https://github.com/AHartNtkn/CaTTExp/blob/1eb309c01f0065eab62ca20b6c637e13c2100858/notes/conjectures/answered/diagram-parametricity-r3-2026-12-14.md). Supplied hypotheses are distinguished from the new arguments above.

**[CG]** Eugenia Cheng and Nick Gurski, *The periodic table of n-categories II: degenerate tricategories*, Theorem 2.16 and proof, journal pp. 110–111; see also Corollary 2.11 for the induced braiding. [Primary PDF](https://cahierstgdc.com/wp-content/uploads/2017/03/ChengGurski.pdf).

**[L]** Stephen Lack, *A Quillen model structure for Gray-categories*, Theorem 5.4 and its proof, especially full faithfulness on 3-cells. [arXiv:1001.2366](https://arxiv.org/pdf/1001.2366).

**[N]** Thibaut Benjamin, Ioannis Markakis, Wilfred Offord, Chiara Sarti, and Jamie Vicary, *Naturality for Higher-Dimensional Path Types*, arXiv:2501.11620v3, 14 May 2025. Introduction, Theorem 3.1, and Theorems 4.2–4.3. [Primary PDF](https://arxiv.org/pdf/2501.11620).

**[I]** Thibaut Benjamin, Camil Champin, and Ioannis Markakis, *A type theory for invertibility in weak \(\omega\)-categories*, arXiv:2602.16602v2, 19 November 2026. Introduction, pp. 1–2. [Primary PDF](https://arxiv.org/pdf/2602.16602).

**[St]** Richard Steiner, *Omega-categories and chain complexes*, Theorems 6.1 and 7.1–7.3. [Primary PDF](https://arxiv.org/pdf/math/0403237). The strict three-skeleton presentation in Appendix G is a new deduction using these generation and tensor results.

**[AW]** Kerodon, *The Alexander–Whitney Construction*, Proposition 2.5.8.3. [Primary source](https://kerodon.net/tag/00S0). Richard Steiner, *Orientals*, Sections 2–3. [Primary PDF](https://arxiv.org/pdf/math/0601383).

**[G]** Nick Gurski, *Biequivalences in tricategories*, Theorem 1.9 and Remark 1.10 on adjointifying an equivalence while retaining a prescribed inverse and counit. [Primary PDF](https://arxiv.org/pdf/1102.0979).

## 11. Exact outstanding obligation

The remaining requested result is a finite L construction at the prescribed track boundary for each arbitrary head, with legal marked substitutions and coherent comparisons for every finite composition of cylinders. It must handle the nonglobular generic cylinder context itself. Alternatively, a counterexample must exhibit a head in that generic context and rule out every invertible inhabitant of its track type.

The pointwise dimension-at-most-3 construction is now proved in Appendices H and J. Its first composition comparison for a dimension-3 head is a 5-cell at prescribed raw 4-boundaries, beyond the established FULL₄ theorem. That cylinder-specific lifting step and its unbounded higher coherences remain unproved. General ELid₄ is false by Section 3; the counterexample does not settle the special cylinder case. Thus no complete proof or disproof of general HR, and no complete Q3 fallback, is supplied by this report.

## Complete continuation proofs

Section numbers within an appendix refer to that appendix. The standalone notes are also included in the evidence archive.

## Appendix A. R4: low-dimensional equality lifting and a marking obstruction


This note uses the rules in `upload/diagram-parametricity-r4.md` and the generation framework in `r4-references/gray-catt-relative-coherence-results.md`. It proves equality lifting for 1-terms in arbitrary contexts, including marked contexts. It also gives a canonical relative-cylinder example where strict inversion destroys the no-endocell property.

The arguments in this note concern equality lifting for 1-terms. The separate note `r4-elid2-no-marked-one.md` extends equality lifting to 2-terms when no 1-variable is marked.

### 1. The underlying strict 1-category

Let C be an L context, and strictly invert its marked positive-dimensional generators in the free strict Gray interpretation. Its 0-generators are the 0-variables of C. Its 1-category is the free path category on the 1-variables, with the marked 1-variables inverted.

Indeed, a 1-variable has two 0-variables as its declared boundary. Higher-dimensional generators and their inverses do not impose equations between 1-cells. The 1-dimensional head interpretations are composition and identities. Strictly inverting a marked 1-generator adds its formal inverse and the two cancellation equations. No further 1-dimensional relations are imposed.

Represent an oriented edge by a letter f, and the inverse of a marked edge by a letter f*. A typed word reduces by deleting adjacent f f* or f* f. These reductions terminate by length. Their only overlapping critical pairs are f f* f and f* f f*, and both reductions give the same single letter. Disjoint reductions commute. Hence reduction is confluent and yields a unique reduced word. Equality of strict 1-cells is equality of these reduced typed words.

Fix a left bracketing for nonempty words and a fixed identity term for an empty word. Interpret a letter f* by the chosen right destructor f^(-r). Write N(w) for the resulting L 1-term.

### 2. Explicit inverse uniqueness

The following elementary construction is used below. Let f:x→y, and suppose a,b:y→x have inv 2-cells

\[
L:a;f\Rightarrow1_y,
\qquad R:f;b\Rightarrow1_x.
\]

There is an inv 2-cell a⇒b obtained by the finite paste

\[
\begin{aligned}
a
&\Rightarrow a;1_x\
&\Rightarrow a;(f;b)\
&\Rightarrow(a;f);b\
&\Rightarrow1_y;b\
&\Rightarrow b.
\end{aligned}
\tag{2.1}
\]

The arrows are a reverse unitor, whiskering of R^(-l), an associator, whiskering of L, and a unitor. All have inv derivations using COH-inv, INV-fac, OP-inv, and DES. If L and R have identity images in the strict localization, so does this paste.

Apply (2.1) to a=f^(-l), b=f^(-r), L=λ_f, R=ρ_f. This gives

\[
\delta_f:f^{(-l)}\Rightarrow f^{(-r)}
\]

with an inv derivation and identity image. Therefore the chosen right inverse has both cancellation directions. The missing one is the paste

\[
f^{(-r)};f
\xRightarrow{\delta_f^{(-l)}\triangleright f}
f^{(-l)};f
\xRightarrow{\lambda_f}1_y.
\tag{2.2}
\]

The other is ρ_f. Thus every adjacent inverse-letter reduction from Section 1 is represented by an inv 2-term with identity image.

### 3. Normalization of arbitrary L 1-terms

**Lemma.** For every L 1-term t, there is an inv 2-term

\[
\kappa_t:t\Rightarrow N(\operatorname{red}(\llbracket t\rrbracket))
\tag{3.1}
\]

whose strict image is the identity.

Here the expression on the right denotes the chosen term for the reduced edge word of the strict image, not a claim that this choice commutes judgmentally with substitution.

**Proof.** Induct on the finite derivation of t.

For a 1-variable, use its identity 2-term. For a coherence-case 1-head, its arity is the point and its image is the empty word; the relevant unit comparison is a coherence with identity image.

A dimension-1 operation head has a path as its generic arity. Over that path, compare its value with a fixed binary bracketing of the same path. The two terms have the same weak 0-boundaries, full support, and equal strict images. The coherence rule supplies an inv 2-comparison. Substitute the actual arguments into that comparison. Then insert the comparisons (3.1) of the argument terms, using whiskering and vertical composition. Finally reassociate, remove units, and cancel inverse-letter pairs using (2.2) and ρ_f. Every step is a finite L paste and has identity image.

It remains to handle t=s^(-l) or t=s^(-r), where s inv is derivable. An induction on that inv derivation shows that the reduced word of s uses only marked 1-generators and their inverses. COH-inv contributes an empty word; mark contributes a marked letter; INV-obj and OP-inv preserve words built from marked letters; DES-inv takes inverses. INV-fac cannot produce a 1-dimensional conclusion.

Let w be the reduced word of s. Reversing w and changing each letter's sign gives a candidate inverse r=N(w^(-1)). Adjacent cancellation, with reassociation and units, provides inv 2-cells

\[
r;N(w)\Rightarrow1,
\qquad N(w);r\Rightarrow1.
\]

Compose these with the inductively constructed κ_s to obtain both cancellation cells for r as an inverse of s. Their images are identities. Formula (2.1) compares s^(-l) to r. Applying the same formula in the other order and then DES compares s^(-r) to r. This supplies (3.1) in both destructor cases. There are no other forms of 1-term: the cancellation destructors have dimension at least 2. ∎

The proof is structural. It never requires a track for the normalizing 2-cell κ_t.

### 4. ELid in dimension 1

**Theorem.** For every context C, including marked contexts, parallel 1-terms s,t with equal images in the strict localization admit an inv 2-term e:s⇒t whose image is the identity. Thus ELid₁(C) holds.

**Proof.** Equality of images gives the same reduced word w. Both normalizations in (3.1) therefore end at the same literal chosen term N(w). Set

\[
e:=\kappa_s;\kappa_t^{(-l)}.
\]

Its endpoints are exactly s,t; its image is the identity; and it is inv by the stated rules. ∎

The corresponding dimension-0 assertion is immediate: two 0-terms with the same strict image are the same 0-variable, and its identity 1-term supplies the required lift.

This result applies in particular to all the canonical cocone and relative-cylinder contexts in Part III of the related report. It does not require their strong Steiner presentation or the no-endocell property.

### 5. Prescribed-boundary fullness in dimension 2

**Corollary.** Every semantic 2-cell in the strictly localized free Gray model, with any prescribed parallel L 1-boundaries, has an L 2-term lift with those exact boundaries. Thus FULL₂ holds in every context.

**Proof.** In dimension 2, the strict model is generated by the declared 2-generators and the inverses of the marked 2-generators, together with vertical composition and whiskering by 1-cells. The latter 1-cells are represented by the words of Section 1. There are no mixed tensor generators of dimension 2 with two positive hom-degree factors: such a tensor has global dimension at least 3.

Lift a declared 2-generator by its variable and a marked inverse by its destructor. Lift a whiskering by the corresponding operation head. When two sequential lifts have intermediate 1-boundaries that agree only in the strict model, insert the identity-image 2-comparison given by Section 4. This makes the next composition well-typed without altering its image. At the end, insert the same kind of comparisons before and after the resulting lift to obtain the prescribed source and target 1-terms.

All expressions are finite. Strict inversion in higher dimensions neither adds 1- or 2-generators nor changes the generating argument just given. ∎

If every 2-variable of C is marked inv, every L 2-term over C is derivably inv. This is the same structural induction used for paths: coherence heads and destructors are marked; a dimension-2 operation has a positive hom-degree factor whose argument is a smaller 2-term; and its 2-variable base cases are marked. Therefore, in that case the fullness witness in this corollary can always be used as a marked track.

For example, a finite grid of strong cylinders on a 1-dimensional path has only marked 2-variables. This corollary supplies arbitrary prescribed-boundary 2-cell lifts there, with inv derivations. Three-cell comparisons between equal-image lifts follow from the separate ELid₂ theorem, because those grids have no marked 1-variable.

### 6. Marked inversion destroys no-endocells in a canonical cylinder

Take the smallest base cocone in Part III of the related report: m=0, so H₀=D⁰. Take cylinder parameter n=2. Its hom is the globe D², up to the specified total dual, which can be relabeled for the following argument.

Write its two hom 0-generators as u,v, its two parallel hom 1-generators as

\[
F,G:u\to v,
\]

and its hom 2-generator as A:F⇒G. In global dimensions this is the suspended 3-globe. Mark F and G; A may be marked or unmarked.

After strict inversion, the composite

\[
F;G^{-1}:u\longrightarrow u
\tag{6.1}
\]

is an endocell and is not an identity.

To prove nonidentity, use the following finite strict 2-groupoid. It has one 0-cell; its 1-cells are Z/2 under addition; and for every ordered pair of 1-cells a,b it has exactly one 2-cell (a,b):a⇒b. Vertical composition is (a,b);(b,c)=(a,c). Horizontal composition adds the two coordinates modulo 2. All 1- and 2-cells are invertible.

Map F to 0, G to 1, and A to the unique 2-cell from 0 to 1. This is a valid map respecting all the stated marks. The cell (6.1) maps to 1, whereas the identity maps to 0. They are distinct.

The supplied `verify_r4_marked_globe_endocell.py` exhaustively checks this finite strict 2-groupoid and the separating values.

Consequently, the no-endocell theorem proved for the unmarked strong Steiner homs in the related report cannot be carried unchanged through marked inversion, even for a canonical relative-cylinder hom. This example does not refute ELid: the nonidentity loop is connected to the identity by a 2-cell. It refutes only the proposed automatic use of the unmarked no-endocell upgrade after inversion.

### 7. Relation to the subsequent result

This note proves ELid₁ and FULL₂. The proof of ELid₂ and FULL₃ in `r4-elid2-no-marked-one.md` supplies the next dimension when no 1-variable is marked, including generic strong cylinders on unmarked arities. That extension uses a separate normalization and sesquicategory argument; it does not follow from a strong Steiner basis or from the no-endocell property refuted in Section 6.

## Appendix B. Exact word unfolding and structural coherence in every dimension


### Statement

Let G be an L context with only 0-variables and **unmarked** 1-variables. Its directed graph may have repeated endpoints, loops, and parallel edges. It has no variables of higher dimension.

For a typed 1-word w in that graph, let P_w be the globular pasting context with one distinct arrow for each position of w. Let

\[
 \pi_w:G\longrightarrow P_w
\]

denote the substitution that assigns each positional arrow its edge label in G and assigns each positional vertex its corresponding graph vertex. Thus a term over P_w becomes a term over G by substitution along pi_w. Distinct positions are not identified in P_w even when their labels in G agree. If w is empty, P_w is a point.

**Exact unfolding theorem.** Let t be an L term over G of dimension at least 1. Its two 0-boundaries determine its endpoints, and its 1-dimensional image determines a word w. If t has dimension greater than 1, this means the common word of its iterated 1-source and 1-target. Then t admits a term lift \(\widetilde t\) over P_w such that

\[
 \widetilde t[\pi_w]=t
\]

as a raw term. The lift retains every coherence-head index and every destructor symbol. It replaces graph-edge labels by positional arrows in their assigned intervals. It preserves raw boundaries when those boundaries are lifted in the same assigned interval. In particular, parallel terms with common word w lift to parallel terms over P_w.

**Structural coherence corollary.** For every n at least 1, parallel L n-terms s,t over G with equal strict images have an inv L (n+1)-term

\[
 E:s\Longrightarrow t
\]

whose strict image is the identity. For n at least 2 the strict-image condition is automatic.

The theorem does not permit variables of dimension 2 in G. In particular it does not establish ELid_3 for path-cylinder contexts with native square-track variables.

### 1. Preliminary facts

#### 1.1 Words and invertibility in dimension 1

The strict Gray interpretation of the graph G is its free path category, with identity cells in higher dimensions. Every 1-term therefore determines a directed edge word. Its words are computed by concatenation at operation heads; an identity head has the empty word.

An inv 1-term has the empty word. Indeed:

* there are no marked 1-variables;
* a coherence-case 1-head is an identity head over a point;
* a 1-dimensional operation is inv only if all its 1-dimensional inputs are inv, so the concatenation of their words is empty;
* inverse destructors preserve the empty word.

This also proves by induction that an inv 1-term over G depends on one 0-variable and on no graph edge. Its inverse and cancellation terms can therefore be lifted at one positional vertex.

#### 1.2 Mark saturation

Every term of dimension at least 2 over G or over an unmarked path P_w is inv. This is the threshold-2 saturation induction: there are no declared variables in those dimensions; coherence heads are inv; every positive-dimensional top tensor atom of a higher operation has a positive hom-degree factor, to which the induction hypothesis and INV-fac apply; DES and DES-inv preserve the conclusion.

Consequently a lifted destructor on a term of dimension at least 2 is licensed independently of the particular inv derivation used for the original term.

### 2. Positions are attached to generic vertices, not to graph labels

Fix a larger path P_W and an interval [a,b] of its vertex positions. A term of positive dimension is lifted in [a,b] only if its 1-word is the subword from position a to position b. A 0-term is lifted at a specified vertex position.

If a graph word is a loop at a vertex x, its initial and final positions in P_W remain distinct. The same graph label x can therefore be assigned to several positional vertices. This causes no inconsistency: a generic vertex in a particular head substitution gets one specified position, and the projection to G may identify several such positions.

For a pasting arity

\[
 \Delta=\Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_r,
\]

consider a substitution sigma from its variables to terms over G.

All generic 1-variables belonging to a fixed suspended factor Sigma Theta_i have actual 1-arguments with the same word w_i. To see this, the 0-vertices of Theta_i are connected through its 1-skeleton; each connecting 1-variable is a global 2-variable of Delta. Its actual value under sigma is a structural 2-term, hence has identity strict image. Its two global 1-boundaries consequently have the same word. Connectedness propagates this equality to every global 1-variable in that factor. When Theta_i is a point there is only one such variable.

The outer boundary word of the substituted total cell is

\[
 w_1w_2\cdots w_r.
\]

Choose the initial position a. Prefix lengths assign the successive outer vertices of Delta the positions

\[
 a,\quad a+|w_1|,\quad a+|w_1|+|w_2|,\quad\ldots.
\tag{1}
\]

Every global 1-argument in factor i is assigned the interval between its two adjacent positions in (1). Every higher argument in that factor is assigned that same outer interval. Zero-length words give zero-length intervals; they do not require an edge in P_W.

For a term on a proper outer subinterval of Delta, use the corresponding sublist of (1). Every term on a pasting context is supported between its two outer endpoints: a head substitution maps the linearly ordered outer vertices monotonically along the path category. Thus a full-support boundary of a coherence head spans the whole outer interval; operation heads have this property by their total-cell boundary condition.

### 3. Simultaneous lifting of terms, types, and substitutions

Define lifting by induction on finite raw derivations, with the positional interval as additional data.

* A 0-variable lifts to its assigned positional vertex.
* A graph-edge variable lifts to the arrow at its assigned single-edge position.
* At a coherence term \(\operatorname{coh}_{\Delta,B}[\sigma]\), retain the exact generic head index (Delta,B). Use the prefix assignment (1) to lift every entry of sigma recursively. For a 0-entry use its vertex position; for a positive-dimensional entry use the interval determined by its generic 0-boundary. Apply the unchanged head to the lifted substitution.
* At a destructor, lift its proper argument and retain the same destructor symbol. A destructor on an inv 1-term is lifted at a point by §1.1. A destructor on a term of dimension at least 2 is licensed by §1.2. Cancellation destructors are treated in the same way, retaining their full raw boundary expressions.

The terms in a substitution are checked in declaration order. A later declaration's type is obtained by substituting its earlier entries. The following compatibility is therefore essential.

#### Substitution compatibility lemma

Suppose tau is a substitution between generic pasting contexts, sigma assigns the latter context to structural terms over G, and a term e is assigned an interval by its two generic outer endpoints. Then

\[
 \widetilde{e[\tau][\sigma]}
 =\widetilde{e[\tau\sigma]}
 =e[\widetilde{\tau\sigma}]
\tag{2}
\]

with the relevant positional decorations, and lifting a type after substitution is exactly the type obtained by substituting the lifted entries.

**Proof.** For variables this is the positional assignment. At a head, the outer vertex assignment for the composite substitution is the composite of the two prefix-length assignments. These assignments agree exactly because word substitution concatenates words and word lengths add. This argument applies on each outer subinterval, including zero-length intervals. Every higher proper argument is assigned the interval of its generic 0-boundary, so the induction hypotheses for its raw term and raw boundary use the identical interval on both sides. The head index is unchanged. Thus its two lifted substitutions have identical entries and the resulting terms agree syntactically. The destructor step follows from the induction hypothesis for its argument and the fact that the raw destructor boundary is retained. The same induction on the type grammar proves the type assertion. ∎

There is no claim in (2) that one graph-vertex label has only one position. The maps being composed are the positional assignments of **generic arity vertices**. Projection may send several positions to the same graph vertex.

This establishes that the recursively lifted tuple is an actual typed substitution, not merely a tuple with the correct semantic endpoints. It also proves exact preservation of all higher raw boundaries.

Finally, projection along pi_W returns every original graph-edge label and positional vertex label, retains each head and destructor symbol, and commutes with the same substitution recursion. Hence projection of the lift returns the original raw term, not just an equivalent term.

Applying the construction in the full interval of P_w proves the exact unfolding theorem.

### 4. Deriving all-dimensional structural coherence

Let s,t be parallel n-terms with equal strict images. Their common 1-word is w. Apply exact unfolding in the same interval of P_w. We get parallel raw terms

\[
 \widetilde s,\widetilde t
\]

over the unmarked pasting context P_w. In dimension 1 both images are the full path w. In higher dimensions both images are the corresponding strict identity. Thus there is an identity strict (n+1)-cell between the two images.

R4's supplied FULL theorem gives a raw L term

\[
 \widetilde E:\widetilde s\Longrightarrow\widetilde t
\]

with precisely that identity image. It has global dimension at least 2, so §1.2 proves \(\widetilde E\) inv. Project along pi_w:

\[
 E:=\widetilde E[\pi_w]:s\Longrightarrow t.
\]

Typed substitution preserves the inv derivation and the strict identity image. The endpoints are literally s and t by exact unfolding. This proves the corollary.

### 5. What this removes, and what it does not remove

The result supplies higher coherent comparisons among any selected structural normalization pastes over an unmarked graph, including associator, unitor, inverse-destructor, and cancellation expressions. Each requested finite globular boundary can be filled, provided its terms use only those graph variables.

It does not say that a term with a native 2-variable can be unfolded onto a 1-path. In a path grid, the marked square tracks are native 2-variables. A correction that mixes one of those tracks with a structural normalizer is outside the theorem unless it is separately shown to lift to a pasting arity with that track as a globe. Hence this result strengthens the structural part of the normalization argument but does not by itself prove ELid_3 on the grid, nor full coherent HR with arbitrary object legs.

## Appendix C. R4: equality lifting for 2-terms when no 1-variable is marked


### Statement

Let C be an L context with **no `inv`-marked 1-variable**. Variables in dimension 2 and above may be marked. Interpret C in its free strict Gray-enriched category, strictly inverting the marked generators.

Throughout, raw head arities are the unmarked globular pasting arities of the base theory in R4 Section 1. Marks on a receiving context license substitutions and destructors; they do not change a raw head's generic arity or replace its side condition in the unlocalized free Gray category. An extension admitting new heads indexed by already localized marked arities would require a separately specified side condition and is not asserted here.

**Theorem.** If parallel L 2-terms s,t over C have equal strict Gray images, there is an L 3-term

\[
e:s\Longrightarrow t
\]

with an `inv` derivation and with image the identity 3-cell. Thus ELid₂(C) holds. Together with ELid₁ from `r4-low-dimensional-elid.md`, this gives prescribed-boundary FULL₃(C).

The proof uses only R4's rules and its supplied fullness on pasting contexts. It does not mark every mixed cell. Every mixed cell reversed in this proof has an invertible factor whose image is an identity.

This proof concerns ELid₂. The separate bicategorical-cover note proves ELid₃; neither bounded theorem supplies the unbounded composition coherence required by general HR.

### 1. Dimension and word conventions

A term of dimension at most 2 uses no variable of dimension greater than 2. In a coherence-case head, its boundary terms have smaller dimension and full support. In an operation-case head, no arity variable exceeds the dimension of its total Gray cell. The assertion then follows by induction, including the destructor cases. We may therefore discard declarations above dimension 2 for the present proof.

Let G be the context formed by the 0- and 1-variables of C. All its 1-variables are unmarked. Its strict interpretation is the free path category on its directed graph. A 1-term u has a finite edge word |u|. No inverses of graph edges occur: any derivably inv 1-term has the empty word, by the dimension-1 marking analysis in `r4-low-dimensional-elid.md`.

Fix a parenthesized L representative N(w) for each typed edge word w, including a fixed identity for an empty word. Retain the inv 2-normalizers

\[
\kappa_u:u\Rightarrow N(|u|)
\tag{1.1}
\]

constructed in that note. They have identity images and are terms over G. We do not require these normalizers to commute judgmentally with arbitrary substitution.

### 2. Structural 2-coherence by word unfolding

Here a **structural 2-term** means a 2-term over a context consisting only of unmarked 0- and 1-variables. It does not mean an arbitrary 2-term over C.

**Lemma 2.1.** Parallel structural 2-terms a,b over G admit an inv identity-image 3-comparison.

#### Proof: the exact unfolding

Every 2-term over G has an identity strict image. Its two 1-boundaries therefore have the same edge word

\[
w=e_1\cdots e_N.
\]

Let P_w be the linear pasting context with N distinct edges, one for each **position** of w. Its projection to G sends the edge at position i to e_i. Repeated edge labels or repeated vertex labels in w do not identify positions in P_w. For an empty word, P_w is the point.

A 1-expression whose word occupies positions p+1 through q lifts to P_w by retaining every head and destructor symbol and assigning its arguments to that interval. At a composition head, the lengths of the argument words determine the subdivision of [p,q]. An inv 1-term has an empty word and depends on one 0-variable, so its destructors lift at the single position p=q. This construction preserves the two 0-boundaries and returns the original raw expression after projection.

The construction also lifts a 2-term, preserving its two **raw 1-boundaries**:

1. A coherence-case 2-head has a path arity. The actual 1-arguments occupy consecutive subwords. Their prefix lengths assign every generic vertex to a definite position of P_w. Lift those arguments as above and retain the original coherence head.
2. An operation-case 2-head has exactly one positive hom-degree interval: its factor degrees sum to 1. That interval is a vertical string of generic 2-variables; every other interval is a 1-globe. Since the actual 2-arguments are structural, all the 1-arguments in the active interval have the same word. They therefore lift to the same subinterval of P_w. Lift the proper 2-arguments recursively and retain the original head. Their shared 1-boundaries are the same lifted expressions, so this gives an actual well-typed substitution.
3. For an inverse destructor on a 2-term, lift its argument and retain the destructor. Every 2-term over an unmarked path is derivably inv, by the marking induction in `r4-point-arity-theorem.md`; hence the lifted destructor is legal. A cancellation destructor on an inv 1-term lies over a point, and lifts there.

The recursion is on the finite term derivation. Compatibility with a shared 1-boundary is literal, not merely semantic: the lift of a 1-expression is determined by that expression and its assigned interval. Its recursive subdivisions are determined by word lengths. Substitution of a composition expression concatenates those subdivisions; it does not introduce a choice of a fresh position based on a variable's name. Consequently lifting a boundary after substituting the arguments gives exactly the boundary of the lifted term.

We obtain lifts a',b' over P_w. Because a,b have the same raw 1-boundaries, a',b' have the same lifted raw boundaries. Their images are the same identity 2-cell on the full path. Supplied FULL on P_w gives a 3-comparison with identity image. It is inv: every term of dimension at least 2 over an unmarked path is derivably inv. Project this comparison back to G. Its endpoints are exactly a,b, and its inv derivation and identity image are preserved. ∎

**Scope.** Only the dimension-2 unfolding just proved is used below. An all-dimensional unfolding theorem is not assumed.

### 3. The semantic 2-skeleton

For each pair of 0-vertices x,y, form a graph R(x,y):

- vertices are typed 1-words from x to y;
- for each context 2-generator α:u⇒v and each composable prefix word l and suffix word r, there is an edge

\[
(l,\alpha,r):l|u|r\longrightarrow l|v|r;
\]

- if α is marked, include the reverse edge, with the two inverse cancellation relations.

Take the free category on this graph with those marked edges inverted. Prefixing and suffixing words define strict commuting left and right actions of 1-words. These hom categories form the free **sesquicategory** on the context's 0-, 1-, and 2-generators, with the marked 2-generators inverted. Here sesquicategory means that 1-cells act on 2-cells separately by left and right whiskering; no interchange equation between two arbitrary 2-cells is imposed.

This is exactly the 2-skeleton of the strict Gray target. A mixed tensor atom with two positive hom-degree factors has global dimension at least 3. It therefore supplies a 3-cell between 2-routes, not an equality of those routes. The equations in dimension 2 are precisely vertical category laws and the separate, commuting whiskering actions. Higher generators and their strict inverses impose no additional 2-equations.

Call this sesquicategory S. Its 2-cells are reduced vertical words in the displayed whiskered generator edges. Distinct positions of the same generator remain distinct edges if their prefix or suffix words differ.

### 4. Work modulo the 3-comparisons that are actually available

For parallel 2-terms a,b, write a≈b when there is a finite zigzag of inv 3-terms with identity images between them. A zigzag can be composed to one inv 3-term: reverse a backward step by DES, and use the chosen vertical compositions. Thus proving ≈ proves the asserted form of ELid₂.

We use both cancellation orders for a chosen left inverse. These follow from DES; they are not additional equations. If an inv 2-term z has the DES inverses z^(-l), z^(-r), the dimension-shifted five-step inverse-uniqueness paste gives an inv identity-image 3-term z^(-l)⇒z^(-r). Whisker that comparison by z and compose it with ρ_z to obtain z;z^(-l)⇒id. The other order is λ_z. Both comparison directions are available by DES. Thus every cancellation below involving a chosen left inverse is witnessed by an inv identity-image 3-term.

This relation is stable under vertical composition of 2-terms and under 1-whiskering. Whisker each 3-witness, or insert it into one argument of a vertical composite. The required operation heads have the 3-witness as their top-dimensional input; OP-inv and INV-fac preserve its marking. Their images remain identities.

For a 2-term a:u⇒v define its normalized version

\[
\bar a:=(\kappa_u^{(-l)};a);\kappa_v
 :N(|u|)\Rightarrow N(|v|).
\tag{4.1}
\]

Let A have the same 0-vertices and 1-words as S. Its 2-cells from w to v are ≈-classes of L 2-terms N(w)⇒N(v).

Vertical composition is associative and unital in A. The required 3-comparisons are the ordinary single-hom associators and unitors on globular pasting arities. They are coherence-case heads and have identity images.

### 5. Exact normalized whiskering

For words l,w choose the structural comparison

\[
\mu_{l,w}:N(l);N(w)\Rightarrow N(lw)
\]

by (1.1). Define the left action on a:N(w)⇒N(v) by

\[
l\blacktriangleright[a]
=\bigl[\mu_{l,w}^{(-l)};
       (N(l)\triangleleft a);
       \mu_{l,v}\bigr].
\tag{5.1}
\]

Define the right action by the analogous formula with right whiskering.

These are strict commuting actions in A. The verification uses the following explicit available comparisons.

#### 5.1 Vertical functoriality

Whiskering preserves vertical composition and identities up to a coherence-case 3-head over a pasting arity with one active 2-dimensional hom interval and the fixed 1-leg. Expand two instances of (5.1); the two copies of the intermediate μ cancel using its DES cancellation. Reassociation then gives (5.1) applied to the composite. Every used 3-cell is inv and has identity image.

#### 5.2 Associativity, units, and left-right compatibility

Associator and unitor naturality for one 2-variable is a coherence-case 3-head over a path with one 2-globe. Both routes have equal Gray image because there is only one positive hom-degree factor. Any two structural 2-comparisons used to normalize the surrounding 1-words agree modulo ≈ by Lemma 2.1.

The action-associativity calculation additionally moves the structural 2-cell μ_(l,m) past the arbitrary 2-cell being acted on. Use the mixed interchanger χ(μ_(l,m),a) for this step. It is inv by INV-fac, and its strict image is an identity because μ_(l,m) has identity image. The same kind of slide is used when checking commutation of the left and right actions. Equivalently, perform the raw-term calculation of Section 5.3 first; that calculation uses only the congruence ≈, Lemma 2.1, and such mixed slides, not the action axioms being proved here. The resulting fusion equation reduces action associativity and left-right compatibility to the one-active-globe associator naturality and the structural comparisons already listed. Units require the analogous structural unitor calculation. This establishes the strict action equations without presupposing them.

#### 5.3 Fusion with a noncanonical 1-argument

Let l be an arbitrary raw 1-term and a:u⇒v an arbitrary 2-term. The two structural routes

\[
\kappa_{l;u},\qquad
(\kappa_l\triangleright u);
(N(|l|)\triangleleft\kappa_u);
\mu_{|l|,|u|}
\tag{5.2}
\]

have the same raw source and the same chosen canonical target. Lemma 2.1 compares them by an inv identity-image 3-term. The analogous comparison holds with v.

After substituting (5.2) into (4.1), move κ_l^(-l) past a using the mixed interchanger between

\[
(\kappa_l^{(-l)}\triangleright u);(l\triangleleft a)
\quad\text{and}\quad
(N(|l|)\triangleleft a);(\kappa_l^{(-l)}\triangleright v).
\tag{5.3}
\]

Their endpoints are both N(|l|);u and l;v. The interchanger is inv by INV-fac, since κ_l^(-l) is inv. Its strict image is an identity because the image of κ_l is an identity. DES therefore permits either direction. Cancel the remaining κ_l pairs and reassociate. The result is precisely

\[
[\overline{l\triangleleft a}]
 =|l|\blacktriangleright[\bar a].
\tag{5.4}
\]

The right-handed calculation is identical in form. Notice that a need not be invertible. The only mixed reversal used is against κ_l or κ_r, which is both marked and identity-image.

The same expansion with the intermediate κ cancels to show

\[
[\overline{a;b}]=[\bar a];[\bar b],
\qquad[\overline{1_u}]=1_{|u|}.
\tag{5.5}
\]

Equations (5.1)–(5.5) make A a sesquicategory and give exact fusion for the normalization of the elementary operations.

### 6. Reduction of arbitrary dimension-2 heads

A coherence-case 2-head, after substitution into C, is a structural 2-term over G: its arity has dimension at most 1. Hence its normalized class is an identity by Lemma 2.1.

For an operation-case 2-head c, write its pasting arity as a path of suspended factors. Exactly one factor has positive hom degree. It is a vertical string of 2-variables α₁,…,α_r; all other factors are 1-variables. Choose an elementary term E by whiskering each α_i by the fixed prefix and suffix 1-paths and then composing the resulting 2-terms vertically.

The strict image of E is the total 2-cell of the arity. Its weak 1-boundaries may differ from those prescribed for c. Use the dimension-1 identity-image normalizers, within the generic arity, to obtain inv 2-cells from c's source to E's source and from E's target to c's target. Paste them around E and call the result E_c. Thus c and E_c have exactly the same weak boundary and the same strict 2-image.

Both terms have full typed support: c has its identity substitution, and E uses every top 2-variable together with the surrounding 1-path variables. Therefore

\[
\eta_c:=\operatorname{coh}_{\Delta,\,c\to E_c}
                 [\operatorname{id}_\Delta]
\tag{6.1}
\]

is an admitted coherence-case 3-head, is inv, and has identity image. Choose it once for the raw head c. Its instances remain valid by ordinary substitution.

After any substitution into C, the boundary normalizers used in E_c are structural 2-terms over G. Their normalized classes are identities by Lemma 2.1. Equations (5.4)–(5.5) then identify the normalized class of E_c with the corresponding vertical word of normalized, whiskered argument 2-terms. Thus (6.1) reduces an arbitrary 2-operation head to the elementary sesquicategory operations without requiring naturality of a newly introduced normalizing cell.

### 7. Destructor cases and the free presentation

Send a context 2-generator α:u⇒v to [\bar α] in A. If α is marked, [\bar α] is invertible: κ_u, α, κ_v are inv, and DES supplies its inverse. The universal property of the free marked sesquicategory gives

\[
F:S\longrightarrow A.
\]

Strict interpretation gives π:A→S, and πF is the identity on the generating data.

We prove Fπ is the identity on A by induction on a raw 2-term:

- For a context variable, this is the definition of F.
- For a coherence-case head, its normalized class is an identity by Section 6.
- For an operation-case head, (6.1) and the fusion equations reduce the assertion to its proper 2-arguments.
- A cancellation destructor on a 1-term is structural over G, so Lemma 2.1 applies.
- For a left or right inverse destructor on an inv 2-term a, its two DES cancellation 3-terms become inverse equations in A, using (5.5). Left and right inverses in a category coincide. Consequently the normalized destructor is the categorical inverse of [\bar a]. The same is true in S. The induction hypothesis for a therefore proves the assertion for either destructor. Concretely, the inverse-uniqueness paste is the dimension-shifted five-step paste in `r4-low-dimensional-elid.md`, using only inv identity-image 3-cells.

These are all 2-term constructors. Hence Fπ=id_A, and A is isomorphic to S.

No marked 3-variable has been identified with an identity in this argument. Every generating comparison used for ≈ has its identity image checked explicitly: it is a coherence-case head, a DES cancellation, a composition/whiskering of identity-image comparisons, or the mixed cell (5.3) with an identity-image factor.

### 8. Conclusion and exact boundary

Let s,t:u⇒v be parallel 2-terms with equal strict images. The isomorphism A≅S gives

\[
[\bar s]=[\bar t].
\]

By the definition of ≈, this equality is witnessed by a finite zigzag of inv identity-image 3-terms. Compose that zigzag. Whisker the resulting 3-term by κ_u and κ_v^(-l), and cancel the added κ pairs using their DES 3-cancellations. This gives an inv identity-image 3-term with endpoints exactly s,t.

The prescribed-boundary lifting theorem in Part I of `gray-catt-relative-coherence-results.md`, with the inverse-generator additions already described for FULL₂, now gives FULL₃. A FULL₃ witness need not automatically be marked in a general context; the theorem above asserts marking for the identity-image equality comparisons it constructs.

The next equality problem, ELid₃ for parallel 3-terms with equal strict images, is proved separately in `r4-elid3-bicategorical-cover.md`. It requires the strict three-skeleton presentation and the mixed-atom prism in addition to the arguments here.

### 9. Marked lifting in dimension 3

Call a finite strict 3-expression **marked at its 3-generators** if each of its nonidentity 3-generators is either a marked context 3-generator (or its strict inverse), or a mixed Gray 3-generator with at least one 2-factor represented by an inv L term. The expression may use the strict compositions and whiskerings of these generators.

**Corollary 9.1.** Over a context with no marked 1-variable, a strict 3-expression marked at its 3-generators has an inv L lift at any prescribed parallel L 2-boundaries with the correct images.

Choose the marked native generators directly. Choose mixed generators using INV-fac, and strict inverse generators using DES. Compose these chosen terms following the finite strict expression. Whenever a weak 2-boundary disagrees with the required one, repair it with the inv identity-image 3-cell from the theorem. Repairs of lower boundaries use the inv 2-cells from ELid₁. The same bottom-up face-repair construction used for FULL₃ applies; every inserted top-dimensional term is inv. Its compositions and whiskerings remain inv by OP-inv and INV-fac. Thus the final exact-boundary lift is inv.

In particular, a strict invertible 2-cell in the free 2-skeleton has an inv L lift at prescribed boundaries: its reduced word uses only marked 2-generators, and the chosen word lift and ELid₁ repairs are inv. Therefore a mixed 3-generator with a strict invertible 2-factor satisfies the condition above.

### 10. A marking lemma for every dimension-2 head cylinder

The following elementary grading criterion will be useful. Let C have no marked 1-variable. Assign an integer r(x) to each 0-variable, with every context 1-variable having nondecreasing r. Suppose there is a fixed cut j such that every **unmarked** context 2-variable has 0-source x and 0-target y satisfying

\[
r(x)<j\le r(y),
\tag{10.1}
\]

and every context variable of dimension at least 3 is marked. Then every L term over C of dimension at least 3 is derivably inv.

Here is the complete induction, ordered first by dimension and then by the size of the finite term derivation; this permits an argument of the same dimension when it is a proper subderivation. First, every 1-term has nondecreasing r, since its strict image is a word in the context's 1-variables and an inv 1-term has empty word. Second, every 2-term either is derivably inv or its 0-endpoints straddle the cut (10.1). For a variable this is the hypothesis. Coherence heads and destructor terms are inv. A 2-operation has one active hom interval. If all its active 2-arguments are inv, OP-inv applies; otherwise one proper 2-argument straddles the cut by induction. The surrounding 1-arguments have nondecreasing r, so the whole term straddles the cut.

Now consider a top tensor generator of an operation of dimension d≥3. If it has a positive hom-degree factor at least 2, the substituted argument has dimension at least 3 and is inv by induction. Otherwise all its positive factors have hom degree 1. There are at least two of them because their degrees sum to d−1. Two such 2-factors cannot both straddle the same cut: the 0-target rank of the first would be at least j, while the 0-source rank of the second would have to be less than j. Any intervening degree-zero factors form a nondecreasing 1-path, so the first rank is at most the second. This is a contradiction. Thus at least one factor is inv. INV-fac applies to every top generator, then OP-inv applies to the head. Native variables, coherence heads, and destructors satisfy the marking assertion directly. This proves the induction.

For an operation head of dimension 2, the arity has exactly one active hom interval, a vertical string of 2-variables, with 1-paths on either side. In C_str(Δ), give x_i^- and x_i^+ the original outer path index i. The h_(x_i) have constant rank; the two copies of every original 1-variable increase rank by 1. The only unmarked 2-variables are the two copies of the original active 2-variables, all of which cross the same cut. The track 2-variables are marked, and the only native 3-variables are the marked tracks of original 2-variables. The criterion applies.

For a coherence head of dimension 2, Δ is a path and all context 2-variables of C_str(Δ) are marked. The same induction applies without needing a cut. Consequently:

**Corollary 10.2.** For the strong cylinder of any dimension-2 head arity, every L term of dimension at least 3 is derivably inv. In particular, every FULL₃ lift over that cylinder is inv.

### 11. Pointwise tracks for all dimension-2 heads

Choose the dimension-1 boundary tracks by the standard path-word construction supplied in R4 Section 3, using the same fixed bracketing and generic endpoint connectors. Their strict images are the usual strict path-cylinder tracks.

**Corollary 11.1.** For every admitted dimension-2 head c with an unmarked generic arity, as in the base theory, its exact track type T(c), formed using those dimension-1 boundary tracks, has an inv L inhabitant. Choose it once at the generic strong cylinder; its instances then commute strictly with substitution.

The no-marked-1 hypothesis holds for C_str(Δ), so FULL₃ is available. R4 supplies the strict semantic cylinder cell, and the selected proper-boundary tracks have its prescribed strict boundary. FULL₃ lifts that strict cell to the exact weak type T(c). Corollary 10.2 marks the resulting lift. A fixed generic term is stable under substitution by the substitution rule; this statement does not assert that rerunning the selection algorithm after substitution produces the same raw term.

For a coherence-case 2-head, its strict 2-image is an identity. The two 2-boundaries of T(c) have the same strict image, and ELid₂ itself gives the desired inv 3-track. For an operation-case 2-head, the strict track can alternatively be written by taking the vertical composites and fixed-path whiskerings of the marked 3-tracks of the active 2-variables, with mixed 3-cells against the marked 2-tracks of the varying 1-paths. Corollary 9.1 also lifts this expression. No reversal of a mixed cell with two unmarked factors is required.

This is pointwise head reification in dimension 2, with generic-instance substitution stability. It does not supply the unbounded higher comparisons for composable cylinders required by full HR, and therefore does not settle R4 Q3.

## Appendix D. R4: a rank-span criterion for the least invertibility judgment


This is a syntactic marking theorem. It does not assert equality lifting or fullness. In particular, marking every sufficiently high-dimensional term does not make all parallel high-dimensional terms connected.

### 1. Hypotheses and statement

Let C be an L context with no marked 1-variable. Assign each 0-variable x an integer rank r(x). Assume:

1. Every context 1-variable f:x→y satisfies r(x)≤r(y).
2. Every **unmarked** context variable a of dimension m≥2 has 0-source x and 0-target y satisfying

   \[
   r(y)-r(x)\ge m-1.
   \tag{1.1}
   \]

There is no restriction on the rank span of marked variables of dimension at least 2. For a positive-dimensional term t, write

\[
\operatorname{span}(t)=r(t_0^+)-r(t_0^-).
\]

**Theorem.** Every 1-term has nonnegative span. For every L term t of dimension d≥2,

\[
\operatorname{span}(t)<d-1
\quad\Longrightarrow\quad C\vdash t\;\mathsf{inv}.
\tag{1.2}
\]

If all ranks lie in an interval of length R, every term of dimension at least R+2 is therefore derivably `inv`.

The statement concerns the least judgment generated by R4's mark, COH-inv, OP-inv, INV-fac, INV-obj, DES, and DES-inv rules. It does not infer that judgment merely from semantic invertibility or from a postfixed class.

### 2. The dimension-1 part

Every derivably inv 1-term has span zero. Prove this jointly with the nonnegative-span statement by induction on term and marking derivations.

- A context 1-variable has nonnegative span by hypothesis. There is no marked 1-variable.
- A coherence-case 1-head has point arity, so its two 0-boundaries agree and its span is zero.
- A dimension-1 operation is a path composite. Its span is the sum of the spans of its argument 1-terms, hence is nonnegative.
- INV-fac has no dimension-1 conclusion. INV-obj and OP-inv can mark a dimension-1 operation only using inv 1-arguments throughout its zero-degree tensor factors; their spans are zero, so the composite has span zero.
- A 1-dimensional destructor is an inverse of a derivably inv 1-term. Its argument has span zero; reversing its two 0-boundaries therefore still gives span zero. DES-inv marks the inverse.

Cancellation destructors have dimension at least 2. This exhausts the dimension-1 constructors and marking rules.

It follows that every positive-dimensional term has nonnegative span: its iterated 1-source is a 1-term with the same 0-source and 0-target.

### 3. Positive induction in higher dimension

We prove (1.2) by induction on dimension and, within one dimension, on the finite term derivation. The latter order covers a same-dimensional proper substitution argument. The proof does not argue by negating the least marking judgment.

For a context variable, (1.1) excludes an unmarked variable from the strict inequality in (1.2). A marked variable is inv by the mark rule.

Coherence-case heads are inv by COH-inv. Inverse destructors are inv by DES-inv and cancellation destructors by DES. These cases do not require the span inequality.

Consider a dimension-d operation-case instance

\[
t=\operatorname{coh}_{P,B}[\sigma],
\qquad \operatorname{span}(t)<d-1.
\]

Fix a top-dimensional tensor generator of the Gray unfolding of P, with factor hom degrees

\[
g=x_1\otimes\cdots\otimes x_k,
\qquad d_1+\cdots+d_k=d-1.
\tag{3.1}
\]

Its actual factors \(x_i[\sigma]\) have global dimensions \(d_i+1\), and lie on consecutive outer intervals. The 0-endpoint spans therefore add:

\[
\sum_i\operatorname{span}(x_i[\sigma])
=\operatorname{span}(t).
\tag{3.2}
\]

Every summand is nonnegative, including the summands with d_i=0. Equations (3.1)–(3.2) and the strict span bound imply that some positive-degree factor satisfies

\[
d_i\ge1,
\qquad \operatorname{span}(x_i[\sigma])<d_i.
\tag{3.3}
\]

Its argument is a proper substitution argument of dimension d_i+1≤d. The induction hypothesis supplies an `inv` derivation for that argument. INV-fac consequently marks g[σ].

The reasoning applies separately to **every** top-dimensional tensor generator g. OP-inv now marks t. This completes the positive induction.

### 4. Application to strong cylinders

First let a non-point globular pasting arity decompose as

\[
\Delta=\Sigma\Theta_1\vee\cdots\vee\Sigma\Theta_k,
\]

with outer objects x₀,…,x_k. Put

\[
R_i=\sum_{j=1}^{i}\dim\Theta_j,
\qquad r(x_i^-)=r(x_i^+)=R_i.
\tag{4.1}
\]

In C_str(Δ), each object leg h_(x_i) has span zero. Each endpoint copy of an original 1-variable has nonnegative span. No 1-variable is marked.

An endpoint m-variable in the i-th hom interval has

\[
m-1\le\dim\Theta_i
=R_i-R_{i-1}.
\]

Thus every unmarked endpoint variable satisfies (1.1). All added positive-dimensional cylinder tracks are marked, so they need no rank-span condition. The theorem applies with

\[
R=\sum_i\dim\Theta_i=\dim\tau_\Delta-1.
\]

**Corollary.** Every L term over C_str(Δ) of dimension at least

\[
\dim\tau_\Delta+1
\tag{4.2}
\]

is derivably inv.

For the point arity Δ=D⁰, use rank zero for its two endpoint objects. Its cylinder is the one-arrow path, so the theorem marks every term of dimension at least 2. It does not mark the arbitrary 1-leg. A formula covering both the point and non-point cases is the threshold

\[
\max\{2,\dim\tau_\Delta+1\}.
\tag{4.3}
\]

For a finite string of such cylinders, give every copy of x_i the same rank R_i. The additional legs have span zero and the positive tracks are marked. The identical conclusion follows. It also holds after adjoining further marked comparison variables with well-typed boundaries, provided no marked 1-variable is added.

### 5. The coherence-head threshold caveat

For an operation-case head of positive dimension d, its arity's total Gray cell has dimension d. Thus every possible d+1 track term over its strong cylinder is automatically marked once a term of the required type has been constructed.

For a coherence-case head, the total Gray dimension of its arity can exceed the dimension of the head. For example, take the outer wedge of k two-globes. A full-support 2-route can pass through their k 2-generators, and its identity is a coherence-case 3-head. The arity's total Gray cell has dimension k+1. The automatic marking threshold from this theorem is k+2, not 4.

Consequently the theorem must be stated with \(\dim\tau_\Delta\). Replacing that quantity by the dimension of an arbitrary coherence-case head would be false as an inference from this proof.

### 6. Relation to the unresolved equality problem

For the mixed global-3 atom, Δ=D²∨₀D² and the threshold is 4. This agrees with the explicit marked 4-prism in `r4-atomic-prisms-lowdim.md`.

The criterion does not prove that two distinct marked cells admit a higher comparison. The multiple-face gluing counterexample in `r4-q2-analysis.md` already has pervasive higher invertibility while still failing relative fullness. A proof for strong cylinders still needs the required exact-boundary comparison terms, not just their markings.

## Appendix E. R4: finite local prisms for the first mixed atom


This note proves a bounded local construction. It does **not** prove coherent HR, its unbounded composition comparisons, or the whole of R4 Q3. It supplies an explicit marked prism for the mixed atom of global dimension 3, and records the elementary varying-whisker construction used in it. The proof uses R4's actual `inv` judgment, including DES and DES-inv. It never invokes fullness on a cylinder context.

All compositions are in diagrammatic order: `s;t` means first `s`, then `t`. Juxtaposition in the route tables denotes outer whiskering by the displayed 1-arrows. The route tables suppress associators only to record their 2-cell incidence. Section 2 specifies the raw structural heads used to translate each entry to an actual term; no associativity equation is treated as definitional.

### 1. Orientation and scope

Write the positive directed mixed atom in the convention

\[
\chi(\alpha,\beta):
 (F\beta);(\alpha Q)
 \Longrightarrow
 (\alpha P);(G\beta),
\tag{1.1}
\]

where \(\alpha:F\Rightarrow G\) and \(\beta:P\Rightarrow Q\) are outer-composable 2-cells. This is the sign obtained from

\[
\partial(\alpha\otimes\beta)
=G\otimes\beta-F\otimes\beta
 -\alpha\otimes Q+\alpha\otimes P.
\]

If the fixed Gray convention uses the opposite orientation, reflect the entire construction in the 3-direction. Its only reversed endpoint atom is then the positively oriented atom of that convention; all other reversed 3-cells in the construction have `inv` derivations. One must not apply DES to either endpoint atom merely to change a tensor convention.

The conclusion concerns the chosen atom (1.1), with its displayed binary boundary expressions and the boundary-track constructions below. An arbitrary operation head with that strict image still needs the normalization-and-fusion argument stated separately in `r4-atomic-normalization-reduction.md`. This note does not claim that an arbitrary choice of previously constructed boundary tracks is interchangeable with the chosen tracks.

### 2. The finite structural head families used in the paste

Fix binary 1-composition, binary vertical composition in every dimension, identities, and one-sided whiskerings. Fix the associator and unitor heads, and a left bracketing for every finite list. The following are **individual generic head families**, not an assumed coherence theorem on an arbitrary context.

1. **One-factor associator naturality.** A single 2-globe inserted in a path of 1-globes gives the usual 3-comparison for moving an associator or a unitor past its 2-cell. The two endpoint 2-terms have equal Gray images and full typed support. Thus the required comparison is a coherence-case 3-head and is `inv`. Replacing that 2-globe by a 3-globe gives the corresponding 4-comparison for these selected structural 3-terms.

2. **Whiskering compositors.** A vertical string of two 2-globes with a fixed outer 1-leg gives a coherence-case 3-head comparing whiskering of their vertical composite with the vertical composite of their whiskerings. The analogous head for identities is available over one 1-globe and the fixed leg. These heads are `inv`. Their compatibility with a 3-variable is a coherence-case 4-head on the corresponding pasting arity.

3. **Right subdivision of \(\chi\).** Put one 2-globe to the left of a vertical string of two 2-globes. There is a coherence-case 4-head comparing \(\chi(\alpha,\beta;\gamma)\) with the two-step positive interchange paste. Its boundary includes the selected whiskering compositors and vertical associators from the preceding items. The two 3-images agree by the defining composition law of the strict Gray tensor. Each endpoint uses all three generic 2-cells, so it has full typed support. The comparison is therefore a directly admitted `inv` head.

4. **Left subdivision of \(\chi\).** The same construction on a vertical string of two 2-globes followed by one 2-globe compares \(\chi(\alpha;\alpha',\beta)\) with the positive two-step paste. It is a directly admitted `inv` coherence-case 4-head.

5. **Balancing and external whiskering.** On the pasting arities
   \(D^2\vee_0D^1\vee_0D^2\),
   \(D^2\vee_0D^2\vee_0D^1\), and
   \(D^1\vee_0D^2\vee_0D^2\), compare the expressions obtained by assigning the fixed 1-leg to either neighboring factor, or by whiskering the mixed atom externally. First pad the 2-boundaries with the selected associator-naturality 3-heads from item 1. The resulting parallel 3-terms have the same tensor image and full support. Their direct coherence-case 4-head is `inv`.

6. **Rebracketing and independent 3-steps.** Vertical associators and unitors in each dimension have single-hom pasting arities. So does the inner interchange comparison between two 3-steps acting on disjoint factors of a vertical 2-word. Since a single outer hom has the ordinary strict \(\omega\)-category image, both orders have the same image. The resulting 4-head is a coherence-case head and is `inv`.

The definitions are well founded. First select the 1-compositions and 2-associators; then the 3-heads in items 1, 2 and 6; then the 4-heads with those already chosen terms in their boundaries. For each head, write its source and target with the same literal external boundary and the chosen bracketing. This is achieved using the displayed lower-dimensional associators and compositors, before applying the coherence rule. No 4-head is used to establish its own boundary.

Every application below is an ordinary typed substitution into one of these pasting arities. The actual argument for a generic 1- or 2-variable may be a compound term. For example, applying a mixed atom to a 3-cell with source \((\beta_0K);q\) treats that entire 2-term as one generic source variable. Item 3 subsequently subdivides that particular binary composite. It does not assume that the whole cylinder is a pasting context.

#### 2.1 The right-subdivision head at its literal type

Its genuine pasting arity is

\[
P=(x,y,z;\ f,g:x\to y;\ \alpha:f\Rightarrow g;
             \ p,q,r:y\to z;\ \beta:p\Rightarrow q;
             \ \gamma:q\Rightarrow r).
\tag{2.1}
\]

It is the outer wedge of one 2-globe with a vertical pair of 2-globes. Let

\[
D_f:f\triangleleft(\beta;\gamma)
\Longrightarrow(f\triangleleft\beta);(f\triangleleft\gamma)
\]

be the chosen coherence-case whiskering compositor, and define \(D_g\) likewise. Let \(a_{b,c,d}:(b;c);d\Rightarrow b;(c;d)\) denote the chosen associator 3-head for vertical composition of 2-cells. Here \(\triangleleft_1,\triangleright_1\) whisker a 3-cell by a 2-cell under that vertical composition.

Define \(R_{\alpha;\beta,\gamma}\) to be the following **seven-step 3-paste**, with one fixed bracketing of the seven 3-steps:

\[
\begin{aligned}
&(D_f\triangleright_1(\alpha\triangleright r));\\
&a_{f\triangleleft\beta,\ f\triangleleft\gamma,\ \alpha\triangleright r};\\
&((f\triangleleft\beta)\triangleleft_1\chi(\alpha,\gamma));\\
&a^{-l}_{f\triangleleft\beta,\ \alpha\triangleright q,\ g\triangleleft\gamma};\\
&(\chi(\alpha,\beta)\triangleright_1(g\triangleleft\gamma));\\
&a_{\alpha\triangleright p,\ g\triangleleft\beta,\ g\triangleleft\gamma};\\
&((\alpha\triangleright p)\triangleleft_1D_g^{-l}).
\end{aligned}
\tag{2.2}
\]

Its raw source is exactly

\[
(f\triangleleft(\beta;\gamma));(\alpha\triangleright r),
\]

and its raw target is exactly

\[
(\alpha\triangleright p);(g\triangleleft(\beta;\gamma)).
\]

Those are also the literal boundaries of \(\chi(\alpha,\beta;\gamma)\) under the chosen definition (1.1). Consequently the required right-subdivision comparison is the single head

\[
\operatorname{coh}_{P,\,
 \chi(\alpha,\beta;\gamma)\to R_{\alpha;\beta,\gamma}}
 [\operatorname{id}_P].
\tag{2.3}
\]

The tensor subdivision identity gives equality of its strict 3-images; both sides use \(\alpha,\beta,\gamma\) and hence every variable of P through typed dependency. Thus (2.3) is coherence-case and `inv`. Its construction used no boundary rectification over a cylinder.

The left-subdivision head is equally explicit. For \(\alpha:f\Rightarrow g\), \(\alpha':g\Rightarrow h\), \(\beta:p\Rightarrow q\), write
\(E_r:(\alpha;\alpha')\triangleright r\Rightarrow
(\alpha\triangleright r);(\alpha'\triangleright r)\), for \(r=p,q\).
The source and target of \(\chi(\alpha;\alpha',\beta)\) are joined by the seven-step paste

\[
\begin{aligned}
&((f\triangleleft\beta)\triangleleft_1E_q);\\
&a^{-l}_{f\triangleleft\beta,\alpha\triangleright q,\alpha'\triangleright q};\\
&(\chi(\alpha,\beta)\triangleright_1(\alpha'\triangleright q));\\
&a_{\alpha\triangleright p,g\triangleleft\beta,\alpha'\triangleright q};\\
&((\alpha\triangleright p)\triangleleft_1\chi(\alpha',\beta));\\
&a^{-l}_{\alpha\triangleright p,\alpha'\triangleright p,h\triangleleft\beta};\\
&(E_p^{-l}\triangleright_1(h\triangleleft\beta)).
\end{aligned}
\tag{2.4}
\]

The direct coherence-case 4-head between the mixed atom and (2.4) has the pasting arity consisting of that vertical pair followed by the single \(\beta\)-globe.

### 3. An exact varying right-whisker track

Take endpoint data

\[
\alpha_i:F_i\Rightarrow G_i:X_i\to Y_i,
\qquad P_i:Y_i\to Z_i\quad(i=0,1),
\]

and outer legs \(H:X_0\to X_1\), \(J:Y_0\to Y_1\), \(K:Z_0\to Z_1\). Let the following tracks be marked:

\[
f:F_0;J\Rightarrow H;F_1,\qquad
g:G_0;J\Rightarrow H;G_1,\qquad
p:P_0;K\Rightarrow J;P_1,
\]

\[
A:(\alpha_0\triangleright J);g
  \Longrightarrow f;(H\triangleleft\alpha_1).
\tag{3.1}
\]

For a pair \((F,P)\), choose its composite 1-track literally as the five-step 2-paste

\[
\begin{aligned}
(F_0;P_0);K
&\xRightarrow{a}F_0;(P_0;K)\\
&\xRightarrow{F_0\triangleleft p}F_0;(J;P_1)\\
&\xRightarrow{a^{-l}}(F_0;J);P_1\\
&\xRightarrow{f\triangleright P_1}(H;F_1);P_1\\
&\xRightarrow{a}H;(F_1;P_1).
\end{aligned}
\tag{3.2}
\]

Call it \(R_{F,P}\). Every step, and therefore the composite, is `inv`.

There is an `inv` 3-track

\[
((\alpha_0\triangleright P_0)\triangleright K);R_{G,P}
\quad\Longrightarrow\quad
R_{F,P};(H\triangleleft(\alpha_1\triangleright P_1)).
\tag{3.3}
\]

Its seven local steps are as follows; fixed prefixes and suffixes are whiskered onto each step.

1. Use the associator-naturality 3-head to move \(\alpha_0\) past the first associator in (3.2), giving \(\alpha_0\triangleright(P_0;K)\).
2. Use the reverse of the positive atom \(\chi(\alpha_0,p)\) to replace
   \((\alpha_0\triangleright(P_0;K));(G_0\triangleleft p)\)
   by
   \((F_0\triangleleft p);(\alpha_0\triangleright(J;P_1))\).
   Its reverse is legal because \(p\) is marked, so INV-fac marks the atom and DES supplies its reverse.
3. Use associator naturality to move the inverse associator of (3.2) past \(\alpha_0\), expressing its remaining step as
   \((\alpha_0\triangleright J)\triangleright P_1\).
4. Use the fixed-whiskering compositor to combine
   \(((\alpha_0\triangleright J)\triangleright P_1);(g\triangleright P_1)\)
   into
   \(((\alpha_0\triangleright J);g)\triangleright P_1\).
5. Apply \(A\triangleright P_1\).
6. Use the reverse fixed-whiskering compositor to expand
   \((f;(H\triangleleft\alpha_1))\triangleright P_1\).
7. Use associator naturality at \(\alpha_1\) to move the last associator to the position prescribed by the right side of (3.3).

All seven steps have `inv` derivations: item 2 by INV-fac and DES, item 5 by INV-fac, and the remaining steps by COH-inv. Their raw source and target are exactly (3.3), using the bracketings in (3.2). The mirrored construction gives varying left whiskering.

For a 3-variable \(M:\alpha\Rightarrow\alpha'\), the comparison between these two seven-step pastes can be constructed locally: the structural steps use the 4-heads of Section 2; the mixed step uses \(\chi(M_0,p)\), marked because \(p\) is marked; and the central step uses the given 4-track of \(M\), whiskered by \(P_1\). This statement only varies that one 3-variable while its proper boundaries and the tracks \(f,g,p\) remain fixed. It is not a naturality theorem for every structural 3-head under arbitrary variation of its whole arity.

### 4. Data for the mixed global-3 atom

Now add \(Q_i:Y_i\to Z_i\) and \(\beta_i:P_i\Rightarrow Q_i\). Besides the tracks in Section 3, let

\[
q:Q_0;K\Rightarrow J;Q_1
\]

be marked and let

\[
B:(\beta_0\triangleright K);q
  \Longrightarrow p;(J\triangleleft\beta_1)
\tag{4.1}
\]

be marked. These are precisely the strong-cylinder variables for the arity \(D^2\vee_0D^2\).

Set

\[
u_i=(\alpha_i\triangleright P_i);(G_i\triangleleft\beta_i),
\qquad
v_i=(F_i\triangleleft\beta_i);(\alpha_i\triangleright Q_i),
\]

so the endpoint atoms are

\[
\chi_i:v_i\Longrightarrow u_i.
\tag{4.2}
\]

Choose the composite 1-tracks by (3.2). Form the boundary tracks of \(u\) and \(v\) from the varying-whiskering constructions and vertical composition. After one comparison of independent 3-steps, if needed, their marked route words are

\[
R_u=
G_0B;
\chi(\alpha_0,p)^{-l};
\chi(g,\beta_1);
AP_1,
\tag{4.3}
\]

\[
R_v=
\chi(\alpha_0,q)^{-l};
F_0B;
AQ_1;
\chi(f,\beta_1).
\tag{4.4}
\]

All four entries of either route are `inv`. In particular, the mixed atoms against \(p,q,f,g\) each have a marked factor. The route notation includes the fixed 2-prefix and 2-suffix specified in the table below; Section 2 supplies all rebracketing comparisons.

The desired track of (4.2) is an `inv` 4-cell between the two 3-routes

\[
S=(\chi_0K);R_u,
\qquad
T=R_v;(H\chi_1).
\tag{4.5}
\]

The first \(\chi_0K\) is additionally whiskered along the composite 1-track \(R_{G,Q}\) at the 2-level, and the last \(H\chi_1\) along \(R_{F,P}\). Thus their actual common boundary is the standard cylinder boundary of \(\chi\), rather than a composition between mismatched types.

### 5. Complete incidence table

After the structural expansions of Section 2, the common source 2-word is

\[
[F_0\beta_0K,\ \alpha_0Q_0K,\ G_0q,\ gQ_1].
\tag{5.1}
\]

The common target is

\[
[F_0p,\ fP_1,\ H\alpha_1P_1,\ HG_1\beta_1].
\tag{5.2}
\]

Every row lists the **entire** 2-word after the indicated 3-step, including the unchanged prefix and suffix.

| Route S step | Resulting 2-word |
|---|---|
| \(\chi_0K\) | \([\alpha_0P_0K,\ G_0\beta_0K,\ G_0q,\ gQ_1]\) |
| \(G_0B\) | \([\alpha_0P_0K,\ G_0p,\ G_0J\beta_1,\ gQ_1]\) |
| \(\chi(\alpha_0,p)^{-l}\) | \([F_0p,\ \alpha_0JP_1,\ G_0J\beta_1,\ gQ_1]\) |
| \(\chi(g,\beta_1)\) | \([F_0p,\ \alpha_0JP_1,\ gP_1,\ HG_1\beta_1]\) |
| \(AP_1\) | \([F_0p,\ fP_1,\ H\alpha_1P_1,\ HG_1\beta_1]\) |

| Route T step | Resulting 2-word |
|---|---|
| \(\chi(\alpha_0,q)^{-l}\) | \([F_0\beta_0K,\ F_0q,\ \alpha_0JQ_1,\ gQ_1]\) |
| \(F_0B\) | \([F_0p,\ F_0J\beta_1,\ \alpha_0JQ_1,\ gQ_1]\) |
| \(AQ_1\) | \([F_0p,\ F_0J\beta_1,\ fQ_1,\ H\alpha_1Q_1]\) |
| \(\chi(f,\beta_1)\) | \([F_0p,\ fP_1,\ HF_1\beta_1,\ H\alpha_1Q_1]\) |
| \(H\chi_1\) | \([F_0p,\ fP_1,\ H\alpha_1P_1,\ HG_1\beta_1]\) |

### 6. The two 4-dimensional steps

Let

\[
C=\chi(\alpha_0J,\beta_1),
\tag{6.1}
\]

with the balancing 4-comparison identifying its chosen padded expression with the corresponding \(\chi(\alpha_0,J\beta_1)\) expression. The atom \(C\) need not be marked. It will never be reversed.

#### 6.1 Slide through B

Apply the mixed 4-atom \(\chi(\alpha_0,B)\). Its pasting arity is \(D^2\vee_0D^3\). It is marked by INV-fac because \(B\) is marked, so either orientation is available through DES.

More explicitly, for generic \(\alpha:f\Rightarrow g\) and \(B:b_s\Rightarrow b_t\), with \(b_s,b_t:p\Rightarrow q\), choose this operation-case head to have source

\[
((f\triangleleft B)\triangleright_1(\alpha\triangleright q));
\chi(\alpha,b_t)
\]

and target

\[
\chi(\alpha,b_s);
((\alpha\triangleright p)\triangleleft_1(g\triangleleft B)).
\tag{6.0}
\]

The two 3-terms have literally the same 2-boundary. Their Gray images are the negative and positive boundary of the tensor atom of hom degrees \((1,2)\), so this is an admitted operation-case head before any cylinder substitution.

Expand its two interchange faces using right subdivision. Write

\[
b_s=(\beta_0K);q,
\qquad b_t=p;(J\beta_1).
\]

The atom gives, after the named balancing comparisons,

\[
F_0B;C;\chi(\alpha_0,p)
\quad\Longleftrightarrow\quad
\chi(\alpha_0,q);\chi_0K;G_0B.
\tag{6.2}
\]

This is the positive right-subdivision order: the later factor crosses first. Every arrow denoted by \(\Longleftrightarrow\) is a specific finite marked 4-paste, not an asserted equation.

Whisker (6.2) by \(\chi(\alpha_0,q)^{-l}\) on the left and by \(\chi(\alpha_0,p)^{-l}\) on the right. Use the DES cancellations and, where a left destructor occurs in the other cancellation order, the usual inverse-uniqueness paste. These atoms are marked because \(p,q\) are marked. The resulting marked 4-paste is

\[
\chi_0K;G_0B;\chi(\alpha_0,p)^{-l}
\quad\Longleftrightarrow\quad
\chi(\alpha_0,q)^{-l};F_0B;C.
\tag{6.3}
\]

It replaces the first three steps of S by the first two steps of T followed by C. Its common word after those first two T-steps is exactly the second row of the T-table.

#### 6.2 Slide through A

Apply the mixed 4-atom \(\chi(A,\beta_1)\), whose arity is \(D^3\vee_0D^2\). It is marked because \(A\) is marked.

Write

\[
a_s=(\alpha_0J);g,
\qquad a_t=f;(H\alpha_1).
\]

Expand its interchange faces using left subdivision. The two positive subdivision orders are

\[
\chi(a_s,\beta_1)=C;\chi(g,\beta_1),
\qquad
\chi(a_t,\beta_1)=\chi(f,\beta_1);H\chi_1,
\]

where the displayed equals signs here denote the selected subdivision 4-comparisons. Thus the mixed atom, together with those comparisons, gives a marked 4-paste

\[
C;\chi(g,\beta_1);AP_1
\quad\Longleftrightarrow\quad
AQ_1;\chi(f,\beta_1);H\chi_1.
\tag{6.4}
\]

No cancellation of C, \(\chi_0\), or \(\chi_1\) occurs. Prefix (6.4) by the first two T-steps and combine it with (6.3). This is the required marked 4-cell from S to T.

### 7. Why the construction has exact raw boundaries

The route table alone proves only incidence. The raw proof is the composition of these specific items:

1. Expand the composite 1-tracks using (3.2), retaining their associator 2-steps.
2. Expand the two composite 2-tracks using the seven-step paste (3.3) and its left-handed counterpart. Whiskering compositors translate \((u_i\triangleright K)\) and \((H\triangleleft u_i)\) to the selected word bracketings. Their boundaries are the literal source and target of these pastes.
3. If the vertical-composition construction performs the two independent middle 3-steps in the other order, use the single-hom inner interchange 4-head from Section 2.6. This gives exactly (4.3) and (4.4).
4. Apply the operation-case 4-heads \(\chi(\alpha_0,B)\) and \(\chi(A,\beta_1)\) by ordinary substitution. Their generic 2-faces are substituted by the actual displayed source and target 2-terms of A and B.
5. Replace their composite-factor faces by the right- and left-subdivision 4-heads. Use the balancing 4-heads to move K outside the first endpoint atom and H outside the second, and J between the two factors of C.
6. Reassociate vertical 3-pastes using the chosen single-hom 4-associators, and insert the specified DES cancellation 4-cells in (6.3).

All 4-heads in this list have pasting arities explicitly listed in Section 2 or are the two displayed mixed atoms. No new coherence rule over the strong cylinder is used. Each local replacement has already matched raw source and target because its generic type includes the fixed lower structural terms. Choose the source and target 2-word normalization 3-cells once, and use those same literal terms for both S and T. Conjugating the 4-paste by those marked 3-normalizers and cancelling their inverse pairs returns the final 4-term to the literal boundary (4.5). Choosing two unrelated normalizers and asserting that they agree would not be a valid substitute for this step.

Every resulting 4-term has an `inv` derivation. This is stronger than showing it lies in a postfixed class of weakly invertible terms. In particular, it can subsequently be substituted for a marked track variable.

### 8. What remains

The construction supplies a finite local answer for the first atom with two positive hom-degree factors. It isolates the precise allowed source of reversals: the tracks A, B, f, g, p, q, and the coherence-case structural terms. The endpoint atoms may stay directed.

It does not establish the comparison between this chosen 4-track and the paste for two successive cylinders, nor their higher comparisons. Those require one further dimension of prism data and then an unbounded coherence argument. It also does not prove the exact-boundary atomic realization and normalization-fusion hypotheses for arbitrary dimension-3 heads. Those are separate from the local construction above.

The companion checker `verify_r4_atomic_prism.py` checks every typed 2-word in the two route tables and the common intermediate path used in (6.3)–(6.4). It is an incidence checker, not an implementation of L's type checker or a proof of the unbounded coherence assertion.

## Appendix F. Fixed-object path transformations: an all-dimensional strict skeleton and its pasting-context lifts


### Scope

This note treats the following restricted presentation of path transformations:

\[
 x_0,\ldots,x_m,\qquad
 f_{i,r}:x_{i-1}\to x_i\quad(0\le r\le k),
\]

\[
 a_{i,r}:f_{i,r-1}\Rightarrow f_{i,r}
 \quad(1\le r\le k),
\]

where every a_(i,r) is marked inv. Thus the objects are fixed and the tracks have globular boundaries. The arbitrary object legs of R4 are absent. This is a strict subcase of the geometric problem, not a proof for arbitrary strong cylinders.

Write P_k for the ordinary k-arrow path, and let

\[
 P_{m,k}=\Sigma P_k\vee\cdots\vee\Sigma P_k
 \quad\text{(m factors)}.
\tag{1}
\]

The unmarked version of this entire stack is a globular pasting context. The mark-forgetting operation in this sentence is used only to construct terms; the final terms are read over its marked version.

There are two completed statements below:

1. An explicit, substitution-natural strict Gray skeleton supplies direct tracks, composition comparisons, and their higher coherences in all dimensions.
2. Whenever a coherence boundary is written with exact weak endpoints over P_(m,k), the supplied pasting-context FULL theorem lifts the corresponding skeleton cell. Every such lift of global dimension at least 2 is inv after the track variables are marked. All boundary corrections also remain over P_(m,k), so this restricted case has none of the nonglobular face-refinement obstruction identified for arbitrary object legs.

The second statement is an application of R4's given exact-boundary FULL theorem. It does not require a groupoidal coherator or the GHH expansion theorem.

### 1. The chain complexes

Let I_k be the augmented directed chain complex with basis

\[
 (I_k)_0=\mathbb Z\{v_0,\ldots,v_k\},\qquad
 (I_k)_1=\mathbb Z\{e_1,\ldots,e_k\},
\]

\[
 \partial e_r=v_r-v_{r-1},\qquad \epsilon(v_r)=1,
\]

and zero groups above degree 1. Its positive monoids are generated by the displayed bases. This is the complex \(\lambda[k]\) of the path category.

Let S_k be the normalized chains of the ordered k-simplex. Its basis consists of increasing lists

\[
 [i_0,\ldots,i_n],\qquad 0\le i_0<\cdots<i_n\le k,
\]

with differential

\[
 \partial[i_0,\ldots,i_n]
 =\sum_{j=0}^n(-1)^j[i_0,\ldots,\widehat{i_j},\ldots,i_n].
\]

There is an augmentation-preserving positive chain map

\[
 p_k:S_k\longrightarrow I_k
\]

given by

\[
 p_k([i])=v_i,\qquad
 p_k([i,j])=\sum_{r=i+1}^{j}e_r,\qquad
 p_k([i_0,\ldots,i_n])=0\quad(n\ge2).
\tag{2}
\]

The degree-1 chain equation is telescoping. The degree-2 equation is the path identity

\[
 \sum_{r=j+1}^{\ell}e_r
 -\sum_{r=i+1}^{\ell}e_r
 +\sum_{r=i+1}^{j}e_r=0.
\]

In higher degrees both sides are zero. Thus (2) really is a chain map.

### 2. The all-dimensional diagonal

The iterated Alexander–Whitney diagonal is

\[
 \operatorname{AW}_m([i_0,\ldots,i_n])
 =\sum_{0=j_0\le j_1\le\cdots\le j_m=n}
 [i_{j_0},\ldots,i_{j_1}]\otimes\cdots\otimes
 [i_{j_{m-1}},\ldots,i_{j_m}].
\tag{3}
\]

The repeated cut index is the common endpoint of consecutive factors. Every coefficient in (3) is positive. The usual tensor differential makes (3) a chain map: terms deleting an internal vertex of a factor reproduce the corresponding simplex-boundary term, while the two terms deleting a cut vertex cancel between the two adjacent choices of cut. This is also the explicit Alexander–Whitney chain-map calculation in Kerodon, Proposition 2.5.8.3. Its iteration is associative, since both parenthesizations sum over the same weakly increasing list of cut indices.

Set

\[
 D_{m,k}:=(p_k^{\otimes m})\operatorname{AW}_m:
 S_k\longrightarrow I_k^{\otimes m}.
\tag{4}
\]

This is a morphism of augmented directed complexes. It is natural under order-preserving maps of the vertex sets: (3) is natural on normalized simplex chains, and (2) takes an interval edge to the sum of the path edges in its image. Degenerate intervals map to zero 1-chains and degenerate higher simplexes to zero.

By Steiner's functor \(\nu\), (4) determines a strict omega-functor

\[
 \nu S_k\longrightarrow\nu(I_k^{\otimes m}).
\tag{5}
\]

The domain is the k-th oriental. The target is precisely the outer hom from x_0 to x_m in the strict Gray interpretation of (1).

### 3. What the cells mean

For i<j, formula (4) on a 1-simplex is

\[
 D_{m,k}([i,j])
 =\sum_{r=1}^{m}
 v_i^{\otimes(r-1)}\otimes
 \left(\sum_{q=i+1}^{j}e_q\right)\otimes
 v_j^{\otimes(m-r)}.
\tag{6}
\]

Its source is the tuple of row-i arrows and its target is the tuple of row-j arrows. It is the ordered composite that changes one path factor at a time, in the order selected by the tensor convention. Reversing the convention reverses this order; the same proof uses the corresponding opposite convention.

For i<j<ell, the chain-map equation says that D([i,j,ell]) has boundary

\[
 D([j,\ell])-D([i,\ell])+D([i,j]).
\tag{7}
\]

Under nu, this is the comparison between the direct column track for i→ell and the pasted tracks for i→j→ell. The directed orientation is fixed by (7).

Every higher simplex gives the next coherence between its already specified faces. These are actual cells of the strict Gray hom, because (5) is a strict omega-functor, not merely a collection of chains with the correct top boundary.

For n>m, D([i_0,...,i_n]) has zero top-dimensional chain: each surviving tensor factor has degree at most 1, and there are only m factors. The corresponding n-cell is an identity on its lower-dimensional image. Thus the construction continues in every dimension; it does not stop when the cube dimension is exhausted.

### 4. Lifting the skeleton with prescribed weak boundaries

Fix any finite stage of the desired coherence data and one chosen bracketing convention. All raw expressions involved are terms over the same pasting context P_(m,k): row arrows, their composites, the column tracks, their composites, and the structural associators and unitors.

The supplied FULL theorem has the following exact implication. Given parallel raw L n-terms s,t over P_(m,k), and a strict (n+1)-cell z between their images, it gives an L term

\[
 Z:s\longrightarrow t
\]

with image z. Apply this implication to the cells in (5), beginning with the direct tracks and then the comparison cells. If the weak expression of a boundary uses a different bracketing, insert the necessary lower-dimensional correction over P_(m,k) before applying FULL. Such corrections have identity Gray image. They can themselves be chosen by FULL over this same pasting context. No correction is required to lift through a smaller face arity.

Equivalently, evaluation from the term model over P_(m,k) to its strict Gray interpretation has the right lifting property for every globular boundary inclusion. An inductively specified family of exact globular coherence boundaries therefore lifts by dimension induction. Every finite requested stage uses finitely many applications of this property. Choose each generic witness once, and obtain all of its instances by ordinary substitution.

This is the reason the argument applies to the fixed-object presentation: the full stack, including every raw correction term, is already one allowed pasting context. For arbitrary object legs, the full grid is not a pasting context and this lifting property is not among the hypotheses.

The chosen positive coherence scheme uses the oriented cells (5). Its boundary expressions do not require inverses of the generic a_(i,r) before marking. Structural inverse terms have identity Gray images and are available over the unmarked pasting context.

Now mark all the a_(i,r). Every variable of global dimension at least 2 is marked, so the saturation induction proves that every resulting global cell of dimension at least 2 is inv. Marked substitution then allows the a_(i,r) to be replaced by arbitrary inv terms with these globular boundaries, in an arbitrary ambient context.

### 5. Arbitrary dimension-1 path heads

Let c be a dimension-1 operation head on the m-arrow path and b its selected bracketed composite. Over that path, choose the coherence-case connector

\[
 \kappa:c\Longrightarrow b.
\]

Both terms have full support and the same Gray image, so this connector is inv by COH-inv. On row r it specializes to a connector between c applied to that row and b applied to that row.

For a row transition, conjugate the chosen b-track by the two endpoint connectors. These endpoint connectors have identity strict images. Hence the strict skeleton (5) is unchanged. Every comparison involving the conjugated tracks is still a raw boundary over P_(m,k), and §4 lifts the same strict coherence cells with those exact boundaries. This avoids an assumption that the connector itself already has HR.

The dimension-1 coherence-case head is the identity head. Its fixed-object tracks and all their composition comparisons are given by the same argument with units; their strict skeleton consists of identities.

Thus the restricted fixed-object, globular-track presentation admits the dimension-1 head tracks and all their composition comparisons. This conclusion does not establish the full dimension-1 clause of R4, because that clause permits arbitrary object-leg variables.

### 6. References and dependence

The explicit chain calculations in §§1–3 use:

* Richard Steiner, *Omega-categories and chain complexes*, Sections 2 and 7: https://arxiv.org/abs/math/0403237.
* Richard Steiner, *Orientals*, Sections 2–3: https://arxiv.org/abs/math/0601383.
* Kerodon, *The Alexander–Whitney Construction*, Proposition 2.5.8.3 and its explicit proof: https://kerodon.net/tag/00S0.

The weak lifting in §4 uses exactly R4 §3's supplied pasting-context fullness theorem. It is not a claim that the same lifting property holds on arbitrary marked gluings or on arbitrary strong-cylinder grids.

The complete auxiliary program `r4_aw_path_checker.py` checks the displayed chain formula with exact integers. Running `python r4_aw_path_checker.py` passes 480 chain-equation/positivity checks and 3,465 ordinal-naturality checks, including degeneracies. It also checks the orientation of the two-factor triangle. These finite checks verify the implementation and signs of (4); the all-dimensional chain-map proof is the argument in §2, and the program makes no claim to check L typing.

## Appendix G. R4: presentation of the strict three-dimensional skeleton


This note concerns the **semantic strict target**. It supplies a presentation to use in an equality-lifting proof. It is not itself a proof of ELid₃: interpreting this presentation in a quotient of raw L terms still requires the exact-boundary and normalization-fusion work.

The word “skeleton” means retaining cells of dimensions at most 3, with their existing equations. It does **not** mean reflecting into strict 3-categories by identifying the two 3-boundaries of every 4-cell. In particular, a global 4-dimensional tensor atom does not impose an equation between global 3-cells in the skeleton considered here.

### 1. The low tensor calculation

For strict ω-categories A and B, the cells of their Gray tensor in total hom degree at most 2 are generated by the following data:

| Degree | Data |
|---|---|
| 0 | pairs of objects |
| 1 | one 1-cell from A with an object of B, or the opposite choice |
| 2 | one 2-cell from A with an object of B; one from B with an object of A; or the directed mixed square of two 1-cells |

The relations through degree 2 are the strict 2-category laws, the factor laws for A and B, the unit laws for the mixed square, and its two subdivision laws under composition of factor 1-cells. There is no mixed-square naturality equation against a factor 2-cell: its tensor degree is 2+1=3.

Here is a way to verify completeness of this list. Steiner's tensor is computed on strongly loop-free atomic bases by the tensor complex, and on arbitrary strict ω-categories by separate colimits. The relevant source statements are Example 3.10, Theorem 6.1 and Theorems 7.1–7.3 of [Steiner, *Omega-categories and chain complexes*](https://arxiv.org/pdf/math/0403237). In total degree at most 2, the only tensor degree partitions are the ones in the table. The globe and composition-globe maps identify an input composite with its subdivision. A degree-2 mixed atom therefore acquires precisely the two listed subdivision relations and the identity specializations. Single-factor degree-2 atoms acquire precisely the factor 2-category relations. Higher atoms retain higher-dimensional boundaries and cannot impose low-dimensional identifications.

One can test the last sentence without assuming a truncation formula. Given a strict 2-category D, form its strict ω-category extension E(D) by adjoining exactly one cell in every dimension at least 3 for each parallel pair of boundary cells. The extension leaves D's 0-, 1-, and 2-cells distinct. Compositions above dimension 2 are uniquely determined by their boundaries. A low-dimensional map out of the proposed tensor presentation extends uniquely on every higher tensor atom to E(D). Consequently the higher atoms supply no additional equations through degree 2.

### 2. Context assumptions

Let C be an L context with no marked 1-variable. Native variables of dimensions 2 and above may be marked. Write F for its free strict Gray-enriched interpretation with those marked variables strictly inverted.

The strict 1-cells are words in the native 1-generators. For each native 2-generator

\[
a:u\Rightarrow v:X\to Y,
\]

and each composable 1-word prefix l and suffix r, form the located 2-letter

\[
(l,a,r):l|u|r\Rightarrow l|v|r.
\tag{2.1}
\]

If a is marked, include its formal reverse and impose the two strict inverse cancellation equations. Strict 2-cells are reduced vertical paths in this graph, as in `r4-elid2-no-marked-one.md`. The position is specified by the actual prefix and suffix words; repeated generator names at different positions are not identified.

### 3. A concrete generating 3-computad

For each ordered pair of outer objects X,Y, build a strict 2-category S(X,Y).

Its objects are the 1-words X→Y. Its 1-arrows are the reduced paths of located 2-letters just described. Its generating 2-arrows are of two forms.

#### 3.1 Located native 3-generators

For each native 3-variable M:s⇒t, and external 1-words l,r, take a 2-arrow

\[
(l,M,r):l\llbracket s\rrbracket r
\Longrightarrow l\llbracket t\rrbracket r.
\]

The endpoints are the actual reduced 2-words. If M is marked, invert this 2-arrow strictly.

#### 3.2 Located mixed generators

Take native 2-generators a:u⇒v and b:p⇒q, and words l,m,r such that the outer intervals of a and b are composable with m between them. Introduce the directed mixed 2-arrow

\[
\begin{aligned}
\chi_{l,a,m,b,r}:\quad
&[(lum,b,r),(l,a,mqr)]\\
&\Longrightarrow[(l,a,mpr),(lvm,b,r)].
\end{aligned}
\tag{3.1}
\]

This is the positive tensor orientation. If a or b is marked, invert (3.1) strictly. No reverse is added when both are unmarked.

Take the free strict 2-category on these data, relative to the already specified 1-category of reduced 2-words, and the displayed inverse relations. In particular, its ordinary 2-category interchange identifies two 3-rewrites acting on disjoint factors of a vertical 2-word.

The external/intervening word parameters in (3.1) incorporate balancing by fixed outer 1-arrows. They do not introduce a separate generator for each parenthesization of an outer word.

### 4. Extend the mixed square from letters to paths

For two outer-composable positive paths of 2-letters, define their mixed comparison by moving every letter of the first path past every letter of the second. Choose a fixed rectangular crossing order.

Every legal order with the same before/after constraints gives the same 2-arrow in S. To pass between two legal orders, swap adjacent incomparable crossings. Such crossings use disjoint pairs of letters and act on disjoint factors of the intermediate 2-word. Ordinary strict 2-category interchange equates the two orders. This proves the two subdivision identities for composite positive paths.

#### 4.1 Inverse letters

Write

\[
\sigma=\chi(a,b):(u b);(a q)\Longrightarrow(a p);(v b).
\]

If a is marked, define

\[
\chi(a^{-1},b)
=(a^{-1}p)\mathbin{\star}\sigma^{-1}
                   \mathbin{\star}(a^{-1}q),
\tag{4.1}
\]

where \(\star\) denotes whiskering a 2-arrow by 1-arrows in the strict hom 2-category, followed by strict cancellation of the adjacent inverse pairs. Its exact type is

\[
(v b);(a^{-1}q)\Longrightarrow(a^{-1}p);(u b).
\]

If b is marked, define

\[
\chi(a,b^{-1})
=(u b^{-1})\mathbin{\star}\sigma^{-1}
                    \mathbin{\star}(v b^{-1}).
\tag{4.2}
\]

Its exact type is

\[
(u b^{-1});(a p)\Longrightarrow(a q);(v b^{-1}).
\]

When both letters are inverse, the two resulting definitions agree. This is the double-mate identity in a strict 2-category with strict inverse 1-arrows. To state its two cancellation-square identities, write

\[
P=(u b);(a q),\qquad Q=(a p);(v b),
\qquad \sigma:P\Rightarrow Q.
\]

Both iterated mate expressions have type \(x:Q^{-1}\Rightarrow P^{-1}\). Expanding (4.1)–(4.2), applying strict interchange and cancelling σ against σ⁻¹ proves

\[
\sigma^{-1}*_0x=1_{1_{up}},
\qquad x*_0\sigma^{-1}=1_{1_{vq}},
\tag{4.3}
\]

where \(*_0\) is horizontal 2-cell composition in the strict hom 2-category. Thus both expressions are horizontal inverses of the same 2-cell σ⁻¹. The ordinary uniqueness of two-sided inverses under this horizontal composition makes them equal. This fixes both cancellation squares rather than making two independent choices of inverse-letter comparisons.

These formulas make the mixed square compatible with deleting an adjacent inverse-letter pair in either input path. The pair of crossing squares cancels; all other squares keep the same order and type. Thus the rectangular construction descends from unreduced paths to the reduced paths of Section 2. It supplies the mixed comparison for every pair of strict 2-cells, with unit and subdivision identities. No independent choice of a comparison for an inverse letter is made.

### 5. Enriched composition and completeness

External 1-word concatenation defines the left and right actions on each S(X,Y). On the native generating 3-cells it concatenates the external parameters. On a mixed generator it concatenates the external words in (3.1). These are strict 2-functors and preserve all specified inverses.

Use these actions for the degree partitions (0,0), (1,0), (0,1), (2,0), and (0,2) of Section 1. Use the extended mixed comparison of Section 4 for the partition (1,1). The tensor presentation of Section 1 then gives a composition map through hom degree 2.

Associativity of outer enriched composition through that degree requires only:

- associativity and units of concatenation;
- compatibility of the separate 1-word actions with composition;
- agreement of the mixed comparison after moving a fixed 1-word from one neighboring factor to the other, or outside the whole pair.

The first two hold by construction. The third holds because the generator (3.1) records the total external and intervening words, independently of their parenthesization. There is no condition from three positive tensor factors in degree at most 2: such a factor tuple has degree at least 3.

Now replace every S(X,Y) by E(S(X,Y)), the extension used in Section 1. The low-degree composition maps extend uniquely to strict ω-functors out of the Gray tensor. The two associative composites and the unit composites agree through degree 2; above that degree they agree by uniqueness in E. Consequently these homs form an actual strict ω-Gray-enriched category, denoted E(S).

The native variables of C have interpretations in E(S). For variables above global dimension 3, use the unique cell with the specified boundary; these cells are strictly invertible because their inverse and both cancellation composites are also uniquely determined. The declared marks are therefore respected.

Freeness gives a strict Gray-enriched functor

\[
F\longrightarrow E(S).
\tag{5.1}
\]

Conversely, send every generator of S to its indicated native or mixed cell in F. The two composites fix all native generators and all located mixed generators in dimensions at most 3. The generator theorem and the construction of S show that both composites are identities through that dimension.

Therefore S is exactly the global 3-skeleton of F. In particular, no additional relation between its 3-cells is supplied by a higher-dimensional native or tensor cell.

### 6. What this does and does not give syntactically

The presentation supplies the finite list of relation **families** used by the ELid₃ proof: strict single-hom 2-category laws, external 1-actions, mixed unit/subdivision/balancing, and the specified inverses. Their L realizations on genuine pasting arities or by DES are checked in `r4-elid3-bicategorical-cover.md`.

The semantic presentation alone does not transport those realizations to the exact normalized raw 2-boundaries. It identifies reduced 2-words literally, while raw L terms with that image still need marked 3-normalizers and their fusion comparisons. The separate bicategorical-cover proof supplies that syntactic step; it is not inferred from this semantic presentation alone.

There is also no Yang–Baxter equation between three outer positive factors at global dimension 3. Its tensor degree is 3, hence its global dimension is 4. Using it as a strict 3-equation would replace the required skeleton by a different truncated target.

## Appendix H. R4: equality lifting in dimension 3 by a bicategorical cover


This note proves the next bounded equality theorem. It uses the previously proved structural word theorem, ELid₂, the semantic strict three-skeleton presentation, and the finite mixed-atom prism. It does not assert unbounded HR or ELid₄.

### 1. Statement and the quotient used

Let C have no marked 1-variable, with the unmarked generic head arities of the base L theory. Native variables of dimension at least 2 may be marked. Write S for the strict three-dimensional skeleton presented in `r4-strict-three-skeleton-presentation.md`.

**Theorem.** Parallel L 3-terms s,t over C with equal strict Gray images admit an inv identity-image 4-term s⇒t. Consequently prescribed-boundary FULL₄ holds in this scope.

For fixed original 0-variables x,y, let B(x,y) have:

- objects: raw L 1-terms x→y;
- arrows: raw L 2-terms between those objects;
- 2-cells: raw L 3-terms, modulo finite zigzags of inv identity-image 4-terms.

This is a bicategory. Use the fixed single-hom composition, identity, associator and unitor heads. Their bicategory axioms are coherence-case 4-heads on single-hom globular pasting arities. The equivalence relation is a congruence because an inv 4-witness can be inserted into these operations. A finite zigzag is one inv 4-witness after reversal by DES and composition. No relation arising from a nonidentity-image marked 4-cell is imposed.

The strict-image map π:B→S is a homomorphism of these hom bicategories. A raw inv 2-term is an equivalence arrow in B. A raw inv 3-term is an invertible 2-cell in B. Their respective assertions follow from the actual DES cancellation terms, which become bicategorical inverse data and ordinary inverse equations.

### 2. The complete low-dimensional primitive list

Primitive recognition uses a fixed raw head symbol, including its arity and type index. It does not inspect substituted arguments. Use the following elementary operations.

| Family | Global dimensions | Exact generic arities used for its equations |
|---|---:|---|
| Single-hom composition, identities, associators and unitors | 2,3 | Suspensions of ordinary globular pasting contexts |
| Fixed left and right 1-whiskering, with their composition and unit constraints | 2,3 | One active hom pasting interval and fixed 1-paths |
| Association of outer 1-paths and movement of a fixed 1-leg between adjacent factors | 1,2,3 | A path with one active 2- or 3-globe |
| Directed mixed atom χ(a,b) | 3 | D²∨₀D² |
| χ units and the two subdivision comparisons | 4 witnesses | D² with fixed legs; D² followed by a vertical 2-string; a vertical 2-string followed by D² |
| χ balancing and external-whiskering comparisons | 4 witnesses | D²∨D¹∨D², D²∨D²∨D¹, D¹∨D²∨D² |
| Transport of χ through a 3-comparison η | 4 witnesses | D³∨D² and D²∨D³ |
| Transport of χ through its four 1-boundary comparisons and two 2-comparisons | 4 witnesses | The explicit finite mixed-atom prism in `r4-atomic-prisms-lowdim.md` |

All equations in the first six rows are realized by inv identity-image 4-cells, after the stated lower structural padding. Their two generic 3-images agree. The last two rows are used only when the transported comparison is inv and has identity image. The mixed 4-atom is then inv by INV-fac and has identity image. The full mixed-atom prism has the same property when its boundary comparisons have identity images.

The complete strict relation families are the local strict 2-category laws, the separate strict 1-actions, χ units/subdivision/balancing, and the specified inverse equations. The semantic presentation proves completeness: it extends its hom 2-categories by unique cells above hom degree 2 and obtains an actual strict ω-Gray-enriched category. There is no naturality equation for χ against an arbitrary native 3-cell. That data would have global dimension 4. There is likewise no global-3 Yang–Baxter equation from three positive factors.

In particular, the only additional naturality equation needed when replacing a 2-arrow a by an isomorphic duplicate a' is the mixed 4-atom against its chosen comparison η:a'⇒a. No arbitrary-head naturality theorem is used.

### 3. Two elementary bicategorical extension lemmas

The following lemmas concern bicategories, so their equations in B mean actual finite inv identity-image 4-connections. Every auxiliary comparison will have identity strict image.

#### 3.0 Marking invariant and explicit old adjoint data

An invertible class in B is not, by itself, an `inv` derivation for a chosen raw representative. The cover maintains the following stronger invariant: every selected comparison identifying two representatives, inverse-unit/counit, and icon component is interpreted by a finite raw paste with an `inv` derivation. This invariant does not mark an arbitrary native 3-cell or a χ generator whose two native 2-factors are unmarked. The structural comparisons have this property by word unfolding; the designated η_c have it by COH-inv; and the separate cancellation cells have it by DES.

For a raw inv 2-term f, its reduced strict 2-word uses only marked native 2-letters. Choose the reverse word, using the marked native inverses, and restore its literal 1-boundaries by the inv κ₁ comparisons. Its image is the strict inverse of f. The constructive ELid₂ normalization proof supplies inv identity-image 3-comparisons from f to its reduced word. Combine these with word cancellation to obtain OLD inverse data g, η:1⇒f;g, ε:g;f⇒1, all with inv raw representatives. This construction depends on the proper normalization data for f; it does not need the new DES package currently being attached.

Adjointification can also be performed with inv raw representatives. Let T_f:f⇒f be the first triangle defect, namely the paste

\[
f\xRightarrow{\eta\triangleright f}(f;g);f
 \xRightarrow{a}f;(g;f)
 \xRightarrow{f\triangleleft\varepsilon}f,
\]

including the chosen unitors. Replace η by

\[
\eta'=\eta;(T_f^{-1}\triangleright g).
\tag{3.0}
\]

Every factor is inv; use DES for T_f^{-1}. Naturality of ε and bicategory interchange make the first triangle the identity. The second follows by whiskering with the equivalence f and cancelling, or by the usual finite adjointification calculation. All equations in this calculation use the bicategory associator/unitor/interchange equations and inverse cancellations, each already an inv identity-image 4-connection in B. This retains ε and does not impose any triangle on a subsequently adjoined raw λ or ρ. Gurski's Theorem 1.9 and Remark 1.10 give the same adjointification assertion with a prescribed inverse and counit.

#### 3.1 An isomorphic duplicate of an arrow

Freely adjoin a new arrow f':X→Y and an invertible 2-cell η:f'⇒f to an existing arrow f. The inclusion j:E→E' has a retraction R with R(f')=f and R(η)=id. There is an invertible icon jR⇒id whose new arrow component is η⁻¹ and whose old components are identities. Its naturality on η is the inverse equation. Extend components to composites using the homomorphism constraints. Thus j is a biequivalence relative to E.

When fixed whiskerings are included, apply the corresponding pseudofunctor to η. When a χ generator involves f', its required naturality equation is the mixed 4-atom χ(η,b) or χ(a,η). It is available in B, with inv and identity-image proofs. Thus the icon extends over those mixed generators as well. The unit and subdivision relations are preserved because they are equations of the presentation and the recursive extension uses the same composites on their two sides.

#### 3.2 Separate inverse data, preserving each specified cancellation

Let f:X→Y already be an equivalence in E. Freely adjoin

\[
l,r:Y\to X,\qquad
\lambda:l;f\Rightarrow1_Y,\qquad
\rho:f;r\Rightarrow1_X,
\]

with λ,ρ invertible. No triangle equations are imposed on these new data.

Choose OLD adjoint inverse data for f. This is legitimate in every bicategory, and can retain a specified inverse and counit; see Gurski, *Biequivalences in tricategories*, Theorem 1.9 and Remark 1.10, <https://arxiv.org/pdf/1102.0979>. Denote suitable old separate inverse data by l₀,r₀,λ₀,ρ₀. Define the retraction R to send the newly adjoined data to those old data.

Postcomposition by f,

\[
W=(-);f:E'(Y,X)\longrightarrow E'(Y,Y),
\]

is an equivalence of ordinary categories. Choose its quasi-inverse V by postcomposing with the OLD adjoint inverse, and let ζ:Id⇒VW be its unit. Put

\[
d_l=\lambda_0;\lambda^{-1}:l_0;f\Rightarrow l;f,
\qquad
\theta_l=\zeta_{l_0};V(d_l);\zeta_l^{-1}.
\tag{3.1}
\]

The old adjoint triangles and naturality give

\[
(\theta_l\triangleright f);\lambda=\lambda_0.
\tag{3.2}
\]

This is also the unique solution, because W is fully faithful. The analogous fully faithful precomposition functor gives a unique θ_r:r₀⇒r satisfying

\[
(f\triangleleft\theta_r);\rho=\rho_0.
\tag{3.3}
\]

Take identity components on the old arrows and θ_l,θ_r on the two new arrows. Equations (3.2) and (3.3) are exactly naturality on the ACTUAL new λ and ρ. Naturality on their inverses follows by cancellation. These components extend to an invertible icon jR⇒id. Therefore the inclusion is a relative biequivalence.

No triangle has been imposed on λ or ρ, and neither cancellation is replaced by an independently selected one. The old adjoint data are only used to compute the two comparison cells. Applying the same formula in B yields finite 3-pastes for θ_l,θ_r, with finite inv 4-proofs of (3.2)–(3.3).

Fixed whiskerings preserve the calculation. Mixed χ involving l or r is transported using χ(θ_l,b), χ(θ_r,b), or the analogous other-factor atoms. Naturality on the cancellation generators is still exactly (3.2)–(3.3); χ against λ or ρ is available when its transport is needed, because λ and ρ are inv and identity-image. Thus the relative extension respects the listed primitive calculus.

### 4. Starting the cover: words, marked arrows, and native 3-cells

Let B₀ be the sub-bicategorical structure consisting of all raw terms over the unmarked 0/1 graph of C. The all-dimensional word-unfolding theorem proves that B₀(x,y) is biequivalent to the discrete bicategory on the typed 1-words x→y. This includes arbitrary structural DES1 terms, since an inv 1-term has empty word and lifts at a point.

The equivalence is compatible with fixed whiskerings: every constraint needed through global dimension 4 is a structural identity-image term over that graph, and word unfolding supplies its exact inv comparison. The chosen equivalences κ_u:u⇒N|u| can therefore be used consistently at this stage.

Adjoin the native 2-generators, together with their located whiskerings, as arrows. For each marked native 2-generator a, initially adjoin auxiliary ADJOINT inverse data. This does not assert a triangle for the raw DES data. Concretely, interpret the auxiliary inverse by the raw a^(-r), and adjointify a^(-r)⊣a with the ACTUAL ρ_a:a;a^(-r)⇒1 as its retained counit. The other adjoint unit is constructed from the available marked inverse data. Equivalently invert its unit and counit to obtain the opposite adjoint-equivalence orientation. Thus this initial interpretation retains the cancellation belonging to the selected raw inverse; all its components have inv representatives, and the triangles are equalities in B proved by the calculation in Section 3.0.

For completeness, the free bicategory on a graph with some arrows equipped with adjoint inverses is biequivalent to the locally discrete bicategory of reduced graph words. Orient the two cancellation rules to remove adjacent inverse letters. They strictly decrease word length. Disjoint reductions commute by interchange; the only overlapping reductions have shape a;a⁻¹;a or a⁻¹;a;a⁻¹, and the adjoint triangles resolve them. Associator and unitor reduction is coherent by the bicategory pentagon and triangle. Hence two reduction paths to the unique reduced word give the same 2-cell. This proves local fullness and faithfulness, not just existence of an inverse word.

The actual DES2 packages are attached later by Section 3.2, after the corresponding arrow is already an equivalence. Thus every actual λ and ρ value is retained. The auxiliary inverse is a distinct formal arrow of the cover, even if its interpretation in B happens to be the same raw term as a later DES inverse. It is not yet the assigned representative of that raw destructor value. At the later attachment, use fresh formal l and r, and attach λ and ρ with those new arrows. Thus no new cancellation 2-cell is freely added between two previously fixed old arrows. The relative icon compares the auxiliary and newly assigned arrows and retains their actual cancellations. The registry of assigned raw terms processes each DES package once; a repeated raw package reuses the existing assignment. The interpretation of the cover in B need not be faithful, so two distinct formal arrows may have the same raw interpretation without affecting faithfulness of the separate map to S.

Next adjoin the native 3-generators and the located native-pair χ generators of the strict skeleton presentation, with their prescribed boundaries. Marked native 3-generators, and χ generators with a marked 2-factor, are adjoined as invertible 2-cells. This attachment is made on both sides of the preceding biequivalence. It preserves a biequivalence: extend a pseudoinverse by conjugating each new generating 2-cell by the existing comparison cells on its boundary arrows; its naturality on that generator then holds by that definition. Inverse generators follow by cancellation.

The χ comparison on arbitrary 2-words is the rectangular subdivision from the semantic presentation. Its image in B uses the chosen subdivision 4-heads. Inverse letters use the forced mate formulas. Compatibility with cancellation uses the mixed 4-atoms against the adjoint units and counits. The double-mate relation follows from ordinary bicategory interchange and the adjoint triangles, so no independent choice of a mixed inverse is added.

Changing a raw 1-boundary to its canonical representative also changes these located expressions. The full mixed-atom prism checks naturality of this change on χ. Its four 2-comparisons are the chosen κ equivalences, and its two 3-comparisons are their conjugation comparisons on the input 2-arrows. All have identity strict images. The fixed-whiskering and local composition cases use the other families in Section 2. This provides the required extension of the equivalence on B₀, with the exact chosen boundary expressions.

Call the resulting cover E→S. It is locally a biequivalence, and it is interpreted in B using the actual native and primitive values. No general naturality property of an L head has entered this construction.

### 5. Retain designated normalizers; reduce every other 3-head

For every nonprimitive raw operation 2-head c, choose the elementary 2-expression E_c and the directly admitted inv identity-image 3-head

\[
\eta_c:c\Rightarrow E_c
\]

constructed in Section 6 of the ELid₂ note. The elementary expression is made from vertical composition and fixed 1-whiskering, padded by the dimension-1 normalizers to have the exact boundary of c. Designate η_c as a primitive comparison. Do not reduce it by a rule intended for other 3-heads.

For each instance c[σ], once its proper 2-arguments are covered, freely adjoin its actual value as an isomorphic duplicate of E_c[σ], with comparison η_c[σ]. Section 3.1 preserves the cover and interprets the comparison as its actual L term. Structural 2-heads are already covered by B₀. Literal primitive 2-heads are the selected elementary operations and need no duplicate.

Each raw DES2 package is added by Section 3.2. Its argument is already covered and is an equivalence in E: its strict image is invertible, and E→S is a biequivalence, which reflects equivalences. The construction interprets the new l,r,λ,ρ as their actual raw values in B, retaining all previously interpreted values.

These additions are ordered by finite derivation size. No new raw 2-head's designated comparison is recursively expanded by its own normalization. An arbitrary finite set of input terms and their designated normalizers is covered after finitely many additions. Before attaching a native 3-variable, first cover the finitely many raw 2-expressions in its declaration type, including their duplicate-arrow and inverse data. Native declaration order and finite derivation size make this well founded. Equivalently, defer all native 3-attachments until the required raw 2-values have been covered.

Closure under the elementary operations must not be interpreted as adjoining uncontrolled new 2-cells. One can close an extension by adding the required new arrow VALUES as further isomorphic duplicates, and define the operations on their 2-cells by transport. For a fixed action P and a chosen comparison θ_a:jP(Ra)⇒P'(a), put

\[
P'(e)=\theta_a^{-1};jP(R(e));\theta_b
\qquad(e:a\Rightarrow b).
\tag{5.1}
\]

Its compositor is the corresponding conjugate of the old compositor. The functor axioms follow by cancelling θ and using the old axioms. The analogous definition transports χ by its assigned comparisons on the two input arrows. Thus the underlying extension remains a succession of the ordinary biequivalences in Section 3; no arbitrary new 2-cell is added between old arrows. Section 6 verifies that these transported operations agree under the interpretation with the actual selected raw operations in B.

Now consider a raw 3-head d which is neither an elementary primitive nor one of the designated η_c.

1. Its strict image has a finite expression in the native 3-generators, located mixed atoms, and elementary operations of the strict skeleton presentation.
2. Reify that expression over d's original globular pasting arity, using its generic variables and the selected elementary heads.
3. Repair the two 2-boundaries by the explicit ELid₂ normalizers. Those normalizers use only structural comparisons, the designated η_c, elementary operations, and separate inverse data. Their needed arguments have dimension at most 2.
4. Denote the resulting exact-boundary 3-expression by E_d. It has the strict image of d.
5. A direct coherence-case 4-head over the ORIGINAL pasting arity compares d with E_d. Both have full typed support. In the coherence case, identity 3-whiskerings on its full-support 2-boundaries can be retained to make support explicit. In the operation case, the expression for the total cell uses all its top variables. The comparison is inv and identity-image.

After substitution this proves d[σ]=E_d[σ] in B. The expression E_d uses only designated lower-dimensional comparisons and elementary 3-operations; it does not call for the track of a newly manufactured 3-normalizer. Proper 3-arguments of σ are handled by induction on their finite derivations.

### 6. Exact primitive transport in the cover

This section records the precise checks needed to make the preceding free-extension description an interpretation of the WHOLE primitive calculus, rather than only of isolated inverse choices.

#### 6.1 Local composition

Apply composition to the assigned comparison arrows and insert its fixed associators and unitors. Naturality on a 3-generator is ordinary single-hom interchange, an inv identity-image 4-head. The pentagon, triangle and functoriality equations are the fixed generic heads from Section 2. This covers both vertical 3-composition and composition of 3-cells along a 2-boundary.

#### 6.2 Fixed 1-actions

Whisker the assigned comparison by the fixed 1-leg. The compositor and unit equations are the one-active-hom heads. If the raw fixed 1-leg changes to its canonical representative, use the mixed 3-cell against κ for the action on 2-arrows and the mixed 4-cell against κ for its action on 3-cells. κ is inv and identity-image, so both are legal in the required directions. Their composition and unit axioms are the subdivision heads; their structural 1-boundary coherence is the word-unfolding theorem.

There are also constraints comparing two successive fixed 1-actions with the action by their composite. Let μ be the structural inv identity-image 2-cell comparing the two chosen 1-path brackets. Its naturality on an arbitrary 2-arrow a uses χ(μ,a), with the one-active-globe associator padding. Its naturality on an arbitrary 3-cell M uses χ(μ,M), a mixed 4-atom. Both are inv and identity-image because μ is. If two composites of the μ constraints are compared by a structural 3-cell γ, word unfolding makes γ inv and identity-image; the compatibility of that comparison with a is the mixed 4-atom χ(γ,a). The unit and left-right action constraints have the same three cases. This explicitly includes the μ-versus-native-2 slide that would be missing from an argument using only single-hom bicategory coherence. Each case is a substitution into D²∨D², D²∨D³, or D³∨D², with the stated fixed 1-legs, and requires no naturality theorem for an arbitrary raw structural head.

#### 6.3 A duplicate 2-arrow in χ

For η:a'⇒a, substitute η and b into D³∨D². The resulting mixed 4-cell has the naturality boundary relating χ(a',b) and χ(a,b), with the whiskerings of η on its four 2-faces. This is an inv identity-image comparison, since η is. The other input uses D²∨D³. These are exactly the naturality equations required for the relative icon of Section 3.1 on a mixed generator. Two successive replacements are handled by composition of these equations; their global-5 coherence is not needed for an equality of 3-cells in B.

#### 6.4 Changed 1-boundaries in χ

Use the explicit mixed-atom prism with the four inv 2-boundary comparisons and their induced inv 3-comparisons on a and b. Its seven-step varying-whisker tracks are the chosen elementary action comparisons. Its two 4-steps are χ(a,B) and χ(A,b), with the subdivision, balancing and cancellation heads listed there. Thus it establishes the required naturality equation with the exact assigned primitive boundaries. No general cylinder filler is used.

#### 6.5 The new λ and ρ generators

Use (3.2) and (3.3), with the OLD adjoint data. These equations are the precise naturality equations on the newly assigned cancellation values. Their images in B are inv identity-image 4-connections. Their fixed whiskerings and mixed interactions are covered by Sections 6.2–6.4. In particular, a left inverse is not silently substituted for a right inverse in a cancellation type.

These cases cover the strict relation families of Section 2 and all new comparison generators of the two extension types. They also explain why pointwise inverse uniqueness alone would have been insufficient: its comparisons must satisfy the two equations retaining λ and ρ, and χ must respect them through the displayed 4-atoms.

### 7. Covering every 3-term and recovering equality

After the 2-values and their designated comparisons have been covered, induct on a raw 3-term.

- Native variables and elementary χ are in the starting presentation.
- Elementary compositions and whiskerings are covered by Section 6.
- A designated η_c is the comparison of its duplicate-arrow extension.
- Any other head is equal in B to E_d by Section 5, and E_d uses previously covered values.
- A cancellation destructor on an inv 2-term is the actual λ or ρ of its extension.
- For a DES inverse of an inv 3-term, its two cancellation 4-terms make it the ordinary inverse of the covered 2-cell in B. There is a marked representative of the needed inverse: count, in the free strict skeleton presentation, every use of an unmarked native 3-generator or an unmarked native-pair χ generator. Composition adds these nonnegative counts. All defining relations preserve them, and the specified inverse relations involve only marked generators. An invertible 3-cell has all these counts zero. Therefore its expression uses only the declared invertible 3-generators. The extra generators of the cover are structural isomorphisms, designated η_c, and marked cancellation cells, all of which have inv representatives by Section 3.0. Reversing such an expression gives a finite inv raw representative of its inverse. The two raw destructor inverses agree in B with that inverse by their cancellation 4-terms. No new arrow extension is needed in this top dimension.

At every step retain the assigned names of the two raw 2-boundaries. The retractions and their icons are relative to all old data; a newly assigned value does not change an earlier boundary name or its interpretation. Hence parallel s,t are covered by parallel 2-cells s_E,t_E in one common E, with their literal raw boundary values under the interpretation E→B. Only a locally full map from this cover to B and a locally faithful map from the cover to S are needed. There is no map B→E and no interpretation of every arbitrary raw 4-head in E.

If πs=πt, the local faithfulness of E→S gives s_E=t_E. Their interpreted values are equal in B. By the definition of B this equality is a finite inv identity-image 4-connection. Reverse the backward steps by DES and compose to obtain one inv identity-image L 4-term with endpoints exactly s,t.

The generation-plus-boundary-repair theorem with ELid₁, ELid₂ and this ELid₃ gives FULL₄. It does not prove ELid₄, nor the unbounded cylinder-composition coherence in HR.

### 8. Exact scope

The theorem allows arbitrary native 2- and 3-generators with arbitrary earlier raw attaching types, marked or unmarked, and arbitrary DES terms. Declarations above dimension 3 do not add lower-dimensional terms or equations in the strict skeleton. The restriction is that the context has no marked 1-variable; raw head arities are the unmarked globular pasting arities of the base L theory.

The equality comparison furnished by the theorem has both an `inv` derivation and identity strict image. A general FULL₄ lift need not be marked. It is marked when its finite strict expression is built from marked native 4-generators, mixed atoms with a marked positive-dimensional factor, and their compositions: the exact-boundary repairs furnished by ELid₁–₃ are themselves marked. This is the dimension-4 version of the marked lifting corollary in the ELid₂ note.

No part of the proof interprets every arbitrary raw 4-head in the cover. The cover is used only to represent 3-terms and compare their 3-images. Iterating the argument to dimension 4 would require a new theorem; it is not supplied by the present bicategorical argument.

### 9. Semantic fusion through dimension 2

The following is a statement in a strict ω-Gray-enriched target D. It fixes the strict images of the lower tracks used in the final corollary.

Form a sesquicategory Str₂(D) as follows. An object is a 1-cell h_X:X⁻→X⁺. A 1-cell f:h_X→h_Y consists of endpoint 1-cells f⁻,f⁺ and a strictly invertible 2-cell

\[
R_f:f^-;h_Y\Rightarrow h_X;f^+.
\]

A 2-cell a:f⇒g consists of endpoint 2-cells a⁻,a⁺ and a strictly invertible 3-cell

\[
R_a:(a^-\triangleright h_Y);R_g
\Longrightarrow R_f;(h_X\triangleleft a^+).
\tag{9.1}
\]

These are strict target cells; this definition imposes no new raw L equations.

Compose 1-cells by the ordered square paste

\[
R_{f;g}=(f^-\triangleleft R_g);(R_f\triangleright g^+).
\tag{9.2}
\]

Compose vertical 2-cells a:f⇒g and b:g⇒k by first applying R_b, whiskered by a⁻h_Y, and then R_a, whiskered by h_Xb⁺. Thus the cube for the later letter acts first. Define the two 1-actions on a cube by the finite varying-whisker formulas

\[
R_{f\triangleleft a}
 =(f^-\triangleleft R_a);\chi(R_f,a^+),
\qquad
R_{a\triangleright g}
 =\chi(a^-,R_g)^{-1};(R_a\triangleright g^+),
\tag{9.3}
\]

with the uniquely specified unchanged 2-prefixes and suffixes. The exact routes are the strict versions of the varying-whisker pastes in `r4-atomic-prisms-lowdim.md`. The inverses in (9.3) exist because the square factor R_f or R_g is invertible.

These formulas satisfy the sesquicategory equations strictly. The verification uses only the relations of the strict 3-skeleton:

- Vertical composition and identities follow from strict composition in a hom 2-category.
- Successive left or right actions are identified by the corresponding χ subdivision and unit law.
- The left and right actions commute by balancing and external-whiskering laws.
- An action preserves a vertical 2-composite by subdivision plus strict INNER interchange. For example, the two left-action calculations differ only by the order of a cube R_a and a mixed step against the later endpoint 2-letter. Those steps act on disjoint factors of the intermediate vertical 2-word. Inner interchange equates their orders. No χ-naturality equation against R_a is used.

Consequently the assignments of the generic h, f̂ and â extend uniquely from a context's native 0-,1-,2-variables to its free strict sesquicategory. In particular, transport of a strict 2-word depends on that word, not on a chosen expression for it. Native inverses, if needed, are transported by the forced mate: whisker R_a⁻¹ by a⁻⁻¹ on one side and a⁺⁻¹ on the other, then cancel the strict adjacent inverse pairs. Category inverse uniqueness makes the two cancellation laws agree with identity transport.

This also proves substitution fusion. Evaluating the generic transported word at transported compound arguments is the same as transporting the evaluated strict word. Both are the sesquifunctor extension of the same generator assignments. Concretely, replacing a 2-letter by a word expands its mixed steps by χ subdivision; changing the location of a fixed 1-word uses balancing. These are strict 3-equations in S, not raw definitional equations in L.

Choose the previously constructed dimension-1 and dimension-2 raw tracks to have these strict images. FULL₃ and ELid₂ allow these choices at their exact weak boundaries. A generic inverse 1-term in an unmarked arity strengthens to a point, so its inverse and cancellation tracks are supplied by the all-dimensional point-arity theorem. An inverse of a marked 2-term can be treated over its marked 2-globe cylinder by FULL₃; its exact lift is marked because all native 2-variables there are marked. These observations ensure that proper lower boundary terms using DES are included in the coordinated choice. No new marked generic coherence-head arity is introduced.

### 10. Pointwise tracks for every head of dimension at most 3

**Corollary.** There is a coordinated choice of proper boundary tracks such that every admitted raw head c of dimension at most 3 has an inv L inhabitant of its exact T(c). Choose each at its generic cylinder; all its instances then commute strictly with substitution.

Dimension 1 is the supplied path construction. Dimension 2 is Corollary 11.1 of the ELid₂ note, with its semantic image selected by Section 9.

Suppose c is an operation head of dimension 3. Its arity has total Gray dimension 3. The rank bound on its strong cylinder marks every raw term of dimension at least 4: assign each outer interval the dimension of its suspended hom factor, so every non-inv d-term must span at least d−1 rank units. The supplied strict cylinder cell therefore has an exact raw lift by FULL₄, and that lift is inv.

Suppose instead c is a coherence-case head of dimension 3. Its two 2-boundaries have the same strict 2-image. Section 9 gives their lower tracks the same strict 3-image. The strict images of c⁻ and c⁺ are identities, so the two exact 3-boundaries of T(c) also have equal strict images. ELid₃ supplies an inv identity-image 4-term of that exact type. This argument covers arbitrarily wide coherence arities; their total Gray dimension need not be at most 3, and the rank bound is not being used for them.

Fix the generic terms once. The substitution rule gives strict generic-instance substitution compatibility. Section 9 ensures that these instances have the coordinated standard strict images needed when they are used as proper boundary tracks of further heads. This does not say that recomputing a choice after substitution returns the same raw syntax.

The corollary is POINTWISE head reification with substitution compatibility. It does not establish all cylinder-composition comparisons. The first composition comparison of a dimension-3 head is a global 5-cell, beyond FULL₄. The general ELid₄ counterexample prevents an unrestricted iteration of this proof; it does not refute a special coherence theorem on cylinder contexts. R4's unbounded HR requirement, and therefore its full Q3 fallback, remain unresolved by these bounded results.

## Appendix I. The braided marked-gluing example is not a retract of a generic strong cylinder


### Result

Let C be the finite context used in the braided counterexample to unrestricted Q2:

\[
 A,B:\star,\quad f,g:A\to B,\quad
 p,q:f\Rightarrow g\ [\mathrm{inv}],\quad
 \alpha,\beta:p\Rrightarrow q\ [\mathrm{inv}].
\tag{1}
\]

For every globular pasting context Delta, C is not a strict syntactic retract of C_str(Delta). This remains true if some declarations of Delta are marked. It is also not a retract up to a termwise strong-cylinder homotopy of substitutions. The same obstruction applies to every finite stack of generic cylinders on one pasting context.

This result blocks a particular proposed transfer of the Q2 counterexample to HR. It does not prove HR, and it does not rule out a different specialization of a head track or an indirect implication from HR to a fullness statement.

### 1. Abelianizing the syntax

For a finite context Gamma, form a nonnegative chain complex A(Gamma), freely generated in degree n by its declared n-dimensional variables. If a declared n-variable y has source s and target t, define

\[
 d(y)=\ell(t)-\ell(s),
\]

where ell is the top-dimensional linearization of a term. In degree 0, each variable has augmentation 1.

The term linearization is obtained by forgetting the Gray distinction to the ordinary strict omega-category interpretation and then taking its augmented chain complex. Equivalently, it is computed recursively as follows:

* a variable maps to its basis generator;
* an identity or a coherence-case head has zero top chain;
* an ordinary top-dimensional composite maps to the sum of the top-dimensional input chains;
* a mixed Gray atom maps to zero in its top dimension, since its image in the ordinary strict omega-category is an identity;
* a left or right inverse destructor on t maps to minus ell(t);
* a cancellation destructor maps to zero.

These prescriptions respect types. A coherence-case head has equal strict Gray boundary images, hence equal ordinary strict boundary images. A mixed Gray atom has equal ordinary strict boundary images. For a cancellation, the source has chain −ell(t)+ell(t)=0, equal to the chain of the target identity. Thus d²=0 at each declaration.

Marks cause no difficulty: all integer chains admit negatives. One can equivalently interpret the syntax in the strict omega-groupoid associated to this augmented chain complex; the chosen destructor inverse is additive negation and its cancellation is an identity.

A substitution assigning the variables of Delta to terms over Gamma induces a chain map

\[
 A(\Delta)\longrightarrow A(\Gamma),
\qquad y\longmapsto\ell(y[\sigma]).
\]

Structural induction on terms proves compatibility with substitution. In particular, a syntactic retract induces a chain-complex retract.

### 2. Pasting contexts are acyclic in positive degrees

The pasting-context construction starts with one 0-variable. Each extension adds a variable y of the same type as a previous variable x and a variable h:x→y one dimension higher.

Relative to the old complex, this adds two free generators with

\[
 d(h)=y-x.
\]

The quotient by the old complex is the two-term complex with differential h↦y, which is acyclic. Thus each extension preserves homology. It follows that, for every globular pasting context Delta,

\[
 H_0(A(\Delta))\cong\mathbb Z,\qquad
 H_n(A(\Delta))=0\quad(n>0).
\tag{2}
\]

This calculation uses the declarations and their boundaries only; it is independent of marks.

### 3. The strong cylinder becomes the ordinary chain cylinder

For each declared variable y of Delta, the strong cylinder has endpoint variables y^- and y^+ and a track hat(y) one dimension higher. With the orientation used in R4, linearizing its track type gives

\[
 d\widehat y=y^+-y^- -\widehat{d y}.
\tag{3}
\]

For example,

\[
 d h_x=x^+-x^-,
\]

and the stated 2-track type gives

\[
 d\widehat f=f^++h_x-h_y-f^-
                =f^+-f^--\widehat{d f}.
\]

The 3-track type gives the same formula for a 2-variable alpha. In every dimension, the recursive cylinder type has the upper endpoint cell, the lower endpoint cell with the opposite sign, and the two boundary tracks with the signs in (3). Parentheses, units, and structural coherence terms contribute zero top chain. Reversing a convention for a track only changes the corresponding track basis sign.

Consequently

\[
 A(C_{\mathrm{str}}(\Delta))
 =A(\Delta)^-\oplus A(\Delta)^+\oplus sA(\Delta)
\]

with the ordinary chain-cylinder differential (3).

There is an explicit deformation retraction to the minus copy. Define p by

\[
 p(y^-)=p(y^+)=y,\qquad p(\widehat y)=0,
\]

and let i^- be the inclusion. Define the degree-1 homomorphism H by

\[
 H(y^-)=0,\qquad H(y^+)=\widehat y,
 \qquad H(\widehat y)=0.
\]

Using (3), one checks on all three kinds of basis generators that

\[
 dH+Hd=1-i^-p.
\tag{4}
\]

For y^+, the two hat(dy) terms cancel. For hat(y), the term H(y^+) is exactly hat(y). Equation (4) proves

\[
 H_n(A(C_{\mathrm{str}}(\Delta)))=0\quad(n>0).
\tag{5}
\]

A finite stack is obtained by repeating the same cylinder construction along endpoint copies. The same contraction can be applied successively, so (5) also holds for such a stack.

### 4. The marked-gluing example has nonzero third homology

For (1), the differential is

\[
 df=dg=B-A,\qquad dp=dq=g-f,\qquad
 d\alpha=d\beta=q-p.
\]

There are no degree-4 generators. Therefore

\[
 H_3(A(C))=\ker(d:A(C)_3\to A(C)_2)
          =\mathbb Z\{\alpha-\beta\}.
\tag{6}
\]

If C were a strict syntactic retract of a generic strong cylinder, functoriality of A would make (6) a direct summand of the zero group in (5). This is impossible.

### 5. The same argument excludes a cylinder homotopy retract

A termwise cylinder between two substitutions gives a linear homotopy between their chain maps. On a variable y, its track has boundary

\[
 F_1(y)-F_0(y)-K(dy),
\]

so the map K assigning y its track chain satisfies

\[
 dK+Kd=F_1-F_0.
\]

Hence if a composite of two substitutions were connected to id_C by such track data, the composite induced on H_3 would be the identity. Factoring that composite through the zero group (5) is again impossible.

This is an obstruction to a retract with explicitly supplied cylinder track data. No general construction of cylinders on arbitrary contexts, and no HR theorem, is assumed in this argument.

### 6. Consequence for the HR investigation

The nontrivial cycle alpha−beta is absent from every generic pasting cylinder at the level of this functorial linear invariant. Thus a transfer of the existing braided separating pair to HR cannot be justified by exhibiting the entire marked-gluing context as a strict or cylinder-homotopy retract of a generic cylinder.

A counterexample to HR could still specialize a particular head track to a separating sphere without retracting all of (1). This note makes no claim against that possibility. It also does not identify HR with unrestricted relative fullness: the two statements quantify over different data.

## Appendix J. R4: strict semantic fusion through dimension 2


This note supplies the semantic choice needed for pointwise tracks of coherence-case 3-heads, including heads whose arities have arbitrarily many outer intervals. It does not supply comparison terms for successive cylinders in every higher dimension.

The strict target below is the free strict Gray-enriched category with the declared cylinder tracks strictly inverted. Its 3-skeleton is the one presented in `r4-strict-three-skeleton-presentation.md`. All generic head arities are the unmarked pasting arities of the base theory.

### 1. The semantic statement

Let Δ be an unmarked pasting context of globular dimension at most 2. Give its two endpoint copies a strong cylinder: arbitrary 1-legs, invertible 2-tracks of its 1-variables, and invertible 3-tracks of its 2-variables.

There are choices of generic dimension-1 and dimension-2 head tracks, realized by marked L terms at their exact weak boundaries, with this property:

> For every L term a of dimension at most 2 over Δ, the strict image of its constructed track depends only on the strict cell represented by a. Evaluation of a generic head track after a substitution is the strict transport of the substituted cell.

The second assertion is **semantic equality**. It does not identify two raw normalization expressions definitionally. The raw head-track choices commute with substitution because one term is selected at each generic head and instances use ordinary substitution.

### 2. Strong squares and cubes form a sesquicategory

Work first in an arbitrary strict Gray-enriched target through global dimension 3. An outer vertex consists of a pair of objects X₀,X₁ and an arrow H:X₀→X₁.

A strong square from (X₀,X₁,H) to (Y₀,Y₁,J) consists of

\[
f_i:X_i\to Y_i,\qquad
R_f:f_0;J\Rightarrow H;f_1,
\]

with R_f invertible. A cube from f to g consists of

\[
a_i:f_i\Rightarrow g_i,\qquad
R_a:(a_0J);R_g\Longrightarrow R_f;(Ha_1),
\tag{2.1}
\]

with R_a invertible. These are the dimensions 0, 1, and 2 of the following sesquicategory.

#### 2.1 Composition of squares

For composable squares f,p, define

\[
R_{f;p}=(f_0R_p);(R_f p_1).
\tag{2.2}
\]

The identity square has identity track. Strict associativity of 1-composition and strict preservation of 2-composition by fixed whiskering make (2.2) associative and unital.

For a native 1-word f₁⋯f_k, equation (2.2) moves the target 1-leg through the word from right to left. This fixes the order of its track factors. There is no choice of a sorting order left to make during substitution.

#### 2.2 Vertical composition of cubes

For a:f⇒g and b:g⇒k, start from

\[
(a_0J);(b_0J);R_k.
\]

Apply R_b to the final two factors and then R_a to the first two. The result is

\[
R_f;(Ha_1);(Hb_1).
\]

This defines R_(a;b). Identity cubes have identity tracks. The construction is associative and unital because composition inside each strict hom 2-category is associative and unital. Its order is R_b followed by R_a, with the indicated 2-whiskerings.

#### 2.3 Right action

For a cube a:f⇒g and a square p, use

\[
\chi(a_0,R_p)^{-1};(R_a p_1),
\tag{2.3}
\]

with the prescribed fixed 2-prefix and 2-suffix. The positive mixed atom convention is

\[
\chi(a,b):(f b);(a q)\Longrightarrow(a p);(g b).
\]

Consequently the inverse in (2.3) has exactly the direction needed to move a₀ past R_p. It exists because R_p is invertible. The exact weak version of (2.3), including all associators and compositors, is the seven-step construction in `r4-atomic-prisms-lowdim.md` Section 3.

#### 2.4 Left action

For a square p followed by a cube a, first apply p₀R_a and then

\[
\chi(R_p,a_1).
\tag{2.4}
\]

The resulting source and target are the tracks of the left-whiskered 2-cell. This mixed atom is invertible because R_p is invertible.

#### 2.5 Verification of the sesquicategory axioms

The verification uses exactly the strict 3-relations already established in the skeleton presentation.

- A left or right action preserves a vertical composite of cubes: expand (2.3) or (2.4) on that composite and use the corresponding χ subdivision identity. Reorder only independent 3-steps by strict interchange inside the hom 2-category. For example, the two left-action expansions have lists \(p_0R_b,p_0R_a,\chi(R_p,b_1),\chi(R_p,a_1)\) and \(p_0R_b,\chi(R_p,b_1),p_0R_a,\chi(R_p,a_1)\). The middle two steps act on disjoint factors of the intermediate vertical 2-word. Thus this reordering uses ordinary inner interchange, not a naturality equation for χ against R_a.
- An action preserves an identity cube by the χ unit identity.
- Acting by a composite of squares agrees with successive actions: insert (2.2) into (2.3) or (2.4), apply the relevant subdivision identity to that two-factor track, and use external whiskering/balancing to put each crossing in its stated position.
- Left and right actions commute. On a cube a between squares, both orders give the same three-step expression: the left-whiskered right crossing, then the externally whiskered R_a, then the right-whiskered left crossing. The two identifications are precisely χ balancing by the fixed outer 1-legs.
- Unit squares act identically, by the same χ unit and strict action laws.

No equation between two arbitrary outer horizontal composites of 2-cells is imposed: a sesquicategory requires the separate actions and their commutation, not an interchange equality for two positive outer factors. The mixed 3-cell remains directed when both its inputs are unmarked.

Thus strong squares and cubes have the claimed strict sesquicategory structure. Denote it by Sq.

### 3. Transport of the free 2-skeleton and substitution

The strict 2-skeleton of Δ is the free sesquicategory generated by its native 0-, 1-, and 2-variables. Its 2-cells are vertical words of native 2-letters with fixed 1-word prefixes and suffixes.

The cylinder variables give the generating data of a sesquifunctor

\[
\mathcal T:\mathfrak F(\Delta)_{\le2}\longrightarrow\mathrm{Sq}.
\tag{3.1}
\]

Its square tracks are (2.2). Its value on a located native 2-letter is obtained by (2.3)–(2.4), and its value on a vertical word uses Section 2.2. Since Sq satisfies the presentation relations, this value depends on the strict 2-cell, not its expression as compositions and actions.

This also proves strict semantic substitution fusion. Suppose generic 1- and 2-variables are replaced by compound 1- and 2-cells equipped with their already selected square and cube tracks. There are two ways to evaluate a generic transport expression:

1. evaluate it on those strong squares and cubes;
2. expand the substituted 2-words and apply \(\mathcal T\) to that expanded expression.

Both procedures compose the same sesquifunctors. They agree exactly in the strict target. Concretely, replacing a 2-letter by a vertical word is χ subdivision, replacing an outer 1-word by a composite is action associativity and balancing, and inserting an identity is the χ unit law. These checks include compound arguments; they are not restricted to renamings of native variables.

### 4. Inverse constructors in dimension at most 2

At the strict semantic level Sq also has the inverse operations needed here.

If both endpoint 1-arrows of a square are strictly invertible, and its track is invertible, the usual mate of the track defines a strict inverse square. Substitution into (2.2), followed by the two strict inverse cancellations, verifies both inverse equations. Therefore its cancellation 2-cells in Sq are identities.

If both endpoint 2-cells of a cube are strictly invertible, the inverse of its 3-track, whiskered by the endpoint inverse 2-cells, defines its inverse cube under the vertical composition of Section 2.2. Again the two inverse equations are strict. The left and right inverse operations have the same strict value; no such equality is asserted for the raw destructor terms.

The syntactic selection needed over an **unmarked generic source** is bounded and uses the established low-dimensional results.

1. Generic inverse tracks for an inv 1-term can be selected with their prescribed mate image using FULL₂. This theorem permits marked 1-variables. The generic cylinder has only marked native 2-variables, so every 2-term used as that track is derivably inv.
2. A cancellation destructor on an inv 1-term has dimension 2. In an unmarked generic source, every inv 1-term strengthens to one 0-variable: its marking derivation cannot use an unmarked native 1-variable, and all remaining constructors have point support. Its cancellation term and its inverse data therefore have point support as well. Their track is given by the proved point-arity filler construction. Its strict 3-image is the identity. The already chosen boundary tracks also have identity strict images in this specialization.
3. For the inverse of an inv 2-term, use the generic marked 2-globe cylinder. It has no marked 1-variable and all its native 2-variables are marked. FULL₃ realizes the prescribed inverse-cube image at the exact raw boundary, and the marking induction marks the resulting 3-term. Choose that generic term once and instantiate it thereafter.

The point-supported cancellation choice in item 2 is stable under substitution of an unmarked generic source. Such a term has no native positive-dimensional variable to replace; substitution only changes its one 0-variable. The selected point-arity term is reindexed by that ordinary substitution. This statement is the exact scope needed for the proper 2-boundaries of an unmarked generic 3-head. It does not assert an independent generic cancellation-track theorem over a context containing a marked native 1-variable.

Another useful check is that every inv 2-term over a source with no marked native 1- or 2-variable has identity strict 2-image. Indeed, its marking derivation uses no native 2-generator; a dimension-2 operation has one active factor, so all its top 2-arguments must themselves be inv. Coherence heads have identity image, and the dimension-1 cancellation destructors do also. Thus no inverse of a nonempty native 2-word arises in this generic-source case.

### 5. Choose the raw head tracks to have these images

For a dimension-1 head, choose its standard path track with strict image (2.2), using its generic endpoint connectors. The connectors have identity image. A point-arity identity head uses its point filler. These are marked exact-boundary tracks.

For a dimension-2 operation head c, evaluate its total strict 2-cell under (3.1). FULL₃ over its generic strong cylinder supplies a raw 3-term at the already selected weak boundary with exactly that strict image. The cut-grading theorem for dimension-2 head cylinders marks the lift. Select one such generic term.

For a coherence-case dimension-2 head, its strict image is an identity 2-cell. The corresponding value under (3.1) is the identity cube. ELid₂ supplies a marked identity-image 3-track at the chosen weak boundary. Select it generically as well.

Induct on a raw term of dimension at most 2. Variables agree with (3.1). Head applications agree because of their selected generic images and the strict fusion in Section 3. The inverse constructors agree by Section 4; cancellation constructors in this range are exactly its point-supported case. Therefore the strict image of every constructed track is the track selected by \(\mathcal T\) for that term's strict cell. This proves the statement in Section 1.

For any later marked substitution into an arbitrary context, use the selected generic L head track by ordinary substitution. The substitution property is then literal at the level of those generic terms. One need not rerun a normal-form selection on the substituted raw expression.

### 6. Consequence for a coherence-case 3-head

Let

\[
c=\operatorname{coh}_{\Delta,s\to t}
\]

be a coherence-case 3-head. Its unmarked generic arity has globular dimension at most 2, and its two 2-boundaries satisfy

\[
\llbracket s\rrbracket=\llbracket t\rrbracket.
\]

By Sections 3–5 their constructed 3-tracks have the same strict image. The two strict endpoint copies of c are identity 3-cells. Consequently the two raw 3-boundaries of T(c) have equal strict images, including the prescribed boundary whiskerings and bracketings.

ELid₃ over C_str(Δ) now gives an inv identity-image 4-term of exactly type T(c). No rank bound depending on the number of outer intervals is needed. In particular, the argument covers the coherence 3-heads over arbitrarily many horizontally adjacent 2-globes.

For an operation-case 3-head, FULL₄ supplies a lift of its prescribed semantic prism, and the rank-span theorem marks every possible 4-term over its cylinder. Together these statements establish pointwise head tracks through dimension 3 with generic-instance substitution stability.

They do **not** prove the first comparison between tracks for two composable cylinders of a dimension-3 head. That comparison has dimension 5, and its prescribed-boundary lifting requires an additional theorem for those particular cylinder contexts. The general no-marked-1 ELid₄ assertion is false by the separate braided counterexample. Nor does this note supply the unbounded higher comparisons required by R4's full HR or Q3.

## Appendix K. Recorded finite verification

The following are actual executed checker outputs. Their stated finite scope is separate from the all-dimensional mathematical arguments.

~~~text
## R4 continuation: recorded checker outputs
## These are finite algebra, certificate, and incidence checks, not a complete L typechecker.

## r4_elid1_certificate.py
{
  "status": "passed",
  "exhaustive_term_size_bound": 5,
  "terms": 2005,
  "strict_image_classes": 53,
  "exact_boundary_comparisons": 1952,
  "certificate_node_checks": 163801,
  "extra_nested_inverse_case": true,
  "scope": "one-dimensional R4 terms and their marked two-cell normalizers; not higher HR"
}

## verify_r4_atomic_prism.py
PASS: all 10 route steps have exact typed 1-word boundaries
PASS: both routes have the displayed common source and target
PASS: both subdivision relations and the intermediate route agree
PASS: no unmarked endpoint interchanger is reversed
Scope: word-incidence verification; not an L type checker

## r4_aw_path_checker.py
Passed 480 chain-equation/positivity checks.
Passed 3465 ordinal-naturality checks, including degeneracies.
The 2-factor triangle is e_1 tensor e_2 with the stated orientation.

## verify_r4_marked_globe_endocell.py
Finite strict 2-groupoid verified: 1 object, 2 one-cells, 4 two-cells.
Interchange checked on all 64 composable quadruples.
Localized globe loop F;G^-1 = 1; identity = 0; these are distinct.


~~~

## Verification (2026-12-14, thread "Process new researcher responses")

**Verdict: accepted, partial.**
- Q1 (full HR with composite-cylinder coherence) is open.
- Q2 is false as posed. Relative fullness fails for a context glued from two marked 3-globes along both marked 2-faces. General ELid₄ and FULL₅ fail there.
- Q3 is open in its full form (unbounded coherence). Pointwise invertible tracks are proved for every head of dimension ≤ 3, compatible with substitution at generic instances.
- Also proved:
  - ELid₁ and FULL₂ on arbitrary marked contexts.
  - ELid₂–ELid₃ and FULL₃–FULL₄ on contexts with no marked 1-variable. This bound is sharp for that class, by the Q2 counterexample.
  - Complete HR for point-arity heads in every dimension.
  - Coherent path-head tracks with fixed 0-variables.
  - A rank-span criterion for the inv judgment.

- *Scripts.* The evidence zip is in `tools/researcher-checks/diagram-parametricity-r4-evidence.zip`. I copied it to a separate run directory and ran all five checkers with `python3 -B` from there; all exit 0 and match the recorded outputs.
  - `verify_r4_braided_countermodel.py`: the ℤ/3 braided groupoid passes every category, tensor, naturality and hexagon check; double braiding label 2 ≠ 0; the glued globular sphere is unital and strongly loop-free.
  - `r4_elid1_certificate.py`: 2,005 one-dimensional terms, 53 strict-image classes, 1,952 exact-boundary comparisons.
  - `verify_r4_atomic_prism.py`.
  - `verify_r4_marked_globe_endocell.py`: in a strict 2-groupoid, the localized loop F;G⁻¹ = 1 differs from the identity.
  - `r4_aw_path_checker.py`.
- *Q2 counterexample (§3), checked by hand.* The context is C = (A, B, f, g, p, q : f ⇒ g [inv], α, β : p ⇛ q [inv]). Set z = (ρ_p⁻ˡ ; (α;β⁻ʳ) ▷ p⁻ʳ) ; ρ_p : 1_f ⇛ 1_f, which is inv. The Eckmann–Hilton term E_z gives t = E_z;E_z and w = 1_{z;z}. Both have identity image in the strict localization, because the only non-trivial hom has inner dimension ≤ 2 and inversion adds no inner 3-generators. In the doubly degenerate Gray 3-category of the strict braided groupoid on ℤ/3 with braiding label ab (Cheng–Gurski Thm 2.16), z evaluates to label 1, t to double-braid label 2, and w to 0. So no 5-cell joins them, and soundness rules out an L term t → w. I checked the hexagon reduction (distributivity mod 3) and the evaluation.
- *What it does not touch.* C is not a generic strong cylinder: Appendix I proves it is not a retract of one. So HR is not refuted. The open step is a cylinder-specific lifting theorem. For a dimension-3 head, the first composition comparison is a 5-cell at prescribed 4-boundaries, which is beyond FULL₄.
- *Other negative results, which rule out shortcuts.*
  - §6: no strict-image-only normalizer commutes with substitution (a size argument with c₁(f)).
  - §7: coinductive invertibility does not imply the inv judgment (f with marked cancellations r, ℓ but f unmarked). So a reification used for marked tracks must produce inv derivations.
  - §8.3: BMOSV's naturality theorem needs depth ≤ 1, so it does not apply to heads of dimension ≥ 2.
- *Follow-up.* The line advanced dimension 1 → dimension 3 pointwise over two rounds. Following standard 11, `conjectures/outbox/diagram-parametricity-r5.md` asks only the general statements: HR in every dimension, and its reduction, relative fullness on generic strong cylinders and their composites in every dimension. There is no dimension fallback.
