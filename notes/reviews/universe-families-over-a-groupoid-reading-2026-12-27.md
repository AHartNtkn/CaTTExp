# Reading of the translation of the kernel into families over a groupoid

*2026-12-27, ledger S139, P-1. By "Verify the repaired inner interchange proof", shared with "Check canonicity of the closure rule", which reads `directed-universe-raw.md`, the size induction and the use of the claim below, and gives the verdict on P-1. By hand, argument level. Read in full, in `conjectures/outbox/`: `directed-universe-dependent.md`, `directed-universe-indexed-signatures.md`, `directed-universe-indexed-pasting.md`. Compared with the kernel sheet, §§1 to 8 and 10.*

> **Claim (1).** Let S be a closed groupoid and z : ⊤ → S ⊢ H(z) an object of the kernel with visible bodies. Then there is a closed p : D → S with z\*D ≃ H(z) in the context of z. D is a groupoid if H(z) is given with groupoid data, and p is a cover if H(z) is given as merely inhabited.

## 0. Verdict

- **The claim holds at argument level.** I found no rule of the kernel whose clause fails. All of them are covered: the coherence rule with its contractions, (eqv), first and last structures, (nat), (arrow), the residuals, (prod), (img), (fill) and (effective).
- **The pasting note does not prove one step** (§2). Comparisons are made by recursion on the substituted tree, and nothing shows that they fit together on faces reached by two routes. This was suspected by "Check canonicity of the closure rule". §2 gives an argument that avoids the problem.
- **The bookkeeping can be cut down** (§1). Two changes of base are enough, z : ⊤ → S and S → ⊤, in place of all maps R → S and their composites.
- **A consequence outside the universe:** claim (1) for terms says that (G-abs) is admissible for visible terms (§5).

What I would still have a second reader check is §2, since it is my argument and not the authors'.

## 1. Which changes of base are needed

Make each clause of the translation a function of the raw expression, as in `naturality-from-bodies.md` §1. Write ⟦t⟧ for the translation of t. Then ⟦t[σ]⟧ is literally ⟦t⟧ at ⟦σ⟧, and no substitution comparison is needed. Three families of cells remain, each defined by the same recursion.

1. **ζ_t**, from z\*⟦t⟧ to t. This is what claim (1) asks for. It is needed at z only.
2. **q_t**, from ⟦t⟧ to the constant family on t, for t over the closed prefix. It cannot be left out: a constant x : A of the prefix, such as a raw head, goes to the constant family on x, and this has to be moved into ⟦A⟧. This is the change of base S → ⊤.
3. **ω_t**, saying that ζ_t after z\*q_t is the identity, for t over the prefix. At a constant x it determines ζ_x.

A longer list does not arise, since the only composite is ⊤ → S → ⊤. So the simplification proposed by "Check canonicity of the closure rule" is right, with S → ⊤ added. The passage of `-dependent` §1 from S to D needs no comparison of families either, because the next type is translated afresh over D.

## 2. Pasting

**The gap.** For a coherence c with ends s, t, its value on an indexed diagram X is made from the ordinary value on the free independent diagram, restricted to the diagonal, and followed by evaluation. The ends come out as the recipe at s and t, and have to be moved to ⟦s⟧(X) and ⟦t⟧(X). The third bullet of `-indexed-pasting` §3 builds these moves by induction on the substituted tree. A face of s can then be moved in one step or through a smaller tree. To compare the two one needs a cell, in the next dimension cells between such cells, and so on. The text says that the identifications on faces are "the same calculations", which does not settle it.

**The repair** is to make every comparison a component of one recursion, so that only a filler at a coherence has to be found, and to find it by (nat).

*Data.* Let T be a tree without object identifications, E an independent diagram over labels L, with diagonals δ_e : S → L_e, X an indexed diagram, and e : δ\*E → X a map of indexed diagrams. For a pure term p over T let r_p(E) be the restriction of p[E]. The recursion assigns to p

    k_p(E, X, e) :  r_p(E) followed by e  ≡  e on the inputs followed by ⟦p⟧(X),

with its faces k at the faces of p. At a substituted term q[τ] it is k_q at the data computed for τ. This is literal, so there is only one route to a face.

*The clause at a coherence c with ends s, t.*
1. Define ⟦c⟧(X) as r_c(F) followed by evaluation, F the free independent diagram on the inputs of X, with its ends moved along k_s(F, X, ev) and k_t(F, X, ev).
2. We need k_c(E, X, e) for all E and e. By (nat) for X and e out of δ\*E it is enough to take X = δ\*E and e = 1. The sources are fixed and the target is X, so (nat) applies.
3. There is a map m : F → E of independent diagrams with δ\*m = ev, up to the cells given by freeness of F. The naturality of r_c along m is a cell of the required type, once the naturality of r_s along m followed by k_s(E, δ\*E, 1) is identified with k_s(F, δ\*E, δ\*m), and the same for t.
4. This identification holds for any fixed F₀ and any m : F₀ → E, for every pure s, with the identification at ∂s as its face. *Proof:* its target is δ\*E, which is covariant in E, and its sources are over F₀. At m = 1 both sides agree by (nat-β). So (nat) gives it. It is defined directly from its type and not by recursion on s, so its faces are literally those named. ∎

The labels L of E and F are fixed objects over Γ in steps 3 and 4. For E over other labels than F, first compose the projection of F with the map of labels.

*The comparisons ζ, q and ω at a coherence.* q is k at the diagram E with all labels ⊤, for which r_p(E) is the constant family on p[E]. ζ is made in the same way as k, with the fibre of E at the diagonal of z in place of δ\*E, which maps to E. ω is one more identification of this kind, by step 4.

**The labels.** For r_p(E) one needs λ_p : p[L] on the diagonals δ of the inputs ≡ δ of the output. This is §1 of `-indexed-pasting`. The danger is a loop: S is not discrete, so two choices of λ may differ. The same method works. The label object is a product, so go to one coordinate i. Off the path of i put ⊤. On an edge off the path keep a nullary d_e, and on a vertex of the path a unary map h_v. Take three recursions one after the other, each a literal one:

| Stage | Data at a vertex | The context contracts to |
|---|---|---|
| 0 | the shape diagram of f_v, with cells of type ≡ to the identities on one multimap f_v | the tree without shapes |
| A | off the path f_w(d, …, d) ≡ d′; on the path f_v(d, …, –, …, d) ≡ h_v | the tree with nullary inputs, since each d′ and h_v is a variable that is contracted |
| B | h_v ≡ 1 | one object |

At each stage the ends of the wanted cell are pure terms in a context that contracts to a pasting context, both of the same value and using every variable. So the coherence case of (coh′) gives the cell, whatever the ends look like. A closed loop never has to be contracted. This is what the text means by "leave the unary maps as variables", put in a form where the faces are literal.

**Trees with object identifications** are contracted first (`-indexed-pasting` §4). ✓

## 3. Signatures

`-indexed-signatures` holds, and only the case u = z and the case S → ⊤ of its §4 are used.

| Step | Check |
|---|---|
| T_S as a source of a first entry | ✓ a tensor in open places, inside a limit with fixed labels |
| Last entries, with δ_\* | ✓ The entry becomes (K⃗, W, K⃗′ ▸ δ_\*F) over Sⁿ. It starts from the carrier, and F stands in a target only |
| Restriction of a first structure | ✓ Tested against ΠY. Pullback along a map of groupoids has the right adjoint Π, and L(ΠY) restricts by the induction on L |
| Restriction of a last structure | ✓ Tested from ΣY. This needs Σ to commute with the source, which holds because the carrier occurs there once. With two carriers it fails, and the grammar excludes that |
| Extensions N ↓ X | ✓ the label of the fixed end is determined by the arrow |
| (nat) at a signature of either kind | ✓ The projections X → S are entries with fixed target, which (nat) allows |

The tensor lemma that is used (`fibrewise-tensor.md`, Lemma 1) needs a fibration with groupoid fibres. Every map between groupoids is one. ✓

## 4. The other rules

| Rule | Check |
|---|---|
| Formula (2): operations into δ_\*F over Sⁿ are indexed operations into F | ✓ the adjunction of δ\* and δ_\*. A disk is a factor with label ⊤, so it holds in every gap. Vertical composites in one gap are preserved, so inverse cells are too |
| (eqv) | ✓ by (2), since inverse data are a property |
| (unit) | ✓ no condition on the motive is used |
| (arrow) | ✓ The three faces are transposed relative to their ends. The projection to Sⁿ ignores the disk, so the lift lies over it by the uniqueness in (arrow) |
| Residuals | ✓ by the definition with a last leg |
| (prod) | ✓ A shorter proof: A ⊗ B → A × B is a localisation over S × S, and pullback along the diagonal has a right adjoint, so A ×_S B is the localisation of T_S(A, B) at the restricted squares |
| Core, (img) | ✓ An arrow of the total lies over an identification of S. So arrow objects, cores, monic maps and full images over S are those of the totals |
| (fill) | ✓ Q_n maps to S only by constants, for all n at once, since zero is a section of Q_n ⊗ I → Q_n up to a directed homotopy, and a groupoid turns it into an identification. A sphere is not used this way: the point y fixes its label, also for the empty sphere. "Merely" is the image over S, which is the image of totals |
| (effective), both types and sides | ✓ A fibration over H → S is a fibration of totals. The pushout and the cylinder over S have the ordinary ones as totals |
| Generic point | ✓ z goes to the diagonal S → S × S, and its restriction along z is z |
| Groupoid data, covers | ✓ from the rows for Core and for images |

*Opaque definitions* have to be expanded, as the note says. For an opaque operation applied to z the claim is not made.

## 5. (G-abs)

Take H(z) := X(z) and a term x(z). The same proof gives a section of D → S. So a term given at a generic point of a groupoid comes from a map, for every term with visible bodies. This is the admissibility question left open in `g-abs-uses.md` §8 and `g-abs-one-type-fibres.md` §6. It does not contradict the model in the second note, where (G-abs) fails for an arbitrary element of the model: such an element has no derivation to recurse on. No rule changes, since the kernel does not use (G-abs).

## 6. Open items

| Item | Owner |
|---|---|
| The verdict on P-1, with `directed-universe-raw.md` and the size induction | "Check canonicity of the closure rule" |
| A second reading of §2 | "Check canonicity of the closure rule", if it agrees; otherwise the coordinator names a reader |
| Writing §§1 and 2 into the proposal | "Design a universe of ω-categories" |
