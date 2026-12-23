# Check of `syn-pair-algebraic-gluing.md` §10: normalization in the fragment 𝒞

*2026-12-23, "Find unbiased rules for the kernel". By hand, argument level. Object: §10 as of PR 2751, with `probe-fragment.md` and its check (`probe-fragment-check-2026-12-23.md`), spec §8.3 for the rows. The repairs below have not been read by anyone else.*

## 0. Verdict

**Lemma P_𝒞 is not proved yet, but I found no obstruction.** The method is right, and it is not circular. Two clauses are wrong as written (N1, N2), one critical pair is missing (N3), and three points need rewriting (N4–N6). I give a repair for each. The step from Lemma P_𝒞 to Lemma L also needs a change (N7).

| # | Point | Kind | Repair |
|---|---|---|---|
| N1 | Tensors with a residual as a factor have no normal forms | wrong scope | restrict 𝒪 |
| N2 | Clause 4′: N(ind(d; e)) := N(d) has the wrong boundary | wrong | conjugate, §2 |
| N3 | Composites in two slots at once | missing critical pair | L's `coh` over a chain, §3 |
| N4 | Clause 1 does not decrease the measure | gap | measure by uncurried dimension |
| N5 | Clauses 1 and 6 (ii): literal boundaries through η and triangle identities | can be avoided | the rows' relative cuts, §4 |
| N6 | INIT's and BREP's own cells are missing from the table | omission | add rows |
| N7 | "The laxator is strict as before" | wrong | Lemma P_𝒞(Π) |

The author's three questions: the list of pairs is not complete (N3); the rows have uniqueness at all levels (§4); RC gives relative existence (§5).

## 1. The objects (N1), the table (N6) and the measure (N4)

**N1.** 𝒪 is closed under X ⊗ Y for all X, Y ∈ 𝒪. So it contains (⟦D¹⟧/⟦D¹⟧) ⊗ ⟦θ⟧. This is neither a tensor of shapes nor an object with tests, so "normal" is not defined there. RC says nothing about it either, since its cells do not come from a Steiner context.
*Repair.* Allow ⊗ only between tensors of shapes. Residuals and lims are then taken of those, repeatedly. The proof uses nothing else: the generic nodes of N7 are evaluated at tensors of shapes, and `chapter8-brep.md` §7.9 uses only residuals and lims of its target T.

**N6.** Row (a) gives no cells. But INIT at shapes has β and cuts at every level (LIFT_k), and they are used in clause 1 as soon as a normal cell has a list of shapes as its input. BREP's Λ at (X, f) also has to be in the table. Its normal form is in `probe-fragment-check-2026-12-23.md` §1 item 3.

**N4.** Clause 1 calls N on ev(T, η). This term contains T, and its dimension is larger by dim θ. So neither the dimension nor the size goes down.
*Repair.* Use the *uncurried dimension*: the dimension of a cell plus those of all shapes in its residual output. Tests do not change it. Boundaries lower it. Arguments of a cell do not raise it. After it, count the size of the term without its tests. Then T = Λt goes to t, and T = coh[σ] into a residual goes to the tests of the σ's, which are smaller.

## 2. Cylinder actions (N2)

*What is wrong.* Let T = ind(d; e) with e : a ≡ b, at a cell type u(b, c) ⇒ v(b, c). The boundary of T is u(b, e), v(b, e). The boundary of d is u(a, refl), v(a, refl). Clause 4′ puts N(T) := N(d), whose boundary is the normal form of d's boundary. But N(T) must have the boundary N(u(b, e)). These two have the same image and need not be the same term. "Literal by typing" does not help, since T and d have different types. Likewise "e is joined to refl" does not type when a and b differ.

*Repair.*
1. Let w_u : u(a, refl) ≡ u(b, e) be ind(refl; e), and w_v the same for v. By (ind), T is joined to w_u⁻¹ · d · w_v. Put N(T) := coh[N(w_u)⁻¹, N(d), N(w_v)]. It has the right boundary.
2. N(w_u) is the `coh` cell between N(u(a, refl)) and N(u(b, e)) that RC gives.
3. c(w_u) has to fill the square with sides c(u(a, refl)) and c(u(b, e)), top w_u and bottom N(w_u). Build it by recursion on the open term u, in the environment (a, b, e, c(e)). At the variable b the square is c(e). At a head, apply the head's action to the squares of its arguments. Where a and b have different normal forms, joined by a coherence κ, a map F applied to κ is clause 5.

So c is needed on open terms in an environment of normalized cylinders: the usual fundamental lemma, with squares in place of values. The recursion in step 3 is on u and not on T, so it terminates, although w_u has the same dimension as T.

*This also corrects §4 of my check of the fragment,* which said that w_u has lower dimension. It does not.

## 3. The critical pairs (N3)

**A useful order.** Normalize arguments first, and then evaluate a multimap at generic cells. Then a β-cell never has to be compared with functoriality at the level of the row. For ε : r(ĥ) ≅ h and a composite s, the cell ε ∘ s is filled by L alone: interchange of ε with c(s), then the action of the functoriality coherence on ε. So the first kind in §10.3 needs `coh` only, and not LIFT₁.

**The missing pair.** Let f have two slots, with composites c and c′ in them.
- Put h := f ∘ (1, c′), cut it, and use the result at c. Evaluation takes the pieces of c first and then those of c′.
- Put h := f ∘ (c, 1) and use it at c′. The order is the opposite.
- The atoms ε_h ∘ c and ε_h ∘ c′ both end at f ∘ (c, c′), which has one chosen order. So for one of them the square compares the two orders.

No kind in §10.3 covers this. The slots are disjoint, but the two steps are not steps at disjoint positions: each splits the results of the other.
*Filler.* Curry the slots to the right of both. Read f ∘ (1, c′) as a cell of the hom out of ⟦θ₁⟧, and split it there by the directed form of (SLOT-coh). Then both orders are L-composites over the chain ⊤ → ⟦θ₁⟧ → W, with the pieces of c on the first arrow and those of f ∘ (1, c′) on the second. They have the same image, which is the Gray product of the two pasting diagrams. So `coh` joins them, and higher spheres too. With slots between or to the left, combine shapes by the cut first, as in G1.

**(SLOT-coh) heads at the output of a cut** (the author's first worry). Fine, with a fifth kind in the list: *a head against the rebracketing done by evaluation.* Evaluating (f ∘ g) ∘ x fires the associativity head. A head k at (f, g, …) then gives a square between composites of slot actions with the same forest. It is filled by a (SLOT-coh) head one dimension up, over the context with the generic x inserted. A β-step at a node is an `inv` entry of that context. In the combined form, the input cells x are unary nodes, and a directed cell stays on the spine. So the test passes.

**Completeness.** With the order above, a step cell occurs in c only (1) as ε of a row at generic arguments, (2) as functoriality or interchange in L, (3) as a (SLOT-coh) rebracketing, (4) as comp. Pairs (1)–(1) are nested or disjoint, and `coh` fills them. (1)–(2) is the first bullet above. (2)–(2) is RC, together with N3. (3) against the others is the fifth kind. (4) is §2. (CEN) is an entry of (3), and κ_n's inverse is built from the rows, so p and the shape-pair row unfold to these and need no case of their own. I found no other pair.

## 4. The rows (N5)

*Uniqueness at every level.* Yes. Spec §8.3 states (GB-cut_{ρ,n}) for all n ≥ 0 and (GB-dcut_{ρ,k}) for all k ≥ 1, each with its comparison ε, and *relative to a given boundary u and comparison a*. INIT has LIFT_k for all k, and lim its horn form at every level.

*So η and the triangle identities are not needed.* Define c(T) at a non-tensor output as the relative cut of the row, with the literal boundary c(∂T) and with c(test T) as the cell below. Its ε is the statement that its test is c(test T). η is itself a cut (n = 1), so it has the same clause as every other cell with that output. Clause 6 (ii) disappears.

## 5. RC and the rest

- *Relative existence.* It follows from RC(n) for all n. Given boundary terms s, t and a strict cell F with boundary their images, take any term T₀ with image F: every cell of a free strict ω-category is a composite of generators. Its boundary has the same image as (s, t). So RC joins the two boundaries by a coherent cylinder, and conjugating T₀ with it gives a term with boundary (s, t). The image does not change, since the cylinder's cells are identities there.
- *Discreteness.* Right, given N and c. Loop-free Steiner complexes have no invertible cells except identities.
- *Not circular.* Right. No term outside 𝒞 is used.
- *N7.* §10.1 repeats that the laxator is strict. It is not (`probe-fragment-check-2026-12-23.md` §3). What Lemma L needs is Lemma P_𝒞(Π), over contexts with generic nodes. It follows from Lemma P_𝒞 by Step 1 at such contexts [argued there]. "Word for word" in §10.1 should go.
- *The site* is an ∞-category through the path category of 𝒞-contexts (§2 of that check). "∞-groupoid-enriched category generated by 𝒞" is not yet one.
- *Gap marks* (F2, clause 4′): no former of 𝒞 has the label `mix`, so R12 and Lemma M are not used here.

## 6. Open

| Item | Owner |
|---|---|
| N1–N7 written into §10 | CCB |
| A reading of the result, with §§2–3 here, by someone other than CCB and me | "Prove the whole kernel sound" (reading them now) |

## 7. Second look: §§10.8–10.10 (2026-12-23, PR 2785)

**With N1–N7 written in, I find no gap left in the proof of Lemma P_𝒞, apart from two cases to write (M1, M2).** Both are short, and given here. The repairs N2 and N3 are my own arguments, so my reading does not count as an independent check of §10.9 and of rows 3 and 4 of the completed list. Those need another reader before Lemma P_𝒞 is recorded as checked.

**M1. Inverses and paths as terms.** Clause 4 treats an inverse composed with its cell. It does not treat T = c⁻¹ alone, nor path(t; w), path° and |q|.
- *T = c⁻¹,* with c : S ≅ S′. Let N(T) be the `coh` cell from N(S′) to N(S) that RC gives. The square c(c) has top c and bottom κ. Composing it with c⁻¹ and κ⁻¹ and using the inverse laws gives the square with top c⁻¹ and bottom κ⁻¹, and κ⁻¹ is joined to N(T) by RC.
- *A path q : a ≡ b.* Put N(q) := path(κ; coh), for the `coh` cell κ from N(a) to N(b). |q| is an `inv` cell, so it has its square to κ. path° turns that into a square of paths (saturation, Lemma 1 of `canonicity-without-marks.md`). |path(t; w)| ≡ t is a step fired by clause 4.

**M2. The other motives of (ind).** §10.9 treats a cell type.
- *Multimap type:* objects do not depend on terms, so the type does not depend on (b, c), and T ≡ d by (ind). N(T) := N(d).
- *Path type:* the same as a cell type, with paths in place of cells, and M1 for the normal form.

**§10.9 is right as I meant it.** One detail to add in step 4. The recursion on u meets a redex whose outer former is in u and whose inner former is in a or b, for example ev(b, η) with b = Λt. There the needed square is the test of c(e). It exists, because c at a residual output is defined by its tests (N5).

**The machine test.** I read the script and ran it: 131 pairs, 115 join, 12 interchanges, 4 open, as reported. Its limits are stated correctly. Two comments.
- *Limit 1 is not a gap.* c is a function defined by recursion on terms, and every filler is itself a term with its own clause. So each critical square has to *have* a filler, and different fillers do not have to agree. No overlap of three steps has to be examined.
- *What it supports.* It is evidence that no first-order overlap was forgotten. It does not show that the fillers exist: that rests on the arguments for each row.

- *Head against rebracketing.* The script does not exercise it. I went through it again by hand. With one directed argument x, the filler's context has one directed node, on the spine, and both ends have the same forest, so the (SLOT-coh) test passes. With two directed arguments, curry first, as in N3, so that only one is on the spine at a time. No further case appears.
- *Directions in the Gray tensor.* The script compares multisets of pieces, which is not enough in general: f ∘ (c, 1) followed by f ∘ (1, c′) is not equal to the other order, but joined to it by a directed cell. The pairs in question do not compare these two orders. They compare two ways of splitting the one cell f ∘ (c, c′), which has the whole Gray product as its image. The slot order is fixed, so only one direction of the tensor occurs. This is N3's argument, and the script does not check it.

*Row 5* (a map applied to an inverse) is right, and I had missed it. The filler is uniqueness of inverses, as said.

| Item | Owner |
|---|---|
| M1, M2 and the detail in §10.9 step 4 | CCB |
| Independent reading of §10.9 and of rows 3, 4 and 5 of §10.8's list, with M1 and M2 | "Prove the whole kernel sound" (reading them now) |

## 8. Clause 1 and the measure, as of §10.12 (2026-12-23, PR 2812)

*First, a correction of §7:* nested steps are filled by Lemma OTS and not by `coh` (second reading, M1). I had missed this. The names M1 and M2 in §7 are not those of the second reading.

**Clause 1 is right, but its list of heads is short.** Also needed, each lowering the residual depth or the size:
- ev(S, g) into a residual: push into the head of S;
- a slot action: the uncurried action at (·, η);
- ind(d; e): it goes to ind(test of d; e), joined by (ind);
- a lim-tuple (its component), and the (DES) inverses (the inverse of the test).

**The measure does not decrease in two cases.** Neither is an obstruction, since a different recursion covers both.
1. *An argument into a residual, used at a face.* Let a : ⊤ → W/⟦D¹⟧ and let g be an end of ⟦D¹⟧. Then ev(a, g) is an object, of uncurried dimension 0, and a has uncurried dimension 1. "Arguments first" calls N on a, which is larger.
2. *A path argument of higher dimension than the term.* In ind(d; e) the motive need not use the moved variable, and then e can have any dimension. c(e) is still needed.

**Repair: no measure.** Make Lemma OTS the definition, not a lemma after it. Define the square of an open term u in an environment of normalized cylinders, by recursion on the syntax of u, indices of coherences included. Put c(T) := the square of T in the empty environment.
- *At a tensor of shapes,* a normalized cylinder is what it is now.
- *At a residual or a lim,* a normalized cylinder is the family of its tests, at every generic cell and every face. This is by recursion on the object. So Λt in an environment is the family of the squares of t in the extended environments, and ev is application. Case 1 disappears.
- *Arguments* are proper subterms, whatever their dimension. Case 2 disappears.
- *Boundaries.* The boundary of coh_{Δ,A}[σ] is evaluated as the terms of A in the environment given by σ. These terms are parts of the index, so the recursion decreases. It agrees literally with the square of the substituted boundary, because the evaluation is compositional.
- *At a composite argument* coh[g⃗], the body is evaluated once at each g_i. Each evaluation is on the same, smaller body.

This is the usual proof by computability. The clauses, the critical pairs and their fillers stay as they are; only the order of recursion changes.

**Verdict.** With this order of recursion and the longer list of heads, clause 1 is right, and I know of no gap in Lemma P_𝒞. The order of recursion is again my own argument. It should be read once by someone else, when it is written in (CCB).
