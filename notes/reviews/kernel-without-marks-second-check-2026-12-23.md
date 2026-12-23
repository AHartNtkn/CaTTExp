# Second check of the kernel without marks (S101): is anything smuggled in?

*2026-12-23, by "Find what was smuggled into the kernel". Objects: `kernel-without-marks-rules.md` (the draft), first Theorem 5.1 and §3; `kernel-without-marks.md` (N) as revised; `kernel-without-marks-full-and-cores.md`. The question: does anything prove more than its stated purpose, or put back under a new name what we took out? By hand, argument level. The two lemmas of §8 were compiled against `Design/InvertibleCells.v` (PR 2534).*

## 0. Verdict

**The design holds, and I recommend it with four repairs (R1–R4). I found no strength beyond the present kernel once they are made, together with C1 of the conservativity check (§3.3).** As written, one rule collapses (R1) and Theorem 5.1 is wrong for one class of formers (R4).

| | Finding | Weight |
|---|---|---|
| R1 | (fib) states its guard for members only. As the box reads, a cell clause may be filled by a projection of the instance being defined, and then every map is a cocartesian fibration | **collapse**, a wording repair |
| R2 | An entry d : \|c\| ≡ r in a signature is an `ind`-term about sorts, and nothing says what polarity it has | gap |
| R3 | "≡ over any type" admits ≡ between elements of a fibration type, against §3.1. Dist hides the evidence that it depends on | gap |
| R4 | Theorem 5.1's translations are not the identity on formers whose signature has a marked entry, so on no pseudo colimit | the theorem needs a smaller scope, or labels |
| R5 | (fib) lets a member move along any ≡-cell, and the present rule only along limit comparisons. Sound, but it is wider | state it |
| R6 | The label in (SLOT-coh) **is** a mark under another name. It adds no strength, and it is the last one | say so |
| R7 | The duality D has to fix a convention for ≡ | choice, with a reason |
| R8 | The standing constraint of (G-abs) rests on the word "marks" and has to be restated | wording |

## 1. Was something put back under a new name?

| New name | What it is | Verdict |
|---|---|---|
| ≡ with (ind) | (CYL-ind). At a type t ≡ u it is (CYL-ind) at an entry that carries `inv` with its own evidence. Since S97 no comparison of evidence is asked, which is exactly the form that (ind) needs | the same strength (§2) |
| the six witnesses of (path) | the present primitive sources of `inv` | honest: a list, and no closure rule is hidden in it |
| (ind) with an entry (b, e : Cocart(b)): d at *one* e, the conclusion at *any* e | "`cocart` is a property", as a rule. S97 removed (PROP) for users' marks, and this clause is what remains of it for the five built-in ones. It is in (CYL-ind) today | the same strength. It is **not derivable** from the rest, because formers take e as an argument. List it as a primitive that rests on `property-certificates.md` |
| types Cocart, …, with elements | the marks. A type can hold a hypothesis about any term, not only about a variable. In (M) one declares y with the mark and an `inv` cell to the term | the same strength, given R3 |
| (fib) | (FIB-coind) | the same with R1. Slightly wider by R5 |
| μ, and `mix` on a cone target | they compute the context of cones, and no rule reads them about a term | labels in the proper sense |
| `inv` on a cell of a planar context | a marked variable. Here the *side condition* reads it: it collapses the class of the cell. So it is not "as an index keeps μ" | R6 |
| terms gp(e), (tr-mark), (LOC-fib) in Cocart and Dist | primitive elements beside (fib) | present rules. §3.2's "the introduction rule of those types" should not suggest that (fib) is the only one |

**R6 in detail.** The clause has one input that is a mark, `inv` on a variable, and it asks for an element of Inv(x[σ]) at a substitution. That is (S-mark) and "a substitution preserves marks", for this one kind of context. Nothing propagates it, so it is not the judgment coming back. It proves nothing that the present clause does not: the same contexts, fewer types (no destructors), and the same premise at σ. The element i does not matter up to ≡, by 3.2 and (ind). An equal form without a label is an entry c : x ≡ y in the planar context, with |c|, for c a variable, read as an identity. That would be an exception in the side condition. Both are acceptable. The text should say "one marked context form remains", and N §0 should not say that every mark on cells goes.

## 2. (ind), identity types and univalence

(ind) with comp as a cell is the elimination rule of an identity type, at every type of the kernel. (path) with the witness `data`, at objects, says that an equivalence gives an element of a ≡ b. In type theory the two together are univalence. So I looked for it in the present kernel, and it is there: (CYL-ind) allows an object as its entry, and `kernel-soundness.md` §46.3 reads that case as the univalence of the gluing at objects. **The strength came in with (CYL-ind) (S89), and ≡ is its natural type.** Whoever doubts it does not avoid it by keeping marks.

What an identity type could add, and does not:
- *No universe.* ⋆ is a type of the grammar and not an object, so nothing classifies objects.
- *Loops are not trivial.* The motive has a free end.
- *No function extensionality.* f(x) ≡ g(x) at a generic point does not give f ≡ g. The one rule of this kind is (G-abs), at groupoids, as now.

**The motive ⋆ (open item of §10 of the draft).** It can be excluded with no loss. A = ⋆ does not depend on b and c, and d is an object over Γ. For any c, ind(⋆; d; b, c) ≡ d, by (ind) at that type [Rocq, `const_motive`]. So the rule only makes second names for objects that exist, each of which would need a place in `lim`, `acc` and "over Γ alone". Families F(b) are related by (ind) at the type F(a) ≡ F(b), which stays.

## 3. The draft

### 3.1 (fib): R1, R3, R5

**R1. The guard.** The box says that the recipe gives "a term over Θ_j for each cell clause", and puts the condition "no fib_j(𝒞; –) occurs" on members only. The prose after it says the right thing, but the rule is the box. With the box alone, take a generic map p : E → X, and one template that concludes Cocart(p), with e := fib(𝒞; id) and the recipe ℓ := π_ℓ(e), η := π_η(e), ε := π_ε(e), n := π_n(e), τ := π_τ(e). Each has the type that its clause asks for. The clauses h and w are members, instances of templates that are filled in the same way. So every map is `cocart` and `cart`, which gives ∅ ≃ ⊤ with descent (S82, D1). *Repair:* "for each cell clause a term over Θ_j **in which no fib_i(𝒞; –) occurs**, for any i". The stages have to be in the box too: instances of an earlier stage count as finished in a later one, since the *type* of w mentions h.

**R3. Types over fibration types.** N §1.1 allows ≡ over any type and refl at every type. §3.1 of the draft says that elements of fibration types have no ≡ between them. The grammar should exclude them: B in t ≡_B u is ⋆, a cell type or a multimap type. Then also:
- comp does not exist when A is a fibration type, since its type cannot be written;
- a fibration type is not allowed as an entry of a signature, of an index or of a pasting context. An entry e : Cocart(p) over a sort E would make an initial object of fibrations, which no soundness row covers and which is the closest thing to a universe in reach. The present table of marks on entries excludes it, and the table goes, so the exclusion has to be written;
- the lift that Dist_p(χ) compares with is π_ℓ of an element e of Cocart(p). So the raw type has to be **Dist_{p,e}(χ)**, and likewise DistPres and CC. Otherwise types are not unique. Two choices of e are related by the clause of (ind) for entries with structure.

**R5. Moving a member.** Today a member may be moved along a displayed limit comparison. The draft allows any ≡-cell free of 𝒞. I believe that this is sound: let V be the instances closed under such moves. The data of a moved instance are the recipe's data moved by (ind). Its hom clause is the hom clause of the instance, moved along the induced cell, so it is in V. For a clause "for every δ", move δ back, apply it, and move the result forward. So V satisfies all clauses. The check of (FIB-coind) argues for paths in general in the same way. But then (M_e) in Theorem 5.1 needs the same width, or F does not translate every certificate. The motive of the move should be a fibration type of the moved map only, with no structure on the entry. Otherwise the structure at the end b₀ could be an instance.

**Claim 3.1 holds.** It says that projections of an instance are joined to the recipe's data.
- *First five entries.* ζ_ℓ and ζ_ε of `property-certificates.md` §4.1 use ℓ, η, ε, the naturality of ε, and the triangle τ_r, which is derived from the same five. ζ_η and ζ_τ use the pseudo pullback along Φ, a limit. Nothing asks where the two families come from. The recipe's five entries are free of 𝒞 by R1, so they are such a family. The first five entries may be compared before h and w are looked at, so there is no circle.
- *h.* The recipe's member and π_h(e) have the same type, because the hom map does not mention the evidence. The claim then applies to these two elements.
- *w and the types Dist, DistPres, CC.* One step is missing. π_w(e) and the recipe's w speak about Dist for *different* evidence for the hom maps. They are compared after moving along the comparison of the stage before, as §4.1 does with ε ≅ ε′ ∘ ζ_ℓ r. With that, the claim is right.
- "Joined" means joined by a cylinder: from η on, the two cells have different types.

### 3.2 Signatures: R2

§2 turns `inv` on a (CELL) r : u ⇒ v into the entries c : u ≡ v and d : |c| ≡ r. In N §1.1, |c| is ind(u → v; 1_u; v, c). Here u, v and c contain sorts. `ind-without-marks.md` §1.3 allows ind in a positive context only if no sort occurs in it, because a sort inside A or d has no polarity. So d is not an admissible entry. The same problem occurs in the base part r° : r ▹ T(!) ≡ β of (CELL≡), since whiskering a ≡-cell is an ind-term, and in every cocone with a label, so in every pseudo colimit.

*Repair, preferred.* Keep `inv`, `ps` and `mix` on a signature entry as **labels**, exactly as `mix` stays on a cone target. The entry is the directed (CELL) or (OP) of today, with the present table of allowed marks. The context Γ, Δ is computed to contain Inv(r) or Inv(□_r), and a model has to supply an element. No |·| appears in the signature.
*Alternative.* A polarity clause for |c| and for whiskered ≡-cells: they have the variance of their ends. That is true in the models, but it is a new clause in `acc`.

### 3.3 Theorem 5.1: R4

**What holds.** The two translations are strict, and they commute with substitution, because each clause goes to one term with parameters. F at (ind) over B = (a ≡ b) uses (CYL-ind) without comparison of evidence. N 3.3 is what makes c ≡ c′ ↦ "an `inv` cell" right. The step "over marks" is right: x for c, the comparison at x for d, and A mentions neither. The second assumption is needed as stated.

**What fails.** The proof says that both translations are the identity on plain statements. Let A contain μ(X, …, r^{inv}). G sends it to the signature with r, c, d. F sends that to a signature with r, c^{inv} and d^{inv}, which is a different object. So the round trip does not fix A. The definition of *plain* says "no marked entry", and if that is meant for entries under binders too, the theorem is true, but it then excludes every pseudo colimit, every signature with an `inv` or `ps` cell, and every `grpd_k` sort. That should be said.

**With the labels of R2 the restriction goes.** The former is then the same raw term in both kernels. Under the binder, F sends the computed variables c and d to r with its mark and to the comparison, and G sends the mark of r to (c, d). This is the step "over marks", carried out inside the binder. So the theorem covers all formers other than FULL. This is a second reason to prefer labels.

**§5.3, from (P) to (M):** right. Forgetting evidence and computing projections is a function on terms that commutes with substitution, and it respects types because λ(e) : t⁻ˡ(e) ; t → 1 goes to l : s ; t → 1. I agree that the other direction is open, and that it does not matter for soundness.

**So "nothing in strength" is justified in this form:** every plain statement that (P) proves, (M) proves, by F. For statements about invertibility of a given cell, the two agree clause by clause.

**Read after this check: C1 and C2 of `kernel-without-marks-conservativity-check-2026-12-23.md`.** I agree with both, and I had missed C1.
- *C1.* (ind) in (P) may have a motive that contains the label `mix` at objects that depend on b, and (CYL-ind) may not. That is the one place where (P) is wider than (M). So "nothing in strength" also needs C1: the condition on labels in the motive, or the soundness line that would let both kernels drop it. If signature entries keep labels (R2), the condition covers `mix` there too.
- *C2.* A hypothesis e : Cocart(t) at a term t is equivalent to one at a variable with an invertible cell to t, as the table in §1 says, but the translation is then not strict. Restricting such entries to variables keeps Theorem 5.1 strict and costs nothing.

### 3.4 §4 and §6

- *Claim 4.1:* correct for bare heads. Groups are contracted last first, no node of another hom depends on them, and the forests agree after the collapse. The pentagon case is a real obstacle and the draft is right not to claim it. Keeping the clause is the right choice (R6).
- *The reading of `ind` in the side condition* is not used by the draft. I would not adopt it: it makes the coherence rule interpret a binder, which is a larger step than one remaining label.
- *§6, the surface:* the kernel meets only the terms, so nothing there can add strength.

### 3.5 Two conditions to add

**R7. The duality.** §2 of the draft says that t ≡ u goes to "t ≡ u or u ≡ t" under D. It has to be fixed, because D is run on raw terms.
- With **D(t ≡ u) := (Dt ≡ Du)**, refl, (ind) and comp go to themselves literally, and |c| goes to ind(b → a; 1_a; b, c), a term. Only (path) needs a definition: D(path(t; w)) is the inverse of path(Dt; Dw), since Dt runs from b to a for a cell t of dimension ≥ 2 (D fixes maps). Its comparison is then derived. In the case of `data`, the reversed coercion of path(t; s, s; l, r) is joined to s [Rocq, `co'_path`].
- With D(t ≡ u) := (Du ≡ Dt), (path) is literal, and (ind) becomes induction with the other end free. Every motive would have to be rewritten along an inverse.

I recommend the first. It also shows that |·| should be defined and not primitive: a primitive |·| would have no D-image.

**R8. What may be read pointwise.** (G-abs) comes with a standing constraint (spec §6.10): a term at a generic point g of a groupoid is read as a family along the paths of the groupoid, and a rule may read a *mark* at g point by point, *because marks are properties*. In the design the marks become terms, so this sentence has to be restated: *a rule may read a term at a point variable pointwise only if its type is a property.* Inv(t), for a given t, is one. A bare a ≡ b is not. Example: take FULL without z, at a connected groupoid G and Π(g) := (c : b ≡ g). Every point of G is selected, so Full is G, and pr gives a term b ≡ g at the generic point g. (G-abs) turns it into a section of the universal cover of G, which is false for G = Bℤ. So z is not a formality. FULL has it, and (MIX-intro) and (CORE-uni) take Inv of a given cell, so all three meet the restated constraint.

**Labels on cones at higher cells.** (LIFT) for BREP takes cells θ : R u → R u′ of cones. At a labelled variable the component of θ must come with its element of Inv, also when θ is directed. This follows if Φ(W ⊗ Dᵏ) is computed with its labels, as (higher) says. The table row for μ should say it, because without it the pseudo limit of the constant diagram Y over D¹ would lift a θ whose two components are joined by a directed cell only, and any two 2-cells joined by an arrow would be ≡.

## 4. FULL

N §1.2 now states FULL at lists of Inv(cᵢ(x)) and fibration types. That is right. It says that it is not known whether the general form, a telescope Π with a proof z that it is a property, adds strength. It does not, at cells:

### 4.1 The general form adds nothing at cells

> **Proposition.** Let Π(x) be a telescope whose entries are points, maps and cells of either type, with no entry of type ⋆ and no fibration structure, and let z show that Π is a property. Then Full(L; x. Π; z), with its rules, is derivable from FULL at one invertibility test, limits, residuals and (G-abs).

*Argument.*
1. *Π is represented.* Build an object P_x, over Γ and x, whose points are the elements of Π(x). An entry y : ⊤ → M gives a factor M. An entry y : W → M gives the points of a residual [W, M]. An entry e : u → v gives a pullback of a lax cotensor, and c : u ≡ v the same with label ≡.
2. *Pass to the core.* K_x := Core(P_x) has the same points as P_x, by (CORE-uni) at a point, and has its `grpd_1` datum. This step matters: P_x may have directed cells between equal points, and then P_x → ⊤ is not invertible although Π is a property.
3. *An element of Π(x) makes K_x → ⊤ invertible.* Let π : Π(x) name the point p of K_x. At a generic point k of K_x, z gives p ≡ k. K_x is a groupoid, so (G-abs) turns this family into a cell p ∘ ! ≡ 1 on K_x. With ! ∘ p ≡ 1 this is inverse data.
4. *Conversely,* an inverse of K_x → ⊤ is a point of K_x, hence an element of Π(x).
5. So put Full(L; x. Π; z) := Full(L; x. Inv(K_x → ⊤)). ⟨h; π⟩ uses 3 at x := w ; h, pr uses 4, and (FULL-lift) is unchanged. ∎

The derivation of Core uses neither FULL nor (EQ-pt) (spec §6.9), so there is no circle. The working notes use the same trick in one case already (Full(S; x. (P_x → K_x) inv, …)).

### 4.2 With object entries it would be stronger

With Π := (Y : ⋆, …), FULL would select the points at which *some object with a structure exists*, and pr(q) would return the object. Nothing represents such a Π. I found no collapse, but this quantifies over all objects inside an object former, and no use needs it. The list form excludes it, so the list form is the right rule, and the general form at cells is a library definition.

## 5. `kernel-without-marks-full-and-cores.md`

- **§1 item 1, (FULL-lift) must stay: right. The reason is not.** The note says that without it Full(L; x. Π; z) "is only the limit L ×_… Π". The limit does not satisfy the three remaining rules, because ⟨h; π⟩ asks for data at generic points only, and a map into the limit needs them natural in W. What is true is that the three rules do not determine Full. If F satisfies them, so does F × X with any point x₀ of X, through ι ∘ pr₁ and (⟨h; π⟩, x₀). With (FULL-lift), ι is fully faithful and F is unique.
- **§1 items 2 and 3: right.** pr(w ; ⟨h; π⟩) and π are joined by z after moving along ε. z is one cylinder.
- **§1 item 4, lists of Inv(c_i(x)) suffice: right,** and by §4.1 also for every other Π made of cells. I searched the uses of Full in the spec and the active notes and found no other kind of body.
- **§2, the "strange power" is not FULL's: right.** [Inv t] is the fibre at t of Hom_{Core(Y)}(a, b) → Hom_Y(a, b). The step to look at is that an element of Inv(t) given at the generic point of W gives a map W → [Inv t]. It goes through (CORE-uni) on W ⊗ D¹: every generic 1-cell of D¹ is sent by t to an invertible cell, by naturality against the cell from the constant map at 0 to the identity of D¹, whose components are 1 and t. So this corrects the emphasis of item 2 of my kernel review: the power belongs to "invertibility with limits", and the present text of spec §6.8 says so.
- **§0 and §3, S93's occurrence condition becomes unnecessary: right.** A constant body then selects L or ∅, and pr(q) names q, so nothing is searched for.
- **§3, "the core's derived rules … none in substance": plausible, not rechecked line by line.** One entry needs the label `mix` on a cone target, since Core(Y) is built with I\ᵐ(Y ⊗ I).
- **§4: the three tests hold as argued there.** For `trunc n` this is relative to (T-fill), as the note says.

## 6. Which findings of the kernel review it settles

| Finding | Under the design |
|---|---|
| S92, evidence computes | **Settled at `inv`, `ps` and gap marks:** there are no projections, and the supplied inverse is joined by a cell (3.9). At the fibration types the projections remain and do not compute, by Claim 3.1 |
| S93, FULL reflects a judgment | **The defect is settled** (no matcher, no occurrence condition). The object [Inv t] stays, and is not FULL's |
| S94, no checker implements the spec | **Not settled, and reopened for the core:** the mark part of the Rocq kernel and of the native checker is replaced. There is less left to implement, because the decision procedure and the evidence checker are not needed |
| S95, towers concluding `inv` | **Settled in the kernel,** as a property of the list of rules (the condition "no coinduction" of N §1.1). DJ_L without a tower is still needed where it is used |
| S96, (SLOT-coh⊗) | Closed without this design: the rule left the kernel on 2026-12-23. The `inv`-cell clause of (SLOT-coh) stays (R6) |
| S97, user-declared marks | Settled already. The extension becomes smaller, since only fibration-like towers are left to declare |
| S98, opaque definitions | **Settled except at the fibration marks:** the type says what the mark said, and the bit read by (CYL-ind) and the limit on gap marks go |
| S99, the kernel chooses cells | Not touched, and settled separately by (FIL) |
| S100, D is trusted code | **Not settled, but easier with R7.** The obstacle in the present proof is (DES), whose form D does not keep. With the convention of R7, D keeps every rule for ≡ literally except (path) |

## 7. What I ask for

| | Change | Owner |
|---|---|---|
| R1, R3, R5 | (fib): the guard and the stages in the box; the grammar of ≡; Dist_{p,e}; where fibration types may not occur; the width of the move | "Find what was smuggled into the kernel" writes §3 of the draft (S97), agreed with the author |
| R2, R4 | labels on signature entries, and the scope of Theorem 5.1 | the author ("Decide whether the kernel needs marks") |
| R6 | "one marked context form remains" | the author |
| R7 | D on ≡, and D(path) | the author; the theorem on D is with "Move the formalization to Rocq" (S100) |
| R8 | restate the constraint in spec §6.10 | the author, with the spec draft |
| | list the clause of (ind) for entries with fibration structure among the primitives | the author |

**The spec change can go ahead when R1–R4 are in the draft.** R1 is a line of text. R2 changes §2 of the draft in three rows and makes it closer to the present chapter 9.

**Final reading (2026-12-23, of the draft after PR 2650).** R1–R8, C1 and C2 are written in, and I found no new strength.
- *Labels on signature entries.* An `inv` label on an operation d : S → T makes the computed context contain a cell S ≡ T between objects. That does not bring back the collapse of P4, because the present table still asks that the base part of d be invertible. So the table of allowed labels must go into the spec with the labels.
- *One case was not covered.* The present kernel lets an index declare a variable `inv`, and it then counts as marked. The new index contexts have no such variable. It becomes a labelled arrow variable, with the same cones and the same descent data. I added this to the table, and made the definition of *plain* agree with the labels.
- *The spec change can go ahead* from my side. What is left open in §10 of the draft does not affect it: (H), and the condition on the label `mix` in motives, which is a safe restriction.

## 8. The two Rocq lemmas

They are stated in the section of `InvertibleCells.v` (PR 2534), after `Inv_factor`. Both are closed under the global context. I suggest that the author adds them there.
```
Lemma const_motive (T : Type) (d : T) (A : Type) (a b : A) (c : a == b) : J (P := fun _ _ => T) d c == d.
Proof. refine (J (P := fun b c => J (P := fun _ _ => T) d c == d) _ c). apply (Jb (P := fun _ _ => T)). Defined.

Definition co' a b (c : a == b) : H b a := J (P := fun b _ => H b a) (u1 a) c.
Lemma co'_inv a b (c : a == b) : co' c == co (sy c).
Proof.
  refine (J (P := fun b c => co' c == co (sy c)) _ c).
  refine (tr (Jb (P := fun b _ => H b a) (u1 a)) _).
  exact (tr (sy (co_rf a)) (ap (fun z => co z) (sy (sy_rf a)))).
Defined.
Theorem co'_path a b (t : H a b) (s : H b a) (l : cp s t == u1 b) (r : cp t s == u1 a) :
  co' (path (existT _ s l, existT _ s r)) == s.
Proof.
  pose (D := (existT (fun s => cp s t == u1 b) s l, existT (fun s => cp t s == u1 a) s r) : data t).
  exact (tr (co'_inv (path D)) (supplied_inverse l r (Inv_of_data D))).
Defined.
```
