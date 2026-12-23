# Check of `derived-rules-without-marks.md`, §§2–5

*2026-12-23, "Verify the repaired inner interchange proof", who did not write the note but wrote `former-certificates.md` §§7.1–7.2 and 9. By hand, argument level.*

**Verdict: §§2–5 hold, with one repair in §3 (D1) and one in §2 (D2).** D2 matters for the change to (CEN): **the clause for labelled entries at any gap can go. The last sentence, that a coherence may stand at any gap, may not simply be deleted, because the identity arrow at a gap comes from it.**

## 1. §2: gaps

**(a′).** Right. The chain moves cells between gaps at β₂ and at (GT) only. In each case it is one cell c : m ≡ m′ between whole multimaps, their shape input included, so |c|_{g′} is defined and no boundary has to be moved. That covers the cylinders of step 2 of `gap-transport-check-2026-12-22.md` §3, whose two ends have different boundaries. β₁ gets its element from `cmp`, at its own gap. The steps in between use the rows, their cuts, INIT's higher clause and lim's β.

**Other uses of (CEN).** I looked for them under other names: transport between gaps, "central", heads or labelled cells at an inner gap, in the notes and in spec chapters 3 and 8.
- `chapter8-brep.md` §7.9 (the shape-pair row) uses κ_n through its inverse data, keeps each cell in its gap, and constructs nothing at gap 1.
- `collage-rule.md` §8 (MIX-iso) is an instance of moving one cell, by (S-conj).
- `syn-pair-algebraic-gluing.md` uses (a′).
- `gaps-and-invertible-cells.md` Proposition 4 does not use (CEN), it replaces it.

None needs two labelled entries at different gaps. A search by words cannot exclude one, but there is a reason not to expect it: several labelled entries c₁, …, c_n are contracted one after another by (ind).

**D2. The identity at a gap.** |c|_g := ind(a →_g b; **1_a**; b, c) starts from the identity arrow of a in gap g. For a : (L, R ▸ Z) with R not empty it is a multimap (L, ⟦D¹⟧, R ▸ Z). The note proposes to delete "A coherence over such a context may itself stand at any gap". No other line of sheet §8 gives 1_a at an inner gap, and Inv at a gap, Proposition 3 and (a′) all rest on it.
*Repair, either of:*
1. Keep one sentence: "The identity 1_a of a multimap a is a term at every gap." All other coherences of the coherence case at a gap g are then |c|_g for c the (coh≡) in the last gap.
2. Derive it. The unit row gives a° : (L, ⊤, R ▸ Z) from a. Substituting ! : (⟦D¹⟧ ▸ ⊤) gives an arrow in gap g, whose two ends are joined to a by the row's β. Move both ends by (ind), at the motive x →_g y.

I recommend 1: it is one line, and it is what chapter 3, §3.2 already says ("the arrow and the identity are taken at a gap g"). It adds no strength, by 2.

**So the change is:** delete "at any gap" for labelled entries, which then stand in the last gap like other cells, or more simply in the gap of the hom that contains them; replace the last sentence by 1; and rewrite "what makes invertible cells central" in sheet §§8 and 11, which now follows from (ind).

**Lemma M, cut, (EI).** Right. In (EI) the motive is Dist_{p,q}(θ), a fibration type with q : Cocart(b) moved along; that is the clause of (ind) for structures.

## 2. §3: constructed fibrations

The form is right, and it removes the forbidden entry: q is a variable, d is about q.

**D1. The target of q must vary too.** The template has q : Q → S(D). Its member is at the hom level, where the map is q_h : Hom_Q(x, y) → Hom_{S(D)}(q x, q y). The dual template at D′ asks for a map into S(D′), which for the recipe's D′ is Hom_{S(D)}(r_D |k| x, r_D |k| y). The two targets are joined by n, and are not the same term. So the member is not an instance as it stands.
*Repair:* one more pair of variables. The context is

    D,   S : ⋆,  m : S ≡ S(D),   Q : ⋆,  q : Q → S,   k : Q ≡ R(D),   n : |m| ∘ q ≡ r_D ∘ |k|,   d : Cocart(q),   θ,   C(|k| ∘ θ).

At the hom level m_h is the action of m followed by composition with the components of n. For base change one could instead put S(D′) := Hom_Y(q x, q y) by the choice of f_h, but the general form avoids going through the constructions one by one.

**The first hard place.** *Are k_h, n_h, m_h complete?* Yes.
- k_h is built from k by (ind), the action on homs, and the limit comparison κ. κ compares two limits and mentions no fibration structure. n_h and m_h are the same from n and m.
- D′ contains the evidence of D only through projections π_h(e) of variables.
- The constructed element c_D used in the component is an instance of a stage-1 template. The template at hand is of stage 2, so c_D is complete there, by the sheet's definition.

**The component, a shorter way.** Move θ to R(D) along k. Then use (ind) once for the map: b := the map R(D) → S(D), Q(b) := Cocart(b), motive Inv(the comparison at |k| ∘ θ given by the structure on b). The premise is needed at *one* choice of the structure at r_D, namely c_D, where it is the recipe's statement. The conclusion is at any choice, so at d. `former-certificates.md` §9.1 is then not needed as a separate step; it is why this clause of (ind) is sound.

**All rows of the table in §9.3.**
- *Base change, commas, products over a base, composites, Π_K:* as in the note, with D1.
- *Groupoidal base, E and X `grpd_1`, p invertible:* the constructed fibration is the variable p itself. So d is allowed, and nothing has to be restated.
- *Full(E; e. Π):* its homs are those of E, so there is no dual instance. The member is the hypothesis: inst gives Dist at the hom map of E, and one use of (ind) moves it to Hom_Q ≡ Hom_E. It is a complete term.

**D3. Stage 3.** The note restates the `dist` templates. The clause (CF-wh) of a constructed fibration goes the same way. Given distinguished χ, χ′ in the homs of R(D), the converse template gives C for each, (CF-wh) of the data gives C for the whiskered family, and the forward template gives Dist. The substitution is Q := Hom_{R(D)}, k := κ. Both templates are of stage 2, so finished.

**D4. A type is missing in the sheet (not caused by this note).** "d is stage-1 evidence" is a statement about a type without (CF-wh), but Cocart(q) in the sheet includes (CF-wh). When the certificate for Cocart(r_D) is itself being built, its stage-1 part has to be substituted for d, and it does not have the type Cocart(q). The sheet should name Cocart¹ and Cart¹, the types without (CF-wh) at every level, and let Dist and DistPres be indexed by them. Chapter 3 has this order in words ("Stages").

## 3. §4: (LOC-fib)

Right. Lemma A's templates are about variables p, p′, so §3 is not needed there. Step R is right: u ∘ t is a map out of P × ⟦D¹⟧, so its naturality cells are invertible families, and its components at points of P are invertible because the lax and the marked comma have the same points. For J ≡ ⊤: the cell from the constant map to 1_J is given by refl at one point and by r at the other, so it is an element of Inv by the label.

## 4. §5: (EQ-pt) and (INV-pt)

- *Steps 1–4, 6.* Right. In Step 4 the template has the fibration A × P → A, an instance of 7.1 applied outside the template.
- *Step 5, the third hard place.* **7.2 as a certificate for Cart(m_{x,y}) gives the clause h and not w.** That element contains whiskering for the homs *of* m_{x,y}, one level up. The clause w of m says that the whiskering map between the homs of m preserves distinguished families. It follows from the `dist` part of 7.2: over an invertible map every family is distinguished, for any evidence. So w is inst of that template. The table should cite both parts. No gap in the result.
- *(INV-pt).* Right: a ⊗ α is □_α cut along the transpose of a.

## 5. For `derived-rules.toml`

The changes of §6 there are right. (a′) should also list where 1_a at a gap comes from: (SLOT-coh), if repair 1 of D2 is taken.
