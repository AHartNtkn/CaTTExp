# Collapse and two-presentations tests for (SLOT-coh)'s rewriting and cylinder forms (2026-12-22)

By the thread "Settle chapter 8's multimap judgment", which wrote the clause. This is a self-check, done by argument; nothing was run. Subject: `slot-coherence.md` §2.5 and §2.6, as of PR 1719 and this PR. These are the tests of `chosen-cells.md` §1 and the collapse tests of the README.

**Verdict:** no collapse found, and the two presentations agree. For the rewriting form this is conditional on Claim D (§2.6), and the cylinder comparison is conditional on the planar Boardman–Vogt step. A filler on whiskered squares was a hole; it is now refused (`whσ`). One open question remains: whether the slot-law cells derivable through BREP rows are joined to the heads (§3). It is owned by this thread.

## 1. The three collapses

- **A point of 0.** (SLOT-coh) forms no objects and no maps, only cells between maps that are already formed. It cannot produce an inhabitant of an empty type.
- **A filler between parallel cells with no reason.** A head is admitted only when its lowest maps lie in one component of an aspherical O⟨Π⟩ (§2.6).
  - The tests refuse every configuration known to make O⟨Π⟩ non-aspherical: two parallel squares (ΠC-2), a loop (ΠC-loop), two parallel fillers (twoσ), a missing filler (noσ), and parallel or looping node cells (§2.4).
  - A cell into a list object is refused (ΠC-list) rather than read as a rule with whiskering. That is conservative.
  - **A substitution instance.** Take e_x = 1 and s_f an automorphism ζ of f (with unitors). The rule then gives cells relating composites that involve ζ. None of them identifies ζ with a unitor: any type relating s_f to a pure `coh` would need f₁ ≡ f₀ as variables, and in Cyl(Π) they are distinct variables. Substitution cannot create such a type, since the side condition reads the closed telescope (`isNil (fvTel …)`).
- **An `inv` mark on an arbitrary cell.** Only (SLOT-coh) heads get `inv` (`baseMarks kh`). A head is a coherence, so this is (K) of `chosen-cells.md`. The new forms add no mark clause.
- **Combined.**
  - I instantiated the cylinder with BREP legs as the e_x. With the gap-marked multimaps as nodes, marks are not read by the side condition. With the arguments of a (SLOT-coh) head as the squares, those are inv by baseMarks, so they are admissible.
  - No collapse: in each case the instances are again coherences between composites with equal normal forms.

## 2. Two presentations of one context

- **The cylinder of a context with a cell, against the cylinder of its collapse.**
  - Πα = (x, y, g, h, α : g ⇒ h inv) and Π′ = (x, y, g) present equivalent operads, by §2.6 (T1).
  - Their cylinders, Cyl(Πα) with σ_α and Cyl(Π′), present equivalent operads too. Given g₀, g₁ and s_g, the remaining data h₀, α₀, h₁, α₁, s_h, σ_α is a contractible choice, being two contractible classes and a tree of two squares.
  - The (HR) instances over the two presentations have corresponding types, so they agree.
- **A filler written either way.** σ_α and its reverse give the same group tree (`revσ` accepted). The order of the entries does not matter (`groupTree`).
- **One square, or two squares joined by a filler.** These present the same operad, since a tree is contractible. Both are accepted, and they give the same rule.
- **The cylinder as two copies with a strong map, against Alg over O_Π ⊗ Δ¹.** These agree by §2.5's argument for the operad P.

## 3. Second cells with the same boundary (chosen-cells §1, question 2)

- **Within (SLOT-coh): (K).** Two heads with one boundary are joined by a head one dimension up. The type comparing them has the same lowest maps, and its terms are allowed heads.
- **Against cells derived through BREP. Open.** This is a second cell with the same boundary, a question about the (K) verdict, not a collapse. In 𝒱 the two cells are probably homotopic, since both interpret canonical comparisons. Adding Λ and β as allowed heads would be sound only if their interpretations factor through φ.
  - Spec §8.0 Lemma R realises the slot laws through the residual rows. So a cell such as ⟪L, f ; g⟫ ⇒ ⟪L, f⟫ ; ⟪L, g⟫ can also be built from Λ, β and the rows. Its boundary involves only slot actions, so it has the same boundary as a (SLOT-coh) head.
  - (SLOT-coh) cannot join the two, because Λ and β are not allowed heads.
  - BREP's (F) form joins two lifts of one transposed cell. It would join them if the transposes of the head and of the BREP cell were joined, and nothing given here shows that.
  - **Expected resolution:** add BREP's Λ and β to the allowed heads, with their images in O⟨Π⟩ given by the rows. Or show that the transposes are joined by BREP's (higher) clause.
  - **Owner: this thread (S40(e1)).** This is the r6 pattern (`archive/reviews/semistrict-surface-heads-r6-collapse-test-2026-12-22.md` §3), so it must be settled before the rule is called conservative.
