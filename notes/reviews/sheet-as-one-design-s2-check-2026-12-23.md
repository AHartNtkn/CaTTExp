# Check of `sheet-as-one-design.md` §§2–4: (shape) as (lift) and (unit) with inputs beside the carrier

*2026-12-23, "Rewrite the kernel summary sheet". Argument level.*

**Verdict: it holds.** (shape) is an instance, and the general form adds no strength. Four points on the statement, all in the text of the sheet and of chapter 9 §9.3. §2 below is about something else that the check of (shape) uncovered: the multimap (⟦D¹⟧, ⟦D¹⟧ ▸ ⟦D¹ ⊗ D¹⟧) is not derived.

## 1. The step in question

**From the new form to (shape).** The instance Δ_Θ, with the points placed as x : ( ▸ X). [σ] is rec ϑ, its cells are recβ, and (unit) at f is recη. Nothing else is used.

**From the present rules to the new form.** Three things had to be checked.
1. *The circle.* Currying the cells of σ uses (higher), and (higher) uses (shape). There is no circle: (higher) uses (shape) at ⟦Dᵏ⟧ and Sⁿ only, which are instances assumed on this side of the comparison.
2. *Uniqueness for a cone with a list as carrier.* `brep-without-higher-cells.md` §2 uses (uniq) at the apex (W, Sⁿ). (nat) does not give it, since a morphism has one map for each carrier. The clause [f ; υ] ≡ f does, and it is enough. The cones of the kernel bind nothing beyond their entries: c ↦ Λc and f ↦ π ∘ f are operations over Γ. So, by the last remark of that section, f ≡ Λ(π ∘ f) and π ∘ Λc ≡ c make them inverse equivalences of spaces. The second part of (uniq), a cell u(θ) with π ∘ u(θ) ≡ θ, is part of that.
3. *Naturality in the target.* [σ] ; h ≡ [σ ; h] for h : A → A′, with L and R beside. It is (unit) at f := [σ] ; h, since υ ; [σ] ≡ σ.

**Points on the statement.**
- *One carrier is no restriction.* If all sources are over Γ, the entries at two carriers have nothing in common, and the signature is a list of signatures with one carrier each.
- *Lists are for cones in which the linear source is X itself.* The former text allowed a list for every cone. For the source \|X\| or A × X that has no meaning, since these are formed from one object. There the carrier is the tensor of the list. Whether \|W ⊗ Sⁿ\| and \|W\| ⊗ Sⁿ agree is a question about such a source (`brep-without-higher-cells.md` §7 item 2) and is not touched.
- *The ends of cells* must be composites and coherences for cones too, or lifts into limits. A term in which X stands inside another former has no value at a list.
- *(unit) at f* compares two structures whose cell entries have ends that differ by associativity, so it moves them along coherences, as (shape) did.

**§3, (prod).** Agreed, with the reading in order of n. (A1) is derivable from (shape) with points ⊤ → X (`what-could-still-go.md` §1.1). With points ( ▸ X) it is not: the model 𝒢 satisfies the new (lift) and refutes it. So it is assumed once, here.

**§4, the variances of descent.** Written out, the sign v changes more than T E. The duality exchanges the ends of the glued cell c, so at v = − the map is e : k*E_C → j*E_B, transport goes from the end of c to its start, and P is Map_A(k*E_C, j*E′_B). The rule on the sheet says this.

## 2. The multimap (⟦D¹⟧, ⟦D¹⟧ ▸ ⟦D¹ ⊗ D¹⟧) is not derived

*Reported by "Decide whether the kernel needs marks" from the Rocq encoding of Fib(X). I checked it, and the report is right.*

**Claim.** From the rules other than descent at T = →, no term turns a lax square of cells of 𝒦(⊤, X) into a multimap (⟦D¹⟧, ⟦D¹⟧ ▸ X) with that Gray cell.

*Correction (2026-12-23):* (cells) fails in this model, since its disks are built with ⊗ and collapse to ⟦D¹⟧. Another model shows the claim (`cells-of-structures.md` §§2, 3).

*Model.* Cat_ω with ⊗ := ×. Multimaps are functors out of products, and cells between them are natural transformations with invertible squares. It is cartesian closed and presentable, so first and last structures exist, with lists. (shape) says what a transformation is. The coherence rules hold, since A ⊗ B → A × B is compatible with the structure: every total cell of the Gray tensor has an image. (nat), (nat-β), (prod), (img), (cells) hold, (prod) because the mixed cells are invertible already. In this model a multimap (⟦D¹⟧, ⟦D¹⟧ ▸ X) is a square with an invertible 2-cell. ⟦D¹ ⊗ D¹⟧, the first structure of the lax square, has a 2-cell that is not invertible. So the multimap p with its β does not exist. Descent at T = → fails there: it would take any map e over A, and the cylinder S × ⟦D¹⟧ classifies only maps of fibrations. ∎

**Where the derivation breaks.** Chapter 8 §8.0 item 3 (iv) cites `chapter8-brep.md` §7.9. Its Lemma C reads the cells between maps into a limit "through the horn form", as transfors of cones, whose entry at r : u → v is a filled square. That was a rule when Λ on cells was given with transfor shapes. Now (higher) is about cones with apex (W, ⟦Dᵏ⟧), whose entry at r is a cell between multimaps out of (W, ⟦D¹⟧). To pass from the square to this cell is exactly p. `brep-without-higher-cells.md` §2 is right as a theorem, but its k-cells of cones are not the former ones, so its §3 overstates what is replaced. κ_n's inverse (item 3 (iii)) is not affected, as it holds in the model.

**What rests on p.** Transport on a cell between cells, ⟦D²⟧ as the lax pushout of ⊤ ← ⟦D¹⟧ → ⊤ (used in `descent-finite-colimits.md` for cells of dimension ≥ 2), Hom_X(x, y) having the 2-cells of X as its arrows, and every definition of a lax transformation by its components. These are wanted: that higher cells are lax transformations given by components is the reading of the kernel (chapter 0 §0.4).

**What to try.**
- *(a) Derive it from descent at T = →,* which is the only rule that the model refutes. For example Hom_{ΣY}(s, t) ≃ Y at Y = ⟦D¹⟧ is a consequence of descent (`descent-and-what-it-gives.md` §4.4), and it already gives an arrow between two arrows of ΣY that is no equivalence. What has to be shown is that the 2-cells of 𝒦(⊤, X) are the same as these arrows for every X. That derivation has to be checked for uses of p first.
- *(b) If it is not derivable,* the natural statement is a comparison: ⟦Δ ⊗ Θ⟧ → ⟦Δ⟧ ⊗ ⟦Θ⟧ is invertible, for disks Δ, Θ. In words: the tensor of two diagrams is the diagram on their Gray tensor. It is the one statement that makes ⊗ the Gray tensor and not ×. Which pairs of disks are enough, and whether it then gives part of descent at T = →, are to be found out.

Ledger S113.
