# Check of the span translation: `kernel-soundness.md` §§32–32.3

2026-12-22, thread "Verify coherence for homwise Steiner diagrams", ledger E11 and C5. Independent of the third and fourth readings, which were by other threads. Paper level; nothing formalised. "D" is the class of derivably `inv` cells, bare or by finite evidence. "Transition cell" is a cell of t^J over an arrow of J.

## 0. Verdict

**Not closed yet. The method is right, and I found no counterexample to C5⁺. But "C5⁺ is at sketch level modulo input (i) only" is too strong.** The span translation puts some comparison cells in D "by the head-mark clause", and for FULL, DESC and (LOC-fib) the kernel has no such clause. Two short, sound mark clauses and one written-out argument repair this.

| Question | Answer |
|---|---|
| 1. FULL | Objects and transition maps right. **Transition cells of ⟨h⟩ are not shown to be in D** (F1) |
| 1. SUB | Right, once the cell clause is cited correctly (F2) |
| 1. DESC | Right shape. **Two marks missing** (F3); DESC-univ and DESC-tr not written |
| 1. (LOC-fib), with base change along every X → C | The base-change clause translates. **That the transition is a map of fibrations is not shown** (F4) |
| 2. Every derivable mark preserved | Right for chapter 3's clauses on coherences and for BREP. Fails at F1 and F3, and is incomplete for evidence, schemes and gap marks (F5, F6) |
| 3. Apex values avoid tower-only cells | **Yes**, but not for the reason given (§3) |
| 4. `ps` by conj | **Sound, and it does the job**, with one corner case. It does not give "every mark list" (§4) |
| 5. One-constant extension | **Still refused**, at the right place (§5) |

## 1. The clauses

### F1. FULL: the lift of an invertible cell carries no mark

*What is right.* Testing c on all of r/J, extending a point x by L's transitions, and getting the transition maps from FULL-uni at r′ with r′/J ⊂ r/J. The premise at r′ is met up to conjugation, because the composites of transitions agree only up to cells of D.

*What fails.* Let h : W → L satisfy FULL-uni's premise. The transition cell of ⟨h⟩^J at r → r′ compares f := ⟨h_r⟩ ; τ_Full with g := τ_W ; ⟨h_{r′}⟩, two maps into Full_{r′}. Their ι-images are joined by a cell e in D. FULL's (higher) clause gives ⟨e⟩ : f ⇒ g (after η). §32 needs ⟨e⟩ in D, "inv by the head-mark clause".
- There is no such clause. Spec §6.8 marks ε, ε⁻, η and η⁻ only. In Agda, `Binder/Full`'s head marks (`epsEta`) are those four and the four inverse laws; ⟨–⟩ on cells is `kIntro` and gets none.
- inv-intro does not supply it with finite evidence in any way I can see. The inverse is ⟨e⁻ˡ⟩, and the law ⟨e⁻ˡ⟩ ; ⟨e⟩ ⇛ 1 is again a lift of an `inv` cell, one dimension up. Each step asks for the next, so this gives a tower and no finite evidence. That is exactly the kind of cell route (B) must exclude. I have not proved that no other derivation exists.
- The same cells are used in (B3): κ for FULL is an equivalence between the iterated Full of constant data and Full itself, and its inverse laws are lifts of this kind.

*Repair.* One clause:

    (FULL-inv)   α inv   ⟹   ⟨α⟩ inv        (α a cell between maps W → L that satisfy the premise)

*Sound:* ι is fully faithful at every level, so it reflects invertible cells, and ι ∘ ⟨α⟩ is conjugate to α by ε. It is syntax-directed, so decidability is kept, and its premise is marked, so non-collapse is unaffected. BREP has the same clause (LAM-inv), and SUB has it in Agda (`subFormerMarks sIntroC`).

### F2. SUB

*Right.* No test at the ends is needed, and the transitions exist: SUB-mark or SUB-tail gives (ι ∘ θ) inv, and whiskering by τ keeps it, up to an associator, so by evidence. SUB-uni accepts evidence.

*Correction.* The transition cells of ⟨h⟩ are not "SUB-uni's comparison cells". They are lifts of cells of D along ι, i.e. (SUB-cons), the k = 1 case of (higher), and their mark is the one `Binder/Sub` gives ⟨β⟩ for β inv. **Spec §6.9 states neither (SUB-cons)'s single premise "β inv" nor this mark**; both should be added. Translating along one span at a time, as the fourth reading suggests, keeps k = 1, so Proposition H and the transport lemma are not used.

### F3. DESC

*Right.* A J-point of Desc^μ has cocartesian transition maps with inv comparisons, because Γ^J declares the transition cylinders of the variables ℓ^♮ and of the CF-hom tower `inv`. So DESC₁ applies at cocartesian θ, over the base change of glue_{r′} along S_r → S_{r′}, which is a fibration by DESC-pb.

*What fails.* Two marks are needed on the cell v that DESC_{k+1} returns, and the rule states neither (it marks only R_μ v ≅ θ).
1. *v is again cocartesian.* The transition glue_r → glue_{r′} must have `inv` mates on ℓ^♮ and on every level of the tower. Otherwise the translated glue is not a J-point of Fib(S). `archive/reviews/dj-coinduction-collage-2026-12-22.md` B1 already noted that "cocartesian iff the restrictions are" is available only by citation. It is not local on the pieces in the kernel: [⟦D¹⟧, S] is not glued from the [⟦D¹⟧, γ(x)].
2. *v is inv when θ is.* The transition cells of the DESC_k fillers are glued from cells of D, one level up. Without a mark there is the same regress as in F1.

*Repair.* One clause on DESC_{k+1}:

    (DESC-inv)   θ cocartesian  ⟹  v's mates on ℓ^♮ and on the CF-hom tower are inv
                 θ inv          ⟹  v inv

*Sound:* for cocartesian maps, restriction Fib(S) → Desc^μ(Γ; γ) is an equivalence at every level (the source already cited for DESC_{k+1}). So it reflects invertible cells, and the cocartesian map over θ that it provides agrees with v. The first line is probably what the rule intends when it calls θ and v cells of cocartesian maps, but it has to be said, since the marks are read from the rule.

*To write.* DESC-univ and DESC-tr are missing from §32's list. DESC-univ is a mark clause and re-applies at each vertex. For DESC-tr the apex of ‖Y‖_{n+1} is INIT over ‖Y₀‖ × ‖Y₁‖, not ‖Y_r‖; the two agree by INIT-J1/J2, with cells in D, because the base is already truncated. The same remark applies to S itself, whose apex is INIT over the ends and not literally the colimit of the apex diagram.

### F4. (LOC-fib)

*Right.* At r the head is Loc of the r-component. **Base change translates:** the clause holds for every a : X → C, so it applies at a_r with no condition on a_r, and the pulled-back marking is a limit, hence pointwise. This is where "along every map" is needed, since a_r need not be a fibration even if the ends are. Transition cells between maps out of the localisation are in D by BREP's marks, since L is a pushout.

*Corrections.*
- "Loc of the transition G_r → τ*G_{r′}, whose cells are inv, so it is congruence of the Loc head on inv cells" is not the right reason. The transition is a map, not an invertible cell. It induces a map of pushouts by functoriality; what is inv are the squares with w.
- The map L_r → L_{r′} exists without base change.

*What is missing.* L_r → L_{r′} must be a map of fibrations, with mates in D at every level. The clause says this for the unit G → L only.
- *Level 1 follows* [new, sketch]. By the clause along ev₀ : [⟦D¹⟧, C]^♮ → C, the comma (q_L ↓ C)^♮ is the localisation of (q ↓ C)^♮. So the mate is a cell between maps out of a localisation. It is in D iff its restriction along the unit is, and there it is the mate of G_r → G_{r′} pasted with mates of the unit, all in D. This uses the clause at a map that is not a fibration in general.
- *Higher levels* [not proved]. The expected argument writes an arrow of L as a cocartesian lift followed by a vertical arrow. Distinguished cells at the lift are handled as at level 1, along [⟦Dⁿ⟧, C] → C, and the vertical part by whiskering, (CF-wh). This has to be written out for the whole tower. The alternative is to extend the clause: *for a map of fibrations G → G′ over C → C′ that carries w into w′, the induced map Loc_w(G) → Loc_{w′}(G′) is a map of fibrations.* That is sound by naturality of straightening, since fibrewise it is the induced map of localisations.

## 2. Translation preserves marks

**§32.3's opening sentence is not true as stated.** t^J at a vertex is "the same head applied to the translated arguments" for coherences, DES and limits. It is not for residuals (Reynolds' arrow, a pullback), INIT (INIT over a base), FULL (iterated) and colimits. The marks survive there for reasons that should be given:
- *residuals:* `grpd_k`, `linv_p` and `trunc n` pass through T-lim and T-hom;
- *INIT:* by BREP-mark and (O-init), with the ends' marks for the base;
- *(FULL-mark):* the iterated Full has the mark at c_r as its first test;
- *(LAM-inv):* the body's vertex component over the apex context is inv by induction.

The other cases pass: declared marks, (COH) and its clauses (their premises may now hold by evidence, through `can`), (DES), (DES-inv), inv-intro, and (INV-clock), which the fourth reading treats and §32.3 omits. Transition cells of coherences are in D by (HR).

**F5. Evidence must be accepted at the formers' premises.** Translation often turns a bare mark into one that holds by evidence, since it holds only after conjugation. `can` upgrades arguments of coherences only. So the spec should say that the `inv` premises of FULL-uni, (LAM-inv), and the new (FULL-inv) and (DESC-inv) are "each bare, or by evidence", as SUB-uni's already are. This is sound for the reason `can` is: each clause is proved from invertibility of its premise, not from how it was derived.

**F6. Marks missing from the induction.**
- *Gap marks* mix(A|W), with (MIX-intro) and the source, target and closure clauses, are derivable marks and are not listed. The apex of A\ᵐC is a pullback of three such residuals, so I expect no difficulty. It belongs with the chapter 8 rows, i.e. with input (i).
- *Schemes:* see §4.
- *Fib(X) as a context.* Γ^J is finite only if Γ is, and Fib(X) contains the CF-hom tower. The translation is then given uniformly by level, not as a finite context. Nothing depends on finiteness except the wording.

## 3. Apex values and towers

**The conclusion holds: no rule is ever asked to read a cell known only by a tower.** The syntactic component at each vertex is a term, and every mark on it is derived. The equivalences of 𝓕̂ that need a tower occur only as homotopies in the 𝒱-component, and no rule reads those as marks.

**The reason given in (B4) is not right.** It says that the apex value lies over a point of the contractible package in Y_𝓕. For marked limits and FULL that is false even at J = pt: by the third reading's §1, the kernel's pullback and Full do not represent the corresponding object of 𝓕̂, so they are not points of such a package. What M needs is the relative statement:

> Over the *given* syntactic value at each vertex, the space of 𝒱-components with the former's universal property against glued objects is contractible.

It holds by the pullback formulas, whose last factor is G of the syntactic object itself:
- marked limits: lim Sᵢ ×_{lim GXᵢ} G(lim Xᵢ);
- **[Corrected 2026-12-22: the FULL line is wrong in general, see `archive/reviews/homotopy-canonicity-response-sections-1-3-6-2026-12-22.md` §2. The displayed test is not invariant under tower equivalences when an object inside c depends on x.]** FULL: Full(S_L) ×_{GL} G(Full_𝓕), with c tested on r/J. A point of G(Full_𝓕) is a closed term, so FULL-mark gives a derivable mark;
- SUB: likewise;
- INIT: the initial displayed algebra over G(μ).

The syntactic component of a factorisation is the term the rule returns, so its universal property in 𝓕̂ is never used.

Two uses of base change need a word. §31's "G preserves pullbacks" is true for X ×_C L because q_L is a cocartesian fibration (third reading §1.2, item 3), and not for pullbacks in general. The same holds for DESC.

**(B5)** passes: Gr(rec_σ) has rec_σ's structure cells as its transition cells, and those are `inv` by INIT's marks.

**(B3)** passes for the choice made, carrying κ. For FULL and DESC it needs F1 and F3.

## 4. `ps` by conj

*Sound.* If θ : t ≅ t′ is invertible and t′ is pseudo, y ⊗ t is conjugate to y ⊗ t′ by the cells y ⊗ θ. *Sufficient* for FULL at ms = [ps] when c(x) has hom-dimension ≥ 1. If the boundary of c depends on x, t is first compared with b ; t′ ; b⁻¹ for boundary cells b in D. That composite is `ps` by (OP-ps), and then conj applies.

*Corner case.* (OP-ps) concludes only at hom-dimension ≥ 1. So for a c(x) of hom-dimension 0 whose ends vary with x, b ; t′ ; b⁻¹ has no derivable `ps`. No rule reads `ps` at hom-dimension 0, so excluding it from FULL's mark lists loses nothing.

*"FULL translates at every mark list" is too strong.*
- `inv`: yes, given F5.
- `grpd_k`, `linv_p`, `trunc n`: these are data. The datum must be transported along an equivalence in D and accepted at FULL-uni's premise by evidence. This should be stated; I see no obstacle.
- *User schemes*, which spec §6.8 also allows, have no conjugation evidence. Either give schemes the same form when their reading is replete, or limit the claim to built-in marks. C5⁺ for a kernel without user schemes is unaffected.

## 5. The one-constant extension

Add k : ⊤ → ⟦D¹⟧ with no rules.
- *The translation does not refuse it.* A closed constant translates to constant data, k at every vertex with identity transitions. That is right: the translation is about parametricity and not about canonicity.
- *M refuses it.* An interpretation of k needs a point x of Free_∞(D¹) with s(x) ≃ k in G⟦D¹⟧, and k is equivalent to neither endpoint. So the required fibre is empty, and the recursion stops at k.

So the argument uses that every closed former has a glued value, as it should. If k comes with cells, marked or in a tower, that join it to an endpoint, M accepts it. C5⁺ is then true, since it is a statement about ω-weak equivalence.

The new clauses (FULL-inv) and (DESC-inv) mark existing cells. They add no term except through (DES), and they hold in 𝒱, so they do not change this.

## 6. What is left for C5⁺

**More than input (i).** Besides chapter 8's slot-law coherence:

| Item | Kind | Owner |
|---|---|---|
| (FULL-inv): ⟨α⟩ inv for α inv (F1) | one mark clause, sound; spec and `Binder/Full` | "Prove the whole kernel sound" as consumer; the clause is a mark question, to agree with "Settle the kernel mark judgment" |
| (DESC-inv): marks on v (F3) | one mark clause, sound; spec | same |
| (LOC-fib): transitions are maps of fibrations above level 1 (F4) | an argument to write, or a functoriality clause | "Prove the whole kernel sound" |
| Evidence at formers' premises (F5); (SUB-cons) and its mark in spec §6.9 (F2) | spec wording | same |
| Relative statement for (B4) (§3); the per-former reasons in (B2) (§2); DESC-univ and DESC-tr; gap marks (F6) | write-up, no obstacle seen | same |
| `ps` at hom-dimension 0, object marks and schemes in FULL (§4) | small restrictions or wording | same |
| Slot-law coherence | input (i), unchanged | S40 thread |

Once the two clauses are adopted and F4 is written, I expect C5⁺ to be at sketch level modulo input (i).
