# Plan check: slice 5 of the Lim/Mu retirement (Mu{…} as a first structure)

This checks "Slice 5 in detail" in notes/checker-lim-mu-retirement.md, as merged in PR 4067, and the probe project-files/scratch-checker/first-nat-probe.ktt. I compared it with the old rules in checker/src/check.rs (`Tm::Cone`, `src_action`, `cell_end`) and with the corpus's Λ, β and cone terms.

**Verdict.**

- (a) with (b) is a faithful translation of BREP's Λ and β.
- The recursion in (b) is **not complete** for the bodies the note says it covers. A composite through an entry whose source S(X) is not X needs a clause it doesn't have (N-1). This is a gap in the plan, not a soundness problem, because such a body would fall back to the labelled read. But the note says the corpus is covered, and vignette 24's cutc body and vignette 25's multimap bodies are not.
- (c) is correct only in the special case the corpus uses (N-2).
- (d) is fine.

## (a) and (b): faithfulness

The old Λ(W; c) : W → N takes a body c : W → X under the binder (X, Δ). W is outside the binder, as vignette 5's failing check shows. The body can use:

- the entries of Δ;
- π := rec(N; X, …), the projection at the bound model;
- parameters that do not mention X.

Reading c at the generic model, with X := N, e := υ_e and π := 1_N, gives a map W → N.

Taking π := 1_N rather than [υ]_X is a choice of definition, and it costs nothing. The alternative differs from it by gen ≡ 1, and with this choice nat at π is just the left unitor.

The old β(N; σ; W; c) : Λ(W; c) ; rec(N; σ) → c[σ] means c[σ] with π := rec(N; σ) = [σ]_X. That is exactly the target of nat_c(σ) : c[υ, 1] ; [σ] ≡ c[σ, [σ]]. So β := |nat_c(σ)| has the old type, and it is invertible by construction, where before it came from a head mark.

η(N; h) : Λ(W; h ; π) → h becomes comp(h, 1_N) → h, the right unitor. That is correct.

The corpus has no body that uses rec at a model other than the bound one. Every rec inside a Λ body is rec(N; X, entries…), which I checked with grep. A body like that, for example rec(N; X, z, comp(s, s)), would need (unit) at a derived model. It is right to leave it to the labelled read.

## (b): completeness of the recursion — N-1

The entry clause covers an entry used alone. Since W is outside the binder, that only happens when the entry's source is Δ-free, as for z : ⊤ → X, inl and nil.

An entry whose source mentions X only appears composed, as c′ ; e with c′ : W → S_e(X). Its naturality is built from three pieces:

- nat_{c′} along the source action, of type c′[υ] ; S_e([σ]) ≡ c′[σ];
- [σ]_e : υ_e ; [σ] ≡ S_e([σ]) ; σ_e;
- associators.

When S_e = X, nat_{c′} is the ordinary nat, and the composite clause as written is enough. That covers comp(π, s) in vignettes 5, 6 and 12.

When S_e is not X, the body c′ is a map **into a source**. The recursion has to be defined for bodies W → S(X) relative to S's action, which is `src_action` in the checker. It needs one clause per source former:

- **Pairing into a cone source (X × X, a discrete Lim).** The clause is nat of each leg, then uniq: Λ(c⃗) ; S([σ]) ≡ Λ(c⃗[σ]) by (unit) at C := ([σ]_W ≡ h_W), as in cone.rs.
- **⊗ and `mpair`, and `cutc` into a cotensor.** Vignette 24's body is comp(cutc(pair0; mcomp(mpair(D, X); id(D), π)), cons), where cons : D ⊗ X → X. Its naturality needs the naturality of cutc along D ⊗ [σ]. That comes from cute and the uniqueness of currying, not from whiskering. The note lists cutc(…) as covered, but no clause builds it.
- **Lists, for multimap entries** (vignette 25: mcomp(cons; π, id(U)), mcomp(π; consT)). [σ]_cons has type mcomp(υ_cons ; …) ; [σ] ≡ mcomp(σ_cons; [σ], id(U)). Its whiskering is planar substitution with (SLOT-coh) associators. "Composite" should name mcomp explicitly, with the input-wise source actions.

The fix is to state nat for a body c : W → T(X), where T is X or a source built from X, with type c[υ] ; T([σ]) ≡ c[σ]. Then add the clauses above, or say which of these bodies fall back to the labelled read. Then "these bodies cover the corpus" is true, or the corpus count under the flag shows the fallbacks.

## (c): the cone — N-2

The old rule (`Tm::Cone` in check.rs) accepts **any** model σ: `check_model(b, &sg)`. Its type is rec(N; σ) ; h → rec(N; τ), with cells c_e : σ_e ; h ⇒ S(h) ; τ_e. The general translation is **one** (unit), at the composite morphism [σ] ; (h, c⃗) : υ → τ, which gives [σ]_X ; h ≡ [τ]_X. Its cells are [σ]_e pasted with the ≡ of Inv(c_e).

"(unit) twice, gen ≡ 1 and [τ] ≡ h" is the case where σ is the Λ-generic model. That is every use in the corpus (vignettes 5, 7, 9, 12, 13, 17), but it is not the rule.

In that case, the old σ is (N, Λ(z), Λ(comp(π, s))). Read at the generic, this is (N, υ_z, comp(1_N, υ_s)), and it is **not** υ syntactically. So gen ≡ 1 is (unit) at 1_N : υ → σ_Λ, with unitor cells at s.

The probe takes zero and succ as `ups(N; z)` and `ups(N; s)` directly, so it doesn't test that form. I suggest adding a probe line with succ := comp(id(N), ups(N; s)).

Cell entries, such as the circle's loop in vignette 7, need the morphism's 3-cell at the cell entry. That cell is the ≡ of Inv of the old c_l. This is covered by "Inv(c_e)", and `cell_end`'s projection and composite-end cases carry over as they did for cones.

## (d): LamC and betaC

These are the same construction one dimension up. A cell body γ is read at the generic model. betaC is the naturality of γ, built from nat of its two ends, the morphism's cells at cell entries, and interchange.

Inv of LamC(γ) is Inv of γ[υ]. That is built wherever γ's Inv is built, and at an entry it is the entry's own data, not a label. N-1 applies here too: a cell body through a source that is not X needs the same source-relative clauses.

## Not checked

The parked slice 6 plan for (unit→) at a cone, as asked.
