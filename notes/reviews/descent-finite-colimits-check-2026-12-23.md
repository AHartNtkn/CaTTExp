# Check of `descent-finite-colimits.md` and `lost-results-triage.md` §§1–5

*2026-12-23, independent reading, argument level, by hand. This reading covers `descent-finite-colimits.md` (all of it) and `lost-results-triage.md` (§5, and the classification in §§1–4). It used `kernel-summary.md` §§6–8 and §11, `descent-and-what-it-gives.md` §§1 and 4, `descent-from-algebras.md` §§1–2, `reviews/descent-from-algebras-second-check-2026-12-23.md` §§1 and 3.4, `yoneda-kan-and-quotients.md`, and the old `derived-rules.toml` (`git show 6976c663^:notes/derived-rules.toml`).*

## Verdict

| Part | Verdict |
|---|---|
| Theorem (§0), the gluing of objects, maps and cells | **correct with fixes** (F3, F4, F6) |
| Lemma P, and the side of ⊗ | **correct.** γX_x is on the left, as §8 and §7 "Orientation" require. Minor fix F1 |
| Lemma S | **correct with fixes** for the globes where it is used. For general Γ the orientation argument is **not shown** (F2) |
| Lemma I | **correct** |
| Lemma E | **correct with fixes.** Its proof has a gap, and the theorem does not use it (F5) |
| §2, the case d = 1, unlabelled and labelled | **correct.** The unlabelled case is Lemma S at Γ = D⁰ (F7) |
| §2, the case d ≥ 2, boundary handling | **correct with fixes.** The justification as written is wrong, and the argument needs no induction on d (F3) |
| §2, the "Reading" | **correct with fixes.** The cell lives in the cartesian hom (F4) |
| §2, the J² check | **correct.** It confirms Jᵈ ≃ D^{d−1} (F7) |
| §3, the induction over Γ and the levels | **correct with fixes** (F6) |
| Corollary (the old row) | **correct with a fix** (F4) |
| Corollary (universality) | **overclaimed** (F8) |
| "What is not covered" | **incomplete** (F9) |
| Triage §5: tr at identity, tr-comp, tr-map | **correct** (tr at identity: minor fix in F10) |
| Triage §5: tr-ps, tr-nat | **correct with fixes** (F10) |
| Triage §§1–4 | **three rows wrong or misjustified:** O-pd, O-init-g/O-colim at k = 1, and Lemmas D± (F11). Two rows are overclaimed or incomplete: (DESC-univ) and LOC-fib (F8, F12) |

## Findings

**F1 (Lemma P: the proof, and a unification).** "Maps out of the two sides are the same telescopes, naturally in Z" is not something INIT gives. *Fix:* exhibit a model of each signature on the other's carrier, and apply INIT's uniqueness in both directions. *Unify:* the object-variable case is the d = 0 case, since ∂D⁰ = ∅ and γX ⊗ ⟦D⁰⟧ ≃ γX. State Lemma P and §3 once, for d ≥ 0.

**F2 (Lemma S: orientation, and stating it for general Γ).** The claim that orientation does not matter holds only because Dⁿ, ∂Dⁿ and Jⁿ are invariant under every duality. For general Γ it does matter. Collapsing the ends of ⟦D¹⟧ ⊗ ⟦Γ⟧ gives Σ of a dual of Γ. ⟦Γ⟧ ⊗ ⟦D¹⟧ gives ΣΓ itself only if, with D¹ on the right, ∂^ε(v ⊗ 01) contains ∂^ε v ⊗ 01 in every dimension (Steiner's sign rule), and the note does not check this.

*Fix:* state Lemma S for Γ ∈ {Dⁿ, ∂Dⁿ, Jⁿ}, which is all that §2 uses. Otherwise, add the sign check against `conventions.md` §3.1. Three further corrections:
- (a) "Invertible where v is labelled" should cite (INV-fac): v ⊗ 01 has an invertible factor. It should not cite INIT-lax.
- (b) Say that ⟦Γ⟧'s signature satisfies (PW): its entries have source ⊤.
- (c) §2 also needs Lemma S to be *natural in Γ*: the inclusion A ⊗ ⟦∂Dᵈ⟧ → A ⊗ ⟦Dᵈ⟧ is the map of lax pushouts induced by ∂D^{d−1} ⊂ D^{d−1}. Add one line for this.

*Better:* remove the parameter A. A ⊗ – is a left adjoint (A\–), so it is enough to prove (⟦Γ⟧ ⊗ ⟦D¹⟧) ⊔_{⟦Γ⟧ ⊗ ∂D¹} ∂D¹ ≃ ⟦ΣΓ⟧.

**F3 (§2, d ≥ 2: the boundary).** The note says "maps over A ⊗ ⟦D^{d−1}⟧ with a given restriction are given by the levels k ≥ 1 of (DESC)". This is wrong: the levels glue *maps of fibrations*, and m is an arbitrary map. The step is not needed either: the datum is simply m together with a cell of type ≡, m|_{A⊗∂D^{d−1}} ≡ m_∂. *Fix:* replace the bullet with the following.
- Identify G| with H := a*F′ by the levels of (DESC) over A ⊗ ⟦∂Dᵈ⟧, which is a lax pushout by Lemma S at ∂D^{d−1}.
- Take h₀ and h₁ to be the γ-maps.
- Take σ to be the ≡ above. It is read through (tr-nat) and ζ: tr_c(G|) is the restriction of tr_c(G), which is ≅ m|, and tr_c(H) ≅ m_∂.

The lift of an invertible datum is invertible, so G| ≅ H. Delete "this is where the induction on d is used". The note uses only Lemma S at every d, with the naturality of F2(c). If the cells of m must be unwound, do it through the free fibration: arbitrary maps π*E₀ → π*E₁ are the maps of fibrations T(π*E₀) → π*E₁. Only then do the levels apply.

**F4 (§2, "Reading", and the old-row corollary).** m is a map E₀ ×_A (A ⊗ ⟦D^{d−1}⟧) → E₁ over A. At A = ⊤ this is E₀ × D^{d−1} → E₁, a (d−1)-cell of the *cartesian* hom E₀\ᵐE₁. It is not a lax cell (E₀, ⟦D^{d−1}⟧ ▸ E₁). This agrees with straightening, where the homs of Cat_ω are cartesian, and with the old row's domain B_v ×_{γx} E_x (second check §3.4). *Fix:* say so in both places.

**F5 (Lemma E).** The lemma says that uniqueness gives "an invertible cell, which is the comparison composed with h⁻¹". The proof does not show that the cell given by uniqueness *is* the canonical comparison. *Fix:* the comparison is the mate of η′h ≡ T h η under α ⊣ η and α′ ⊣ η′. When h and T h are invertible, it is the canonical invertible cell between the two left adjoints of η′. Nothing in §§2–3 uses Lemma E: the identity needs no lemma. Move it to `descent-and-what-it-gives.md` §1, where it justifies asking only for Inv(e).

**F6 (§3, cell step).** The note says "G is chosen with its boundary equal to a*F′; the equivalence is the identity, by Lemma E". This is not right. G| ≅ a*F′ by the levels (F3), and that Inv map is the e of the (≡)-instance. *Fix:* reword it so. Also add one line: the bases of (DESC) are the colimits S_T, and Lemmas P and S identify them only up to an invertible comparison. Fibrations move along that comparison by (base-change), which is an equivalence on Fib along an invertible map.

**F7 (special cases).** At Γ = D⁰, Lemma S gives the unlabelled d = 1 case, since ΣD⁰ = D¹ and A ⊗ ⟦D⁰⟧ ≃ A. Only labelled d = 1 is a separate case (J¹ ≠ ΣJ⁰). The J² check is right, and it shows Jᵈ ≃ D^{d−1} (second check §3.4). Record this: G over A ⊗ ⟦Jᵈ⟧ is the unlabelled case at d − 1.

**F8 (universality corollary, and the triage row (DESC-univ)).** Every step of §3 is a pseudo pushout, so Lemma U applies there. But for d ≥ 2 both pieces, γX ⊗ ⟦Jᵈ⟧ and γX ⊗ ⟦∂Dᵈ⟧, are lax pushouts (Lemma S), *labelled or not*. Expressing their totals through the data therefore needs the lax analogue. *Fix:* the statement is "derived when every cell variable is labelled and of dimension 1". Otherwise the totals over the pieces are only pullbacks, or the result waits on (COLL′). The alternative is to prove that a fully labelled index can be attached along groupoidal pieces, which is not shown. Correct `kernel-summary.md` §7 and triage §2 to match.

**F9 (scope).** Not covered, besides recursive sorts:
- initial models with `grpd_k`, `⋆^{≤n}` or filler entries: ‖C‖_n, |W| and the k-cores. These need (DESC-tr) or another rule (open, S108);
- Img;
- infinite indices. §4.10 reduces its sequential colimit to a coequaliser on ⊔ₙ Xₙ, which is a finite colimit of a sort over ℕ.

Add these.

**F10 (triage §5).**
- *tr at identity.* ĉ ≅ η ∘ c₀ is a cell of type ≡ from (uniq), not an equation. The cell lies over B because of t. Add both points.
- *tr-ps.* It needs tr to respect ≡ of cells (c ; c⁻¹ ≡ 1 ⟹ tr_{c;c⁻¹} ≅ tr_1, by (ind)). Add this.
- *tr-nat.* The right statement is tr_{c∘g} ≅ g*(tr_c), a cell of type ≡ over B′ from the naturality of Λ and the β-cells. It is not "tr_c ∘ g*, an equation of terms". This was the old form, "compares h*tr_c with tr_{c ▹ h}".
- *tr-comp and tr-map* are right as written. tr-map is at b ∘ c, with \widehat{bc} = [⟦D¹⟧, b] ∘ ĉ.

**F11 (triage §4, misclassified).**
- *(O-pd)* is "⟦Γ′⟧ is `trunc n`" for pasting contexts. It is derived again in `descent-and-what-it-gives.md` §4.5, which is checked, given (img). Move it to §2.
- *(O-init-g) and (O-colim) at k = 1* are used by wanted results: "S¹ is a groupoid" in §4.1, step 6; "ℕ is a groupoid" in §4.7; H, X, T and Q in §§4.8 and 4.10. Those sections prove them inline, by recursion into the core. Encode–decode does not prove them, though the row says it does. Move them to "derived again" (by the core section, with ι monic) and keep k ≥ 2 as not wanted.
- *Lemmas D±* are a test over Core(W) for fibrewise invertibility (`rule-replacements.md`). They are not "inner gaps". "Not wanted" stands, because Lemma 1 builds its inverses directly, but give the right reason.

**F12 (triage §4, LOC-fib).** "Not wanted" stands. Note, though, that Kan §3, step 3 ("L is a fibration") proves the needed instance of LOC-fib inline, through (U1)⁻. So the row (DESC-univ) should record that a wanted result uses it at the cartesian variance, at T = ≡.
