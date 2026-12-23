# Reading: `morphisms-by-contraction.md`, (nat) in the form of coherence

*2026-12-23, "Settle the kernel mark judgment", at the coordinator's request. Read: §§0–5 of the note, against `spec/kernel-summary.md` §6 as it stands, `reviews/theorem-r-new-packages-check-2026-12-23.md` §6, and `ad-hoc-primitives.md` §2.3. Asked: whether the new rule has exactly the strength of the present (nat) at maps and at cells, in both directions; whether (nat-β) says the right thing; and whether the uses of (nat) still work. Decidability and soundness are read elsewhere. §7 of the note, on structures in multimaps, was not asked and is not read here. Argument level.*

## Verdict

**The rule is right, and it has the strength of the present (nat) and (nat-β), at maps and at cells, in both directions.** This holds up to the translation between the two notions of morphism, which differ entry by entry by a move along a derived cell of type ≡. (nat-β) says the right thing. Every use that I know of goes through. There are four precisions. P1 should be written into the note before the sheet changes. P2–P4 are wording only.

| Question | Answer |
|---|---|
| New ⟹ old, at maps | **yes** (§3.1 of the note). C := (c[σ] ; T(h) ≡ S⃗(h) ; c[τ]) has sources S⃗(A) over Γ and target T(B), so it is a legal C. At 1_σ it is inhabited by a unit coherence moved along T(1) ≡ 1 and S(1) ≡ 1, which are (nat-β) at 1_{T(A)} and 1_{S(A)}. The old T(h), the lift of the moved structure, is joined to 1_{T(A)}⟨h⟩ by determination. At 1_σ both are ≡ 1, by (nat-β) and (unit) for Δ′ |
| New ⟹ old, at cells | **yes.** C := (mv(c[σ] ▹ T(h); h_a, h_b) ≡ S(h) ◃ c[τ]), with h_a, h_b the derived cells of the previous row. At 1_σ, h_a and h_b are ≡ to units by (nat-β), so a coherence inhabits C there |
| Old ⟹ new, at maps and cells | **yes** (§4). It needs the morphism m : (A, σ, 1_σ) → (B, τ, h) of Δ^σ, which the repaired program constructs (`theorem-r-new-packages-check` §6). The sources of C are over Γ, so S(m) is absent. T(m) is T(h), because the only carrier of Δ^σ is B and m is h_X there. So nat_a(m) : a[σ, 1] ; T(h) ≡ a[τ, h] for each end a. p ▹ T(h), moved along these in every lower dimension, has type C. At h = 1_σ, m ≡ 1 by construction (step 4 there), and old (nat-β) makes the moves trivial |
| Is the side condition right? | **yes.** Both counterexamples of §4 are right: a source in B gives a retraction of every h, and so does a contravariant target, with h ; r ≡ 1 by determination. With the condition, C is a functor on the coslice σ / Str_Δ, and (σ, 1_σ) is initial there. So p⟨h⟩ is C(!)(p), which is the Yoneda argument |
| Does (nat-β) say the right thing? | **yes.** p⟨1_σ⟩ ≡ p is a cell of type ≡, the analogue of (coh-β). The old (nat-β) is its case at the C of the first row. It excludes the second reading of `ad-hoc-primitives.md` §2.3 (Σ = (X, E : 1_X ≡ 1_X), the loop of the circle). The new form of the old determination lemma is one more instance (§3.2) |

**One check on the typing, which holds.** The cell h_e is typed over Δ_{<e}^σ, that is, the carriers, τ before e and h before e. τ_e enters only on the right-hand side, S⃗(h) ; τ_e. At an operation, C = (S⃗(A) ▸ T(B)) has no ends. At a cell r, C's ends are S⃗(h) ; u[τ] and S⃗(h) ; v[τ], with u and v terms over the entries before r. So the coslice used for h_e is that of σ|Δ_{<e}, in which (σ, 1) is initial. If C had been typed over a part with τ_e but without h_e, (σ, 1) would not be initial there, since h_e need not exist. The note's "for the entries before e" is exactly what is needed.

## P1. Composition of morphisms and functoriality in S: to be written

The note does not say how morphisms compose. The sheet uses composition in "nat_c(f ; h) is the composite of nat_c(f) and nat_c(h)", in "Change of structure" ([σ] ; h ≡ [τ]), and in Lemma U. The old type of a composite pasted f_d ▹ T(g) with S(f) ◃ g_d along T(f ; g) ≡ T(f) ; T(g). In the new form, three statements are proved together, by induction on the entries of Δ.
- (a) f ; g is a morphism.
- (b) p⟨f ; g⟩ ≡ (p⟨f⟩)⟨g⟩.
- (c) S(f ; g) ≡ S(f) ; S(g).

Here f : σ → τ and g : τ → ρ, and in (b) the outer ⟨g⟩ is the rule over Δ^τ, for the type C[–, f ; –].
- *(a) at e.* (f ; g)_X := f_X ; g_X, and (f ; g)_e is the chain
  (S(1) ; σ_e)⟨f ; g⟩ ≡ ((S(1) ; σ_e)⟨f⟩)⟨g⟩ ≡ (S(f) ; τ_e)⟨g⟩ ≡ S(f) ; (S(1) ; τ_e)⟨g⟩ ≡ S(f) ; S(g) ; ρ_e ≡ S(f ; g) ; ρ_e.
  It uses (b) and (c) on the prefix, and f_e and g_e. The third step is determination over Δ^τ: both sides agree at g = 1_τ by (nat-β).
- *(b) and (c) at the prefix* are determination over Δ^τ. At g = 1_τ the two sides agree once f ; 1_τ ≡ f as morphisms on the prefix. That holds by (a) and (nat-β), and p⟨–⟩ is moved along it by (coh′).

So the induction is well founded and uses nothing new. In the same way, for a composite expression S = F(G(X)), S(h) ≡ F(G(h)) by determination, where F(k) for a map k is 1⟨k⟩ for the signature with one carrier. With this, "nat_c(f ; h) is the composite" is the old proof unchanged. That proof fixes f, varies h, and compares two cells that agree at 1_σ.

## P2. Cells between morphisms

Lemma U (`ad-hoc-primitives.md` §2.3) and uniqueness at every level use cells ℓ : h ≡ h′ of morphisms. In the new form the component at e compares h_e with h′_e after p⟨h⟩ is moved to p⟨h′⟩ along ℓ restricted to the entries before e, by (coh′). That is the situation of the repaired remark in Lemma U: the list is made of pairs (y, c : w ≡ y), where w is h_e composed with coherences. So Lemma U goes through as written. The note should say that cells between morphisms are typed this way.

## P3. The translation between the two notions of morphism

§4 says this in one sentence ("differ entry by entry by a move along a derived cell"). It is right. The carrier maps are the same. At an entry, the old type and the new type are joined by determination, because both are cells over Δ_{<e}^σ that agree at 1_σ, where both are ≡ to σ_e. Every rule that mentions a morphism, namely (lift), (unit), the arrow clause and Lemma U, reads its carrier maps and its entry cells only through such types. So it carries over by these moves. A sentence saying which rules read morphisms would close this.

## P4. Entries that are properties

A carrier with the `grpd_k` datum, and the entries of ! for a first Δ, are not mentioned. The datum is a property, so a morphism has no component there, as now. The entries of ! are entries of Δ, so they get components h_e of the new form, and morphisms over t are the coslice in structures over t. Nothing changes, but one sentence each would help.

## The uses of (nat)

| Use | Still works? | Why |
|---|---|---|
| **The determination lemma** (`theorem-r-new-packages-check` §6; `ad-hoc-primitives.md` §2.3; canonicity §10.2) | **yes, and simpler** | It is the rule at the type t ≡ t′ (§3.2). The morphism m and the repaired program are no longer needed for it. Its consequences (nat_d(h) ≡ h_d, nat of a composite as a pasting, every chain of interchanges) are instances |
| **Uniqueness of [σ] and Lemma U** | yes | (nat) at c := [–] is the derived old (nat). nat_d(h) ≡ h_d is determination. Cells of morphisms as in P2 |
| **Functoriality in S** (T(f ; g) ≡ T(f) ; T(g), S(1) ≡ 1, composite expressions) | yes, once P1 is written | S(1) ≡ 1 is (nat-β). The rest is P1. The old recursion for T(h) and for the unit cell is not needed |
| **Naturality of cells from that of maps** (sheet §11, by (shape)) | yes, and no longer needed | The new rule is stated for cells directly. The (shape) reading gives a second term of the same type, joined by determination |
| **Connections** (`derive-connections.md`, `connections-from-descent.md`) | yes | Neither cites (nat) by name. Their naturality in W and Z is (nat) for a signature with bare carriers. Sources may contain the carrier, as in "natural in W". The derived old (nat) covers this, since its sources S(A) are over Γ |
| **The descent notes** (`descent-is-effectivity.md`, `descent-comparison-form.md`, `descent-one-rule.md`, `universal-from-descent.md`) | yes | None cites (nat). Only `descent-forms-translation.md` does, and says only that (nat) holds for every term. They use morphisms of structures only through (lift) and (unit) at last structures with source N ×_P X, and through the arrow clause. (lift) and (unit) read carrier maps, which do not change. In the arrow clause the faces change from mv(f ; υ_r; h_u, h_v) to f ; υ_r⟨p⟩ (§3.4). That term has the same type and is joined to the old one by determination, and the proofs use only the clause's existence and uniqueness. At a linear source N ×_P X, S(h) = 1⟨h⟩ has target N ×_P B, which mentions τ's entry B → P. Precision 3 of the note allows that |
| **Arrows into a limit, at a cone entry with target over Γ** | yes | There C = (A ▸ K) is constant in B. So σ_e⟨h⟩ ≡ σ_e by determination, and h_e is the usual σ_e ≡ h_X ; τ_e |
| **(nat) along a directed k̂ : σ → P under (PW)** (`ad-hoc-primitives.md` §2.3, "if S contains X it is open") | unchanged | k̂ is a morphism out of σ, so the new rule applies to it as the old one did. The open case stays open. It is about naturality along cells, which neither form gives |

## Owners

| Item | Owner |
|---|---|
| P1 (composition and functoriality, by induction on the entries) written into the note | "Make the kernel uniform in CaTT style", through the coordinator. A pointer is in the note. The first reading, `morphisms-by-contraction-check-2026-12-23.md`, does not cover it |
| P2–P4, one sentence each | the same |
| §7 of the note (structures in multimaps) | not read here; its reading is listed in the note's §6 |
