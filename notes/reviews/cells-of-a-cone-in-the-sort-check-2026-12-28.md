# Reading: cells of a cone that lie in ⋆ (F7, Lemma 2)

*2026-12-28, thread "Check kernel derivations and decidability". Reads §4.6, the row F7 of §0, and the sentence for F7 in §6 of `../rules-typed-at-every-signature.md`, as in PR 4312. Ledger S153 (d). Asked: the four points below. f ; g is f first.*

**Verdict: §4.6 holds, and so does Lemma 2.** F7 adds no strength. It is derived from the present clause (F2) and from (con). There are two points about wording (N-1, N-2). Neither changes a statement.

## 1. Is C_r[σ, 1_σ] literally the type of S⃗(1) ◃ σ_r?

Yes. C_r is written with ; and ◃, which are whiskering, a term former. The pullback is what whiskering *means* for a family and for a map of total objects. The type is not formed by a separate limit term. Put h := 1_σ, τ := σ. Then S⃗(h) becomes S⃗(1) by substitution, u[τ] becomes u[σ], and C_r[σ, 1_σ] is (S⃗(1) ; u[σ] → S⃗(1) ; v[σ]). This is the type of the whiskering of σ_r : u[σ] → v[σ] by S⃗(1). No reassociation is needed: u[τ] stays one term, also when u = a ; F. For a list S⃗ the identification of multimaps out of S⃗ with maps out of S₁ ⊗ … ⊗ Sₙ, by (lift), is applied to both sides in the same way, so it commutes with the substitution. At ⋆⁻ the map of total objects goes the other way, but the whiskering is the same. The sources S⃗(σ) do not mention τ or h, so the substitution does not touch them.

## 2. (nat) at θ, then at the cell that θ lies over S⃗

This is enough, also at 1_σ. It is (con) at the telescope (θ, ψ) with two entries, where ψ : (θ ▹ p) · o′ ≡ o. Both entries are types of cells between multimaps with sources over G (the total object W₀ of w₀, and S⃗) and a constant target. A constant target is covariant. The type of ψ mentions θ, so at 1_σ it reads with θ⟨1_σ⟩ in place of θ. The given ψ is moved along θ⟨1_σ⟩ ≡ θ, which is (nat-β). Then (con-β) says that the pair at 1_σ is ≡ the given pair (θ, ψ). The sheet's (con) and (con-β) cover telescopes (sheet §6), so nothing new is used.

**N-1 (wording).** Say "(con) at the telescope (θ, ψ)" in place of "(nat) first to θ and then to the second, moved along (con-β)". It is the same argument, and it names the rule that carries it.

Why the conjugation is needed: without it the sources of the cell type t ≡ t′ would be the total object of w, which varies with h and need not be covariant (U(Ψ)). After conjugation by c_w and c_{w′} the source is W₀, which is over G.

## 3. Does w₀ ≡ w hold for every w that the clause allows?

Yes. w₀ := w[σ, 1_σ] has the same form as w, since substitution keeps the form (t ; G, U(Ψ), or one of these after a map). Its sources are those of w, since they are over G. So (w₀ ≡ w) is an instance of the present clause, and c_w := refl⟨h⟩ is (nat) at it. The lemma uses nothing else.

The case asked about: w := m ; U(Ψ[τ]) for a map m : S → Core(Z[τ]), S over G, Z a carrier. The present clause allows (w₀ ≡ w) directly. It is also sound for the reason §4.3 gives, without restricting U(Ψ) along m (which `first-structures-restrict-over-groupoids.md` gives only for maps of groupoids, so not for every S):
```
m₀ ; Core(h_Z)  ≡  m                            (nat) at this type: sources S, target Core(Z[τ]); at 1_σ a unit
m ; U(Ψ[τ])  ≡  m₀ ; Core(h_Z) ; U(Ψ[τ])  ≡  m₀ ; U(Ψ[σ])     the second cell is κ of §4.3, after m₀
```
For example with an entry c : ⊤ → Z and m := Core(c), this is U(Ψ[τ])_{c_τ} ≡ U(Ψ[σ])_{c_σ}, through the component h_c.

## 4. Another kind of entry whose component has no type?

None found. Checked:

| Entry | Component |
|---|---|
| r : u → v of a cone in ⋆, at the side | C_r, F7 |
| r : u ≡ v, and cells ≡ between such cells, any dimension | F7, second half |
| a directed k-cell in ⋆, k ≥ 2 | an arrow over S⃗ ⊗ ⟦Dᵏ⁻¹⟧ with entries ≡ for its ends; F7 with that source |
| `inv`, `ps`, mix(P\|Q) on such a cell | properties, no component (§4.2) |
| ends over an extension X.N, a total object E, S ×_X E | sources covariant (§4.1), so S⃗(h) exists |
| a cell in ⋆ of a last structure that is not a cone (carrier in a target) | the same formula; the lemma does not use that Δ is a cone |
| a cell of a cone in ⋆ in a gap other than the side | refused: for carriers it is written as an operation into a family over S₁ ⊗ ⟦D¹⟧ ⊗ S₂, and no entry of a last signature ends in ⋆ (sheet §6, *Bases*), so there is no such entry |

**N-2 (wording).** The sentence for F7 does not say in which gap w → w′ stands. Add "at the side": after S⃗ at ◁, before S⃗ at ▷. In another gap a cell between families is not a map of total objects, and `directed-cells-over-the-sort.md` shows that reading it as one is inconsistent. At ▷ the lemma holds by the mirror.

## 5. What this does not read

The rest of the note, which has its own reading (`rules-typed-check-2026-12-28.md`). The soundness of F2 itself, which is `structures-over-the-sort-check-2026-12-27.md` §1.
