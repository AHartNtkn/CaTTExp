# ICaTT's recursor is admissible

*Proof note, 2026-12-14. Ledger item E4 (the "Remaining" clause: whether ICaTT's rec is admissible). Thread "Prove ICaTT rec admissible". Answers in-house the question of the former outbox prompt `conjectures/outbox/icatt-rec-admissibility.md` (now retired, see `conjectures/retired/icatt-rec-admissibility.md`). Notation follows `icatt-and-rice-rules.md` §3: `∗` is composition in diagrammatic order, `[γ]` is substitution, Eⁿ⁺¹ = Dⁿ⁺¹ ⊲ (e : Inv(d)) is the walking equivalence.*

**Status.** Proof written here; independent check recorded in §7. Not machine-checked: the catt artefact of arXiv 2602.16602 could not be run in this environment (§5 gives the term in its syntax).

**Setting.** As in the outbox prompt: ICaTT (Benjamin–Champin–Markakis, arXiv 2602.16602) **without its β/η equations**, which is also the only version the project may use (standard 5). Type equality is syntactic. ICaTT⁻ is ICaTT without rec-intro (the paper calls the former `corec`). Pasting contexts and full types Θ ⊢full A are CaTT data: the paper defines Var and fullness on CaTT syntax only, so coh_{Θ,A} has Θ a pasting context and A a CaTT type over it. Inv-terms enter a coherence only through its substitution γ. All cell dimensions k, m below are ≥ 1.

## 0. Results

**Theorem A (rec is admissible).** There is a map (−)* from ICaTT raw syntax to ICaTT⁻ raw syntax, the identity on ICaTT⁻ syntax and commuting with substitution, such that every ICaTT judgment Γ ⊢ J gives the ICaTT⁻ judgment Γ* ⊢ J*. In particular, if Γ and t are rec-free and Inv(t) is inhabited in ICaTT, it is inhabited in ICaTT⁻.

The translation never uses rec's coinductive premises t_ilu, t_iru, and never uses t_r or t_ru either. All it needs from a rec instance is the term t over Eⁿ⁺¹, the substitution γ, and (only when dim t ≤ n) the existence of a left unit t_lu.

**Theorem B (ICaTT⁻ is complete over walking equivalences).** Over Eⁿ⁺¹, in ICaTT⁻ (and so, by Theorem A, in ICaTT):
1. every term of dimension ≥ n + 1 has an Inv certificate;
2. a term t of dimension k ≤ n has an Inv certificate iff its k-content c_k(t) is 0 (§3), iff it has some left unit t_l, t_lu : t_l ∗ t → id.

**Lemma 1 (inverses are invertible, finitely).** For every Δ ⊢ E : Inv(s), the terms Inv(linv(E)) and Inv(rinv(E)) are inhabited in ICaTT⁻, by a closed-form certificate (no recursion) in every dimension.

Lemma 1 is the paper's Proposition 5.2, which the paper proves with corec (its only use of corec; `linv-inv` in the artefact). The finite proof replaces the cell linv(irunit(e)), whose invertibility is the same problem one dimension up, by the "sandwiched" inverse ρ̃ = linv(irunit e) ∗ runit(e) ∗ rinv(irunit e). That cell has the same boundary, and its two units use only *forward* cancellators, so its invertibility is a plain inv-intro.

**Answer to the prompt's Q2 (the structural reason).** rec's conclusion is always a substitution instance of Inv(t) for t over a walking equivalence Eⁿ⁺¹. rec is admissible because the rules without it already certify every cell over Eⁿ⁺¹ that could be invertible at all (Theorem B). Three ingredients do this; in any equation-free CaTT-style theory with Inv, inv-intro, can and the destructors they are a sufficient condition (not claimed necessary) for a rec-style rule over walking equivalences to be admissible:
- (i) inverses are finitely invertible (Lemma 1); this is what makes every destructor atom certifiable;
- (ii) can certifies every term whose top-dimensional atoms are certifiable (Lemma 2);
- (iii) over Eⁿ⁺¹, the only top-dimensional variable atoms that are not certifiable are the sphere variables of dimension ≤ n, and a content invariant (Lemma 3) shows that a cell whose content is not zero has no left unit at all, so rec's premises cannot hold for it.

The Benjamin–Champin–Markakis description of free ω-categories on computads with invertible generators (arXiv 2606.30254) is not needed. The prompt's candidate statement ("rec is admissible exactly when the top-generator criterion holds for marked computads") is replaced by the sharper (i)–(iii): only the walking-equivalence contexts matter, because rec's premises live there.

## 1. Top-generated terms and their certificates

Fix a context Γ and a set H of Inv-variables of Γ whose types are Inv(x) for variables x (for Γ = Eⁿ⁺¹, H = {e}, covering d). A categorical term t of dimension k is **top-generated** (TG) when, recursively:
- t is a variable x and H has an h : Inv(x); or
- t = coh_{Θ,A}[γ] and γ(z) is TG for every variable z of Θ of dimension k = dim A + 1 (vacuous when dim Θ < k); or
- t is a destructor atom linv(E), rinv(E), lunit(E) or runit(E), for any Inv-term E.

The **top atoms** of t are the leaves of this recursion: the variables and destructor atoms reached through top-dimensional coherence arguments.

**Lemma 2.** If t is TG then ICaTT⁻ ⊢ Cert(t) : Inv(t), where Cert is defined by structural recursion: Cert(x) = h; Cert(coh_{Θ,A}[γ]) = can(coh_{Θ,A}[γ], {Cert(γ z)}_{z ∈ Var_k(Θ)}); Cert(lunit E) = ilunit(E); Cert(runit E) = irunit(E); Cert(linv E) and Cert(rinv E) are Lemma 1's certificates.

*Proof.* Induction on t. The coherence case is can-intro exactly: its premises are Inv(z[γ]) for the variables z of Θ of dimension dim A + 1. The other cases are a hypothesis, Inv-out, and Lemma 1. ∎

Only the fact that Cert is a function of t is used below.

## 2. Lemma 1: inverses are invertible

It suffices to build the certificate over E^m for each m ≥ 1 and substitute: for Δ ⊢ E : Inv(s) with s of dimension m, the classifying substitution χ_E : Δ → E^m (arXiv 2602.16602, Lemma 4.2; its proof uses only stability of the rules under substitution, so it holds in ICaTT⁻) sends linv(e) to linv(E). The construction over E^m is the suspension Σ^{m−1} of the one over E¹, so it is enough to give it over E¹. Write, over E¹ (x, y : ⋆, d : x → y, e : Inv(d)):

- g = linv(e), h = rinv(e) : y → x;
- λ = lunit(e) : g ∗ d → id_y and ρ = runit(e) : d ∗ h → id_x;
- F = irunit(e) : Inv(ρ) (the paper's §4 typing; Appendix C has the typo irunit(e) : Inv(lunit(e))), with ρ_l = linv(F), ρ_r = rinv(F) : id_x → d ∗ h, λ_F = lunit(F) : ρ_l ∗ ρ → id_{id_x} and ρ_F = runit(F) : ρ ∗ ρ_r → id_{d∗h}.

**Step 1: the sandwiched inverse.** Let ρ̃ = ρ_l ∗ ρ ∗ ρ_r : id_x → d ∗ h (vertical composite of three 2-cells). Then

  inv(ρ̃, ρ, ρ, U_l, U_r, can(U_l, …), can(U_r, …)) : Inv(ρ̃),

with t_l = t_r = ρ and
- U_l : ρ ∗ ρ̃ → id_{d∗h}, the composite ρ ∗ (ρ_l ∗ ρ ∗ ρ_r) → ρ ∗ (ρ_l ∗ ρ) ∗ ρ_r (associator) → ρ ∗ id ∗ ρ_r (whiskering of λ_F) → ρ ∗ ρ_r (unitor) → id (ρ_F);
- U_r : ρ̃ ∗ ρ → id_{id_x}, the composite (ρ_l ∗ ρ ∗ ρ_r) ∗ ρ → ρ_l ∗ (ρ ∗ ρ_r) ∗ ρ (associator) → ρ_l ∗ id ∗ ρ (whiskering of ρ_F) → ρ_l ∗ ρ (unitor) → id (λ_F).

U_l and U_r are composites of 3-cells. Their top-dimensional arguments are coherences (no top arguments, so can with the empty family), whiskerings of λ_F and ρ_F (can with ilunit(F), irunit(F)), and λ_F, ρ_F themselves. So both are TG with no linv/rinv atom at the top, and their certificates are the can terms of Lemma 2 without any use of Lemma 1. There is no circularity.

**Step 2: Inv(g).** Take

  inv(g, d, d, V, λ, can(V, …), ilunit(e)) : Inv(g),

with t_l = t_r = d, t_ru = λ : g ∗ d → id_y (certified by ilunit(e)), and

- V : d ∗ g → id_x, the composite d ∗ g → (d ∗ g) ∗ id_x (unitor) → (d ∗ g) ∗ (d ∗ h) (whiskering of ρ̃) → d ∗ (g ∗ d) ∗ h (associator) → d ∗ id_y ∗ h (whiskering of λ) → d ∗ h (unitor) → id_x (ρ).

V's top arguments are coherences, the whiskering of ρ̃ (certified by can with Step 1's certificate), the whiskering of λ (can with ilunit(e)), and ρ (irunit(e)). So can(V, …) : Inv(V).

The inv-intro premises check: for t = g : y → x, t_l : x → y is d, t_lu : t_l ∗ t → id_x is V, and t_ru : t ∗ t_r → id_y is λ.

**rinv.** Symmetric, with the sandwiched inverse λ̃ = λ_l ∗ λ ∗ λ_r : id_y → g ∗ d of λ (using ilunit(e)): inv(h, d, d, ρ, W, irunit(e), can(W, …)), where W : h ∗ d → id_y is h ∗ d → (g ∗ d) ∗ (h ∗ d) (unitor, then whiskering of λ̃) → g ∗ (d ∗ h) ∗ d → g ∗ id ∗ d (whiskering of ρ) → g ∗ d → id_y (λ). ∎

*Comparison with the paper.* The artefact's `lri e : linv e → rinv e` uses `linv (irunit e)`, and `lriU-aux` needs `Inv (linv (irunit e))`, which is Proposition 5.2 one dimension up; corec supplies it. Replacing `linv (irunit e)` by ρ̃ in `lri` and certifying ρ̃ by Step 1 removes the recursion. The paper's remaining uses of corec go through `linv-inv` (Prop. 5.3, 5.4, 5.5 and `rinv-inv`), so none of its results needs corec.

## 3. The content invariant over Eⁿ⁺¹

Over Eⁿ⁺¹ the variables are x_j, y_j : x_{j−1} → y_{j−1} for 1 ≤ j ≤ n (and x_0, y_0 : ⋆), d : x_n → y_n, and e : Inv(d). Call x_j, y_j (j ≤ n) the **sphere variables**.

**Content.** For a categorical term t of dimension k ≥ 1, define c_k(t):
- for k < n, c_k(t) ∈ ℕ⟨x_k, y_k⟩ (formal sums);
- for k = n, c_n(t) ∈ ℕ, counting x_n and y_n both as 1;
- for k ≥ n + 1, c_k(t) = 0;

by recursion (for k = n, read c_n(α)_w · ∂w below as c_n(α) · (y_{n−1} − x_{n−1}), which is legitimate because ∂x_n = ∂y_n): a sphere variable of dimension k contributes itself (resp. 1); c_k(coh_{Θ,A}[γ]) = Σ_{z ∈ Var_k(Θ)} c_k(γ z) when dim Θ = k, and 0 when dim Θ < k; destructor atoms have content 0. So **c_k(t) is the sum of t's top variable atoms**. For k ≤ n every top variable atom is a sphere variable and contributes a non-zero term. Hence:

(TG ⟺ content zero) For k ≤ n, t is TG iff c_k(t) = 0. For k ≥ n + 1, every term is TG: its only possible top variable atom is d (when k = n + 1), which is covered by e.

For a sphere variable or d, w : a → b, write ∂w = c(b) − c(a) in the group completion: ∂x_{j+1} = ∂y_{j+1} = y_j − x_j for j + 1 < n; ∂x_n = ∂y_n = y_{n−1} − x_{n−1}; ∂d = 1 − 1 = 0.

**Fact F (coherence boundaries; CaTT over pasting contexts).** Let Θ be a pasting context and Θ ⊢full u → v with u, v of dimension k. With content over Θ counting every k-variable of Θ (in ℕ[Var_k Θ]):
- if dim Θ = k + 1, then c_k(v) − c_k(u) = Σ_{z ∈ Var_{k+1}(Θ)} ([tgt z] − [src z]);
- if dim Θ ≤ k, then c_k(u) = c_k(v).

*Proof (sketch, standard facts; the independent check judged the statement true).* Interpret in the free strict ω-category on Θ, which is Steiner's ν(λΘ) (Steiner, HHA 2004; λΘ is strong Steiner, Ara–Maltsiniotis 1607.00668, Prop. 4.13). The syntactic content of a CaTT term equals the k-chain component of its strict interpretation: composites add top components, and lower cells counted as identities contribute 0. CaTT is sound in strict ω-categories with ⟦coh_{Θ,u→v}⟧ the composite ⟨Θ⟩ of the pasting diagram, ⟦u⟧ = ∂⁻⟨Θ⟩ and ⟦v⟧ = ∂⁺⟨Θ⟩ in the composition case, and ⟦u⟧ = ⟦v⟧ in the other case (Finster–Mimram, LICS 2017; Benjamin's thesis). In ν, a (k+1)-cell's k-components satisfy x⁺_k − x⁻_k = ∂x_{k+1}, and ⟨Θ⟩ has top component Σ_{z ∈ Var_{k+1}Θ} z. ∎

*Substitution.* For u a CaTT term over Θ of dimension k and γ : Θ substitution into Eⁿ⁺¹ (sending k-variables to k-terms), c_k(u[γ]) = Σ_{w ∈ Var_k(Θ)} c^Θ_k(u)_w · c_k(γ w). This follows by induction on u, since u is a CaTT term (A is a CaTT type, see Setting) and so has no destructor atoms.

**Lemma 3.** For ICaTT⁻ terms over Eⁿ⁺¹, by mutual induction on typing derivations (the destructor rules carry the derivation of E : Inv(s), hence of s, as a premise, so s in the linv/rinv case is covered even though it is not a subterm of linv(E)):
- (C) for every (k+1)-cell α : a → b, c_k(b) − c_k(a) = Σ_w c_{k+1}(α)_w · ∂w, summing over the sphere variables w of dimension k + 1 (empty when k + 1 > n, so then c_k(a) = c_k(b));
- (I) if E : Inv(s) with s of dimension m, then c_m(s) = 0.

*Proof of (C).* By the form of α.
- *A variable.* If α is a sphere variable, this is the definition of ∂. If α is d (k = n), then c_n(y_n) − c_n(x_n) = 0, and the sum is empty.
- *α = coh_{Θ,u→v}[γ].* Write a = u[γ] and b = v[γ]. By substitution and Fact F, if dim Θ = k + 1, then c_k(b) − c_k(a) = Σ_z (c_k(γ(tgt z)) − c_k(γ(src z))). Since src z and tgt z are variables of Θ and γ is a substitution, γ(src z) and γ(tgt z) are the source and target of γ z. By (C) for γ z, the sum is Σ_z Σ_w c_{k+1}(γ z)_w ∂w = Σ_w c_{k+1}(α)_w ∂w. If dim Θ ≤ k, both sides are 0.
- *α = linv(E) or rinv(E)*, with E : Inv(s) and s : u → v of dimension k + 1. Then α : v → u, c_{k+1}(α) = 0, and c_k(u) − c_k(v) = −Σ_w c_{k+1}(s)_w ∂w = 0 by (C) for s and (I) for E.
- *α = lunit(E)*, with E : Inv(s) and s of dimension k. Then α : linv(E) ∗ s → id. The source is a composite with top atoms linv(E) and s, so its content is c_k(s). The target is a coherence on a disk of dimension k − 1 < k, so its content is 0. The left side is −c_k(s) = 0 by (I), and the right side is 0. runit is the same.

*Proof of (I).* By the form of E.
- *e* : s = d, of dimension n + 1, so c = 0.
- *ilunit(E′), irunit(E′)* : s is a destructor atom, content 0.
- *can(coh_{Θ,A}[γ], {e_z})* : c_m(s) = Σ_z c_m(γ z) (or 0 if dim Θ < m), and each term is 0 by (I) for e_z.
- *inv(s, t_l, t_r, t_lu, t_ru, …)* : apply (C) to t_lu : t_l ∗ s → id. The target has content 0 and the source has content c_m(t_l) + c_m(s). So −(c_m(t_l) + c_m(s)) = Σ_w c_{m+1}(t_lu)_w ∂w.
  - If m ≥ n there are no sphere variables of dimension m + 1, so the right side is 0. Both contents are non-negative, so c_m(s) = 0. (For m ≥ n + 1 this is trivial anyway.)
  - If m < n, the right side is M · (y_m − x_m) with M = Σ_w c_{m+1}(t_lu)_w ≥ 0. The left side has a non-positive y_m-coefficient, so M = 0, and then c_m(t_l) + c_m(s) = 0. ∎

The case analysis is exhaustive for ICaTT⁻: categorical terms are variables, coherences and destructor atoms, and Inv-terms are variables, can, inv and the two Inv-valued destructors (no coherence has an Inv type).

**Corollary (one-sided units force content zero).** If over Eⁿ⁺¹ there is an ICaTT⁻ term t_lu : t_l ∗ t → id with t of dimension k, then c_k(t) = 0. This is the inv case of (I) read without E. That case uses only t_lu.

*Proof of Theorem B.* (1): every term of dimension ≥ n + 1 is TG, so Lemma 2 applies. (2): if c_k(t) = 0 then t is TG, so Lemma 2 applies; conversely (I), and the Corollary for the left-unit form. ∎

## 4. Proof of Theorem A

Define (−)* on raw syntax by structural recursion, homomorphically on every former except

  rec(t, t_l, t_r, t_lu, t_ru, t_ilu, t_iru, γ)* := Cert(t*)[γ*],

with Cert from Lemma 2 for Eⁿ⁺¹ with H = {e} (any fixed junk value when t* is not TG; n is read off the length of γ, and Cert's recursion needs the dimensions of the subterms of t*, which are determined by the raw syntax through type inference). (−)* is the identity on ICaTT⁻ syntax. It commutes with substitution: the only non-homomorphic clause gives rec(…, γ)[σ]* = rec(…, γ ∘ σ)* = Cert(t*)[γ* ∘ σ*] = (Cert(t*)[γ*])[σ*].

Show Γ ⊢ J ⇒ Γ* ⊢ J* by induction on derivations. Every rule except rec-intro is sent to the same rule. Its side conditions (pasting contexts, fullness, Var_{dim A+1}) concern rec-free CaTT data that (−)* fixes. Its type annotations commute with (−)* because (−)* commutes with substitution and with every type and term former. For rec-intro with t over Eⁿ⁺¹ of dimension k, the induction hypothesis gives ICaTT⁻ derivations of Eⁿ⁺¹ ⊢ t*, Eⁿ⁺¹ ⊢ t_lu* : t_l* ∗ t* → id and Γ* ⊢ γ* : Eⁿ⁺¹. Then:
- if k ≥ n + 1, t* is TG (§3), so Eⁿ⁺¹ ⊢ Cert(t*) : Inv(t*);
- if k ≤ n, the Corollary applied to t_lu* gives c_k(t*) = 0, so t* is TG and the same holds.

By substitution (admissible in ICaTT⁻, arXiv 2602.16602 Lemma 4.3, whose proof only uses stability of each rule), Γ* ⊢ Cert(t*)[γ*] : Inv(t*[γ*]) = Inv((t[γ])*). The premises over IHₜⁿ⁺¹ are never translated. ∎

Suspension does not appear in the proof, because the only rule that mentions it (rec's IH context) is dropped.

## 5. The finite certificate in the artefact's syntax

Untested (the artefact binary could not be run here). Checked by hand for types in the independent review; destructor applications may need the artefact's parenthesised form `linv (e)` to parse. These are drop-in replacements for `lri`, `lriU-aux` and `linv-inv` of `proofs/invertibility.catt` (zenodo 10.5281/zenodo.23686017), using its coherences `unitr-`, `assoc`, `whiskl`, `whiskr`, `unitl`, `whisk3`, `unit3`, plus two rebracketings.

```
coh a4l (x(f)y(g)z(h)w(k)v) : comp f (comp g h k) -> comp f (comp g h) k
coh a4r (x(f)y(g)z(h)w(k)v) : comp (comp f g h) k -> comp f (comp g h) k

let rhot (x : *) (y : *) (f : x -> y) (e : Inv(f))
: id x -> comp f (rinv e)
= comp (linv (irunit e)) (runit e) (rinv (irunit e))

inv rhot-inv (x : *) (y : *) (f : x -> y) (e : Inv(f))
= { rhot e , runit e , runit e ,
    comp (a4l _ _ _ _) (whisk3 (runit e) (lunit (irunit e)) (rinv (irunit e)))
         (unit3 _ _) (runit (irunit e)) ,
    comp (a4r _ _ _ _) (whisk3 (linv (irunit e)) (runit (irunit e)) (runit e))
         (unit3 _ _) (lunit (irunit e)) ,
    can (_ { can (_ {}) , can (_ { ilunit (irunit e) }) , can (_ {}) , irunit (irunit e) }) ,
    can (_ { can (_ {}) , can (_ { irunit (irunit e) }) , can (_ {}) , ilunit (irunit e) }) }

let lri' (x : *) (y : *) (f : x -> y) (e : Inv(f))
: linv (e) -> rinv (e)
= comp (unitr- (linv e)) (whiskl (linv e) (rhot e)) (assoc _ _ _)
       (whiskr (lunit e) (rinv e)) (unitl (rinv e))

let lriU' (x : *) (y : *) (f : x -> y) (e : Inv(f)) : Inv (lri' e)
= can (lri' e { can (_ {}) , can (_ { rhot-inv e }) , can (_ {}) ,
                can (_ { ilunit e }) , can (_ {}) })

inv linv-inv' (x : *) (y : *) (f : x -> y) (e : Inv(f))
= { linv e , f , f , comp (whiskl f (lri' e)) (runit e) , lunit e ,
    can (_ { can (_ { lriU' e }) , irunit e }) , ilunit e }
```

`linv-inv'` is the paper's `linv-inv` with the corecursive hypothesis `IHright` replaced by the closed term `rhot-inv`, and corec replaced by inv. Its unit is d ∗ g → d ∗ h → id, through `lri'`; §2's V is the same cell up to bracketing.

## 6. What this changes for the project

- **E4's "Remaining" clause is closed** for ICaTT as the project would port it (no β/η).
- The project's evidence layer (S21: `inv`, `can`, no rec) loses nothing against ICaTT on this score. Theorem A is the exact statement that a rec rule would be redundant there, for the ICaTT rule shapes.
- `invertibility-markings.md` §1.4 conjectured rec admissible for L's judgment system. The ICaTT proof transfers in shape: (DES-inv) plays Lemma 1's role, and (OP-inv) plays Lemma 2's. What remains for L is Fact F for L's coherence side condition, which also has to cover its op-case/coherence-case split. That item is recorded as E4a (open-issues), owned by this thread. L has no rec rule, so nothing depends on it.
- β/η: not treated. With the paper's equations, rec's computation rules (e.g. linv(rec(…)) ≡ t_l[γ]) are not preserved by (−)*, so Theorem A says nothing about full ICaTT. Standard 5 excludes that system. This is recorded as out of scope, not as an open item.

## 7. Independent check

Independent review 2026-12-14 (fresh reviewer given the note, the paper text and the artefact, asked to break the proof). Verdict: no fatal error; Lemmas 1–3, the Corollary and Theorems A, B correct as stated after three repairs, all made above:
- R1: the proof needs full types to be CaTT types (Fact F and §4's side conditions). This is the paper's definition; now stated in Setting.
- R2: Lemma 3's induction was on term size, but (C) for linv(E) uses s with E : Inv(s), not a subterm. Now induction on derivations.
- R3: Fact F's proof is a sketch from standard results (strict soundness of CaTT, Steiner); the reviewer believes it true. Marked as a sketch.
Cosmetic points (Appendix C typo, Prop. 5.5 numbering, §5 parsing, Cert as a raw-syntax function, k ≥ 1, c_n notation, the "general condition" overclaim in §0) are fixed. Lemma 1's boundaries, can-applications and the §5 code were checked by hand cell by cell.
