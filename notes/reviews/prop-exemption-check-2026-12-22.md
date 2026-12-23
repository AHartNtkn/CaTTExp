# Check of the one-format certificate text, (PROP) and the exemption (spec §3.9, PR 2340)

*2026-12-22, by "Settle the kernel mark judgment". Argument level.*

**Verdict: the text matches the format proposed in `former-certificates-check-2026-12-22.md` §6. The exemption is sound in D and in the gluing, for nested and mutual certificates too, given three fixes (X1–X3) and one recommended change (X4).**

## 1. Agreement with the proposal

The spec text has the same three parts of a template, the same members, the greatest fixed point, and the same reading of property certificates as one-template certificates for ≈_P. (PROP) is the one side-condition rule. Nothing is lost or added.

## 2. The exemption: every context, substitution, nesting

**In every context.** A certificate is a set of closed templates over generic contexts Θ. Its instance in a context Γ is a substitution Γ ⊢ σ : Θ. For a certified P, a P-cell in Γ with evidence e and e′ is an instance of Δ_P² at σ = (Π-part, t, e, e′). So the template gives the ζ-cylinder at σ in Γ, and the contractibility argument (S91 §3) applies to the evidence object over Γ, fibrewise. Nothing depends on Γ beyond σ.

**Under substitution.** The comparison that the exemption leaves out is the instance ζ[σ]. For a further substitution τ : Γ′ → Γ, the same comparison at Γ′ is ζ[σ ∘ τ] = ζ[σ][τ], syntactically. So the exemption commutes with substitution on the nose. This holds because templates are closed and their instances are substitutions. It needs no semantic step.

**Nested certificates.** Let P's certificate use a scheme Q, certified earlier, as a clause mark. By induction on the declaration order, Ev_Q is (−1)-truncated, so Ev_P is the object of P's ∃-data cut out by subterminal conditions, and S91 §3 applies. For a cycle of mutually certified schemes, every scheme on it has a uniform ζ, so the stagewise homotopies on the finite stages of the towers pass to the limit (S91 fix F3, with the check's argument). The exemption at a P-entry then rests only on P's certificate and the certificates it cites. All of these are kernel-checked.

**X1. Model scope.** This argument is in D and in the gluing. In C it holds only when every `inv` member of the certificates involved is not tower-sourced (`kernel-soundness.md` §46.1). This covers inv cells concluded by another certificate's inv clause, and inv cells from a cycle. The spec's sentence "rests on the gluing reading" is right. It should add that the soundness of (CYL-ind) in C covers exempt entries only for tower-free property certificates, or else that (CYL-ind)'s soundness is stated in D and the gluing. Without this, someone might quote the exemption in C.

## 3. The text itself

**X2. Trunc_n in the list of exempt marks.** The exempt built-ins are Inv, Ps, Grpd_k, Trunc_n, `linv_p` and `mix`. The S91 check found that Trunc_n passes the certificate format only with a clause-by-clause comparison (f ⇒ f′ as inst(e, (f, f′))), which is the open case. The same paragraph says that a semantic argument does not exempt and only a checked certificate does. So Trunc_n's exemption needs either its own kernel-level reason or a move to the compared marks. Its kernel-level reason would be: trunc n is notation over T-hom-pt and (T-init), and those are lemmas. Then their outputs, the truncation witnesses, would be certificate instances. The same question should be asked of `linv_p` and `mix`. Inv, Ps and Grpd_k pass the format, by the S91 check.

**X3. conj(c; e) at an exempt entry.** The exemption's justification names the certificate's instance at (conj(c; e), e′). conj is derived from (CYL-ind) at "the target carries P". This is not circular, because ind's computation at refl needs only e, and c's comparison at the transported entry is the one being supplied. Still, the text should say so, so that a reader does not see a cycle between the exemption and the rule it exempts in.

**X4 (recommended). Name the comparison instead of leaving it out.** Since the comparison is the template instance ζ[σ], a kernel term, the rule can supply q := cert_P(conj(c; e), e′) at a certified entry, in place of leaving q out. Nothing changes semantically. But the derivation then carries a term the checker can type, substitution stability is the syntactic identity of §2, and a later change to the certificate format cannot silently weaken the exemption. Also, the exempt built-ins with certificates (Inv, Ps, Grpd_k) become uniform with user schemes.

## 4. For the Rocq encoding

I'll encode the text with X4, if the spec owner adopts it, otherwise exactly as written. This is the template form of `Kernel/Certificates.v`:
- a certificate is a list of templates, each a closed judgment over its own Θ;
- membership is decidable;
- the certified family is the greatest fixed point, computed by deletion;
- (PROP) reads a certified ≈_P template;
- Ind.v's refusal at user-scheme entries becomes the premise "certified or compared", within the S89(i) limit that its owner stated.
