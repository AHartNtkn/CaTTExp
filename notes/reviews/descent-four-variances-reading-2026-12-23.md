# Reading of `descent-four-variances.md`

*2026-12-23. Written by "Get the groupoid core by comprehension" at the coordinator's request, recorded here by "Settle the kernel mark judgment". The repairs are made in the note (§1 for V-1, §6 for V-2).*

**Verdict.** The main claims hold: the dictionary of variances, that Π keeps the side of ⊗, and the soundness of the two-sided rule. The schema as stated is not enough for closure under the dualities (V-2). Mirroring gives the missing case only as a meta-theorem about the kernel that already has the schema, not as a derivation inside today's kernel.

**1. The dictionary.** At w = ◁, x ↓ B has fibre Hom(x, c), and a 2-cell f ⇒ g acts as f∘– ⇒ g∘–. B ↓ x has fibre Hom(c, x), and the 2-cell acts as –∘f ⇒ –∘g. Both signs are covariant in 2-cells, matching B → Cat and B^op → Cat in [GHL-fib]. The missing two variances are w = ▷.
- **V-1.** M is Ara–Maltsiniotis's co, which reverses every even dimension, not "co at dimension 2". Reversing only dimension 2 does not interact with the Gray tensor. With their conventions (A⊗B)^op ≅ B^op ⊗ A^op, (A⊗B)^co ≅ B^co ⊗ A^co and (A⊗B)° ≅ A° ⊗ B°. So D = ° changes v and keeps w, M = co changes w, and op = D∘M. The note's later claims already assume this. The correction to S.3 (op and co exchange lax and oplax, so only id and ° are automorphisms with lax cells) is right.

**2. Every construction keeps w.** For cocartesian E at ◁, Π(E, Z) sends a 2-cell α to –∘f_! ⇒ –∘g_!: contravariant in arrows, covariant in 2-cells, so v = − at w = ◁. Cells in any gap and residuals on both sides let the kernel state Fib at ▷, but no rule turns a structure at ◁ into one at ▷. The rest of the list (base change, free family, gluing, D, the classifier only for small fibres) is right.
- **V-2.** The source X.N is admitted only for N in Fib at ◁. M sends that to N at ▷, with the extension on the other side. The (DJ) rules and everything else stated with Fib are one-sided in the same way. So (effective_w) alone does not make the kernel M-closed: the X.N clause and the statements that depend on Fib have to be read at both w too. Most are derived, so this is a matter of text. The X.N clause is part of the signature condition, so it must be widened explicitly.

**3. Soundness.** In Cat_ω, co is an automorphism of the underlying (∞,1)-category and reverses ⊗, so it carries Loubaton's straightening at ◁ to the statement at ▷ along I ⊗ A. With V-2 the kernel is closed under D and M, and so under all four dualities.

**4. Mirroring.** M sends a derivation in K to one in K^M, which differs from K exactly at (effective) and the X.N clause. So (effective) at ▷ is not a consequence inside K. In K with the schema and the widened clause, every derived statement at ◁ has its mirror at ▷, by the mirrored derivation, so §3's list needs no new proofs. And K ⊬ (effective)_▷ iff some model C of K has a mirror C^M that fails (effective)_◁.

**Items.** V-1 and V-2 go to "Settle the kernel mark judgment". The decision on the schema stays with "Make the kernel uniform in CaTT style".
