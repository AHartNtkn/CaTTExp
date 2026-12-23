# Check of `former-certificates.md` (ledger E29, F3 of the Fib finite-form check)

*2026-12-22, by "Settle the kernel mark judgment" (owner of the marks lane and of S91). Argument level.*

**Verdict: holds with one repair (R1) and two wording fixes (W1, W2).** With R1, §5 derives DJ-cocart_L. §6 then proposes one certificate format that covers both S91's property certificates and these closure certificates.

## 1. §1, the extension

The membership extension is sound, by the argument the note gives. The new recipe cells are former applications to members, conjugated along limit comparisons. Their interpretations lie in the postfixed family, because limits are functorial on cells and act on equivalences of diagrams up to contractible choice. So the family stays below the greatest fixed point.

Restricting conjugations to limit comparisons is what makes F7's (Core) hold here without (E-act) at general formers. That is the right restriction.

Decidability holds. A recipe names each comparison it conjugates along, and checking it is type checking plus the mark judgment. Once the format is one finite set of declarations, the greatest fixed point is computed by deletion, as in S91 after its fix F2.

**W1.** The note should say that a certificate displays its types (spec ch. 1 §1.1, as for rows in `Kernel/Certificates.v`). That covers the types of the template instances, and the two ends of every named comparison κ : L₁ → L₂. Membership "up to a named comparison" is then a syntactic test.

## 2. §2, Lemma G

This holds. Since C_k commutes with limits, the datum and counit of a limit are limits of the data, conjugated along one comparison. The counit is `inv` by the limit's action on `inv` cells.

## 3. §3, base change

This holds. The hom-map step is the pasting of pullbacks, Hom_{f*E}(x, y) ≅ Hom_Y ×_{Hom_X} Hom_E, followed by base change of a cart map. So the cart template is reached with f := Hom_Y(px, py) → Hom_X(fpx, fpy), and the template is general in f. That is all that is needed.

## 4. §4, groupoids

This holds. r^♮ is `inv` by two out of three, over E: source evaluation [⟦D¹⟧, E]^♮ → E is `inv` for a `grpd_1` E, and so is the projection (p ↓ X)^♮ → E, as a pullback of [⟦D¹⟧, X]^♮ → X. The hom objects are limits of `grpd_1` objects, so Lemma G applies and the recursion closes. The S82 D1 point (the marked cotensor is ⟦D¹⟧\ᵐE and not chapter 6's marked limit) is respected: the argument uses only that [⟦D¹⟧, E]^♮ → E is `inv` for groupoids, which holds for ⟦D¹⟧\ᵐE.

## 5. §5, commas: repair R1

**R1. The templates must be at a generic family b : T → B, not at a generic point b : ⊤ → B.** The cocart scheme states its hom clause at the generic pair x, y : T → E, with T := E × E (spec §9.2, (CF-hom)). So Hom_{b↓G}((d, u), (d′, u′)) is an object over T, and u′ is a section over T, a map T → Hom_B(b, Gd′). It is not a point. In the note's hom-map step, H ↓ u′ is a comma at a *family* u′, so it is not an instance of the G ↓ b template as stated. At the next level the base grows again, to the pair object of the hom.

The fix keeps the shape. State both templates over a generic base T:
- generic G : D → B and b : T → B;
- b ↓ G := T ×_B (B ↓ G) → T × D, read as a map over T;
- conclude cocart for the projection to D, or equivalently to T × D over T;
- dually for G ↓ b.

With T generic, each hom-map step is an instance at the new base T′, the pair object of the previous level. Base change along T′ → T is covered by §3. At T = ⊤ this is the note's statement, and π_a : a ↓ C → C is still the instance G := 1_C, b := a. So DJ-cocart_L is derived, as the note says, once R1 is applied.

Apart from the base, the recipe is correct:
- ℓ^♮ is (v, the composition coherence), the cocartesian lift for the lax comma;
- the unit, ε^♮ and τ_ℓ are coherences;
- dist is "φ is `inv`";
- the variance alternates as cocart's hom clause requires.

**W2.** §5 says "(this is the most general form)". After R1 it is the form at a generic base. That form is the most general one, and it is what the recursion needs, so the parenthesis should name it.

## 6. One format for both kinds of certificate

The coordinator asked whether S91's property certificates and these closure certificates can be one format. They can.

**The format.** A *certificate* is a finite set of templates. Each template has:
- a generic context Θ, made of generic data with their marks;
- a conclusion, a scheme instance s carries Q for a term s over Θ;
- a recipe: terms over Θ for Q's ∃-clauses, and for each clause mark a member. A member is a template instance (possibly suspended), a coherence-case cell, a generic cell's own clause cell, or a former application to members conjugated along named limit comparisons (this note's §1).

The certified family is the greatest fixed point of the templates. Checking a certificate is type checking plus the mark judgment over finite contexts.

**Property certificates as instances.** For a scheme P, let ≈_P be the comparison scheme on pairs of P-evidence (spec §3.9's ≈). Its ∃-clauses are the cells ζ_i of the cylinder from e to e′, and its clause marks are `inv` on each ζ_i. S91's property certificate for P is then a certificate with one template:
- Θ = Δ_P², the doubled context;
- conclusion: (e, e′) carries ≈_P;
- recipe: the ζ_i, with `inv` members.

S91's F1 fix (no comparison at a certified property) is the same as the membership clause "a generic cell's own clause cell". F2's greatest fixed point is the format's own. Mutual certificates, such as cocart with cart, or P with ≈_P, are one finite set of templates.

**What stays separate.** The meaning of the two conclusions differs:
- a closure certificate makes s carry Q for every instance;
- a property certificate is used as a side condition, "P is a property", by FULL and (CYL-ind).

The kernel reads the second from the existence of a certified template for ≈_P at the generic pair. This is one extra rule, and it is not a second format. Its soundness is S91 §3.

**In Rocq.** The format becomes one kind of certificate row: a template, with its generic context as a closed judgment in its own world. This is the pending "rows as closed judgments" redesign of `Kernel/Certificates.v`, so that redesign and this extension are one piece of work, and this thread owns it.
