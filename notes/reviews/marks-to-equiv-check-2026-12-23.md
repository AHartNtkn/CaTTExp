# Check of `marks-to-equiv.md`: from marks to ≡

*2026-12-23, "Decide whether the kernel needs marks". Read as on main after PR 2626. By hand, argument level.*

**Verdict: the idea is right, and Theorems 1–3 hold after repairs K1–K4.** K2 is a gap in the proof of Theorem 1, and has a short repair. K3 narrows what Theorem 1 covers. K5 makes Theorem 3 cover more than it says. I found no plain statement that (M) proves and (P) does not, and I agree that (H) does not bear on the choice between marks and ≡.

## 1. Theorem 1

**K1. The list of keyed places is too short.** T is a function of the raw term only if every former of (P) that holds an element which (M) leaves out takes it from the table. I went through the formers of `kernel-without-marks-rules.md` §2. The note's list has the cell of ind, the premise of ⟨h⟩ or of a lift, and a marked parameter of an operation. Also needed:

| Former of (P) | Element that it holds | In (M) |
|---|---|---|
| (SLOT-coh) at a labelled variable x | Inv(x[σ]) | x[σ] `inv`, not recorded |
| a map into A\ᵐC, and into [⟦D¹⟧, E]^♮ | Inv(□_t) | t `mix` |
| (FIB-tr), (DESC), and every former that takes a fibration | Cocart(p), Cart(p), Dist(χ), DistPres(h), CC(θ) | the mark by the judgment |
| ind at an entry with a mark | the element at the end b₀ | b₀'s mark |
| rec at a model whose signature has a marked entry | the element for the model's component | the mark |
| an opaque definition with a marked variable | the element for its argument | the mark |
| evidence displayed inside a term, where a part of it is `!` | that part | `!` |

So "keyed" should read: *t fills a place where the former of (P) holds an element that the raw term of (M) does not show.* The table then has a variable e_s : Q(T s) for the mark Q of that place. A term with two marks has two variables. For the five fibration types this works, since they are properties and the argument only uses contractibility. But there is no type ≡ on them, so in Theorem 3 "moved along the path p_θ" is, at such an entry, the clause of (ind) for entries with a fibration structure.

**K2. The order of the variables.** The note orders S with subterms first, and says in step 4 that step 3 gives an element of Inv(T s) over the earlier variables. That does not follow. The derivation of `s inv` may use a destructor of a term that is not a subterm of s. Example: conj along an `inv` cylinder c from s₀ to s, where c contains t⁻ˡ. If s is a proper subterm of t, then e_t comes after e_s, and the element for s mentions e_t.
*Repair.* Order by derivations. For s ∈ S let h(s) be the least height of a derivation of "s has the mark", with the formation of its type and context counted as premises. Add to D such a derivation d_s for each s, and to S the terms keyed in them. If s′ is keyed in d_s, then the mark of s′ is a premise inside d_s, so h(s′) < h(s). So the process stops. The keyed terms of s and of its type are among those of d_s. Order S by h. Then Inv(T s) is a type over the earlier variables, and step 3 applied to d_s gives an element over the earlier variables. Both uses are covered. The added terms have to satisfy the hypothesis of the theorem as well, so it should be asked of D together with the d_s.

**K3. The type of a coherence is a body.** The standing assumption excludes destructors in the type of a coherence. With (SLOT-coh) this is not enough. The type A over Π may contain an earlier labelled instance, which in (P) holds an element for a term over Π. The pentagon is a case: the slot action on the associator α needs an element of Inv(α). After σ the table gives e_{α[σ]}, and (P)'s type has the element for α, substituted. These differ. So Π should count as a bound context, and such derivations fall under Theorem 2.
*They satisfy its hypothesis when the labelled places in A are filled by variables or by coherences.* At a variable x, the instance takes e_{x[σ]} for the label. At a coherence put ev(κ) := the element with the witness `coh`, for every coherence κ in the coherence case. It is stable under substitution (`kernel-without-marks-revised-check-2026-12-23.md` §1). This choice is also free in Theorem 1: at such κ use the element itself and no variable. So the pentagon and the other coherences of a monoidal structure are covered. A labelled place filled by a composite is not, in general.

*Step 3 otherwise.* I checked that no type can contain an element other than one from the table: |c| in a type comes from an ind-term, whose c is from the table. The lifts and comparison cells are arrows, and their `inv` is only used as an argument. Correct.

## 2. Theorem 2

Correct, with "keyed" as in K1.

## 3. Theorem 3

The hypothesis can be misread. It should say: *no body contains an output of a binding rule whose type has a keyed term that depends on the bound part of that body, and no body contains a binding former whose own body has one.*

**K4. Outputs come in telescopes.** The type of a later leg mentions the earlier legs, at other instances θ′. The rule gives N₀ over the unmoved legs, and T needs it over the moved ones. At refl the moved earlier leg is ≡ to the unmoved one by comp, and is not the same term. So the base of the move of N₀ needs a further move along these cells. There are finitely many entries, and each step is one (ind) at a variable w with N₀′ ≡ w. The result is again one fixed term, so it is still a function of the raw term. This should be said.

*Rules about outputs.* Correct with K4: the general path replaces p_θ, and at refl everything reduces to comp. It is right that T(β) is an arrow with an element of Inv, and not a comparison cell by name. No rule of (P) asks for a cell by its witness, so nothing more is needed.

**K5. Outputs at the generic instance can be allowed.** As stated, the theorem excludes a body that contains a leg at the bound variables themselves, over a diagram with a dependent keyed term. This is the shape of η, of (LIFT), and of every cone obtained by composing a map with the legs. So for such diagrams the theorem gives β but not uniqueness, and it is weaker than "one layer" suggests.
*Extension [argued].* Define T(N) := N₀, with no transport, when ev(s)[T θ] and the table's element for s[θ] are the same raw term for every s concerned. This is decidable, so T stays a function of the raw term, and it holds at the generic instance. A body B with such legs is a uniform expression in ε and in the legs, B̂(ε, N₀(ε)). At an instance θ′ one needs B̂ at the moved legs T(N[θ′]), and the rule gives it at N₀[T θ′]. The two are joined over the path p_θ′ by (ind), with comp at refl, as in K4. No second transport occurs, because N₀ had none. So the case is covered if every binding output in a body is at an instance where the reasons agree literally. What is left for (H) is a body that contains an output at an instance where they disagree, and formers whose inner body has a conflict.

## 4. What this says about the design

- A plain theorem of (M) could be lost only if every derivation of it has a conflict of reasons inside a nested binder. In the models the comparison cells exist.
- (H) is a question about t⁻ˡ depending on t alone. Displayed evidence in the present kernel meets it in the same form. So it is not a reason to keep marks, and **the change of the spec does not have to wait for it.**

| Item | Owner |
|---|---|
| Applying K1–K5 to `marks-to-equiv.md` | "Verify the repaired inner interchange proof" |
| (H) | the same thread, as before |
