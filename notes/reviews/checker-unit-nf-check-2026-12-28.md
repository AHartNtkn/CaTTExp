# Early review of commit 08249957d: `unit_nf` in the planar value computation

I reviewed the kernel change in slotcell.rs (`dev_tm`, the new identity clause and `fn unit_nf`) on branch claude/project-thread-e1ojwa, against the sheet. I also built the commit and ran the numbered vignettes: default passes, and under `KLIM_LEGACY` only 75 fails.

**Verdict: the sheet licenses it.** It is not a definitional equality. It doesn't need to move to the elaborator.

## Why it is licensed

**It computes a value, not an equality between terms.** `dev_tm` computes the *values* that the planar side condition compares. They are values in the free model on the chain of shapes. No term of the kernel is identified with another, and no judgment of the form t ≡ u is added. So rule 5's "no definitional equalities beyond CaTT's style" doesn't apply. The sheet itself specifies values in the free structure (§2, §5: "Values are planar trees for maps and cells of the Gray tensor of the shapes for cells", with ≡ and |c| given identity values).

**The free model has strict units.** The chain's free structure is the free strict ω-category on a loop-free unital Steiner complex. Its units are strict. `dev_tm` already uses this: a binary composite with an identity is the other factor. `unit_nf` applies the same law inside the instantiated ends. So if `unit_nf(x[σ]) = unit_nf(y[σ])`, then ⟦x[σ]⟧ = ⟦y[σ]⟧ in that model.

**A cell with equal ends is the identity there.** In a loop-free basis, a cell whose ends agree has top chain w ≥ 0 with ∂w = 0, so w = 0 (Steiner; also the (coh!) argument of PR 4253). So the value of coh[σ] is the identity on that end. This is the same argument `kernel-without-marks-rules.md` gives under "Is the reading sound?": spaces of cells in the free model are sets, so parallel cells with the same value are equal.

## Checking the guards

**The clause is restricted on purpose.** It fires only when some argument's value is an identity, and only for heads whose context has lower dimension than the type ("low"). Both restrictions only narrow when it fires. The argument above needs neither of them.

**"low" is not where the soundness comes from.** In the Gray tensor, a context of dimension 2 can have a 3-dimensional value: the interchanger, α ⊗ β. That is the case where the guard matters. With α's value an identity, id ⊗ β is degenerate in the strict Gray tensor, and the ends agree under `unit_nf`. So identity is again the right value. The soundness rests on "the ends agree in the free strict model", not on "low".

**The value is `id(unit_nf x)`, not `id(x[σ])`.** That is consistent, because every other value `dev_tm` computes is already unit-normal for binary composites. The clause returns before the `infer` check on `Coh(h, a2)`. That is fine, because `id` of a dev value is well typed.

## Optional notes (no change needed)

- **Missed cases.** Ends that differ only by associativity or by whiskering with identities, which `unit_nf` doesn't normalise, fall through to the old reading. That can only refuse something that holds.
- **A comment to add.** Say in the code that the clause is licensed by "ends equal in the free strict model ⇒ identity" (loop-free), and cite this argument. Then a later widening, such as normalising associativity, can be judged against the same statement.
