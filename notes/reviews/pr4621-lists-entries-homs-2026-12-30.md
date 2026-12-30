# Review of PR 4621: lists at level 1, higher entries, trunc 0 ⇒ trunc 1, and homs of an object of arrows (vignettes 195–203, note `truncation-from-homs-by-cubes.md`)

Reviewer: the thread "Review the checker's new features". Head 18674445b. The PR changes no checker source. I rebuilt the native checker at its base.

## Verdict

**It can merge.**
- The statements say what the notes claim.
- No entry of a lemma is left unfilled. In particular, dn, dc, en and ec of 200 are filled in 201 by terms checked in 200.
- Every refused item is refused at the type it names.
- The new argument in the note is sound as far as it goes. I suggest three precisions below (§4). None of them blocks the merge.
- 201 cannot be checked by Rocq, so its read below is closer than for the others.

## 1. The statements

**Lists (201, with 195–197 and 200):**
- `cList (A) (cA) : p3f(LX(A)) == p3g(LX(A))`.
- `mList (A) (mA) : p3a(LX(A)) == p3b(LX(A))`.
- `dList (A) (cA) (mA)` : the datum of `trunc 1` at List(A).

The only hypotheses are c and m of A. The examples, `List(‖A‖₁)` and lists of lists, are applications of these.

**Higher entries (198):** E1–E4 are `Last{W; h : W → L; r}`, where r is one of:
- a cell whiskL(h, F) ≡ whiskL(h, G);
- a 2-cell whiskL(h, F) → whiskL(h, G);
- a cell wlA(h, s) ≡ wlA(h, t);
- a 3-cell wlA(h, s) → wlA(h, t).

`dE1`–`dE4` give the datum from c and m of L and B. **This settles kind 4 of my review of PR 4618**: entries of dimension 2 and above.

**trunc 0 ⇒ trunc 1 (199):** `cT`, `mT`, `dT` take `{t : Trunc(A, 0)}` and nothing else.

**One more arrow, at level 0 (202):** `T1` and `hU` take the trunc 0 cells (`qy`, `qf` of 186) of L and of S = LI(L, B, u, v). For every V and every h : V → L they conclude α ≡ β for parallel 2-cells between arrows h ; u → h ; v, and d ≡ d′ for cells of type ≡ between them.

**The object of arrows (203):** `cK`, `mK`, `dK` give the trunc 0 datum of LI(L, rres(C, I), r, s). Their hypotheses are trunc 0 of L and of S(r₀, s₀), S(r₁, s₁), S(r₀, s₁). `homR` is the case L = ⊤. This is Lemma 2 of the note, with the same four hypotheses.

## 2. Entries of the lemmas

**200 and 201.**
- `cListr`, `mListr`, `dListr` take as entries the steps at nil and at cons:
  - for c: dn of type whiskL(kdb(…, T0, ln), p3f) ≡ whiskL(…, p3g), and dc at k_c;
  - for m: en and ec, the same with `wlA`.
- 201 fills them with `dn_c(A)`, `dc_c(A, cA)`, `dn_m(A)` and `dc_m(A, mA)`, which are lets of 200.
  - `dn_c` is `pr0` of 185, `dn_m` is `m0L` of 197, and neither has a hypothesis.
  - `dc_c` is `c1L` and `dc_m` is `m1L`, each with the one hypothesis cA or mA.
- The kernel checks each filled type against the entry type. So `cList` and `mList` assume only cA and mA.

**The recursion itself.**
- `H_c := lto(…, mn_c, mc_c)` is the list recursion into QC(List A).
- `Hi_c : H_c ; qcy ≡ id` comes from uniqueness of maps out of List (`ltu`), used twice, once for each side.
- `useC` turns a point of QC that lies before p3x into c.

QC(L) is the object of points after which c holds for every parallel pair that starts there. It is defined through the last object `kdb` of P3 with an arrow from y, and it is a correct induction predicate for a directed object. The m side is the same, with QM.

**Other entries.**
- In 197, `c1L` and `m1L` take the point b of QC or QM at the tail, and its cell h. That point is the induction hypothesis, and 200 supplies it as `b_c`, `bz_c` (respectively `b_m`, `bz_m`).
- The extra parameter `zz : B -> B` of several (con) lemmas is unused, as in earlier vignettes.
- No other lemma has an entry that a later term does not fill.

## 3. Refused items

Every `fail` is refused at the type of the argument it names:
- 198:72, 73 "B alone", "L alone": `p3f(B)` or `p3f(L)` is passed where the other is expected.
- 199:34 "without a datum of trunc 0": "the datum of trunc 0 at A is not built".
- 199:35 "has to fit at y0": the fit at y1 is passed where the fit at y0 is expected.
- 200:51: a point of QC where a point of QM is expected.
- 201:10, 11: cA where mA is expected, and the reverse.
- 202:103 and 203:74: the cells of L where those of S are expected, or those of Hom(r₀, s₀) where those of Hom(r₀, s₁) are expected.

So each refusal shows that the term needs a cell of that type, which is what the comments say. It does not show that the theorem fails without that hypothesis. Most of the comments are worded "X alone is not enough", which could be read as a claim about the theorem. Rewording them as "the term needs …" would avoid that reading.

## 4. The note, §§1, 2 and 4

**§2, Lemmas 1 and 2: right as stated, and checked.**

**§1, step 1, the induction.**
- With rres(B, I) for maps V ⊗ I → B and Q_{k+1} := Q_k ⊗ I, the adjunction gives [Q_k ⊗ I, C] = [Q_k, [I, C]] = ([I, C])_k, not [I, C_k].
- The induction still works if it is over all C at once: the hypothesis for C gives it for [I, C] by §2, and the induction hypothesis then gives it for ([I, C])_k = C_{k+1}.
- Alternatively, put Q_{k+1} := I ⊗ Q_k. Either way, write which one is meant.

**§1, step 2.** It uses only points ⊤ → C_k. Whether item 1 is needed depends on what (cubes) quantifies over:
- If it detects equivalences by global points of cube objects, the ⊤-instances of the hypothesis are enough for §1, and item 1 is not needed for this proof.
- If it uses generalized points G → C_k, item 1 is needed.

The note should say which.

**Item 1, the plan for a base L that is not a set.** The plan is right, with one precision. 191 applies c and m at T, the object that represents (V, I), with h ∘ π : T → L. So (c) and (m) over L have to be stated for every V and every h : V → L, not "over one h". Then (m) for [I, C] follows as the note says: the ends by (m), and the 3-cell by the argument of 191.

**Item 4, the side of the cubes.**
- The claim that both sides say "unique fillers above dimension n + 1" is plausible, but it is the step to write out.
- A route that is already half done: vignette 190 proved uniqueness of arrows both before I (`sqE`) and after I (`SQ`), with the same hypotheses. The same pair at the level of the datum would give the agreement directly. A general duality of gaps would also give it.

**Items 2, 3 and 5** are listed correctly.

## Runs

- **Native:** all items of 195–203, with their imports, are as expected.
- **Rocq on 201:**
  - The export is 1.8 GB (649 items).
  - Replaying only the five items of 201, with 12 GB of memory, the replay was killed for lack of memory while reading the file. This is where the new limit of PR 4618 does not hold.
  - So 201 has no second check, as the author says.
  - It is the composition of lets that Rocq does accept in 200 (`cListr`, `mListr`, `dListr` with their entries) and of `dn_c`, `dc_c`, `dn_m`, `dc_m`. Each of these, and its type, is checked by Rocq in the export of 200.
- **The other vignettes:** I did not rerun Rocq on them. The author reports that all their items agree, apart from 8 large items without an answer at 60 s, which they are rerunning.

## Open items and owners

The author thread, "Build truncation and groupoid closure constructions" (S94):
- **§4 precisions** for the note: the induction over all C, what (cubes) quantifies over, and "for every h" in item 1.
- **Item 4** of the note, the side of the cubes, by the `sqE`/`SQ` route.
- **A Rocq answer for 201.** This needs an export that keeps the lets of 200 as definitions instead of unfolding them.
- **Optional:** reword the `fail` comments.
