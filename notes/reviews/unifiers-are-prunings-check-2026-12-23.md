# Check of the answer "Unifiers of coherence words are prunings"

*2026-12-23, thread "Verify the repaired inner interchange proof". Ledger S66. Object: `unifiers-of-coherence-words-are-prunings-resolution.md` (commit 7b647dd6), beside its prompt. The proof was read line by line, by hand. The statement was tested by `scripts/unifiers/pruning_check.py`.*

## 1. Verdict

**The proof is correct, and Q1 holds as asked, in every dimension.** So Q2, Q2′ and Q3 hold too. I found no gap. §3 has four places where the text is short and what fills them. No unifiable pair in the test violates any of the claims.

The proof also shows more than was asked: [w] = [w′] is automatic for full words of the same dimension (§8), and the unifier τ of Q2′ can be π itself.

## 2. The proof, section by section

| Section | Result |
|---|---|
| §2, typing | Correct. The equations are closed under corresponding faces because every face of an argument is itself displayed, so a decomposition that equates two arguments also equates their faces. Typing then follows by induction on dimension. This does not use that the target is pasting |
| §3, the tree | Correct. At a cut k ≥ 1 the two arguments share a face of dimension k ≥ 1, so they have one tree. At cut 0 a positive face keeps both trees. A face-closed full word has each segment at exactly one leaf |
| §3, projection | Correct, mixed heights included. At cut 0 the padding makes the projection of the shorter child a word of the right dimension, and one face removes one padding identity |
| §4, live segments are aligned | Correct; see below |
| §5, separate equations | Correct; see below |
| §6, most general on each segment | Correct; see below |
| §7, the target | Correct. In dimension 2, an aligned segment keeps its arrows, since objects of Hᵢ never collapse. That is the case "both faces outside C" of (b) |
| §8 | Correct |

**§4.** This was the first place to press.
- *Proper prefixes.* If Lᵢ is a proper prefix of Rᵢ, the 1-sources are matched at Lᵢ. There one side is the first arrow f of segment i, and the other is a composite that contains f. No finite solution exists. The two 1-sources have the same leaf f because the projections are full, so both start at the first object of Hᵢ.
- *Partners.* Take an occurrence of a variable of i whose image contains a positive variable, and the stopped pair that covers it. The two images are equal, so the other term has a variable y whose image contains a positive variable. y is not an object, because objects go to objects. So y lies in a live segment j. One side of the pair is a variable, hence a leaf, so Lᵢ and Rⱼ are comparable.
- *No crossing.* Let m be the least live index. If Lₘ and Rₘ were not comparable, Lₘ would meet Rⱼ and Rₘ would meet Lᵢ, with i, j > m. A path in both Lₘ and Rⱼ lies left of every path in Lᵢ and right of every path in Rₘ. But Lᵢ and Rₘ share a path, which is a contradiction. So Lₘ and Rₘ are comparable, hence equal. As the addresses on one side form an antichain, m has no other partner. The rest follows by repeating.

**§5.** At a common address the aligned leaves below, and those to the left, are the same on both sides. The non-blank leaves to the left of a subterm with source aₚ are exactly 1, …, p, also when the subterm has no leaf. So corresponding objects have the same colour. A stopped equation at a leaf in an unaligned segment involves variables of one colour only. One at an aligned leaf i has a term over i alone on the other side: its tree is that single leaf, so it has no cut at 0 and no 1-identity. So the equations fall into independent groups, and elimination keeps them so.

**§6.** Projection drops displays at a cut-0 fork, so an mgu of the projected pair could be too general. It is not. If θ unifies the projected globes, equality of the projected children gives equality of all their projected faces, because θ is well typed (§2) and projection commutes with faces. The dropped displays of the chosen child are such faces, or objects, which are settled by colours. The displays of the other child contain no variable of segment i. So θ, suspended, solves the original system, and it factors through π. This is where §2 has to be proved for whole globes and not only for roots, as the answer does.

## 3. Points where the text is short

- **U1.** The answer assumes w and w′ have the same dimension; the prompt says "of any dimension". A unifier forces it. Equal heads have equal dimensions. A variable is a full word only over the point, and there the occurs check excludes every other word.
- **U2.** In §4, "the least live index must match itself" rests on the crossing argument written out above.
- **U3.** In §7, the induction is applied to the projected globes, whose words are full only after closing under faces. This is why §2 states the theorem in that form.
- **U4.** *Scope.* The proof is for the binary composites and identities of the prompt. It uses three facts about a head: its arguments' faces are displayed, a cut at 0 concatenates intervals, and a positive cut keeps the tree. If the surface words have other heads, for example unbiased composites or arbitrary coherences with a pasting context, it does not apply as written. The user of the result should check this.

## 4. The computer test

`scripts/unifiers/pruning_check.py` builds all words up to a given number of heads, with every comp^{d,e}_k and all identities, in dimensions up to 4. It unifies raw terms with all displayed faces, from the root equation only. For each unifiable pair it checks:
- (a), (b) and (c);
- that the kept variables are the first of their classes, and that the target, in the order of P, passes a separate recogniser of pasting contexts;
- that every image is well typed;
- that [π(x)] = [p_C(x)], with Steiner tables.

| Contexts | Words up to | Unifiable pairs | Failures |
|---|---|---|---|
| 31 runs, dim P from 1 to 4 (chains, vertical and horizontal pairs of disks, disks with whiskers, 3-disks beside 2-cells) | 6 to 8 heads | over 87,000 | none |

- 29 of the runs are exhaustive for their size. Two contexts at 8 heads were sampled, with 3 million pairs each.
- Horizontal composites, whiskerings of mixed height and units in every slot are included. These are the cases that the earlier search left out.
- In thousands of pairs C has cells of several dimensions, so whole regions collapse.
- *Control.* On words that are not full, the same program reports failures of (a), (b) and (c), as it should. So the test can fail.
- The answer's own example, (α ∗₀ E_b) ∗₀ β against (E_a ∗₀ α) ∗₀ β, gives what it says.

The test does not check the intermediate claims of §§4–6 one by one.

## 5. What is left

| Item | Owner |
|---|---|
| Bring the result into the notes, with U4 checked against the surface's heads, and move the prompt and answer | "Check kernel derivations and research answers" |
