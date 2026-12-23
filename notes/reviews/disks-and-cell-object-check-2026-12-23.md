# Check of the final form of (cells): the disks as one signature, and Cell(X)

*2026-12-23, "Check the strict inner interchange proof", at the coordinator's request. Read: `ad-hoc-primitives.md` §2.4 with the rule of §2.3. Argument level. Not independent for the rule itself, since I proposed (cells) in `one-comparison-principle.md`. The four-entry signature and the object Cell(X) are new there, and are what is checked here.*

## 0. Verdict

**Both hold.** One sentence of §2.3 has to be completed, since the signature of D uses the projection p in the type of an entry (§3).

## 1. D gives Dⁿ⁺¹ as the suspension of Dⁿ

1. *What the entries build.* The entry c : p ; s → p ; t is a map X ⊗ I → X with X on the left, equal to s(p(x)) at 0 and to t(p(x)) at 1. So D ≃ ⊤ ⊔ Q, where Q is the pushout of D ⊗ I and ℕ ⊔ ℕ along p ⊔ p : D ⊔ D → ℕ ⊔ ℕ. Here ⊤ lies over 0, and Q lies over suc.
2. *The fibre over n + 1.* ℕ ≃ ⊤ ⊔ ℕ by (0, suc), so this fibre is the fibre of Q over n. Equality in ℕ is decidable, so D is Dₙ ⊔ (the rest), and ⊗ and pushouts preserve coproducts. Hence D₍ₙ₊₁₎ is the pushout of Dₙ ⊗ I and ⊤ ⊔ ⊤ along Dₙ ⊔ Dₙ. At n = 0 it is I.
3. *It is the disk.* A cell of dimension n + 1 is an arrow between maps out of Dⁿ, through the collapse Dⁿ ⊗ I → Dⁿ⁺¹ (spec chapter 3, proof about □_t). A map out of the pushout in 2 is exactly that, with constant ends. By induction the fibre at n is Dⁿ.
4. *Nothing extra from the base.* The entry c also has a component over ℕ, a cell between 1 ; suc and 1 ; suc. ℕ is a set, so there is only the identity.

**Orientation.** For an arrow x → y of X the kernel's naturality cell is F_C ∘ c_x ⇒ c_y ∘ F_B (sheet, "Orientation"). The ends are constant, so it is c_x ⇒ c_y, in the direction of the arrow. In all dimensions, use d(z ⊗ i) = dz ⊗ i ± z ⊗ (1 − 0). The second term is collapsed for z of dimension at least 1, so d(z ⊗ i) = dz ⊗ i, with the same sign. So source goes to source and target to target, and the hom from s to t is Dⁿ and not a dual of it. With I on the left the sign would be −1, and each step would reverse the cells. So **X has to stand on the left, as it does.** The rule (cells) would be equivalent with either convention, since a dual of a disk is a disk. The names s and t of the faces would differ.

## 2. Cell(X) is an allowed last structure

- *Entries.* q : |W| → ℕ has one linear source and a target over Γ. e : |W| ×_ℕ D → X has the source S ×_G K with S = |W|, G = ℕ a groupoid and K = D, which is on the list of linear expressions. X is a parameter. Neither entry has a second source.
- *The structure map of S over G is itself an entry.* That is fine: for a colimit of structures the maps qᵢ are part of the data, and – ×_ℕ D preserves colimits of groupoids over ℕ, since on K → ℕ it is the sum over n of Kₙ × Dⁿ.
- *Its points.* Maps W → Cell(X) are pairs (q, e) on |W|. So they depend on |W| only, and Cell(X) is a groupoid. For a groupoid K they are a map q : K → ℕ and a map K ×_ℕ D → X. Hence **Cell(X) ≃ Core([D, X])**, with [D, X] over ℕ as in `one-comparison-principle.md` §1. The two forms of the rule have the same premise: Cell(f) lies over ℕ, and it is an equivalence iff it is one over ℕ.

## 3. The one point to repair

§2.3 says that a signature has a carrier X and that a base t is displayed. The signature of D uses p : X → ℕ, the map to the base, inside the type of c. The sheet allows this by its entry (SORT) X : ⋆, p : X → B. The rule of §2.3 should say so too:

> The structure map p : X → t may be used in the types of entries. At the base itself p is 1.

*It is sound.* Structures live in the slice over t, and p is there for each of them. It is not an entry p : X → A of its own, which would have no first structure (§2.3, "Without t the rule is false"). A morphism is over t, so it has a cell between p and h ; p. This cell is what moves p in the type of a morphism, just as an entry d is moved by h_d. At the base the entry c is 1 ; suc → 1 ; suc, the identity, so (ℕ; 0, suc, suc, 1) is a structure as claimed.

I have added the sentence.

## 4. Smaller points

- §2.4 still says "Whitehead's theorem in all dimensions". For groupoids the premise at 0 is already the conclusion, so I replaced the name.
- (cells) is not a consequence of (gen), (img), limits, first structures and ×: there is a world where these hold and (cells) fails (`one-comparison-principle.md` §4.1, unchecked, and without ⊗).
