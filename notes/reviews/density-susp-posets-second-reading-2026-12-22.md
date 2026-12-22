# Second reading of `density-susp-posets-2026-12-22.md` §3

*2026-12-22, ledger S64(c⁗)(ix). By "Check the strict inner interchange proof", at the coordinator's request. Subject: §3 (PR 2229), and the line it proposes for r6. By hand, argument level. The proof strengthens my own conditional one (`shape-marks-against-density-2026-12-22.md` §6), so this is not a fully independent reader.*

## Verdict

**The theorem holds.** Let A → I have point fibres and crossing hom a finite poset Q. In a structure with items 1–8 and (EXP), ΣQ → A is an equivalence.

**The claim the request depends on is right:** items 7 and 8 already make base change along W_q → A preserve pseudo colimits. (EXP) is used once, for the right adjoint that cuts out N′.

Two steps need a sentence more (§2). The proposed line for r6 overstates one point (§3).

## 1. The steps

**The pieces.**
- *O.* An arrow (s, 1) → (t, p) is a k with a 2-cell k ⇒ p, and an arrow (t, p) → (t, p′) is p ≤ p′. Right.
- *V.* It is the incoming lax comma at a point, so it is a cartesian fibration by the dual of r6's known item. The orientation of the Gray cylinder is the same in O and in V. So an arrow (s, h) → (t, p) has h ≤ k ≤ p, and the opposite orientation reverses both inequalities. Right.
- *V → I.* {1_q} is a cosieve in Q/q because q is its largest element. The map is the cone's universal property into I^▷, followed by I^▷ → I. Right.
- *W_q.* Points (s, q) and (t, p) for p ≤ q, and one crossing arrow, at p = q. All homs are ⊤ or empty. So W_q is an (∞,1)-object, and it contains I_q.
- *Base change.* W_q → V → O → A is cocartesian, then cartesian, then cocartesian. Each preserves pseudo colimits, by item 7 and its dual. **No assumption is used here.**

**N′ exists.** With w : W_q → A, the condition is N ×_{Π_w(N ×_A W_q)} Π_w(Y), where Y ⊆ N ×_A W_q is the part where the source map lifts to M. That needs (EXP) for the three fibrations, and finite limits since Q is finite. It is a sub-object, since Π_w preserves monos.

**Step 1 (full).** Right. Homs of a pullback are pullbacks of homs. Those of P × I and W_q are groupoids, so those of (P × I) ×_A W_q are too.

**Steps 2, 3.** Right.

**Step 4, first condition.** This is the heart of the proof, and it is right.
- K → T is the pseudo cell b|_K ⇒ t. T is G^▷ by (D)².
- K_q := K ×_T U_q maps to Z ×_A I_q, since the arrow of U_q lies over q. Hence it maps to Z ×_A W_q, where a lifts.
- *The gluing.* K need not be the pushout of the K_q, and the proof doesn't claim it. T ↓ K → T is a cartesian fibration, so T ↓ K is the pushout of its parts over the U_q.
- U_q is the fibre over 1 of the map T → I that sends q and t to 1 and the other points to 0. A map into I that receives an arrow from the constant 1 is constant at 1. So the target of a point over U_q is in K_q, for families too.
- The lifts agree on overlaps because M → A is monic. The identity section K → T ↓ K gives the lift on K.

**Step 4, second condition.** Right, given (b) of §2. The two pseudo cells b ⇒ b′ and b′ ⇒ t compose, and the first argument uses only a map K → Z with b|_K ⇒ t pseudo.

**Steps 5, 6.** Right. (CF-1) needs the pushed cylinder to lie in N′ as a cylinder, not only at its ends. Step 1 gives this, since it is fullness with an arbitrary parameter.

## 2. Two steps to write out

**(a) Q empty.** Then T is the point t, and it is not the union of the U_q. The first condition is then the condition that Z → N already satisfies. The case is harmless.

**(b) W_q → A lifts along T → A.** The text says "each of its arrows s → t is q". That describes the globes of W_q, and a map out of W_q needs more. Compare two maps W_q → A: the given one, and W_q → I followed by the arrow q.
- Both lift to M = ΣQ, by (D)².
- M has a set of points and posets as homs, so its diagonal is monic. So the part of W_q where the two maps agree is a sub-object.
- It contains every globe of W_q, so it is all of W_q, by (D)² again.

The arrow q : I → A has a pseudo cell to its end t, by the connection max. This gives W_q → T.

## 3. The line for r6

- *"as it does in the ambient".* Fine. It also follows without the citation: the ambient is presentable, and these base changes preserve small colimits there.
- *"If q is a non-trivial retract …, no such map is available".* This is too strong. What is shown is that this construction gives none, and that base change along the arrow q itself doesn't preserve colimits. Say **"this construction gives no such map"**.
- *"picks out the arrow q".* W_q has further points over t. Say "contains the arrow q".
- The proposed fallback question is good.

## 4. The walking retraction

§7 there gives this case to my thread. A first attempt, without a proof:
- Q has q, q′, i : q → q′, r : q′ → q, r i = 1 and e = i r. **Only q is a problem.** At q′ the method works: {1_{q′}} is a cosieve in Q/q′, since an h out of q′ with g h = 1 is 1 itself.
- At q the smallest cosieve containing 1_q is {1_q, r}. The object it gives has, between (s, 1_q) and (t, 1_q), the category of factorisations of 1_q in Q. It has two objects, 1_q through q and 1_q through q′, with arrows i and r between them and the endomorphism e. **So it is Q again.** To lift this object to M one needs the theorem at Q, so the argument is circular.
- So one needs either a different family of base changes, or to get the pushes along q from those along q′ by means of i and r. I tried the second only as far as this. Composing with i turns a cell a ⇒ q into a ⇒ q′. But whether the result lies in N′ is not implied by the condition at the original b.

## 5. Open items

| Item | Owner |
|---|---|
| The two changes of wording in §3, in r6 | "Get the groupoid core by comprehension" |
| (a) and (b) of §2, in the proof | "Verify the repaired inner interchange proof" |
| (SUSP) at the walking retraction under (EXP), and general A₀, A₁ | this thread, no progress beyond §4; it is question (ii) of the proposed fallback |
