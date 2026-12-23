# Soundness of the core as the last groupoid over Y (`what-could-still-go.md` §§1.2–1.3)

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. By hand, argument level.*
```
Core(Y) := ∀( e : X → Y;  c : src ≡ tgt,  |c| ≡ ev  over the universal arrow of X )
```

## Verdict

**Sound in C and in D, and the last such structure is the core.** There is one condition, which the accessibility lemma has to state: the entry (c, |c| ≡ ev) is not a linear source, and it is admitted for a different reason.

1. *The entry is a property of the carrier.* (c, |c| ≡ ev) is an element of Inv(ev₁), with ev₁ the universal arrow of X (§1.3). Inv is a proposition. So a structure is a groupoid W with a map W → Y, and Str = Grpd/Y.
2. *Existence.* Grpd ⊂ C is coreflective, with Core as its right adjoint (Loubaton; for D, the core of a complete object is complete). So Grpd/Y has a terminal object, Core(Y) → Y. **It is the core.** The same holds for `grpd_k`, k ≥ 2: the (∞, k−1)-categories form a coreflective subcategory in both models, and the terminal object is the (∞, k−1)-core.
3. *Why the existence lemma still applies, and what it must say.* The entry's source is [⟦D¹⟧, X], a cotensor, which does not preserve colimits. So the step "(b), last" of the lemma (`section-6-and-last-structures-check-2026-12-23.md` §4: one linear Sᵢ makes S cocontinuous) does not cover it.
   - Colimits of structures are still computed on carriers, for another reason: a colimit of groupoids is a groupoid (coreflective, so closed under colimits), and the datum, being a property, exists uniquely on it.
   - Accessibility holds as before: it is an equifier-type condition cut out by a proposition.
   - **Write-in for the lemma:** "(b), last, also holds for entries on the carrier of the form Inv(ev_k), because `grpd_k` objects are closed under colimits." This is the condition that §1.2 asks the sheet to state. The first direction needs the dual: `grpd_k` objects are closed under limits, since they are reflective too. That is how |W| is already written.
4. *Equivalence of the two groupoid data* (§1.3). Right. From (ii), put s := src, and c joins ev to an identity by contraction. From (i), ev ≡ d(s) is an identity, so it is some |c|. Both are propositions, so the equivalence is one of propositions.
5. *(lift) and uniqueness* are the coreflection's universal property, so "every map from a groupoid to Y factors through ι, uniquely up to ≡" becomes (lift). ι monic stays derived from (eqv).
6. *What §1.2 removes.* |W| as a source, and nested linear sources. Removing sources removes rows, and no soundness question arises. Moving L₁(L₂(X)) into a target R := ∀(L₁(W) ▸ T) is sound wherever it applies: maps L₁(L₂X) → T are maps L₂X → R by the universal property. The sketch's open point, cell entries between operations with different nestings, is a question of expressivity, not of soundness.

**Row for `kernel-soundness.md` S.2, if adopted:** Core(Y) as the last structure with Inv(ev₁) on the carrier. Published: groupoids are coreflective in C (and in D). Ours: the write-in above to the accessibility lemma.
