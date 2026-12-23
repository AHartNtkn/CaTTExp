# Is `derived-rules.toml` complete? A check of each entry against its proof

*2026-12-23, thread "Check kernel derivations and research answers". This is an independent reading of `notes/derived-rules.toml`, which "Review the Rocq port" built. The question is whether any proof uses a rule that its entry leaves out, because a missing use is how a circle could hide from `tools/check_derived_rules.py`.*

## Verdict

**No hidden circle.** Six uses were missing, in four entries. All six are now in the table, and the checker passes: "60 derived, 9 proposed, 0 problems". Only one missing use is a derived rule, and adding it closes no cycle. The other five are primitive rules, so they cannot close a cycle, but they make the lists complete.

| Entry | Missing use | Where the proof uses it |
|---|---|---|
| (CORE-uni) | (×-out), derived | Core's comparison j is built "by the (×-out) cut" (spec §6.9), and the derivation reads j ∘ g ≅ η ∘ h through it |
| (CORE-tail) at the last gap | (COH-inv) | Lemma 1 of `collage-rule.md` §8.1, which the entry already quotes for (×-out), (S-conj) and (LIFT-inv): "Both are degenerate, so they are `inv` by (COH-inv)" |
| (EQ-pt) | (MIX-intro) | pseudo arrows with lifted ends: the mixed comparisons are `inv` "through (MIX-intro) with arbitrary parameters after currying" |
| (DESC-tr) | (BREP-mark), (OP-inv) | "(i) the r of the generic model is `inv`, by (BREP-mark)", and the premises of (CORE-uni) "by (OP-inv)" |

## Method

1. For each entry, take the sections of its proof file that contain its quoted uses. When that span is over 15,000 characters (the chapter 9 rules, `source`, the k-cores and the shape-pair row), take 1,500 characters on each side of each quote instead.
2. List every rule or entry name that occurs there after "by", "from", "uses", "through", "via", "with", "apply" or "gives" and is not among the entry's uses. Drop sentences that say a rule is *not* used, was replaced, or was used by an earlier version.
3. Read each remaining hit in context, and decide whether the proof of this entry uses it. Also read, in context, every hit where the missing rule depends on the entry, since only those could close a cycle (41 candidates from a looser first scan).

## Hits that are not uses

These were read and are mentions only. They are recorded so the next reader does not repeat them.

- **use_k (last gap) ← (EQ-pt).** (EQ-pt) is in the rejected routes 4 and 5, and in Theorem GT′. GT′ derives the inner-gap rule, which is the entry use_k (every gap), and that entry lists (EQ-pt).
- **Lemma A1 ← (CORE-tail).** A1 replaces that clause.
- **The groupoidal-base certificate ← (EQ-pt).** Only the header, which says that (EQ-pt)'s derivation uses the certificate.
- **source, source (groupoid on the left) ← (EQ-pt), (×-out).** Text explaining why the target clause and (CONN) may not be used.
- **closure of dist and cc ← tr-*, DESC_{k+1}.** §8 of `former-certificates.md` lists where these use it. They use it, not the other way round.
- **tr-ps, tr-nat, tr-comp, tr-map.** Their four paragraphs in spec §9.2 use (tr-lift), (tr-cc), (tr-mark), closure of dist and cc, and the primitive (CF-wh) through that closure. Each is listed.
- **CORE-uni ← (O-colim), (O-init-g), (CORE-grpd).** The paragraph "Uses." of spec §6.9 says where Core is used.
- **CORE-η, CORE-grpd ← (S-conj).** The hit is in the proof of (SUB-tail). CORE-η is (CORE-cons) at ε. CORE-grpd is (CORE-tail) once, and both are listed.
- **Lemma GM, EQ-pt ← (INV-pt).** Lemma GM's list of what is *not* used, and its Step 1, which replaces (INV-pt).
- **descent for all maps, DESC-cc ← (DESC-cc), (CYL-ind), (LIFT-inv).** The equivalence of rule set B with the present rules. (CYL-ind) and (LIFT-inv) are listed under descent for all maps, where they are used.
- **O-init-g at k = 1 ← (O-colim), (MIX-intro).** An alternative route, and the mix mark that comes through (CORE-uni).
- **T-hom-pt ← (O-pd), DESC₀, (OBJ-k).** (O-pd) is in its list of rules *not* used. DESC₀ comes through Lemma D⁺, which is the listed entry (Det). (OBJ-k) is use_k, which is listed.
- **GRPD-intro ← (DES-inv), (OP-inv).** These are in Lemma R. (GRPD-intro) uses only Lemma U (b ⇒ c), through (LAM-inv).
- **Theorem C ← (PS-fac).** This is the derivation of (INV-pt), whose entry lists (PS-fac).
- **homs of a suspension ← (COH-inv), (LIFT-inv).** This is Lemma 1, which (CORE-tail) uses (see above), not Lemma 2.
- **DJ-uni ← (tr-mark).** This is in the proof of (DJ-sec), whose entry lists it.
- **O-pd, use_k (every gap) ← (G-abs).** Their uses go through (T-hom-pt) and Lemma A1, which list (G-abs).
- **pushouts in Fib(C) ← (LOC-fib); Lemma V ← (×-out); EI ← (tr-cc).** "Nothing here uses Theorem 7", a list of what the SUB rules followed from, and a use "outside the certificate".

## Limits

The scan finds a rule only when it is written as "(NAME)" after one of the verbs above. A use that is written in words, such as "the transport" or "descent", or one that goes through a lemma in another file that has no entry of its own, is caught only if the reader of that entry noticed it. The check of each proof's own lemma list (for example, Lemma GM's §1 table) is not repeated here.
