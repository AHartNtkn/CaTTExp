From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From CaTTExp.FreeStructure Require Import Syntax Pasting Weakening DerivedWithBase Subst StrictInterpret.
Import ListNotations.

Section Frontier.
Context {K : Type}.

Definition entry_scoped (G : Ctx K) :=
  forall i A, lookup G i = Some A -> scoped_ty i A.

Lemma scoped_entry_extend (G : Ctx K) A :
  entry_scoped G -> scoped_ty (len G) A -> entry_scoped (extend G A).
Proof.
  intros old scope i B found. cbn [lookup] in found.
  destruct (Nat.eqb i (len G)) eqn:index.
  - apply Nat.eqb_eq in index as ->. now injection found as <-.
  - exact (old i B found).
Qed.

Lemma dangling_entries_scoped (G : Ctx K) i A :
  dangling G i A -> entry_scoped G.
Proof.
  intros d. induction d as [|G i A d IH|G i A l r d IH].
  - apply scoped_entry_extend; [discriminate|exact I].
  - pose proof (proj2 (pasting_dangling_invariant G i A d)) as found.
    pose proof (lookup_bound G i A found) as bound.
    pose proof (IH i A found) as scope.
    apply scoped_entry_extend.
    + apply scoped_entry_extend; [exact IH|].
      apply (proj1 (scoped_mono i (len G))); [exact scope|lia].
    + cbn [len scoped_ty scoped_tm]. split.
      * apply (proj1 (scoped_mono i (S (len G)))); [exact scope|lia].
      * lia.
  - exact IH.
Qed.

Fixpoint targets (A : Ty K) : list nat :=
  match A with
  | star => []
  | arr B _ (var i) => i :: targets B
  | arr B _ _ => targets B
  end.

Lemma target_scoped n A i : scoped_ty n A -> In i (targets A) -> i < n.
Proof.
  induction A as [|A IH s u]; [contradiction|].
  intros [scope_A [_ scope_u]] found.
  destruct u as [j|D B r|c|c D ms B r]; cbn [targets] in found; try (now apply IH).
  destruct found as [->|found]; [exact scope_u|now apply IH].
Qed.

Definition used_as_source (G : Ctx K) i :=
  exists j A t, lookup G j = Some (arr A (var i) t).

Lemma old_source_bound G i : entry_scoped G -> used_as_source G i -> i < len G.
Proof.
  intros valid (j & A & t & found).
  pose proof (lookup_bound G j _ found).
  destruct (valid j _ found) as [_ [src _]]. cbn [scoped_tm] in src. lia.
Qed.

Lemma extension_sources G i A v :
  lookup G i = Some A ->
  used_as_source (extend (extend G A) (arr A (var i) (var (len G)))) v ->
  v = i \/ used_as_source G v.
Proof.
  intros found (j & B & t & found_j). cbn [lookup len] in found_j.
  destruct (Nat.eqb j (S (len G))).
  - left. now injection found_j as _ -> _.
  - destruct (Nat.eqb j (len G)).
    + right. injection found_j as ->. now exists i, B, t.
    + right. now exists j, B, t.
Qed.

Theorem dangling_frontier G i A :
  dangling G i A ->
  forall v, In v (i :: targets A) -> ~ used_as_source G v.
Proof.
  intros d. induction d as [|G i A d IH|G i A l r d IH].
  - intros v found (j & B & t & lookup_j). cbn [lookup len] in lookup_j.
    destruct (Nat.eqb j 0); discriminate.
  - intros v found source. cbn [targets In] in found.
    pose proof (proj2 (pasting_dangling_invariant G i A d)) as lookup_i.
    pose proof (lookup_bound G i A lookup_i) as index.
    pose proof (dangling_entries_scoped G i A d) as scope_G.
    destruct (extension_sources G i A v lookup_i source) as [is_i|old].
    + destruct found as [at_f|[at_y|lower]]; try lia.
      pose proof (target_scoped i A v (scope_G i A lookup_i) lower). lia.
    + pose proof (old_source_bound G v scope_G old) as older.
      destruct found as [at_f|[at_y|lower]]; try lia.
      exact (IH v (or_intror lower) old).
  - intros v found. apply IH. exact (or_intror found).
Qed.

End Frontier.
