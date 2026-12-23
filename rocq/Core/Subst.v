(* Substitution is admissible, for every table: if G ⊢ t : A and s : D → G then D ⊢ t[s] : A[s]. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing.
Import ListNotations.

Section Subst.
Context (K : Type) (T : table K).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T).
Local Notation ok_sub := (ok_sub K T). Local Notation ok_all := (ok_all K T). Local Notation ok_premise := (ok_premise K T).

(* Typed things mention only the variables of their context. *)
Fixpoint ty_scope G A (d : ok_ty G A) : ty_in (len G) A = true
with tm_scope G t A (d : ok_tm G t A) : tm_in (len G) t = true
with sub_scope G s D (d : ok_sub G s D) : sub_in (len G) s = true /\ sub_len s = len D.
Proof.
  - destruct d; cbn [ty_in]; [reflexivity|..].
    1,2: rewrite (ty_scope _ _ d), (tm_scope _ _ _ o), (tm_scope _ _ _ o0); reflexivity.
    exact (proj1 (sub_scope _ _ _ o0)).
  - destruct d; cbn [tm_in]; [now apply Nat.ltb_lt, (lookup_below G i A)|..].
    + exact (proj1 (sub_scope _ _ _ o1)).
    + exact (proj1 (sub_scope _ _ _ o0)).
  - destruct d; [now split|]. destruct (sub_scope _ _ _ d) as [a b]. cbn [sub_in sub_len len].
    rewrite a, (tm_scope _ _ _ o). split; [reflexivity|now f_equal].
Qed.
Lemma ctx_scope G : ok_ctx G -> ctx_in G = true.
Proof. induction 1; cbn [ctx_in]; [reflexivity|]. rewrite IHX. exact (ty_scope _ _ o). Qed.

Lemma has_arrows_subst A s : has_arrows (subst_ty A s) = @has_arrows K A.
Proof. now destruct A. Qed.
Lemma of_cells_subst A s : of_cells (subst_ty A s) = @of_cells K A.
Proof. now destruct A. Qed.
Lemma row_scope r : ok_all (given r) -> (ok_ctx (arity r) * ok_ty (arity r) (result r))%type.
Proof. intros all. inversion all as [|? ? here]; subst. now inversion here. Qed.
Lemma type_row_scope r : ok_all (type_given r) -> ok_ctx (type_arity r).
Proof. intros all. inversion all as [|? ? here]; subst. now inversion here. Qed.

Lemma var_subst G D s (good : ok_sub D s G) (inside_G : ctx_in G = true) i A : lookup G i = Some A -> ok_tm D (sub_lookup s i) (subst_ty A s).
Proof.
  revert inside_G i A. induction good as [D|D s G t B prefix IH last]; intros closed i A; [discriminate|].
  cbn [ctx_in] in closed. apply andb_true_iff in closed as [closed last_in]. cbn [lookup sub_lookup].
  destruct (sub_scope _ _ _ prefix) as [_ length]. rewrite length. destruct (Nat.eqb_spec i (len G)) as [->|other].
  - intros [= <-]. rewrite (proj1 unused) by now rewrite length. exact last.
  - intros found. rewrite (proj1 unused); [exact (IH closed i A found)|]. rewrite length.
    apply (proj1 (in_more i (len G) (Nat.lt_le_incl _ _ (lookup_below G i A found)))). now apply (lookup_in G).
Qed.
Fixpoint ty_subst G D s (good : ok_sub D s G) (inside_G : ctx_in G = true) A (d : ok_ty G A) {struct d} : ok_ty D (subst_ty A s)
with tm_subst G D s (good : ok_sub D s G) (inside_G : ctx_in G = true) t A (d : ok_tm G t A) {struct d} : ok_tm D (subst_tm t s) (subst_ty A s)
with sub_subst G D s (good : ok_sub D s G) (inside_G : ctx_in G = true) r E (d : ok_sub G r E) (inside : ctx_in E = true) {struct d} : ok_sub D (compose r s) E.
Proof.
  - destruct d; cbn [subst_ty].
    + constructor.
    + constructor; [now rewrite has_arrows_subst|eauto..].
    + constructor; [now rewrite of_cells_subst|eauto..].
    + econstructor; [eassumption|assumption|]. apply (sub_subst G); [assumption..|]. now apply ctx_scope, type_row_scope.
  - destruct d; cbn [subst_tm].
    + now apply (var_subst G).
    + pose proof (proj2 (sub_scope _ _ _ o1)) as length. rewrite (proj1 assoc) by (rewrite length; exact (ty_scope _ _ o0)).
      constructor; auto. apply (sub_subst G); [assumption..|now apply ctx_scope].
    + pose proof (proj2 (sub_scope _ _ _ o0)) as length. destruct (row_scope r o) as [wf typed].
      rewrite (proj1 assoc) by (rewrite length; exact (ty_scope _ _ typed)). econstructor; [eassumption|assumption|].
      apply (sub_subst G); [assumption..|now apply ctx_scope].
  - destruct d; cbn [compose]; [constructor|]. cbn [ctx_in] in inside. apply andb_true_iff in inside as [closed' last_in].
    pose proof (proj2 (sub_scope _ _ _ d)) as length. constructor; [now apply (sub_subst G)|].
    rewrite <- (proj1 assoc) by now rewrite length. now apply (tm_subst G).
Qed.

Lemma ids_into D E : (forall i A, lookup D i = Some A -> lookup E i = Some A) -> ok_ctx D -> ok_sub E (ids (len D)) D.
Proof.
  revert E. induction D as [|D IH A]; intros E into d; [constructor|]. inversion d; subst. cbn [len ids]. constructor.
  - apply IH; [|assumption]. intros i B found. apply into. cbn [lookup].
    pose proof (lookup_below D i B found). destruct (Nat.eqb_spec i (len D)); [lia|exact found].
  - rewrite (proj1 (subst_ids _)). constructor. apply into. cbn [lookup]. now rewrite Nat.eqb_refl.
Qed.

(* Presupposition: the type of a typed term is a type. *)
Lemma lookup_ok G i A : ok_ctx G -> lookup G i = Some A -> { D & ok_ctx D * ok_ty D A * (len D <= i) * (forall j B, lookup D j = Some B -> lookup G j = Some B) }%type.
Proof.
  intros wf. revert i A. induction wf as [|G B wf IH b]; intros i A; [discriminate|]. cbn [lookup].
  assert (up : forall j C, lookup G j = Some C -> lookup (extend G B) j = Some C).
  { intros j C found. cbn [lookup]. pose proof (lookup_below G j C found). destruct (Nat.eqb_spec j (len G)); [lia|exact found]. }
  destruct (Nat.eqb_spec i (len G)) as [->|other].
  - intros [= <-]. exists G. repeat split; auto.
  - intros found. destruct (IH i A found) as [D [[[a c] d] into]]. exists D. repeat split; auto.
intros j C at_j. exact (up j C (into j C at_j)).
Qed.
Theorem typed_type G t A : ok_ctx G -> ok_tm G t A -> ok_ty G A.
Proof.
  intros wf d. destruct d as [G i A found|G D A t u s p1 p2 p3 p4 wd ty args|G k ix r s found all args].
  - destruct (lookup_ok G i A wf found) as [D [[[wd ty] _] into]].
    assert (weaken : ok_sub G (ids (len D)) D) by now apply ids_into.
    pose proof (ty_subst D G _ weaken (ctx_scope D wd) A ty) as moved. now rewrite (proj1 (subst_ids _)) in moved.
  - exact (ty_subst D G s args (ctx_scope D wd) _ ty).
  - destruct (row_scope r all) as [wd ty]. exact (ty_subst _ G s args (ctx_scope _ wd) _ ty).
Qed.
End Subst.
