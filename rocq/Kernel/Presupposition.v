From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Weakening Subst GrayMarks GrayMarksSubst
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution.
Import ListNotations.

(* A typed term has a well-formed type, if every former has: this is the only
   typing obligation of a former. *)
Section Presupposition.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K) (stable : hook_stable (hook kit)) (good_kit : evidence_good sig kit).
Local Notation grows := (good_grows _ _ good_kit).
Local Notation head := (head (rule_of kit)).
Local Notation satisfies := (satisfies_marks sig kit).
Local Notation premises_at := (premises_at sig kit).
Local Notation room := (room sig).

(* The parameter i of the world env has the mark tag. *)
Definition declares (env : world K) i tag : Prop := granted (given env) i tag = true /\
  match tag with grpd h => object_ok sig kit env h (var i) = true | _ => True end.

(* The result is checked in the world of the arguments, as the premises are. *)
Definition result_typed (r : rule K) ix : Type := forall env,
  parameters r <= room env -> scoped_sub (size env) (values env) ->
  (forall i tag, i < parameters r -> In (i, tag) (arity_marks r) -> declares env i tag) ->
  ok_premises sig kit env (parameters r) ix (premises r) ->
  ok_ty sig kit (premise_world sig (parameters r) env (arity_marks r) (arity r)) (arity r) (result r).

(* A result that is well formed under the arity's marks alone *)
Lemma top_premise_world p env ns (D : Ctx K) : p <= room env -> scoped_sub (size env) (values env) ->
  (forall i tag, i < p -> In (i, tag) ns -> declares env i tag) ->
  world_le sig kit (top sig ns (len D)) (premise_world sig p env ns D).
Proof.
  intros enough good declared. split.
  - intros i tag here. cbn [top given] in here. unfold premise_world, viewed, premise_marks, granted, has_mark.
    cbn [given]. rewrite existsb_app. apply orb_true_iff.
    destruct (Nat.lt_ge_cases i p) as [below|above].
    + left. exact (proj1 (declared i tag below here)).
    + right. apply has_mark_at. exists tag. split; [|apply mark_test_refl].
      apply filter_In. split; [exact here|now apply Nat.leb_le].
  - apply (stays_viewed sig kit stable); [exact good|exact enough|].
    intros i g below here. destruct (declared i _ below here) as [_ marked].
    apply object_ok_at in marked as (g' & le & marked). exists g'. split; [exact le|].
    unfold grades in marked. now destruct (tm_scoped _ (var i)) in marked.
Qed.

Lemma result_typed_top r ix : ok_ty sig kit (top sig (arity_marks r) (len (arity r))) (arity r) (result r) ->
  result_typed r ix.
Proof.
  intros d env enough good declared _. apply (ok_ty_mono sig kit kit grows stable _ _ _ d).
  - apply fitting_top.
  - now apply top_premise_world.
Qed.

Hypothesis results_typed : forall k ix r, head k ix = Some r -> result_typed r ix.

Lemma add_marks w G s D ns ks : ok_sub sig kit w G s D ns ->
  satisfies w G s ks = true -> ok_sub sig kit w G s D ks.
Proof. intros d marked. inversion d; subst; now constructor. Qed.

Lemma arguments_have_marks w G s r : parameters r <= sub_len K s ->
  satisfies w G s (arity_marks r) = true ->
  satisfies w G s (premise_marks (parameters r) (parameter_marks sig (kernel_judges sig kit w G s) r) (arity_marks r)) = true.
Proof.
  intros bound marked. unfold satisfies_marks. rewrite forallb_forall. intros [i tag] present.
  assert (required : In (i, tag) (arity_marks r) ->
    Nat.ltb i (sub_len K s) && satisfies_mark sig kit w G (sub_lookup K s i) tag = true).
  { intros here. destruct (satisfied_at _ _ _ _ _ _ i tag marked here).
    apply andb_true_iff. split; [now apply Nat.ltb_lt|assumption]. }
  unfold premise_marks, parameter_marks in present.
  rewrite !in_app_iff, !filter_In in present.
  destruct present as [[[here _]|here]|[here _]]; [now apply required| |now apply required].
  apply in_flat_map in here as (j & range & here). apply in_seq in range.
  apply in_map_iff in here as (m & [= -> ->] & here).
  apply andb_true_iff. split; [apply Nat.ltb_lt; lia|].
  unfold marks_at in here. rewrite judges_nth in here by lia. rewrite !in_app_iff in here.
  destruct here as [here|here].
  - destruct (jinv _) eqn:yes; [|contradiction]. destruct here as [<-|[]]. exact yes.
  - destruct (jps _) eqn:yes; [|contradiction]. destruct here as [<-|[]]. exact yes.
Qed.

Fixpoint ok_ctx_entry w G (d : ok_ctx sig kit w G) i A (found : lookup G i = Some A) {struct d} :
  fitting sig w G -> ok_ty sig kit w G A.
Proof.
  destruct d as [|G B wf b]; [discriminate|]. cbn [lookup] in found. intros [wide good].
  assert (fits : fitting sig w G) by (split; [cbn [len] in wide; lia|exact good]).
  assert (extended : ok_ctx sig kit w (extend G B)) by now apply ok_extend.
  apply (ok_ty_weaken sig kit grows stable (good_weakens _ _ good_kit)); [|exact fits|exact extended].
  destruct (Nat.eqb i (len G)); [now injection found as <-|exact (ok_ctx_entry w G wf i A found fits)].
Qed.

Theorem ok_type w G t A : fitting sig w G -> ok_tm sig kit w G t A -> ok_ty sig kit w G A.
Proof.
  intros fits d. destruct d as [G i A wf found|G D A t u s p wf a allowed ds|G k ix r s found ds hs].
  - exact (ok_ctx_entry w G wf i A found fits).
  - exact (ok_ty_subst sig kit kit grows stable [] D _ a w G s fits
      (good_moves _ _ good_kit _ _ _ _ _ (substitution_carries sig kit w G s D [] fits ds)) ds).
  - pose proof (parameters_bound sig kit w G s k ix r found ds) as bound.
    destruct (ok_sub_scope sig kit w G s _ _ ds) as [scope same_len]. destruct fits as [fits good].
    pose proof (scoped_room sig w G s fits scope) as scope'.
    pose proof (ok_sub_marks sig kit _ _ _ _ _ ds) as marked.
    assert (kept : forall i g, i < sub_len K s -> In (i, grpd g) (arity_marks r) -> exists g', g' <= g /\
      In g' (object_grades (hook kit) (ambient w) (subst_tm K (sub_lookup K s i) (values w)))).
    { intros i g below here. destruct (satisfied_at sig kit w G s _ i _ marked here) as [_ yes].
      apply object_ok_at in yes as (g' & le & yes). exists g'. split; [exact le|].
      unfold grades in yes.
      now rewrite (proj2 (proj1 (proj2 (scope_test (room w))) _) (scoped_lookup _ s i below scope')) in yes. }
    assert (moved : carries sig kit
      (premise_world sig (parameters r) (premises_at w G s r) (arity_marks r) (arity r)) s w).
    { unfold premise_world, Typing.premises_at, argument_world. rewrite <- same_len.
      apply (carries_viewed sig kit); assumption. }
    refine (ok_ty_carry sig kit kit grows stable _ _ _ (results_typed k ix r found (premises_at w G s r) _ _ _ hs) _
      w G s moved (good_moves _ _ good_kit _ _ _ _ _ moved) _).
    + exact (premises_at_room sig kit w G s k ix r found ds).
    + now apply (subst_scoped (size w) (values w)).
    + intros i tag below required. split.
      * unfold Typing.premises_at, argument_world, parameter_marks, granted, has_mark. cbn [given].
        rewrite existsb_app. apply orb_true_iff. left. apply has_mark_at. exists tag.
        split; [|apply mark_test_refl]. apply filter_In. split; [exact required|now apply Nat.ltb_lt].
      * destruct tag as [| |g| |]; try exact I. destruct (kept i g ltac:(lia) required) as (g' & le & yes).
        apply object_ok_at. exists g'. split; [exact le|]. unfold grades.
        replace (tm_scoped _ (var i)) with true.
        -- cbn [Typing.premises_at argument_world ambient values subst_tm]. now rewrite lookup_compose by lia.
        -- symmetry. cbn [tm_scoped]. apply Nat.ltb_lt. unfold Worlds.room, Typing.premises_at, argument_world.
           cbn [values]. rewrite compose_length. lia.
    + apply premise_room.
    + apply (add_marks w G s _ _ _ ds). now apply arguments_have_marks.
Qed.
End Presupposition.
