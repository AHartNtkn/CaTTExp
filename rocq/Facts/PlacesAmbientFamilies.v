(* Ambient substitution in the family lookup and in the fixed classes of
   objects and maps. Only a term of ⋆ stored in the hidden entries requires
   recursive transport. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import NaturalityAmbient PlacesAmbientSyntax
  SourceMap SourceSubstitution.

Local Lemma locate_width_before es later i ls e rs j :
  locate_ later es i = Some (ls, e, rs, j) ->
  total entry_size ls + j = total entry_size later + i.
Proof.
  revert later i. induction es as [|d es IH]; intros later i found; [discriminate|].
  cbn [locate_] in found. destruct (i <? entry_size d) eqn:inside.
  - now inversion found.
  - apply Nat.ltb_ge in inside.
    specialize (IH (d :: later) (i - entry_size d) found).
    cbn [total] in IH. lia.
Qed.

Local Lemma protected_el_parts es i F :
  el_of es i = Some F ->
  exists v s k, F = Fam v s (vs k fib_size) /\ k + fib_size <= i /\ i < total entry_size es.
Proof.
  unfold el_of, locate.
  destruct (locate_ [] es i) as [(((later, e), rs), j)|] eqn:found; [|discriminate].
  pose proof (locate_width_before _ _ _ _ _ _ _ found) as width.
  pose proof (locate_inside_entries _ _ _ _ _ _ _ found) as inside.
  destruct later as [|d later]; [discriminate|].
  destruct d; try discriminate.
  - destruct later as [|d later]; [discriminate|].
    destruct d, e; try discriminate.
    intros [= <-]. do 3 eexists. split; [reflexivity|]. cbn [total entry_size] in width. lia.
  - destruct e; try discriminate.
    intros [= <-]. do 3 eexists. split; [reflexivity|]. cbn [total entry_size] in width. lia.
Qed.

Lemma protected_el_substitution f es i F :
  el_of es i = Some F ->
  sub (up_sub (total entry_size es) f) (var i) = var i /\
  sub_fam (up_sub (total entry_size es) f) F = F.
Proof.
  intros found.
  destruct (protected_el_parts _ _ _ found) as (v & s & k & -> & width & inside).
  split; [now apply up_sub_keeps|].
  change (Fam v s (sub_args (up_sub (total entry_size es) f) (vs k fib_size)) = Fam v s (vs k fib_size)).
  f_equal.
  unfold vs, sub_args. rewrite map_map.
  apply map_ext_in. intros j within.
  apply in_seq in within. apply up_sub_keeps. lia.
Qed.

Section HiddenTerms.
Hypothesis transport_hidden_term : forall f hid bz w,
  star_term [] hid bz w ->
  let lifted := up_sub (total entry_size hid) f in
  star_term [] (substitute_entries f hid) (option_map (sub lifted) bz) (sub_value lifted w).

Local Lemma substituted_base_exists f bz : bz <> None -> option_map (sub f) bz <> None.
Proof. now destruct bz. Qed.

Theorem family_ok_ambient_substitution f vis hid bz N F :
  family_ok vis hid bz N F ->
  let lifted := up_sub (total entry_size hid) f in
  let local := up_sub (total entry_size (vis ++ hid)) f in
  family_ok (substitute_entries lifted vis) (substitute_entries f hid) (option_map (sub lifted) bz)
    (sub local N) (sub_fam local F).
Proof.
  intros valid. destruct valid as
    [vis hid bz N v s G fixed components width | vis hid bz i F found | vis hid bz w some term].
  - intros lifted local. apply family_over.
    + exact (fixed_in_substituted_entries f vis hid N fixed).
    + unfold lifted. rewrite <- (substitute_entries_app f vis hid), substitute_entries_size.
      change (Forall (over_ctx (total entry_size (vis ++ hid))) (sub_args local G)).
      unfold sub_args. rewrite Forall_map.
      eapply Forall_impl; [|exact components]. intros t. apply over_ctx_ambient_substitution.
    + change (length (sub_args local G) = fib_size).
      unfold sub_args. now rewrite length_map.
  - intros lifted local.
    destruct (protected_el_substitution f _ _ _ found) as [kept family].
    fold local in kept, family. rewrite kept, family. apply family_el.
    unfold lifted. rewrite <- (substitute_entries_app f vis hid), el_of_substituted_entries. exact found.
  - intros lifted local.
    pose proof (transport_hidden_term f _ _ _ term) as term'.
    pose proof (star_term_source_substitution _ _ _ _ term lifted) as source.
    unfold local. rewrite total_entry_size_app, sub_wk_across. fold lifted. rewrite <- source.
    change (family_ok (substitute_entries lifted vis) (substitute_entries f hid) (option_map (sub lifted) bz)
      (wk (total entry_size vis) (val_source (sub_value lifted w)))
      (Val (sub_value (up_sub (total entry_size vis + total entry_size hid) f) (wkv (total entry_size vis) w)))).
    rewrite sub_weakened_value. fold lifted.
    rewrite <- (substitute_entries_size lifted vis).
    apply family_value; [now apply substituted_base_exists|exact term'].
Qed.

Theorem fixed_ambient_substitution f vis hid bz t :
  fixed vis hid bz t ->
  let lifted := up_sub (total entry_size hid) f in
  fixed (substitute_entries lifted vis) (substitute_entries f hid) (option_map (sub lifted) bz)
    (sub (up_sub (total entry_size (vis ++ hid)) f) t).
Proof.
  intros valid. destruct valid as
    [vis hid bz t base |vis hid bz w some term|vis hid Z]; intros lifted.
  - apply fixed_over. exact (fixed_in_substituted_entries f vis hid t base).
  - pose proof (transport_hidden_term f _ _ _ term) as term'.
    destruct (star_term_projections_substitution _ _ _ _ term lifted) as [total_eq map_eq].
    rewrite total_entry_size_app, sub_wk_across. fold lifted. rewrite <- total_eq.
    rewrite <- (substitute_entries_size lifted vis).
    apply fixed_total; [now apply substituted_base_exists|exact term'].
  - rewrite total_entry_size_app, sub_wk_across. fold lifted. rewrite core_ambient_substitution.
    rewrite <- (substitute_entries_size lifted vis). apply fixed_core.
Qed.

Theorem fixed_map_ambient_substitution f vis hid bz N P n :
  fixed_map vis hid bz N P n ->
  let lifted := up_sub (total entry_size hid) f in
  let local := up_sub (total entry_size (vis ++ hid)) f in
  fixed_map (substitute_entries lifted vis) (substitute_entries f hid) (option_map (sub lifted) bz)
    (sub local N) (sub local P) (sub local n).
Proof.
  intros valid. destruct valid as [vis hid bz N P n base |vis hid bz w some term k]; intros lifted local.
  - apply fixed_map_over. exact (fixed_in_substituted_entries f vis hid n base).
  - pose proof (transport_hidden_term f _ _ _ term) as term'.
    pose proof (star_term_source_substitution _ _ _ _ term lifted) as source.
    destruct (star_term_projections_substitution _ _ _ _ term lifted) as [total_eq map_eq].
    unfold local, k. rewrite total_entry_size_app, !sub_wk_across. fold lifted.
    rewrite <- total_eq, <- source, <- map_eq.
    rewrite <- (substitute_entries_size lifted vis).
    apply fixed_map_total; [now apply substituted_base_exists|exact term'].
Qed.
End HiddenTerms.
