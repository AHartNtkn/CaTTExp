(* The directed pair comparison along the exact absolute zero diagonal. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsolutePositiveDelta
  CompleteSubstitution ConeSubstitution Presupposition RunSound SubstitutionJudgment TermFormation WhiskSubstitution.
Import ListNotations.

Local Definition zero_delta_args g C :=
  let e := Cel (Hom (Some ([C],C)) g []) (id_ob C) in
  [term (idc e);term (idc e);term e;term e;C].

Local Definition zero_top_cell (first : bool) g C :=
  let P := parallel_sg g 2 C in
  Cel (view (level_ty g 1 (absolute_parallel_apex g 2 C) C
    (fun j => (absolute_parallel_left g 2 C j,absolute_parallel_right g 2 C j))))
    (gen P (if first then 3 else 4)).

Definition zero_delta_top_type g C :=
  let l := pre C (delta g 2 C) (zero_top_cell true g C) in
  let r := pre C (delta g 2 C) (zero_top_cell false g C) in
  eqT (ty_of (hom_of l)) (term l) (term r).

Local Lemma zero_top_cell_substitution f first g C :
  sub_cel f (zero_top_cell first g C) = zero_top_cell first g (sub f C).
Proof.
  destruct first; unfold zero_top_cell, absolute_parallel_apex, absolute_parallel_left,
    absolute_parallel_right, sub_cel.
  all: cbn [hom_of term level_ty].
  all: rewrite <- view_substitution.
  all: cbn [fst snd].
  all: change (sub_ty f (cell To g ?A ?l ?r)) with (cell To g (sub_ty f A) (sub f l) (sub f r)).
  all: change (sub_ty f (maps [?W] ?Z)) with (maps [sub f W] (sub f Z)).
  all: change (sub f (gen ?P ?i)) with (gen (sub_sg f P) i).
  all: rewrite !absolute_parallel_substitution.
  all: reflexivity.
Qed.

Local Lemma zero_sub_pre f W h z :
  base_of (hom_of z) <> None ->
  sub_cel f (pre W h z) = pre (sub f W) (sub f h) (sub_cel f z).
Proof.
  destruct z as [H t]. unfold pre. apply whisk_no_post_substitution.
Qed.

Local Lemma zero_delta_top_type_substitution f g C :
  sub_ty f (zero_delta_top_type g C) = zero_delta_top_type g (sub f C).
Proof.
  unfold zero_delta_top_type at 1.
  rewrite subst_eqT.
  set (l := pre C (delta g 2 C) (zero_top_cell true g C)).
  set (r := pre C (delta g 2 C) (zero_top_cell false g C)).
  rewrite <- ty_of_substitution.
  change (eqT (ty_of (sub_hom f (hom_of l))) (sub f (term l)) (sub f (term r)) = zero_delta_top_type g (sub f C)).
  change (eqT (ty_of (hom_of (sub_cel f l))) (term (sub_cel f l)) (term (sub_cel f r)) = zero_delta_top_type g (sub f C)).
  unfold l,r.
  rewrite !zero_sub_pre by discriminate.
  rewrite !zero_top_cell_substitution, absolute_positive_delta_substitution.
  reflexivity.
Qed.

Local Definition zero_delta_top_seed g C :=
  let a := id_ob C in let e := idt (Hom (Some ([C],C)) g []) a in
  reflT (cell To g (maps [C] C) a a) e.

Local Definition zero_delta_top_carried g C :=
  let P := parallel_sg g 2 C in let es := entries P in
  let σ := zero_delta_args g C in
  let A := cell Eq g (wk_ty 2 (absolute_parallel_first_ty g 1 C)) (var 1) (var 0) in
  carried self_pull Last es (atom_of A [Some 1]) σ (gens P)
    (lifts P σ (sg_mor P)) (one_mor Last es σ) (zero_delta_top_seed g C).

Local Lemma zero_delta_top_template g :
  g <= 1 ->
  derivable [] (j_tm [star] (zero_delta_top_carried g (var 0)) (zero_delta_top_type g (var 0))).
Proof.
  assert (empty : derivable [] (j_ctx []))
    by (eapply derive; [apply r_empty|constructor]).
  destruct g as [|[|g]]; intro valid; try lia.
  all: apply (run_sound [] 60 [] _ empty); vm_compute; reflexivity.
Qed.

Definition zero_delta_top_comparison g C :=
  sub (at_ [C]) (zero_delta_top_carried g (var 0)).

Lemma zero_delta_top_comparison_typed Sigma Gamma g C :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  derivable Sigma (j_tm Gamma (zero_delta_top_comparison g C) (zero_delta_top_type g C)).
Proof.
  intros checked gap Ct.
  pose proof (derivable_registry_extension [] Sigma _ (zero_delta_top_template g gap)) as templ.
  assert (args : derivable Sigma (j_sub Gamma [C] [star])).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ templ)|].
    apply arguments_ext_iff. split; [|exact Ct].
    apply arguments_empty_iff. exact (term_context _ _ _ _ Ct). }
  pose proof (substitute_complete_term Sigma checked _ _ _ _ _ args templ) as image.
  unfold zero_delta_top_comparison.
  replace (zero_delta_top_type g C) with (sub_ty (at_ [C]) (zero_delta_top_type g (var 0))).
  - exact image.
  - rewrite zero_delta_top_type_substitution. reflexivity.
Qed.
