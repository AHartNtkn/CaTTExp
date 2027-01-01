(* Pasting and cancellation of the paths in the rebased right return. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping DirectedArrowEquality Presupposition RunSound PullbackSquarePastingLaws SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation paste := directed_arrow_equality_chain.
Definition forward_paste A x1 x2 y0 y1 y2 out1 middle mid1 mid2 :=
  glue (view A) [x1;x2;y0;y1;y2] [(0,1,out1);(1,2,middle);(2,3,mid1);(3,4,mid2)] 0 4.
Definition goal_paths variance side W X a b x0 x1 x2 y0 y1 y2 y3 y4 y x
    out0 out1 mid1 mid2 back1 back2 back3 ret :=
  let join := paste variance side W X a b in
  (join x0 x2 x (join x0 x1 x2 out0 out1) ret,
   join y0 y1 y mid1 (join y1 y2 y mid2 (join y2 y3 y back1 (join y3 y4 y back2 back3)))).
Local Definition params variance side :=
  let A := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  let routes := goal_paths variance side (v 0) (v 1) (v 2) (v 3)
    (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13)
    (v 14) (v 15) (v 17) (v 18) (v 19) (v 20) (v 21) (v 23) in
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); A; A; A; A; A; A; A; A; A; A;
   eqT A (v 4) (v 5); eqT A (v 5) (v 6); eqT A (v 6) (v 7); eqT A (v 7) (v 8);
   eqT A (v 8) (v 9); eqT A (v 9) (v 10); eqT A (v 10) (v 11); eqT A (v 11) (v 12);
   eqT A (v 4) (v 13); eqT A (v 6) (v 13); eqT A (v 7) (v 12); eqT A (v 5) (v 9);
   eqT (eqT A (v 4) (v 13)) (v 22) (fst routes);
   eqT (eqT A (v 7) (v 12)) (snd routes) (v 24);
   eqT (eqT A (v 5) (v 9)) (v 25) (forward_paste A (v 5) (v 6) (v 7) (v 8) (v 9) (v 15) (v 16) (v 17) (v 18))].
Definition return_paste_type variance side W X a b x0 x1 x2 y0 (y1 : tm) y2 y3 y4 y x
    out0 middle back1 back2 back3 left ret vret expanded :=
  let A := arrv variance side W X a b in
  let join := paste variance side W X a b in
  let reverse_move := glue (view A) [x0;x1;y2;y3;y4]
    [(0,1,out0);(1,2,expanded);(2,3,back1);(3,4,back2)] 0 4 in
  let rebased := glue (view A) [x0;x;y4;y] [(0,1,left);(0,2,reverse_move);(2,3,back3)] 1 3 in
  let normalized := glue (view A) [x2;x;y] [(0,1,ret);(0,2,join x2 y0 y middle vret)] 1 2 in
  eqT (eqT A x y) rebased normalized.
Local Definition abstract_type variance side := return_paste_type variance side
  (v 28) (v 27) (v 26) (v 25) (v 24) (v 23) (v 22) (v 21) (v 20) (v 19) (v 18) (v 17)
  (v 16) (v 15) (v 14) (v 12) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3).
Local Definition core_params variance side :=
  let A := arrv variance side (v 0) (v 1) (v 2) (v 3) in
  let join := paste variance side (v 0) (v 1) (v 2) (v 3) in
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); A; A; A;
   eqT A (v 4) (v 5); eqT A (v 5) (v 6); eqT A (v 4) (v 6);
   eqT (eqT A (v 4) (v 6)) (v 9) (join (v 4) (v 5) (v 6) (v 7) (v 8))].
Definition core_type variance side W X a b x2 x y ret r moved :=
  let A := arrv variance side W X a b in
  eqT (eqT A x y) (glue (view A) [x2;x;y] [(0,1,ret);(0,2,moved)] 1 2) r.
Local Definition core_generic variance side := core_type variance side
  (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1).

Local Lemma return_paste_context variance side :
  derivable [] (j_ctx (tel_ctx (params variance side))).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 120 [] _ empty). destruct variance, side; vm_compute; reflexivity.
Qed.

Local Lemma return_paste_template variance side :
  derivable [] (j_ty (tel_ctx (params variance side)) (abstract_type variance side)).
Proof.
  pose proof (return_paste_context variance side) as formed.
  apply (run_sound [] 120 _ _ formed).
  destruct variance, side.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Definition return_paste variance side W X a b x0 x1 x2 y0 y1 y2 y3 y4 y x
    out0 out1 middle mid1 mid2 back1 back2 back3 left ret vret expanded left_compare right_compare transport_compare :=
  coh (tel_ctx (params variance side)) (abstract_type variance side)
    [transport_compare;right_compare;left_compare;expanded;vret;ret;left;back3;back2;back1;mid2;mid1;middle;out1;out0;
     x;y;y4;y3;y2;y1;y0;x2;x1;x0;b;a;X;W].

Theorem return_paste_typed Sigma Gamma variance side W X a b x0 x1 x2 y0 y1 y2 y3 y4 y x
    out0 out1 middle mid1 mid2 back1 back2 back3 left ret vret expanded left_compare right_compare transport_compare :
  let A := arrv variance side W X a b in
  let routes := goal_paths variance side W X a b x0 x1 x2 y0 y1 y2 y3 y4 y x
    out0 out1 mid1 mid2 back1 back2 back3 ret in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma x0 A) -> derivable Sigma (j_tm Gamma x1 A) ->
  derivable Sigma (j_tm Gamma x2 A) -> derivable Sigma (j_tm Gamma y0 A) ->
  derivable Sigma (j_tm Gamma y1 A) -> derivable Sigma (j_tm Gamma y2 A) ->
  derivable Sigma (j_tm Gamma y3 A) -> derivable Sigma (j_tm Gamma y4 A) ->
  derivable Sigma (j_tm Gamma y A) -> derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma out0 (eqT A x0 x1)) -> derivable Sigma (j_tm Gamma out1 (eqT A x1 x2)) ->
  derivable Sigma (j_tm Gamma middle (eqT A x2 y0)) -> derivable Sigma (j_tm Gamma mid1 (eqT A y0 y1)) ->
  derivable Sigma (j_tm Gamma mid2 (eqT A y1 y2)) -> derivable Sigma (j_tm Gamma back1 (eqT A y2 y3)) ->
  derivable Sigma (j_tm Gamma back2 (eqT A y3 y4)) -> derivable Sigma (j_tm Gamma back3 (eqT A y4 y)) ->
  derivable Sigma (j_tm Gamma left (eqT A x0 x)) -> derivable Sigma (j_tm Gamma ret (eqT A x2 x)) ->
  derivable Sigma (j_tm Gamma vret (eqT A y0 y)) -> derivable Sigma (j_tm Gamma expanded (eqT A x1 y2)) ->
  derivable Sigma (j_tm Gamma left_compare (eqT (eqT A x0 x) left (fst routes))) ->
  derivable Sigma (j_tm Gamma right_compare (eqT (eqT A y0 y) (snd routes) vret)) ->
  derivable Sigma (j_tm Gamma transport_compare
    (eqT (eqT A x1 y2) expanded (forward_paste A x1 x2 y0 y1 y2 out1 middle mid1 mid2))) ->
  derivable Sigma (j_tm Gamma
    (return_paste variance side W X a b x0 x1 x2 y0 y1 y2 y3 y4 y x out0 out1 middle mid1 mid2 back1 back2 back3
      left ret vret expanded left_compare right_compare transport_compare)
    (return_paste_type variance side W X a b x0 x1 x2 y0 y1 y2 y3 y4 y x out0 middle back1 back2 back3
      left ret vret expanded)).
Proof.
  intros A routes W_type X_type a_type b_type x0_type x1_type x2_type y0_type y1_type y2_type y3_type y4_type y_type x_type
    out0_type out1_type middle_type mid1_type mid2_type back1_type back2_type back3_type left_type ret_type vret_type
    expanded_type left_compare_type right_compare_type transport_compare_type.
  set (D := tel_ctx (params variance side)).
  set (T := abstract_type variance side).
  set (args := [transport_compare;right_compare;left_compare;expanded;vret;ret;left;back3;back2;back1;mid2;mid1;middle;out1;out0;
     x;y;y4;y3;y2;y1;y0;x2;x1;x0;b;a;X;W]).
  replace (return_paste_type variance side W X a b x0 x1 x2 y0 y1 y2 y3 y4 y x out0 middle back1 back2 back3
    left ret vret expanded) with (T[^ args]) by (destruct variance, side; lazy; reflexivity).
  change (derivable Sigma (j_tm Gamma (coh D T args) (T[^ args]))).
  assert (formed : derivable Sigma (j_ty D T)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension. exact (return_paste_template variance side). }
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 95). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Definition cancel_return_paste variance side W X a b x2 x y ret r moved naturality :=
  coh (tel_ctx (core_params variance side)) (core_generic variance side)
    [naturality;moved;r;ret;y;x;x2;b;a;X;W].
Theorem cancel_return_paste_typed Sigma Gamma variance side W X a b x2 x y ret r moved naturality :
  let A := arrv variance side W X a b in
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) -> derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma x2 A) -> derivable Sigma (j_tm Gamma x A) -> derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma ret (eqT A x2 x)) -> derivable Sigma (j_tm Gamma r (eqT A x y)) ->
  derivable Sigma (j_tm Gamma moved (eqT A x2 y)) ->
  derivable Sigma (j_tm Gamma naturality
    (eqT (eqT A x2 y) moved (paste variance side W X a b x2 x y ret r))) ->
  derivable Sigma (j_tm Gamma (cancel_return_paste variance side W X a b x2 x y ret r moved naturality)
    (core_type variance side W X a b x2 x y ret r moved)).
Proof.
  intros A W_type X_type a_type b_type x2_type x_type y_type ret_type r_type moved_type naturality_type.
  set (D := tel_ctx (core_params variance side)).
  set (T := core_generic variance side).
  set (args := [naturality;moved;r;ret;y;x;x2;b;a;X;W]).
  replace (core_type variance side W X a b x2 x y ret r moved) with (T[^ args])
    by (destruct variance, side; lazy; reflexivity).
  change (derivable Sigma (j_tm Gamma (coh D T args) (T[^ args]))).
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma D T args 110 95).
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; vm_compute; reflexivity.
  - destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
