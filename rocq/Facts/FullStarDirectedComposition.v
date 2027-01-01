(* Composition of source maps in directed comma transport (Def 19, §8). *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FullStarCommaPoint FullStarDirectedSource FamilyCommaTransportTemplate
  TransportDirectedCoherences UnaryArrowTransport.
From CaTTExp.Facts Require Import ConeSubstitution Def19FamilyBoundaryActions FibrationSubstitution
  NamedTermSubstitution PasteSubstitution Presupposition PullbackSquarePastingLaws SubstitutionJudgment.
Import ListNotations.

Definition full_star_composite_source_type v s W N S_ X d h u w z square r :=
  let flat := thenm W N S_ d h in
  let hu := thenm N S_ X h u in let hw := thenm N S_ X h w in
  let start := thenm W N X d hu in
  let start' := thenm W S_ X flat u in
  let finish := thenm W N X d hw in
  let finish' := thenm W S_ X flat w in
  let sq := glue (H1 W X) [z; start; start']
    [(0, 1, square); (1, 2, assoc W N S_ X d h u)] 0 2 in
  let arrow := full_star_comma_point_arrow v s W S_ X flat z u w sq r in
  let moved := move_oriented v s W X z finish' z finish
    (reflT (maps [W] X) z) (assoc W N S_ X d h w) arrow in
  let r' := prefix_oriented v s N S_ X h u w r in
  eqT (arrv v s W X z finish) moved
    (full_star_comma_point_arrow v s W N X d z hu hw square r').

Local Definition composite_parameters v s :=
  [star; star; star; star;
   maps [var 0] (var 1); maps [var 1] (var 2);
   maps [var 2] (var 3); maps [var 2] (var 3);
   maps [var 0] (var 3);
   eqm (var 0) (var 3) (var 8) (thenm (var 0) (var 1) (var 3) (var 4)
     (thenm (var 1) (var 2) (var 3) (var 5) (var 6)));
   oriented_map_cell To v s (var 2) (var 3) (var 6) (var 7)].

Definition full_star_composite_source v s W N S_ X d h u w z square r :=
  let i := var in
  gencoh (composite_parameters v s)
    (full_star_composite_source_type v s (i 0) (i 1) (i 2) (i 3) (i 4) (i 5)
      (i 6) (i 7) (i 8) (i 9) (i 10)) [W; N; S_; X; d; h; u; w; z; square; r].

Local Lemma composite_source_type_substitution f v s W N S_ X d h u w z square r :
  sub_ty f (full_star_composite_source_type v s W N S_ X d h u w z square r) =
  full_star_composite_source_type v s (sub f W) (sub f N) (sub f S_) (sub f X)
    (sub f d) (sub f h) (sub f u) (sub f w) (sub f z) (sub f square) (sub f r).
Proof.
  unfold full_star_composite_source_type, move_oriented, prefix_oriented. cbn zeta.
  rewrite subst_eqT.
  pose proof (f_equal term (pre_celv_substitution f v s N h S_ X u w r)) as prefix.
  change (sub f (term (pre N h (celv v s S_ X u w r))) =
    term (pre (sub f N) (sub f h) (celv v s (sub f S_) (sub f X) (sub f u) (sub f w) (sub f r)))) in prefix.
  destruct v; rewrite move_unary_arrow_substitution, !point_arrow_substitution, prefix,
    subst_glue, filler_h1_substitution, subst_reflT; cbn [sub_args map];
    rewrite !filler_assoc_substitution, !subst_thenm; reflexivity.
Qed.

Local Definition composite_template_type v s :=
  full_star_composite_source_type v s (var 10) (var 9) (var 8) (var 7)
    (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0).

Local Lemma composite_template_formed v s :
  Check.run [] 40 [] (j_ty (tel_ctx (composite_parameters v s)) (composite_template_type v s)) = Check.fine.
Proof. destruct v, s; vm_compute; reflexivity. Qed.

Local Lemma composite_template_coherent v s :
  Decide.coherent_b 30 (tel_ctx (composite_parameters v s)) (composite_template_type v s) = true.
Proof. destruct v, s; vm_compute; reflexivity. Qed.

Theorem full_star_composite_source_typed Σ Γ v s W N S_ X d h u w z square r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ N star) ->
  derivable Σ (j_tm Γ S_ star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ d (mapT W N)) -> derivable Σ (j_tm Γ h (mapT N S_)) ->
  derivable Σ (j_tm Γ u (mapT S_ X)) -> derivable Σ (j_tm Γ w (mapT S_ X)) ->
  derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ square (eqm W X z (thenm W N X d (thenm N S_ X h u)))) ->
  derivable Σ (j_tm Γ r (oriented_map_cell To v s S_ X u w)) ->
  derivable Σ (j_tm Γ (full_star_composite_source v s W N S_ X d h u w z square r)
    (full_star_composite_source_type v s W N S_ X d h u w z square r)).
Proof.
  intros W_type N_type S_type X_type d_type h_type u_type w_type z_type square_type r_type.
  set (A := composite_template_type v s).
  set (args := [r; square; z; w; u; h; d; X; S_; N; W]).
  assert (result : A[^args] = full_star_composite_source_type v s W N S_ X d h u w z square r).
  { unfold A, composite_template_type. now rewrite composite_source_type_substitution. }
  rewrite <- result.
  destruct v;
    first [change (derivable Σ (j_tm Γ (coh (tel_ctx (composite_parameters Cocart s)) A args) (A[^args])))
          |change (derivable Σ (j_tm Γ (coh (tel_ctx (composite_parameters Cart s)) A args) (A[^args])))];
    apply (checked_pasting_coherence _ _ _ _ _ 40 30).
  1,4: apply composite_template_formed.
  1,3: apply composite_template_coherent.
  all: unfold args, composite_parameters; destruct s;
    repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.

Definition full_star_endpoint_motion_type v s W X a b A B C l r q t :=
  let right := glue (H1 W X) [b; B; C] [(0, 1, r); (2, 1, q)] 0 2 in
  let left_inverse := reverse_map_equality W X a A l in
  let right_inverse := reverse_map_equality W X b B r in
  let composite_inverse := reverse_map_equality W X b C right in
  let first := move_oriented v s W X a b A B left_inverse right_inverse t in
  let twice := move_oriented v s W X A B A C (reflT (maps [W] X) A) q first in
  eqT (arrv v s W X A C)
    (move_oriented v s W X a b A C left_inverse composite_inverse t) twice.

Local Definition motion_parameters v s :=
  [star; star; maps [var 0] (var 1); maps [var 0] (var 1);
   maps [var 0] (var 1); maps [var 0] (var 1); maps [var 0] (var 1);
   eqm (var 0) (var 1) (var 2) (var 4);
   eqm (var 0) (var 1) (var 3) (var 5);
   eqm (var 0) (var 1) (var 6) (var 5);
   oriented_map_cell To v s (var 0) (var 1) (var 2) (var 3)].

Definition full_star_endpoint_motion v s W X a b A B C l r q t :=
  let i := var in
  gencoh (motion_parameters v s)
    (full_star_endpoint_motion_type v s (i 0) (i 1) (i 2) (i 3) (i 4) (i 5)
      (i 6) (i 7) (i 8) (i 9) (i 10)) [W; X; a; b; A; B; C; l; r; q; t].

Local Lemma motion_type_substitution f v s W X a b A B C l r q t :
  sub_ty f (full_star_endpoint_motion_type v s W X a b A B C l r q t) =
  full_star_endpoint_motion_type v s (sub f W) (sub f X) (sub f a) (sub f b)
    (sub f A) (sub f B) (sub f C) (sub f l) (sub f r) (sub f q) (sub f t).
Proof.
  unfold full_star_endpoint_motion_type, move_oriented. cbn zeta.
  rewrite subst_eqT.
  destruct v; rewrite !move_unary_arrow_substitution, !reverse_map_equality_substitution,
    subst_glue, filler_h1_substitution, subst_reflT; reflexivity.
Qed.

Local Definition motion_template_type v s :=
  full_star_endpoint_motion_type v s (var 10) (var 9) (var 8) (var 7)
    (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0).

Local Lemma motion_template_formed v s :
  Check.run [] 40 [] (j_ty (tel_ctx (motion_parameters v s)) (motion_template_type v s)) = Check.fine.
Proof. destruct v, s; vm_compute; reflexivity. Qed.

Local Lemma motion_template_coherent v s :
  Decide.coherent_b 30 (tel_ctx (motion_parameters v s)) (motion_template_type v s) = true.
Proof. destruct v, s; vm_compute; reflexivity. Qed.

Theorem full_star_endpoint_motion_typed Σ Γ v s W X a b A B C l r q t :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ A (mapT W X)) -> derivable Σ (j_tm Γ B (mapT W X)) ->
  derivable Σ (j_tm Γ C (mapT W X)) ->
  derivable Σ (j_tm Γ l (eqm W X a A)) -> derivable Σ (j_tm Γ r (eqm W X b B)) ->
  derivable Σ (j_tm Γ q (eqm W X C B)) ->
  derivable Σ (j_tm Γ t (oriented_map_cell To v s W X a b)) ->
  derivable Σ (j_tm Γ (full_star_endpoint_motion v s W X a b A B C l r q t)
    (full_star_endpoint_motion_type v s W X a b A B C l r q t)).
Proof.
  intros W_type X_type a_type b_type A_type B_type C_type l_type r_type q_type t_type.
  set (T := motion_template_type v s).
  set (args := [t; q; r; l; C; B; A; b; a; X; W]).
  assert (result : T[^args] = full_star_endpoint_motion_type v s W X a b A B C l r q t).
  { unfold T, motion_template_type. now rewrite motion_type_substitution. }
  rewrite <- result.
  destruct v;
    first [change (derivable Σ (j_tm Γ (coh (tel_ctx (motion_parameters Cocart s)) T args) (T[^args])))
          |change (derivable Σ (j_tm Γ (coh (tel_ctx (motion_parameters Cart s)) T args) (T[^args])))];
    apply (checked_pasting_coherence _ _ _ _ _ 40 30).
  1,4: apply motion_template_formed.
  1,3: apply motion_template_coherent.
  all: unfold args, motion_parameters; destruct s;
    repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
