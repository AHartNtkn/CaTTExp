(* Naturality of the directed comparison in a unary cell cone. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import CompleteSubstitution ConePartsSubstitution ConeSubstitution
  PasteSubstitution Presupposition PullConeSubstitution RunSound SourceSubstitution
  StructureSourceSubstitution SubstitutionJudgment TermFormation.
From CaTTExp.Facts Require Import UnaryArrowTransport.
From CaTTExp.Derived Require Import FibrationCommaTyping UnaryCellConeComparisons UnaryDirectedTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition cone_part g X W a b r j := part_at (cell_sg g 1 X) [r; b; a; W] j.
Local Definition first_type g X W a b r U t k :=
  eqm W X (carried_ (cone_part g X W a b r 1) [k; U]) (thenm W U X k t).
Local Definition second_type g X W a b r U t s k h1 :=
  eqm W X (carried_ (cone_part g X W a b r 2) [h1; k; t; U]) (thenm W U X k s).

Definition cone_moved_arrow g X W a b r U t s k h1 h2 :=
  let A := thenm W U X k t in let B := thenm W U X k s in
  let D1 := cone_part g X W a b r 1 in let D2 := cone_part g X W a b r 2 in
  let e1 := [k; U] in let e2 := [h1; k; t; U] in
  move_unary_arrow g W X a b A B (map_span W X (carried_ D1 e1) A a h1 (drop_ D1 e1))
    (map_span W X (carried_ D2 e2) B b h2 (drop_ D2 e2)) r.

Definition cone_moved_arrow_type g X W a b r U t s k h1 h2 :=
  unary_arrow_eq g W X (thenm W U X k t) (thenm W U X k s)
    (carried_ (cone_part g X W a b r 3) [h2; h1; k; s; t; U])
    (cone_moved_arrow g X W a b r U t s k h1 h2).

Local Definition unary_cone_prefix X :=
  Sg Last [field (maps [v 1] (wk 2 X)) [Some 1]; field (maps [v 0] (wk 1 X)) [Some 1]; carrier].

Local Definition normal_point g X W a b r :=
  let D1 := cone_part g X W a b r 1 in let D2 := cone_part g X W a b r 2 in
  let D3 := cone_part g X W a b r 3 in
  let k := id_ob W in let h1 := carried_one D1 in let h2 := carried_one D2 in
  let e1 := [k; W] in let e2 := [h1; k; a; W] in let e3 := [h2; h1; k; b; a; W] in
  move_point g W X a b r (carried_ D1 e1) h1 (drop_ D1 e1) (drop_one D1)
    (carried_ D2 e2) h2 (drop_ D2 e2) (drop_one D2) (carried_ D3 e3) (carried_one D3).

Definition natural_cone_moved_arrow g X W a b r U t s k h1 h2 :=
  let w := wk 6 in
  con (ordinary_motive (eMor (unary_cone_prefix X) [b; a; W]))
    (cone_moved_arrow_type g (w X) (w W) (w a) (w b) (w r) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (normal_point g X W a b r) [h2; h1; k; s; t; U].

Local Lemma cone_part_substitution f g X W a b r j :
  g <= 1 -> 0 < j < 4 ->
  cone_part_substituted f (cone_part g X W a b r j)
    (cone_part g (sub f X) (sub f W) (sub f a) (sub f b) (sub f r) j).
Proof.
  intros gap j_inside. unfold cone_part.
  rewrite <- UnaryCellConeComparisons.unary_cell_signature_substitution.
  change [sub f r; sub f b; sub f a; sub f W] with (sub_args f [r; b; a; W]).
  apply PullConeSubstitution.part_at_carrier_cone_substitution.
  - now apply UnaryCellConeComparisons.unary_cell_cone_shape.
  - rewrite FibrationCommaTyping.unary_cell_signature_shape. reflexivity.
  - now rewrite FibrationCommaTyping.unary_cell_signature_shape.
Qed.

Local Lemma first_type_substitution f g X W a b r U t k :
  g <= 1 -> sub_ty f (first_type g X W a b r U t k) =
  first_type g (sub f X) (sub f W) (sub f a) (sub f b) (sub f r) (sub f U) (sub f t) (sub f k).
Proof.
  intro gap. unfold first_type. rewrite subst_eqm, subst_thenm.
  rewrite (carried_substitution _ _ _ (cone_part_substitution f g X W a b r 1 gap ltac:(lia))).
  reflexivity.
Qed.

Local Lemma second_type_substitution f g X W a b r U t s k h1 :
  g <= 1 -> sub_ty f (second_type g X W a b r U t s k h1) =
  second_type g (sub f X) (sub f W) (sub f a) (sub f b) (sub f r) (sub f U) (sub f t) (sub f s) (sub f k) (sub f h1).
Proof.
  intro gap. unfold second_type. rewrite subst_eqm, subst_thenm.
  rewrite (carried_substitution _ _ _ (cone_part_substitution f g X W a b r 2 gap ltac:(lia))).
  reflexivity.
Qed.

Local Lemma cone_moved_arrow_substitution f g X W a b r U t s k h1 h2 :
  g <= 1 -> sub f (cone_moved_arrow g X W a b r U t s k h1 h2) =
  cone_moved_arrow g (sub f X) (sub f W) (sub f a) (sub f b) (sub f r)
    (sub f U) (sub f t) (sub f s) (sub f k) (sub f h1) (sub f h2).
Proof.
  intro gap. unfold cone_moved_arrow. cbv zeta.
  rewrite move_unary_arrow_substitution, !map_span_substitution, !subst_thenm.
  pose proof (cone_part_substitution f g X W a b r 1 gap ltac:(lia)) as first.
  pose proof (cone_part_substitution f g X W a b r 2 gap ltac:(lia)) as second.
  rewrite !(carried_substitution _ _ _ first), !(carried_substitution _ _ _ second).
  rewrite (drop_substitution _ _ _ first), (drop_substitution _ _ _ second). reflexivity.
Qed.

Local Lemma cone_moved_arrow_type_substitution f g X W a b r U t s k h1 h2 :
  g <= 1 -> sub_ty f (cone_moved_arrow_type g X W a b r U t s k h1 h2) =
  cone_moved_arrow_type g (sub f X) (sub f W) (sub f a) (sub f b) (sub f r)
    (sub f U) (sub f t) (sub f s) (sub f k) (sub f h1) (sub f h2).
Proof.
  intro gap. unfold cone_moved_arrow_type, unary_arrow_eq. rewrite subst_eqT, cone_moved_arrow_substitution by exact gap.
  rewrite (carried_substitution _ _ _ (cone_part_substitution f g X W a b r 3 gap ltac:(lia))).
  unfold unary_arrow. cbn [sub_ty tr_ty]. fold sub. now rewrite !subst_thenm.
Qed.

Local Lemma normal_point_substitution f g X W a b r :
  g <= 1 -> sub f (normal_point g X W a b r) = normal_point g (sub f X) (sub f W) (sub f a) (sub f b) (sub f r).
Proof.
  intro gap. unfold normal_point. cbv zeta. rewrite move_point_substitution.
  pose proof (cone_part_substitution f g X W a b r 1 gap ltac:(lia)) as first.
  pose proof (cone_part_substitution f g X W a b r 2 gap ltac:(lia)) as second.
  pose proof (cone_part_substitution f g X W a b r 3 gap ltac:(lia)) as third.
  rewrite (carried_substitution _ _ _ first), (carried_substitution _ _ _ second), (carried_substitution _ _ _ third).
  rewrite (drop_substitution _ _ _ first), (drop_substitution _ _ _ second).
  rewrite !(drop_one_substitution _ _ _ first), !(drop_one_substitution _ _ _ second).
  cbn [sub_args map]. rewrite !(carried_one_substitution _ _ _ first), !(carried_one_substitution _ _ _ second), !(carried_one_substitution _ _ _ third).
  now rewrite subst_identity.
Qed.

Local Lemma unary_cone_prefix_substitution f X :
  sub_sg f (unary_cone_prefix X) = unary_cone_prefix (sub f X).
Proof.
  unfold unary_cone_prefix.
  change (Sg Last [field (maps [v 1] (sub (up_sub 2 f) (wk 2 X))) [Some 1];
    field (maps [v 0] (sub (up_sub 1 f) (wk 1 X))) [Some 1]; carrier] =
    Sg Last [field (maps [v 1] (wk 2 (sub f X))) [Some 1]; field (maps [v 0] (wk 1 (sub f X))) [Some 1]; carrier]).
  now rewrite !sub_wk_ambient.
Qed.

Lemma natural_cone_moved_arrow_substitution f g X W a b r U t s k h1 h2 :
  g <= 1 -> sub f (natural_cone_moved_arrow g X W a b r U t s k h1 h2) =
  natural_cone_moved_arrow g (sub f X) (sub f W) (sub f a) (sub f b) (sub f r)
    (sub f U) (sub f t) (sub f s) (sub f k) (sub f h1) (sub f h2).
Proof.
  intro gap. unfold natural_cone_moved_arrow.
  rewrite subst_mor_con, unary_cone_prefix_substitution, normal_point_substitution by exact gap.
  change (sg_size (unary_cone_prefix X) + sg_mor (unary_cone_prefix X)) with 6.
  rewrite cone_moved_arrow_type_substitution by exact gap. rewrite !sub_wk_ambient.
  reflexivity.
Qed.

Local Definition transport_parameters g :=
  [second_type g (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0);
   first_type g (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 0);
   mapT (v 6) (v 2); mapT (v 1) (v 6); mapT (v 0) (v 5); star;
   unary_arrow g (v 2) (v 3) (v 1) (v 0); mapT (v 1) (v 2); mapT (v 0) (v 1); star; star].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma cone_move_context g : g <= 1 -> derivable [] (j_ctx (transport_parameters g)).
Proof.
  intro gap. apply (run_sound [] 55 [] _ empty_context).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Local Lemma cone_move_template Σ g :
  g <= 1 ->
  derivable Σ (j_tm (transport_parameters g)
    (natural_cone_moved_arrow g (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (cone_moved_arrow_type g (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  intro gap. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  apply (run_sound [] 65 (transport_parameters g) _ (cone_move_context g gap)).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Theorem natural_cone_moved_arrow_typed Σ Γ g X W a b r U t s k h1 h2 :
  definitions_ok Σ -> g <= 1 -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ r (unary_arrow g W X a b)) -> derivable Σ (j_tm Γ U star) ->
  derivable Σ (j_tm Γ t (mapT U X)) -> derivable Σ (j_tm Γ s (mapT U X)) -> derivable Σ (j_tm Γ k (mapT W U)) ->
  derivable Σ (j_tm Γ h1 (first_type g X W a b r U t k)) ->
  derivable Σ (j_tm Γ h2 (second_type g X W a b r U t s k h1)) ->
  derivable Σ (j_tm Γ (natural_cone_moved_arrow g X W a b r U t s k h1 h2)
    (cone_moved_arrow_type g X W a b r U t s k h1 h2)).
Proof.
  intros checked gap X_typed W_typed a_typed b_typed r_typed U_typed t_typed s_typed k_typed h1_typed h2_typed.
  pose proof (cone_move_template Σ g gap) as template.
  set (args := [h2; h1; k; s; t; U; r; b; a; W; X]).
  assert (input : derivable Σ (j_sub Γ args (transport_parameters g))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    apply arguments_ext_iff. split; [|now rewrite second_type_substitution].
    apply arguments_ext_iff. split; [|now rewrite first_type_substitution].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ X_typed). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ input template) as instance.
  rewrite natural_cone_moved_arrow_substitution, cone_moved_arrow_type_substitution in instance by exact gap.
  exact instance.
Qed.
