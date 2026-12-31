(* Expressing a directed map as a map with an interval input. *)
From Stdlib Require Import Lia Lists.List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowFormation ArrowIntervalFormation ArrowMapShape
  Presupposition ResidualFormation ResultTypeFormation.
Import ListNotations.

Definition directed_family_endpoint left right X (b : bool) m :=
  term (at_end (the_I (length left)) b (Cel (arr_hom left right X []) m)).

Lemma directed_endpoint_type left right X b :
  ty_of (arr_end (length left) (arr_hom left right X []) b) = maps (left ++ right) X.
Proof. unfold arr_end. now rewrite arrow_endpoint_map_shape. Qed.

Theorem directed_map_cylinder_typed Σ Γ left right X p q r :
  definitions_ok Σ ->
  Forall (fun S => derivable Σ (j_tm Γ S star)) (left ++ right) ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (maps (left ++ right) X)) ->
  derivable Σ (j_tm Γ q (maps (left ++ right) X)) ->
  derivable Σ (j_tm Γ r (cell To (length left) (maps (left ++ right) X) p q)) ->
  let cyl := arr left right X [] p q r 0 in
  let T := maps (left ++ right) X in
  derivable Σ (j_tm Γ cyl (maps (left ++ I_ :: right) X)) /\
  derivable Σ (j_tm Γ (arr left right X [] p q r 1)
    (eqT T (directed_family_endpoint left right X false cyl) p)) /\
  derivable Σ (j_tm Γ (arr left right X [] p q r 2)
    (eqT T (directed_family_endpoint left right X true cyl) q)).
Proof.
  intros checked sources target p_type q_type r_type cyl T.
  pose proof (term_context Σ _ _ _ target) as ctx.
  pose proof (Logic.proj1 (free_arrow_typed Σ Γ ctx)) as interval.
  assert (H_type : derivable Σ (j_ty Γ (ty_of (arr_hom left right X [])))).
  { change (derivable Σ (j_ty Γ (maps (left ++ I_ :: right) X))).
    apply Forall_app in sources as [left_types right_types].
    apply maps_formation_iff. repeat split; try assumption.
    apply Forall_app. split; [exact left_types|now constructor]. }
  assert (part_typed : forall i, i < 4 ->
    derivable Σ (j_tm Γ (arr left right X [] p q r i)
      (arr_part left right X [] p q r i cyl
        (arr left right X [] p q r 1) (arr left right X [] p q r 2)))).
  { intros i small.
    eapply derive with (ps :=
      [j_ty Γ (ty_of (arr_hom left right X []));
       j_tm Γ p (ty_of (arr_end (length left) (arr_hom left right X []) false));
       j_tm Γ q (ty_of (arr_end (length left) (arr_hom left right X []) true));
       j_tm Γ r (ty_of (tens (the_I (length left)) (arr_hom left right X []) p q))]).
    - apply r_term. cbn [term_row_holds]. now split.
    - rewrite !directed_endpoint_type, arrow_tensor_map_shape.
      repeat constructor; assumption. }
  pose proof (part_typed 0 ltac:(lia)) as body.
  pose proof (part_typed 1 ltac:(lia)) as start.
  pose proof (part_typed 2 ltac:(lia)) as finish.
  cbn [arr_part] in body, start, finish.
  rewrite directed_endpoint_type in start, finish.
  exact (conj body (conj start finish)).
Qed.

Theorem cylinder_directed_map_typed Σ Γ left right X m p q k0 k1 :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ m (maps (left ++ I_ :: right) X)) ->
  let T := maps (left ++ right) X in
  derivable Σ (j_tm Γ p T) -> derivable Σ (j_tm Γ q T) ->
  derivable Σ (j_tm Γ k0 (eqT T (directed_family_endpoint left right X false m) p)) ->
  derivable Σ (j_tm Γ k1 (eqT T (directed_family_endpoint left right X true m) q)) ->
  derivable Σ (j_tm Γ
    (arrow_move (the_I (length left)) (Cel (arr_hom left right X []) m) p k0 q k1)
    (cell To (length left) T p q)).
Proof.
  intros checked cyl T p_type q_type k0_type k1_type.
  pose proof (Logic.proj2 (term_presupposition Σ _ _ _ checked cyl)) as formed.
  pose proof (arrow_move_typed Σ Γ left right X [] m p k0 q k1) as move.
  cbn zeta in move.
  rewrite !directed_endpoint_type, arrow_tensor_map_shape in move.
  exact (move checked formed cyl p_type q_type k0_type k1_type).
Qed.
