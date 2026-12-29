(* Recover actual field objects and nested signature premises from derivations. *)
From Stdlib Require Import List PeanoNat.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Checker Require Import SliceWitnesses.
From CaTTExp.Facts Require Import OperationFreeTyping PlacesAmbientProjectionSupport
  Presupposition RenamingInduction SignaturePlacedContextSubstitution SignatureScope
  SubstitutionJudgment TypedRenaming.
Import ListNotations.

Lemma displayed_field_derivation Σ Γ es A records :
  derivable Σ (j_ctx (sg_ctx (field A records :: es) ++ Γ)) ->
  derivable Σ (j_ty (sg_ctx es ++ Γ) A).
Proof.
  change (derivable Σ (j_ctx (A :: sg_ctx es ++ Γ)) -> derivable Σ (j_ty (sg_ctx es ++ Γ) A)).
  apply TypedRenaming.context_head.
Qed.

Lemma displayed_map_objects_typed Σ Γ A :
  of_maps A -> derivable Σ (j_ty Γ A) ->
  Forall (fun X => derivable Σ (j_tm Γ X star)) (snd (base_type A) :: fst (base_type A)).
Proof.
  induction A as [|Xs Z|k g B IH t u]; intros maps typed.
  - contradiction.
  - inversion typed as [J premises row checked]; subst. inversion row; subst.
    apply Forall_map. exact (Forall_inv_tail checked).
  - inversion typed as [J premises row checked]; subst. inversion row; subst.
    exact (IH maps (Forall_inv checked)).
Qed.

Lemma displayed_map_target_typed Σ Γ A Z :
  (exists Xs, base_of (view A) = Some (Xs, Z)) ->
  derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ Z star).
Proof.
  intros [Xs based] formed.
  assert (shape : of_maps A /\ base_type A = (Xs, Z)).
  { clear formed. induction A; cbn [view base_of of_maps base_type] in *;
      [discriminate|now injection based as <- <-|now apply IHA]. }
  destruct shape as [maps shape].
  pose proof (displayed_map_objects_typed _ _ _ maps formed) as objects.
  rewrite shape in objects. exact (Forall_inv objects).
Qed.

Lemma displayed_field_objects_typed Σ Γ es A records :
  of_maps A -> derivable Σ (j_ctx (sg_ctx (field A records :: es) ++ Γ)) ->
  Forall (fun X => derivable Σ (j_tm (sg_ctx es ++ Γ) X star))
    (snd (base_type A) :: fst (base_type A)).
Proof. intros maps formed. exact (displayed_map_objects_typed Σ _ A maps
  (displayed_field_derivation Σ Γ es A records formed)). Qed.

Lemma generated_object_signature_premises Σ Γ P i A :
  derivable Σ (j_tm Γ (gen P i) A) ->
  first_or_last P /\ Forall (derivable Σ) (sg_ok Γ P).
Proof.
  intros typed.
  apply OperationFreeTyping.typed_term_rule in typed as (premises & lookup & checked).
  cbn [rule_tm] in lookup. destruct (i <? sg_size P); [|discriminate].
  injection lookup as <- _. split.
  - exact (derivable_side_holds Σ (s_signature P) (Forall_inv checked)).
  - exact (Forall_inv_tail checked).
Qed.

Lemma generated_signature_over Σ Γ P i A :
  derivable Σ (j_tm Γ (gen P i) A) ->
  signature_over Σ Γ (dir_of P) (entries P).
Proof.
  destruct P as [d es]. intros typed.
  destruct (generated_object_signature_premises Σ Γ (Sg d es) i A typed) as [placed checked].
  now constructor.
Qed.

Lemma typed_comparison_endpoints Σ Γ A t u :
  derivable Σ (j_ty Γ (eqT A t u)) ->
  let B := ty_of (last_gap (view A)) in
  derivable Σ (j_tm Γ t B) /\ derivable Σ (j_tm Γ u B).
Proof. apply typed_cell_endpoints. Qed.

Local Lemma typed_argument_member Σ Γ args T t :
  derivable Σ (j_args Γ args T) -> In t args -> exists A, derivable Σ (j_tm Γ t A).
Proof.
  revert T. induction args as [|u args IH]; intros [|A T] checked member; try contradiction.
  - inversion checked as [J ps row _]. inversion row.
  - apply arguments_ext_iff in checked as [tail head].
    destruct member as [<-|member]; [now exists (A[^ args])|now apply (IH T)].
Qed.

Local Lemma typed_coherence_arguments Σ Γ D A s B :
  derivable Σ (j_tm Γ (coh D A s) B) -> derivable Σ (j_args Γ s D).
Proof.
  intros typed.
  apply OperationFreeTyping.typed_term_rule in typed as (ps & row & checked).
  cbn [rule_tm] in row. injection row as <- _.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail checked))) as args_ok.
  now apply substitution_iff in args_ok as [_ args_ok].
Qed.

Lemma typed_coherence_argument Σ Γ t B a :
  derivable Σ (j_tm Γ t B) ->
  In a (PlacesAmbientProjectionSupport.coherence_args t) ->
  exists A, derivable Σ (j_tm Γ a A).
Proof.
  destruct t; cbn [PlacesAmbientProjectionSupport.coherence_args]; try contradiction.
  intros typed member. apply typed_coherence_arguments in typed.
  exact (typed_argument_member Σ Γ _ _ a typed member).
Qed.

Lemma typed_gencoh_argument Σ Γ D A args t B :
  derivable Σ (j_tm Γ (gencoh D A args) B) -> In t args ->
  exists T, derivable Σ (j_tm Γ t T).
Proof.
  intros checked member.
  eapply typed_coherence_argument; [exact checked|].
  change (In t (rev args)). exact (Logic.proj1 (in_rev args t) member).
Qed.

Lemma typed_right_base_source_projection Σ Γ A C q' q w B :
  right_base A C q' q w -> derivable Σ (j_tm Γ w B) ->
  exists T, derivable Σ (j_tm Γ (wk 1 q) T).
Proof.
  destruct A; cbn [right_base].
  - intros (w' & o & ->) checked. unfold based in checked.
    eapply typed_gencoh_argument; [exact checked|apply in_or_app; right; simpl; auto].
  - intros -> checked. now exists B.
  - intros (w' & o & ->) checked. unfold based in checked.
    eapply typed_gencoh_argument; [exact checked|apply in_or_app; right; simpl; auto].
Qed.

(* Postcomposition includes the given map in its outer coherence arguments.
   At dimension zero the kernel first turns it into ordinary map composition. *)
Lemma postcomposition_argument_exact H t C q :
  nth_error (displayed_coherence_args (term (postc (Cel H t) C q)))
    (postcomposition_argument_index H) = Some q.
Proof.
  destruct H as [base g [|first tail]].
  - change (nth_error (rev ([output (Hom base g []); C] ++
      (inputs (Hom base g []) ++ []) ++ [t; q])) 0 = Some q).
    rewrite !rev_app_distr. reflexivity.
  - set (H := Hom base g (first :: tail)).
    change (nth_error (rev (inputs H ++ [output H; C; q] ++ face_args H ++ [t]))
      (S (length (face_args H))) = Some q).
    rewrite (rev_app_distr (inputs H) ([output H; C; q] ++ face_args H ++ [t])).
    rewrite (rev_app_distr [output H; C; q] (face_args H ++ [t])).
    rewrite <- app_assoc, nth_error_app2, length_rev, length_app by
      (rewrite length_rev, length_app; cbn [length]; lia).
    replace (S (length (face_args H)) - (length (face_args H) + length [t])) with 0 by
      (cbn [length]; lia).
    reflexivity.
Qed.

Local Lemma postcomposition_argument H t C q :
  In q (PlacesAmbientProjectionSupport.coherence_args (term (postc (Cel H t) C q))).
Proof.
  apply (nth_error_In _ (postcomposition_argument_index H)).
  apply postcomposition_argument_exact.
Qed.

Lemma typed_followed_target_projection Σ Γ A C q' B :
  derivable Σ (j_tm Γ (term (followed A C q')) B) ->
  exists T, derivable Σ (j_tm Γ (wk 1 q') T).
Proof.
  unfold followed. intro checked.
  eapply typed_coherence_argument; [exact checked|apply postcomposition_argument].
Qed.

Lemma typed_over_source_projection Σ Γ m vis hid bz es A r w C q' q :
  entry_ok m vis hid bz (field A r :: es) (over w) ->
  derivable Σ (j_ctx (sg_ctx (over w :: field A r :: es) ++ Γ)) ->
  right_base A C q' q w ->
  exists T, derivable Σ (j_tm (sg_ctx (field A r :: es) ++ Γ) (wk 1 q) T).
Proof.
  intros placed formed right.
  assert (projection : proj_of es (target_of A) <> None) by now inversion placed.
  apply (projection_shift A r es) in projection.
  destruct (proj_of (field A r :: es) (target_of (wk_ty 1 A))) as [[p B]|]
    eqn:present; [|contradiction].
  change (derivable Σ (j_ctx (part_ty (field A r :: es) (over w) 0 ::
    sg_ctx (field A r :: es) ++ Γ))) in formed.
  apply TypedRenaming.context_head in formed.
  cbn [part_ty declared] in formed. rewrite present in formed.
  destruct (typed_comparison_endpoints _ _ _ _ _ formed) as [_ witness].
  exact (typed_right_base_source_projection _ _ _ _ _ _ _ _ right witness).
Qed.

Lemma typed_equality_projections Σ Γ es A r r' C q' q w :
  let c := followed A C q' in
  derivable Σ (j_ctx
    (sg_ctx (field (eqT (ty_of (hom_of c)) (term c) w) r' :: field A r :: es) ++ Γ)) ->
  right_base A C q' q w ->
  (exists T, derivable Σ (j_tm (sg_ctx (field A r :: es) ++ Γ) (wk 1 q) T)) /\
  (exists T, derivable Σ (j_tm (sg_ctx (field A r :: es) ++ Γ) (wk 1 q') T)).
Proof.
  intros c formed right. apply displayed_field_derivation in formed.
  destruct (typed_comparison_endpoints _ _ _ _ _ formed) as [target source].
  split.
  - exact (typed_right_base_source_projection _ _ _ _ _ _ _ _ right source).
  - exact (typed_followed_target_projection _ _ A C q' _ target).
Qed.

(* The signature premises are recovered in the actual ambient context of the
   displayed object. *)
Lemma displayed_generated_signature_over Σ Γ es A r P i :
  of_maps A ->
  derivable Σ (j_ctx (sg_ctx (field A r :: es) ++ Γ)) ->
  In (gen P i) (snd (base_type A) :: fst (base_type A)) ->
  signature_over Σ (sg_ctx es ++ Γ) (dir_of P) (entries P).
Proof.
  intros maps formed member.
  pose proof (displayed_field_objects_typed Σ Γ es A r maps formed) as objects.
  apply Forall_forall with (x := gen P i) in objects; [|exact member].
  exact (generated_signature_over _ _ P i star objects).
Qed.

Lemma typed_composite_maps Σ Γ X Y Z p q B :
  derivable Σ (j_tm Γ (thenm X Y Z p q) B) ->
  derivable Σ (j_tm Γ p (maps [X] Y)) /\ derivable Σ (j_tm Γ q (maps [Y] Z)).
Proof.
  intro checked.
  apply typed_coherence_arguments in checked.
  change (derivable Σ (j_args Γ [q; p; X; Z; Y]
    [maps [var 3] (var 2); maps [var 0] (var 2); star; star; star])) in checked.
  apply arguments_ext_iff in checked as [tail last].
  apply arguments_ext_iff in tail as [_ first].
  exact (conj first last).
Qed.

(* The two composite faces in the comma declaration expose both supplied
   maps under its carrier and two leg declarations. *)
Lemma typed_comma_maps Σ Γ flip g N X P n x i B :
  derivable Σ (j_tm Γ (gen (comma_ob_sg flip g N X P n x) i) B) ->
  exists T,
    length T = 3 /\
    derivable Σ (j_tm (T ++ Γ) (wk 3 n) (maps [wk 3 N] (wk 3 P))) /\
    derivable Σ (j_tm (T ++ Γ) (wk 3 x) (maps [wk 3 X] (wk 3 P))).
Proof.
  intros typed.
  apply generated_object_signature_premises in typed as [_ checked].
  pose proof (Forall_inv checked) as formed. clear checked.
  destruct flip.
  - set (T := [maps [var 1] (wk 2 N); maps [var 0] (wk 1 X); star]).
    change (derivable Σ (j_ctx
      (cell To g (maps [var 2] (wk 3 P))
        (thenm (var 2) (wk 3 X) (wk 3 P) (var 1) (wk 3 x))
        (thenm (var 2) (wk 3 N) (wk 3 P) (var 0) (wk 3 n)) :: T ++ Γ))) in formed.
    apply TypedRenaming.context_head in formed.
    apply typed_cell_endpoints in formed as [to_X to_N].
    apply typed_composite_maps in to_X as [_ map_x].
    apply typed_composite_maps in to_N as [_ map_n].
    exists T. exact (conj eq_refl (conj map_n map_x)).
  - set (T := [maps [var 1] (wk 2 X); maps [var 0] (wk 1 N); star]).
    change (derivable Σ (j_ctx
      (cell To g (maps [var 2] (wk 3 P))
        (thenm (var 2) (wk 3 N) (wk 3 P) (var 1) (wk 3 n))
        (thenm (var 2) (wk 3 X) (wk 3 P) (var 0) (wk 3 x)) :: T ++ Γ))) in formed.
    apply TypedRenaming.context_head in formed.
    apply typed_cell_endpoints in formed as [to_N to_X].
    apply typed_composite_maps in to_N as [_ map_n].
    apply typed_composite_maps in to_X as [_ map_x].
    exists T. exact (conj eq_refl (conj map_n map_x)).
Qed.

Lemma generated_entry_placement Σ Γ d prefix e es i B :
  derivable Σ (j_tm Γ (gen (Sg d (prefix ++ e :: es)) i) B) ->
  exists bz, entry_ok (mode_of (Sg d (prefix ++ e :: es))) [] [] bz es e.
Proof.
  intro typed. apply generated_object_signature_premises in typed as [placed _].
  destruct (first_or_last_entries _ placed) as [bz entries].
  exists bz.
  pose proof (SignaturePlacedContextSubstitution.all_entries_suffix _ _ _ _ prefix _ entries)
    as suffix.
  now inversion suffix.
Qed.

Lemma generated_star_values Σ Γ d prefix es k F G r bs i B :
  derivable Σ (j_tm Γ (gen (Sg d (prefix ++ star_cell k F G r bs :: es)) i) B) ->
  exists bz, star_term es [] bz F /\ star_term es [] bz G.
Proof.
  intro typed. apply generated_entry_placement in typed as [bz placed].
  exists bz. inversion placed; subst. now rewrite app_nil_r in *.
Qed.
