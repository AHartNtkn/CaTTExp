(* Formation of the signature of the core and typing of its inclusion. *)
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import ArrowIntervalFormation BinaryPostcompositionTyping
  CommaObjectFormation ContractionReflexivityTyping Equality FiniteSubstitution
  JudgmentPresentations PlacesAmbientPlacement
  PlacesAmbientSyntax Presupposition ProductComparisonTyping ProductProjectionTyping
  RenamingSound ResidualFormation ScopeReflection SideChecks Substitution SubstitutionJudgment TensorFormation
  TermFormation TypedRenaming.
Import ListNotations.

Local Definition core_inverse X := maps [times X I_] (tensor X I_).

Local Definition core_left_inverse X k :=
  let P := times X I_ in let T := tensor X I_ in
  eqT (maps [P] P) (thenm P T P k (can X I_)) (id_ob P).

Local Definition core_right_inverse X k :=
  let P := times X I_ in let T := tensor X I_ in let m := gen (tensor_sg X I_) 1 in
  let k' := thenm T P T (can X I_) k in
  eqT (maps [X; I_] T) (term (postc (map_cel [X; I_] T m) T k')) m.

Local Definition core_fields Y :=
  [core_right_inverse (var 4) (var 1); core_left_inverse (var 3) (var 1);
   core_inverse (var 2); core_inverse (var 1); maps [var 0] (wk 1 Y); star].

Local Definition core_entries Y :=
  [field (core_right_inverse (var 4) (var 1)) [Some 1; None];
   field (core_left_inverse (var 3) (var 1)) [Some 1];
   field (core_inverse (var 2)) [Some 1]; field (core_inverse (var 1)) [Some 1];
   field (maps [var 0] (wk 1 Y)) [Some 1]; carrier].

Local Lemma core_signature_template_shape : core_sg (var 0) = Sg Last (core_entries (var 0)).
Proof. apply eqsg_eq. vm_compute. reflexivity. Qed.

Local Lemma core_template_instance Y : sub_sg (at_ [Y]) (core_sg (var 0)) = core_sg Y.
Proof.
  exact (f_equal (fun t => match t with gen P _ => P | _ => Sg Last [] end)
    (core_ambient_substitution (at_ [Y]) (var 0))).
Qed.

Local Lemma core_signature_shape Y : core_sg Y = Sg Last (core_entries Y).
Proof.
  rewrite <- core_template_instance at 1. rewrite core_signature_template_shape.
  transitivity (Sg Last
    [field (sub_ty (up_sub 5 (at_ [Y])) (core_right_inverse (var 4) (var 1))) [Some 1; None];
     field (sub_ty (up_sub 4 (at_ [Y])) (core_left_inverse (var 3) (var 1))) [Some 1];
     field (sub_ty (up_sub 3 (at_ [Y])) (core_inverse (var 2))) [Some 1];
     field (sub_ty (up_sub 2 (at_ [Y])) (core_inverse (var 1))) [Some 1];
     field (maps [var 0] (wk 1 Y)) [Some 1]; carrier]); [reflexivity|].
  repeat rewrite substitute_protected_type by (apply check_ty_scope_sound; vm_compute; reflexivity).
  reflexivity.
Qed.

Local Lemma core_fields_shape Y : sg_ctx (entries (core_sg Y)) = core_fields Y.
Proof. rewrite core_signature_shape. reflexivity. Qed.

Local Lemma core_generators_shape Y : gens (core_sg Y) =
  [gen (core_sg Y) 5; gen (core_sg Y) 4; gen (core_sg Y) 3;
   gen (core_sg Y) 2; incl Y; core Y].
Proof.
  unfold gens. replace (sg_size (core_sg Y)) with 6
    by (rewrite core_signature_shape; reflexivity).
  reflexivity.
Qed.

Local Lemma core_signature_template_placed : first_or_last (core_sg (var 0)).
Proof. apply (side_b_at_sound 60 (s_signature (core_sg (var 0)))). vm_compute. reflexivity. Qed.

Local Lemma core_signature_placed Y : first_or_last (core_sg Y).
Proof.
  rewrite <- core_template_instance. now apply first_or_last_ambient_substitution, core_signature_template_placed.
Qed.

Section Typing.
Context (Σ : list opaque) (registry : definitions_ok Σ).
Local Abbreviation holds := (derivable Σ).

Local Lemma core_products Γ X :
  holds (j_tm Γ X star) ->
  holds (j_tm Γ I_ star) /\
  holds (j_tm Γ (times X I_) star) /\
  holds (j_tm Γ (tensor X I_) star) /\
  holds (j_tm Γ (can X I_) (maps [tensor X I_] (times X I_))).
Proof.
  intros object_typed.
  destruct (free_arrow_typed Σ Γ (term_context Σ Γ X star object_typed)) as [interval _].
  split; [exact interval|]. split; [now apply times_typed|].
  split; [now apply tensor_typed|now apply can_typed].
Qed.

Local Lemma core_inverse_formed Γ X : holds (j_tm Γ X star) -> holds (j_ty Γ (core_inverse X)).
Proof.
  intros typed. destruct (core_products Γ X typed) as (_ & cartesian & tensor_object & _).
  apply maps_formation_iff. split; [exact (term_context Σ Γ X star typed)|].
  split; [exact tensor_object|now constructor].
Qed.

Local Lemma core_left_inverse_formed Γ X k :
  holds (j_tm Γ X star) -> holds (j_tm Γ k (core_inverse X)) ->
  holds (j_ty Γ (core_left_inverse X k)).
Proof.
  intros typed inverse. destruct (core_products Γ X typed) as (_ & cartesian & tensor_object & comparison).
  apply reflexivity_cell_formation.
  - apply maps_formation_iff. split; [exact (term_context Σ Γ X star typed)|].
    split; [exact cartesian|now constructor].
  - now apply thenm_typed.
  - now apply object_identity_typed.
  - split; [discriminate|apply Nat.le_refl].
Qed.

Local Lemma core_right_inverse_formed Γ X k :
  holds (j_tm Γ X star) -> holds (j_tm Γ k (core_inverse X)) ->
  holds (j_ty Γ (core_right_inverse X k)).
Proof.
  intros typed inverse.
  destruct (core_products Γ X typed) as (interval & cartesian & tensor_object & comparison).
  assert (generator : holds (j_tm Γ (gen (tensor_sg X I_) 1) (maps [X; I_] (tensor X I_))))
    by now apply tensor_generator_typed.
  apply reflexivity_cell_formation.
  - apply maps_formation_iff. split; [exact (term_context Σ Γ X star typed)|].
    split; [exact tensor_object|now repeat constructor].
  - apply binary_postcomposition_typed; try assumption. now apply thenm_typed.
  - exact generator.
  - split; [discriminate|apply Nat.le_refl].
Qed.

Local Lemma core_fields_formed Γ Y :
  holds (j_tm Γ Y star) -> holds (j_ctx (core_fields Y ++ Γ)).
Proof.
  intros Y_typed. unfold core_fields.
  assert (carrier : holds (j_ctx (star :: Γ))).
  { apply reflexivity_context_extend. eapply derive; [apply r_star|].
    constructor; [exact (term_context Σ Γ Y star Y_typed)|constructor]. }
  set (C := maps [var 0] (wk 1 Y) :: star :: Γ).
  assert (first_fields : holds (j_ctx C)).
  { apply reflexivity_context_extend, maps_formation_iff. split; [exact carrier|].
    split.
    - exact (weaken_typed_term_aligned Σ Γ [star] Y star registry carrier Y_typed).
    - constructor; [exact (variable_derivable Σ _ 0 star carrier eq_refl)|constructor]. }
  assert (left_map : holds (j_ctx (core_inverse (var 1) :: C))).
  { apply reflexivity_context_extend, core_inverse_formed.
    exact (variable_derivable Σ _ 1 star first_fields eq_refl). }
  assert (right_map : holds (j_ctx (core_inverse (var 2) :: core_inverse (var 1) :: C))).
  { apply reflexivity_context_extend, core_inverse_formed.
    exact (variable_derivable Σ _ 2 star left_map eq_refl). }
  set (D := core_left_inverse (var 3) (var 1) :: core_inverse (var 2) :: core_inverse (var 1) :: C).
  assert (left_cell : holds (j_ctx D)).
  { apply reflexivity_context_extend, core_left_inverse_formed.
    - exact (variable_derivable Σ _ 3 star right_map eq_refl).
    - exact (variable_derivable Σ _ 1 (core_inverse (var 1)) right_map eq_refl). }
  apply reflexivity_context_extend, core_right_inverse_formed.
  - exact (variable_derivable Σ _ 4 star left_cell eq_refl).
  - exact (variable_derivable Σ _ 1 (core_inverse (var 2)) left_cell eq_refl).
Qed.

Theorem core_signature_formed Γ Y : holds (j_tm Γ Y star) ->
  last_signature_over Σ Γ (entries (core_sg Y)).
Proof.
  intros typed. constructor.
  - change (first_or_last (core_sg Y)). apply core_signature_placed.
  - rewrite core_signature_shape. change (Forall holds [j_ctx (core_fields Y ++ Γ)]).
    constructor; [now apply core_fields_formed|constructor].
Qed.

Local Lemma core_generators_typed Γ Y : holds (j_tm Γ Y star) ->
  holds (j_args Γ (gens (core_sg Y)) (core_fields Y)).
Proof.
  intros typed. pose proof (generated_structure_typed Σ Γ Last _ (core_signature_formed Γ Y typed)) as generators.
  now rewrite core_fields_shape in generators.
Qed.

Local Lemma core_object_and_inclusion Γ Y : holds (j_tm Γ Y star) ->
  holds (j_tm Γ (core Y) star) /\ holds (j_tm Γ (incl Y) (maps [core Y] Y)).
Proof.
  intros typed. pose proof (core_generators_typed Γ Y typed) as generators.
  rewrite core_generators_shape in generators.
  unfold core_fields in generators. do 4 (apply arguments_ext_iff in generators as [generators _]).
  apply arguments_ext_iff in generators as [object inclusion].
  apply arguments_ext_iff in object as [_ object]. split; [exact object|].
  change (holds (j_tm Γ (incl Y) (maps [core Y] ((wk 1 Y)[! [core Y]])))) in inclusion.
  now rewrite drop_object_weaken in inclusion.
Qed.

Theorem core_typed Γ Y : holds (j_tm Γ Y star) -> holds (j_tm Γ (core Y) star).
Proof. intros typed. exact (Logic.proj1 (core_object_and_inclusion Γ Y typed)). Qed.

Theorem incl_typed Γ Y : holds (j_tm Γ Y star) -> holds (j_tm Γ (incl Y) (maps [core Y] Y)).
Proof. intros typed. exact (Logic.proj2 (core_object_and_inclusion Γ Y typed)). Qed.
End Typing.

(* These four declarations depend on the carrier and, for the equations,
   one inverse map. The inclusion field is absent from each compact type. *)
Local Lemma core_field_arguments A n ρ f g :
  scoped_ty n A -> (forall i, i < n -> f (ρ i) = g (ρ i)) ->
  sub_ty f (ren_ty ρ A) = sub_ty g (ren_ty ρ A).
Proof.
  intros scope same. rewrite ren_ty_as_sub.
  rewrite (sub_ty_comp A _ f (fun i => f (ρ i))) by reflexivity.
  rewrite (sub_ty_comp A _ g (fun i => g (ρ i))) by reflexivity.
  now apply (sub_ty_agree A n).
Qed.

Local Lemma core_inverse_arguments C p q :
  (core_inverse (var 1))[^ [p; C]] = (core_inverse (var 1))[^ [q; C]].
Proof.
  assert (renamed : core_inverse (var 1) = ren_ty (fun _ => 1) (core_inverse (var 0))).
  { apply eqty_eq. vm_compute. reflexivity. }
  rewrite renamed. apply (core_field_arguments _ 1).
  - apply check_ty_scope_sound. vm_compute. reflexivity.
  - reflexivity.
Qed.

Local Lemma core_second_inverse_arguments C p q x :
  (core_inverse (var 2))[^ [x; p; C]] = (core_inverse (var 2))[^ [x; q; C]].
Proof.
  assert (renamed : core_inverse (var 2) = ren_ty (fun _ => 2) (core_inverse (var 0))).
  { apply eqty_eq. vm_compute. reflexivity. }
  rewrite renamed. apply (core_field_arguments _ 1).
  - apply check_ty_scope_sound. vm_compute. reflexivity.
  - reflexivity.
Qed.

Local Lemma core_left_inverse_arguments C p q x y :
  (core_left_inverse (var 3) (var 1))[^ [y; x; p; C]] =
  (core_left_inverse (var 3) (var 1))[^ [y; x; q; C]].
Proof.
  assert (renamed : core_left_inverse (var 3) (var 1) =
    ren_ty (fun i => if i =? 0 then 1 else 3) (core_left_inverse (var 1) (var 0))).
  { apply eqty_eq. vm_compute. reflexivity. }
  rewrite renamed. apply (core_field_arguments _ 2).
  - apply check_ty_scope_sound. vm_compute. reflexivity.
  - intros []; reflexivity.
Qed.

Local Lemma core_right_inverse_arguments C p q x y z :
  (core_right_inverse (var 4) (var 1))[^ [z; y; x; p; C]] =
  (core_right_inverse (var 4) (var 1))[^ [z; y; x; q; C]].
Proof.
  assert (renamed : core_right_inverse (var 4) (var 1) =
    ren_ty (fun i => if i =? 0 then 1 else 4) (core_right_inverse (var 1) (var 0))).
  { apply eqty_eq. vm_compute. reflexivity. }
  rewrite renamed. apply (core_field_arguments _ 2).
  - apply check_ty_scope_sound. vm_compute. reflexivity.
  - intros []; reflexivity.
Qed.

Local Lemma core_replace_inclusion Σ Γ X Y C p q x y z w :
  derivable Σ (j_args Γ [w; z; y; x; p; C] (core_fields X)) ->
  derivable Σ (j_tm Γ q (maps [C] Y)) ->
  derivable Σ (j_args Γ [w; z; y; x; q; C] (core_fields Y)).
Proof.
  unfold core_fields. rewrite !arguments_ext_iff.
  intros [[[[[carrier _] left_map] right_map] left_cell] right_cell] inclusion.
  refine (conj (conj (conj (conj (conj carrier _) _) _) _) _).
  - change (derivable Σ (j_tm Γ q (maps [C] ((wk 1 Y)[! [C]])))).
    now rewrite drop_object_weaken.
  - now rewrite <- (core_inverse_arguments C p q).
  - now rewrite <- (core_second_inverse_arguments C p q x).
  - now rewrite <- (core_left_inverse_arguments C p q x y).
  - now rewrite <- (core_right_inverse_arguments C p q x y z).
Qed.

Local Lemma core_lift_row Σ Γ Y C p x y z w :
  rule_tm Σ Γ (lft (core_sg Y) [w; z; y; x; p; C] 0) =
    Some ((j_side (s_signature (core_sg Y)) :: sg_ok Γ (core_sg Y)) ++
      [j_args Γ [w; z; y; x; p; C] (core_fields Y)], maps [C] (core Y)).
Proof. unfold core. rewrite core_signature_shape. reflexivity. Qed.

Theorem core_map_typed Σ Γ X Y f :
  definitions_ok Σ -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ f (maps [X] Y)) ->
  derivable Σ (j_tm Γ (core_map X Y f) (maps [core X] (core Y))).
Proof.
  intros registry X_typed Y_typed f_typed.
  pose proof (core_signature_formed Σ registry Γ Y Y_typed) as target_signature.
  pose proof (core_generators_typed Σ registry Γ X X_typed) as source_arguments.
  rewrite core_generators_shape in source_arguments.
  assert (inclusion : derivable Σ (j_tm Γ (thenm (core X) X Y (incl X) f) (maps [core X] Y))).
  { apply thenm_typed; try assumption; [now apply core_typed|now apply incl_typed]. }
  unfold core_map. fold (core X). fold (incl X).
  eapply derive; [apply r_tm, core_lift_row|].
  apply Forall_app. split.
  - now apply signature_over_iff in target_signature.
  - constructor; [eapply core_replace_inclusion; eassumption|constructor].
Qed.
