(* A map over N that is identified with the map of an object equality
   has inverse data over N. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping
  IdentityPullbackComparison Presupposition RunSound SignatureScope SubstitutionJudgment TermFormation.
Import ListNotations.

Local Definition inverse_parameters := [star; star; Inv1 (var 0) (var 1)].

Definition slice_inverse E B c :=
  gencoh inverse_parameters (mapT (var 1) (var 0)) [E; B; c].

Definition slice_composition_projection A B C N f g p q r forward_over backward_over :=
  let fg := thenm A B C f g in
  let gr := thenm B C N g r in
  glue (mH A N) [thenm A C N fg r; thenm A B N f gr; thenm A B N f q; p]
    [(0, 1, assoc3 A B C N f g r);
     (1, 2, wh A B N f gr q backward_over);
     (2, 3, forward_over)] 0 3.

Definition slice_triangle_type A B N f g p q forward_over backward_over triangle :=
  let fg := thenm A B A f g in
  let one := id_ob A in
  let source := thenm A A N fg p in
  let middle := thenm A A N one p in
  let whiskered := term (postc (Cel (Hm A A fg one) triangle) N p) in
  let transported := glue (mH A N) [source; middle; p]
    [(0, 1, whiskered); (1, 2, unit_l A N p)] 0 2 in
  eqq A N source p transported
    (slice_composition_projection A B A N f g p q p forward_over backward_over).

Section Templates.
Local Abbreviation E := (var 0).
Local Abbreviation B := (var 1).
Local Abbreviation N := (var 2).
Local Abbreviation c := (var 3).
Local Abbreviation m := (var 4).
Local Abbreviation d := (var 5).
Local Abbreviation q := (var 6).
Local Abbreviation p := (var 7).
Local Abbreviation projection := (var 8).
Local Abbreviation u := (slice_inverse E B c).

Local Definition slice_parameters :=
  [star; star; star; Inv1 E B; mapT E B; Inv2 E B m c;
   mapT B N; mapT E N; eqm E N (thenm E B N m q) p].

Local Definition slice_inverse_projection_type := eqm B N (thenm B E N u p) q.
Local Definition slice_section_type := eqm E E (thenm E B E m u) (id_ob E).
Local Definition slice_retraction_type := eqm B B (thenm B E B u m) (id_ob B).

Local Definition slice_witness T total pulled base object_equality forward map_equality
    pull_projection projection comparison :=
  gencoh slice_parameters T [total; pulled; base; object_equality; forward; map_equality;
    pull_projection; projection; comparison].
Local Abbreviation slice_template_witness T := (slice_witness T E B N c m d q p projection).
Local Definition inverse_projection_template := slice_template_witness slice_inverse_projection_type.
Local Definition section_template := slice_template_witness slice_section_type.
Local Definition retraction_template := slice_template_witness slice_retraction_type.
Local Definition section_over_template_type :=
  slice_triangle_type E B N m u p q projection inverse_projection_template section_template.
Local Definition retraction_over_template_type :=
  slice_triangle_type B E N u m q p inverse_projection_template projection retraction_template.
End Templates.

Definition slice_inverse_projection := slice_witness slice_inverse_projection_type.
Definition slice_section := slice_witness slice_section_type.
Definition slice_retraction := slice_witness slice_retraction_type.
Definition slice_section_over := slice_witness section_over_template_type.
Definition slice_retraction_over := slice_witness retraction_over_template_type.

Record slice_inverse_data Σ Γ E B N c m d q p forward_over : Prop := {
  slice_inverse_typed :
    derivable Σ (j_tm Γ (slice_inverse E B c) (mapT B E));
  slice_inverse_projection_typed :
    derivable Σ (j_tm Γ (slice_inverse_projection E B N c m d q p forward_over)
      (eqm B N (thenm B E N (slice_inverse E B c) p) q));
  slice_section_typed :
    derivable Σ (j_tm Γ (slice_section E B N c m d q p forward_over)
      (eqm E E (thenm E B E m (slice_inverse E B c)) (id_ob E)));
  slice_retraction_typed :
    derivable Σ (j_tm Γ (slice_retraction E B N c m d q p forward_over)
      (eqm B B (thenm B E B (slice_inverse E B c) m) (id_ob B)));
  slice_section_over_typed :
    derivable Σ (j_tm Γ (slice_section_over E B N c m d q p forward_over)
      (slice_triangle_type E B N m (slice_inverse E B c) p q forward_over
        (slice_inverse_projection E B N c m d q p forward_over)
        (slice_section E B N c m d q p forward_over)));
  slice_retraction_over_typed :
    derivable Σ (j_tm Γ (slice_retraction_over E B N c m d q p forward_over)
      (slice_triangle_type B E N (slice_inverse E B c) m q p
        (slice_inverse_projection E B N c m d q p forward_over) forward_over
        (slice_retraction E B N c m d q p forward_over)))
}.

Local Lemma checked_template_context D :
  Check.run [] 80 [] (j_ctx (tel_ctx D)) = Check.fine -> derivable [] (j_ctx (tel_ctx D)).
Proof.
  apply (run_sound [] 80 []). eapply derive; [apply r_empty|constructor].
Qed.

Local Lemma checked_template_typed Σ Γ D T args :
  derivable [] (j_ctx (tel_ctx D)) ->
  Check.run [] 80 (tel_ctx D) (j_ty (tel_ctx D) (lower_ty (length D) T)) = Check.fine ->
  Decide.coherent_b 20 (tel_ctx D) (lower_ty (length D) T) = true ->
  derivable Σ (j_args Γ (rev args) (tel_ctx D)) ->
  derivable Σ (j_tm Γ (gencoh D T args) ((lower_ty (length D) T)[^ rev args])).
Proof.
  intros context formed coherent arguments.
  assert (template : derivable Σ (j_ty (tel_ctx D) (lower_ty (length D) T))).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    exact (run_sound [] 80 (tel_ctx D) _ context formed). }
  apply reflexivity_apply_coherence.
  - exact template.
  - now apply (coherent_b_sound 20).
  - apply substitution_iff. split; [exact (type_context _ _ _ template)|exact arguments].
Qed.

(* The instantiated triangles are large pastings. Cast the typed instance by
   VM conversion to retain their displayed form without unfolding each face by hand. *)
Local Ltac apply_checked_template context T arguments :=
  lazymatch goal with |- ?result =>
    exact ((checked_template_typed _ _ _ T _ context
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) arguments) <: result)
  end.

Theorem slice_inverse_map_typed Σ Γ E B c :
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ c (Inv1 E B)) ->
  derivable Σ (j_tm Γ (slice_inverse E B c) (mapT B E)).
Proof.
  intros total pulled object_equality.
  assert (context : derivable Σ (j_ctx Γ)) by (eapply term_context; exact total).
  assert (args : derivable Σ (j_args Γ (rev [E; B; c]) (tel_ctx inverse_parameters))).
  { repeat (apply arguments_ext_iff; split; [|assumption]). now apply arguments_empty_iff. }
  pose proof (checked_template_context inverse_parameters ltac:(vm_compute; reflexivity)) as inverse_context.
  apply_checked_template inverse_context (mapT (var 1) (var 0)) args.
Qed.

Theorem slice_inverse_data_typed Σ Γ E B N c m d q p forward_over :
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ N star) ->
  derivable Σ (j_tm Γ c (Inv1 E B)) ->
  derivable Σ (j_tm Γ m (mapT E B)) ->
  derivable Σ (j_tm Γ d (Inv2 E B m c)) ->
  derivable Σ (j_tm Γ q (mapT B N)) ->
  derivable Σ (j_tm Γ p (mapT E N)) ->
  derivable Σ (j_tm Γ forward_over (eqm E N (thenm E B N m q) p)) ->
  slice_inverse_data Σ Γ E B N c m d q p forward_over.
Proof.
  intros total pulled base object_equality forward underlying_map pull_projection projection over.
  assert (context : derivable Σ (j_ctx Γ)) by (eapply term_context; exact total).
  assert (args : derivable Σ (j_args Γ
    (rev [E; B; N; c; m; d; q; p; forward_over]) (tel_ctx slice_parameters))).
  { repeat (apply arguments_ext_iff; split; [|assumption]). now apply arguments_empty_iff. }
  pose proof (checked_template_context slice_parameters ltac:(vm_compute; reflexivity)) as slice_context.
  constructor.
  - exact (slice_inverse_map_typed Σ Γ E B c total pulled object_equality).
  - apply_checked_template slice_context slice_inverse_projection_type args.
  - apply_checked_template slice_context slice_section_type args.
  - apply_checked_template slice_context slice_retraction_type args.
  - apply_checked_template slice_context section_over_template_type args.
  - apply_checked_template slice_context retraction_over_template_type args.
Qed.

Theorem itself_identity_pullback_slice_typed Σ Γ N F :
  definitions_ok Σ ->
  family_shape N F ->
  derivable Σ (j_tm Γ (val_total (itself N F)) star) ->
  Forall (derivable Σ) (families_ok Γ (family_data N F)) ->
  let w := itself N F in
  let w' := pulled N (id_ob N) N F in
  let E := val_total w in let B := val_total w' in
  let p := val_map w in let q := val_map w' in
  slice_inverse_data Σ Γ E B N (fst (self_pull E N p)) (self_m E N p)
    (snd (self_pull E N p)) q p (identity_pullback_forward_over E N p).
Proof.
  intros registry shape total parts w w' E B p q.
  destruct (checked_family_projection_typed Σ Γ registry N F shape total parts) as [base projection].
  pose proof (identity_pullback_comparison_typed Σ Γ E N p registry total base projection)
    as comparison.
  destruct comparison.
  now apply slice_inverse_data_typed.
Qed.
