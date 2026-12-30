(* The identity lift of an invertible cell and its comparison over the base. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping FibrationSubstitution
  NamedTermSubstitution Presupposition RunSound Substitution SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import UnaryDirectedTransport UnaryInverseTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition reverse_map_equality T X a b e :=
  gencoh [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3)]
    (eqm (v 0) (v 1) (v 3) (v 2)) [T; X; a; b; e].

Local Lemma reverse_map_equality_substitution f T X a b e :
  sub f (reverse_map_equality T X a b e) =
  reverse_map_equality (sub f T) (sub f X) (sub f a) (sub f b) (sub f e).
Proof. reflexivity. Qed.

Definition identity_lift_projection (sign : sign) T X a b e :=
  match sign with Cocart => e | Cart => reverse_map_equality T X b a e end.

Definition identity_lift_arrow (side : side) T E a := idt (Hom (Some ([T], E)) (gap_at side) []) a.

Local Definition source_end (sign : sign) (x y : tm) := match sign with Cocart => x | Cart => y end.
Local Definition target_end (sign : sign) (x y : tm) := match sign with Cocart => y | Cart => x end.
Local Definition moved_base_end T E X p a := thenm T E X a p.

Local Definition identity_lift_parameters sign side :=
  let x := moved_base_end (v 0) (v 1) (v 2) (v 3) (v 4) in let y := v 5 in
  let a := source_end sign x y in let b := target_end sign x y in
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 2);
   arrv sign side (v 0) (v 2) x y; eqm (v 0) (v 2) a b;
   unary_arrow_eq (gap_at side) (v 0) (v 2) a b (arrow_from_last_gap (gap_at side) (v 0) (v 2) a b (v 7)) (v 6)].

Definition identity_lift_face_type sign side E X p T a b phi e :=
  lift_ty sign side E X p T a b phi 3 a
    (identity_lift_projection sign T X (moved_base_end T E X p a) b e) (identity_lift_arrow side T E a) (v 0) (v 0).

Definition identity_lift_face sign side E X p T a b phi e compare :=
  gencoh (identity_lift_parameters sign side)
    (identity_lift_face_type sign side (v 1) (v 2) (v 3) (v 0) (v 4) (v 5) (v 6) (v 7))
    [T; E; X; p; a; b; phi; e; compare].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Lemma identity_lift_arrow_typed Σ Γ side T E a :
  derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ a (mapT T E)) ->
  derivable Σ (j_tm Γ (identity_lift_arrow side T E a) (cellT side T E a a)).
Proof.
  intros T_typed E_typed a_typed.
  set (D := [mapT (v 1) (v 0); star; star]).
  set (C := cellT side (v 2) (v 1) (v 0) (v 0)).
  set (s := [a; E; T]).
  change (derivable Σ (j_tm Γ (coh D C s) (C[^ s]))).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 12 [] _ empty_context). destruct side; vm_compute; reflexivity. }
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 8). destruct side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ T_typed).
Qed.

Lemma identity_lift_projection_typed Σ Γ sign T X x y e :
  derivable Σ (j_tm Γ T star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ x (mapT T X)) -> derivable Σ (j_tm Γ y (mapT T X)) ->
  derivable Σ (j_tm Γ e (eqm T X (source_end sign x y) (target_end sign x y))) ->
  derivable Σ (j_tm Γ (identity_lift_projection sign T X x y e) (eqm T X x y)).
Proof.
  intros T_typed X_typed x_typed y_typed e_typed. destruct sign; [exact e_typed|].
  set (D := [eqm (v 3) (v 2) (v 1) (v 0); mapT (v 2) (v 1); mapT (v 1) (v 0); star; star]).
  set (C := eqm (v 4) (v 3) (v 1) (v 2)). set (s := [e; x; y; X; T]).
  change (derivable Σ (j_tm Γ (coh D C s) (C[^ s]))).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 15 [] _ empty_context). vm_compute. reflexivity. }
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 10). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ T_typed).
Qed.

Local Lemma identity_lift_face_type_substitution f sign side E X p T a b phi e :
  sub_ty f (identity_lift_face_type sign side E X p T a b phi e) =
  identity_lift_face_type sign side (sub f E) (sub f X) (sub f p) (sub f T) (sub f a) (sub f b) (sub f phi) (sub f e).
Proof.
  unfold identity_lift_face_type. rewrite lift_ty_substitution. unfold identity_lift_arrow, identity_lift_projection.
  rewrite subst_idt. destruct sign; [reflexivity|].
  unfold moved_base_end. now rewrite reverse_map_equality_substitution, PasteSubstitution.subst_thenm.
Qed.

Theorem identity_lift_face_typed Σ Γ sign side E X p T a b phi e compare :
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ a (mapT T E)) -> derivable Σ (j_tm Γ b (mapT T X)) ->
  let x := moved_base_end T E X p a in let f := source_end sign x b in let t := target_end sign x b in
  derivable Σ (j_tm Γ phi (arrv sign side T X x b)) -> derivable Σ (j_tm Γ e (eqm T X f t)) ->
  derivable Σ (j_tm Γ compare (unary_arrow_eq (gap_at side) T X f t (arrow_from_last_gap (gap_at side) T X f t e) phi)) ->
  derivable Σ (j_tm Γ (identity_lift_face sign side E X p T a b phi e compare)
    (identity_lift_face_type sign side E X p T a b phi e)).
Proof.
  intros E_typed X_typed T_typed p_typed a_typed b_typed x f t phi_typed e_typed compare_typed.
  set (D := tel_ctx (identity_lift_parameters sign side)).
  set (C := identity_lift_face_type sign side (v 7) (v 6) (v 5) (v 8) (v 4) (v 3) (v 2) (v 1)).
  set (s := [compare; e; phi; b; a; p; X; E; T]).
  assert (lower : lower_ty 9 (identity_lift_face_type sign side (v 1) (v 2) (v 3) (v 0) (v 4) (v 5) (v 6) (v 7)) = C).
  { unfold lower_ty. rewrite ren_ty_as_sub, identity_lift_face_type_substitution. reflexivity. }
  unfold identity_lift_face, gencoh. change (length (identity_lift_parameters sign side)) with 9.
  rewrite lower. fold D s.
  assert (instance : C[^ s] = identity_lift_face_type sign side E X p T a b phi e).
  { unfold C. rewrite identity_lift_face_type_substitution. reflexivity. }
  rewrite <- instance.
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 27 [] _ empty_context). destruct sign, side; vm_compute; reflexivity. }
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 16). destruct sign, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    unfold D, s, identity_lift_parameters. cbv beta iota zeta.
    destruct sign, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ T_typed).
Qed.
