(* Transport both comparison fields along a path of the original carrier. *)
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping DependentEqualityFields
  DiagonalIdentityComparison DiagonalPathComparison DiagonalPathSubstitution DiagonalRetractionPasting
  EqualityPointElimination NamedTermSubstitution PasteSubstitution PostPathReflexivity Presupposition ProductProjectionTyping
  PullbackFormation RelativeZeroFieldTransport RelativeZeroOverTransport RelativeZeroReflexiveFields RelativeTruncationNegativeOne
  RenamingSound RenamingSubstitution ResultTypeFormation SourceSubstitution SphereBridgeTyping
  StructureSourceSubstitution SubstitutionContractions TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Local Lemma sub_post rho W X D a b d h :
  sub rho (DiagonalRetractionPasting.post W X D a b d h) =
  DiagonalRetractionPasting.post (sub rho W) (sub rho X) (sub rho D) (sub rho a) (sub rho b) (sub rho d) (sub rho h).
Proof. apply DiagonalPathSubstitution.post_equation_substitution. Qed.

Local Lemma first_field_eliminator_substitution rho W X B p a b h base :
  sub rho (relative_zero_first_field_eliminator W X B p a b h base) =
  relative_zero_first_field_eliminator (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h) (sub rho base).
Proof.
  unfold relative_zero_first_field_eliminator.
  rewrite SubstitutionContractions.substitute_con_syntax.
  cbn [motive_tel tel_size sub_args map sub_motive sub_tel].
  unfold RelativeZeroFieldTransport.transport_motive, RelativeZeroFieldTransport.pm.
  rewrite relative_zero_field_type_substitution, sub_post, pull_substitution, diagonal_substitution.
  rewrite !sub_wk_ambient.
  cbn [up_sub].
  unfold sub_motive, sub_tel, RelativeZeroFieldTransport.Bpath. cbn [tr_motive tr_tel].
  reflexivity.
Qed.

Section Inner.
Context (W X B p a : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition D' := pull (wk 2 X) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 p).
Local Definition d' := diagonal (wk 2 X) (wk 2 B) (wk 2 p).
Local Definition A := mapT W X.
Local Definition F := [eq_point_type true 1 A a;A].
Local Definition C := RelativeZeroFieldTransport.transport_motive W X B p a.
Local Definition local_path := DiagonalRetractionPasting.post (wk 2 W) (wk 2 X) D'
  (wk 2 a) (var 1) d' (var 0).
Local Definition R := relative_zero_over_type (wk 1 (wk 2 W)) (wk 1 (wk 2 X)) (wk 1 (wk 2 B))
  (wk 1 (wk 2 p)) (wk 1 (wk 2 a)) (var 2) (wk 1 local_path) (var 0).
Local Definition chosen e0 := relative_zero_first_field_eliminator (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
  (wk 2 a) (var 1) (var 0) (wk 2 e0).

Local Lemma chosen_instance b h e0 :
  sub (at_ [h;b]) (chosen e0) = relative_zero_first_field_eliminator W X B p a b h e0.
Proof.
  unfold chosen. rewrite first_field_eliminator_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [h;b]).
Qed.

Local Lemma over_instance b h e0 :
  R[^ [e0;h;b]] = relative_zero_over_type W X B p a b (DiagonalRetractionPasting.post W X D a b d h) e0.
Proof.
  unfold R. rewrite !wk_add, relative_zero_over_type_substitution.
  cbn [Nat.add].
  rewrite !(SourceSubstitution.subst_args_cancel_wk [e0;h;b]).
  unfold local_path. rewrite wk_as_sub, sub_tm_comp with (h := at_ [h;b]).
  - rewrite sub_post. unfold D', d', D, d.
    rewrite pull_substitution, diagonal_substitution.
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [h;b]).
  - reflexivity.
Qed.

Definition carrier_fields_base : tm * tm :=
  let start := thenm W X D a d in
  let refl_start := reflT (mapT W D) start in
  let reflected := DiagonalRetractionPasting.post W X D a a d (reflT A a) in
  let beta := post_path_reflexivity W X D a d in
  relative_zero_transported_fields W X B p a a refl_start reflected
    (reverse_path_comparison W D start start reflected refl_start beta)
    (relative_zero_reflexive_comparison W X B p a) (relative_zero_reflexive_over W X B p a).

Definition relative_zero_seeded_fields b h e0 r0 : tm * tm :=
  let beta := conb (ordinary_motive (ePt true 1 A a)) C e0 in
  (sub (at_ [h;b]) (chosen e0),
    dependent_equality_second true 1 A a C R (chosen e0) 1 e0 beta r0 b h).

Theorem carrier_fields_base_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  let (e0,r0) := carrier_fields_base in
  derivable Sigma (j_tm Gamma e0
    (relative_zero_field_type W X B p a a
      (DiagonalRetractionPasting.post W X D a a d (reflT A a)))) /\
  derivable Sigma (j_tm Gamma r0
    (relative_zero_over_type W X B p a a
      (DiagonalRetractionPasting.post W X D a a d (reflT A a)) e0)).
Proof.
  intros checked W_type X_type B_type p_type a_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  fold D in D_type. fold D d in d_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type D_type a_type d_type) as start_type.
  pose proof (reflexive_unary_map_typed _ _ _ _ _ W_type D_type start_type) as za_type.
  pose proof (post_path_reflexivity_typed _ _ _ _ _ _ _ W_type X_type D_type a_type d_type) as posted_refl.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked posted_refl))) as [post_reflected _].
  pose proof (reverse_path_comparison_typed _ _ _ _ _ _ _ _ _
    W_type D_type start_type start_type post_reflected za_type posted_refl) as reversed.
  destruct (relative_zero_reflexive_fields_typed W X B p a Sigma Gamma
    checked W_type X_type B_type p_type a_type) as [ref_field ref_over].
  unfold carrier_fields_base.
  exact (relative_zero_transported_fields_typed W X B p a a _ Sigma Gamma _ _ _ _
    checked W_type X_type B_type p_type a_type a_type za_type post_reflected reversed ref_field ref_over).
Qed.

Theorem relative_zero_seeded_fields_typed Sigma Gamma b h e0 r0 :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma e0
    (relative_zero_field_type W X B p a a
      (DiagonalRetractionPasting.post W X D a a d (reflT A a)))) ->
  derivable Sigma (j_tm Gamma r0
    (relative_zero_over_type W X B p a a
      (DiagonalRetractionPasting.post W X D a a d (reflT A a)) e0)) ->
  let z := DiagonalRetractionPasting.post W X D a b d h in
  let (e,r) := relative_zero_seeded_fields b h e0 r0 in derivable Sigma (j_tm Gamma e (relative_zero_field_type W X B p a b z)) /\
    derivable Sigma (j_tm Gamma r (relative_zero_over_type W X B p a b z e)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type e0_type r0_type z.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked a_type)) as A_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  fold D in D_type. fold D d in d_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|apply Nat.le_refl]. }
  pose proof (equality_point_argument_action Sigma Gamma true 1 A a b h
    checked A_type a_type gap b_type h_type) as action.
  destruct action as [frame _]. fold F in frame.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame a_type) as a'.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame D_type) as D''.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame d_type) as d''.
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame e0_type) as e0'.
  pose proof (variable_derivable Sigma (F ++ Gamma) 1 A frame eq_refl) as local_b.
  pose proof (variable_derivable Sigma (F ++ Gamma) 0 (eq_point_type true 1 A a) frame eq_refl) as local_h.
  unfold eq_point_type at 1 in local_h.
  change (derivable Sigma (j_tm (F ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 a)) (var 1)))) in local_h.
  rewrite wk_ty_plus, wk_add in local_h.
  cbn [F length] in W', X', B', p', a', D'', d'', e0'.
  assert (D_shift : wk 2 D = D').
  { unfold D, D'. now rewrite wk_as_sub, pull_substitution, <- !wk_as_sub. }
  assert (d_shift : wk 2 d = d').
  { unfold d, d'. now rewrite wk_as_sub, diagonal_substitution, <- !wk_as_sub. }
  change (derivable Sigma (j_tm (F ++ Gamma) (wk 2 D) star)) in D''.
  change (derivable Sigma (j_tm (F ++ Gamma) (wk 2 d) (mapT (wk 2 X) (wk 2 D)))) in d''.
  rewrite D_shift in D''. rewrite d_shift, D_shift in d''.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked W' X' D'' a' local_b local_h d'') as local_z.
  change (derivable Sigma (j_tm (F ++ Gamma) local_path
    (eqm (wk 2 W) D' (thenm (wk 2 W) (wk 2 X) D' (wk 2 a) d')
      (thenm (wk 2 W) (wk 2 X) D' (var 1) d')))) in local_z.
  unfold wk_ty in e0'.
  rewrite ren_ty_as_sub, relative_zero_field_type_substitution, sub_post, subst_reflT in e0'.
  unfold D, d in e0'.
  rewrite
    pull_substitution, diagonal_substitution, <- !wk_as_sub in e0'.
  assert (H : sub_ty (fun i => var (2 + i)) (mapT W X) = mapT (wk 2 W) (wk 2 X)).
  { rewrite !wk_as_sub. reflexivity. }
  unfold A in e0'. rewrite H in e0'.
  pose proof (relative_zero_first_field_eliminator_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 a) Sigma (F ++ Gamma) (var 1) (var 0) (wk 2 e0) checked W' X' B' p' a' local_b local_h e0')
    as chosen_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked chosen_type)) as C_type.
  pose proof (relative_zero_over_motive_formed _ _ _ _ _ _ _ _ _ checked W' X' B' p' a' local_b local_z) as R_type.
  change (derivable Sigma (j_ty (C :: F ++ Gamma) R)) in R_type.
  pose proof (equality_point_elimination_beta_typed Sigma Gamma true 1 A a C e0
    A_type a_type gap C_type) as beta.
  assert (C_cell : derivable Sigma (j_side (s_cells C))).
  { eapply derive; [apply r_side|constructor]. discriminate. }
  specialize (beta C_cell).
  unfold eq_point_data, C in beta.
  rewrite RelativeZeroFieldTransport.path_motive_specialize in beta.
  specialize (beta e0_type).
  set (point := refl (inverse_hom 1 A) a) in *.
  assert (C0_gap : derivable Sigma (j_side (s_gap Eq 1 (C[^ [point;a]])))).
  { unfold C. rewrite RelativeZeroFieldTransport.path_motive_specialize.
    eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  assert (e0_at : derivable Sigma (j_tm Gamma e0 (C[^ [point;a]]))).
  { unfold C. rewrite RelativeZeroFieldTransport.path_motive_specialize. exact e0_type. }
  assert (beta_at : derivable Sigma
    (j_tm Gamma (conb (ordinary_motive (ePt true 1 A a)) C e0)
      (cell Eq 1 (C[^ [point;a]]) (sub (at_ [point;a]) (chosen e0)) e0))).
  { unfold C. rewrite RelativeZeroFieldTransport.path_motive_specialize, chosen_instance. exact beta. }
  assert (r0_at : derivable Sigma (j_tm Gamma r0 (R[^ [e0;point;a]]))).
  { rewrite over_instance. exact r0_type. }
  set (proof_beta := conb (ordinary_motive (ePt true 1 A a)) C e0) in *.
  destruct (dependent_equality_fields_typed true 1 A a C R (chosen e0)
    Sigma Gamma b h 1 e0 proof_beta r0 checked A_type a_type gap b_type h_type C_type R_type
    ltac:(discriminate) chosen_type C0_gap e0_at beta_at r0_at) as [first second].
  unfold relative_zero_seeded_fields. cbv zeta.
  split.
  - unfold C in first. rewrite RelativeZeroFieldTransport.path_motive_specialize in first. exact first.
  - rewrite over_instance in second. exact second.
Qed.
Definition relative_zero_carrier_fields b h :=
  let '(e0,r0) := carrier_fields_base in relative_zero_seeded_fields b h e0 r0.

Theorem relative_zero_carrier_fields_typed Sigma Gamma b h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  let z := DiagonalRetractionPasting.post W X D a b d h in
  let (e,r) := relative_zero_carrier_fields b h in derivable Sigma (j_tm Gamma e (relative_zero_field_type W X B p a b z)) /\
    derivable Sigma (j_tm Gamma r (relative_zero_over_type W X B p a b z e)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type z.
  pose proof (carrier_fields_base_typed Sigma Gamma checked W_type X_type B_type p_type a_type)
    as base.
  unfold relative_zero_carrier_fields.
  destruct carrier_fields_base as [e0 r0]. destruct base as [e0_type r0_type].
  exact (relative_zero_seeded_fields_typed Sigma Gamma b h e0 r0
    checked W_type X_type B_type p_type a_type b_type h_type e0_type r0_type).
Qed.

Theorem relative_zero_fields_from_carrier_path Sigma Gamma b h :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  let z := DiagonalRetractionPasting.post W X D a b d h in
  exists e r, derivable Sigma (j_tm Gamma e (relative_zero_field_type W X B p a b z)) /\
    derivable Sigma (j_tm Gamma r (relative_zero_over_type W X B p a b z e)).
Proof.
  intros checked W_type X_type B_type p_type a_type b_type h_type z.
  destruct (relative_zero_carrier_fields b h) as [e r] eqn:fields.
  exists e,r.
  pose proof (relative_zero_carrier_fields_typed Sigma Gamma b h
    checked W_type X_type B_type p_type a_type b_type h_type) as typed.
  now rewrite fields in typed.
Qed.
End Inner.

Lemma relative_zero_seeded_fields_substitution rho W X B p a b h e0 r0 :
  let before := relative_zero_seeded_fields W X B p a b h e0 r0 in
  (sub rho (fst before), sub rho (snd before)) =
  relative_zero_seeded_fields (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (sub rho a) (sub rho b) (sub rho h) (sub rho e0) (sub rho r0).
Proof.
  unfold relative_zero_seeded_fields. cbv zeta. cbn [fst snd].
  rewrite (subst_instantiated_source rho [h;b]), dependent_equality_second_substitution.
  cbn [sub_args map length].
  assert (chosen_action : sub (up_sub 2 rho) (chosen W X B p a e0) =
    chosen (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a) (sub rho e0)).
  { unfold chosen. rewrite first_field_eliminator_substitution, !sub_wk_ambient. reflexivity. }
  rewrite !chosen_action.
  assert (C_action : sub_ty (up_sub 2 rho) (C W X B p a) =
    C (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a)).
  { exact (relative_zero_transport_motive_substitution W X B p a rho). }
  assert (local_path_action : sub (up_sub 2 rho) (local_path W X B p a) =
    local_path (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a)).
  { unfold local_path, D', d'. rewrite sub_post, pull_substitution, diagonal_substitution, !sub_wk_ambient.
    reflexivity. }
  assert (R_action : sub_ty (up_sub 1 (up_sub 2 rho)) (R W X B p a) =
    R (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a)).
  { unfold R. rewrite relative_zero_over_type_substitution, !sub_wk_ambient, local_path_action.
    reflexivity. }
  rewrite C_action, R_action.
  rewrite SubstitutionContractions.substitute_conb_syntax.
  change (sub_motive rho (ordinary_motive (ePt true 1 (mapT W X) a))) with
    (ordinary_motive (ePt true 1 (mapT (sub rho W) (sub rho X)) (sub rho a))).
  cbn [motive_tel tel_size].
  now rewrite C_action.
Qed.

Theorem relative_zero_raw_to_fields Sigma Gamma X B p s equations :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma s (fst (trunc_over 2 X B p))) ->
  Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 2 X B p) s) ->
  let D := pull X X B p p in let d := diagonal X B p in
  let P := pull_sg X X D d d in let W := gen P 0 in
  let a := gen P 1 in let b := gen P 2 in let z := gen P 3 in
  exists e r, derivable Sigma (j_tm Gamma e (relative_zero_field_type W X B p a b z)) /\
    derivable Sigma (j_tm Gamma r (relative_zero_over_type W X B p a b z e)).
Proof.
  intros checked X_type B_type p_type s_type witnesses D d P W a b z.
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type B_type p_type p_type) as D_type.
  pose proof (diagonal_typed _ _ _ _ _ checked X_type B_type p_type) as d_type.
  fold D in D_type. fold D d in d_type.
  cbn [trunc_over diagonals fst snd] in s_type, witnesses.
  inversion witnesses as [|c A rest types c_type remaining]; subst.
  destruct (negative_one_projection_fields Sigma Gamma X D d s c
    checked X_type D_type d_type s_type c_type) as (h & eta & h_type & eta_type).
  pose proof (pull_typed _ _ _ _ _ _ _ checked X_type X_type D_type d_type d_type) as W_type.
  pose proof (pull_first_projection_typed _ _ _ _ _ _ _ checked X_type X_type D_type d_type d_type) as a_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked X_type X_type D_type d_type d_type) as [b_type z_type].
  fold P W a b z in W_type, a_type, b_type, z_type.
  destruct (relative_zero_fields_from_carrier_path W X B p a Sigma Gamma b h
    checked W_type X_type B_type p_type a_type b_type h_type) as (field & over & field_type & over_type).
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked
    W_type X_type D_type a_type b_type h_type d_type) as h'_type.
  exact (relative_zero_fields_transport_typed W X B p a b
    (DiagonalRetractionPasting.post W X D a b d h) Sigma Gamma z eta field over
    checked W_type X_type B_type p_type a_type b_type h'_type z_type eta_type field_type over_type).
Qed.


Lemma carrier_fields_base_substitution rho W X B p a :
  let pair := carrier_fields_base W X B p a in
  (sub rho (fst pair), sub rho (snd pair)) =
  carrier_fields_base (sub rho W) (sub rho X) (sub rho B) (sub rho p) (sub rho a).
Proof.
  unfold carrier_fields_base. cbn zeta.
  rewrite relative_zero_transported_fields_substitution,
    relative_zero_reflexive_comparison_substitution, relative_zero_reflexive_over_substitution.
  unfold reverse_path_comparison, post_path_reflexivity.
  repeat (rewrite !subst_gencoh; cbn [sub_args map]).
  rewrite !sub_post, !subst_reflT.
  unfold A, D, d.
  change (sub_ty rho (mapT W (pull X X B p p)))
    with (mapT (sub rho W) (sub rho (pull X X B p p))).
  change (sub_ty rho (mapT W X)) with (mapT (sub rho W) (sub rho X)).
  rewrite !subst_thenm, !pull_substitution, !diagonal_substitution.
  reflexivity.
Qed.
