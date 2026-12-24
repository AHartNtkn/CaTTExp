(* Ordinary induction transports the two membership witnesses when the
   displayed family arrow changes by a path. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.CellsTyped Core.FibData Core.Subst Core.ContractInduction Core.InductionEvery Core.Telescope
  Core.UniverseDeclarations Core.UniverseClosureChecking
  Core.UniverseFamilyMaps Core.UniverseEquivalences Core.UniverseMembership
  Core.UniverseAvailability Core.UniverseDeclaredRepresentations.
Import ListNotations.

Local Abbreviation K := (head declaration_name).
Local Abbreviation T := (declaration_table []).
Local Abbreviation cell := (@rule declaration_name).
Local Abbreviation v := (@var K).
Local Definition parameters := relabel_ctx include_fill family_map_parameters.
Local Definition carrier := relabel_tm include_fill (representations (ids 6)).
Local Definition projection := relabel_tm include_fill (representation_projection (ids 6)).
Local Definition family_args (f : Tm K) := subs [v 0; v 1; f; v 3; v 4; v 5].
Local Definition data (f : Tm K) := [subst_tm carrier (family_args f); v 1;
  subst_tm projection (family_args f)].
Local Definition comparison_type f := member_type 0 (subs (data f)).
Local Definition arrow_type f c := member_type 1 (subs (data f ++ [c])).
Local Definition initial := extend parameters (comparison_type (v 2)).
Local Definition H : Ty K := ob 0 1.
Local Definition path_type i := eqv H (v 2) (v i).
Local Definition motive := comparison_type (v 7).
Definition membership_transport_comparison_context := extend (extend initial H) (path_type 7).
Definition membership_transport_comparison :=
  ind cell initial H (v 2) motive false (sub_extend (ids 9) (v 6)).

Theorem membership_transport_comparison_ok :
  ok_tm K T membership_transport_comparison_context
    membership_transport_comparison (comparison_type (v 7)).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition at_centre := subs (map v (seq 0 7) ++ [v 2; refl_ cell H (v 2)]).
Local Definition centre_comparison := subst_tm membership_transport_comparison at_centre.
Definition membership_transport_comparison_beta :=
  J_comp cell initial H (v 2) motive (ids 7) (v 6).

Local Lemma initial_ok : ok_ctx K T initial.
Proof.
  apply (check_ctx_sound K T (check_premises K T 60)
    (check_premises_sound K T 60)).
  vm_compute. reflexivity.
Qed.

Local Lemma family_arrow_type_ok : ok_ty K T initial H.
Proof. apply ok_arr; [reflexivity|constructor|apply ok_var; reflexivity..]. Qed.

Local Lemma motive_ok : ok_ty K T (motive_ctx initial H (v 2)) motive.
Proof.
  apply (check_ty_sound K T (check_premises K T 60)
    (check_premises_sound K T 60)).
  vm_compute. reflexivity.
Qed.

Theorem membership_transport_comparison_beta_ok :
  ok_tm K T initial membership_transport_comparison_beta
    (eqv (comparison_type (v 2)) centre_comparison (v 6)).
Proof.
  change (ok_tm K T initial
    (J_comp cell initial H (v 2) motive (ids 7) (v 6))
    (eqv (subst_ty (at_refl cell initial H (v 2) motive) (ids 7))
      (J cell initial H (v 2) motive (ids 7) (v 6)
        (subst_tm (v 2) (ids 7)) (subst_tm (refl_ cell H (v 2)) (ids 7))) (v 6))).
  apply (J_comp_ok cell T).
  - apply (kernel_globular declaration_eqb declaration_eqb_sound).
  - apply declaration_table_refl.
  - exact initial_ok.
  - exact family_arrow_type_ok.
  - apply ok_var. reflexivity.
  - reflexivity.
  - exact motive_ok.
  - reflexivity.
  - reflexivity.
  - exact (ids_into K T initial initial (fun _ _ h => h) initial_ok).
  - apply ok_var. reflexivity.
Qed.

Print Assumptions membership_transport_comparison_ok.
Print Assumptions membership_transport_comparison_beta_ok.

Local Definition initial_arrow := extend initial (arrow_type (v 2) (v 6)).
Definition transported_membership_comparison :=
  subst_tm membership_transport_comparison (subs (map v (seq 0 7) ++ [v 8; v 9])).
Definition transported_membership_arrow_type := arrow_type (v 8) transported_membership_comparison.
Local Definition image_before :=
  subst_tm (relabel_tm include_fill (Fill.Im (var 0) (var 1) (var 2))) (subs (data (v 2))).
Local Definition image_projection_before :=
  subst_tm (relabel_tm include_fill (Fill.im_projection (var 0) (var 1) (var 2)))
    (subs (data (v 2))).

Local Definition comparison_shape := eqv star (v 0) (v 1).
Local Definition arrow_shape : Ty K := ob 0 1.
Local Definition as_arrow i := arrow_of cell star (v 0) (v 1) (v i).
Local Definition transfer_context :=
  ctx_of [star; star; comparison_shape; comparison_shape; eqv comparison_shape (v 2) (v 3);
    arrow_shape; eqv arrow_shape (as_arrow 3) (v 5)].
Local Definition transfer_type := eqv arrow_shape (as_arrow 2) (v 5).
Local Definition transfer_arrow := coh_ cell transfer_context transfer_type (ids 7).
Local Lemma transfer_arrow_ok : ok_tm K T transfer_context transfer_arrow transfer_type.
Proof. refine (snd (checks_sound K T 30 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition transfer_arguments :=
  subs [image_before; v 1; centre_comparison; v 6; membership_transport_comparison_beta;
     image_projection_before; v 7].
Local Definition centre_arrow := subst_tm transfer_arrow transfer_arguments.
Local Lemma original_membership_arrow_type_ok : ok_ty K T initial (arrow_type (v 2) (v 6)).
Proof.
  apply (check_ty_sound K T (check_premises K T 60) (check_premises_sound K T 60)).
  vm_compute. reflexivity.
Qed.
Local Lemma initial_with_arrow_ok : ok_ctx K T initial_arrow.
Proof. constructor; [exact initial_ok|exact original_membership_arrow_type_ok]. Qed.
Local Lemma initial_centre_comparison_ok :
  ok_tm K T initial centre_comparison (comparison_type (v 2)).
Proof.
  pose proof (typed_type K T _ _ _ initial_ok membership_transport_comparison_beta_ok) as d.
  inversion d; assumption.
Qed.
Local Lemma image_before_ok : ok_tm K T initial image_before star.
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma image_projection_before_ok :
  ok_tm K T initial image_projection_before (hom image_before (v 1)).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma transfer_arguments_ok : ok_sub K T initial_arrow transfer_arguments transfer_context.
Proof.
  unfold transfer_arguments, transfer_context.
  apply ok_snoc; [|apply ok_var; reflexivity].
  apply ok_snoc; [|apply wk_tm; [exact initial_ok|exact image_projection_before_ok]].
  apply ok_snoc; [|apply wk_tm; [exact initial_ok|exact membership_transport_comparison_beta_ok]].
  apply ok_snoc; [|apply ok_var; reflexivity].
  apply ok_snoc; [|apply wk_tm; [exact initial_ok|exact initial_centre_comparison_ok]].
  apply ok_snoc; [|apply ok_var; reflexivity].
  apply ok_snoc; [constructor|apply wk_tm; [exact initial_ok|exact image_before_ok]].
Qed.
Local Lemma centre_arrow_ok : ok_tm K T initial_arrow centre_arrow (arrow_type (v 2) centre_comparison).
Proof. exact (tm_subst K T _ _ _ transfer_arguments_ok eq_refl _ _ transfer_arrow_ok). Qed.

Definition membership_transport_arrow_context := extend (extend initial_arrow H) (path_type 8).
Definition membership_transport_arrow :=
  ind cell initial_arrow H (v 2) transported_membership_arrow_type false (sub_extend (ids 10) centre_arrow).

Local Lemma comparison_reindexing_ok :
  ok_sub K T membership_transport_arrow_context (subs (map v (seq 0 7) ++ [v 8; v 9]))
    membership_transport_comparison_context.
Proof.
  change (ok_sub K T membership_transport_arrow_context
    (sub_extend (sub_extend (ids 7) (v 8)) (v 9)) membership_transport_comparison_context).
  apply ok_snoc; [|apply ok_var; reflexivity].
  apply ok_snoc; [|apply ok_var; reflexivity].
  apply (ids_into K T initial membership_transport_arrow_context); [|exact initial_ok].
  intros n A found. apply lookup_wk, lookup_wk, lookup_wk, found.
Qed.
Local Lemma transported_membership_comparison_ok :
  ok_tm K T membership_transport_arrow_context transported_membership_comparison (comparison_type (v 8)).
Proof.
  exact (tm_subst K T _ _ _ comparison_reindexing_ok eq_refl _ _ membership_transport_comparison_ok).
Qed.

Local Definition member_entry_context := ctx_of [star; star; ob 0 1; member_type 0 (ids 3)].
Local Definition member_arrow_entry := member_type 1 (ids 4).
Local Lemma member_arrow_entry_ok : ok_ty K T member_entry_context member_arrow_entry.
Proof.
  apply (check_ty_sound K T (check_premises K T 60) (check_premises_sound K T 60)).
  vm_compute. reflexivity.
Qed.
Local Lemma image_args_ok :
  ok_sub K T membership_transport_arrow_context (subs (data (v 8))) (ctx_of [star; star; ob 0 1]).
Proof.
  apply (check_sub_sound K T (check_premises K T 60) (check_premises_sound K T 60)).
  vm_compute. reflexivity.
Qed.
Local Lemma second_motive_ok : ok_ty K T membership_transport_arrow_context transported_membership_arrow_type.
Proof.
  assert (into : ok_sub K T membership_transport_arrow_context
    (sub_extend (subs (data (v 8))) transported_membership_comparison) member_entry_context)
    by (apply ok_snoc; [exact image_args_ok|exact transported_membership_comparison_ok]).
  exact (ty_subst K T _ _ _ into eq_refl _ member_arrow_entry_ok).
Qed.

Theorem membership_transport_arrow_ok :
  ok_tm K T membership_transport_arrow_context membership_transport_arrow transported_membership_arrow_type.
Proof.
  assert (dH : ok_ty K T initial_arrow H) by (apply wk_ty; [exact initial_ok|exact family_arrow_type_ok]).
  assert (d0 : ok_tm K T initial_arrow (v 2) H) by (apply ok_var; reflexivity).
  assert (formed : ok_ctx K T membership_transport_arrow_context).
  { exact (CellsTyped.motive_ok T initial_arrow H (v 2) initial_with_arrow_ok dH d0). }
  change (ok_tm K T membership_transport_arrow_context
    (J cell initial_arrow H (v 2) transported_membership_arrow_type (ids 8) centre_arrow (v 8) (v 9))
    (subst_ty transported_membership_arrow_type (ids 10))).
  change (ids 10) with (sub_extend (sub_extend (ids 8) (v 8)) (v 9)).
  apply (J_ok cell T).
  - apply (kernel_globular declaration_eqb declaration_eqb_sound).
  - apply declaration_table_refl.
  - exact initial_with_arrow_ok.
  - exact dH.
  - exact d0.
  - reflexivity.
  - exact second_motive_ok.
  - reflexivity.
  - reflexivity.
  - apply (ids_into K T initial_arrow membership_transport_arrow_context); [|exact initial_with_arrow_ok].
    intros n A found. now apply lookup_wk, lookup_wk.
  - change (ok_tm K T membership_transport_arrow_context centre_arrow
      (arrow_type (v 2) centre_comparison)).
    apply wk_tm; [constructor; [exact initial_with_arrow_ok|exact dH]|].
    apply wk_tm; [exact initial_with_arrow_ok|exact centre_arrow_ok].
  - apply ok_var. reflexivity.
  - apply ok_var. reflexivity.
Qed.

Print Assumptions membership_transport_arrow_ok.

(* The two witnesses for the old arrow, followed by the new arrow and
   its identification with the old arrow, form the transport context. *)
Definition membership_transport_arguments (s : Sub K) c d g e :=
  sub_extend (sub_extend (sub_extend (sub_extend s c) d) g) e.

Theorem membership_transport_arguments_ok es G s c d g e :
  ok_sub K (declaration_table es) G s parameters ->
  ok_tm K (declaration_table es) G c (subst_ty (comparison_type (v 2)) s) ->
  ok_tm K (declaration_table es) G d
    (subst_ty (arrow_type (v 2) (v 6)) (sub_extend s c)) ->
  ok_tm K (declaration_table es) G g (subst_ty H s) ->
  ok_tm K (declaration_table es) G e (eqv (subst_ty H s) (sub_lookup s 2) g) ->
  ok_sub K (declaration_table es) G (membership_transport_arguments s c d g e)
    membership_transport_arrow_context.
Proof.
  intros args comparison arrow replacement path.
  pose proof (sub_length (declaration_table es) _ _ _ args) as length_args.
  change (sub_len s = 6) in length_args.
  unfold membership_transport_arguments, membership_transport_arrow_context, initial_arrow, initial.
  apply ok_snoc.
  - apply ok_snoc; [|].
    + apply ok_snoc; [|exact arrow].
      now apply ok_snoc.
    + cbn [H FibData.ob FibData.hom subst_ty subst_tm sub_lookup sub_len].
      now rewrite length_args.
  - cbn [path_type H FibData.ob FibData.hom subst_ty subst_tm sub_lookup sub_len].
    now rewrite length_args.
Qed.

Print Assumptions membership_transport_arguments_ok.

(* Both transported entries at arbitrary arguments in a declaration registry. *)
Theorem membership_transport_at es G arguments :
  ok_sub K (declaration_table es) G arguments membership_transport_arrow_context ->
  (ok_tm K (declaration_table es) G (subst_tm transported_membership_comparison arguments)
     (subst_ty (comparison_type (v 8)) arguments) *
   ok_tm K (declaration_table es) G (subst_tm membership_transport_arrow arguments)
     (subst_ty transported_membership_arrow_type arguments))%type.
Proof.
  intros typed.
  assert (prefix : includes_fields [] es) by (intros [|n] j A; discriminate).
  assert (scope : ctx_in membership_transport_arrow_context = true) by reflexivity.
  split.
  - exact (tm_subst K (declaration_table es) _ _ _ typed scope _ _
      (declaration_tm_weaken _ _ _ _ _ prefix transported_membership_comparison_ok)).
  - exact (tm_subst K (declaration_table es) _ _ _ typed scope _ _
      (declaration_tm_weaken _ _ _ _ _ prefix membership_transport_arrow_ok)).
Qed.

Print Assumptions membership_transport_at.

Definition declared_membership_comparison_type family A B f :=
  member_type 0 (subs (representation_data family A B f)).

Definition declared_membership_arrow_type family A B f c :=
  member_type 1 (subs (representation_data family A B f ++ [c])).

Definition declared_membership_transport_arguments family A B f c d g e :=
  membership_transport_arguments (subs ([A; B; f] ++ generated_family family)) c d g e.

Theorem declared_membership_transport state family G A B f c d g e :
  declarations_formed state ->
  In family (universe_families state) ->
  let T := declaration_table (declaration_fields state) in
  ok_tm K T G A star ->
  ok_tm K T G B star ->
  ok_tm K T G f (hom A B) ->
  ok_tm K T G c (declared_membership_comparison_type family A B f) ->
  ok_tm K T G d (declared_membership_arrow_type family A B f c) ->
  ok_tm K T G g (hom A B) ->
  ok_tm K T G e (eqv (hom A B) f g) ->
  let args := declared_membership_transport_arguments family A B f c d g e in
  let moved := subst_tm transported_membership_comparison args in
  (ok_tm K T G moved (declared_membership_comparison_type family A B g) *
   ok_tm K T G (subst_tm membership_transport_arrow args)
     (declared_membership_arrow_type family A B g moved))%type.
Proof.
  intros formed has_family. cbv zeta. intros typed_A typed_B typed_f typed_c typed_d typed_g typed_e.
  pose proof (UniverseDeclaredRepresentations.representation_arguments_ok
    _ _ _ _ _ _ formed has_family typed_A typed_B typed_f) as args.
  pose proof (membership_transport_arguments_ok _ _ _ _ _ _ _ args
    typed_c typed_d typed_g typed_e) as transport_args.
  exact (membership_transport_at _ _ _ transport_args).
Qed.

Print Assumptions declared_membership_transport.


Theorem membership_transport_available es arguments :
  available_sub es arguments = true ->
  available_tm es (subst_tm transported_membership_comparison arguments) = true /\
  available_tm es (subst_tm membership_transport_arrow arguments) = true.
Proof.
  intros available. split.
  - apply (proj1 (proj2 (available_substitution es))); [vm_compute; reflexivity|exact available].
  - apply (proj1 (proj2 (available_substitution es))); [vm_compute; reflexivity|exact available].
Qed.

Print Assumptions membership_transport_available.
