From CaTTExp.Tests Require Import OverStar.
From CaTTExp.Tests Require Import VerifiedCorpus.
Import ListNotations.

Local Definition P := Sg First [].
Local Definition C := cell Eq 0 star (var 0) (var 0).
Local Definition bad_value := motive_direct (itself (var 0)
  (Fam Cocart After (repeat (var 0) fib_size))).
Local Definition bad_data := displayed_families [var 0] None bad_value bad_value.
Local Definition bad_judgment := j_natural [] P C bad_data.

Example unbound_total_is_not_natural : ~ derivable [] bad_judgment.
Proof.
  intro derived. unfold bad_judgment in derived.
  inversion derived as [J ps row premises]; subst.
  inversion row; subst. rewrite Forall_forall in premises.
  assert (typed : derivable [] (j_tm [] (var 0) star)).
  { apply premises. unfold natural_data_ok. apply in_or_app. right. now left. }
  apply term_derivation_iff in typed as (ps' & rule & _). discriminate rule.
Qed.

Example the_checker_requires_a_family_annotation :
  natural_premises_at 60 [] P C no_families = None.
Proof. reflexivity. Qed.

(* Both pulls use the projection of the hidden El. Only the second uses its total object. *)
Local Definition hidden_el := [el Cocart After; carrier].

Example fixed_pull_requires_the_total_of_the_detected_family :
  fixed_b 3 [] hidden_el (Some top) (pull top top (var 8) (var 6) (var 9)) = false /\
  fixed_b 3 [] hidden_el (Some top) (pull (var 7) top (var 8) (var 6) (var 9)) = true.
Proof. vm_compute. auto. Qed.

Local Definition ambient_family := FC Cocart After.
Local Definition ambient_equality := eqT star (var 7) (var 7).
Local Definition ambient_value := motive_direct (itself (var 8) (fam Cocart After 0)).
Local Definition ambient_data := displayed_families [var 8] None ambient_value ambient_value.
Local Definition malformed_family := ambient_family ++ [maps [var 0] (var 0)].
Local Definition malformed_naturality := j_natural malformed_family P ambient_equality ambient_data.

Local Definition ambient_motive :=
  family_motive P [] [var 8] None ambient_value ambient_value.
Local Definition ambient_projection_type := maps [var 7] (var 8).
Local Definition ambient_projection_comparison := eqT ambient_projection_type (var 6) (var 6).
Local Definition ambient_point := refl (view star) (var 7).
Local Definition ambient_projection_point := reflT ambient_projection_type (var 6).

Definition paired_motive_terms (_ : unit) : list test :=
  [T ambient_family (con ambient_motive ambient_equality ambient_point []);
   T ambient_family (conb ambient_motive ambient_equality ambient_point);
   T ambient_family (con ambient_motive ambient_projection_comparison ambient_projection_point []);
   T ambient_family (conb ambient_motive ambient_projection_comparison ambient_projection_point)].

(* The second value keeps the base, total and projection of the ambient
   family, and supplies its projection in place of the lift at index 2. *)
Local Definition wrong_lift_value := motive_direct
  (itself (var 8) (Fam Cocart After (vs 0 5 ++ [var 6; var 6; var 7]))).

Local Definition wrong_lift_motive :=
  family_motive P [] [var 8] None ambient_value wrong_lift_value.

Local Definition second_displayed_lift (D : natural_data) : option judgment :=
  match natural_premises_at 60 ambient_family P ambient_equality D with
  | Some ps => nth_error ps (fib_size + 2)
  | None => None
  end.

Example same_total_uses_each_displayed_lift :
  let original := second_displayed_lift ambient_data in
  let changed := second_displayed_lift (motive_data wrong_lift_motive) in
  motive_total (var 8) ambient_value = motive_total (var 8) wrong_lift_value /\
  val_source (motive_value_term ambient_value) = val_source (motive_value_term wrong_lift_value) /\
  val_map (motive_value_term ambient_value) = val_map (motive_value_term wrong_lift_value) /\
  (exists A, original = Some (j_tm ambient_family (var 5) A) /\
    changed = Some (j_tm ambient_family (var 6) A)) /\
  (match changed with
   | Some J => match run [] 1 ambient_family J with
       | other_type (var 6) _ _ => true
       | _ => false
       end
   | None => false
   end) = true.
Proof.
  cbn zeta.
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split.
  - vm_compute. eexists. split; reflexivity.
  - vm_compute. reflexivity.
Qed.

Local Definition bad_second_boundary :=
  displayed_families [var 8] None ambient_value
    (motive_after (motive_value_term ambient_value) (var 9)).

Definition complete_family_naturality : test := J (j_natural ambient_family P ambient_equality ambient_data).
Definition missing_family_naturality : list test :=
  [J (j_natural (skipn 1 ambient_family) P ambient_equality ambient_data);
   J malformed_naturality;
   J (j_natural ambient_family P ambient_equality no_families);
   J (j_natural ambient_family P ambient_projection_comparison bad_second_boundary);
   T ambient_family (con (eMor P []) ambient_equality ambient_point []);
   J bad_judgment;
   T ambient_family (con wrong_lift_motive ambient_equality ambient_point []);
   T ambient_family (conb wrong_lift_motive ambient_equality ambient_point)].

Example malformed_family_has_displayed_premises :
  natural_b 4 P ambient_equality ambient_data = true.
Proof. vm_compute. reflexivity. Qed.

Example the_ordinary_map_case_has_no_typing_premises :
  derivable [] (j_natural [] P (maps [var 0] (var 0)) no_families).
Proof.
  eapply derive; [apply r_natural|constructor].
  apply displayed_maps.
  - exact I.
  - constructor; [exists (var 0); reflexivity|constructor].
  - apply cov_fixed, fixed_over. exists (var 0). reflexivity.
Qed.

(* The context declares the six lift terms. The total object, base and projection are terms. *)
Local Definition identity_family_context_at S_ v s :=
  sub_ctx (at_ [id_ob S_; S_; S_]) (firstn 6 (sg_ctx [el v s; carrier])).
Local Definition identity_family_at S_ v s :=
  itself S_ (Fam v s (vs 0 6 ++ [id_ob S_; S_])).
Local Definition identity_family_context := identity_family_context_at top.
Local Definition identity_family := identity_family_at top.
Local Definition identity_equality := eqT star top top.

Definition identity_family_naturality (_ : unit) : list test :=
  all_four (fun v s => let w := motive_direct (identity_family v s) in
    [J (j_natural (identity_family_context v s) P identity_equality
      (displayed_families [top] None w w))]).

(* The pullback total uses the protected morphism variable. Both motives
   display the same family and only the over-source one passes. *)
Local Definition family_motive_signature := Sg First [carrier].
Local Definition moved_family := wk_value 2 (identity_family Cocart After).
Local Definition moved := motive_after moved_family (var 0).
Local Definition moved_family_total := motive_total top moved.
Local Definition moved_data := displayed_families [top] None moved moved.

Example directed_family_motive_has_no_premises :
  natural_b 4 family_motive_signature (maps [moved_family_total] moved_family_total) moved_data = false.
Proof. vm_compute. reflexivity. Qed.

Example family_comparison_over_source_has_premises :
  let C := eqT (maps [moved_family_total] top) (var 0) (var 0) in
  natural_b 4 family_motive_signature C moved_data = true.
Proof. vm_compute. reflexivity. Qed.

Example family_comparison_requires_both_displayed_ends :
  let C := eqT star moved_family_total top in
  natural_b 4 family_motive_signature C moved_data = false.
Proof. vm_compute. reflexivity. Qed.

Example displayed_substitution_preserves_the_morphism_binder :
  let w S_ := itself S_ (Fam Cocart After [S_]) in
  sub_motive (fun _ => top)
    (family_motive family_motive_signature [var 0] [var 2] None
      (motive_direct (w (var 2))) (motive_after (w (var 2)) (var 0))) =
    family_motive family_motive_signature [top] [top] None
      (motive_direct (w top)) (motive_after (w top) (var 0)).
Proof. reflexivity. Qed.

Example a_declared_variance_must_match_the_values :
  let w := motive_direct (identity_family Cocart After) in
  natural_b 4 P identity_equality (displayed_families [top] (Some (Cart, After)) w w) = false.
Proof. vm_compute. reflexivity. Qed.

Example two_displayed_values_must_agree_on_the_side :
  let F := motive_direct (identity_family Cocart After) in
  let G := motive_direct (identity_family Cocart Before) in
  natural_b 4 P identity_equality (displayed_families [top] None F G) = false.
Proof. vm_compute. reflexivity. Qed.

Local Definition source_list_data sources :=
  let S_ := motive_source sources in
  let F := motive_direct (identity_family_at S_ Cocart After) in
  displayed_families sources None F F.

Local Definition source_list_motive sources :=
  let S_ := motive_source sources in eqT star S_ S_.

Definition displayed_source_list_tests : list test :=
  map (fun sources =>
    J (j_natural (identity_family_context_at (motive_source sources) Cocart After)
      P (source_list_motive sources) (source_list_data sources))) [[]; [top; top]].

Example empty_sources_use_the_tensor_unit :
  natural_b 4 P (eqT star top top) (source_list_data []) = true.
Proof. vm_compute. reflexivity. Qed.

Example two_sources_use_their_tensor :
  natural_b 4 P (eqT star (tensor top top) (tensor top top)) (source_list_data [top; top]) = true.
Proof. vm_compute. reflexivity. Qed.

Local Definition neutral_value :=
  motive_direct (structure top (Sg First [proj (wk 1 (core top)); carrier])).
Local Definition neutral_equality :=
  let W := motive_total (core top) neutral_value in eqT star W W.

Example neutral_values_accept_a_chosen_orientation v s :
  natural_b 6 P neutral_equality
    (displayed_families [core top] (Some (v, s)) neutral_value neutral_value) = true.
Proof. destruct v, s; vm_compute; reflexivity. Qed.

(* The source uses the lift α : T → E from the complete El entry. *)
Local Definition lift_pullback :=
  let E := var (fib_size - 1) in
  let p := var (fib_size - 2) in
  let X := var fib_size in
  let α := var (fib_size - 3) in
  let T := comma Cocart After E X p 0 in
  pull T T E α α.

Local Definition lift_pullback_signature :=
  Sg First (field (maps [wk 1 lift_pullback] (var 0)) [Some 2] :: carrier :: hidden_el).

(* Use a generic morphism of the entries before the final field. Its
   source map is the (nat) term over the recorded prefix (X, El). *)
Local Definition lift_pullback_source_judgment :=
  let older := carrier :: hidden_el in
  let P := Sg First older in
  let Γ := sg_ctx older in
  let σ := ids (sg_size P) in
  match contracts_to Γ (eMor P σ) with
  | None => j_tm [] (var 0) star
  | Some K =>
      let width := sg_size P + sg_mor P in
      let σ := map (wk width) σ in
      let τ := vs (sg_mor P) (sg_size P) in
      let h := ids (sg_mor P) in
      match part_sources older (hd carrier (entries lift_pullback_signature)) 0 with
      | [of_ty W record] =>
          match source_map self_pull First older σ τ h [] (of_ty W record) with
          | Some (_, f) =>
              j_tm (telescope K ++ Γ) f (maps [sub (at_ σ) W] (sub (at_ τ) W))
          | None => j_tm [] (var 0) star
          end
      | _ => j_tm [] (var 0) star
      end
  end.

Definition lift_pullback_naturality_tests (_ : unit) : list test :=
  [J (j_tm [] (gen lift_pullback_signature 0) star); J lift_pullback_source_judgment].

Example lift_pullback_naturality_checks :
  mismatched_groups verified_matches [(true, lift_pullback_naturality_tests)] 0 = [].
Proof. apply verified_groups_from_stage. vm_compute. reflexivity. Qed.
