From Stdlib Require Import Lists.List PArith.BinPos.
From CaTTExp Require Import TypingWith CheckWith Subst GrayMarks GrayMarksSubst DesArity DesHeads
  DagTable DagOperations Kernel.Marks Kernel.Typing Kernel.Definitions Kernel.Registry Kernel.Names.
Import ListNotations.

(* The generic arrow, marked inv *)
Definition arrow_disk := disk (K:=kernel_name) 1.
Definition arrow_marks : marks := [(2, inv)].
Definition arrow_type := disk_ty (K:=kernel_name) 1.
Definition reversed_type := inverse_result (K:=kernel_name) 0.
Definition arrow_args := id_sub kernel_name arrow_disk.
Definition inverse_args t : Sub kernel_name :=
  sub_extend (sub_extend (sub_extend sub_empty (var 1)) (var 0)) t.
Definition left_inverse_of args := apply_des primitive (Build_des_name left_inverse 0) args.

Example inverse_requires_mark :
  refuted_term 1 no_definitions [] arrow_disk (left_inverse_of arrow_args) reversed_type = true.
Proof. vm_compute. reflexivity. Qed.

Example cancellations_are_distinct :
  eqb_tm kernel_name kernel_name_eqb
    (apply_des primitive (Build_des_name left_cancel 0) arrow_args)
    (apply_des primitive (Build_des_name right_cancel 0) arrow_args) = false.
Proof. vm_compute. reflexivity. Qed.

Example inverse_of_inverse :
  infer_term 1 no_definitions arrow_marks arrow_disk (left_inverse_of (inverse_args (left_inverse_of arrow_args))) =
    Some arrow_type.
Proof. vm_compute. reflexivity. Qed.

(* Two definitions, the second of which uses the first inside an inverse *)
Definition inv_only := {| jinv := true; jps := false |}.
Definition opaque_term (key : BinNums.positive) args := former (opaque key) d_nil args.
Definition first_entry := Build_request kernel_names arrow_disk arrow_marks arrow_type inv_only (var 2).
Definition second_entry := Build_request kernel_names arrow_disk arrow_marks reversed_type inv_only
  (left_inverse_of (sub_extend (sub_extend (sub_extend sub_empty (var 0)) (var 1)) (opaque_term 1 arrow_args))).

Definition two_definitions :=
  match define_opaque 1 no_definitions 1 first_entry with
  | Some defs => define_opaque 1 defs 2 second_entry
  | None => None
  end.
Definition example_definitions := match two_definitions with Some defs => defs | None => no_definitions end.

Example both_defined : exists defs, two_definitions = Some defs.
Proof. vm_compute. eexists. reflexivity. Qed.

Lemma example_registered : kernel_registered example_definitions.
Proof.
  unfold example_definitions. destruct two_definitions as [defs|] eqn:made; [|apply nothing_defined].
  unfold two_definitions in made. destruct (define_opaque 1 no_definitions 1 first_entry) as [first|] eqn:one;
    [|discriminate].
  exact (define_one _ _ _ _ _ _ _ _ (define_one _ _ _ _ _ _ _ _ (nothing_defined _ _ _) one) made).
Qed.

Definition nested := opaque_term 2 arrow_args.
Definition whiskered := coh arrow_disk (arr arrow_type (var 2) (var 2)) (inverse_args nested).
Definition whiskered_type := arr reversed_type nested nested.

Lemma whiskered_typed : kernel_typed example_definitions arrow_marks arrow_disk whiskered whiskered_type.
Proof. apply (infer_term_sound 1). vm_compute. reflexivity. Qed.

Definition whiskered_unfolds := kernel_conservative _ example_registered _ _ _ _ whiskered_typed.

Example whiskered_same_marks :
  judge_term no_definitions arrow_marks (unfold_ctx kernel_names example_definitions arrow_disk)
    (unfold_tm kernel_names example_definitions whiskered) =
  judge_term example_definitions arrow_marks arrow_disk whiskered.
Proof. vm_compute. reflexivity. Qed.

Example definition_requires_mark :
  refuted_term 1 example_definitions [] arrow_disk nested reversed_type = true.
Proof. vm_compute. reflexivity. Qed.

Example names_are_not_reused : define_opaque 1 example_definitions 2 first_entry = None.
Proof. vm_compute. reflexivity. Qed.

(* A coherence whose type mentions an opaque definition is rejected, although
   the same coherence over its unfolding is accepted. *)
Definition point := Build_request kernel_names (extend empty star) [] star {| jinv := false; jps := false |} (var 0).
Definition with_point := match define_opaque 1 no_definitions 3 point with Some defs => defs | None => no_definitions end.
Definition point_term : Tm kernel_name := opaque_term 3 (sub_extend sub_empty (var 0)).
Definition point_loop t : Tm kernel_name := coh (extend empty star) (arr star t t) (sub_extend sub_empty (var 0)).

Example point_typed : infer_term 1 with_point [] (extend empty star) point_term = Some star.
Proof. vm_compute. reflexivity. Qed.
Example no_opaque_in_coherences :
  refuted_term 1 with_point [] (extend empty star) (point_loop point_term) (arr star point_term point_term) = true.
Proof. vm_compute. reflexivity. Qed.
Example unfolded_coherence :
  infer_term 1 with_point [] (extend empty star) (point_loop (var 0)) = Some (arr star (var 0) (var 0)).
Proof. vm_compute. reflexivity. Qed.

(* The same nested example as a certificate *)
Definition nested_certificate : list kernel_row :=
  [ordinary_row (item_var 0);
   ordinary_row (item_var 1);
   ordinary_row (item_var 2);
   ordinary_row item_empty;
   ordinary_row (item_extend 4%positive rstar);
   ordinary_row (item_extend 5%positive rstar);
   ordinary_row (item_extend 6%positive (rarr rstar 1%positive 2%positive));
   ordinary_row (item_head 7%positive (rarr rstar 1%positive 2%positive));
   definition_row 1%positive 8%positive 3%positive arrow_marks inv_only;
   former_row (opaque 1%positive) [3%positive; 2%positive; 1%positive];
   former_row (primitive (Build_des_name left_inverse 0)) [10%positive; 2%positive; 1%positive];
   ordinary_row (item_head 7%positive (rarr rstar 2%positive 1%positive));
   definition_row 2%positive 12%positive 11%positive arrow_marks inv_only;
   former_row (opaque 2%positive) [3%positive; 2%positive; 1%positive];
   ordinary_row (item_head 7%positive (rarr (rarr rstar 1%positive 2%positive) 3%positive 3%positive));
   ordinary_row (item_coh 15%positive [14%positive; 1%positive; 2%positive])].

Definition nested_query :=
  Build_query 7%positive 16%positive (rarr (rarr rstar 2%positive 1%positive) 14%positive 14%positive).

Example nested_table_accepted :
  check_kernel_table nested_certificate nested_query arrow_marks
    (Some {| jinv := true; jps := true |}) = true.
Proof. vm_compute. reflexivity. Qed.

Example nested_table_rejects_unmarked_argument :
  check_kernel_table nested_certificate nested_query [] None = false.
Proof. vm_compute. reflexivity. Qed.
