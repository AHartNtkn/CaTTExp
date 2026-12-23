(* Certificates: a small one by hand, and those of Core/SharedProduce.v for the
   examples of the other files *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List PArith.BinPos.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Maps Core.Definitions Core.Registry Core.CellsTable Core.RegistryExamples Core.Shared Core.SharedProduce.
From CaTTExp Require Core.Examples Core.Cones Core.FillersExamples.
Import ListNotations.

Definition run_certificate := check_certificate T is_rule.
Definition passed {A} (o : option A) : bool := match o with Some _ => true | None => false end.

(* x : ⋆ ⊢ refl_x : x ≡ x. Row 5 is the index of refl, at the generic object;
   its premises and those of its arity are shown by the steps before it. *)
Local Open Scope positive_scope.
Definition refl_rows : list (row_ (named nat)) := [r_empty; r_star; r_extend 1 2; r_var 0; r_former (cell_ refl_name) [p_ty 2]; r_app 5 [4]; r_eqv 2 4 4].
Definition refl_steps : list step := [s_ctx 1; s_ty 1 2; s_ctx 3; s_ty 3 2; s_tm 3 4 2; s_ty 3 7; s_head 5 [v_ty 3 7; v_ty 1 2]; s_tm 3 6 7].
Definition refl_claim ss := {| steps := ss; claim_ctx := 3; claim_tm := 6; claim_ty := 7 |}.
Definition by_hand ss := {| rows := refl_rows; defines := []; root := refl_claim ss |}.
Example by_hand_accepted : passed (run_certificate (by_hand refl_steps)) = true. Proof. vm_compute. reflexivity. Qed.
Example wrong_order : passed (run_certificate (by_hand (rev refl_steps))) = false. Proof. vm_compute. reflexivity. Qed.
(* Refused without the step that checks the head, and with a premise shown by another type *)
Example unchecked_head : passed (run_certificate (by_hand (filter (fun s => match s with s_head _ _ => false | _ => true end) refl_steps))) = false.
Proof. vm_compute. reflexivity. Qed.
Example wrong_evidence : passed (run_certificate (by_hand [s_ctx 1; s_ty 1 2; s_ctx 3; s_ty 3 2; s_tm 3 4 2; s_ty 3 7; s_head 5 [v_ty 3 2; v_ty 1 2]; s_tm 3 6 7])) = false.
Proof. vm_compute. reflexivity. Qed.
(* A row that refers to a later one is not read; in the other order it is. *)
Example forward_row : (passed (read (K := named nat) [r_empty; r_extend 1 3; r_star]), passed (read (K := named nat) [r_empty; r_star; r_extend 1 2])) = (false, true).
Proof. vm_compute. reflexivity. Qed.
Local Close Scope positive_scope.


(* Definitions: each body is checked over the definitions before it. *)
Definition with_list es G t A := passed (run_certificate (produce T es G t A)).
Definition a_square := sym (var 0) (var 1) (var 2).
Example definitions_accepted : with_list listed edge (former (defined 1) d_nil (ids 3)) (eqv star (var 0) (var 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example same_definitions : match run_certificate (produce T listed edge a_square (eqv star (var 1) (var 0))) with
  | Some (es, _) => map fst es | None => [] end = map fst listed. Proof. vm_compute. reflexivity. Qed.
Example wrong_result : with_list listed edge a_square (eqv star (var 0) (var 1)) = false. Proof. vm_compute. reflexivity. Qed.
Example too_early : with_list [(defined 0, sym_def); (defined 1, twice_def)] edge a_square (eqv star (var 1) (var 0)) = false. Proof. vm_compute. reflexivity. Qed.
Example name_of_rule : with_list [(rule refl_name, sym_def)] edge (var 0) star = false. Proof. vm_compute. reflexivity. Qed.

(* The examples of Core/Examples.v and Core/FillersExamples.v *)
Module E := Core.Examples.
Module F := Core.FillersExamples.
Definition shared G t A := passed (check_certificate E.cells_table (fun _ => true) (produce E.cells_table [] G t A)).
Example path_co_shared : shared E.Gam (path_co E.id_name star E.x E.y E.f E.g E.g' (var 5) (var 6))
  (eqv (arr star E.x E.y) (bar E.id_name star E.x E.y (path E.id_name star E.x E.y E.f E.g E.g' (var 5) (var 6))) E.f) = true.
Proof. vm_compute. reflexivity. Qed.
Example arrow_datum_shared : shared E.Gam (path E.id_name star E.x E.y E.f E.g E.g' (var 7) (var 6)) (eqv star E.x E.y) = false. Proof. vm_compute. reflexivity. Qed.
Example unit_path_shared : shared E.Gam E.unit_f (eqv (arr star E.x E.y) E.f E.f) = true. Proof. vm_compute. reflexivity. Qed.
Example filler_shared : shared F.CQ F.Πc (Cones.filler_ty cell_name_eqb [] F.Qc F.Bc) = true. Proof. vm_compute. reflexivity. Qed.
