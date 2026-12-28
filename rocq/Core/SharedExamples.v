(* Certificates: a small one by hand, and those of Core/SharedProduce.v for the
   examples of the other files *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List PArith.BinPos.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Side Core.Maps Core.Definitions Core.Registry Core.ContractTable Core.RegistryExamples Core.Shared Core.SharedProduce.
From CaTTExp Require Core.ContractExamples Core.Cones Core.FillersExamples.
Import ListNotations.

Definition run_certificate := check_certificate T is_rule.
Definition passed {A} (o : option A) : bool := match o with Some _ => true | None => false end.

(* x : ⋆ ⊢ refl_x : x ≡ x. Row 6 is the head: Δ and Γ₀ are the context x : ⋆ and
   nothing is contracted. Its premises are shown by the steps before it. *)
Local Open Scope positive_scope.
Definition refl_rows : list (row_ (named nat)) := [r_empty; r_star; r_extend 1 2; r_var 0; r_eqv 2 4 4;
  r_former (cell_ plain_name) [p_ctx 3 []; p_ty 5; p_ctx 3 []; p_ty 5; p_sub [4]]; r_app 6 [4]].
Definition refl_steps_with a : list step := [s_ctx 1; s_ty 1 2; s_ctx 3; s_ty 3 2; s_tm 3 4 2; s_ty 3 5; s_head 6 [v_ty 3 a; v_sub 3 [4]]; s_tm 3 7 5].
Definition refl_steps := refl_steps_with 5.
Definition refl_claim ss := {| steps := ss; claim_ctx := 3; claim_tm := 7; claim_ty := 5 |}.
Definition by_hand ss := {| rows := refl_rows; defines := []; root := refl_claim ss |}.
Example by_hand_accepted : passed (run_certificate (by_hand refl_steps)) = true. Proof. vm_compute. reflexivity. Qed.
Example wrong_order : passed (run_certificate (by_hand (rev refl_steps))) = false. Proof. vm_compute. reflexivity. Qed.
(* Refused without the step that checks the head, and with a premise shown by another type *)
Example unchecked_head : passed (run_certificate (by_hand (filter (fun s => match s with s_head _ _ => false | _ => true end) refl_steps))) = false.
Proof. vm_compute. reflexivity. Qed.
Example wrong_evidence : passed (run_certificate (by_hand (refl_steps_with 2))) = false.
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
(* Fuel 1 runs out at once; the doubling (S145) still reaches the certificate,
   and a single run at fuel 1 does not *)
Example from_one_fuel : (passed (run_certificate (produce_from 64 1 T listed edge a_square (eqv star (var 1) (var 0)))),
  passed (run_certificate (fst (produce_with 1 T listed edge a_square (eqv star (var 1) (var 0)))))) = (true, false).
Proof. vm_compute. reflexivity. Qed.
(* A context of 230 objects is deeper than one run at fuel 200 reaches: that run
   starves and its certificate is refused, while produce reaches one that is
   accepted *)
Fixpoint stars n : Ctx (named nat) := match n with 0 => empty | S n => extend (stars n) star end.
Example past_old_depth : (passed (run_certificate (produce T [] (stars 230) (var 0) star)),
  snd (produce_with 200 T [] (stars 230) (var 0) star),
  passed (run_certificate (fst (produce_with 200 T [] (stars 230) (var 0) star)))) = (true, true, false).
Proof. vm_compute. reflexivity. Qed.
Example wrong_result : with_list listed edge a_square (eqv star (var 0) (var 1)) = false. Proof. vm_compute. reflexivity. Qed.
Example too_early : with_list [(defined 0, sym_def); (defined 1, twice_def)] edge a_square (eqv star (var 1) (var 0)) = false. Proof. vm_compute. reflexivity. Qed.
Example name_of_rule : with_list [(rule plain_name, sym_def)] edge (var 0) star = false. Proof. vm_compute. reflexivity. Qed.

(* The examples of Core/ContractExamples.v and Core/FillersExamples.v *)
Module E := Core.ContractExamples.
Module F := Core.FillersExamples.
Definition shared G t A := passed (check_certificate E.T (fun _ => true) (produce E.T [] G t A)).
Example its_arrow_shared : shared E.Inv (eqv_arrow E.rule_ star (ids 7)) (eqv (E.o (var 0) (var 1)) (E.arrow (var 0) (var 1) (eqv_of E.rule_ star (ids 7))) (var 2)) = true.
Proof. vm_compute. reflexivity. Qed.
Example adjunction_shared : shared (E.Bi arr_last arr_last) (eqv_of E.rule_ star (ids 7)) (E.e (var 0) (var 1)) = false. Proof. vm_compute. reflexivity. Qed.
Example trans_shared : shared E.C2 (E.trans (var 0) (var 1) (var 2) (var 3) (var 4)) (E.e (var 0) (var 3)) = true. Proof. vm_compute. reflexivity. Qed.
Example filler_shared : shared F.CQ F.Πc (Cones.filler_ty E.name_eqb [] F.Qc F.Bc) = true. Proof. vm_compute. reflexivity. Qed.
