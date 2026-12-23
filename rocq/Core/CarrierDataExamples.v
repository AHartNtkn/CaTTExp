(* The data of Core/CarrierData.v, checked as contexts over a carrier X in the
   kernel's table (Core/Kernel.v): the objects and maps they mention are typed,
   and their entries are well formed. Refused: each ≡ entry replaced by an
   arrow, where ≡ is asked. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Kernel Core.StructuresGrpd Core.CarrierData.
Import ListNotations.

Abbreviation name := (head Empty_set).
Abbreviation st_ := (@structure Empty_set).
Abbreviation rl_ := (@rule Empty_set).
Definition T : table name := bare_kernel.
Definition checks (G : Ctx name) t A := Typing.checks name T 80 G t A.
Definition ctx_ok (G : Ctx name) := check_ctx name T (check_premises name T 80) G.
Definition X1 : Ctx name := cxs [star].
Definition X : Tm name := var 0.
(* A context X, entries; the last entry checked at its own type *)
Definition with_entries (As : list (Ty name)) : Ctx name := fold_left extend As X1.
Definition last_ok (As : list (Ty name)) : bool :=
  match rev As with A :: _ => checks (with_entries As) (var (length As)) A | [] => false end.
(* the same with the last entry's ≡ replaced by → *)
Definition arrow_of_eqv (A : Ty name) : Ty name := match A with eqv B a b => arr B a b | _ => A end.
Definition arrow_refused (As : list (Ty name)) : bool * bool :=
  match rev As with
  | A :: rest => let Bs := rev rest ++ [arrow_of_eqv A] in
      (ctx_ok (with_entries Bs), checks (with_entries Bs) (var (length As)) A)
  | [] => (false, false) end.

(* The objects and maps *)
Example c2_formed : checks X1 (c2 st_ X) star = true. Proof. vm_compute. reflexivity. Qed.
Example top_formed : checks X1 (top st_) star = true. Proof. vm_compute. reflexivity. Qed.
Example bang_typed : checks X1 (bang st_ X) (arr star X (top st_)) = true. Proof. vm_compute. reflexivity. Qed.
Example delta_m1_typed : checks X1 (delta_m1 st_ X) (arr star X (P1 st_ X)) = true. Proof. vm_compute. reflexivity. Qed.
Example delta_0_typed : checks X1 (delta_0 st_ X) (arr star X (P2 st_ X)) = true. Proof. vm_compute. reflexivity. Qed.
Example delta_1_typed : checks X1 (delta_1 st_ X) (arr star (cot st_ X) (P3 st_ X)) = true. Proof. vm_compute. reflexivity. Qed.

(* grpd_2 *)
Definition grpd2 := [grpd2_c st_ X; grpd2_r st_ rl_ X 1].
Example grpd2_ok : last_ok grpd2 = true. Proof. vm_compute. reflexivity. Qed.
Example grpd2_arrow : arrow_refused grpd2 = (true, false). Proof. vm_compute. reflexivity. Qed.
(* trunc n, n = −2, −1, 0, 1 *)
Example trunc_m2_ok : last_ok (trunc_m2 st_ X 1) = true. Proof. vm_compute. reflexivity. Qed.
Example trunc_m1_ok : last_ok (trunc_m1 st_ X 1) = true. Proof. vm_compute. reflexivity. Qed.
Example trunc_0_ok : last_ok (trunc_0 st_ X 1) = true. Proof. vm_compute. reflexivity. Qed.
Example trunc_1_ok : last_ok (trunc_1 st_ X 1) = true. Proof. vm_compute. reflexivity. Qed.
Example trunc_m2_arrow : arrow_refused (trunc_m2 st_ X 1) = (true, false). Proof. vm_compute. reflexivity. Qed.
Example trunc_0_arrow : arrow_refused (trunc_0 st_ X 1) = (true, false). Proof. vm_compute. reflexivity. Qed.
Example trunc_1_arrow : arrow_refused (trunc_1 st_ X 1) = (true, false). Proof. vm_compute. reflexivity. Qed.
(* Every k and n (S134): the generic definitions are the ones above at k = 1, 2 and
   n = 0, 1, and give grpd_3 and trunc 2, which need cells of dimension 4 *)
Example grpd_k_old : grpd_k st_ rl_ 0 X 1 = grpd1 st_ rl_ X 1 /\ grpd_k st_ rl_ 1 X 1 = grpd2. Proof. split; reflexivity. Qed.
Example trunc_n_old : trunc_n st_ 0 X 1 = trunc_0 st_ X 1 /\ trunc_n st_ 1 X 1 = trunc_1 st_ X 1. Proof. split; reflexivity. Qed.
Example c3_formed : checks X1 (Ck st_ 3 X) star = true. Proof. vm_compute. reflexivity. Qed.
Example delta_2_typed : checks X1 (delta_n st_ 2 X) (arr star (Ck st_ 2 X) (Pj st_ 4 X)) = true. Proof. vm_compute. reflexivity. Qed.
Example grpd3_ok : last_ok (grpd_k st_ rl_ 2 X 1) = true. Proof. vm_compute. reflexivity. Qed.
Example grpd3_arrow : arrow_refused (grpd_k st_ rl_ 2 X 1) = (true, false). Proof. vm_compute. reflexivity. Qed.
Example trunc2_ok : last_ok (trunc_n st_ 2 X 1) = true. Proof. vm_compute. reflexivity. Qed.
Example trunc2_arrow : arrow_refused (trunc_n st_ 2 X 1) = (true, false). Proof. vm_compute. reflexivity. Qed.
(* The grade is read back from the first entry *)
Example grades_read : map (fun g => grade_of (hd star (datum st_ rl_ g X 1))) [g_grpd 0; g_grpd 2; g_trunc 0; g_trunc 1; g_trunc 2; g_trunc 4] =
  map Some [g_grpd 0; g_grpd 2; g_trunc 0; g_trunc 1; g_trunc 2; g_trunc 4]. Proof. vm_compute. reflexivity. Qed.
Lemma trunc_0_wf : ok_ctx name T (with_entries (trunc_0 st_ X 1)).
Proof. assert (h : checks (with_entries (trunc_0 st_ X 1)) (var 2) (eqv (arr star (P2 st_ X) (P2 st_ X)) (comp (P2 st_ X) X (var 1) (P2 st_ X) (delta_0 st_ X)) (one (P2 st_ X))) = true) by (vm_compute; reflexivity).
  exact (fst (checks_sound _ _ 80 _ _ _ h)). Qed.
