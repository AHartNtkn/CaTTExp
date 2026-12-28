From CaTTExp.Checker Require Import Decide.

Local Definition non_object := cell To 0 star (var 10) (var 11).
Local Definition nullary_map := maps [] (var 0).

(* The same tree is accepted when its input name has object type. *)
Example pasting_rejects_non_object_input :
  is_pasting [(0, star); (1, maps [var 2] (var 0)); (2, non_object)] = false.
Proof. reflexivity. Qed.

Example pasting_accepts_object_input :
  is_pasting [(0, star); (1, maps [var 2] (var 0)); (2, star)] = true.
Proof. reflexivity. Qed.

(* A directed cell must have a successor of the same type as its source. *)
Example pasting_rejects_wrong_successor_type :
  is_pasting [(0, star); (1, nullary_map); (2, non_object);
              (3, cell To 0 nullary_map (var 1) (var 2))] = false.
Proof. reflexivity. Qed.

Example pasting_accepts_parallel_maps :
  is_pasting [(0, star); (1, nullary_map); (2, nullary_map);
              (3, cell To 0 nullary_map (var 1) (var 2))] = true.
Proof. reflexivity. Qed.
