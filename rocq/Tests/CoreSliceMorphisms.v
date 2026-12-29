(* The initial parts of a first Core slice are signatures at (mor). *)
From CaTTExp.Tests Require Import Common.

Local Definition ambient v s := sg_ctx [el v s; carrier].
Local Definition around := var fib_size.
Local Definition base := core around.
Local Definition carrier_over_core v s B := [el v s; proj (wk 1 B); carrier].

Local Definition point_over_core v s :=
  let es := carrier_over_core v s base in
  let k := total entry_size es in
  let C := wk k base in
  let a := field (maps [C] (var (k - 1))) [None] in
  let over_a := over (wk 1 (id_ob C)) in
  let tail := over_a :: a :: es in
  let F := Fam v s (vs 0 fib_size) in
  let value := pulled base (Core.incl around) around F in
  over_value (wkv (total entry_size tail) value) None :: tail.

(* E and its projection already occur in the three initial entries. The
   second operation starts at E, and its value is E ×_W E over E. *)
Local Definition point_from_total v s :=
  let es := point_over_core v s in
  let k := total entry_size es in
  let W := var (k - 1) in
  let p := var (k - 2) in
  let F := Fam v s (vs (k - fib_size - 2) fib_size) in
  let E := fam_total F in
  let q := fam_map F in
  let C := wk k base in
  let d := field (maps [E] W) [Some 3] in
  let over_d := over (wk 1 (thenm E W C q p)) in
  over_value (wkv 2 (pulled E q W F)) (Some 3) :: over_d :: d :: es.

Definition core_slice_signature_tests (_ : unit) : list test :=
  both (fun v s => flat_map (fun es =>
    let P := Sg First es in
    [signature_ok P; J (j_side (s_any P)); T (ambient v s) (gen P 0)])
    [point_over_core v s; point_from_total v s]).

Definition core_slice_prefix_tests (_ : unit) : list test :=
  both (fun v s =>
    match point_over_core v s with
    | value :: core_cell :: a :: es =>
        [J (j_side (s_any (Sg First (a :: es))));
         J (j_side (s_any (Sg First (core_cell :: a :: es))));
         J (j_side (s_any (Sg First (first_part value :: core_cell :: a :: es))))]
    | _ => []
    end).

Definition core_slice_refusals (_ : unit) : list test :=
  both (fun v s =>
    let es := carrier_over_core v s base in
    let k := total entry_size es in
    let C := wk k base in
    let wrong_projection := thenm C C C (id_ob C) (id_ob C) in
    [signature_ok (Sg First (carrier_over_core v s around));
     J (j_side (s_any (Sg First (carrier_over_core v s around))));
     J (j_side (s_any (Sg First (field (maps [C] (var (k - 3))) [None] :: es))))] ++
    match point_over_core v s with
    | value :: core_cell :: a :: es =>
        [signature_ok (Sg First (value :: over (wk 1 wrong_projection) :: a :: es));
         signature_ok (Sg First (value :: a :: es));
         signature_ok (Sg First (core_cell :: a :: es));
         J (j_side (s_any (Sg First (carrier :: first_part value :: core_cell :: a :: es))))]
    | _ => []
    end).

Definition core_slice_contractions v s (from_total : bool) (_ : unit) : list test :=
  let es := if from_total then point_from_total v s else point_over_core v s in
  let Γ := ambient v s in let P := Sg First es in
  lift_ok Γ P ++ mor_ok Γ P.
