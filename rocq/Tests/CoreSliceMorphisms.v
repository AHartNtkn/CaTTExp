(* The initial parts of a first Core slice are signatures at (mor). *)
From CaTTExp.Tests Require Import Common.

Local Definition ambient v s := sg_ctx [el v s; carrier].
Local Definition around := var fib_size.
Local Definition base := core around.
Local Definition carrier_over_core v s B := [el v s; proj (wk 1 B); carrier].

Local Definition point_value v s :=
  pulled base (Core.incl around) around (Fam v s (vs 0 fib_size)).

Local Definition point_over_core_with v s (projection : tm -> tm) :=
  let es := carrier_over_core v s base in
  let k := total entry_size es in
  let C := wk k base in
  let a := field (maps [C] (var (k - 1))) [None] in
  let over_a := over (wk 1 (projection C)) in
  let tail := over_a :: a :: es in
  over_value (wkv (total entry_size tail) (point_value v s)) None :: tail.

Local Definition point_over_core v s := point_over_core_with v s id_ob.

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

Local Definition point_signature v s projection :=
  Sg First (point_over_core_with v s projection).

Definition core_slice_composite v s :=
  point_signature v s (fun C => thenm C C C (id_ob C) (id_ob C)).

Definition core_slice_object_in_map_position v s :=
  point_signature v s (fun C => C).

(* The companion starts at the carrier. This field starts at C. *)
Definition core_slice_wrong_source v s :=
  point_signature v s (fun _ => var fib_size).

(* Vignette 99:28: ambient Z, c : Core(Z) → Core(Z), and the independent
   E : Fib(Core(Z)) used as the value of the operation a. *)
Local Definition unrecorded_core_projection v s :=
  let fibration := map (fun i => fib_ty v s (core (var (S i)))
    (var (i - 1)) (var (i - 2)) i (var (i - 3)) (var (i - 4))
    (var (i - 5)) (var (i - 6)) (var (i - 7))) (rev (seq 0 fib_size)) in
  let core_z := core (var 0) in
  let gamma := fibration ++ [maps [core_z] core_z; star] in
  let C := core (var (S fib_size)) in
  let E := itself C (Fam v s (vs 0 fib_size)) in
  let es := carrier_over_core v s C in
  let k := total entry_size es in
  let a := field (maps [wk k C] (var (k - 1))) [None] in
  let oa := over (wk (S k) (var fib_size)) in
  let wa := over_value (wkv (S (S k)) E) None in
  T gamma (gen (Sg First (wa :: oa :: a :: es)) 0).

Local Definition last_comma_prefix :=
  [field (maps [var 0] (wk 1 (core (var 1)))) [Some 1]; carrier].

Local Definition last_over_comma flip :=
  let C := core_at last_comma_prefix (var 1) in
  let S_ := gen (comma_ob_sg flip 1 (wk 2 (var 2)) (var 1) C (wk 2 (var 0)) (var 0)) 0 in
  Sg Last (field (maps [S_] top) [Some 2] :: last_comma_prefix).

Example last_over_comma_with_ambient_projection_forms flip :
  term_b 12 [] [] None (structure (var 1) (last_over_comma flip)) = true.
Proof. destruct flip; vm_compute; reflexivity. Qed.

Example last_comma_opposite_leg_has_a_displayed_ambient_projection :
  check_lies (checks_at 6) [] (var 1) last_comma_prefix (wk 2 (var 2)) = None /\
  demanded_projection (checks_at 6) [] (var 1) last_comma_prefix
    (wk 2 (var 2)) (wk 2 (var 0)) = true.
Proof. vm_compute. now split. Qed.

Definition core_slice_projection_tests (_ : unit) : list test :=
  both (fun v s =>
    let P := core_slice_composite v s in
    [signature_ok P;
     T (ambient v s) (gen P 0);
     signature_ok (core_slice_object_in_map_position v s);
     unrecorded_core_projection v s]) ++
  map (fun flip => T [maps [var 1] (core (var 0)); star; star] (gen (last_over_comma flip) 0))
    [false; true].

Definition core_slice_refusals (_ : unit) : list test :=
  both (fun v s =>
    let es := carrier_over_core v s base in
    let k := total entry_size es in
    let C := wk k base in
    [signature_ok (Sg First (carrier_over_core v s around));
     J (j_side (s_any (Sg First (carrier_over_core v s around))));
     J (j_side (s_any (Sg First (field (maps [C] (var (k - 3))) [None] :: es))))] ++
    match point_over_core v s with
    | value :: core_cell :: a :: es =>
        [signature_ok (core_slice_wrong_source v s);
         signature_ok (Sg First (value :: a :: es));
         signature_ok (Sg First (core_cell :: a :: es));
         J (j_side (s_any (Sg First (carrier :: first_part value :: core_cell :: a :: es))));
         T (ambient v s) (gen (core_slice_object_in_map_position v s) 0)]
    | _ => []
    end).

Definition core_slice_contractions v s (from_total : bool) (_ : unit) : list test :=
  let es := if from_total then point_from_total v s else point_over_core v s in
  let Γ := ambient v s in let P := Sg First es in
  lift_ok Γ P ++ mor_ok Γ P.
