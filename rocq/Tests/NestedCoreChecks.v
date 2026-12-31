(* Nested structures over Core in the sources of operations and (nat) motives. *)
From Stdlib Require Import List.
From CaTTExp.Tests Require Import Common.
Import ListNotations.

Local Definition projected B := [proj (wk 1 B); carrier].

(* The ambient context has objects Z and Y and points of Core(Z) and Core(Y).
   A point is presented as a map from the terminal object. *)
Local Definition ambient :=
  [maps [top] (core (var 2)); maps [top] (core (var 0)); star; star].
Local Definition Z_core := core (var 3).
Local Definition Y_core := core (var 2).
Local Definition const_to X B p := thenm X top B (bang X) p.

(* U with El, V, and f : T → V over the given projection to B. *)
Local Definition inner_over B T (projection : nat -> tm) :=
  let tail := projected (wk (2 + fib_size) B) ++ el Cocart After :: projected B in
  let k := total entry_size tail in
  let a := field (maps [wk k T] (var 1)) [None] in
  Sg First (over (wk 1 (projection k)) :: a :: tail).

Local Definition inner B p T :=
  inner_over B T (fun k => const_to (wk k T) (wk k B) (wk k p)).

Local Definition ambient_inner es :=
  let k := total entry_size es in
  inner (wk k Z_core) (var k) (var (k - 1)).

Local Definition unbased_outer :=
  Sg First [field (maps [gen (ambient_inner [carrier]) 0] (var 0)) [Some 1]; carrier].

Local Definition based_outer :=
  let es := projected Y_core in
  let S_ := gen (ambient_inner es) 0 in
  let a := field (maps [S_] (var 1)) [Some 1] in
  let w := const_to S_ (wk 2 Y_core) (var 3) in
  Sg First (over (wk 1 w) :: a :: es).

Local Definition accepted_signature P :=
  run_at [] 20 1 [] (j_side (s_signature P)) = fine.

(* Check the actual (nat) motive of S(h) for the recorded prefix. *)
Local Definition recorded_source_condition Γ es S_ (expected : judgment -> result_) :=
  let P := Sg First es in
  let s := gens P in
  let t := vs (sg_mor P) (sg_size P) in
  let h := vs 0 (sg_mor P) in
  match snd (object_source_map First es s t h (gen S_ 0)) with
  | con (ordinary_motive (eMor Q σ)) C _ _ =>
      match contracts_to Γ (eMor Q σ) with
      | Some K =>
          let J := condition K C in
          run_at [] 20 1 [] J = expected J
      | None => False
      end
  | _ => False
  end.

Example nested_ambient_core_in_unbased_signature :
  accepted_signature unbased_outer /\
  recorded_source_condition ambient [carrier] (ambient_inner [carrier]) (fun _ => fine).
Proof. split; vm_compute; reflexivity. Qed.

Example nested_ambient_core_in_differently_based_signature :
  accepted_signature based_outer /\
  let es := projected Y_core in
  recorded_source_condition ambient es (ambient_inner es) (fun _ => fine) /\
  recorded_source_condition ambient [carrier] (ambient_inner [carrier]) (fun _ => fine).
Proof. vm_compute. now repeat split. Qed.

Local Definition using_source P :=
  Sg First [field (maps [gen P 0] (var 0)) [Some 1]; carrier].

Local Definition formed_carrier Γ P := j_tm Γ (gen P 0) star.
Local Definition invalid_signature P := side_fails (j_side (s_signature P)).

(* Core(T) is ambient when the inner signature is checked on its own.
   The same base varies when the outer carrier T is an open place. *)
Local Definition varying_core :=
  Sg First (el Cocart After :: projected (core (var 0))).

Example nested_varying_core_is_refused :
  accepted_signature varying_core /\
  run_at [] 20 96 [] (formed_carrier [] (using_source varying_core)) =
    invalid_signature (using_source varying_core) /\
  recorded_source_condition [] [carrier] varying_core side_fails.
Proof. vm_compute. now repeat split. Qed.

(* T is used as a fixed input beside W in the last signature. It can
   instead occur in the target of the map out of W. *)
Local Definition closed_last :=
  Sg Last [field (maps [var 1; var 0] top) [None; Some 1]; carrier].
Local Definition open_last :=
  Sg Last [field (maps [var 0] (var 1)) [Some 1]; carrier].

Example nested_closed_place_is_refused :
  run_at [] 20 96 [] (formed_carrier [star] closed_last) = fine /\
  run_at [] 20 96 [] (formed_carrier [] (using_source closed_last)) =
    invalid_signature (using_source closed_last) /\
  recorded_source_condition [] [carrier] closed_last side_fails.
Proof. vm_compute. now repeat split. Qed.

Example nested_open_last_target_is_accepted :
  run_at [] 20 96 [] (formed_carrier [] (using_source open_last)) = fine /\
  recorded_source_condition [] [carrier] open_last (fun _ => fine).
Proof. vm_compute. now split. Qed.

(* The enclosing side check may use a dummy Core base for placement.
   Formation still checks the inner signature against its declared base Z. *)
Local Definition generic_base := [maps [top] (var 0); star].
Local Definition noncore_inner := inner (var 2) (var 1) (var 0).

Example nested_noncore_dual_base_is_refused_at_formation :
  run_at [] 20 96 [] (formed_carrier generic_base (using_source noncore_inner)) =
    invalid_signature noncore_inner.
Proof. vm_compute. reflexivity. Qed.

(* T over an ordinary object Z. Its displayed map is the projection used by
   the inner field. El makes the inner signature fail its own (form) check. *)
Module OrdinaryBase.
  Local Definition family_entries (with_el : bool) :=
    if with_el then [el Cocart After] else [].

  Local Definition inner_shape with_el :=
    let tail := family_entries with_el ++ [proj (var 3); carrier] in
    let k := total entry_size tail in
    Sg First
      (over (wk 1 (var (k + 2))) :: field (maps [var (k + 3)] (var 1)) [None] ::
       proj (var (k + 3)) :: carrier :: tail).

  Local Definition outer_shape with_el :=
    Sg First
      [over (wk 1 (gen (inner_shape with_el) 1));
       field (maps [gen (inner_shape with_el) 0] (var 1)) [Some 2]; proj (var 1); carrier].

  Example nested_over_an_object :
    run [] 400 [] (j_ctx [star]) = fine /\
    run [] 400 [star] (formed_carrier [star] (outer_shape false)) = fine.
  Proof. vm_compute. now split. Qed.

  Example place_of_two_bases :
    side_b_at 60 (s_signature (outer_shape true)) = true.
  Proof. vm_compute. reflexivity. Qed.

  Example nested_two_bases_refused :
    run [] 400 [star] (formed_carrier [star] (outer_shape true)) = invalid_signature (inner_shape true).
  Proof. vm_compute. reflexivity. Qed.
End OrdinaryBase.

(* At a common Core the inner source can use T's displayed projection. *)
Local Definition relative_inner B es :=
  let k := total entry_size es in
  inner_over (wk k B) (var (k - 1)) (fun j => var (j + k - 2)).

Local Definition relative_outer :=
  let es := projected (core top) in
  let P := relative_inner (core top) es in
  let a := field (maps [gen P 0] (var 1)) [Some 2] in
  Sg First (over (wk 1 (gen P 1)) :: a :: es).

(* Adding El to T requires the source's projection to the same Core as T.
   The value of a is a pullback of an ambient family over that Core. *)
Local Definition sliced_base := wk fib_size Y_core.
Local Definition sliced_prefix := el Cocart After :: projected sliced_base.
Local Definition sliced_width := total entry_size sliced_prefix.
Local Definition sliced_inner (same_core : bool) :=
  if same_core then relative_inner sliced_base sliced_prefix
  else inner (wk (sliced_width + fib_size) Z_core) (var (sliced_width + fib_size))
    (var (sliced_width - 1)).

Local Definition sliced_outer (same_core : bool) :=
  let P := sliced_inner same_core in
  let S_ := gen P 0 in
  let B := wk sliced_width sliced_base in
  let q := if same_core then gen P 1
           else const_to S_ B (var (sliced_width + fib_size + 1)) in
  let r := Some (if same_core then 2 else 1) in
  let F := Fam Cocart After (vs sliced_width fib_size) in
  Sg First (over_value (wkv 2 (pulled S_ q B F)) r :: over (wk 1 q) ::
    field (maps [S_] (var (sliced_width - 1))) [r] :: sliced_prefix).

Local Definition sliced_context :=
  sub_ctx (at_ [Y_core]) (firstn fib_size (sg_ctx [el Cocart After; carrier])) ++ ambient.

Example nested_different_core_with_el_lacks_slice_projection :
  let Y := var (fib_size + 2) in
  placed_b 18 FirstOnly [] [] (Some Y) (sliced_outer false) = true /\
  lies_b 18 [] Y sliced_prefix (gen (sliced_inner false) 0) = None.
Proof. split; vm_compute; reflexivity. Qed.

(* Reflexivity requires the full type of the lift, including its (nat) terms. *)
Local Definition reflexive_lift Γ P i : test :=
  let s := gens P in
  let t := lft P s i in
  let A := mor_ty First (entries P) i s s (lifts P s i) (one_mor First (entries P) s) in
  J (j_tm Γ (reflT A t) (eqT A t t)).

Definition nested_core_acceptances (_ : unit) : list test :=
  [reflexive_lift [] relative_outer 2;
   reflexive_lift [] relative_outer 3;
   reflexive_lift ambient unbased_outer 1;
   reflexive_lift ambient based_outer 2;
   T sliced_context (gen (sliced_outer true) 0)].

Definition nested_core_refusals (_ : unit) : list test :=
  let P := sliced_outer false in
  [refuses_at (formed_carrier sliced_context P) (j_side (s_signature P))].
