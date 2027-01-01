(* Fibrewise and non-fibrewise U(Ψ) motives in the pointed-Core signature. *)
From CaTTExp.Tests Require Import Common.

(* The ambient X and c are the source structure. The contraction binds a
   second X and c and the two components of the morphism into it. *)
Local Definition pointed_core_signature := Sg First
  [field (maps [top] (core (var 0))) [None]; carrier].
Local Definition pointed_core_context := sg_ctx (entries pointed_core_signature).

Local Definition pointed_core_source := core (var 5).
Local Definition pointed_core_target := core (var 3).

Local Definition core_of_morphism :=
  let B := core_sg (var 5) in
  let j := thenm (gen B 0) (var 5) (var 3) (gen B 1) (var 1) in
  lft (core_sg (var 3)) [gen B 5; gen B 4; gen B 3; gen B 2; j; gen B 0] 0.

Local Definition nested_first (with_point : bool) :=
  let es := [proj (wk 1 pointed_core_target); carrier] in
  Sg First (if with_point then over (wk 3 (var 2)) ::
    field (maps [top] (var 1)) [None] :: es else es).

Local Definition nested_last (with_cell : bool) :=
  let p := field (maps [var 0] (wk 1 pointed_core_target)) [Some 1] in
  let W := var 1 in
  let B := wk 2 pointed_core_target in
  let c := wk 2 (var 2) in
  Sg Last (if with_cell then field (eqT (maps [W] B) (var 0)
    (thenm W top B (bang W) c)) [Some 1] :: [p; carrier] else [p; carrier]).

Local Definition source_structure := [var 0; var 1].
Local Definition identity_arguments :=
  one_mor First (entries pointed_core_signature) source_structure ++ source_structure.

Local Definition nested_contraction (P : sg) : judgment * judgment :=
  let w := motive_after (structure (var 3) P) core_of_morphism in
  let M := family_motive pointed_core_signature source_structure
    [pointed_core_source] None w w in
  let W := motive_total pointed_core_source w in
  let W_at_point := sub (at_ identity_arguments) W in
  let C := eqT star W W in
  let subject := j_tm pointed_core_context
    (con M C (reflT star W_at_point) identity_arguments)
    (C[^ identity_arguments]) in
  let premise := match contracts_to pointed_core_context (motive_tel M) with
    | Some K => j_natural (telescope K ++ pointed_core_context)
        pointed_core_signature C (motive_data M)
    | None => j_ctx []
    end in
  (subject, premise).

Local Definition contraction_control P := J (fst (nested_contraction P)).
Local Definition contraction_refusal P :=
  let '(subject, premise) := nested_contraction P in refuses_at subject premise.
Local Definition contraction_premise_refusal P :=
  let premise := snd (nested_contraction P) in refuses_at premise premise.

Local Definition pointed_core_placement := J (j_side (s_any pointed_core_signature)).

Definition nested_core_signature_tests (_ : unit) : list test :=
  [pointed_core_placement].

Definition nested_core_premise_refusals (_ : unit) : list test :=
  [contraction_premise_refusal (nested_first true);
   contraction_premise_refusal (nested_last true)].

Definition nested_core_contraction_acceptances (_ : unit) : list test :=
  nested_core_signature_tests tt ++
  [contraction_control (nested_first false); contraction_control (nested_last false)].

Definition nested_core_contraction_refusals (_ : unit) : list test :=
  let first := j_side (s_signature pointed_core_signature) in
  let last := j_side (s_signature (Sg Last (entries pointed_core_signature))) in
  [refuses_at first first; refuses_at last last;
   contraction_refusal (nested_first true); contraction_refusal (nested_last true)].
