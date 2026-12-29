(* Candidate recovery for comparisons written in Core(Z) slices. *)
From CaTTExp.Checker Require Export Check.

Definition slice_source_candidate (A : ty) (w : tm) : option tm :=
  match A, w with
  | maps _ _, _ => Some (unwk 1 w)
  | _, coh _ _ (_ :: q :: _ :: _) => Some (unwk 1 q)
  | _, _ => None
  end.

Definition displayed_coherence_args (t : tm) : list tm :=
  match t with coh _ _ args => args | _ => [] end.

Definition postcomposition_argument_index (H : hom) : nat :=
  match faces H with [] => 0 | _ => S (length (face_args H)) end.

Definition slice_target_candidate (A comparison : ty) : option tm :=
  match comparison with
  | cell Eq _ _ compared _ =>
      option_map (unwk 1)
        (nth_error (displayed_coherence_args compared) (postcomposition_argument_index (view (wk_ty 1 A))))
  | _ => None
  end.

(* This recognizes the ambient leaf permitted by the current raw side rule.
   The three weakenings do not test type formation or any fibration data. *)
Definition raw_ambient_projection_b hid Z vis S_ q : bool :=
  let width := total entry_size (vis ++ hid) in
  over_last (total entry_size hid) (core Z) &&
  over_last width S_ && over_last width q.

Definition slice_carrier_projection (Z : tm) (vis : list entry) (i : nat) : option tm :=
  match i with
  | 0 => None
  | S j =>
      if is_carrier vis i then
        match nth_error (sg_ctx vis) j with
        | Some A =>
            if eqty (wk_ty i A) (maps [var i] (core_at vis Z)) then Some (var j) else None
        | None => None
        end
      else None
  end.

Definition projection_test := list entry -> tm -> list entry -> tm -> tm -> bool.
Definition list_projection_test := list entry -> tm -> list entry -> list tm -> tm -> bool.

Definition demanded_projection previous : projection_test :=
  fun hid Z vis S_ q =>
    raw_ambient_projection_b hid Z vis S_ q ||
    match check_lies previous hid Z vis S_ with
    | Some found => eqtm found q
    | None => false
    end.

Definition list_disk_projection_b (source : projection_test) hid Z vis flip S_ D q : bool :=
  match D with
  | gen P 0 =>
      let k := (length (entries P) - 1) / 2 in
      eqtm D (disk k) &&
        match hd_error (displayed_coherence_args q) with
        | Some p => eqtm q (list_proj flip S_ k (core_at vis Z) p) && source hid Z vis S_ p
        | None => false
        end
  | _ => false
  end.

Definition displayed_list_projection_b (source : projection_test) : list_projection_test :=
  fun hid Z vis inputs q =>
    match inputs with
    | [S_] => source hid Z vis S_ q
    | [a; b] =>
        list_disk_projection_b source hid Z vis false a b q ||
        list_disk_projection_b source hid Z vis true b a q
    | _ => false
    end.

Definition first_comparison_b (sources : list_projection_test) hid Z vis es A w : bool :=
  match snd (base_type A), slice_source_candidate A w with
  | var i, Some q =>
      is_carrier es i &&
      match slice_carrier_projection Z (es ++ vis) i with
      | Some q' => sources hid Z (es ++ vis) (fst (base_type A)) q &&
          slice_right_test A (core_at (es ++ vis) Z) q' q w
      | None => false
      end
  | _, _ => false
  end.

Definition last_comparison_b (sources : list_projection_test) (target : projection_test)
  hid Z vis A comparison : bool :=
  match comparison, slice_target_candidate A comparison with
  | cell Eq _ _ _ w, Some q' =>
      match slice_source_candidate A w with
      | Some q =>
          let C := core_at vis Z in
          let c := followed A C q' in
          sources hid Z vis (fst (base_type A)) q &&
            target hid Z vis (snd (base_type A)) q' &&
            eqty comparison (eqT (ty_of (hom_of c)) (term c) w) &&
            slice_right_test A C q' q w
      | None => false
      end
  | _, _ => false
  end.

(* A local replacement for the comparison cases of [sliced_step]. It keeps
   the other checks and their existing fuel discipline. *)
Definition recovered_sliced_step previous hid Z vis es : bool :=
  sliced_step previous hid Z vis es ||
  let source := demanded_projection previous in
  let sources := displayed_list_projection_b source in
  match es with
  | over w :: field A _ :: rest =>
      first_comparison_b sources hid Z vis rest A w &&
        check_sliced previous hid Z vis rest
  | field comparison _ :: field A _ :: rest =>
      last_comparison_b sources source hid Z (rest ++ vis) A comparison &&
        check_sliced previous hid Z vis rest
  | _ => false
  end.

Definition displayed_comma_sides_b (source : projection_test) hid Z vis N Q a x p :=
  (fixed_in_b vis hid N && fixed_in_b vis hid Q && fixed_in_b vis hid a) ||
  (eqtm Q (core_at vis Z) && eqtm x p && source hid Z vis N a).

Definition displayed_comma_projection_b (source : projection_test) hid Z vis flip P demanded :=
  match comma_args flip P, displayed_coherence_args demanded with
  | Some (_, N, X, Q, a, x), p :: _ =>
      let C := core_at vis Z in
      eqtm demanded (thenm (gen P 0) X C (gen P (comma_leg flip)) p) &&
      source hid Z vis X p &&
      displayed_comma_sides_b source hid Z vis N Q a x p
  | _, _ => false
  end.

Definition ordinary_carrier_projection source hid Z vis flip P : option tm :=
  match comma_args flip P with
  | Some (_, N, var i, Q, a, x) =>
      match slice_carrier_projection Z vis i with
      | Some p =>
          if displayed_comma_sides_b source hid Z vis N Q a x p
          then Some (thenm (gen P 0) (var i) (core_at vis Z) (gen P (comma_leg flip)) p)
          else None
      | None => None
      end
  | _ => None
  end.
