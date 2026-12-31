(* A lift starting in a selected component stays in that component. *)
From CaTTExp.Soundness Require Import Shapes ShapeEZ ShapeSections ShapeMatchingPaths.

Section SelectedValues.
  Context {Q : ShapePresheaf} (member : forall J, shape_value Q J -> Prop).
  Context (member_stable : forall J K (f : ShapeMap J K) x,
    member K x -> member J (shape_restrict Q f x)).
  Context (member_irrelevant : forall J x (h h' : member J x), h = h').

  Local Lemma selected_value_ext J (x y : { x : shape_value Q J | member J x }) :
    proj1_sig x = proj1_sig y -> x = y.
  Proof. destruct x, y; cbn. intros ->. f_equal. apply member_irrelevant. Qed.

  Definition selected_shape_values : ShapePresheaf.
  Proof.
    refine {| shape_value := fun J => { x : shape_value Q J | member J x };
      shape_restrict := fun J K f x =>
        exist (member J) (shape_restrict Q f (proj1_sig x))
          (member_stable J K f (proj1_sig x) (proj2_sig x)) |}.
    - intros. apply selected_value_ext. apply shape_restrict_id.
    - intros. apply selected_value_ext. apply shape_restrict_comp.
  Defined.
End SelectedValues.

Section RestrictPaths.
  Context {P Q : ShapePresheaf} (p : ShapePresheafMap Q P) (paths : ShapeMatchingPaths p).
  Context (member : forall J, shape_value Q J -> Prop).
  Context (member_stable : forall J K (f : ShapeMap J K) x,
    member K x -> member J (shape_restrict Q f x)).
  Context (member_irrelevant : forall J x (h h' : member J x), h = h').
  Context (member_in_component : forall J e,
    member J (fst (map_shape_value (matching_path_ends paths) J e)) ->
    member J (snd (map_shape_value (matching_path_ends paths) J e))).

  Local Abbreviation Selected := (selected_shape_values member member_stable member_irrelevant).
  Local Abbreviation Paths := (matching_path_space paths).
  Local Abbreviation ends := (matching_path_ends paths).

  Definition selected_shape_projection : ShapePresheafMap Selected P.
  Proof.
    refine (Build_ShapePresheafMap Selected P (fun J x => map_shape_value p J (proj1_sig x)) _).
    intros. apply (map_shape_restrict _ _ p).
  Defined.

  Local Definition path_member J (e : shape_value Paths J) : Prop :=
    member J (fst (map_shape_value ends J e)).

  Local Lemma path_member_stable J K (f : ShapeMap J K) e :
    path_member K e -> path_member J (shape_restrict Paths f e).
  Proof. unfold path_member. rewrite map_shape_restrict. apply member_stable. Qed.

  Local Definition path_member_irrelevant J e (h h' : path_member J e) : h = h' :=
    member_irrelevant _ _ h h'.

  Local Abbreviation SelectedPaths :=
    (selected_shape_values path_member path_member_stable path_member_irrelevant).

  Local Definition selected_path_ends : ShapePresheafMap SelectedPaths (shape_endpoint_pairs Selected).
  Proof.
    refine (Build_ShapePresheafMap SelectedPaths (shape_endpoint_pairs Selected) (fun J e =>
      (exist (member J) (fst (map_shape_value ends J (proj1_sig e))) (proj2_sig e),
        exist (member J) (snd (map_shape_value ends J (proj1_sig e)))
          (member_in_component J (proj1_sig e) (proj2_sig e)))) _).
    intros J K f e. apply injective_projections; apply (selected_value_ext member member_irrelevant).
    - change (fst (map_shape_value ends J (shape_restrict Paths f (proj1_sig e))) =
        shape_restrict Q f (fst (map_shape_value ends K (proj1_sig e)))).
      now rewrite map_shape_restrict.
    - change (snd (map_shape_value ends J (shape_restrict Paths f (proj1_sig e))) =
        shape_restrict Q f (snd (map_shape_value ends K (proj1_sig e)))).
      now rewrite map_shape_restrict.
  Defined.

  Local Definition underlying_path_boundary J (b : ShapeBoundary SelectedPaths J) : ShapeBoundary Paths J.
  Proof.
    refine (Build_ShapeBoundary Paths J (fun K f face lower => proj1_sig (boundary_value b K f face lower)) _).
    intros L K f g face_f lower_K face_fg lower_L face_g.
    exact (f_equal (@proj1_sig _ (path_member L))
      (boundary_restrict _ _ b L K f g face_f lower_K face_fg lower_L face_g)).
  Defined.

  Theorem matching_paths_on_selected_components : ShapeMatchingPaths selected_shape_projection.
  Proof.
    refine {| matching_path_space := SelectedPaths; matching_path_ends := selected_path_ends |}.
    - intros J e. exact (matching_path_same_fiber paths J (proj1_sig e)).
    - intros J start b source.
      assert (starts : forall K f face lower,
        fst (map_shape_value ends K (boundary_value (underlying_path_boundary J b) K f face lower)) =
        shape_restrict Q f (proj1_sig start)).
      { intros. exact (f_equal (@proj1_sig _ (member K)) (source K f face lower)). }
      destruct (lift_matching_path paths J (proj1_sig start) (underlying_path_boundary J b) starts)
        as [e [from_start over_boundary]].
      assert (stays : path_member J e) by (unfold path_member; rewrite from_start; exact (proj2_sig start)).
      exists (exist (path_member J) e stays). split.
      + now apply (selected_value_ext member member_irrelevant).
      + intros K f face lower. apply (selected_value_ext path_member path_member_irrelevant).
        exact (over_boundary K f face lower).
  Defined.
End RestrictPaths.
