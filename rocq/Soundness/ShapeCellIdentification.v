(* A relative cylinder attachment for one identified cell in the
   coherence package of theorem-r-proof.md, §4.1. *)
From CaTTExp.Soundness Require Import ShapeMappingHorn.

Local Infix "∘" := mapping_comp (at level 40, left associativity).
Local Arguments interval_object {_ _} _.
Local Arguments interval_start {_ _} _.
Local Arguments interval_end {_ _} _.
Local Arguments interval_collapse {_ _} _.

Section Pushout.
  Context {C : MappingCategory}.
  Local Abbreviation Ob := (mapping_object C).
  Local Abbreviation Hom := (mapping_hom C).
  Context {A B E : Ob} (k : Hom A B) (a : Hom A E).

  Record MappingPushout := {
    mapping_pushout_object : Ob;
    pushout_include : Hom E mapping_pushout_object;
    pushout_attach : Hom B mapping_pushout_object;
    pushout_overlap : pushout_include ∘ a = pushout_attach ∘ k;
    pushout_assemble : forall X (e : Hom E X) (g : Hom B X),
      e ∘ a = g ∘ k -> Hom mapping_pushout_object X;
    pushout_assemble_include : forall X e g same,
      pushout_assemble X e g same ∘ pushout_include = e;
    pushout_assemble_attach : forall X e g same,
      pushout_assemble X e g same ∘ pushout_attach = g;
    pushout_ext : forall X (u v : Hom mapping_pushout_object X),
      u ∘ pushout_include = v ∘ pushout_include ->
      u ∘ pushout_attach = v ∘ pushout_attach -> u = v;
  }.

  Context (P : MappingPushout).

  Theorem mapping_pushout_cobase_lifts {X Y : Ob} (p : Hom X Y) :
    MappingRightLiftingProperty k p -> MappingRightLiftingProperty (pushout_include P) p.
  Proof.
    intros lift e b square.
    assert (agree : p ∘ (e ∘ a) = (b ∘ pushout_attach P) ∘ k).
    { rewrite mapping_comp_assoc, square, <- !mapping_comp_assoc, pushout_overlap.
      reflexivity. }
    destruct (lift (e ∘ a) (b ∘ pushout_attach P) agree) as [g [over projects]].
    exists (pushout_assemble P X e g (eq_sym over)). split.
    - apply pushout_assemble_include.
    - apply (pushout_ext P).
      + now rewrite <- mapping_comp_assoc, pushout_assemble_include.
      + now rewrite <- mapping_comp_assoc, pushout_assemble_attach.
  Qed.
End Pushout.

Section Identification.
  Context {C : MappingCategory}.
  Local Abbreviation Ob := (mapping_object C).
  Local Abbreviation Hom := (mapping_hom C).
  Context {B D E : Ob} (boundary : Hom B D) (IB : MappingInterval B) (ID : MappingInterval D)
    (boundary_interval : Hom (interval_object IB) (interval_object ID))
    (start_natural : interval_start ID ∘ boundary = boundary_interval ∘ interval_start IB)
    (H : StartHornPushout IB boundary).
  Local Arguments horn_vertex {_ _ _ _ _} _.
  Local Arguments horn_prescribed {_ _ _ _ _} _.
  Local Arguments horn_assemble {_ _ _ _ _} _ {_} _ _ _.
  Local Arguments horn_assemble_vertex {_ _ _ _ _} _ {_} _ _ _.
  Local Arguments horn_assemble_prescribed {_ _ _ _ _} _ {_} _ _ _.
  Local Arguments horn_ext {_ _ _ _ _} _ {_} _ _ _ _.
  Local Abbreviation horn := (start_horn_pushout_product IB ID boundary boundary_interval start_natural H).

  Context (cell : Hom D E).

  Definition identification_attaching_map : Hom (start_horn_object IB boundary H) E.
  Proof.
    refine (horn_assemble H cell ((cell ∘ boundary) ∘ interval_collapse IB) _).
    rewrite <- mapping_comp_assoc, interval_collapse_start. symmetry. apply mapping_comp_id_right.
  Defined.

  Context (P : MappingPushout horn identification_attaching_map).
  Local Arguments mapping_pushout_object {_ _ _ _ _ _} _.
  Local Arguments pushout_include {_ _ _ _ _ _} _.
  Local Arguments pushout_attach {_ _ _ _ _ _} _.
  Local Arguments pushout_assemble {_ _ _ _ _ _} _ {_} _ _ _.

  Local Lemma horn_start : horn ∘ horn_vertex H = interval_start ID.
  Proof. apply horn_assemble_vertex. Qed.

  Local Lemma attach_start : identification_attaching_map ∘ horn_vertex H = cell.
  Proof. apply horn_assemble_vertex. Qed.

  Local Lemma horn_boundary : horn ∘ horn_prescribed H = boundary_interval.
  Proof. apply horn_assemble_prescribed. Qed.

  Local Lemma attach_boundary : identification_attaching_map ∘ horn_prescribed H =
    (cell ∘ boundary) ∘ interval_collapse IB.
  Proof. apply horn_assemble_prescribed. Qed.

  Definition identification_cell :
    Hom D (mapping_pushout_object P) := pushout_attach P ∘ interval_end ID.

  Theorem identification_cell_path_readout {X : Ob} (v : Hom (mapping_pushout_object P) X) :
    (v ∘ pushout_attach P) ∘ interval_start ID = (v ∘ pushout_include P) ∘ cell /\
    (v ∘ pushout_attach P) ∘ boundary_interval =
      ((v ∘ pushout_include P) ∘ cell ∘ boundary) ∘ interval_collapse IB.
  Proof.
    assert (over : (v ∘ pushout_include P) ∘ identification_attaching_map =
      (v ∘ pushout_attach P) ∘ horn).
    { rewrite <- !mapping_comp_assoc, pushout_overlap. reflexivity. }
    split.
    - pose proof (f_equal (fun u => u ∘ horn_vertex H) over) as start.
      change (((v ∘ pushout_include P) ∘ identification_attaching_map) ∘ horn_vertex H =
        ((v ∘ pushout_attach P) ∘ horn) ∘ horn_vertex H) in start.
      rewrite <- !mapping_comp_assoc, attach_start, horn_start in start.
      symmetry. now rewrite !mapping_comp_assoc in start.
    - pose proof (f_equal (fun u => u ∘ horn_prescribed H) over) as fixed.
      change (((v ∘ pushout_include P) ∘ identification_attaching_map) ∘ horn_prescribed H =
        ((v ∘ pushout_attach P) ∘ horn) ∘ horn_prescribed H) in fixed.
      rewrite <- !mapping_comp_assoc, attach_boundary, horn_boundary in fixed.
      symmetry. now rewrite !mapping_comp_assoc in fixed.
  Qed.

  Definition assemble_identification {X : Ob} (d : Hom E X) (path : Hom (interval_object ID) X)
    (at_start : path ∘ interval_start ID = d ∘ cell)
    (fixed : path ∘ boundary_interval = (d ∘ cell ∘ boundary) ∘ interval_collapse IB) :
    Hom (mapping_pushout_object P) X.
  Proof.
    refine (pushout_assemble P d path _). apply (horn_ext H).
    - rewrite <- !mapping_comp_assoc, attach_start, horn_start. symmetry. exact at_start.
    - rewrite <- !mapping_comp_assoc, attach_boundary, horn_boundary.
      symmetry. rewrite <- !mapping_comp_assoc. now rewrite <- !mapping_comp_assoc in fixed.
  Defined.

  Lemma assemble_identification_prescribed {X} (d : Hom E X) path at_start fixed :
    assemble_identification d path at_start fixed ∘ pushout_include P = d.
  Proof. apply pushout_assemble_include. Qed.

  Lemma assemble_identification_path {X} (d : Hom E X) path at_start fixed :
    assemble_identification d path at_start fixed ∘ pushout_attach P = path.
  Proof. apply pushout_assemble_attach. Qed.

  Theorem identified_cell_is_over_boundary
    (end_natural : interval_end ID ∘ boundary = boundary_interval ∘ interval_end IB) :
    identification_cell ∘ boundary = pushout_include P ∘ cell ∘ boundary.
  Proof.
    pose proof (proj2 (identification_cell_path_readout (mapping_id C (mapping_pushout_object P)))) as fixed.
    rewrite !mapping_comp_id_left in fixed.
    unfold identification_cell. rewrite <- mapping_comp_assoc, end_natural, mapping_comp_assoc, fixed.
    rewrite <- mapping_comp_assoc, interval_collapse_end. apply mapping_comp_id_right.
  Qed.
End Identification.
