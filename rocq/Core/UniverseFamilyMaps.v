(* A last structure representing maps between two families at a pair of
   labels. The domain of evaluation is the permitted comma extension of
   the carrier by the fixed source family. Over a groupoid of source
   labels it presents the pullback description used in S139. *)
From Stdlib Require Import Lists.List Bool.Bool.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.StructureNames
  Core.Structures Core.Kernel Core.FibData Core.LastLifts Core.Fill Core.Contract Core.Cells.
Import ListNotations.

Local Abbreviation term := (Tm Fill.K).
Local Abbreviation v := (@var Fill.K).
Local Abbreviation st := (@structure Fill.fill_name).
Local Abbreviation check := (Typing.checks Fill.K Fill.base 60).

Definition source_extension (E P p W x : term) : term :=
  ext_head st true E P p W x.

Definition extension_label (E P p W x : term) : term :=
  at_head st s_gen false 5 7 (sig_ix (ext_sig true))
    (subs [E; P; p; W; x]).

(* Parameters E → P and F → K. The structure has W with labels x and y,
   an evaluation e, and a path from e followed by F → K to y pulled back
   along the comma projection. *)
Definition family_map_parameters : Ctx Fill.K :=
  ctx [star; star; ob 0 1; star; star; ob 3 4].

Definition family_map_signature : Ctx Fill.K :=
  let W := v 6 in
  let U := source_extension (v 0) (v 1) (v 2) W (v 7) in
  let label := extension_label (v 0) (v 1) (v 2) W (v 7) in
  extend (extend (extend (extend (extend family_map_parameters
    star) (ob 6 1)) (ob 6 4)) (hom U (v 3)))
    (eqv (hom U (v 4)) (comp U (v 3) (v 9) (v 4) (v 5))
      (comp U W label (v 4) (v 8))).

Definition family_map_head kind index (arguments : Sub Fill.K) : term :=
  at_head st kind false 6 index (sig_ix family_map_signature) arguments.

Definition family_maps := family_map_head s_form 6.
Definition source_label := family_map_head s_gen 7.
Definition target_label := family_map_head s_gen 8.
Definition evaluate := family_map_head s_gen 9.
Definition evaluate_over := family_map_head s_gen 10.
Definition family_map_lift := family_map_head s_lift 6.

Local Abbreviation parameters := (ids (K := Fill.K) 6).
Local Abbreviation M := (family_maps parameters).
Local Abbreviation U :=
  (source_extension (v 0) (v 1) (v 2) M (source_label parameters)).
Local Abbreviation label :=
  (extension_label (v 0) (v 1) (v 2) M (source_label parameters)).

Lemma family_maps_checked : check family_map_parameters M star = true.
Proof. vm_compute. reflexivity. Qed.

Lemma family_labels_checked :
  check family_map_parameters (source_label parameters) (hom M (v 1)) = true /\
  check family_map_parameters (target_label parameters) (hom M (v 4)) = true.
Proof. vm_compute. split; reflexivity. Qed.

Lemma evaluate_checked :
  check family_map_parameters (evaluate parameters) (hom U (v 3)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma evaluate_over_checked :
  check family_map_parameters (evaluate_over parameters)
    (eqv (hom U (v 4))
      (comp U (v 3) (evaluate parameters) (v 4) (v 5))
      (comp U M label (v 4) (target_label parameters))) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma family_map_lift_checked :
  check family_map_signature (family_map_lift (ids 11)) (hom (v 6) M) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma family_maps_ok : ok_tm Fill.K Fill.base family_map_parameters M star.
Proof. exact (snd (checks_sound Fill.K Fill.base 60 _ _ _ family_maps_checked)). Qed.

Lemma family_map_lift_ok :
  ok_tm Fill.K Fill.base family_map_signature (family_map_lift (ids 11)) (hom (v 6) M).
Proof. exact (snd (checks_sound Fill.K Fill.base 60 _ _ _ family_map_lift_checked)). Qed.

(* The universal comparison of a map into the target comma is useful even
   before imposing the inverse laws. In the generic signature use e for
   the first leg and the source comma's projection for the second leg. *)
Local Abbreviation cell := (@rule Fill.fill_name).
Local Abbreviation W := (v 6).
Local Abbreviation source := (source_extension (v 0) (v 1) (v 2) W (v 7)).
Local Abbreviation target := (source_extension (v 3) (v 4) (v 5) W (v 8)).
Local Abbreviation source_projection := (extension_label (v 0) (v 1) (v 2) W (v 7)).
Local Abbreviation target_projection := (extension_label (v 3) (v 4) (v 5) W (v 8)).

Definition evaluation_cone : Sub Fill.K :=
  subs [v 3; v 4; v 5; W; v 8; source; v 9; source_projection;
    arrow_of cell (hom source (v 4))
      (comp source (v 3) (v 9) (v 4) (v 5))
      (comp source W source_projection (v 4) (v 8)) (v 10)].

Definition evaluation_to_extension : term :=
  at_head st s_lift false 5 5 (sig_ix (ext_sig true)) evaluation_cone.

Definition evaluation_to_extension_over : term :=
  usual_lift_cell_at st cell (same_name Fill.K Fill.base)
    (@multimap Fill.fill_name) false 5 7 (sig_ix (ext_sig true)) evaluation_cone.

Lemma evaluation_to_extension_checked :
  check family_map_signature evaluation_to_extension (hom source target) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma evaluation_to_extension_over_checked :
  check family_map_signature evaluation_to_extension_over
    (eqv (hom source W) source_projection
      (comp source target evaluation_to_extension W target_projection)) = true.
Proof. vm_compute. reflexivity. Qed.

Definition family_map_unit : term :=
  usual_unit st cell (same_name Fill.K Fill.base) (@multimap Fill.fill_name)
    false 6 6 (sig_ix family_map_signature).

Lemma family_map_unit_checked :
  check family_map_parameters family_map_unit
    (eqv (hom M M)
      (family_map_lift (gen_sub st false 6 (sig_ix family_map_signature) family_map_signature))
      (unit_ star M)) = true.
Proof. vm_compute. reflexivity. Qed.
