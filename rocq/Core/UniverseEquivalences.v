(* The ordinary last signature for a fibrewise map with two one-sided
   inverses. A law of a round trip in a comma object is written on its
   first projection and on its comma arrow, with the label leg fixed.
   This uses the permitted last sources and targets in every entry. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.StructureNames
  Core.Structures Core.Kernel Core.FibData Core.Fill Core.Contract Core.Cells
  Core.Equations Core.UniverseFamilyMaps.
From CaTTExp Require Core.CoreCan.
Import ListNotations.

Local Abbreviation term := (Tm Fill.K).
Local Abbreviation v := (@var Fill.K).
Local Abbreviation st := (@structure Fill.fill_name).
Local Abbreviation cell := (@rule Fill.fill_name).
Local Abbreviation check := (Typing.checks Fill.K Fill.base 60).
Local Abbreviation U := (source_extension (v 0) (v 1) (v 2) (v 6) (v 7)).
Local Abbreviation V := (source_extension (v 3) (v 4) (v 5) (v 6) (v 8)).
Local Abbreviation u := (extension_label (v 0) (v 1) (v 2) (v 6) (v 7)).
Local Abbreviation w := (extension_label (v 3) (v 4) (v 5) (v 6) (v 8)).

(* The original evaluation is followed by two evaluations in the reverse
   direction. Each has its own triangle over the chosen source label. *)
Definition reverse_triangle (g : term) : Ty Fill.K :=
  eqv (hom V (v 1)) (comp V (v 0) g (v 1) (v 2))
    (comp V (v 6) w (v 1) (v 7)).

Definition inverse_maps_signature : Ctx Fill.K :=
  extend (extend (extend (extend family_map_signature
    (hom V (v 0))) (reverse_triangle (v 11)))
    (hom V (v 0))) (reverse_triangle (v 13)).

Definition comma_entry i (E P p W x : term) : term :=
  at_head st s_gen false 5 i (sig_ix (ext_sig true)) (subs [E; P; p; W; x]).

(* A round trip starts in E ↓ W, uses the lift of the first evaluation,
   and then the second evaluation into E. Compute the triangle back to
   the original label using the lift comparison of the first map. *)
Definition round_trip_law (E P p F K q W x y f f_over g g_over :
    term) (law : term) : Ty Fill.K * Ty Fill.K :=
  let S := source_extension E P p W x in
  let T := source_extension F K q W y in
  let s := mp S W (extension_label E P p W x) in
  let t := mp T W (extension_label F K q W y) in
  let first_args := subs [E; P; p; F; K; q; W; x; y; f; f_over] in
  let first := mp S T (subst_tm evaluation_to_extension first_args) in
  let first_triangle := eqn S W (tm s) (tm (cmp first t))
    (subst_tm evaluation_to_extension_over first_args) in
  let second := mp T E g in
  let lab := mp W P x in
  let base := mp E P p in
  let proj := mp S E (comma_entry 6 E P p W x) in
  let composite := cmp first second in
  let over := path cell (assoc cell first second base)
    [pre_ cell first (eqn T P (tm (cmp second base)) (tm (cmp t lab)) g_over);
     turn cell (assoc cell first t lab);
     post_ cell (turn cell first_triangle) lab] in
  let over_proj := post_ cell (eqn S E (tm composite) (tm proj) law) base in
  let H := hom S P in
  let origin := tm (cmp composite base) in
  let middle := tm (cmp proj base) in
  let endpoint := tm (cmp s lab) in
  let original := comma_entry 8 E P p W x in
  (eqv (hom S E) (tm composite) (tm proj),
   eqv (arr H origin endpoint)
     (arrow_of cell H origin endpoint (pf over))
     (comp2 S P origin middle (arrow_of cell H origin middle (pf over_proj))
       endpoint original)).

Definition left_law :=
  round_trip_law (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
    (v 9) (v 10) (v 11) (v 12) (v 15).

Definition right_law :=
  round_trip_law (v 3) (v 4) (v 5) (v 0) (v 1) (v 2) (v 6) (v 8) (v 7)
    (v 13) (v 14) (v 9) (v 10) (v 17).

Definition family_equivalence_signature : Ctx Fill.K :=
  extend (extend (extend (extend inverse_maps_signature (fst left_law))
    (snd left_law)) (fst right_law)) (snd right_law).

Definition family_equivalence_head kind index arguments : term :=
  at_head st kind false 6 index (sig_ix family_equivalence_signature) arguments.

Definition family_equivalences := family_equivalence_head s_form 6.
Definition family_equivalence_projection := family_equivalence_head s_gen 7.

Lemma family_equivalences_checked :
  check family_map_parameters (family_equivalences (ids 6)) star = true.
Proof. vm_compute. reflexivity. Qed.

Lemma family_equivalence_projection_checked :
  check family_map_parameters (family_equivalence_projection (ids 6))
    (hom (family_equivalences (ids 6)) (v 1)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma family_equivalence_lift_checked :
  check family_equivalence_signature (family_equivalence_head s_lift 6 (ids 19))
    (hom (v 6) (family_equivalences (ids 6))) = true.
Proof. vm_compute. reflexivity. Qed.

(* Use the same four groupoid entries as the ordinary core. Its first
   three slots are the target, the carrier, and a leg to the target.
   Reuse the chosen label projection for that leg. *)
Definition representation_signature : Ctx Fill.K :=
  instantiate family_equivalence_signature 3 (subs [v 1; v 6; v 7])
    (in_ctx CoreCan.Ecore2).

Definition representation_head kind index arguments : term :=
  at_head st kind false 6 index (sig_ix representation_signature) arguments.

Definition representations := representation_head s_form 6.
Definition representation_projection := representation_head s_gen 7.
Definition representation_lift := representation_head s_lift 6.

Lemma representations_checked :
  check family_map_parameters (representations (ids 6)) star = true.
Proof. vm_compute. reflexivity. Qed.

Lemma representation_projection_checked :
  check family_map_parameters (representation_projection (ids 6))
    (hom (representations (ids 6)) (v 1)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma representation_lift_checked :
  check representation_signature (representation_lift (ids 23))
    (hom (v 6) (representations (ids 6))) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma representations_ok :
  ok_tm Fill.K Fill.base family_map_parameters (representations (ids 6)) star.
Proof. exact (snd (checks_sound Fill.K Fill.base 60 _ _ _ representations_checked)). Qed.

Lemma representation_projection_ok :
  ok_tm Fill.K Fill.base family_map_parameters (representation_projection (ids 6))
    (hom (representations (ids 6)) (v 1)).
Proof.
  exact (snd (checks_sound Fill.K Fill.base 60 _ _ _ representation_projection_checked)).
Qed.

Lemma representation_lift_ok :
  ok_tm Fill.K Fill.base representation_signature (representation_lift (ids 23))
    (hom (v 6) (representations (ids 6))).
Proof. exact (snd (checks_sound Fill.K Fill.base 60 _ _ _ representation_lift_checked)). Qed.

Local Abbreviation R := (representations (ids 6)).
Local Abbreviation r := (representation_projection (ids 6)).
Local Abbreviation a := (representation_head s_gen 8 (ids 6)).

Lemma representation_evaluation_checked :
  check family_map_parameters (representation_head s_gen 9 (ids 6))
    (hom (source_extension (v 0) (v 1) (v 2) R r) (v 3)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma representation_inverse_maps_checked :
  check family_map_parameters (representation_head s_gen 11 (ids 6))
    (hom (source_extension (v 3) (v 4) (v 5) R a) (v 0)) = true /\
  check family_map_parameters (representation_head s_gen 13 (ids 6))
    (hom (source_extension (v 3) (v 4) (v 5) R a) (v 0)) = true.
Proof. vm_compute. split; reflexivity. Qed.
