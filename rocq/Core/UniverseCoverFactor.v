(* Factoring a cover through a relative image test gives a section of the
   test's projection. The inverse used here is that of the image projection. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Subst Core.Brep Core.FibData
  Core.Kernel Core.Structures Core.StructureNames Core.RelativeImage
  Core.UniverseImageSignature Core.Equations Core.Cells.
From CaTTExp Require Core.FillGap Core.Desc Core.LastLifts.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation image := (relative_image st cell (v 0) (v 1) (v 2)).
Local Abbreviation image_to_base := (relative_image_projection st cell (v 0) (v 1) (v 2)).
Local Abbreviation test := (v 3).
Local Abbreviation base := (v 1).
Local Abbreviation projection := (v 4).
Local Abbreviation cover_comparison := (v 9).
Local Abbreviation cover_arrow_law := (v 10).

Definition cover_test_context : Ctx K :=
  extend (extend image_signature (eqv star image base))
    (eqv (hom image base) (arrow_of cell star image base cover_comparison) image_to_base).

Local Definition over_base := usual_lift_cell st cell bare_same (@multimap Empty_set)
  true 3 4 (relative_image_index st cell).

Definition cover_factor_section : Tm K :=
  comp base image (FillGap.inv_ image base cover_comparison) test image_lift.

Definition cover_factor_section_law : Tm K :=
  let back := mp base image (FillGap.inv_ image base cover_comparison) in
  let lift := mp image test image_lift in
  let test_map := mp test base projection in
  let lift_law := eqn image base image_to_base (tm (cmp lift test_map)) over_base in
  let cover_law := FillGap.muc image base cover_comparison image_to_base cover_arrow_law in
  pf (path cell (assoc cell back lift test_map)
    [pre_ cell back (turn cell lift_law); cover_law]).

Definition cover_factor_section_type : Ty K :=
  eqv (hom base base) (comp base test cover_factor_section base projection) (unit_ star base).

Lemma cover_factor_checked :
  checks K bare_kernel 60 cover_test_context cover_factor_section_law cover_factor_section_type = true.
Proof. vm_compute. reflexivity. Qed.

Theorem cover_factor_section_law_at D s :
  ok_sub K bare_kernel D s cover_test_context ->
  ok_tm K bare_kernel D (subst_tm cover_factor_section_law s)
    (subst_ty cover_factor_section_type s).
Proof.
  intros args. destruct (checks_sound K bare_kernel 60 _ _ _ cover_factor_checked) as [ctx typed].
  exact (tm_subst K bare_kernel _ _ _ args (ctx_scope K bare_kernel _ ctx) _ _ typed).
Qed.

Print Assumptions cover_factor_section_law_at.

(* A second triangle follows from the diagonal of the test projection.
   It compares the composite back into the test with its identity. *)
Definition cover_factor_other_law : Tm K :=
  let p := mp test base projection in
  let s := mp base test cover_factor_section in
  let composite := cmp p s in
  let identity := id_ (K := K) test in
  let triangle := eqn base base (tm (cmp s p)) (unit_ star base) cover_factor_section_law in
  let over := path cell (assoc cell p s p)
    [pre_ cell p triangle; one_r cell p; turn cell (one_l cell p)] in
  let S := Desc.pull st test base projection test projection in
  let cone := mp test S
    (Desc.pair_ st test base projection test projection test
      (tm composite) (tm identity) (pf over)) in
  let left := mp S test (Desc.p_up st test base projection test projection) in
  let right := mp S test (Desc.p_down st test base projection test projection) in
  let left_law := eqn test test (tm composite) (tm (cmp cone left))
    (Desc.pair_up st cell test base projection test projection test
      (tm composite) (tm identity) (pf over)) in
  let right_law := eqn test test (tm identity) (tm (cmp cone right))
    (Desc.pair_down st cell test base projection test projection test
      (tm composite) (tm identity) (pf over)) in
  pf (path cell left_law
    [pre_ cell cone (eqn S test (tm left) (tm right) (v 7)); turn cell right_law]).

Definition cover_factor_inverse : Tm K :=
  LastLifts.inverse_of cell test base projection cover_factor_section
    cover_factor_section_law cover_factor_other_law.

Definition cover_factor_inverse_arrow : Tm K :=
  LastLifts.inverse_arrow cell test base projection cover_factor_section
    cover_factor_section_law cover_factor_other_law.

Definition cover_factor_inverse_arrow_type : Ty K :=
  eqv (hom test base) (arrow_of cell star test base cover_factor_inverse) projection.

Lemma cover_factor_inverse_checked :
  checks K bare_kernel 60 cover_test_context cover_factor_inverse (eqv star test base) = true /\
  checks K bare_kernel 60 cover_test_context cover_factor_inverse_arrow cover_factor_inverse_arrow_type = true.
Proof. vm_compute. split; reflexivity. Qed.

Theorem cover_factor_inverse_at D s :
  ok_sub K bare_kernel D s cover_test_context ->
  (ok_tm K bare_kernel D (subst_tm cover_factor_inverse s) (subst_ty (eqv star test base) s) *
   ok_tm K bare_kernel D (subst_tm cover_factor_inverse_arrow s)
     (subst_ty cover_factor_inverse_arrow_type s))%type.
Proof.
  intros args. destruct cover_factor_inverse_checked as [left right].
  destruct (checks_sound K bare_kernel 60 _ _ _ left) as [ctx inverse].
  pose proof (ctx_scope K bare_kernel _ ctx) as scope.
  split.
  - exact (tm_subst K bare_kernel _ _ _ args scope _ _ inverse).
  - exact (tm_subst K bare_kernel _ _ _ args scope _ _ (snd (checks_sound K bare_kernel 60 _ _ _ right))).
Qed.

Print Assumptions cover_factor_inverse_at.
