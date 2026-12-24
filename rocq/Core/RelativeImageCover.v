(* The unit of the relative image factorization is a cover. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Cells Core.Subst Core.Structures Core.StructureNames
  Core.RelativeImage Core.UniverseImageSignature Core.MonicCancellation Core.MonicComposition.
From CaTTExp Require Import Core.MonicSection.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation f := (v 2).
Local Abbreviation I := (relative_image st cell A B f).
Local Abbreviation i := (relative_image_projection st cell A B f).
Local Abbreviation e := (relative_image_factor st cell A B f).
Local Abbreviation J := (relative_image st cell A I e).
Local Abbreviation j := (relative_image_projection st cell A I e).
Local Abbreviation e' := (relative_image_factor st cell A I e).
Local Abbreviation g := (comp J I j B i).

Definition image_unit_cover_context : Ctx K := ctx_of [star; star; ob 0 1].

Local Definition original := subs [A; B; f].
Local Definition unit := subs [A; I; e].
Local Definition composition_params :=
  subs [J; I; B; j; i;
    relative_image_diagonal st cell A I e; relative_image_diagonal_comparison st cell A I e;
    relative_image_diagonal st cell A B f; relative_image_diagonal_comparison st cell A B f].
Local Notation generators :=
  (gen_sub st true 3 (relative_image_index st cell) image_signature).

Local Lemma image_gen :
  ok_sub K bare_kernel image_unit_cover_context (compose generators original) image_signature.
Proof.
  apply image_generators_at.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Lemma unit_gen :
  ok_sub K bare_kernel image_unit_cover_context (compose generators unit) image_signature.
Proof.
  pose proof (ctx_scope K bare_kernel _ image_signature_ok) as scope.
  apply image_generators_at.
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ image_gen scope 5 _ eq_refl)].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ image_gen scope 3 _ eq_refl)].
  apply ok_snoc; [constructor|now apply ok_var].
Qed.

Local Lemma composition_params_ok :
  ok_sub K bare_kernel image_unit_cover_context composition_params monic_composition_context.
Proof.
  pose proof (ctx_scope K bare_kernel _ image_signature_ok) as scope.
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ image_gen scope 8 _ eq_refl)].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ image_gen scope 7 _ eq_refl)].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ unit_gen scope 8 _ eq_refl)].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ unit_gen scope 7 _ eq_refl)].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ image_gen scope 4 _ eq_refl)].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ unit_gen scope 4 _ eq_refl)].
  apply ok_snoc; [|now apply ok_var].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ image_gen scope 3 _ eq_refl)].
  apply ok_snoc; [constructor|exact (var_subst K bare_kernel _ _ _ unit_gen scope 3 _ eq_refl)].
Qed.

Local Definition factorization_triangle :=
  let up := mp A J e' in
  let first := mp J I j in
  let second := mp I B i in
  let law_e := eqn A I (tm (cmp up first)) e (relative_image_factor_comparison st cell A I e) in
  let law_f := eqn A B (comp A I e B i) f (relative_image_factor_comparison st cell A B f) in
  pf (path cell (turn cell (assoc cell up first second)) [post_ cell law_e second; law_f]).

Local Definition factorization_prefix := subs [A; B; f; J; g; e'; factorization_triangle].
Local Definition composition_diagonal := subst_tm monic_composition_diagonal composition_params.
Local Definition composition_law := subst_tm monic_composition_diagonal_comparison composition_params.
Local Definition factorization_test :=
  sub_extend (sub_extend factorization_prefix composition_diagonal) composition_law.

Local Lemma factorization_prefix_ok :
  ok_sub K bare_kernel image_unit_cover_context factorization_prefix (Brep.take 7 image_signature).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Lemma factorization_test_ok :
  ok_sub K bare_kernel image_unit_cover_context factorization_test image_signature.
Proof.
  assert (scope : ctx_in monic_composition_context = true) by (vm_compute; reflexivity).
  destruct monic_composition_ok as [diag law].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ composition_params_ok scope _ _ law)].
  apply ok_snoc; [exact factorization_prefix_ok|
    exact (tm_subst K bare_kernel _ _ _ composition_params_ok scope _ _ diag)].
Qed.

Local Opaque composition_diagonal composition_law.

Local Definition section := subst_tm image_lift factorization_test.
Local Definition lift_law_generic :=
  usual_lift_cell st cell bare_same (@multimap Empty_set) true 3 4 (relative_image_index st cell).
Local Definition lift_law := subst_tm lift_law_generic factorization_test.
Local Definition section_generic :=
  let L := mp (v 0) (v 2) (v 5) in let m := mp (v 2) (v 0) (v 4) in let n := mp (v 0) (v 1) (v 3) in
  let law := eqn (v 0) (v 1) (v 3) (tm (cmp L (cmp m n))) (v 6) in
  path cell (assoc cell L m n) [turn cell law; turn cell (one_l cell n)].

Local Definition section_over_entries : list (Ty K) :=
  [star; star; star; ob 0 1; ob 2 0; ob 0 2;
  eqv (ob 0 1) (v 3) (comp (v 0) (v 2) (v 5) (v 1) (comp (v 2) (v 0) (v 4) (v 1) (v 3)))].
Local Definition section_over_context := ctx_of section_over_entries.

Local Definition section_over_args := subs [I; B; J; i; j; section; lift_law].
Local Definition section_over_B := subst_tm (pf section_generic) section_over_args.

Local Lemma section_typed : ok_tm K bare_kernel image_unit_cover_context section (hom I J).
Proof.
  exact (tm_subst K bare_kernel _ _ _ factorization_test_ok (ctx_scope K bare_kernel _ image_signature_ok)
    _ _ (snd (checks_sound K bare_kernel 60 _ _ _ (proj1 image_lift_checked)))).
Qed.

Local Lemma comp_subst (X Y Z a b : Tm K) s :
  subst_tm (comp X Y a Z b) s =
  comp (subst_tm X s) (subst_tm Y s) (subst_tm a s) (subst_tm Z s) (subst_tm b s).
Proof. reflexivity. Qed.

Local Lemma actual_lift_type :
  subst_ty (eqv (hom I B) i (comp I (v 3) image_lift B (v 4))) factorization_test =
  eqv (hom I B) i (comp I J section B g).
Proof.
  change (eqv (hom (subst_tm I factorization_test) (subst_tm B factorization_test))
    (subst_tm i factorization_test)
    (subst_tm (comp I (v 3) image_lift B (v 4)) factorization_test) =
    eqv (hom I B) i (comp I J section B g)).
  rewrite comp_subst.
  assert (fixed_I : subst_tm I factorization_test = I) by reflexivity.
  assert (fixed_B : subst_tm B factorization_test = B) by reflexivity.
  assert (fixed_i : subst_tm i factorization_test = i) by reflexivity.
  assert (at_J : subst_tm (v 3) factorization_test = J) by reflexivity.
  assert (at_g : subst_tm (v 4) factorization_test = g) by reflexivity.
  now rewrite fixed_I, fixed_B, fixed_i, at_J, at_g.
Qed.

Local Lemma section_over_B_ok :
  ok_tm K bare_kernel image_unit_cover_context section_over_B
    (eqv (hom I B) (comp I I (comp I J section I j) B i) (comp I I (unit_ star I) B i)).
Proof.
  assert (generic_law : ok_tm K bare_kernel image_signature lift_law_generic
    (eqv (hom I B) i (comp I (v 3) image_lift B (v 4)))).
  { refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute; reflexivity. }
  assert (generic_triangle :
    ok_tm K bare_kernel section_over_context (pf section_generic) (eq_ty section_generic)).
  { refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute; reflexivity. }
  pose proof (ctx_scope K bare_kernel _ image_signature_ok) as image_scope.
  assert (args : ok_sub K bare_kernel image_unit_cover_context section_over_args section_over_context).
  { refine (args_all image_unit_cover_context section_over_entries [I; B; J; i; j; section; lift_law] _).
    cbn [section_over_entries all_ok]. repeat split.
    - exact (var_subst K bare_kernel _ _ _ image_gen image_scope 3 _ eq_refl).
    - now apply ok_var.
    - exact (var_subst K bare_kernel _ _ _ unit_gen image_scope 3 _ eq_refl).
    - exact (var_subst K bare_kernel _ _ _ image_gen image_scope 4 _ eq_refl).
    - exact (var_subst K bare_kernel _ _ _ unit_gen image_scope 4 _ eq_refl).
    - exact section_typed.
    - change (ok_tm K bare_kernel image_unit_cover_context lift_law
        (eqv (hom I B) i (comp I J section B g))).
      rewrite <- actual_lift_type.
      exact (tm_subst K bare_kernel _ _ _ factorization_test_ok image_scope _ _ generic_law). }
  assert (scope : ctx_in section_over_context = true) by (vm_compute; reflexivity).
  exact (tm_subst K bare_kernel _ _ _ args scope _ _ generic_triangle).
Qed.

Local Definition section_law_args :=
  subs [I; B; i; I; comp I J section I j; unit_ star I; section_over_B;
    relative_image_diagonal st cell A B f; relative_image_diagonal_comparison st cell A B f].
Local Definition section_law := subst_tm monic_cancellation_path section_law_args.
Local Definition section_args :=
  subs [J; I; j; relative_image_diagonal st cell A I e;
    relative_image_diagonal_comparison st cell A I e; section; section_law].

Definition image_unit_cover := subst_tm monic_section_inverse section_args.
Definition image_unit_cover_arrow := subst_tm monic_section_inverse_arrow section_args.

Local Lemma section_law_args_ok :
  ok_sub K bare_kernel image_unit_cover_context section_law_args monic_cancellation_context.
Proof.
  pose proof (ctx_scope K bare_kernel _ image_signature_ok) as scope.
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ image_gen scope 8 _ eq_refl)].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ image_gen scope 7 _ eq_refl)].
  apply ok_snoc; [|exact section_over_B_ok].
  assert (formed : ok_ctx K bare_kernel image_unit_cover_context).
  { apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute; reflexivity. }
  pose proof (var_subst K bare_kernel _ _ _ image_gen scope 3 _ eq_refl) as dI.
  pose proof (var_subst K bare_kernel _ _ _ unit_gen scope 3 _ eq_refl) as dJ.
  pose proof (var_subst K bare_kernel _ _ _ unit_gen scope 4 _ eq_refl) as dj.
  assert (l : goodm image_unit_cover_context (mp I J section)) by now repeat split; try exact section_typed.
  assert (j_typed : goodm image_unit_cover_context (mp J I j)) by now repeat split.
  pose proof (good_cmp _ _ _ l j_typed eq_refl) as composite.
  destruct composite as [[_ _] composite_typed].
  apply ok_snoc; [|exact (snd (good_id _ _ dI))].
  apply ok_snoc; [|exact composite_typed].
  apply ok_snoc; [|exact dI].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ image_gen scope 4 _ eq_refl)].
  apply ok_snoc; [|now apply ok_var].
  apply ok_snoc; [constructor|exact dI].
Qed.

Local Lemma section_args_ok :
  ok_sub K bare_kernel image_unit_cover_context section_args monic_section_context.
Proof.
  pose proof (ctx_scope K bare_kernel _ image_signature_ok) as scope.
  apply ok_snoc; [|exact (fst (monic_cancellation_at _ _ section_law_args_ok))].
  apply ok_snoc; [|exact section_typed].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ unit_gen scope 8 _ eq_refl)].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ unit_gen scope 7 _ eq_refl)].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ unit_gen scope 4 _ eq_refl)].
  apply ok_snoc; [|exact (var_subst K bare_kernel _ _ _ image_gen scope 3 _ eq_refl)].
  apply ok_snoc; [constructor|exact (var_subst K bare_kernel _ _ _ unit_gen scope 3 _ eq_refl)].
Qed.

Theorem image_unit_cover_ok :
  (ok_tm K bare_kernel image_unit_cover_context image_unit_cover (eqv star J I) *
   ok_tm K bare_kernel image_unit_cover_context image_unit_cover_arrow
    (eqv (hom J I) (arrow_of cell star J I image_unit_cover) j))%type.
Proof. exact (monic_section_inverse_at _ _ section_args_ok). Qed.

Print Assumptions image_unit_cover_ok.
