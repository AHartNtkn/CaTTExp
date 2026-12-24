(* Evaluate a section of the section test at the identity on the new
   base, obtaining a section of the restricted image projection. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Desc
  Core.Structures Core.StructureNames Core.ExtensionSections Core.ExtensionSectionMaps Core.LastLifts.
From CaTTExp Require Import Core.CoverRestrictionData.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation B := (v 1).
Local Abbreviation Y := (v 3).
Local Abbreviation g := (v 4).
Local Abbreviation J := cover_restriction_section_object.
Local Abbreviation j := cover_restriction_section_projection.
Local Abbreviation I := restricted_image.
Local Abbreviation p := restricted_image_projection.
Local Definition from_test := mp B J (v 9).
Local Definition to_base := mp J B j.
Local Definition section_law := eqn B B (tm (cmp from_test to_base)) (tm (id_ B)) (v 10).
Definition cover_projection_section_context :=
  extend (extend covering_restriction_context (hom B J)) (eq_ty section_law).
Local Abbreviation G := cover_projection_section_context.

Local Definition test_map := mp Y B g.
Local Definition chosen := cmp test_map from_test.
Local Definition chosen_triangle :=
  pf (path cell (turn cell (one_r cell test_map))
    [pre_ cell test_map (turn cell section_law); turn cell (assoc cell test_map from_test to_base)]).
Local Definition evaluate_args := subs [B; Y; g; I; p; Y; g; tm chosen; chosen_triangle].
Local Lemma evaluate_args_ok : ok_sub K bare_kernel G evaluate_args section_map_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.

Local Definition domain := ext_head st true Y B g Y g.
Local Definition domain_left :=
  at_head st s_gen false 5 6 (sig_ix (ext_sig true)) (subs [Y; B; g; Y; g]).
Local Definition dom_proj := mp domain Y domain_left.
Local Definition id_path := tm (cmp (id_ Y) test_map).
Local Definition id_arrow :=
  arrow_of cell (hom Y B) id_path id_path (refl_ cell (hom Y B) id_path).
Local Definition diagonal_args :=
  subs [Y; B; g; Y; g; Y; tm (id_ Y); tm (id_ Y); id_arrow].
Local Definition diagonal := mp Y domain (at_head st s_lift false 5 5 (sig_ix (ext_sig true)) diagonal_args).
Local Definition diagonal_law :=
  eqn Y Y (tm (id_ Y)) (tm (cmp diagonal dom_proj))
    (usual_lift_cell_at st cell bare_same (@multimap Empty_set) false 5 6 (sig_ix (ext_sig true)) diagonal_args).
Local Definition evaluate := mp domain I (subst_tm section_test_evaluation evaluate_args).
Local Definition target := mp I Y p.
Local Definition evaluate_law :=
  eqn domain Y (tm (cmp evaluate target)) (tm dom_proj) (subst_tm section_test_triangle evaluate_args).

Definition restricted_image_section := tm (cmp diagonal evaluate).
Definition restricted_image_section_law :=
  pf (path cell (assoc cell diagonal evaluate target)
    [pre_ cell diagonal evaluate_law; turn cell diagonal_law]).
Local Definition s := mp (v 0) (v 1) (v 3).
Local Definition e := mp (v 1) (v 2) (v 4).
Local Definition p0 := mp (v 2) (v 0) (v 5).
Local Definition q := mp (v 1) (v 0) (v 6).
Local Definition b1 := eqn (v 1) (v 0) (tm (cmp e p0)) (tm q) (v 7).
Local Definition b2 := eqn (v 0) (v 0) (tm (id_ (v 0))) (tm (cmp s q)) (v 8).
Local Definition compose_context :=
  ctx_of [star; star; star; ob 0 1; ob 1 2; ob 2 0; ob 1 0; eq_ty b1; eq_ty b2].
Local Definition composed := tm (cmp s e).
Local Definition composition_law :=
  path cell (assoc cell s e p0) [pre_ cell s b1; turn cell b2].
Local Lemma composed_ok : ok_tm K bare_kernel compose_context composed (ob 0 2).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma composition_law_ok :
  ok_tm K bare_kernel compose_context (pf composition_law) (eq_ty composition_law).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition compose_prefix := subs [Y; domain; I; tm diagonal; tm evaluate; p; domain_left].
Local Definition compose_args := sub_extend (sub_extend compose_prefix (pf evaluate_law)) (pf diagonal_law).
Local Lemma compose_prefix_ok :
  ok_sub K bare_kernel G compose_prefix (Brep.take 7 compose_context).
Proof.
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G domain_left (hom domain Y)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G p (hom I Y)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ evaluate_args_ok eq_refl _ _ section_test_evaluation_ok)].
  change (ok_sub K bare_kernel G (subs [Y; domain; I; tm diagonal]) (Brep.take 4 compose_context)).
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma compose_args_ok : ok_sub K bare_kernel G compose_args compose_context.
Proof.
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G (pf diagonal_law) (eq_ty diagonal_law)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc; [exact compose_prefix_ok|].
  exact (tm_subst K bare_kernel _ _ _ evaluate_args_ok eq_refl _ _ section_test_triangle_ok).
Qed.
Theorem restricted_image_section_ok :
  (ok_tm K bare_kernel G restricted_image_section (hom Y I) *
   ok_tm K bare_kernel G restricted_image_section_law
     (eqv (hom Y Y) (comp Y I restricted_image_section Y p) (tm (id_ Y))))%type.
Proof.
  split.
  - exact (tm_subst K bare_kernel _ _ _ compose_args_ok eq_refl _ _ composed_ok).
  - exact (tm_subst K bare_kernel _ _ _ compose_args_ok eq_refl _ _ composition_law_ok).
Qed.
Print Assumptions restricted_image_section_ok.
