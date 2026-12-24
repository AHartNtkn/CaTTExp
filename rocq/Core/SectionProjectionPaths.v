(* Compare arbitrary maps into a section object when the section leg
   is monic. Their prescribed triangles determine the projected path. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.CellsTyped Core.FibData Core.Subst Core.Equations
  Core.ExtensionSections Core.ExtensionSectionMaps.
From CaTTExp Require Import Core.ProjectedPathJoin Core.SectionMonicCones Core.SectionConeReconstruction Core.SectionMapProjection.
Import ListNotations.
Module Proj := SectionMapProjection.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation G := section_evaluation_pair_context.
Local Abbreviation W := (v 5).
Local Abbreviation B := (v 0).
Local Abbreviation J := extension_sections_object.
Local Definition p := mp J B extension_sections_projection.
Local Definition w := v 6.
Local Definition h := v 7.
Local Definition k := v 9.
Local Definition left_args : Sub K := ids 9.
Local Definition right_args := subs (map v (seq 0 7) ++ [v 9; v 10]).
Local Lemma left_args_ok : ok_sub K bare_kernel G left_args section_map_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma right_args_ok : ok_sub K bare_kernel G right_args section_map_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition eval0 := subst_tm section_action_evaluation left_args.
Local Definition eval1 := subst_tm section_action_evaluation right_args.
Local Definition tri0 := subst_tm section_action_triangle left_args.
Local Definition tri1 := subst_tm section_action_triangle right_args.
Local Definition l := subst_tm Proj.l left_args.
Local Definition r := subst_tm Proj.l right_args.
Local Definition pair_args := subs (map v (seq 0 7) ++ [eval0; tri0; eval1; tri1; v 11; v 12]).
Local Lemma pair_args_ok : ok_sub K bare_kernel G pair_args section_monic_cones_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition first := eqn W J h l (subst_tm section_reconstruction_path left_args).
Local Definition middle := eqn W J l r (subst_tm section_monic_cones_path pair_args).
Local Definition right := eqn W J r k (pf (turn cell (eqn W J k r
  (subst_tm section_reconstruction_path right_args)))).
Local Definition lt := eqn W B w (comp W J h B (tm p)) (v 8).
Local Definition mt := eqn W B w (comp W J l B (tm p))
  (subst_tm (pf Proj.lift_triangle) left_args).
Local Definition nt := eqn W B w (comp W J r B (tm p))
  (subst_tm (pf Proj.lift_triangle) right_args).
Local Definition rt := eqn W B w (comp W J k B (tm p)) (v 10).
Local Definition part := thn cell first middle.
Local Definition whole := thn cell part right.
Local Definition first_law := subst_tm (section_map_projection false) left_args.
Local Definition middle_law := subst_tm section_monic_cones_projection pair_args.
Local Definition right_law := subst_tm (section_map_projection true) right_args.

Local Definition join_prefix x y z a b :=
  subs [W; J; B; tm p; lhs x; rhs x; rhs y; pf x; pf y; w; pf z; pf a; pf b].
Local Definition left_prefix := join_prefix first middle (turn cell lt) mt nt.
Local Definition left_projection :=
  subst_tm projected_path_join (sub_extend (sub_extend left_prefix first_law) middle_law).
Local Definition full_prefix := join_prefix part right (turn cell lt) nt rt.
Local Definition full_projection :=
  subst_tm projected_path_join (sub_extend (sub_extend full_prefix left_projection) right_law).

Local Lemma first_ok : ok_tm K bare_kernel G (pf first) (eq_ty first).
Proof. exact (tm_subst K bare_kernel _ _ _ left_args_ok eq_refl _ _ section_reconstruction_path_ok). Qed.
Local Lemma middle_ok : ok_tm K bare_kernel G (pf middle) (eq_ty middle).
Proof. exact (tm_subst K bare_kernel _ _ _ pair_args_ok eq_refl _ _ (fst section_monic_cones_ok)). Qed.
Local Definition just_turn := turn cell (eqn (v 0) (v 1) (v 2) (v 3) (v 4)).
Local Lemma turn_ok : ok_tm K bare_kernel (ctx_of (cells (K := K))) (pf just_turn) (eq_ty just_turn).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma right_ok : ok_tm K bare_kernel G (pf right) (eq_ty right).
Proof.
  assert (args : ok_sub K bare_kernel G
    (subs [W; J; k; r; subst_tm section_reconstruction_path right_args]) (ctx_of (cells (K := K)))).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ right_args_ok eq_refl _ _ section_reconstruction_path_ok)].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ turn_ok).
Qed.

Local Definition x0 := eqn (v 0) (v 1) (v 2) (v 3) (v 5).
Local Definition x1 := eqn (v 0) (v 1) (v 3) (v 4) (v 6).
Local Definition path_context := ctx_of [star; star; ob 0 1; ob 0 1; ob 0 1; eq_ty x0; eq_ty x1].
Local Definition chain := thn cell x0 x1.
Local Lemma chain_ok : ok_tm K bare_kernel path_context (pf chain) (eq_ty chain).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma part_ok : ok_tm K bare_kernel G (pf part) (eq_ty part).
Proof.
  assert (args : ok_sub K bare_kernel G (subs [W; J; h; l; r; pf first; pf middle]) path_context).
  { apply ok_snoc; [apply ok_snoc; [|exact first_ok]|exact middle_ok].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ chain_ok).
Qed.
Local Lemma whole_ok : ok_tm K bare_kernel G (pf whole) (eq_ty whole).
Proof.
  assert (args : ok_sub K bare_kernel G (subs [W; J; h; r; k; pf part; pf right]) path_context).
  { apply ok_snoc; [apply ok_snoc; [|exact part_ok]|exact right_ok].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ chain_ok).
Qed.

Local Lemma left_prefix_ok : ok_sub K bare_kernel G left_prefix (Brep.take 13 projected_path_join_context).
Proof.
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G (pf nt) (eq_ty nt)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G (pf mt) (eq_ty mt)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G (pf (turn cell lt)) (eq_ty (turn cell lt))).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc; [|apply ok_var; reflexivity].
  apply ok_snoc; [|exact middle_ok].
  apply ok_snoc; [|exact first_ok].
  change (ok_sub K bare_kernel G (subs [W; J; B; tm p; h; l; r]) (Brep.take 7 projected_path_join_context)).
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma left_projection_ok : ok_tm K bare_kernel G left_projection
  (subst_ty projected_path_join_type
    (sub_extend (sub_extend left_prefix first_law) middle_law)).
Proof.
  assert (args : ok_sub K bare_kernel G
    (sub_extend (sub_extend left_prefix first_law) middle_law) projected_path_join_context).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ pair_args_ok eq_refl _ _ (snd section_monic_cones_ok))].
    apply ok_snoc; [exact left_prefix_ok|].
    exact (tm_subst K bare_kernel _ _ _ left_args_ok eq_refl _ _ (section_map_projection_ok false)). }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ projected_path_join_ok).
Qed.
Local Lemma full_prefix_ok : ok_sub K bare_kernel G full_prefix (Brep.take 13 projected_path_join_context).
Proof.
  apply ok_snoc; [|apply ok_var; reflexivity].
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G (pf nt) (eq_ty nt)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G (pf (turn cell lt)) (eq_ty (turn cell lt))).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc; [|apply ok_var; reflexivity].
  apply ok_snoc; [|exact right_ok].
  apply ok_snoc; [|exact part_ok].
  change (ok_sub K bare_kernel G (subs [W; J; B; tm p; h; r; k]) (Brep.take 7 projected_path_join_context)).
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition projected := post_ cell whole p.
Definition section_maps_path := pf whole.
Definition section_maps_projection := full_projection.
Theorem section_maps_path_ok :
  (ok_tm K bare_kernel G section_maps_path (eqv (hom W J) h k) *
   ok_tm K bare_kernel G section_maps_projection
    (eqv (eq_ty projected) (pf projected) (pf (thn cell (turn cell lt) rt))))%type.
Proof.
  split; [exact whole_ok|].
  assert (args : ok_sub K bare_kernel G
    (sub_extend (sub_extend full_prefix left_projection) right_law) projected_path_join_context).
  { apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ right_args_ok eq_refl _ _ (section_map_projection_ok true))].
    apply ok_snoc; [exact full_prefix_ok|exact left_projection_ok]. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ projected_path_join_ok).
Qed.
Print Assumptions section_maps_path_ok.
