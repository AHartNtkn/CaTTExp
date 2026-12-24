(* Build the cone over the new image from the restriction of the
   original image unit. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Desc
  Core.RelativeImage.
From CaTTExp Require Import Core.PullbackDomainComparison.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Definition image_restriction_context : Ctx (head Empty_set) := ctx_of [star; star; ob 0 1; star; ob 3 1].
Local Abbreviation G := image_restriction_context.
Local Abbreviation X := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation f := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Definition original_image := relative_image st cell X B f.
Definition original_projection := relative_image_projection st cell X B f.
Local Abbreviation I := original_image.
Local Abbreviation p := original_projection.
Local Definition e := relative_image_factor st cell X B f.
Local Definition beta := relative_image_factor_comparison st cell X B f.
Definition restricted_original_image := pull st I B p R u.
Local Abbreviation W := restricted_original_image.
Local Definition w_1 := p_up st I B p R u.
Definition restricted_original_projection := p_down st I B p R u.
Local Abbreviation w_2 := restricted_original_projection.
Definition restricted_unit_domain := pull st X I e W w_1.
Local Abbreviation Q := restricted_unit_domain.
Definition restricted_unit := p_down st X I e W w_1.
Local Abbreviation q := restricted_unit.
Definition composite_restriction := pull st X B (comp X I e B p) R u.
Local Abbreviation C := composite_restriction.
Local Definition c := p_down st X B (comp X I e B p) R u.
Definition restriction := pull st X B f R u.
Local Abbreviation F := restriction.
Local Definition r := p_down st X B f R u.
Definition image_after_restriction := relative_image st cell F R r.
Definition projection_after_restriction := relative_image_projection st cell F R r.
Local Abbreviation J := image_after_restriction.
Local Definition j := projection_after_restriction.
Local Definition ft := relative_image_factor st cell F R r.
Local Definition ft_cell := relative_image_factor_comparison st cell F R r.

(* Map the restriction over the image into the restriction along the
   actual composite, by using the two pullback squares. *)
Local Definition w_1_map := mp W I w_1.
Local Definition w_2_map := mp W R w_2.
Local Definition q_map := mp Q W q.
Local Definition x := mp Q X (p_up st X I e W w_1).
Local Definition e_map := mp X I e.
Local Definition p_map := mp I B p.
Local Definition u_map := mp R B u.
Local Definition q_cell := eqn Q I (tm (cmp x e_map)) (tm (cmp q_map w_1_map))
  (p_cell st X I e W w_1).
Local Definition w_cell := eqn W B (tm (cmp w_1_map p_map)) (tm (cmp w_2_map u_map))
  (p_cell st I B p R u).
Local Definition composed_cone :=
  path cell (turn cell (assoc cell x e_map p_map))
    [post_ cell q_cell p_map; assoc cell q_map w_1_map p_map;
      pre_ cell q_map w_cell; turn cell (assoc cell q_map w_2_map u_map)].
Local Definition f0 := tm (cmp e_map p_map).
Local Definition test := tm (cmp q_map w_2_map).
Local Definition into_composite := pair_ st X B f0 R u Q (tm x) test (pf composed_cone).
Local Definition composite_triangle :=
  pair_down st cell X B f0 R u Q (tm x) test (pf composed_cone).
Local Definition comparison_args := subs [X; B; R; f0; f; u; beta].
Local Definition adjusted := subst_tm pullback_domain_comparison comparison_args.
Local Definition adjusted_triangle := subst_tm pullback_domain_comparison_triangle comparison_args.
Local Definition a := mp Q C into_composite.
Local Definition b := mp C F adjusted.
Local Definition d := mp F J ft.
Local Definition pr := mp J R j.
Local Definition inter := mp F R r.
Local Definition tri0 := eqn Q R test (comp Q C (tm a) R c) composite_triangle.
Local Definition tri1 := eqn C R c (comp C F (tm b) R r) adjusted_triangle.
Local Definition tri2 := eqn F R (comp F J ft R j) r ft_cell.
Definition restricted_unit_to_new_image := tm (cmp (cmp a b) d).
Definition restricted_unit_to_new_image_triangle :=
  pf (path cell (assoc cell (cmp a b) d pr)
    [pre_ cell (cmp a b) tri2; assoc cell a b inter; pre_ cell a (turn cell tri1); turn cell tri0]).
Module Compose.
Local Definition a := mp (v 0) (v 1) (v 5).
Local Definition b := mp (v 1) (v 2) (v 6).
Local Definition d := mp (v 2) (v 3) (v 7).
Local Definition c := mp (v 1) (v 4) (v 8).
Local Definition r := mp (v 2) (v 4) (v 9).
Local Definition j := mp (v 3) (v 4) (v 10).
Local Definition x := eqn (v 0) (v 4) (v 11) (tm (cmp a c)) (v 12).
Local Definition y := eqn (v 1) (v 4) (tm c) (tm (cmp b r)) (v 13).
Local Definition z := eqn (v 2) (v 4) (tm (cmp d j)) (tm r) (v 14).
Definition context := ctx_of [star; star; star; star; star;
  ob 0 1; ob 1 2; ob 2 3; ob 1 4; ob 2 4; ob 3 4; ob 0 4; eq_ty x; eq_ty y; eq_ty z].
Definition map := tm (cmp (cmp a b) d).
Definition triangle := path cell (assoc cell (cmp a b) d j)
  [pre_ cell (cmp a b) z; assoc cell a b r; pre_ cell a (turn cell y); turn cell x].
Lemma map_ok : ok_tm K bare_kernel context map (ob 0 3).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Lemma triangle_ok : ok_tm K bare_kernel context (pf triangle) (eq_ty triangle).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End Compose.
Local Definition route_prefix := subs [Q; C; F; J; R; tm a; tm b; tm d; c; r; j; test].
Local Definition route := sub_extend (sub_extend (sub_extend route_prefix (pf tri0)) (pf tri1)) (pf tri2).
Module ComposeSquares.
Local Definition x := mp (v 0) (v 2) (v 6).
Local Definition e := mp (v 2) (v 3) (v 7).
Local Definition p := mp (v 3) (v 4) (v 8).
Local Definition q := mp (v 0) (v 1) (v 9).
Local Definition a := mp (v 1) (v 3) (v 10).
Local Definition b := mp (v 1) (v 5) (v 11).
Local Definition u := mp (v 5) (v 4) (v 12).
Local Definition s := eqn (v 0) (v 3) (tm (cmp x e)) (tm (cmp q a)) (v 13).
Local Definition t := eqn (v 1) (v 4) (tm (cmp a p)) (tm (cmp b u)) (v 14).
Definition context := ctx_of [star; star; star; star; star; star;
  ob 0 2; ob 2 3; ob 3 4; ob 0 1; ob 1 3; ob 1 5; ob 5 4; eq_ty s; eq_ty t].
Definition cone := path cell (turn cell (assoc cell x e p))
  [post_ cell s p; assoc cell q a p; pre_ cell q t; turn cell (assoc cell q b u)].
Lemma cone_ok : ok_tm K bare_kernel context (pf cone) (eq_ty cone).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
End ComposeSquares.
Local Definition square_args :=
  subs [Q; W; X; I; B; R; tm x; e; p; q; w_1; w_2; u; pf q_cell; pf w_cell].
Local Lemma square_args_ok : ok_sub K bare_kernel G square_args ComposeSquares.context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition pair_args := subs [X; B; f0; R; u; Q; tm x; test; pf composed_cone].
Local Lemma pair_args_ok : ok_sub K bare_kernel G pair_args (pull_sig (K := K)).
Proof.
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ square_args_ok eq_refl _ _ ComposeSquares.cone_ok)].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition pair_head := pair_ st (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8).
Local Definition pair_leg := pair_down st cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8).
Local Definition range := pull st (v 0) (v 1) (v 2) (v 3) (v 4).
Local Lemma pair_ok : ok_tm K bare_kernel pull_sig pair_head (hom (v 5) range).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma pair_leg_ok : ok_tm K bare_kernel pull_sig pair_leg
  (eqv (ob 5 3) (v 7) (comp (v 5) range pair_head (v 3) (p_down st (v 0) (v 1) (v 2) (v 3) (v 4)))).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma comparison_args_ok : ok_sub K bare_kernel G comparison_args pullback_domain_comparison_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Lemma route_ok : ok_sub K bare_kernel G route Compose.context.
Proof.
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G (pf tri2) (eq_ty tri2)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ comparison_args_ok eq_refl _ _ (snd pullback_domain_comparison_ok))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ pair_args_ok eq_refl _ _ pair_leg_ok)].
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G test (hom Q R)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G j (hom J R)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G r (hom F R)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G c (hom C R)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc.
  2: { change (ok_tm K bare_kernel G ft (hom F J)).
       refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. }
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ comparison_args_ok eq_refl _ _ (fst pullback_domain_comparison_ok))].
  apply ok_snoc; [|exact (tm_subst K bare_kernel _ _ _ pair_args_ok eq_refl _ _ pair_ok)].
  change (ok_sub K bare_kernel G (subs [Q; C; F; J; R]) (Brep.take 5 Compose.context)).
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Theorem restricted_unit_to_new_image_ok :
  (ok_tm K bare_kernel G restricted_unit_to_new_image (hom Q J) *
   ok_tm K bare_kernel G restricted_unit_to_new_image_triangle
    (eqv (hom Q R) (comp Q J restricted_unit_to_new_image R j) test))%type.
Proof.
  split.
  - exact (tm_subst K bare_kernel _ _ _ route_ok eq_refl _ _ Compose.map_ok).
  - exact (tm_subst K bare_kernel _ _ _ route_ok eq_refl _ _ Compose.triangle_ok).
Qed.
Print Assumptions restricted_unit_to_new_image_ok.
