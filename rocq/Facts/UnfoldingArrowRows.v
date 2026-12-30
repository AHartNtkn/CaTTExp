(* The arrow row and its contraction telescope after opaque unfolding. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import UnfoldingArrow UnfoldingCell UnfoldingContractionRows
  UnfoldingHom UnfoldingSubstitution.

Section ArrowRows.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation H' := (unfold_hom h b).
Local Abbreviation I' := (unfold_slot h b).
Local Abbreviation B' := (unfold_face h b).
Local Abbreviation Args := (unfold_args h b).
Local Abbreviation Ctx := (unfold_ctx h b).
Local Abbreviation J' := (unfold_judgment h b).

Local Lemma unfold_arr_end n H end_ : H' (arr_end n H end_) = arr_end n (H' H) end_.
Proof. unfold arr_end. now rewrite unfold_set_gap, unfold_end_hom, unfold_the_I. Qed.

Local Lemma unfold_I_end_term n H end_ t :
  U (term (at_end (the_I n) end_ (Cel H t))) = term (at_end (the_I n) end_ (Cel (H' H) (U t))).
Proof.
  pose proof (f_equal term (unfold_at_end h b (the_I n) end_ (Cel H t))) as same.
  now rewrite unfold_the_I in same.
Qed.

Local Lemma unfold_move_type n H x y :
  T (ty_of (tens (the_I n) (view (wk_ty 2 (ty_of H))) x y)) =
  ty_of (tens (the_I n) (view (wk_ty 2 (ty_of (H' H)))) (U x) (U y)).
Proof. now rewrite unfold_ty_of, unfold_tens, unfold_the_I, unfold_view, unfold_wk_ty, unfold_ty_of. Qed.

Local Lemma unfold_con_eq H left u C C' p y c :
  T (C (var 1)) = C' (var 1) ->
  U (con_eq H left u C p y c) = con_eq (H' H) left (U u) C' (U p) (U y) (U c).
Proof.
  intros motive. change (con (ordinary_motive (ePt left (gap_of H) (T (ty_of H)) (U u)))
    (T (C (var 1))) (U p) [U c; U y] = con_eq (H' H) left (U u) C' (U p) (U y) (U c)).
  now rewrite motive, unfold_ty_of.
Qed.

Local Definition map_move_context G L o :=
  [ty_of G; ty_of G; eq_ L (var o) (var (o + 1));
    ty_of G; ty_of G; eq_ L (var (o + 3)) (var (o + 4)); to_ G (var o) (var (o + 3))].

Local Definition map_move n A x y x' y' m k l :=
  let G := set_gap n (generic 0 A) in let L := set_gap (length (inputs A)) G in let o := shape_size A in
  gencoh (generic_ctx 0 A ++ map_move_context G L o)
    (to_ G (var (o + 1)) (var (o + 4))) (shape_args A ++ [x; x'; k; y; y'; l; m]).

Local Lemma unfold_map_move_context G L o : H' G = G -> H' L = L ->
  Ctx (map_move_context G L o) = map_move_context G L o.
Proof.
  intros fixed_G fixed_L. cbn [map_move_context unfold_ctx map].
  now rewrite !unfold_ty_of, !unfold_eq, !unfold_to, !fixed_G, !fixed_L.
Qed.

Local Lemma unfold_map_move n A x y x' y' m k l :
  U (map_move n A x y x' y' m k l) = map_move n (H' A) (U x) (U y) (U x') (U y') (U m) (U k) (U l).
Proof.
  unfold map_move. rewrite unfold_generic_shape, unfold_generic_context_shape, unfold_shape_size, unfold_inputs.
  assert (width : length (Args (inputs A)) = length (inputs A)) by apply length_map. rewrite width.
  rewrite unfold_gencoh. apply (f_equal3 gencoh).
  - unfold unfold_ctx. rewrite map_app. fold (Ctx (generic_ctx 0 A)).
    rewrite unfold_generic_context_fixed. f_equal.
    apply unfold_map_move_context; now rewrite !unfold_set_gap, unfold_generic_fixed.
  - now rewrite unfold_to, unfold_set_gap, unfold_generic_fixed.
  - unfold unfold_args. rewrite map_app. fold (Args (shape_args A)). now rewrite unfold_shape_args.
Qed.

Local Opaque gencoh at_end.

Local Lemma mv_maps n H x y x' y' m k l :
  faces H = [] -> mv n H x y x' y' m k l = map_move n (end_hom (the_I n) false H) x y x' y' m k l.
Proof.
  intro shape. unfold mv. now rewrite shape.
Qed.

Local Transparent gencoh at_end.

Local Lemma mv_cells n H x y x' y' m k l :
  faces H <> [] -> mv n H x y x' y' m k l =
  con_eq (arr_end n H true) true y
    (fun z => ty_of (tens (the_I n) (view (wk_ty 2 (ty_of H))) (wk 2 x') z))
    (con_eq (arr_end n H false) true x
      (fun z => ty_of (tens (the_I n) (view (wk_ty 2 (ty_of H))) z (wk 2 y))) m x' k) y' l.
Proof. unfold mv. destruct (faces H) as [|B bs]; [contradiction|reflexivity]. Qed.

Local Lemma unfold_mv n H x y x' y' m k l :
  U (mv n H x y x' y' m k l) = mv n (H' H) (U x) (U y) (U x') (U y') (U m) (U k) (U l).
Proof.
  destruct (faces H) as [|B bs] eqn:shape.
  - assert (shape_image : faces (H' H) = []) by exact (f_equal (map B') shape).
    rewrite (mv_maps _ H _ _ _ _ _ _ _ shape), (mv_maps _ (H' H) _ _ _ _ _ _ _ shape_image).
    now rewrite unfold_map_move, unfold_end_hom, unfold_the_I.
  - assert (shape_source : faces H <> []) by (rewrite shape; discriminate).
    assert (shape_image : faces (H' H) <> []).
    { change (map B' (faces H) <> []). rewrite shape. discriminate. }
    rewrite (mv_cells _ H _ _ _ _ _ _ _ shape_source), (mv_cells _ (H' H) _ _ _ _ _ _ _ shape_image).
    rewrite <- !unfold_arr_end.
    lazymatch goal with
      | |- U (con_eq _ _ _ _ ?p _ _) = con_eq _ _ _ _ ?q _ _ =>
        assert (point_image : U p = q) by (apply unfold_con_eq; now rewrite unfold_move_type, unfold_wk)
    end.
    rewrite <- point_image. apply unfold_con_eq. now rewrite unfold_move_type, unfold_wk.
Qed.

Local Lemma unfold_arrow_move_slot_shape H :
  arrow_move_slot (H' H) = arrow_move_slot H.
Proof.
  unfold arrow_move_slot. now rewrite unfold_shape_size.
Qed.

Local Lemma unfold_arrow_move_slot_fixed H :
  I' (arrow_move_slot H) = arrow_move_slot H.
Proof. reflexivity. Qed.

Local Lemma unfold_arrow_move_end H end_ :
  U (term (at_end (arrow_move_slot H) end_ (Cel (generic 0 H) (var (shape_size H))))) =
  term (at_end (arrow_move_slot H) end_ (Cel (generic 0 H) (var (shape_size H)))).
Proof.
  pose proof (f_equal term (unfold_at_end h b (arrow_move_slot H) end_
    (Cel (generic 0 H) (var (shape_size H))))) as same.
  change (U (term (at_end (arrow_move_slot H) end_ (Cel (generic 0 H) (var (shape_size H))))) =
    term (at_end (I' (arrow_move_slot H)) end_ (Cel (H' (generic 0 H)) (var (shape_size H))))) in same.
  now rewrite unfold_arrow_move_slot_fixed, unfold_generic_fixed in same.
Qed.

Local Lemma unfold_arrow_move_telescope H :
  Ctx (arrow_move_telescope H) = arrow_move_telescope (H' H).
Proof.
  unfold arrow_move_telescope. cbn zeta.
  rewrite unfold_generic_shape, unfold_generic_context_shape, unfold_shape_size, unfold_arrow_move_slot_shape.
  unfold unfold_ctx. rewrite map_app. fold (Ctx (generic_ctx 0 H)).
  rewrite unfold_generic_context_fixed. cbn [map eq_ unfold_ty].
  now rewrite !unfold_ty_of, !unfold_end_hom, !unfold_arrow_move_end,
    !unfold_arrow_move_slot_fixed, !unfold_generic_fixed.
Qed.

Local Lemma unfold_arrow_move_type H :
  T (arrow_move_type H) = arrow_move_type (H' H).
Proof.
  unfold arrow_move_type. cbn zeta.
  rewrite unfold_arrow_move_slot_shape, unfold_generic_shape, unfold_shape_size.
  now rewrite unfold_ty_of, unfold_tens, unfold_arrow_move_slot_fixed, unfold_generic_fixed.
Qed.

Local Lemma unfold_mv_higher I H t p k0 q k1 :
  U (mv_higher I (Cel H t) p k0 q k1) =
  mv_higher (I' I) (Cel (H' H) (U t)) (U p) (U k0) (U q) (U k1).
Proof.
  unfold mv_higher. cbn [hom_of term]. rewrite unfold_gencoh.
  rewrite unfold_arrow_move_telescope, unfold_arrow_move_type.
  unfold unfold_args. rewrite map_app. fold (Args (shape_args H)).
  now rewrite unfold_shape_args.
Qed.

Lemma unfold_arrow_move I H t p k0 q k1 :
  U (arrow_move I (Cel H t) p k0 q k1) =
  arrow_move (I' I) (Cel (H' H) (U t)) (U p) (U k0) (U q) (U k1).
Proof.
  unfold arrow_move. cbn [hom_of].
  change (faces (H' H)) with (map B' (faces H)).
  destruct (faces H); cbn [map].
  - change (I_at (I' I)) with (I_at I).
    rewrite unfold_mv.
    pose proof (fun b' => f_equal term (unfold_at_end h b I b' (Cel H t))) as ends.
    pose proof (f_equal term (unfold_at_arrow h b I (Cel H t))) as edge.
    cbn [unfold_cel hom_of term] in ends, edge.
    now rewrite (ends false), (ends true), edge.
  - apply unfold_mv_higher.
Qed.

Definition unfold_arrow_faces (bs : list (tm * tm)) := map (fun p => (U (fst p), U (snd p))) bs.

Local Lemma unfold_arrow_args_length s : length (Args s) = length s.
Proof. apply length_map. Qed.

Lemma unfold_arr_hom Xs Ys Z bs :
  H' (arr_hom Xs Ys Z bs) = arr_hom (Args Xs) (Args Ys) (U Z) (unfold_arrow_faces bs).
Proof.
  unfold arr_hom, unfold_hom. cbn [base_of gap_of faces option_map].
  replace (length (Args Xs)) with (length Xs) by apply eq_sym, unfold_arrow_args_length.
  apply (f_equal3 Hom); [|reflexivity|].
  - unfold unfold_args. rewrite map_app. reflexivity.
  - unfold unfold_arrow_faces. rewrite !map_map. apply map_ext. now intros [t u].
Qed.

Lemma unfold_arr_part Xs Ys Z bs p q r i c k0 k1 :
  T (arr_part Xs Ys Z bs p q r i c k0 k1) =
  arr_part (Args Xs) (Args Ys) (U Z) (unfold_arrow_faces bs) (U p) (U q) (U r) i (U c) (U k0) (U k1).
Proof.
  unfold arr_part. cbn zeta. rewrite unfold_arrow_args_length, <- unfold_arr_hom.
  set (H := arr_hom Xs Ys Z bs).
  destruct i as [|[|[|i]]].
  - apply unfold_ty_of.
  - now rewrite unfold_eqT, unfold_ty_of, unfold_arr_end, unfold_I_end_term.
  - now rewrite unfold_eqT, unfold_ty_of, unfold_arr_end, unfold_I_end_term.
  - now rewrite unfold_eq, unfold_tens, unfold_arrow_move, unfold_the_I.
Qed.

Local Lemma unfold_arrow_premises Γ Xs Ys Z bs p q r :
  let H := arr_hom Xs Ys Z bs in let n := length Xs in
  let H1 := arr_hom (Args Xs) (Args Ys) (U Z) (unfold_arrow_faces bs) in let n1 := length (Args Xs) in
  map J' [j_ty Γ (ty_of H); j_tm Γ p (ty_of (arr_end n H false));
    j_tm Γ q (ty_of (arr_end n H true)); j_tm Γ r (ty_of (tens (the_I n) H p q))] =
  [j_ty (Ctx Γ) (ty_of H1); j_tm (Ctx Γ) (U p) (ty_of (arr_end n1 H1 false));
    j_tm (Ctx Γ) (U q) (ty_of (arr_end n1 H1 true)); j_tm (Ctx Γ) (U r) (ty_of (tens (the_I n1) H1 (U p) (U q)))].
Proof.
  cbn [map unfold_judgment]. rewrite unfold_arrow_args_length, <- unfold_arr_hom.
  now rewrite !unfold_ty_of, !unfold_arr_end, unfold_tens, unfold_the_I.
Qed.

Theorem unfold_arrow_row Σ Σ' Γ Xs Ys Z bs p q r i B ps :
  rule_tm Σ Γ (arr Xs Ys Z bs p q r i) = Some (ps, B) ->
  rule_tm Σ' (Ctx Γ) (U (arr Xs Ys Z bs p q r i)) = Some (map J' ps, T B).
Proof.
  intro row. change (rule_tm Σ' (Ctx Γ)
    (arr (Args Xs) (Args Ys) (U Z) (unfold_arrow_faces bs) (U p) (U q) (U r) i) = Some (map J' ps, T B)).
  cbn [rule_tm] in row |- *. destruct (i <? 4); [|discriminate].
  pose proof (f_equal (option_map (fun '(qs, A) => (map J' qs, T A))) row) as image.
  cbn [option_map] in image. rewrite <- image. clear image row.
  cbn [option_map]. apply (f_equal Some), (f_equal2 (@Datatypes.pair (list judgment) ty)); symmetry.
  - apply unfold_arrow_premises.
  - apply unfold_arr_part.
Qed.
Local Lemma unfold_wks n ts : Args (wks n ts) = wks n (Args ts).
Proof. unfold unfold_args, wks. rewrite !map_map. apply map_ext, unfold_wk. Qed.

Local Lemma unfold_wkp n bs : unfold_arrow_faces (wkp n bs) = wkp n (unfold_arrow_faces bs).
Proof. unfold unfold_arrow_faces, wkp. rewrite !map_map. apply map_ext. intros [a c]. cbn [fst snd]. now rewrite !unfold_wk. Qed.

Local Definition arrow_telescope Xs Ys Z bs p q r :=
  map (fun i => arr_part (wks i Xs) (wks i Ys) (wk i Z) (wkp i bs) (wk i p) (wk i q) (wk i r)
    i (var (i - 1)) (var (i - 2)) (var (i - 3))) [3; 2; 1; 0].

Local Lemma unfold_arrow_telescope Xs Ys Z bs p q r :
  Ctx (arrow_telescope Xs Ys Z bs p q r) =
  arrow_telescope (Args Xs) (Args Ys) (U Z) (unfold_arrow_faces bs) (U p) (U q) (U r).
Proof.
  unfold arrow_telescope, unfold_ctx. rewrite map_map. apply map_ext. intro i.
  now rewrite unfold_arr_part, !unfold_wks, unfold_wkp, !unfold_wk.
Qed.

Local Definition arrow_contraction Γ Xs Ys Z bs p q r :=
  let H := arr_hom Xs Ys Z bs in let n := length Xs in
  Contraction [j_ty Γ (ty_of H); j_tm Γ p (ty_of (arr_end n H false)); j_tm Γ q (ty_of (arr_end n H true));
    j_tm Γ r (ty_of (tens (the_I n) H p q))]
    (arrow_telescope Xs Ys Z bs p q r) (map (arr Xs Ys Z bs p q r) [3; 2; 1; 0])
    (fun A => j_side (s_maps A)).

Local Lemma unfold_arrow_contraction_data Γ Xs Ys Z bs p q r :
  contraction_unfolds h b (arrow_contraction Γ Xs Ys Z bs p q r)
    (arrow_contraction (Ctx Γ) (Args Xs) (Args Ys) (U Z) (unfold_arrow_faces bs) (U p) (U q) (U r)).
Proof.
  unfold contraction_unfolds, arrow_contraction. cbn [premises telescope point_].
  split; [symmetry; apply unfold_arrow_premises|].
  split; [symmetry; apply unfold_arrow_telescope|]. now split.
Qed.

Theorem unfold_arrow_contraction Γ Xs Ys Z bs p q r :
  contraction_computation_unfolds h b Γ (eArr Xs Ys Z bs p q r).
Proof. eapply contraction_computation_from_data; [| |apply unfold_arrow_contraction_data]; reflexivity. Qed.
End ArrowRows.
