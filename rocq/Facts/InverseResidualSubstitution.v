(* Substitution under the inverse and residual rules, including the residual telescope. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import CompositeScope CompositionSubstitution ConeSubstitution NamedTermSubstitution
  SourceSubstitution StructureSourceSubstitution.
Local Lemma subst_inverse_composite f H x y t u :
  sub f (term (seqc (Cel (with_face H To x y) t) (Cel (with_face H To y x) u))) =
  term (seqc (Cel (with_face (sub_hom f H) To (sub f x) (sub f y)) (sub f t))
             (Cel (with_face (sub_hom f H) To (sub f y) (sub f x)) (sub f u))).
Proof.
  rewrite subst_seqc_term.
  - unfold sub_cel. cbn [hom_of term]. now rewrite !subst_hom_with_face.
  - cbn [hom_of]. rewrite !with_face_dimension. lia.
  - cbn [hom_of]. rewrite !with_face_dimension. lia.
Qed.

Local Definition inverse_triangle H x y t u :=
  eq_ (with_face H To x x)
    (term (seqc (Cel (with_face H To x y) t) (Cel (with_face H To y x) u)))
    (idt H x).

Local Lemma subst_inverse_triangle f H x y t u :
  sub_ty f (inverse_triangle H x y t u) =
  inverse_triangle (sub_hom f H) (sub f x) (sub f y) (sub f t) (sub f u).
Proof.
  unfold inverse_triangle.
  now rewrite subst_eq_, subst_hom_with_face, subst_inverse_composite, subst_idt.
Qed.

Local Lemma subst_higher_inverse_premises Γ Δ f g A x y t s s' l r :
  map (substitute_local_judgment Δ f)
    [j_ty Γ (cell To g A x y); j_tm Γ t (cell To g A x y);
     j_tm Γ s (cell To g A y x); j_tm Γ s' (cell To g A y x);
     j_tm Γ l (inverse_triangle (inverse_hom g A) y x s t);
     j_tm Γ r (inverse_triangle (inverse_hom g A) x y t s')] =
  map Some
    [j_ty Δ (cell To g (sub_ty f A) (sub f x) (sub f y));
     j_tm Δ (sub f t) (cell To g (sub_ty f A) (sub f x) (sub f y));
     j_tm Δ (sub f s) (cell To g (sub_ty f A) (sub f y) (sub f x));
     j_tm Δ (sub f s') (cell To g (sub_ty f A) (sub f y) (sub f x));
     j_tm Δ (sub f l) (inverse_triangle (inverse_hom g (sub_ty f A)) (sub f y) (sub f x) (sub f s) (sub f t));
     j_tm Δ (sub f r) (inverse_triangle (inverse_hom g (sub_ty f A)) (sub f x) (sub f y) (sub f t) (sub f s'))].
Proof.
  cbn [map substitute_local_judgment].
  now rewrite !subst_inverse_triangle, !subst_inverse_hom.
Qed.

Local Lemma subst_cong_T f A t u c :
  sub f (cong_T A t u c) = cong_T (sub_ty f A) (sub f t) (sub f u) (sub f c).
Proof. unfold cong_T. now rewrite subst_arrow_of, view_substitution, last_gap_substitution. Qed.

Local Lemma subst_inv_syntax f b g A x y t s s' l r :
  sub f (inv b g A x y t s s' l r) =
  inv b g (sub_ty f A) (sub f x) (sub f y) (sub f t) (sub f s) (sub f s') (sub f l) (sub f r).
Proof. reflexivity. Qed.

Local Lemma subst_star f : sub_ty f star = star.
Proof. reflexivity. Qed.

Local Lemma subst_maps f Xs Z : sub_ty f (maps Xs Z) = maps (sub_args f Xs) (sub f Z).
Proof. reflexivity. Qed.

Local Lemma subst_cell f k g A t u :
  sub_ty f (cell k g A t u) = cell k g (sub_ty f A) (sub f t) (sub f u).
Proof. reflexivity. Qed.

Local Lemma inverse_row_components (ps qs : list judgment) (A B : ty) :
  Some (ps, A) = Some (qs, B) -> ps = qs /\ A = B.
Proof. now inversion 1. Qed.

Theorem inverse_row_substitution Σ Γ Δ f b g A x y t s s' l r :
  local_row_substitution Σ Γ Δ f (inv b g A x y t s s' l r).
Proof.
  intros ps B row. destruct A as [|Xs Z|k h U a d]; destruct b.
  all: cbn [rule_tm] in row.
  all: apply inverse_row_components in row as [<- <-].
  all: eexists; split;
    [rewrite subst_inv_syntax; rewrite ?subst_star, ?subst_maps, ?subst_cell;
     cbn [rule_tm]; rewrite ?subst_eqT, ?subst_cong_T, ?subst_arrow_of,
       ?subst_inverse_hom, ?subst_inv_syntax; reflexivity|].
  all: try solve [exact (subst_higher_inverse_premises Γ Δ f g (maps Xs Z) x y t s s' l r)].
  all: try solve [exact (subst_higher_inverse_premises Γ Δ f g (cell k h U a d) x y t s s' l r)].
  all: cbn [map substitute_local_judgment]; now rewrite !subst_eqT.
Qed.

Local Lemma residual_signature_shape left A C :
  res_sg left A C = Sg Last
    [field (maps (if left then [wk 1 A; var 0] else [var 0; wk 1 A]) (wk 1 C))
      (if left then [None; Some 1] else [Some 1; None]); carrier].
Proof. now destruct left. Qed.

Lemma residual_signature_substitution f left A C :
  sub_sg f (res_sg left A C) = res_sg left (sub f A) (sub f C).
Proof.
  rewrite !residual_signature_shape. destruct left.
  all: cbn [sub_sg tr_sg tr_entry tr_ty map entries total entry_size op_]; fold sub.
  all: rewrite !sub_wk_ambient; reflexivity.
Qed.

Lemma residual_object_substitution f left A C :
  sub f (resid left A C) = resid left (sub f A) (sub f C).
Proof. unfold resid. cbn [sub tr_tm]. fold sub_sg. now rewrite residual_signature_substitution. Qed.

Lemma residual_evaluation_substitution f left A C Ws t :
  sub f (eval_at left A C Ws t) =
  eval_at left (sub f A) (sub f C) (sub_args f Ws) (sub f t).
Proof.
  unfold eval_at. destruct left.
  all: cbn [whisk dim hom_of map_cel faces length whisk_ trivial forallb andb
    plug_obs plug_maps plug_ob_args plug_map_args flat_map inputs output face_args
    base_of gap_of term app Nat.add generic combine seq map].
  all: rewrite !app_nil_r, subst_gencoh.
  all: assert (width : length (sub_args f Ws) = length Ws) by apply length_map.
  all: rewrite width.
  all: cbn [sub_args map]; rewrite map_app; cbn [map]; rewrite residual_object_substitution.
  all: cbn [sub tr_tm]; fold sub sub_sg; now rewrite residual_signature_substitution.
Qed.

Lemma residual_part_substitution f left A C Ws t i u :
  sub_ty f (res_part left A C Ws t i u) =
  res_part left (sub f A) (sub f C) (sub_args f Ws) (sub f t) i (sub f u).
Proof.
  destruct i; unfold res_part.
  - cbn [sub_ty tr_ty]. fold sub. now rewrite residual_object_substitution.
  - rewrite subst_eqT, residual_evaluation_substitution. destruct left; [reflexivity |].
    cbn [sub_ty tr_ty]. fold sub. now rewrite map_app.
Qed.

Theorem residual_row_substitution Σ Γ Δ f left A C Ws t i :
  local_row_substitution Σ Γ Δ f (res left A C Ws t i).
Proof.
  intros ps B row. cbn [rule_tm] in row.
  destruct (i <? 2) eqn:valid; [|discriminate]. injection row as <- <-.
  rewrite residual_part_substitution. cbn [sub tr_tm rule_tm substitute_local_judgment map]; fold sub.
  rewrite valid. destruct left.
  all: eexists; split; [reflexivity|].
  all: cbn [map substitute_local_judgment sub_ty tr_ty]; fold sub; now rewrite ?map_app.
Qed.

Local Lemma residual_telescope_substitution f left A C Ws t :
  sub_ctx f
    [res_part left (wk 1 A) (wk 1 C) (wks 1 Ws) (wk 1 t) 1 (var 0);
     maps Ws (resid left A C)] =
  [res_part left (wk 1 (sub f A)) (wk 1 (sub f C)) (wks 1 (sub_args f Ws))
     (wk 1 (sub f t)) 1 (var 0);
   maps (sub_args f Ws) (resid left (sub f A) (sub f C))].
Proof.
  cbn [sub_ctx length].
  rewrite residual_part_substitution, !sub_wk_ambient.
  change (sub (up_sub 1 f) (var 0)) with (var 0).
  unfold wks. rewrite subst_wk_args.
  assert (zero : forall i, up_sub 0 f i = f i).
  { intros i. change (up_sub 0 f (0 + i) = f i). rewrite up_sub_shift. apply wk_zero. }
  rewrite (sub_ty_agree_globally (up_sub 0 f) f _ zero).
  cbn [sub_ty tr_ty]. fold sub. now rewrite residual_object_substitution.
Qed.

Local Lemma residual_input_type_substitution f (left : bool) A C Ws :
  sub_ty f (maps (if left then A :: Ws else Ws ++ [A]) C) =
  maps (if left then sub f A :: sub_args f Ws else sub_args f Ws ++ [sub f A]) (sub f C).
Proof.
  rewrite subst_maps. destruct left; [reflexivity|].
  now rewrite NamedTermSubstitution.subst_args_app.
Qed.

Theorem residual_contraction_substitution Γ Δ f left A C Ws t :
  local_contraction_substitution Γ Δ f (eRes left A C Ws t).
Proof.
  unfold local_contraction_substitution.
  change (sub_tel f (eRes left A C Ws t)) with
    (eRes left (sub f A) (sub f C) (sub_args f Ws) (sub f t)).
  cbn [contracts_to option_map premises telescope point_].
  apply (f_equal (@Some _)).
  apply (f_equal2 (@Datatypes.pair _ _)); [apply (f_equal2 (@Datatypes.pair _ _))|].
  - cbn [map substitute_local_judgment]. now rewrite residual_input_type_substitution.
  - apply residual_telescope_substitution.
  - reflexivity.
Qed.
