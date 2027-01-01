(* The section and its equation provide the final fields of the
   relative (-1)-truncation signature. *)
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalIdentitySquare PasteSubstitution PostcompositionSubstitution
  Presupposition ProductProjectionTyping PullConeSubstitution SourceSubstitution SubstitutionJudgment.
Import ListNotations.

Local Lemma sub_pull_generator f E S B p q i :
  sub f (gen (pull_sg E S B p q) i) =
  gen (pull_sg (sub f E) (sub f S) (sub f B) (sub f p) (sub f q)) i.
Proof.
  change (gen (sub_sg f (pull_sg E S B p q)) i = gen (pull_sg (sub f E) (sub f S) (sub f B) (sub f p) (sub f q)) i).
  now rewrite subst_pull_sg.
Qed.

Local Lemma wk_pull_generator n E S B p q i :
  wk n (gen (pull_sg E S B p q) i) =
  gen (pull_sg (wk n E) (wk n S) (wk n B) (wk n p) (wk n q)) i.
Proof.
  rewrite (wk_as_sub n (gen _ i)), sub_pull_generator.
  now rewrite <- !(wk_as_sub n).
Qed.

Local Lemma sub_post_path f W X B p x y h :
  sub f (term (postc (Cel (Hm W X x y) h) B p)) =
  term (postc (Cel (Hm (sub f W) (sub f X) (sub f x) (sub f y)) (sub f h))
    (sub f B) (sub f p)).
Proof.
  pose proof (f_equal term (postc_substitution f (Hm W X x y) h B p ltac:(discriminate))) as image.
  change (sub f (term (postc (Cel (Hm W X x y) h) B p)) =
    term (postc (Cel (sub_hom f (Hm W X x y)) (sub f h)) (sub f B) (sub f p))) in image.
  now rewrite subst_hm in image.
Qed.

Local Definition merely_image_path_field B :=
  let P := pull_sg (var 3) (var 3) (wk 4 B) (var 2) (var 2) in
  eqm (gen P 0) (var 3) (gen P 1) (gen P 2).

Local Definition merely_image_over_field B :=
  let P := pull_sg (var 3) (var 3) (wk 4 B) (var 2) (var 2) in
  let W := wk 1 (gen P 0) in
  let x := wk 1 (gen P 1) in
  let y := wk 1 (gen P 2) in
  let S := wk 4 (wk 1 B) in
  eqq W S (thenm W (var 4) S x (var 3)) (thenm W (var 4) S y (var 3))
    (term (postc (Cel (Hm W (var 4) x y) (var 0)) S (var 3)))
    (gen (pull_sg (var 4) (var 4) (wk 5 B) (var 3) (var 3)) 3).

Local Definition merely_image_self_context X B p :=
  [merely_image_over_field B; merely_image_path_field B;
   eqm (wk 1 (wk 2 X)) (wk 2 (wk 1 B))
     (thenm (wk 1 (wk 2 X)) (var 2) (wk 2 (wk 1 B)) (var 0) (var 1)) (wk 3 p);
   maps [wk 2 X] (var 1); maps [var 0] (wk 1 B); star].

Local Lemma sub_merely_image_path_field X B p i u :
  let P := pull_sg X X B p p in
  sub_ty (at_ [u;i;p;X]) (merely_image_path_field B) =
  eqm (gen P 0) X (gen P 1) (gen P 2).
Proof.
  unfold merely_image_path_field.
  rewrite subst_eqm, !sub_pull_generator.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [u;i;p;X]).
Qed.

Local Lemma sub_merely_image_over_field X B p i u h :
  let P := pull_sg X X B p p in let W := gen P 0 in let a := gen P 1 in let b := gen P 2 in
  sub_ty (at_ [h;u;i;p;X]) (merely_image_over_field B) =
  eqq W B (thenm W X B a p) (thenm W X B b p)
    (term (postc (Cel (Hm W X a b) h) B p)) (gen P 3).
Proof.
  unfold merely_image_over_field.
  rewrite subst_eqq, !subst_thenm, sub_post_path.
  rewrite (wk_add 4 1 B), !wk_pull_generator, !sub_pull_generator, (wk_add 1 4 B).
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [h;u;i;p;X]).
Qed.

Local Lemma merely_image_over_shape B r A iR k :
  let E := merely_image_path_field B in
  let w := gen (pull_sg (var 4) (var 4) (wk 5 B) (var 3) (var 3)) 3 in
  hd star (sg_ctx [over w; field E r; over k; field A iR; proj (wk 1 B); carrier]) =
    merely_image_over_field B.
Proof.
  intros E w.
  assert (projection : proj_of [field E r; over k; field A iR; proj (wk 1 B); carrier]
    (target_of (wk_ty 1 E)) = Some (var 3, wk 4 (wk 1 B))) by reflexivity.
  cbn [sg_ctx hd part_ty declared map rev seq app entry_size]. rewrite projection.
  unfold merely_image_over_field. fold w. reflexivity.
Qed.

Local Lemma merely_image_self_context_head X B p :
  hd star (sg_ctx (entries (Im_sg X B p))) =
    hd star (merely_image_self_context X B p).
Proof.
  eapply merely_image_over_shape.
Qed.

Local Lemma merely_image_self_context_tail X B p :
  tl (sg_ctx (entries (Im_sg X B p))) = tl (merely_image_self_context X B p).
Proof. lazy. reflexivity. Qed.

Local Lemma merely_image_self_context_shape X B p :
  sg_ctx (entries (Im_sg X B p)) = merely_image_self_context X B p.
Proof.
  generalize (merely_image_self_context_head X B p), (merely_image_self_context_tail X B p).
  destruct (sg_ctx (entries (Im_sg X B p))) as [|head tail].
  - intros head _. discriminate head.
  - intros h t. change (head = hd star (merely_image_self_context X B p)) in h.
    change (tail = tl (merely_image_self_context X B p)) in t.
    now rewrite h, t.
Qed.

Theorem merely_image_self_arguments Σ Γ X B p h o :
  let P := pull_sg X X B p p in
  let W := gen P 0 in
  let x := gen P 1 in let y := gen P 2 in
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ p (maps [X] B)) ->
  derivable Σ (j_tm Γ h (eqm W X x y)) ->
  derivable Σ (j_tm Γ o (eqq W B (thenm W X B x p) (thenm W X B y p)
    (term (postc (Cel (Hm W X x y) h) B p)) (gen P 3))) ->
  derivable Σ (j_args Γ [o;h;unit_l X B p;id_ob X;p;X] (sg_ctx (entries (Im_sg X B p)))).
Proof.
  cbv zeta. intros checked source base projection path over_base.
  rewrite merely_image_self_context_shape. unfold merely_image_self_context.
  repeat (apply arguments_ext_iff; split).
  - apply arguments_empty_iff. exact (term_context _ _ _ _ source).
  - exact source.
  - change (derivable Σ (j_tm Γ p (maps [X] (sub (at_ [X]) (wk 1 B))))).
    now rewrite (SourceSubstitution.subst_args_cancel_wk [X]).
  - change (derivable Σ (j_tm Γ (id_ob X) (maps [sub (at_ [p;X]) (wk 2 X)] X))).
    rewrite (SourceSubstitution.subst_args_cancel_wk [p;X]).
    now apply object_identity_typed.
  - change (derivable Σ (j_tm Γ (unit_l X B p) (sub_ty (at_ [id_ob X;p;X])
      (eqm (wk 1 (wk 2 X)) (wk 2 (wk 1 B)) (thenm (wk 1 (wk 2 X)) (var 2) (wk 2 (wk 1 B)) (var 0) (var 1)) (wk 3 p))))).
    rewrite (wk_add 1 2 X), (wk_add 2 1 B).
    rewrite subst_eqm, subst_thenm.
    rewrite !(SourceSubstitution.subst_args_cancel_wk [id_ob X;p;X]).
    now apply DiagonalIdentitySquare.unit_l_typed.
  - now rewrite sub_merely_image_path_field.
  - now rewrite sub_merely_image_over_field.
Qed.

Theorem merely_image_self_fields Σ Γ X B p i u h o :
  let P := pull_sg X X B p p in
  let W := gen P 0 in
  let x := gen P 1 in let y := gen P 2 in
  derivable Σ (j_args Γ [o;h;u;i;p;X] (sg_ctx (entries (Im_sg X B p)))) ->
  derivable Σ (j_tm Γ h (eqm W X x y)) /\
  derivable Σ (j_tm Γ o (eqq W B (thenm W X B x p) (thenm W X B y p)
    (term (postc (Cel (Hm W X x y) h) B p)) (gen P 3))).
Proof.
  cbv zeta. intro model.
  rewrite merely_image_self_context_shape in model. unfold merely_image_self_context in model.
  apply arguments_ext_iff in model as [model over_base].
  apply arguments_ext_iff in model as [_ path].
  rewrite sub_merely_image_path_field in path.
  rewrite sub_merely_image_over_field in over_base.
  exact (conj path over_base).
Qed.
