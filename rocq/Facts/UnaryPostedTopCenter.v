(* Coherent comparison of the two native whiskerings at the identity lift frame. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution PasteSubstitution PostcompositionSubstitution SelfPullDataSubstitution CoherenceSound ContractionReflexivityTyping Presupposition EqualityTelescopeFormation FibrationUnaryWhiskering ProductProjectionTyping PlanarPostcompositionTyping ResultTypeFormation
  RunSound SubstitutionJudgment TermFormation UnaryArrowTransport UnaryPostedBoundaryPaths.
Import ListNotations.
Local Abbreviation v := var.

Local Lemma sub_cel_term rho c : term (sub_cel rho c) = sub rho (term c).
Proof. destruct c. reflexivity. Qed.

Local Definition posted_pre_arrow g W U X B q a b z p :=
  term (postc (pre W q (Cel (Hom (Some ([U],X)) g [(To,a,b)]) z)) B p).

Local Lemma posted_pre_arrow_substitution rho g W U X B q a b z p :
  g <= 1 ->
  sub rho (posted_pre_arrow g W U X B q a b z p) =
  posted_pre_arrow g (sub rho W) (sub rho U) (sub rho X) (sub rho B)
    (sub rho q) (sub rho a) (sub rho b) (sub rho z) (sub rho p).
Proof.
  intro gap. unfold posted_pre_arrow.
  set (c := pre W q (Cel (Hom (Some ([U],X)) g [(To,a,b)]) z)).
  assert (based : base_of (hom_of c) <> None).
  { unfold c. destruct g as [|[|g]]; [discriminate|discriminate|lia]. }
  assert (pre_action : sub_cel rho c =
    pre (sub rho W) (sub rho q)
      (Cel (Hom (Some ([sub rho U],sub rho X)) g [(To,sub rho a,sub rho b)]) (sub rho z))).
  { unfold c. now rewrite subst_pre_unary by (cbn; lia). }
  rewrite <- sub_cel_term.
  destruct c as [K t].
  rewrite postc_substitution by exact based.
  change (postc (Cel (sub_hom rho K) (sub rho t)) (sub rho B) (sub rho p)) with
    (postc (sub_cel rho (Cel K t)) (sub rho B) (sub rho p)).
  now rewrite pre_action.
Qed.

Local Definition posted_top_center_context g :=
  [maps [v 5] (v 4); unary_arrow g (v 5) (v 4) (v 1) (v 0);
    maps [v 4] (v 3); maps [v 3] (v 2); maps [v 3] (v 2);
    star;star;star;star].

Definition unary_posted_top_comparison_type g W U V X B q h a b z p a' b' z' beta_a beta_b :=
  let q' := thenm W U V q h in
  let native := posted_pre_arrow g W U X B q a b z p in
  let left := thenm W V B q' a' in let right := thenm W V B q' b' in
  let native_left := thenm W X B (thenm W U X q a) p in
  let native_right := thenm W X B (thenm W U X q b) p in
  let alpha := posted_boundary_path W U V X B q h a' a p beta_a in
  let beta := posted_boundary_path W U V X B q h b' b p beta_b in
  let moved := move_unary_arrow g W B native_left native_right left right alpha beta native in
  let target := term (pre W q' (Cel (Hom (Some ([V],B)) g [(To,a',b')]) z')) in
  unary_arrow_eq g W B left right moved target.

Lemma unary_posted_top_comparison_type_substitution rho g W U V X B q h a b z p a' b' z' beta_a beta_b :
  g <= 1 ->
  sub_ty rho (unary_posted_top_comparison_type g W U V X B q h a b z p a' b' z' beta_a beta_b) =
  unary_posted_top_comparison_type g (sub rho W) (sub rho U) (sub rho V) (sub rho X) (sub rho B)
    (sub rho q) (sub rho h) (sub rho a) (sub rho b) (sub rho z) (sub rho p)
    (sub rho a') (sub rho b') (sub rho z') (sub rho beta_a) (sub rho beta_b).
Proof.
  intro gap. unfold unary_posted_top_comparison_type,unary_arrow_eq. cbv zeta.
  rewrite subst_eqT,move_unary_arrow_substitution,posted_pre_arrow_substitution by exact gap.
  rewrite !posted_boundary_path_substitution.
  set (z0 := pre W (thenm W U V q h) (Cel (Hom (Some ([V],B)) g [(To,a',b')]) z')).
  assert (target : sub rho (term z0) =
    term (pre (sub rho W) (sub rho (thenm W U V q h))
      (Cel (Hom (Some ([sub rho V],sub rho B)) g [(To,sub rho a',sub rho b')]) (sub rho z')))).
  { rewrite <- sub_cel_term.
    unfold z0. now rewrite subst_pre_unary by (cbn; lia). }
  fold z0. rewrite target. cbn [sub_ty tr_ty unary_arrow].
  now rewrite !subst_thenm.
Qed.

Definition posted_top_at_identity_type g W U X B q a b z p beta_a beta_b :=
  let a' := thenm U X B a p in let b' := thenm U X B b p in
  let z' := term (postc (Cel (Hom (Some ([U],X)) g [(To,a,b)]) z) B p) in
  unary_posted_top_comparison_type g W U U X B q (id_ob U) a b z p a' b' z' beta_a beta_b.

Local Definition posted_top_center_type g W U X B q a b z p :=
  posted_top_at_identity_type g W U X B q a b z p
    (unit_l U B (thenm U X B a p)) (unit_l U B (thenm U X B b p)).

Lemma posted_top_at_identity_type_substitution rho g W U X B q a b z p beta_a beta_b :
  g <= 1 ->
  sub_ty rho (posted_top_at_identity_type g W U X B q a b z p beta_a beta_b) =
  posted_top_at_identity_type g (sub rho W) (sub rho U) (sub rho X) (sub rho B)
    (sub rho q) (sub rho a) (sub rho b) (sub rho z) (sub rho p) (sub rho beta_a) (sub rho beta_b).
Proof.
  intro gap. unfold posted_top_at_identity_type. cbv zeta.
  rewrite unary_posted_top_comparison_type_substitution by exact gap.
  rewrite subst_identity,!subst_thenm.
  set (c := Cel (Hom (Some ([U],X)) g [(To,a,b)]) z).
  assert (action : sub rho (term (postc c B p)) =
    term (postc (Cel (Hom (Some ([sub rho U],sub rho X)) g [(To,sub rho a,sub rho b)]) (sub rho z))
      (sub rho B) (sub rho p))).
  { rewrite <- sub_cel_term. unfold c.
    rewrite postc_substitution by discriminate. reflexivity. }
  fold c. now rewrite action.
Qed.

Local Definition center_template g :=
  posted_top_center_type g (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Definition unary_posted_top_center g W U X B q a b z p :=
  coh (posted_top_center_context g) (center_template g) [p;z;b;a;q;B;X;U;W].

Local Lemma center_empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma center_template_formed g :
  g <= 1 -> derivable [] (j_ty (posted_top_center_context g) (center_template g)).
Proof.
  intro gap. apply (run_sound [] 65 [] _ center_empty).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Local Lemma center_template_coherent g :
  g <= 1 -> coherent (posted_top_center_context g) (center_template g).
Proof.
  intro gap. apply (coherent_b_sound 65).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Theorem unary_posted_top_center_typed Sigma Gamma g W U X B q a b z p :
  g <= 1 ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma q (maps [W] U)) ->
  derivable Sigma (j_tm Gamma a (maps [U] X)) ->
  derivable Sigma (j_tm Gamma b (maps [U] X)) ->
  derivable Sigma (j_tm Gamma z (unary_arrow g U X a b)) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  derivable Sigma (j_tm Gamma (unary_posted_top_center g W U X B q a b z p)
    (posted_top_center_type g W U X B q a b z p)).
Proof.
  intros gap Wt Ut Xt Bt qt atype btype zt pt.
  set (s := [p;z;b;a;q;B;X;U;W]).
  assert (shape : (center_template g)[^s] = posted_top_center_type g W U X B q a b z p).
  { unfold center_template,posted_top_center_type.
    rewrite posted_top_at_identity_type_substitution by exact gap.
    rewrite !subst_unit_l,!subst_thenm. reflexivity. }
  rewrite <- shape. unfold unary_posted_top_center. fold s.
  pose proof (derivable_registry_extension [] Sigma _ (center_template_formed g gap)) as Ty.
  apply reflexivity_apply_coherence; [exact Ty|now apply center_template_coherent|].
  apply substitution_iff. split.
  - exact (SubstitutionJudgment.type_context _ _ _ Ty).
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.

Local Lemma posted_arrv g s W X a b :
  gap_at s = g -> arrv Cocart s W X a b = unary_arrow g W X a b.
Proof. intro gap. unfold arrv,cellT,unary_arrow. now rewrite gap. Qed.

Local Lemma posted_celv g s W X a b z :
  gap_at s = g -> celv Cocart s W X a b z = Cel (Hom (Some ([W],X)) g [(To,a,b)]) z.
Proof. intro gap. unfold celv. now rewrite (posted_arrv g s W X a b gap). Qed.

Local Lemma pre_arrow_input_shape g W U X q a b z :
  g <= 1 ->
  let c := pre W q (Cel (Hom (Some ([U],X)) g [(To,a,b)]) z) in
  c = Cel (Hom (Some ([W],X)) g [(To,thenm W U X q a,thenm W U X q b)]) (term c).
Proof. intro gap. destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. Qed.

Theorem unary_posted_top_comparison_formed Sigma Gamma g W U V X B q h a b z p a' b' z' beta_a beta_b :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma q (maps [W] U)) ->
  derivable Sigma (j_tm Gamma h (maps [U] V)) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  derivable Sigma (j_tm Gamma a (maps [U] X)) ->
  derivable Sigma (j_tm Gamma b (maps [U] X)) ->
  derivable Sigma (j_tm Gamma a' (maps [V] B)) ->
  derivable Sigma (j_tm Gamma b' (maps [V] B)) ->
  derivable Sigma (j_tm Gamma z (unary_arrow g U X a b)) ->
  derivable Sigma (j_tm Gamma z' (unary_arrow g V B a' b')) ->
  derivable Sigma (j_tm Gamma beta_a (eqm U B (thenm U V B h a') (thenm U X B a p))) ->
  derivable Sigma (j_tm Gamma beta_b (eqm U B (thenm U V B h b') (thenm U X B b p))) ->
  derivable Sigma (j_ty Gamma
    (unary_posted_top_comparison_type g W U V X B q h a b z p a' b' z' beta_a beta_b)).
Proof.
  intros checked gap Wt Ut Vt Xt Bt qt ht pt atype btype a't b't zt z't betaa betab.
  pose proof (posted_boundary_path_typed Sigma Gamma W U V X B q h a' a p beta_a
    checked Wt Ut Vt Xt Bt qt ht a't atype pt betaa) as left.
  pose proof (posted_boundary_path_typed Sigma Gamma W U V X B q h b' b p beta_b
    checked Wt Ut Vt Xt Bt qt ht b't btype pt betab) as right.
  set (q' := thenm W U V q h). fold q' in left,right.
  assert (q't : derivable Sigma (j_tm Gamma q' (maps [W] V))).
  { apply planar_postcomposition_typed; try assumption. now constructor. }
  Local Ltac map_ends checked p L R :=
    let formed := fresh "eq_formed" in
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked p)) as formed;
    unfold eqm,eqT,eq_ in formed;
    cbn [last_gap view inputs base_of faces gap_of set_gap ty_of base_ty] in formed;
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [L R].
  map_ends checked left a_old a_new. map_ends checked right b_old b_new.
  set (gside := match g with 0 => Before | S _ => After end).
  assert (selected : gap_at gside = g).
  { destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
  assert (ztv : derivable Sigma (j_tm Gamma z (arrv Cocart gside U X a b))).
  { change (derivable Sigma (j_tm Gamma z (unary_arrow (gap_at gside) U X a b))).
    now rewrite selected. }
  assert (z'tv : derivable Sigma (j_tm Gamma z' (arrv Cocart gside V B a' b'))).
  { change (derivable Sigma (j_tm Gamma z' (unary_arrow (gap_at gside) V B a' b'))).
    now rewrite selected. }
  pose proof (pre_lift_cell_typed Sigma Gamma Cocart gside W U X q a b z
    checked Wt Ut Xt qt atype btype ztv) as source_prefix.
  pose proof (pre_lift_cell_typed Sigma Gamma Cocart gside W V B q' a' b' z'
    checked Wt Vt Bt q't a't b't z'tv) as target_prefix.
  assert (sa : derivable Sigma (j_tm Gamma (thenm W U X q a) (maps [W] X))).
  { apply planar_postcomposition_typed; try assumption. now constructor. }
  assert (sb : derivable Sigma (j_tm Gamma (thenm W U X q b) (maps [W] X))).
  { apply planar_postcomposition_typed; try assumption. now constructor. }
  pose proof (post_lift_cell_typed Sigma Gamma Cocart gside W X B _ _ _ p
    checked Wt Xt Bt sa sb source_prefix pt) as native.
  unfold post_lift_cell,pre_lift_cell in native,target_prefix.
  rewrite !(posted_celv g gside _ _ _ _ _ selected), !(posted_arrv g gside _ _ _ _ selected) in native.
  rewrite !(posted_celv g gside _ _ _ _ _ selected), !(posted_arrv g gside _ _ _ _ selected) in target_prefix.
  pose proof (pre_arrow_input_shape g W U X q a b z gap) as native_boundary.
  cbv zeta in native_boundary. rewrite <- native_boundary in native.
  assert (nt : derivable Sigma (j_tm Gamma (posted_pre_arrow g W U X B q a b z p)
    (unary_arrow g W B (thenm W X B (thenm W U X q a) p) (thenm W X B (thenm W U X q b) p)))).
  { unfold posted_pre_arrow. exact native. }
  unfold unary_posted_top_comparison_type, unary_arrow_eq. cbv zeta. fold q'.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ checked target_prefix)).
  - exact (move_unary_arrow_typed Sigma Gamma g W B _ _ _ _
      (posted_boundary_path W U V X B q h a' a p beta_a)
      (posted_boundary_path W U V X B q h b' b p beta_b)
      (posted_pre_arrow g W U X B q a b z p)
      gap Wt Bt a_new b_new a_old b_old left right nt).
  - exact target_prefix.
Qed.

Theorem posted_top_at_identity_formed Sigma Gamma g W U X B q a b z p beta_a beta_b :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma q (maps [W] U)) ->
  derivable Sigma (j_tm Gamma a (maps [U] X)) ->
  derivable Sigma (j_tm Gamma b (maps [U] X)) ->
  derivable Sigma (j_tm Gamma z (unary_arrow g U X a b)) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  derivable Sigma (j_tm Gamma beta_a (eqm U B (thenm U U B (id_ob U) (thenm U X B a p)) (thenm U X B a p))) ->
  derivable Sigma (j_tm Gamma beta_b (eqm U B (thenm U U B (id_ob U) (thenm U X B b p)) (thenm U X B b p))) ->
  derivable Sigma (j_ty Gamma (posted_top_at_identity_type g W U X B q a b z p beta_a beta_b)).
Proof.
  intros checked gap Wt Ut Xt Bt qt atype btype zt pt ba bb.
  pose proof (object_identity_typed Sigma Gamma U Ut) as I.
  set (a' := thenm U X B a p).
  set (b' := thenm U X B b p).
  assert (a'_t : derivable Sigma (j_tm Gamma a' (maps [U] B))).
  { apply planar_postcomposition_typed; try assumption. now constructor. }
  assert (b'_t : derivable Sigma (j_tm Gamma b' (maps [U] B))).
  { apply planar_postcomposition_typed; try assumption. now constructor. }
  set (gside := match g with 0 => Before | S _ => After end).
  assert (selected : gap_at gside = g).
  { destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
  assert (ztv : derivable Sigma (j_tm Gamma z (arrv Cocart gside U X a b))).
  { change (derivable Sigma (j_tm Gamma z (unary_arrow (gap_at gside) U X a b))).
    now rewrite selected. }
  pose proof (post_lift_cell_typed Sigma Gamma Cocart gside U X B a b z p
    checked Ut Xt Bt atype btype ztv pt) as z'.
  unfold post_lift_cell,celv,arrv,cellT in z'.
  rewrite selected in z'.
  unfold posted_top_at_identity_type. cbv zeta. fold a' b'.
  now apply unary_posted_top_comparison_formed.
Qed.
