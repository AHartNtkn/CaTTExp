(* Native postcomposition on an appended equality agrees with the
   constant-result congruence of its open postcomposition body. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping EqualityActionComputation EqualityPathTransport PasteSubstitution
  EqualityPointElimination EqualityTelescopeFormation NamedTermSubstitution PostcompositionSubstitution
  Presupposition RelativeOnePairSubstitution RenamingSound RenamingSyntax ResultTypeFormation
  SourceSubstitution SquareResultCongruence UnaryPostReflexivity UnaryPostWhiskSyntax
  UnaryPostWhiskTemplate UnaryPostWhiskTyping.
Import ListNotations.
Local Opaque postc.

Section Action.
Context (W X B p : tm) (fs : list (kind * tm * tm)) (x : tm).
Local Definition H := Hom (Some ([W],X)) 1 fs.
Local Definition A := ty_of H.
Local Definition Q := ty_of (unary_post_result_hom B p H).
Local Definition F :=
  term (postc (Cel (sub_hom (fun i => var (1+i)) H) (var 0)) (wk 1 B) (wk 1 p)).
Local Definition image y := term (postc (Cel H y) B p).
Local Definition native y h := term (postc (Cel (with_face H Eq x y) h) B p).
Local Definition action y h := square_result_congruence 1 A Q F x y h.
Definition unary_post_congruence_type y h :=
  eqT (cell Eq 1 Q (image x) (image y)) (native y h) (action y h).

Local Lemma body_at y : F[! [y]] = image y.
Proof.
  unfold F,image. change (sub (at_ [y]) (term ?c)) with (term (sub_cel (at_ [y]) c)).
  rewrite postc_substitution by discriminate.
  assert (drop : sub_hom (at_ [y]) (sub_hom (fun i => var (1+i)) H) = H).
  { rewrite (RelativeOnePairSubstitution.sub_hom_comp _ _ _ var)
      by (intro i; exact (SourceSubstitution.subst_args_cancel_wk [y] (var i))).
    unfold H, sub_hom. cbn [base_of gap_of faces option_map sub_args map].
    rewrite (sub_tm_identity W var ltac:(intro i; reflexivity)), (sub_tm_identity X var ltac:(intro i; reflexivity)).
    assert (face_id : map (fun '(k,l,r) => (k,sub var l,sub var r)) fs = fs).
    { induction fs as [|[[k l] r] tail IH]; [reflexivity|].
      cbn [map]. rewrite IH, (sub_tm_identity l var ltac:(intro i; reflexivity)),
        (sub_tm_identity r var ltac:(intro i; reflexivity)). reflexivity. }
    now rewrite face_id. }
  now rewrite drop, !(SourceSubstitution.subst_args_cancel_wk [y]).
Qed.

Theorem unary_post_body_typed Sigma Gamma :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  fs <> [] ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 Q)).
Proof.
  intros checked all positive Wt Xt Bt pt At.
  pose proof (ContractionReflexivityTyping.reflexivity_context_extend _ _ _ At) as frame.
  pose proof (fun t T typed => weaken_typed_term_aligned Sigma Gamma [A] t T checked frame typed) as shift.
  pose proof (TypedRenaming.variable_derivable Sigma (A :: Gamma) 0 A frame eq_refl) as var_t.
  pose proof (shift _ _ pt) as p_t.
  change (derivable Sigma (j_tm (A :: Gamma) (wk 1 p) (mapT (wk 1 X) (wk 1 B)))) in p_t.
  set (rho := fun i => var (1+i)).
  set (fs' := faces (sub_hom rho H)).
  assert (shape : sub_hom rho H = Hom (Some ([wk 1 W],wk 1 X)) 1 fs').
  { unfold fs', H, sub_hom, rho. cbn [base_of gap_of faces sub_args option_map map].
    now rewrite <- !wk_as_sub. }
  assert (all' : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs').
  { unfold fs', H, sub_hom. cbn [faces]. apply Forall_map.
    eapply Forall_impl; [|exact all]. now intros [[k l] r]. }
  assert (positive' : fs' <> []) by (unfold fs', H, sub_hom; destruct fs as [|[[k l] r] tail]; [contradiction|discriminate]).
  unfold A,wk_ty in var_t. rewrite ren_ty_as_sub, <- ty_of_substitution in var_t.
  fold rho in var_t. rewrite shape in var_t.
  pose proof (unary_equality_postcomposition_typed Sigma (A :: Gamma) (wk 1 W) (wk 1 X) (wk 1 B)
    1 fs' (wk 1 p) (var 0) checked all' positive' (shift _ _ Wt) (shift _ _ Xt) (shift _ _ Bt)
    p_t var_t) as typed.
  cbv zeta in typed.
  rewrite unary_post_whisk_hom in typed by exact positive'.
  unfold Q, wk_ty. rewrite ren_ty_as_sub, <- ty_of_substitution, unary_post_result_hom_substitution
    by (exact positive || discriminate).
  fold rho. rewrite shape. unfold rho. rewrite <- !wk_as_sub.
  unfold F. unfold rho in shape. now rewrite shape.
Qed.

Section Typed.
Context (Sigma : list opaque) (Gamma : list ty).
Hypothesis checked : definitions_ok Sigma.
Hypothesis all : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs.
Hypothesis positive : fs <> [].
Hypothesis Wt : derivable Sigma (j_tm Gamma W star).
Hypothesis Xt : derivable Sigma (j_tm Gamma X star).
Hypothesis Bt : derivable Sigma (j_tm Gamma B star).
Hypothesis pt : derivable Sigma (j_tm Gamma p (mapT X B)).
Hypothesis xt : derivable Sigma (j_tm Gamma x A).

Local Lemma A_type : derivable Sigma (j_ty Gamma A).
Proof. exact (Logic.proj2 (term_presupposition _ _ _ _ checked xt)). Qed.
Local Lemma A_gap : derivable Sigma (j_side (s_gap Eq 1 A)).
Proof.
  unfold A,H. destruct fs as [|[[k l] r] tail] using rev_ind; [contradiction|].
  change (derivable Sigma (j_side (s_gap Eq 1
    (ty_of (with_face (Hom (Some ([W],X)) 1 tail) k l r))))).
  rewrite ReflexivityTemplate.reflexivity_type_add_face.
  eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity].
Qed.

Local Lemma native_typed y h :
  derivable Sigma (j_tm Gamma h (cell Eq 1 A x y)) ->
  derivable Sigma (j_tm Gamma (native y h) (cell Eq 1 Q (image x) (image y))).
Proof.
  intro ht.
  assert (nonempty : fs ++ [(Eq,x,y)] <> []) by (destruct fs; discriminate).
  assert (all_faces : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) (fs ++ [(Eq,x,y)])).
  { apply Forall_app. split; [exact all|repeat constructor]. }
  assert (h_input : derivable Sigma (j_tm Gamma h (ty_of (with_face H Eq x y)))).
  { now rewrite ReflexivityTemplate.reflexivity_type_add_face. }
  pose proof (unary_equality_postcomposition_typed Sigma Gamma W X B 1 (fs ++ [(Eq,x,y)]) p h
    checked all_faces nonempty Wt Xt Bt pt h_input) as image_t.
  cbv zeta in image_t.
  change (derivable Sigma (j_tm Gamma (native y h)
    (ty_of (hom_of (postc (Cel (with_face H Eq x y) h) B p))))) in image_t.
  rewrite unary_post_whisk_hom, unary_post_result_type_snoc in image_t by exact nonempty.
  exact image_t.
Qed.

Local Lemma Q_type : derivable Sigma (j_ty Gamma Q).
Proof.
  pose proof (unary_equality_postcomposition_typed Sigma Gamma W X B 1 fs p x
    checked all positive Wt Xt Bt pt xt) as typed.
  cbv zeta in typed.
  rewrite unary_post_whisk_hom in typed by exact positive.
  exact (Logic.proj2 (term_presupposition _ _ _ _ checked typed)).
Qed.

Local Lemma action_typed y h :
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma h (cell Eq 1 A x y)) ->
  derivable Sigma (j_tm Gamma (action y h) (cell Eq 1 Q (image x) (image y))).
Proof.
  intros yt ht.
  assert (Q_shape : exists u v T, Q = cell Eq 1 T u v).
  { unfold Q,H. destruct fs as [|[[k u] v] tail] using rev_ind; [contradiction|].
    apply Forall_app in all as [_ final].
    pose proof (Forall_inv final) as tag. cbn in tag. subst k.
    change (Hom (Some ([W],X)) 1 (tail ++ [(Eq,u,v)])) with (with_face (Hom (Some ([W],X)) 1 tail) Eq u v).
    rewrite unary_post_result_type_snoc. repeat eexists. }
  assert (forward_shape : forall u v, eqT Q u v = cell Eq 1 Q u v).
  { intros u v. pose proof Q_type as formed.
    destruct Q_shape as (u0 & v0 & T & shape). rewrite shape in formed |- *.
    exact (formed_higher_equality_type _ _ _ _ _ _ _ _ formed). }
  rewrite <- forward_shape.
  pose proof (constant_result_congruence_typed Sigma Gamma 1 A Q F x y h checked A_type Q_type A_gap
    ltac:(intros t tt; pose proof Q_type as formed;
      destruct Q_shape as (u & v & T & shape); rewrite shape in formed, tt |- *;
      exact (formed_higher_reflexivity_typed _ _ _ _ _ _ _ formed tt))
    (unary_post_body_typed Sigma Gamma checked all positive Wt Xt Bt pt A_type) xt yt ht) as result.
  rewrite (body_at x), (body_at y) in result. exact result.
Qed.

Lemma unary_post_congruence_type_formed y h :
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma h (cell Eq 1 A x y)) ->
  derivable Sigma (j_ty Gamma (unary_post_congruence_type y h)).
Proof.
  intros yt ht. pose proof (native_typed y h ht) as result.
  unfold unary_post_congruence_type.
  apply equality_type_formation_at_last_gap; [|exact result|exact (action_typed y h yt ht)].
  exact (Logic.proj2 (term_presupposition _ _ _ _ checked result)).
Qed.
End Typed.
End Action.

Local Definition mapped_faces (rho : nat -> tm) (fs : list (kind * tm * tm)) :=
  map (fun '(k,l,r) => (k,sub rho l,sub rho r)) fs.

Local Lemma unary_post_congruence_type_substitution rho W X B p fs x y h :
  fs <> [] ->
  sub_ty rho (unary_post_congruence_type W X B p fs x y h) =
  unary_post_congruence_type (sub rho W) (sub rho X) (sub rho B) (sub rho p)
    (mapped_faces rho fs) (sub rho x) (sub rho y) (sub rho h).
Proof.
  intro positive.
  unfold unary_post_congruence_type, native, action, image, A, F.
  rewrite subst_eqT, constant_result_congruence_substitution, <- ty_of_substitution.
  assert (Q_action : sub_ty rho (Q W X B p fs) =
    Q (sub rho W) (sub rho X) (sub rho B) (sub rho p) (mapped_faces rho fs)).
  { unfold Q. rewrite <- ty_of_substitution, unary_post_result_hom_substitution by (exact positive || discriminate).
    reflexivity. }
  assert (family_action : sub_ty rho (cell Eq 1 (Q W X B p fs)
    (term (postc (Cel (H W X fs) x) B p)) (term (postc (Cel (H W X fs) y) B p))) =
    cell Eq 1 (sub_ty rho (Q W X B p fs))
    (sub rho (term (postc (Cel (H W X fs) x) B p))) (sub rho (term (postc (Cel (H W X fs) y) B p)))) by reflexivity.
  rewrite family_action, !Q_action.
  repeat change (sub ?f (term ?c)) with (term (sub_cel f c)).
  rewrite !postc_substitution by discriminate.
  rewrite subst_hom_with_face, RelativeOnePairSubstitution.sub_hom_wk, !sub_wk_ambient.
  reflexivity.
Qed.

Section Comparison.
Context (W X B p : tm) (fs : list (kind * tm * tm)) (x : tm).
Local Definition P := A W X fs.
Local Definition O := Q W X B p fs.
Local Definition E := [eq_point_type true 1 P x;P].
Local Definition shift i := var (2+i).
Local Definition motive :=
  unary_post_congruence_type (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (mapped_faces shift fs) (wk 2 x) (var 1) (var 0).
Local Definition id := refl (inverse_hom 1 P) x.
Local Definition q := cell Eq 1 O (image W X B p fs x) (image W X B p fs x).
Local Definition normalize :=
  equality_path_rebase false 1 q (native W X B p fs x x id) (reflT O (image W X B p fs x))
    (action W X B p fs x x id)
    (unary_post_reflexivity W X B p fs x)
    (constant_result_congruence_beta 1 P O (F W X B p fs) x).

Definition unary_post_congruence y h :=
  con (ordinary_motive (ePt true 1 P x)) motive normalize [h;y].

Local Lemma motive_at y h :
  fs <> [] -> motive[^ [h;y]] = unary_post_congruence_type W X B p fs x y h.
Proof.
  intro positive.
  unfold motive.
  rewrite unary_post_congruence_type_substitution by (unfold mapped_faces; destruct fs; [contradiction|discriminate]).
  rewrite !(SourceSubstitution.subst_args_cancel_wk [h;y]).
  assert (faces_at : mapped_faces (at_ [h;y]) (mapped_faces shift fs) = fs).
  { unfold mapped_faces. rewrite map_map. rewrite <- (map_id fs) at 2.
    apply map_ext. intros [[k l] r]. cbn beta iota.
    unfold shift. now rewrite <- !wk_as_sub, !(SourceSubstitution.subst_args_cancel_wk [h;y]). }
  now rewrite faces_at.
Qed.

Theorem unary_post_congruence_typed Sigma Gamma y h :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  fs <> [] ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma x P) ->
  derivable Sigma (j_tm Gamma y P) ->
  derivable Sigma (j_tm Gamma h (cell Eq 1 P x y)) ->
  derivable Sigma (j_tm Gamma (unary_post_congruence y h)
    (unary_post_congruence_type W X B p fs x y h)).
Proof.
  intros checked all positive Wt Xt Bt pt xt yt ht.
  pose proof (A_type W X fs x Sigma Gamma checked xt) as P_type.
  pose proof (A_gap W X fs Sigma all positive) as gap.
  assert (idt : derivable Sigma (j_tm Gamma id (cell Eq 1 P x x))).
  { unfold id. apply (refl_at_typed Sigma Gamma 1 P x x).
    apply reflexivity_cell_formation; try assumption.
    exact (RenamingInduction.derivable_side_holds _ _ gap). }
  pose proof (action_typed W X B p fs x Sigma Gamma checked all positive Wt Xt Bt pt xt x id xt idt) as ap_type.
  pose proof (native_typed W X B p fs x Sigma Gamma checked all positive Wt Xt Bt pt x id idt) as native_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked native_type)) as q_type.
  fold q in q_type, native_type, ap_type.
  assert (q_gap : derivable Sigma (j_side (s_gap Eq 1 q)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (q_shape : forall j k, eqT q j k = cell Eq 1 q j k).
  { intros j k. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ q_type). }
  pose proof (unary_post_reflexivity_typed Sigma Gamma W X B p fs x checked all positive Wt Xt Bt pt xt) as ref_native.
  pose proof (constant_result_congruence_beta_from_typed _ _ _ _ _ _ _ _ _ _ ap_type) as ref_ap.
  rewrite !(body_at W X B p fs x) in ref_ap.
  assert (O_shape : forall j k, eqT O j k = cell Eq 1 O j k).
  { intros j k. pose proof (Q_type W X B p fs x Sigma Gamma checked all positive Wt Xt Bt pt xt) as out_t.
    unfold O,Q,H in * |- *.
    destruct fs as [|[[s l] r] tail] using rev_ind; [contradiction|].
    apply Forall_app in all as [_ singleton]. pose proof (Forall_inv singleton) as kind. cbn in kind. subst s.
    change (Hom (Some ([W],X)) 1 (tail ++ [(Eq,l,r)])) with (with_face (Hom (Some ([W],X)) 1 tail) Eq l r) in out_t |- *.
    rewrite unary_post_result_type_snoc in out_t |- *.
    exact (formed_higher_equality_type _ _ _ _ _ _ _ _ out_t). }
  rewrite O_shape in ref_ap. fold q in ref_ap. rewrite q_shape in ref_ap.
  assert (same_id : reflT P x = id).
  { unfold id, reflT, last_gap, inverse_hom, P,A.
    assert (view_shape : view (ty_of (H W X fs)) = H W X fs).
    { apply ReflexivityEquality.positive_view_ty_of. unfold H,dim. cbn [faces].
      destruct fs; [contradiction|cbn [length]; lia]. }
    rewrite view_shape. destruct fs; [contradiction|reflexivity]. }
  change (derivable Sigma (j_tm Gamma (unary_post_reflexivity W X B p fs x)
    (cell Eq 1 q (native W X B p fs x x (reflT P x)) (reflT O (image W X B p fs x))))) in ref_native.
  unfold native in ref_native. rewrite same_id in ref_native.
  fold (native W X B p fs x x id) in ref_native.
  assert (center_t : derivable Sigma (j_tm Gamma normalize (unary_post_congruence_type W X B p fs x x id))).
  { unfold normalize, unary_post_congruence_type. fold O. fold q.
    rewrite q_shape.
    destruct (reflexivity_cell_premises _ _ _ _ _ _ _
      (Logic.proj2 (term_presupposition _ _ _ _ checked ref_native))) as [_ [_ [refl_t _]]].
    exact (equality_path_rebase_typed Sigma Gamma false 1 q _ _ _ _ _
      checked q_type q_gap native_type refl_t ap_type ref_native ref_ap). }
  destruct (equality_point_argument_action Sigma Gamma true 1 P x y h checked P_type xt gap yt ht)
    as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (fun t T typed => weaken_typed_term_aligned Sigma Gamma E t T checked frame typed) as shift_typed.
  pose proof (shift_typed _ _ pt) as p'.
  pose proof (shift_typed _ _ xt) as x'.
  pose proof (TypedRenaming.variable_derivable Sigma (E ++ Gamma) 1 P frame eq_refl) as y'.
  pose proof (TypedRenaming.variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type true 1 P x) frame eq_refl) as h'.
  cbn [E length] in p', x'.
  change (derivable Sigma (j_tm (E ++ Gamma) (wk 2 p) (mapT (wk 2 X) (wk 2 B)))) in p'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 P))) in y'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 P)) (wk 1 (wk 1 x)) (var 1)))) in h'.
  rewrite wk_ty_plus, wk_add in h'.
  assert (P_shift : wk_ty 2 P = A (wk 2 W) (wk 2 X) (mapped_faces shift fs)).
  { unfold wk_ty. rewrite ren_ty_as_sub. unfold P,A. rewrite <- ty_of_substitution.
    unfold H,sub_hom,mapped_faces,shift. cbn [base_of gap_of faces sub_args option_map map].
    now rewrite <- !wk_as_sub. }
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 2 P) (wk 2 x) (var 1)))) in h'.
  rewrite P_shift in x', y', h'.
  assert (all' : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) (mapped_faces shift fs)).
  { unfold mapped_faces. apply Forall_map, Forall_forall. intros [[k l] r] seen.
    rewrite Forall_forall in all. exact (all (k,l,r) seen). }
  assert (nonempty' : mapped_faces shift fs <> []) by (unfold mapped_faces; destruct fs as [|[[k l] r] tail]; [contradiction|discriminate]).
  pose proof (unary_post_congruence_type_formed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (mapped_faces shift fs) (wk 2 x) Sigma (E ++ Gamma) checked all' nonempty'
    (shift_typed _ _ Wt) (shift_typed _ _ Xt) (shift_typed _ _ Bt) p' x' (var 1) (var 0) y' h') as motive_t.
  assert (guard : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (seed : derivable Sigma (j_tm Gamma normalize (motive[^ eq_point_data 1 P x]))).
  { unfold eq_point_data. now rewrite motive_at by exact positive. }
  unfold unary_post_congruence. rewrite <- motive_at by exact positive.
  exact (equality_point_elimination_typed Sigma Gamma true 1 P x y h motive normalize
    P_type xt gap motive_t guard seed yt ht).
Qed.
End Comparison.
