(* Naturality of an equality between two constant-result open terms. *)
From Stdlib Require Import List Arith Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition ContractionReflexivity
  ContractionReflexivityTyping EqualityActionComputation EqualityCongruenceTyping EqualityDifferenceReadback
  EqualityPathTransport EqualityPointElimination EqualityTargetTransportLaws EqualityTelescopeFormation Presupposition
  RenamingInduction RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation SignatureContextSubstitution
  SimultaneousWhiskDiskTyping SourceSubstitution SquareResultCongruence SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Section Naturality.
Context (g : nat) (A0 B0 : ty) (a a' b b' F G eta x : tm).
Local Definition A := cell Eq g A0 a a'.
Local Definition B := cell Eq g B0 b b'.
Local Definition f y := F[! [y]].
Local Definition k y := G[! [y]].
Local Definition e y := eta[! [y]].
Local Definition q y := cell Eq g B (f x) (k y).
Local Definition apF y p := square_result_congruence g A B F x y p.
Local Definition apG y p := square_result_congruence g A B G x y p.
Local Definition left y p := target_transport g B (f x) (f y) (k y) (apF y p) (e y).
Local Definition right y p := target_transport g B (f x) (k x) (k y) (e x) (apG y p).
Definition constant_result_naturality_type y p := eqT (q y) (left y p) (right y p).
Lemma constant_result_naturality_type_expansion y p :
  constant_result_naturality_type y p =
  eqT (cell Eq g B (F[! [x]]) (G[! [y]]))
    (target_transport g B (F[! [x]]) (F[! [y]]) (G[! [y]])
      (square_result_congruence g A B F x y p) (eta[! [y]]))
    (target_transport g B (F[! [x]]) (G[! [x]]) (G[! [y]])
      (eta[! [x]]) (square_result_congruence g A B G x y p)).
Proof. reflexivity. Qed.
Local Definition idx := refl (inverse_hom g A) x.
Local Definition idF := refl (inverse_hom g B) (f x).
Local Definition idG := refl (inverse_hom g B) (k x).
Local Definition left_id := target_transport g B (f x) (f x) (k x) idF (e x).
Local Definition right_id := target_transport g B (f x) (k x) (k x) (e x) idG.
Local Definition left_cap := target_transport_path_change g B (f x) (f x) (k x) (e x)
  (apF x idx) idF (constant_result_congruence_beta g A B F x).
Local Definition right_cap := target_transport_witness_change g B (f x) (k x) (k x) (e x)
  (apG x idx) idG (constant_result_congruence_beta g A B G x).
Local Definition center_left := equality_path_rebase true g (q x) (left x idx) left_id (e x)
  left_cap (target_transport_reflexivity g B (f x) (k x) (e x)).
Local Definition center_right := equality_path_rebase true g (q x) (right x idx) right_id (e x)
  right_cap (target_transport_right_identity g B (k x) (f x) (e x)).
Local Definition center := equality_path_rebase false g (q x) (left x idx) (e x) (right x idx) center_left center_right.

Section Typing.
Context (Sigma : list opaque) (Gamma : list ty).
Context (checked : definitions_ok Sigma) (A_type : derivable Sigma (j_ty Gamma A))
  (B_type : derivable Sigma (j_ty Gamma B))
  (x_type : derivable Sigma (j_tm Gamma x A))
  (F_type : derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)))
  (G_type : derivable Sigma (j_tm (A :: Gamma) G (wk_ty 1 B)))
  (eta_type : derivable Sigma (j_tm (A :: Gamma) eta (eqT (wk_ty 1 B) F G))).
Local Lemma A_gap : derivable Sigma (j_side (s_gap Eq g A)).
Proof. eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. Qed.
Local Lemma B_gap : derivable Sigma (j_side (s_gap Eq g B)).
Proof. eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. Qed.
Local Lemma B_shape u v : eqT B u v = cell Eq g B u v.
Proof. exact (formed_higher_equality_type Sigma Gamma g B0 b b' u v B_type). Qed.

Local Lemma eta_at y :
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma (e y) (cell Eq g B (f y) (k y))).
Proof.
  intros y_type.
  assert (arguments : derivable Sigma (j_args Gamma [y] [A])).
  { apply arguments_ext_iff. split.
    - apply arguments_empty_iff. exact (term_context Sigma Gamma y A y_type).
    - now rewrite EqualityCongruenceTyping.substitute_empty_type. }
  pose proof (EqualityCongruenceTyping.relative_term_substitution Sigma Gamma [A] [y] eta _ checked arguments eta_type) as eye.
  rewrite subst_eqT, EqualityPointElimination.substitute_at_one_weakening in eye.
  change (derivable Sigma (j_tm Gamma (e y) (eqT B (f y) (k y)))) in eye.
  now rewrite B_shape in eye.
Qed.

Local Lemma naturality_formed y p :
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  derivable Sigma (j_ty Gamma (constant_result_naturality_type y p)).
Proof.
  intros y_type p_type.
  pose proof (constant_body_instance _ _ _ _ _ _ checked F_type x_type) as fx.
  pose proof (constant_body_instance _ _ _ _ _ _ checked F_type y_type) as fy.
  pose proof (constant_body_instance _ _ _ _ _ _ checked G_type x_type) as kx.
  pose proof (constant_body_instance _ _ _ _ _ _ checked G_type y_type) as ky.
  pose proof (constant_result_congruence_typed Sigma Gamma g A B F x y p checked A_type B_type A_gap
    (fun z => formed_higher_reflexivity_typed _ _ _ _ _ _ z B_type) F_type x_type y_type p_type) as ap_f.
  pose proof (constant_result_congruence_typed Sigma Gamma g A B G x y p checked A_type B_type A_gap
    (fun z => formed_higher_reflexivity_typed _ _ _ _ _ _ z B_type) G_type x_type y_type p_type) as ap_k.
  rewrite B_shape in ap_f,ap_k.
  pose proof (target_transport_typed Sigma Gamma g B (f x) (f y) (k y) (apF y p) (e y)
    checked B_type B_gap fx fy ky ap_f (eta_at _ y_type)) as left_type.
  pose proof (target_transport_typed Sigma Gamma g B (f x) (k x) (k y) (e x) (apG y p)
    checked B_type B_gap fx kx ky (eta_at _ x_type) ap_k) as right_type.
  unfold constant_result_naturality_type. apply equality_type_formation_at_last_gap; [|exact left_type|exact right_type].
  exact (Logic.proj2 (term_presupposition _ _ _ _ checked left_type)).
Qed.

Local Lemma center_typed :
  derivable Sigma (j_tm Gamma center (constant_result_naturality_type x idx)).
Proof.
  pose proof (constant_body_instance _ _ _ _ _ _ checked F_type x_type) as fx.
  pose proof (constant_body_instance _ _ _ _ _ _ checked G_type x_type) as kx.
  pose proof (eta_at _ x_type) as ex.
  assert (id_type : derivable Sigma (j_tm Gamma idx (cell Eq g A x x))).
  { apply (refl_at_typed Sigma Gamma g A x x). apply reflexivity_cell_formation; try assumption.
    exact (derivable_side_holds _ _ A_gap). }
  assert (B_refl : forall t, reflT B t = refl (inverse_hom g B) t).
  { intro t. unfold B,reflT,inverse_hom,last_gap. cbn [view with_face set_gap faces]. now destruct (faces (view B0)). }
  assert (point : forall J, derivable Sigma (j_tm (A :: Gamma) J (wk_ty 1 B)) ->
    let value := J[! [x]] in let p := square_result_congruence g A B J x x idx in
    derivable Sigma (j_tm Gamma value B) ->
    derivable Sigma (j_tm Gamma p (cell Eq g B value value)) /\
    derivable Sigma (j_tm Gamma (refl (inverse_hom g B) value) (cell Eq g B value value)) /\
    derivable Sigma (j_tm Gamma (constant_result_congruence_beta g A B J x)
      (eqT (cell Eq g B value value) p (refl (inverse_hom g B) value)))).
  { intros J J_type value p value_type.
    pose proof (constant_result_congruence_typed Sigma Gamma g A B J x x idx checked A_type B_type A_gap
      (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t B_type) J_type x_type x_type id_type) as action.
    pose proof (constant_result_congruence_beta_from_typed _ _ _ _ _ _ _ _ _ _ action) as beta.
    pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ B_type value_type) as id.
    change (derivable Sigma (j_tm Gamma (constant_result_congruence_beta g A B J x)
      (eqT (eqT B value value) p (reflT B value)))) in beta.
    rewrite B_shape in action,id,beta. rewrite B_refl in id,beta.
    exact (conj action (conj id beta)). }
  destruct (point F F_type fx) as (ap_f & id_f & beta_f).
  destruct (point G G_type kx) as (ap_k & id_k & beta_k).
  pose proof (target_transport_typed Sigma Gamma g B (f x) (f x) (k x) (apF x idx) (e x)
    checked B_type B_gap fx fx kx ap_f ex) as left_type.
  pose proof (target_transport_typed Sigma Gamma g B (f x) (f x) (k x) idF (e x)
    checked B_type B_gap fx fx kx id_f ex) as left_id_type.
  pose proof (target_transport_typed Sigma Gamma g B (f x) (k x) (k x) (e x) (apG x idx)
    checked B_type B_gap fx kx kx ex ap_k) as right_type.
  pose proof (target_transport_typed Sigma Gamma g B (f x) (k x) (k x) (e x) idG
    checked B_type B_gap fx kx kx ex id_k) as right_id_type.
  pose proof (target_transport_path_change_typed g B (f x) (f x) (k x) (e x) Sigma Gamma (apF x idx) idF
    (constant_result_congruence_beta g A B F x) checked B_type B_gap fx fx kx ex ap_f id_f beta_f) as head.
  pose proof (target_transport_witness_change_typed g B (f x) (k x) (k x) (e x) Sigma Gamma (apG x idx) idG
    (constant_result_congruence_beta g A B G x) checked B_type B_gap fx kx kx ex ap_k id_k beta_k) as tail.
  pose proof (target_transport_reflexivity_typed g B (f x) (k x) (e x) Sigma Gamma
    checked B_type B_gap fx kx ex) as head_unit.
  pose proof (target_transport_right_identity_typed g B (k x) Sigma Gamma (f x) (e x)
    checked B_type B_gap fx kx ex) as tail_unit.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ex)) as q_type.
  assert (q_gap : derivable Sigma (j_side (s_gap Eq g (q x))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (q_shape : forall s t, eqT (q x) s t = cell Eq g (q x) s t)
    by (intros; exact (formed_higher_equality_type Sigma Gamma g B (f x) (k x) _ _ q_type)).
  change (derivable Sigma (j_tm Gamma left_cap (eqT (q x) (left x idx) left_id))) in head.
  change (derivable Sigma (j_tm Gamma right_cap (eqT (q x) (right x idx) right_id))) in tail.
  change (derivable Sigma (j_tm Gamma (target_transport_reflexivity g B (f x) (k x) (e x))
    (eqT (q x) left_id (e x)))) in head_unit.
  change (derivable Sigma (j_tm Gamma (target_transport_right_identity g B (k x) (f x) (e x))
    (eqT (q x) right_id (e x)))) in tail_unit.
  unfold constant_result_naturality_type,center,center_left,center_right.
  rewrite q_shape in head,tail,head_unit,tail_unit |- *.
  eapply equality_path_rebase_typed; try eassumption;
    eapply equality_path_rebase_typed; eassumption.
Qed.
End Typing.
End Naturality.

Local Lemma naturality_action rho g A0 B0 a a' b b' F G eta x y p :
  sub_ty rho (constant_result_naturality_type g A0 B0 a a' b b' F G eta x y p) =
  constant_result_naturality_type g (sub_ty rho A0) (sub_ty rho B0)
    (sub rho a) (sub rho a') (sub rho b) (sub rho b')
    (sub (up_sub 1 rho) F) (sub (up_sub 1 rho) G) (sub (up_sub 1 rho) eta)
    (sub rho x) (sub rho y) (sub rho p).
Proof.
  unfold constant_result_naturality_type,q,left,right,apF,apG,f,k,e,A,B.
  assert (cell_action : forall T s t, sub_ty rho (cell Eq g T s t) =
    cell Eq g (sub_ty rho T) (sub rho s) (sub rho t)) by reflexivity.
  rewrite subst_eqT, cell_action, !target_transport_substitution, !constant_result_congruence_substitution,!cell_action.
  now rewrite !SourceSubstitution.subst_instantiated_source.
Qed.

Section Eliminate.
Context (g : nat) (A0 B0 : ty) (a a' b b' F G eta x : tm).
Local Definition T := cell Eq g A0 a a'.
Local Definition U := cell Eq g B0 b b'.
Local Definition E := [eq_point_type true g T x;T].
Local Definition shift := fun i => var (2+i).
Local Definition lift t := sub (up_sub 1 shift) t.
Local Definition motive :=
  constant_result_naturality_type g (wk_ty 2 A0) (wk_ty 2 B0) (wk 2 a) (wk 2 a') (wk 2 b) (wk 2 b')
    (lift F) (lift G) (lift eta) (wk 2 x) (var 1) (var 0).
Definition constant_result_naturality y p :=
  con (ordinary_motive (ePt true g T x)) motive (center g A0 B0 a a' b b' F G eta x) [p;y].

Local Lemma motive_at y p : motive[^ [p;y]] = constant_result_naturality_type g A0 B0 a a' b b' F G eta x y p.
Proof.
  unfold motive. rewrite naturality_action.
  assert (drop_type : forall C, (wk_ty 2 C)[^ [p;y]] = C).
  { intro C. unfold wk_ty. rewrite ren_ty_as_sub. transitivity (sub_ty var C).
    - apply sub_ty_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [p;y] (var i)).
    - apply sub_ty_identity. intro i. reflexivity. }
  assert (drop_lift : forall t, sub (up_sub 1 (at_ [p;y])) (lift t) = t).
  { intro t. unfold lift.
    transitivity (sub (up_sub 1 var) t); [|apply sub_tm_identity, up_sub_identity; intro i; reflexivity].
    apply sub_tm_comp, up_sub_comp. intro i.
    exact (SourceSubstitution.subst_args_cancel_wk [p;y] (var i)). }
  now rewrite !drop_type,!drop_lift,!(SourceSubstitution.subst_args_cancel_wk [p;y]).
Qed.

Theorem constant_result_naturality_typed Sigma Gamma y p :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma T) ->
  derivable Sigma (j_ty Gamma U) ->
  derivable Sigma (j_tm Gamma x T) ->
  derivable Sigma (j_tm Gamma y T) ->
  derivable Sigma (j_tm Gamma p (cell Eq g T x y)) ->
  derivable Sigma (j_tm (T :: Gamma) F (wk_ty 1 U)) ->
  derivable Sigma (j_tm (T :: Gamma) G (wk_ty 1 U)) ->
  derivable Sigma (j_tm (T :: Gamma) eta (eqT (wk_ty 1 U) F G)) ->
  derivable Sigma (j_tm Gamma (constant_result_naturality y p)
    (constant_result_naturality_type g A0 B0 a a' b b' F G eta x y p)).
Proof.
  intros checked T_type U_type x_type y_type p_type F_type G_type eta_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq g T)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_point_argument_action Sigma Gamma true g T x y p checked T_type x_type gap y_type p_type) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame x_type) as x'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 T frame eq_refl) as y'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type true g T x) frame eq_refl) as p'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 T))) in y'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq g (wk_ty 1 (wk_ty 1 T)) (wk 1 (wk 1 x)) (var 1)))) in p'.
  rewrite wk_ty_plus,wk_add in p'.
  pose proof (constant_body_weaken_under_input Sigma Gamma E T U F checked frame F_type) as F'.
  pose proof (constant_body_weaken_under_input Sigma Gamma E T U G checked frame G_type) as G'.
  assert (lift_lookup : forall i, var (up_ren 1 (Nat.add 2) i) = up_sub 1 shift i).
  { intros [|i]; [reflexivity|]. unfold shift. rewrite up_sub_shift.
    change (var (1 + (2 + (S i - 1))) = var (1 + (2 + i))). f_equal. lia. }
  assert (frame_shape : ren_prefix (Nat.add 2) [T] = [wk_ty 2 T]).
  { change ([sub_ty (up_sub 0 shift) T] = [wk_ty 2 T]).
    f_equal. unfold wk_ty. rewrite ren_ty_as_sub. apply sub_ty_ext, SignatureContextSubstitution.up_sub_zero. }
  assert (shift_type : sub_ty shift U = wk_ty 2 U) by (unfold wk_ty,shift; now rewrite ren_ty_as_sub).
  assert (eta' : derivable Sigma (j_tm (wk_ty 2 T :: E ++ Gamma) (lift eta)
    (eqT (wk_ty 1 (wk_ty 2 U)) (lift F) (lift G)))).
  { pose proof (derivable_renaming_aligned Sigma checked _ eta_type Gamma (E ++ Gamma) [T] (Nat.add 2) eq_refl
      (typed_renaming_weaken Sigma Gamma E frame)) as Renamed.
    rewrite frame_shape in Renamed.
    change (derivable Sigma (j_tm (wk_ty 2 T :: E ++ Gamma)
      (ren (up_ren 1 (Nat.add 2)) eta) (ren_ty (up_ren 1 (Nat.add 2)) (eqT (wk_ty 1 U) F G)))) in Renamed.
    rewrite ren_tm_as_sub,ren_ty_as_sub,(SourceSubstitution.sub_agree _ _ _ lift_lookup),(sub_ty_ext _ _ _ lift_lookup),
      subst_eqT,subst_wk_ty,shift_type in Renamed.
    exact Renamed. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked y')) as T'.
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma E U checked frame U_type) as U'.
  assert (M : derivable Sigma (j_ty (E ++ Gamma) motive)).
  { unfold motive. apply naturality_formed; assumption. }
  assert (guard : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (at_point : derivable Sigma (j_tm Gamma (center g A0 B0 a a' b b' F G eta x)
    (motive[^ eq_point_data g T x]))).
  { unfold eq_point_data. rewrite motive_at. now apply center_typed. }
  unfold constant_result_naturality. rewrite <- motive_at.
  now apply equality_point_elimination_typed.
Qed.
End Eliminate.
