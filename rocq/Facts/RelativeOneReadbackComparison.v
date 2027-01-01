(* The exact posted action of independent projected changes compares the geometric readbacks. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalPathSubstitution EqualityIndependentPoints EqualityPathTransport
  EqualityPointElimination EqualityTelescopeFormation NamedTermSubstitution PasteSubstitution Presupposition
  PullbackFormation RelativeOneObservationAction RelativeOneObservationReadback RelativeOneReadbackFrame RelativeZeroProjectionBeta
  RenamingInduction RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution TypedRenaming.
Import ListNotations.
Local Opaque glue postc pull_sg thenm.

Section Compare.
Context (W X B p a b z0 z G l' r' c' : tm).
Local Definition U W X B p a b :=
  let D := pull X X B p p in let d := diagonal X B p in
  eqm W D (thenm W X D a d) (thenm W X D b d).
Local Definition T := U W X B p a b.
Local Definition H which := eqq W X a b
  (normalized_projection which W X B p a b z) (normalized_projection which W X B p a b z0).
Local Definition L := H true.
Local Definition R := H false.
Local Definition frame := second_point_frame false 1 R r' ++ [eq_point_type false 1 L l';L].
Local Definition C := eqT T z z0.
Local Definition transport l r lc rc := relative_one_observation_transport W X B p a b z0 z l l' r r' lc rc c'.
Local Definition read l r c := G[! [c;r;l;z]].
Local Definition transport4 :=
  relative_one_observation_transport (wk 4 W) (wk 4 X) (wk 4 B) (wk 4 p) (wk 4 a) (wk 4 b) (wk 4 z0) (wk 4 z)
    (var 3) (wk 4 l') (var 1) (wk 4 r') (var 2) (var 0) (wk 4 c').
Local Definition lift := sub (up_sub 4 (fun i => var (4+i))) G.
Local Definition motive := eqT (wk_ty 4 C)
  (lift[! [transport4;var 1;var 3;wk 4 z]]) (lift[! [wk 4 c';wk 4 r';wk 4 l';wk 4 z]]).
Local Definition result l r lc rc := eqT C (read l r (transport l r lc rc)) (read l' r' c').

Local Lemma motive_at l r lc rc : motive[^ [rc;r;lc;l]] = result l r lc rc.
Proof.
  unfold motive,result,read,lift.
  rewrite subst_eqT,!subst_instantiated_source.
  assert (drop : sub (up_sub 4 (at_ [rc;r;lc;l])) (sub (up_sub 4 (fun i => var (4+i))) G) = G).
  { transitivity (sub (up_sub 4 var) G).
    - apply sub_tm_comp, up_sub_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [rc;r;lc;l] (var i)).
    - apply sub_tm_identity,up_sub_identity. intros i; reflexivity. }
  assert (drop_type : (wk_ty 4 C)[^ [rc;r;lc;l]] = C).
  { unfold wk_ty. rewrite ren_ty_as_sub. transitivity (sub_ty var C).
    - apply sub_ty_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [rc;r;lc;l] (var i)).
    - apply sub_ty_identity. intros i; reflexivity. }
  cbn [length sub_args map]. rewrite drop,drop_type.
  unfold transport4,transport.
  rewrite relative_one_observation_transport_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [rc;r;lc;l]).
Qed.

Local Lemma T_shift : wk_ty 4 T = U (wk 4 W) (wk 4 X) (wk 4 B) (wk 4 p) (wk 4 a) (wk 4 b).
Proof.
  unfold T,U,wk_ty; cbv zeta.
  rewrite ren_ty_as_sub, subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution.
  now rewrite <- !wk_as_sub.
Qed.

Theorem relative_one_readback_transport_change_inhabited Sigma Gamma l r lc rc :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma l L) ->
  derivable Sigma (j_tm Gamma l' L) ->
  derivable Sigma (j_tm Gamma r R) ->
  derivable Sigma (j_tm Gamma r' R) ->
  derivable Sigma (j_tm Gamma lc (cell Eq 1 L l l')) ->
  derivable Sigma (j_tm Gamma rc (cell Eq 1 R r r')) ->
  derivable Sigma (j_tm Gamma c' (relative_one_observation_cube_type W X B p a b z0 z l' r')) ->
  derivable Sigma (j_tm (relative_one_readback_frame W X B p a b z0 ++ Gamma) G
    (relative_one_readback_type W X B p a b z0)) ->
  exists e, derivable Sigma (j_tm Gamma e (result l r lc rc)).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt lt l't rt r't lct rct c't Gt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked l't)) as Lt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked r't)) as Rt.
  assert (Lgap : derivable Sigma (j_side (s_gap Eq 1 L)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (Rgap : derivable Sigma (j_side (s_gap Eq 1 R)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_independent_points_context_typed Sigma Gamma false false 1 1 L R l' r'
    checked Lt Rt l't r't Lgap Rgap) as open_frame.
  change (derivable Sigma (j_ctx (frame ++ Gamma))) in open_frame.
  pose proof (relative_one_readback_frame_weaken W X B p a b z0 Sigma Gamma frame G checked open_frame Gt) as G4t.
  set (Delta := frame ++ Gamma) in *.
  pose proof (weaken_typed_term_aligned _ _ frame _ _ checked open_frame Wt) as W4t.
  pose proof (weaken_typed_term_aligned _ _ frame _ _ checked open_frame Xt) as X4t.
  pose proof (weaken_typed_term_aligned _ _ frame _ _ checked open_frame Bt) as B4t.
  pose proof (weaken_typed_term_aligned _ _ frame _ _ checked open_frame pt) as p4t.
  pose proof (weaken_typed_term_aligned _ _ frame _ _ checked open_frame at') as a4t.
  pose proof (weaken_typed_term_aligned _ _ frame _ _ checked open_frame bt) as b4t.
  pose proof (weaken_typed_term_aligned _ _ frame _ _ checked open_frame z0t) as z04t.
  pose proof (weaken_typed_term_aligned _ _ frame _ _ checked open_frame zt) as z4t.
  pose proof (weaken_typed_term_aligned _ _ frame _ _ checked open_frame l't) as l'4t.
  pose proof (weaken_typed_term_aligned _ _ frame _ _ checked open_frame r't) as r'4t.
  pose proof (weaken_typed_term_aligned _ _ frame _ _ checked open_frame c't) as c'4t.
  cbn [frame second_point_frame List.app length] in W4t,X4t,B4t,p4t,a4t,b4t,z04t,z4t,l'4t,r'4t,c'4t.
  assert (map_at : forall u v, wk_ty 4 (mapT u v) = mapT (wk 4 u) (wk 4 v)).
  { intros u v. unfold wk_ty. rewrite ren_ty_as_sub.
    change (mapT (sub (fun i => var (4+i)) u) (sub (fun i => var (4+i)) v) = mapT (wk 4 u) (wk 4 v)).
    now rewrite <- !wk_as_sub. }
  rewrite map_at in p4t,a4t,b4t. rewrite T_shift in z04t,z4t.
  pose proof (variable_derivable Sigma Delta 3 L open_frame eq_refl) as l4t.
  pose proof (variable_derivable Sigma Delta 2 (eq_point_type false 1 L l') open_frame eq_refl) as lc4t.
  pose proof (variable_derivable Sigma Delta 1 (wk_ty 2 R) open_frame eq_refl) as r4t.
  pose proof (variable_derivable Sigma Delta 0 (eq_point_type false 1 (wk_ty 2 R) (wk 2 r')) open_frame eq_refl) as rc4t.
  change (derivable Sigma (j_tm Delta (var 2)
    (cell Eq 1 (wk_ty 3 (wk_ty 1 L)) (var 3) (wk 3 (wk 1 l'))))) in lc4t.
  change (derivable Sigma (j_tm Delta (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 (wk_ty 2 R))) (var 1) (wk 1 (wk 1 (wk 2 r')))))) in rc4t.
  rewrite wk_ty_plus,wk_add in lc4t. rewrite !wk_ty_plus,!wk_add in rc4t.
  change (derivable Sigma (j_tm Delta (var 1) (wk_ty 2 (wk_ty 2 R)))) in r4t.
  rewrite wk_ty_plus in r4t.
  change (derivable Sigma (j_tm Delta (var 2) (cell Eq 1 (wk_ty 4 L) (var 3) (wk 4 l')))) in lc4t.
  change (derivable Sigma (j_tm Delta (var 0) (cell Eq 1 (wk_ty 4 R) (var 1) (wk 4 r')))) in rc4t.
  assert (leg_shift : forall which, wk_ty 4 (H which) =
    eqq (wk 4 W) (wk 4 X) (wk 4 a) (wk 4 b)
      (normalized_projection which (wk 4 W) (wk 4 X) (wk 4 B) (wk 4 p) (wk 4 a) (wk 4 b) (wk 4 z))
      (normalized_projection which (wk 4 W) (wk 4 X) (wk 4 B) (wk 4 p) (wk 4 a) (wk 4 b) (wk 4 z0))).
  { intro which. unfold H,wk_ty. rewrite ren_ty_as_sub,subst_eqq,!normalized_projection_substitution.
    now rewrite <- !wk_as_sub. }
  unfold L,R in l4t,r4t,l'4t,r'4t,lc4t,rc4t.
  rewrite leg_shift in l4t,r4t,l'4t,r'4t,lc4t,rc4t.
  change (derivable Sigma (j_tm Delta (wk 4 c')
    (wk_ty 4 (relative_one_observation_cube_type W X B p a b z0 z l' r')))) in c'4t.
  unfold wk_ty in c'4t. rewrite ren_ty_as_sub,relative_one_observation_cube_type_substitution, <- !wk_as_sub in c'4t.
  pose proof (relative_one_observation_transport_typed (wk 4 W) (wk 4 X) (wk 4 B) (wk 4 p) (wk 4 a) (wk 4 b)
    (wk 4 z0) (wk 4 z) Sigma Delta checked W4t X4t B4t p4t a4t b4t z04t z4t
    (var 3) (wk 4 l') (var 1) (wk 4 r') (var 2) (var 0) (wk 4 c') l4t l'4t r4t r'4t lc4t rc4t c'4t) as transported.
  pose proof (relative_one_readback_instance_typed (wk 4 W) (wk 4 X) (wk 4 B) (wk 4 p) (wk 4 a) (wk 4 b)
    (wk 4 z0) Sigma Delta lift (wk 4 z) _ _ _ checked G4t z4t l4t r4t transported) as out_left.
  pose proof (relative_one_readback_instance_typed (wk 4 W) (wk 4 X) (wk 4 B) (wk 4 p) (wk 4 a) (wk 4 b)
    (wk 4 z0) Sigma Delta lift (wk 4 z) _ _ _ checked G4t z4t l'4t r'4t c'4t) as out_right.
  assert (C_shift : wk_ty 4 C = eqT (U (wk 4 W) (wk 4 X) (wk 4 B) (wk 4 p) (wk 4 a) (wk 4 b)) (wk 4 z) (wk 4 z0)).
  { unfold wk_ty,C. rewrite ren_ty_as_sub, subst_eqT, <- !wk_as_sub.
    assert (shift_sub : sub_ty (fun i => var (4+i)) T = U (wk 4 W) (wk 4 X) (wk 4 B) (wk 4 p) (wk 4 a) (wk 4 b)).
    { rewrite <- ren_ty_as_sub. exact T_shift. }
    now rewrite shift_sub. }
  assert (motive_type : derivable Sigma (j_ty Delta motive)).
  { unfold motive. rewrite C_shift. apply equality_type_formation_at_last_gap; [|exact out_left|exact out_right].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked out_left)). }
  destruct (relative_one_observation_transport_reflexivity_inhabited W X B p a b z0 z Sigma Gamma
    checked Wt Xt Bt pt at' bt z0t zt l' r' c' l't r't c't) as [beta beta_type].
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ Lt l't) as lid.
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ Rt r't) as rid.
  pose proof (relative_one_observation_transport_typed W X B p a b z0 z Sigma Gamma
    checked Wt Xt Bt pt at' bt z0t zt l' l' r' r' (reflT L l') (reflT R r') c'
    l't l't r't r't lid rid c't) as c_at_refl.
  destruct (relative_one_readback_cube_change_inhabited W X B p a b z0 G z l' r' Sigma Gamma
    _ c' beta checked Gt zt l't r't c_at_refl c't beta_type) as [center center_type].
  assert (center_at : derivable Sigma (j_tm Gamma center (independent_center_type 1 1 L R l' r' motive))).
  { rewrite independent_center_type_arguments. unfold eq_point_data. cbn [List.app].
    rewrite motive_at. exact center_type. }
  assert (guard : motive <> star)
    by discriminate.
  pose proof (equality_independent_points_typed false false 1 1 L R l' r' motive center
    Sigma Gamma l lc r rc checked Lt Rt l't r't Lgap Rgap lt rt lct rct motive_type guard center_at) as compared.
  pose (proof_term := equality_independent_points false false 1 1 L R l' r' motive center l lc r rc).
  exists proof_term.
  exact (eq_rect (motive[^ [rc;r;lc;l]]) (fun A => derivable Sigma (j_tm Gamma proof_term A))
    compared (result l r lc rc) (motive_at l r lc rc)).
Qed.
End Compare.
