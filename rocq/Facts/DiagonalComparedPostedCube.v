(* A native posted cube supplies the original-base comparison pair. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedCubeCenter DiagonalComparedCubes
  DiagonalComparedCubePairTransport DiagonalComparedCubeSubstitution DiagonalComparedFields
  EqualityPathTransport EqualityPointElimination EqualityTelescopeFormation PasteSubstitution.
From CaTTExp.Facts Require Import PostCubeReflexivity PostUnaryCube PostUnaryEqComparison Presupposition ProjectedComparisonPairAction
  PullbackFormation RelativeOnePairSubstitution RelativeOnePairTransport RelativeZeroFieldTransport RelativeZeroInnerTransport
  RelativeZeroOverTransport RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Posted.
Context (W X B p a b h k m : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition L := eqq W X a b h k.
Local Definition E := [eq_point_type true 1 L m;L].
Local Definition C := DiagonalComparedCubes.A W X B p a b h k.
Local Definition image := DiagonalComparedCubes.image W X B p a b h k.
Local Definition posted n c := term (post_unary_cube W X D a b h k m n c d).
Local Definition H n c := diagonal_compared_cube_hom W X B p a b h k m n c.
Local Definition base n c := diagonal_compared_cube_base W X B p a b h k m n c.
Local Definition over n c e := diagonal_compared_over B p (H n c) (base n c) e.
Local Definition reflexive := reflT L m.
(* At m, native posting preserves the reflexivity of m, so transport of
   the reflexive comparison gives a pair at the native reflexive cube. *)
Local Definition reflexive_cube := posted m reflexive.
Local Definition identity_cube := reflT C (image m).

Local Definition seed := carrier_fields_base W X B p a.
Local Definition center_first :=
  diagonal_compared_cube_reflexive_witness W X B p a b h k m (fst seed) (snd seed).
Local Definition center_over :=
  diagonal_compared_cube_reflexive_over W X B p a b h k m (fst seed) (snd seed).
Local Definition native_identity_pair :=
  diagonal_compared_cube_pair_transport false W X B p a b h k m m identity_cube reflexive_cube
    (post_cube_reflexivity W X D d a b h k m) center_first center_over.

Section Typed.
Context (Sigma : list opaque) (Gamma : list ty).
Hypothesis checked : definitions_ok Sigma.
Hypothesis Wt : derivable Sigma (j_tm Gamma W star).
Hypothesis Xt : derivable Sigma (j_tm Gamma X star).
Hypothesis Bt : derivable Sigma (j_tm Gamma B star).
Hypothesis pt : derivable Sigma (j_tm Gamma p (mapT X B)).
Hypothesis at' : derivable Sigma (j_tm Gamma a (mapT W X)).
Hypothesis bt : derivable Sigma (j_tm Gamma b (mapT W X)).
Hypothesis ht : derivable Sigma (j_tm Gamma h (eqm W X a b)).
Hypothesis kt : derivable Sigma (j_tm Gamma k (eqm W X a b)).
Hypothesis mt : derivable Sigma (j_tm Gamma m L).

Local Lemma native_identity_pair_typed :
  derivable Sigma (j_tm Gamma (fst native_identity_pair) (ty_of (H m reflexive_cube))) /\
  derivable Sigma (j_tm Gamma (snd native_identity_pair) (over m reflexive_cube (fst native_identity_pair))).
Proof.
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
  pose proof (post_cube_reflexivity_typed Sigma Gamma W X D d a b h k m
    Wt Xt Dt dt at' bt ht kt mt) as comparison.
  unfold post_cube_reflexivity_type in comparison. cbv zeta in comparison.
  change (derivable Sigma (j_tm Gamma (post_cube_reflexivity W X D d a b h k m)
    (eqT (eqT C (image m) (image m)) reflexive_cube identity_cube))) in comparison.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked comparison))) as [native_type id_type].
  pose proof (carrier_fields_base_typed W X B p a Sigma Gamma checked Wt Xt Bt pt at') as seed_t.
  change (let (e0,r0) := seed in
    derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a
      (RelativeOnePairTransport.open_center W X B p a))) /\
    derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a
      (RelativeOnePairTransport.open_center W X B p a) e0))) in seed_t.
  assert (seed_both :
    derivable Sigma (j_tm Gamma (fst seed) (relative_zero_field_type W X B p a a
      (RelativeOnePairTransport.open_center W X B p a))) /\
    derivable Sigma (j_tm Gamma (snd seed) (relative_zero_over_type W X B p a a
      (RelativeOnePairTransport.open_center W X B p a) (fst seed)))).
  { destruct seed; exact seed_t. }
  destruct seed_both as [e0t r0t].
  destruct (diagonal_compared_cube_reflexive_pair_typed W X B p a b h k m (fst seed) (snd seed) Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt e0t r0t) as [et rt].
  change (derivable Sigma (j_tm Gamma center_first (ty_of (H m identity_cube)))) in et.
  change (derivable Sigma (j_tm Gamma center_over (over m identity_cube center_first))) in rt.
  pose proof (diagonal_compared_cube_pair_transport_typed false W X B p a b h k m m
    identity_cube reflexive_cube Sigma Gamma _ _ _ checked Wt Xt Bt pt at' bt ht kt mt mt
    id_type native_type comparison et rt) as result.
  cbn zeta in result.
  fold native_identity_pair in result.
  destruct native_identity_pair.
  exact result.
Qed.
End Typed.

Local Definition moving :=
  term (post_unary_cube (wk 2 W) (wk 2 X) (pull (wk 2 X) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 p))
    (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k) (wk 2 m) (var 1) (var 0)
    (diagonal (wk 2 X) (wk 2 B) (wk 2 p))).

Local Definition M :=
  diagonal_compared_cube_hom (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k)
    (wk 2 m) (var 1) moving.
Local Definition P :=
  diagonal_compared_cube_base (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k)
    (wk 2 m) (var 1) moving.
Local Definition R := diagonal_compared_over (wk 1 (wk 2 B)) (wk 1 (wk 2 p))
  (sub_hom (fun i => var (1+i)) M) (wk 1 P) (var 0).

Local Lemma moving_at t v : sub (at_ [t;v]) moving = posted v t.
Proof.
  unfold moving, posted, D,d.
  change (sub (at_ [t;v]) (term ?c)) with (term (sub_cel (at_ [t;v]) c)).
  rewrite post_unary_cube_substitution, pull_substitution, diagonal_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t;v]).
Qed.

Local Lemma first_at t v : (ty_of M)[^ [t;v]] = ty_of (H v (posted v t)).
Proof.
  unfold M,H. rewrite <- ty_of_substitution, diagonal_compared_cube_hom_substitution, moving_at.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t;v]).
Qed.

Local Lemma over_at e t v : R[^ [e;t;v]] = over v (posted v t) e.
Proof.
  unfold R,over. rewrite diagonal_compared_over_substitution by discriminate.
  assert (drop : forall u, sub (at_ [e;t;v]) (wk 1 u) = sub (at_ [t;v]) u).
  { intro u. rewrite wk_as_sub. now apply sub_tm_comp. }
  assert (drop_hom : sub_hom (at_ [e;t;v]) (sub_hom (fun i => var (1+i)) M) = sub_hom (at_ [t;v]) M).
  { now apply RelativeOnePairSubstitution.sub_hom_comp. }
  rewrite !drop, drop_hom.
  unfold M,P,H,base.
  rewrite diagonal_compared_cube_hom_substitution, diagonal_compared_cube_base_substitution, moving_at.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t;v]).
Qed.

Definition diagonal_compared_posted_cube_pair n cube :=
  projected_comparison_pair_action true L m (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (faces M) P (fst native_identity_pair) (snd native_identity_pair) n cube.

Theorem diagonal_compared_posted_cube_pair_typed Sigma Gamma n cube :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma m L) ->
  derivable Sigma (j_tm Gamma n L) ->
  derivable Sigma (j_tm Gamma cube (eqT L m n)) ->
  let pair := diagonal_compared_posted_cube_pair n cube in
  derivable Sigma (j_tm Gamma (fst pair) (ty_of (H n (posted n cube)))) /\
  derivable Sigma (j_tm Gamma (snd pair) (over n (posted n cube) (fst pair))).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt nt ct.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked mt)) as L_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 L)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  destruct (equality_point_argument_action Sigma Gamma true 1 L m n cube
    checked L_type mt gap nt ct) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (fun t T typed => weaken_typed_term_aligned Sigma Gamma E t T checked frame typed) as shifted.
  pose proof (shifted _ _ pt) as p'.
  pose proof (shifted _ _ at') as a'.
  pose proof (shifted _ _ bt) as b'.
  pose proof (shifted _ _ ht) as h'.
  pose proof (shifted _ _ kt) as k'.
  pose proof (shifted _ _ mt) as m'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 L frame eq_refl) as n'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type true 1 L m) frame eq_refl) as cube'.
  cbn [E length] in p', a', b', h', k', m'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 L))) in n'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 L)) (wk 1 (wk 1 m)) (var 1)))) in cube'.
  rewrite wk_ty_plus, wk_add in cube'.
  unfold wk_ty in p',a',b',h',k',m',n',cube'.
  rewrite !ren_ty_as_sub in p',a',b',h',k',m',n',cube'.
  assert (map_shift : forall u v, sub_ty (fun i => var (2+i)) (mapT u v) = mapT (wk 2 u) (wk 2 v)).
  { intros u v. change (mapT (sub (fun i => var (2+i)) u) (sub (fun i => var (2+i)) v) =
      mapT (wk 2 u) (wk 2 v)). now rewrite <- !wk_as_sub. }
  rewrite map_shift in p',a',b'.
  rewrite subst_eqm, <- !wk_as_sub in h',k'.
  unfold L in m', n', cube'. rewrite subst_eqq, <- !wk_as_sub in m',n',cube'.
  pose proof (pull_typed _ _ _ _ _ _ _ checked (shifted _ _ Xt) (shifted _ _ Xt) (shifted _ _ Bt) p' p') as D'.
  pose proof (diagonal_typed _ _ _ _ _ checked (shifted _ _ Xt) (shifted _ _ Bt) p') as d'.
  pose proof (post_unary_cube_typed Sigma (E ++ Gamma) (wk 2 W) (wk 2 X) _
    (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k) (wk 2 m) (var 1) (var 0) _
    checked (shifted _ _ Wt) (shifted _ _ Xt) D' d' a' b' h' k' m' n' cube') as posted_type.
  cbv zeta in posted_type. rewrite post_unary_cube_type, post_unary_eq_comparison_type in posted_type.
  destruct (diagonal_compared_cube_fields_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k) (wk 2 m) (var 1) moving Sigma (E ++ Gamma)
    checked (shifted _ _ Wt) (shifted _ _ Xt) (shifted _ _ Bt) p' a' b' h' k' m' n' posted_type)
    as [Mt Pt].
  cbv zeta.
  destruct (native_identity_pair_typed Sigma Gamma checked Wt Xt Bt pt at' bt ht kt mt) as [et rt].
  set (e := fst native_identity_pair) in *.
  set (r := snd native_identity_pair) in *.
  unfold diagonal_compared_posted_cube_pair. fold e r.
  assert (e' : derivable Sigma (j_tm Gamma e ((ty_of M)[^ eq_point_data 1 L m]))).
  { unfold eq_point_data. rewrite first_at. exact et. }
  assert (r' : derivable Sigma (j_tm Gamma r (R[^ e :: eq_point_data 1 L m]))).
  { unfold eq_point_data. rewrite over_at. exact rt. }
  pose proof (projected_comparison_pair_action_typed true L m (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (faces M) P e r Sigma Gamma n cube checked ltac:(discriminate) ltac:(repeat constructor)
    L_type mt gap nt ct (shifted _ _ Wt) (shifted _ _ Xt) (shifted _ _ Bt) p' Mt Pt e' r') as result.
  destruct (projected_comparison_pair_action true L m (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (faces M) P e r n cube) as [f s].
  change (derivable Sigma (j_tm Gamma f ((ty_of M)[^ [cube;n]])) /\
    derivable Sigma (j_tm Gamma s (R[^ [f;cube;n]]))) in result.
  rewrite first_at, over_at in result. exact result.
Qed.
Theorem diagonal_compared_posted_cube_pair_inhabited Sigma Gamma n cube :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma m L) ->
  derivable Sigma (j_tm Gamma n L) ->
  derivable Sigma (j_tm Gamma cube (eqT L m n)) ->
  exists e r, derivable Sigma (j_tm Gamma e (ty_of (H n (posted n cube)))) /\
    derivable Sigma (j_tm Gamma r (over n (posted n cube) e)).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt nt ct.
  exists (fst (diagonal_compared_posted_cube_pair n cube)), (snd (diagonal_compared_posted_cube_pair n cube)).
  exact (diagonal_compared_posted_cube_pair_typed Sigma Gamma n cube checked Wt Xt Bt pt at' bt ht kt mt nt ct).
Qed.
End Posted.
